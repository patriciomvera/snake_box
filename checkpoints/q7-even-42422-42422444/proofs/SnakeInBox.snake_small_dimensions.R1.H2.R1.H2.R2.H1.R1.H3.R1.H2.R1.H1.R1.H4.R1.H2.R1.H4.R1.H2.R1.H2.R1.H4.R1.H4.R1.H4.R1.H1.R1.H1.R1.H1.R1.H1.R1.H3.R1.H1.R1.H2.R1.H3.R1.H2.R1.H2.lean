import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s42063 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 828759099197227040) (lf 90117)) (node (lf 123156108116112) (lf 1053967664244621336) (lf 123156108116112) (lf 123156108116112)) (node (lf 46734143692867) (lf 8412724203990356328502) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040911047) (lf 7305604282303086018568) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 8781623047872106397734) (lf 79791760533807327459983364)) (node (lf 10994466657705893576714) (lf 9150566931048665137180) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12249124504285399777292) (lf 1026937269984608340) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1007735) (lf 5903624713299868942348) (lf 1007735) (lf 1007735))) (node (node (lf 14027071633) (lf 12885426187) (lf 8781623070961850581072) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 11543429164) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713690646) (lf 1103492968507588616) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2089087) (lf 7969930265536739541004) (lf 2089087) (lf 2089087))) (node (node (lf 10404098780955983101962) (lf 1144037459715145824) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466222497946) (lf 14227767368) (lf 104466222497946) (lf 104466222497946)) (node (lf 15101288655) (lf 1103500667773452336) (lf 15101288655) (lf 15101288655)) (node (lf 3277089) (lf 7969714098252183502870) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3375457) (lf 8781623044573571514400) (lf 1204359)) (node (lf 12013854883) (lf 8486276978811053899804) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 1144019866924679232) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 828752500516749320) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 100064618266648) (lf 972878686393663536) (lf 1400971)) (node (lf 59926403964941) (lf 94563771711528) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695943) (lf 9372062998708729348180) (lf 1695943) (lf 1695943)) (node (lf 1859795) (lf 6493929530858903093260) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 15301640203) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 1053936877918814252) (lf 1466515) (lf 1466515)) (node (lf 48933972287513) (lf 891789699885613068) (lf 48933972287513) (lf 48933972287513)) (node (lf 3449251) (lf 828750302298767380) (lf 3449251) (lf 3449251))) (node (node (lf 85837127537679366701088780) (lf 1144000075715018776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953575607) (lf 139652204838996) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 1103512763743715396) (lf 15101305049) (lf 15101305049)) (node (lf 3260715) (lf 828755799991205910) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3391851) (lf 909828290805055524) (lf 2483134469)) (node (lf 1026915284114751620) (lf 819740898920677404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 116554004594760) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 828759097586614280) (lf 7315742765) (lf 7315742765))) (node (node (lf 385055) (lf 85766739034123) (lf 891820490707484740) (lf 385055)) (node (lf 97318390243469) (lf 16643981352) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 8412724223781565628506) (lf 5704933395) (lf 5704933395)) (node (lf 8523800663) (lf 8781343810401557757964) (lf 8523800663) (lf 8523800663))) (node (node (lf 954848892909928580) (lf 1035927978913873974) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505339063) (lf 9371927868729675431980) (lf 135802505339063) (lf 135802505339063)) (node (lf 50033349713947) (lf 134702523662358) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 7305658332095684329492) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638221) (lf 704536) (lf 103914654638221) (lf 103914654638221)) (node (lf 1441187619047604256) (lf 128657893703776) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772459235) (lf 7305541231908302716936) (lf 15772459235) (lf 15772459235)) (node (lf 3277119) (lf 7969876227838769135638) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 3424633) (lf 7969786164642314584102) (lf 73735)) (node (lf 127005338427555) (lf 1053928081825792028) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314768067) (lf 1035947767908483144) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114718439) (lf 7305793433487435923464) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 9060286504) (lf 7674737351848366751806) (lf 3288473613)) (node (lf 4228243495) (lf 139646433034280) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 9371999957110039068772) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307144792) (lf 828755799320117260) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 18143619768341) (lf 1053958868151468043) (lf 18143619768341) (lf 18143619768341)) (node (lf 136902151184567) (lf 119858981978166) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 1103500666968145956) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 7453367392674450538516) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 126450682888216) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1008906378532159542) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 7674512142180183867400) (lf 15369543845) (lf 15369543845)) (node (lf 3408201) (lf 891813891624452122) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 7969786161343779700768) (lf 155659)) (node (lf 1335331) (lf 10469310492) (lf 1335331) (lf 1335331)) (node (lf 46734143692805) (lf 9150611981338590085174) (lf 46734143692805) (lf 46734143692805)) (node (lf 15503777959) (lf 6125039683181291503624) (lf 15503777959) (lf 15503777959))) (node (node (lf 79174032212100) (lf 3539327) (lf 882806693443436586) (lf 79174032212100)) (node (lf 11745468587) (lf 8634085118581622439964) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 8634058127770183745620) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 6493920523659648335884) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 14228185172) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 126455380754476) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 1103500665089097736) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884832075838) (lf 7305586274501646270484) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10537361555) (lf 1117019160485757030) (lf 10537361555) (lf 10537361555)) (node (lf 1548461) (lf 15301640264) (lf 1548461) (lf 1548461)) (node (lf 15034171598) (lf 134703463465030) (lf 15034171598) (lf 15034171598)) (node (lf 3211559) (lf 828752501456273430) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3514795) (lf 7969741127546529169444) (lf 1335435)) (node (lf 8338730055520019054755) (lf 105563585773596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 1026926274868330560) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288167125515646877738) (lf 7969732104954111623176) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 80999653353768227677749252) (lf 9060401176) (lf 7305793455477668479024) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 1116987273641295912) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465225) (lf 1117012562409111638) (lf 5436465225) (lf 5436465225)) (node (lf 991349) (lf 7453160222693544607756) (lf 991349) (lf 991349))) (node (node (lf 7748434236364146507923) (lf 15704580202) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 8043735273822407524396) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769369) (lf 972854493581082636) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 7969714097152671875092) (lf 3178761) (lf 3178761))) (node (node (lf 10478164982626875768844) (lf 5771690008) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 140200686117047) (lf 15435874390) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101272225) (lf 1103512763877933126) (lf 15101272225) (lf 15101272225)) (node (lf 3457325) (lf 7674638250666331865110) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3244399) (lf 7305766427282834440228) (lf 4630814725)) (node (lf 1368103) (lf 864776895194464284) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 1035944469373550664) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 7969786148149640167432) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 1026906483658555403) (lf 1071964475802632260) (lf 1187979)) (node (lf 792728653582860428) (lf 1144014369366392872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 9150612001129799385178) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 828750301761896460) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830433718291) (lf 1008911878707740736) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015642841255) (lf 8634103141776224976940) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584816600607743361050) (lf 1103496267982045206) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326223) (lf 828759098391920660) (lf 3326223) (lf 3326223))) (node (node (lf 6936696433977169445004) (lf 15435874328) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389089) (lf 128658162139236) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 8781280757807751200776) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 7969930271034297679894) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122439) (lf 3539321) (lf 909828290939273254) (lf 1122439)) (node (lf 1035927981061849222) (lf 8043735265026314502172) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 1035951066443415624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114718383) (lf 8781532959386884407304) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957257) (lf 123154362794024) (lf 7453376426261984362564) (lf 5435957257)) (node (lf 11879702695) (lf 119852807929896) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 9372063010803357253738) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521802424) (lf 7305703363693911605260) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48930482233367) (lf 136348502523990) (lf 48930482233367) (lf 48930482233367)) (node (lf 16644513974) (lf 128655075131446) (lf 16644513974) (lf 16644513974)) (node (lf 794717) (lf 1103489671985922086) (lf 794717) (lf 794717)) (node (lf 3244315) (lf 7969885233938512265236) (lf 3244315) (lf 3244315))) (node (node (lf 53328528777241) (lf 116554004594712) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 8265096208204882935862) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365607) (lf 5903633718300100444168) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195211) (lf 7674737332057157451802) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 972878685319921696) (lf 548883)) (node (lf 2886000675) (lf 954848888546983964) (lf 2886000675) (lf 2886000675)) (node (lf 125358554259650) (lf 9372062982216054931510) (lf 125358554259650) (lf 125358554259650)) (node (lf 9076870067985174806694) (lf 7305631303900850290696) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9664798852) (lf 9060401163) (lf 7969876238833885413418) (lf 9664798852)) (node (lf 15772000427) (lf 9371981903129110954012) (lf 15772000427) (lf 15772000427)) (node (lf 7449731143) (lf 8486511196778003169364) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 7305577262904345001996) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 1138774) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 7822239236948668891180) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348761) (lf 720652914045222924) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114718399) (lf 6125012668180596998164) (lf 17114718399) (lf 17114718399))) (node (node (lf 981870491076804746) (lf 85766739034136) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12684992669) (lf 17046683720) (lf 12684992669) (lf 12684992669)) (node (lf 17047437518) (lf 134704671424600) (lf 17047437518) (lf 17047437518)) (node (lf 3326247) (lf 6494001593950499291158) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597603) (lf 3424613) (lf 828759099465662500) (lf 1597603)) (node (lf 55528357437477) (lf 119857237147676) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 8412697187890150195264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207851638955) (lf 7231871349203642138632) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6346382602072256233604) (lf 126452897726488) (lf 7969885249331675054128) (lf 6346382602072256233604)) (node (lf 11068532859376786243596) (lf 589864) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750363153) (lf 1035953265466703958) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007269) (lf 6125012663782550487052) (lf 2007269) (lf 2007269))) (node (node (lf 83418980732527781374738436) (lf 16643981323) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578662) (lf 9371900847131911159852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007636) (lf 134702523645972) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293449) (lf 828752501322055700) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682651) (lf 94562832187416) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325167) (lf 123159932829786) (lf 17114325167) (lf 17114325167)) (node (lf 123709890896033) (lf 5534653800828964536328) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244337) (lf 891813891356016662) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 7969876235535350530084) (lf 13221568645)) (node (lf 56628540153895) (lf 8633941003393546321948) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101460473106039095364) (lf 123151745466440) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13503516619794991923246) (lf 891813890416492552) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695883) (lf 94567060045864) (lf 1071965575314260038) (lf 1695883)) (node (lf 1433647) (lf 1144019866924613672) (lf 1433647) (lf 1433647)) (node (lf 981901281160872082) (lf 9371999951612480929882) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114783975) (lf 7969714092754625363980) (lf 17114783975) (lf 17114783975))) (node (node (lf 47830836371475) (lf 9328836680) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505322647) (lf 9371981911925203976236) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510733373595) (lf 134702523744288) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277077) (lf 855785094202769428) (lf 3277077) (lf 3277077))) (node (node (lf 8117414155484147122316) (lf 105557948629016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557105825) (lf 136354877866086) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 6051198663690790535176) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 828750302701420570) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3391869) (lf 7305766428382346068006) (lf 1122313)) (node (lf 22542605918217) (lf 9150539909450900865052) (lf 22542605918217) (lf 22542605918217)) (node (lf 5033730061) (lf 1117018059967332424) (lf 5033730061) (lf 5033730061)) (node (lf 140203773452463) (lf 8781541966586139164680) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731940489) (lf 136348502523944) (lf 7674755369545411149892) (lf 9731940489)) (node (lf 12819226795) (lf 1117015860944044072) (lf 12819226795) (lf 12819226795)) (node (lf 9002984002601856041108) (lf 666607519896076296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007725) (lf 891813890684928012) (lf 1007725) (lf 1007725))) (node (node (lf 48929945329673) (lf 1026943869403299936) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819341467) (lf 116561118134336) (lf 12819341467) (lf 12819341467)) (node (lf 761885) (lf 1103500667102363686) (lf 761885) (lf 761885)) (node (lf 3375389) (lf 7305604289999667413014) (lf 3375389) (lf 3375389))) (node (node (lf 87045020344130017658339344) (lf 1053958868151468056) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624729795) (lf 1008906378532274230) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 828744803935240200) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490125) (lf 7305649331493499338784) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 7969876233336327274528) (lf 1138821)) (node (lf 11476967587) (lf 94568469331996) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 1026926274868215872) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2040037) (lf 8781370829800298774536) (lf 2040037) (lf 2040037))) (node (node (lf 352267) (lf 9060024344) (lf 882806693846089776) (lf 352267)) (node (lf 1417261) (lf 11543085096) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 9371972926716181774420) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 8781316788803793485836) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 15033171975) (lf 10403094675) (lf 10403094675)) (node (lf 1499315) (lf 954857684640268332) (lf 1499315) (lf 1499315)) (node (lf 53332287332425) (lf 792710508083281932) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 7674539170375017906196) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 1026906483658555416) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 125358553464916) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401323098144) (lf 1103490773510832196) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522857) (lf 7453232285785140805654) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409359877) (lf 3359079) (lf 7969786163542802956324) (lf 1409359877)) (node (lf 125905692565667) (lf 128653330300956) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457663250566) (lf 8634103152771341254720) (lf 126457663250566) (lf 126457663250566)) (node (lf 129207784521898) (lf 8781397851398063046664) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 774704907278172292) (lf 774704906874748956) (lf 882809992917844030) (lf 774704907278172292)) (node (lf 103915460059301) (lf 15033172008) (lf 103915460059301) (lf 103915460059301)) (node (lf 123159329751184) (lf 1117019159478976598) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147495) (lf 7305604284502109274124) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 100064618414134) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 1144008871808516140) (lf 101717107957927) (lf 101717107957927)) (node (lf 16644833497) (lf 972858891627593748) (lf 16644833497) (lf 16644833497)) (node (lf 3244301) (lf 7969732111551181389844) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 12214255640) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356162593) (lf 136354072559706) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 6124949611188743929864) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 7969849206241004863510) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3506547) (lf 8781623046772594769956) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 981870486714122268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 136347495612488) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 1071957875511640072) (lf 16040943847) (lf 16040943847))) (node (node (lf 927837190414745734) (lf 327691) (lf 972891881070067792) (lf 927837190414745734)) (node (lf 7449485359) (lf 123151745351720) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632852) (lf 9150621011627589025888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 8781388846397831544844) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 126452897726536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 105565330604086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 134702523777060) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 972878684514615316) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 116553870278680) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305052832) (lf 139654620758136) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 107598678076771388835266596) (lf 7010429355525432049672) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 7969714100451206758426) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 7969876236634862157862) (lf 40133852274697)) (node (lf 1333088032240467976) (lf 1116978477548617756) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7315529741) (lf 1117021358502264904) (lf 7315529741) (lf 7315529741)) (node (lf 16040730801) (lf 8781587002582412951560) (lf 16040730801) (lf 16040730801))) (node (node (lf 10805715081) (lf 1026915279751708683) (lf 7969903275824812474438) (lf 10805715081)) (node (lf 16040583343) (lf 100067101294636) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 1103489669972656136) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007261) (lf 7305766414088694906892) (lf 2007261) (lf 2007261))) (node (node (lf 10330573015638421454856) (lf 1053965465221333003) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12819194011) (lf 125357211287616) (lf 12819194011) (lf 12819194011)) (node (lf 15101305045) (lf 1103490771766001706) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 6125039690877872898070) (lf 3522845) (lf 3522845))) (node (node (lf 123705863938193) (lf 1026940568519524376) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235375299) (lf 8265123229802647207990) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 7969669054559328321544) (lf 16040911075) (lf 16040911075)) (node (lf 3375445) (lf 7305658338692754096160) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 7231916398394055458848) (lf 155653)) (node (lf 123158188531868) (lf 1053968763756265496) (lf 123158188531868) (lf 123158188531868)) (node (lf 5704851525) (lf 9150593966940080570422) (lf 5704851525) (lf 5704851525)) (node (lf 16040911015) (lf 7674539163777948139528) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 828759099868315690) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 9371927859933582409756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285802430476) (lf 1053958868151484500) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 974947) (lf 6051198665889813790732) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 1105992) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681342992) (lf 119858310889516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 936823497136144392) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141422) (lf 5903633724897170210836) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 85232590831888008332066826) (lf 1053967664244621323) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103366039781530) (lf 704584) (lf 103366039781530) (lf 103366039781530)) (node (lf 17114603739) (lf 134702926594110) (lf 17114603739) (lf 17114603739)) (node (lf 3178789) (lf 6125057705276382412822) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335431) (lf 3408225) (lf 828753601907441700) (lf 1335431)) (node (lf 15235080355) (lf 8633850931400998748188) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 8412670166292385923136) (lf 47834058006599) (lf 47834058006599)) (node (lf 58830516477995) (lf 7231862342004387381256) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1663115) (lf 9060286488) (lf 1071957878195994672) (lf 1663115)) (node (lf 26941055082509) (lf 1026915279751708712) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1026940568519524438) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 828744804203675660) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 15301959780) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 1116987273641525292) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 1103490769752735756) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 7231844334202947633172) (lf 3514795) (lf 3514795))) (node (node (lf 10478164982626875818004) (lf 327704) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953575599) (lf 14630469718) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 1103496271203270726) (lf 15101305041) (lf 15101305041)) (node (lf 3309867) (lf 7969759134248457289750) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3441003) (lf 936849888569327652) (lf 4630618117)) (node (lf 125355399856260) (lf 7822239228152575868956) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852103) (lf 981901273039798344) (lf 48933703852103) (lf 48933703852103)) (node (lf 893029) (lf 7231916385199915925512) (lf 893029) (lf 893029))) (node (node (lf 647199) (lf 981870490002604060) (lf 909834889216999492) (lf 647199)) (node (lf 103915728511117) (lf 17046683688) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107619411) (lf 9150593986731289870426) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 6051252709085342334988) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558702747780) (lf 105562176553024) (lf 116558702747780) (lf 116558702747780)) (node (lf 101717107859607) (lf 8412724198492798189612) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191374922) (lf 101165137092630) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3244303) (lf 7674593213570546450452) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682637) (lf 14630469656) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926222913568) (lf 136354475212896) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 7453115184498247565320) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 7674737329858134196246) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 3449251) (lf 855785095410728998) (lf 188423)) (node (lf 127005875298467) (lf 1116978477548503068) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982089117834) (lf 1053962166686400584) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 7453367386077380771848) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 4832165899) (lf 7969885257028256448574) (lf 5435957261)) (node (lf 7449468967) (lf 1026937269984591912) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 9372063007504822370404) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130777) (lf 7453250294686092181516) (lf 16712130777) (lf 16712130777))) (node (node (lf 13745439023113) (lf 123154362794070) (lf 13745439023113) (lf 13745439023113)) (node (lf 12886417590) (lf 123157516910646) (lf 12886417590) (lf 12886417590)) (node (lf 761947) (lf 101166210785318) (lf 761947) (lf 761947)) (node (lf 3522841) (lf 7674728321559367811092) (lf 3522841) (lf 3522841))) (node (node (lf 18144022470681) (lf 128649974579224) (lf 18144022470681) (lf 18144022470681)) (node (lf 5033746499) (lf 1053942375476953142) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 7969660047360073564168) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424585) (lf 936849887898239002) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 286731) (lf 3473751) (lf 882806692772347936) (lf 286731)) (node (lf 2617548835) (lf 819740897712603164) (lf 2617548835) (lf 2617548835)) (node (lf 6778691653) (lf 9371972910223507357750) (lf 6778691653) (lf 6778691653)) (node (lf 131407143526599) (lf 6493974564656153624584) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 79174032212100) (lf 9059893259) (lf 891813892698193962) (lf 79174032212100)) (node (lf 129204361732267) (lf 9150593952646429409308) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 9150566961834990714964) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 828743704692031500) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 14227767307) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 128654404042796) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603545) (lf 666609718516678668) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783983) (lf 7674521155976508391444) (lf 17114783983) (lf 17114783983))) (node (node (lf 120407060603027) (lf 85764591550488) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548445) (lf 15435874376) (lf 1548445) (lf 1548445)) (node (lf 17047486682) (lf 108864000188486) (lf 17047486682) (lf 17047486682)) (node (lf 3227943) (lf 7305649325995941199894) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3539297) (lf 828755800930730020) (lf 1597579)) (node (lf 1351717) (lf 10469572636) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1116998268757917760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962059) (lf 8781388844198808289288) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95117487743109) (lf 9328836632) (lf 7674728336952530599984) (lf 95117487743109)) (node (lf 11068532859376786292772) (lf 1144008871808172072) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750412361) (lf 1026943867054456918) (lf 53331750412361) (lf 53331750412361)) (node (lf 958565) (lf 7674521151578461880332) (lf 958565) (lf 958565))) (node (node (lf 1220629) (lf 15704342539) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 8412670155297269645356) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 720657312494387220) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211529) (lf 6125057704176870785044) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397525) (lf 123151745089560) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117039) (lf 15704342614) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101206689) (lf 1103512764549021776) (lf 15101206689) (lf 15101206689)) (node (lf 3522861) (lf 7969786155846221561878) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 7969849213937586257956) (lf 9463472261)) (node (lf 56627600613411) (lf 7822284264148849655836) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535120437257) (lf 1053958868151468104) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 8781442887394336833544) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187975) (lf 1053928081825431563) (lf 909835988728627270) (lf 1187975)) (node (lf 846773498580123788) (lf 105557948629032) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916691) (lf 9371972930014716657754) (lf 14295916691) (lf 14295916691)) (node (lf 17114800375) (lf 7231844329804901122060) (lf 17114800375) (lf 17114800375))) (node (node (lf 30238650343447) (lf 1035933476472012864) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 9150611975841031946284) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853203) (lf 972859991139221526) (lf 14832853203) (lf 14832853203)) (node (lf 3178773) (lf 7305703368091958116372) (lf 3178773) (lf 3178773))) (node (node (lf 8117288054694580748428) (lf 15704342552) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 136354743648356) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442819) (lf 5534689829625983565832) (lf 15772442819) (lf 15772442819)) (node (lf 3440961) (lf 8781623039076013375510) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 3187075) (lf 936849888703545382) (lf 1237127)) (node (lf 1035927981531652230) (lf 8265096193911231774748) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436432453) (lf 1053965465221333064) (lf 5436432453) (lf 5436432453)) (node (lf 140203773485287) (lf 7453376393276635529224) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3288604689) (lf 126452897726504) (lf 7674737355146901635140) (lf 3288604689)) (node (lf 12819243183) (lf 136347495612456) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 134704670924888) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040507) (lf 7969786150348663422988) (lf 1040507) (lf 1040507))) (node (node (lf 48929945346057) (lf 139647037456470) (lf 48929945346057) (lf 48929945346057)) (node (lf 136352328261814) (lf 136351656640566) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321693) (lf 882796794684669990) (lf 6510321693) (lf 6510321693)) (node (lf 3277083) (lf 7674755343157132083220) (lf 3277083) (lf 3277083))) (node (node (lf 35736342732817) (lf 1008922871206674456) (lf 35736342732817) (lf 35736342732817)) (node (lf 13624713411) (lf 8412670160794827784246) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 6051207670890045292552) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342667) (lf 6125057710773940551712) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 7305766425083811184672) (lf 548899)) (node (lf 3422871587) (lf 1008892084880736284) (lf 3422871587) (lf 3422871587)) (node (lf 116561454579844) (lf 105558888218688) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892581) (lf 7453205256490795139080) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 123154362793995) (lf 7674737340853250474026) (lf 1138699)) (node (lf 15772016811) (lf 9150638988642703196188) (lf 15772016811) (lf 15772016811)) (node (lf 14027448523) (lf 9150593983432754987092) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 7453151215494289850380) (lf 2023669) (lf 2023669))) (node (node (lf 3422740499) (lf 14630838362) (lf 3422740499) (lf 3422740499)) (node (lf 12953460881) (lf 8412535047308448284716) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882121) (lf 720652914447876108) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204243271870) (lf 828747003763834900) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1286173) (lf 954848888546885656) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 14227783764) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 134706147819630) (lf 1843297) (lf 1843297)) (node (lf 3375401) (lf 828753600967917590) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7231916400593078714404) (lf 7158066364012550996100)) (node (lf 10773096719422698307588) (lf 123155772080156) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 113263053914246) (lf 9150566950839874437184) (lf 113263053914246) (lf 113263053914246)) (node (lf 130857656139978) (lf 7305658325498614562824) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 702640716170477700) (lf 136348502523928) (lf 8781541988576371720240) (lf 702640716170477700)) (node (lf 97318390292645) (lf 14227767336) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 1053967664244621398) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007253) (lf 6272586616372495335436) (lf 2007253) (lf 2007253))) (node (node (lf 10182981046450943836164) (lf 16644137080) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578646) (lf 1026915279752052780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15034163412) (lf 1103490770289606676) (lf 15034163412) (lf 15034163412)) (node (lf 3326217) (lf 7231862348601457147924) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 94563771711512) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551833775) (lf 125358956118106) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709622460577) (lf 5682227753418909384712) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260721) (lf 936849887629803542) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 7674737337554715590692) (lf 10000375941)) (node (lf 30239724199971) (lf 9150449837458353291292) (lf 30239724199971) (lf 30239724199971)) (node (lf 12101460469257547055112) (lf 125351037157448) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13503584176538449985582) (lf 909828288926007304) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433735) (lf 94567328481320) (lf 936859785516154954) (lf 1433735)) (node (lf 3288719403) (lf 116553870278696) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 8634103170363527299168) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 828752500785184780) (lf 17114783927) (lf 17114783927))) (node (node (lf 84022336846697872777953286) (lf 119852807815179) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968320663) (lf 9150638997438796218412) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569931) (lf 1103490771094913056) (lf 14698569931) (lf 14698569931)) (node (lf 3162391) (lf 882806691967041556) (lf 3162391) (lf 3162391))) (node (node (lf 8117414157133615890572) (lf 1035933474257109016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115288670369) (lf 139653412798566) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134604257418382426180) (lf 6124985639985762959368) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3547567) (lf 7231844337501482516506) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666164741) (lf 3416479) (lf 7969849215037097885734) (lf 22541666164741)) (node (lf 26940786663433) (lf 9371900838335818137628) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315529797) (lf 1053968763756265544) (lf 7315529797) (lf 7315529797)) (node (lf 9372022478413690945710) (lf 7674755336560062316552) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805715085) (lf 11543085067) (lf 7969930296323065118788) (lf 10805715085)) (node (lf 16040452267) (lf 1117019159478976552) (lf 16040452267) (lf 16040452267)) (node (lf 9003002017000365523092) (lf 1103464381204840456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007709) (lf 909828289194442764) (lf 1007709) (lf 1007709))) (node (node (lf 48930482233353) (lf 1026943867054456843) (lf 48930482233353) (lf 48930482233353)) (node (lf 12684976283) (lf 12885606464) (lf 12684976283) (lf 12684976283)) (node (lf 15101305051) (lf 972868787232243750) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 7674539171474529533974) (lf 3391773) (lf 3391773))) (node (node (lf 87046200935750735069642768) (lf 1117009263874179096) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161600707) (lf 1026920777310191670) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 7231799291609604079624) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178833) (lf 7969732118148251156512) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 7674737335355692335136) (lf 1204357)) (node (lf 12013838499) (lf 774704902646890524) (lf 12013838499) (lf 12013838499)) (node (lf 125358554259588) (lf 1035933474257174592) (lf 125358554259588) (lf 125358554259588)) (node (lf 16644882660) (lf 6125057697579801018376) (lf 16644882660) (lf 16644882660))) (node (node (lf 614411) (lf 94567060045848) (lf 891813893100847152) (lf 614411)) (node (lf 26941055131685) (lf 819749693805658152) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 9150621005030519259220) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 6051207673089068548108) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 15033491552) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 94563771940908) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 134702523580428) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 7969687075554907602964) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 1035913683047514136) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732696719620923834398) (lf 126458065109076) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1585320401323032608) (lf 1103496271069052996) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162411) (lf 7674593214670058078230) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3408231) (lf 855785095276511268) (lf 2483101701)) (node (lf 125905692565637) (lf 136349911810076) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 9150639008433912496192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071985919098699946) (lf 6494019600652427411464) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253969) (lf 10470088732) (lf 891817192172601406) (lf 253969)) (node (lf 95119232770189) (lf 15301640232) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1144040757645852758) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7453178237092054122508) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 100064618528822) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 8412697176895033917484) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354476007636) (lf 720658412006014998) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293453) (lf 6494001592850987663380) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 12885426200) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028272) (lf 139652607492186) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 6272523563778688778248) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 7305793441184017317910) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 828755801064947750) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 1008892084880998428) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7181393995) (lf 139646433149000) (lf 7181393995) (lf 7181393995)) (node (lf 17114718443) (lf 7305766411889671651336) (lf 17114718443) (lf 17114718443))) (node (node (lf 1187857) (lf 100064618266664) (lf 1071975470918910040) (lf 1187857)) (node (lf 3154468903) (lf 125351037042728) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 9371999954911015813216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583256) (lf 828753600296828940) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100065692762246) (lf 128652189450312) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076626847213796245654) (lf 12214403126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990912328639266970) (lf 1103489671851704356) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293463) (lf 7674701299961603538964) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 5771952152) (lf 2080595991) (lf 2080595991)) (node (lf 869299194036617376) (lf 864791188845625398) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13134604257418382180388) (lf 7231790284410349322248) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260743) (lf 828753601236353050) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40134926016521) (lf 3539325) (lf 7674737338654227218470) (lf 40134926016521)) (node (lf 1333091880732508168) (lf 1144000075715493916) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6241689613) (lf 1144042956669141064) (lf 6241689613) (lf 6241689613)) (node (lf 1712305) (lf 8781623031379431981064) (lf 1712305) (lf 1712305))) (node (node (lf 11879456905) (lf 1026915282369413164) (lf 7969930297422576746566) (lf 11879456905)) (node (lf 1450033) (lf 105564659515436) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 891787500862357512) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007229) (lf 7305793435686459179020) (lf 2007229) (lf 2007229))) (node (node (lf 10330573015638421438472) (lf 1117015861950873696) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12013887643) (lf 126456722931776) (lf 12013887643) (lf 12013887643)) (node (lf 15101304989) (lf 1103500667370799146) (lf 15101304989) (lf 15101304989)) (node (lf 3178785) (lf 828750302432985110) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454621) (lf 1053962166686400536) (lf 123708011454621) (lf 123708011454621)) (node (lf 8338874188302428700867) (lf 8412697182392592056374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007367) (lf 8781325793804024987656) (lf 15504007367) (lf 15504007367)) (node (lf 3391829) (lf 7674593220167616217120) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 7305703374689027883040) (lf 286725)) (node (lf 1008911880453062800) (lf 1117021358502264856) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6778593349) (lf 8486529194683838267446) (lf 6778593349) (lf 6778593349)) (node (lf 16577781959) (lf 7969687068957837836296) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760605869320014209030) (lf 3473791) (lf 7305703380186586021930) (lf 79791760605869320014209030)) (node (lf 10994736874783114616842) (lf 8412724189696705167388) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1695823) (lf 1117009263874195540) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 6124985642184786214924) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252833928) (lf 589835) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681310224) (lf 123156845821996) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287348821) (lf 1103496267042521096) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 6124994653782087483412) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404368998033204142090) (lf 1117018060974129252) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 104465551409306) (lf 14630469704) (lf 104465551409306) (lf 104465551409306)) (node (lf 17114603727) (lf 134703329247300) (lf 17114603727) (lf 17114603727)) (node (lf 3195173) (lf 6272631657866327261206) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3440993) (lf 7231871364596804927524) (lf 1597575)) (node (lf 12013887651) (lf 9371720694350722990108) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 9371900858127027437632) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609034) (lf 7305649318299359805448) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1155085) (lf 9328721944) (lf 7305766433879904206896) (lf 1155085)) (node (lf 59926672416805) (lf 1035922479140667432) (lf 59926672416805) (lf 59926672416805)) (node (lf 1958095) (lf 1035947767908483158) (lf 1958095) (lf 1958095)) (node (lf 1728691) (lf 7231799293808627335180) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 15435874315) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 1144008871808401452) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769417) (lf 936825696159399948) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 7305631310497920057364) (lf 3547567) (lf 3547567))) (node (node (lf 10478164982626875817996) (lf 105557411561496) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17114341567) (lf 15033172054) (lf 17114341567) (lf 17114341567)) (node (lf 15101304993) (lf 1103500669249847366) (lf 15101304993) (lf 15101304993)) (node (lf 3326251) (lf 7231916392896497319958) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3457387) (lf 972878685588357156) (lf 2483200005)) (node (lf 1026915284114751620) (lf 8264961085922410414108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 1008922871206674504) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 7305703361494888349704) (lf 7315693613) (lf 7315693613))) (node (node (lf 647215) (lf 1008892087498440732) (lf 936856486981271620) (lf 647215)) (node (lf 103915460010125) (lf 1035927976698888232) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151123) (lf 8486529214475047567450) (lf 5839151123) (lf 5839151123)) (node (lf 7986798679) (lf 6125039685380314759180) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 105557948629003) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 8634085127377715462188) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388745191374874) (lf 1103489670912180246) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3260687) (lf 7969741118750436147220) (lf 3260687) (lf 3260687))) (node (node (lf 103914386137229) (lf 15033171992) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421881) (lf 139653010145376) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789603) (lf 7674476113383164837896) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 7969885235038023893014) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3473785) (lf 882806693175001126) (lf 319495)) (node (lf 819750800901554310) (lf 1144000075715379228) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053955576127045770) (lf 1117012562409111624) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 7674728314962298044424) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731785) (lf 9060401192) (lf 7969930293024530235454) (lf 2214731785)) (node (lf 7449600047) (lf 1117009263874179112) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237829) (lf 9371999958209550696550) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130745) (lf 7969759128750899150860) (lf 16712130745) (lf 16712130745))) (node (node (lf 48929945346069) (lf 126452897726550) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261814) (lf 125356540198966) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 134702523793446) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 7969876226739257507860) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293663) (lf 136347495497752) (lf 53330676293663) (lf 53330676293663)) (node (lf 5570617411) (lf 1116992771199664182) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 8781316786604770230280) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 972878684917268506) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548875) (lf 3490135) (lf 891813892027105312) (lf 548875)) (node (lf 2885984291) (lf 864776894657396764) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 9150620988537844842550) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 828750301493461000) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9195012228) (lf 85770966892555) (lf 7969849217236121141290) (lf 9195012228)) (node (lf 11611234467) (lf 9371954881531346681884) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 9371927890719907987540) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 7010429357724455305228) (lf 811091) (lf 811091))) (node (node (lf 3422724115) (lf 1106006) (lf 3422724115) (lf 3422724115)) (node (lf 106114751766673) (lf 136350985551916) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348809) (lf 1103463281961631756) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310388927) (lf 7969669061156398088212) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14698127515) (lf 10469212184) (lf 14698127515) (lf 14698127515)) (node (lf 12953559213) (lf 15704342600) (lf 12953559213) (lf 12953559213)) (node (lf 139653010899150) (lf 134703731900490) (lf 139653010899150) (lf 139653010899150)) (node (lf 3260711) (lf 7674584207470803320854) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3375461) (lf 7305676355290286866468) (lf 1335443)) (node (lf 55528088969251) (lf 116558702215196) (lf 55528088969251) (lf 55528088969251)) (node (lf 98531217785703672605851654) (lf 1144019866924793920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962027) (lf 6494001586253917896712) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95118293082253) (lf 123154362794008) (lf 7969876242132420296752) (lf 95118293082253)) (node (lf 11068532859376786292748) (lf 12214255656) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510223433) (lf 1117015860944044118) (lf 6510223433) (lf 6510223433)) (node (lf 958549) (lf 7969669056758351577100) (lf 958549) (lf 958549))) (node (node (lf 46731190542357) (lf 15704612970) (lf 46731190542357) (lf 46731190542357)) (node (lf 65425170161703) (lf 8634031084182186917932) (lf 65425170161703) (lf 65425170161703)) (node (lf 103971162662587912732344344) (lf 1103472078591655956) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227913) (lf 6272631656766815633428) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397517) (lf 136347495235608) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292335) (lf 16643981398) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961617) (lf 1071975466825269336) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178801) (lf 855785094336987158) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 7305793448880598712356) (lf 10000343173)) (node (lf 30239724216359) (lf 8265006121918684200988) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 1117009263874179144) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291535) (lf 855785093397463048) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 1116978478555529244) (lf 936857586492899398) (lf 1433745)) (node (lf 846771849111306380) (lf 1008911876090232872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 9150621008329054142554) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 7305631306099873546252) (lf 16712130791) (lf 16712130791))) (node (node (lf 47830836387863) (lf 116553870278663) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 9371972904725949218860) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853195) (lf 1103512760656707606) (lf 14832853195) (lf 14832853195)) (node (lf 3195157) (lf 7674638249566820237332) (lf 3195157) (lf 3195157))) (node (node (lf 8117414157133615939732) (lf 16643981336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171377) (lf 139653278580836) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442787) (lf 5682263782215928414216) (lf 15772442787) (lf 15772442787)) (node (lf 3473729) (lf 6051252716781923729434) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1368199) (lf 3219847) (lf 972878685722574886) (lf 1368199)) (node (lf 8486322024707295297670) (lf 8486457122796149047324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436432397) (lf 1117015860944044104) (lf 5436432397) (lf 5436432397)) (node (lf 140203773485263) (lf 7674737322161552801800) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5436088337) (lf 128651921014824) (lf 7969885260326791331908) (lf 5436088337)) (node (lf 16040468655) (lf 1008926169741606952) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406084) (lf 1103458883646619656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007723) (lf 855785093665898508) (lf 1007723) (lf 1007723))) (node (node (lf 18143619751945) (lf 1008926169741606923) (lf 18143619751945) (lf 18143619751945)) (node (lf 16644571321) (lf 139650191573046) (lf 16644571321) (lf 16644571321)) (node (lf 761941) (lf 1103490771497566246) (lf 761941) (lf 761941)) (node (lf 3293467) (lf 7969930269934786052116) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293661) (lf 1026937269984591896) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 8634031089679745056822) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 6124994647185017716744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 6493992592248802672672) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 7305793446681575456800) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 1116978477548240924) (lf 6644097059) (lf 6644097059)) (node (lf 125357547602052) (lf 981890277923422272) (lf 125357547602052) (lf 125357547602052)) (node (lf 16711999717) (lf 7674566185375712411656) (lf 16711999717) (lf 16711999717))) (node (node (lf 106507) (lf 126452897726475) (lf 7969885246033140170794) (lf 106507)) (node (lf 15771984035) (lf 9371999917527620468764) (lf 15771984035) (lf 15771984035)) (node (lf 14027448519) (lf 9371954912317672259668) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 7674512144379207122956) (lf 2007267) (lf 2007267))) (node (node (lf 5570224147) (lf 14630469643) (lf 5570224147) (lf 5570224147)) (node (lf 864788446912544912) (lf 8412580083304722071596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106505241) (lf 1103472078054785036) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162371) (lf 7231817312605183361044) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 85767678558232) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 119860995244116) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287299617) (lf 972881981371777086) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408169) (lf 7231871356900223533078) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1089541) (lf 3506533) (lf 7305703376888051138596) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 125354795368476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 8486511185782886891584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857656139946) (lf 7674593206973476683784) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 774698310208405636) (lf 139647037456408) (lf 7969930285327948841008) (lf 774698310208405636)) (node (lf 103915728511147) (lf 704552) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206735) (lf 1117018059967332438) (lf 15101206735) (lf 15101206735)) (node (lf 2023543) (lf 828747003226963980) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 17046757502) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 1053936877918928940) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354476007636) (lf 936830094205911060) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178765) (lf 7305649324896429572116) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 1116987273641295896) (lf 103914386186389) (lf 103914386186389)) (node (lf 1144019871287656622) (lf 126458467762266) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1013430876934635680) (lf 5903588682303826657288) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309873) (lf 972878684648833046) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 7969885242734605287460) (lf 11074117765)) (node (lf 56628540203047) (lf 954848888547246108) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101460473106039095304) (lf 126450683002952) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13503584176538181550126) (lf 936849886690279432) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695879) (lf 327687) (lf 972888582535184458) (lf 1695879)) (node (lf 3288719399) (lf 5771952168) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 9150612004428334268512) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 7305649320498383061004) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517438318590189256710) (lf 119856096297032) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7010591510958326464662) (lf 9371999926323713490988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569883) (lf 972865488294707232) (lf 14698569883) (lf 14698569883)) (node (lf 3211543) (lf 891813891221798932) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 1053947873035026456) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305118384) (lf 136355146301546) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134604257418382426148) (lf 6493920521460625080328) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162439) (lf 7305631313796454940698) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852209157) (lf 3441021) (lf 7305793449980110340134) (lf 40133852209157)) (node (lf 26940786647049) (lf 981870486714236956) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436383245) (lf 1117019159478976584) (lf 5436383245) (lf 5436383245)) (node (lf 1958097) (lf 7969903241739952013320) (lf 1958097) (lf 1958097))) (node (node (lf 11879456909) (lf 981879282806915083) (lf 8781623064364780814404) (lf 11879456909)) (node (lf 12819226791) (lf 1117021358502264872) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834291348) (lf 1103472077786349576) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 893021) (lf 936849886958714892) (lf 893021) (lf 893021))) (node (node (lf 10330573015638421454868) (lf 1035951068658057312) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819259563) (lf 119859653066816) (lf 12819259563) (lf 12819259563)) (node (lf 14832853205) (lf 1103512761730449446) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 7969687076654419230742) (lf 3440925) (lf 3440925))) (node (node (lf 87046201075363972919787536) (lf 123151745466392) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235342531) (lf 1035927976699150390) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238163494748198) (lf 7305586267904576503816) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244369) (lf 6494001599448057430048) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 7969885240535582031904) (lf 1335429)) (node (lf 15235063971) (lf 7822194192156302082076) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1053947873035092032) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 6272631650169745866760) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 1105944) (lf 909828291610361904) (lf 1155211)) (node (lf 26941055131661) (lf 94562832187432) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 9150639019429028773972) (lf 1695947) (lf 1695947)) (node (lf 2023635) (lf 6124994649384040972300) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 15033171979) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 981879282807144492) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 101164466003980) (lf 53332287332377) (lf 53332287332377)) (node (lf 3318163) (lf 6051252713483388846100) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521685) (lf 1053928081825431576) (lf 51129505521685) (lf 51129505521685)) (node (lf 96114251527134608588390430) (lf 128657088397396) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401054597152) (lf 1103500669115629636) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195179) (lf 7969741119849947774998) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 882806693040783396) (lf 4630585349)) (node (lf 94569074278532) (lf 139648446742556) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 9371999937318829768768) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742821) (lf 828755799051681800) (lf 7315742821) (lf 7315742821))) (node (node (lf 647185) (lf 10469212171) (lf 936853188446388286) (lf 647185)) (node (lf 103915460059277) (lf 15435874344) (lf 103915460059277) (lf 103915460059277)) (node (lf 5839167571) (lf 1117021358502264918) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7674539165976971395084) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747794) (lf 1008906381149601846) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015777091751) (lf 8634058105779951190060) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1103473178237517846) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 828753600833699860) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638229) (lf 589848) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926223028256) (lf 125359358771296) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 6493884492663606050824) (lf 7181492323) (lf 7181492323)) (node (lf 3162431) (lf 7453367393773962166294) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 828759099599880230) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1026906483658915868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 1008926169741606984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 7674701293364533772296) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957193) (lf 100059182333963) (lf 7305793463174249873470) (lf 1140957193)) (node (lf 4228243499) (lf 128649974579240) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400518164) (lf 9150621013826612281444) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 206716307161204) (lf 7305658327697637818380) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10134634630) (lf 981901273039798283) (lf 10134634630) (lf 10134634630)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1103490771363348516) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 7969849205141493235732) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 123151745351704) (lf 4228112411) (lf 4228112411)) (node (lf 869298094524989600) (lf 954863182198407222) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15369789637) (lf 7305577260705321746440) (lf 15369789637) (lf 15369789637)) (node (lf 3293511) (lf 7969741122048971030554) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 7969885243834116915238) (lf 40134926082057)) (node (lf 1333091880732491784) (lf 8486484144393913319452) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12249124504285802479684) (lf 1144050653250650184) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 15973613744) (lf 5534689831825006821388) (lf 15973613744) (lf 15973613744))) (node (node (lf 14026940553) (lf 1053936880133685292) (lf 8781587036667273412678) (lf 14026940553)) (node (lf 35737416605737) (lf 11543314476) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104419557713788998) (lf 1103490769484300296) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1810621) (lf 7674737324360576057356) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 1117015860944044043) (lf 1269787) (lf 1269787)) (node (lf 104466222563498) (lf 128655746220096) (lf 104466222563498) (lf 104466222563498)) (node (lf 14832803997) (lf 1103512761998884906) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 7305631311597431685142) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454609) (lf 1026943867054456856) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 8634058111277509328950) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 5903651732698609958920) (lf 15504007335) (lf 15504007335)) (node (lf 3424597) (lf 7969741125347505913888) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 7674638256163890004000) (lf 548869)) (node (lf 123158188531856) (lf 1144042956669141016) (lf 123158188531856) (lf 123158188531856)) (node (lf 55531042054213) (lf 8634103147273783115830) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781927) (lf 6051252706886319079432) (lf 16577781927) (lf 16577781927))) (node (node (lf 79174032212100) (lf 3506559) (lf 7969786166841337839658) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 8486511165991677591580) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465227) (lf 8412697198885266473044) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 6272559594774731063308) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 1138760) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 125355869110316) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603593) (lf 936823497538797576) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884832141374) (lf 828744804740546580) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10404368998033136959498) (lf 1144039658134208523) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581245) (lf 15033172040) (lf 1581245) (lf 1581245)) (node (lf 17114554575) (lf 108864000139334) (lf 17114554575) (lf 17114554575)) (node (lf 3162407) (lf 6493992586751244533782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3490145) (lf 7305658340891777351716) (lf 1204363)) (node (lf 15235113123) (lf 100066027552796) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 1008911876090413120) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609002) (lf 7674584199774221926408) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3020136461) (lf 116557292929048) (lf 7969849220534656024624) (lf 3020136461)) (node (lf 59926403915789) (lf 1053936877918584872) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 1053962166686400598) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 7305586270103599759372) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161240211) (lf 15704342535) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680279) (lf 954857684774584364) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287234073) (lf 1103496267310956556) (lf 53332287234073) (lf 53332287234073)) (node (lf 3383707) (lf 7674566191972782178324) (lf 3383707) (lf 3383707))) (node (node (lf 10478164980977407000588) (lf 4832165912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691372719) (lf 15301640278) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101272273) (lf 972886379418288198) (lf 15101272273) (lf 15101272273)) (node (lf 3391789) (lf 7305703369191469744150) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 1071957877390688292) (lf 4630683653)) (node (lf 125355869642884) (lf 9150404801462079504412) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166964745) (lf 1026937269984591944) (lf 48933166964745) (lf 48933166964745)) (node (lf 892973) (lf 7674638242969750470664) (lf 892973) (lf 892973))) (node (node (lf 81605370723245044590002182) (lf 1008892084880637963) (lf 972885284000301124) (lf 81605370723245044590002182)) (node (lf 846773498580123812) (lf 1116992771199516712) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698586323) (lf 8634103167064992415834) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 6493974566855176880140) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238247673875) (lf 105562176667712) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669463) (lf 9371954890327439704108) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388745191309338) (lf 1103490770423824406) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3293455) (lf 6494019607249497178132) (lf 3293455) (lf 3293455))) (node (node (lf 121506572181645) (lf 15301640216) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 126459138850916) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772475619) (lf 7969624018563054534664) (lf 15772475619) (lf 15772475619)) (node (lf 3375425) (lf 7674755344256643710998) (lf 3375425) (lf 3375425)))) (node (node (node (lf 581639) (lf 3506553) (lf 891813892429758502) (lf 581639)) (node (lf 1035923583015338118) (lf 954848888681562140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173398212746) (lf 1026943867054456904) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 17114718415) (lf 7969876220142187741192) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473609) (lf 119855827861544) (lf 8781623061066245931070) (lf 3288473609)) (node (lf 11879702699) (lf 1144030862041055272) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237781) (lf 9372063008604333998182) (lf 121510599237781) (lf 121510599237781)) (node (lf 16711884985) (lf 828759097855049740) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143619768329) (lf 126453166162006) (lf 18143619768329) (lf 18143619768329)) (node (lf 136352328261814) (lf 126456051843126) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 101166210834470) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 7674737328758622568468) (lf 3195163) (lf 3195163))) (node (node (lf 35736342732825) (lf 139646433034264) (lf 35736342732825) (lf 35736342732825)) (node (lf 6644359235) (lf 954863182332723254) (lf 6644359235) (lf 6644359235)) (node (lf 61029808365639) (lf 5682272789415183171592) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490121) (lf 7969876230037792391194) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286739) (lf 3539287) (lf 936849888300892192) (lf 286739)) (node (lf 3422855203) (lf 85766739132444) (lf 3422855203) (lf 3422855203)) (node (lf 125908377182341) (lf 9371981917422762115126) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 7231844327605877866504) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9664798854) (lf 9060024331) (lf 7305793452179133595690) (lf 9664798854)) (node (lf 129204227498147) (lf 9150620974244193681436) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 8412724220483030745172) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 7231790286609372577804) (lf 679987) (lf 679987))) (node (node (lf 5570207763) (lf 704523) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 139649520484396) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769431) (lf 666609718919331852) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783935) (lf 6051225691885624573972) (lf 17114783935) (lf 17114783935))) (node (node (lf 14698111123) (lf 819740897712504856) (lf 14698111123) (lf 14698111123)) (node (lf 12953559197) (lf 16643981384) (lf 12953559197) (lf 12953559197)) (node (lf 17047486670) (lf 134704134553680) (lf 17047486670) (lf 17047486670)) (node (lf 3309863) (lf 7969732112650693017622) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3391845) (lf 7969759141945038684196) (lf 1597587)) (node (lf 55528357404707) (lf 10469687324) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217821735768226848774) (lf 8265123235300205346880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411765419) (lf 828753600028393480) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293049477) (lf 125353386082328) (lf 7674737344151785357360) (lf 95118293049477)) (node (lf 11068532857727317475340) (lf 12885426216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436416017) (lf 1144037459110920278) (lf 5436416017) (lf 5436416017)) (node (lf 2040053) (lf 6051225687487578062860) (lf 2040053) (lf 2040053))) (node (node (lf 10182728842672787832836) (lf 16644104312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633159703) (lf 9150539918246993887276) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930389) (lf 738671711003901972) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260681) (lf 6493992585651732906004) (lf 3260681) (lf 3260681))) (node (node (lf 103914654638235) (lf 11543085080) (lf 103914654638235) (lf 103914654638235)) (node (lf 17114325175) (lf 17046683734) (lf 17114325175) (lf 17114325175)) (node (lf 123709890961569) (lf 5460866824533992112136) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211569) (lf 882806692101259286) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 7674728330355460833316) (lf 11074084997)) (node (lf 56628003282983) (lf 8486367050803601473564) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933703852041) (lf 119852807929928) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291503) (lf 882806691161735176) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 1144000076319801372) (lf 972886383511928902) (lf 1695889)) (node (lf 846773498580074636) (lf 1116998268757737512) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 9150639022727563657306) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 7674566187574735667212) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447000599) (lf 9060401224) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 8634112148975479734316) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853147) (lf 134702523695130) (lf 14832853147) (lf 14832853147)) (node (lf 3227925) (lf 7969786154746709934100) (lf 3227925) (lf 3227925))) (node (node (lf 8117414157133615939724) (lf 17046683672) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 128658296356966) (lf 106115557171361) (lf 106115557171361)) (node (lf 8634112179769926238370) (lf 5903624711100845686792) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506497) (lf 6125039693076896153626) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1630343) (lf 3375485) (lf 1071957877524906022) (lf 1630343)) (node (lf 26940786663461) (lf 8634031075386093895708) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241738821) (lf 1053967664244621384) (lf 6241738821) (lf 6241738821)) (node (lf 140203773485231) (lf 7969885227341442498568) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5436219409) (lf 128652189450280) (lf 8781541999571487998020) (lf 5436219409)) (node (lf 11745452199) (lf 1117012562409111592) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406036) (lf 666607519493423112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007707) (lf 882806691430170636) (lf 1007707) (lf 1007707))) (node (node (lf 48930482233365) (lf 1026940568519524363) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819341483) (lf 12885491776) (lf 12819341483) (lf 12819341483)) (node (lf 6241820701) (lf 1103496269055787046) (lf 6241820701) (lf 6241820701)) (node (lf 3326235) (lf 8781587009179482718228) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293657) (lf 1035944469373550616) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235326147) (lf 981884780365398070) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 6493929528659879837704) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457357) (lf 828752502127362080) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 7674728328156437577760) (lf 1106053)) (node (lf 11208532131) (lf 1144000075715117084) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276495052932) (lf 1008911876090298432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2040039) (lf 7969714090555602108424) (lf 2040039) (lf 2040039))) (node (node (lf 221195) (lf 85770966892568) (lf 855785096081817648) (lf 221195)) (node (lf 8633859947400709554314) (lf 9372062967922403770396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712335) (lf 9150611997831264501844) (lf 1712335) (lf 1712335)) (node (lf 2007251) (lf 7969660049559096819724) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 14630871130) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 9371810775139363586092) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 747674512212148236) (lf 66526426882073) (lf 66526426882073)) (node (lf 3187075) (lf 7305604288900155785236) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 981870486713761816) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956063) (lf 123159530176596) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401323098192) (lf 1103512763341062206) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457321) (lf 7305658333195195957270) (lf 3457321) (lf 3457321)))) (node (node (node (lf 872488965) (lf 3539301) (lf 7674638258362913259556) (lf 872488965)) (node (lf 10773348921001831055364) (lf 126454307012636) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 126457193447558) (lf 9150593972437638709312) (lf 126457193447558) (lf 126457193447558)) (node (lf 130857655943338) (lf 7969741112153366380552) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 774704907479523466) (lf 85770966990876) (lf 8781623053369664536624) (lf 774704907479523466)) (node (lf 97318390292621) (lf 14630469672) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 1144039658134208598) (lf 15101206673) (lf 15101206673)) (node (lf 8523817079) (lf 7231817308207136849932) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670533) (lf 17046683659) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091763) (lf 1116987273641639980) (lf 105015777091763) (lf 105015777091763)) (node (lf 16644776148) (lf 936830094608564244) (lf 16644776148) (lf 16644776148)) (node (lf 3195149) (lf 7674584206371291693076) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 1144008871808172056) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 128657491050586) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 6051162634893771505672) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 7305766419586253045782) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 7969930278730879074340) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 85767678918684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101460473106039078920) (lf 128649974693960) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 110621361574202983892762670) (lf 972878683709308936) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695919) (lf 1105960) (lf 1071967774337515594) (lf 1695919)) (node (lf 4228259887) (lf 119852807815208) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632900) (lf 9371972933313251541088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144050661371723958) (lf 7969732107153134878732) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 84023517546408279848181766) (lf 123154362794056) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 9372062976718496792620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698504347) (lf 972865488697360416) (lf 14698504347) (lf 14698504347)) (node (lf 3227927) (lf 936849887495585812) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 1116998268757737496) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305118368) (lf 139653681234026) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134604253569890156580) (lf 828743704423596040) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211591) (lf 7674566195271317061658) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 7674728331454972461094) (lf 22541666230281)) (node (lf 1333091880732508196) (lf 1008892084881113116) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6241787917) (lf 1144040757645852744) (lf 6241787917) (lf 6241787917)) (node (lf 1958065) (lf 7969930263337716285448) (lf 1958065) (lf 1958065))) (node (node (lf 14026940557) (lf 1008900883591462956) (lf 7674755370644922777670) (lf 14026940557)) (node (lf 16040452263) (lf 1144050653250650152) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 134702523547656) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711434936395595868) (lf 972878683977744396) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10330573011789929414664) (lf 1053965467167572064) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819259547) (lf 123158187999296) (lf 12819259547) (lf 12819259547)) (node (lf 14832853149) (lf 1103489672254357546) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 6051252714582900473878) (lf 3490077) (lf 3490077))) (node (node (lf 106113677893777) (lf 136347495612440) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 1116992771199778870) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012120989734) (lf 7674521149379438624776) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342673) (lf 828753601639006240) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 7969930276531855818784) (lf 1597573)) (node (lf 11476983971) (lf 8264916049926136627228) (lf 11476983971) (lf 11476983971)) (node (lf 47833655337027) (lf 1116998268757803072) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076801099) (lf 6493992579054663139336) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1269899) (lf 1138712) (lf 936849889374634032) (lf 1269899)) (node (lf 24741897609229) (lf 954857684640038952) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 9371999948313946046548) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 6272568601973985820684) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 15033524320) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 1026915279751938092) (lf 1466531) (lf 1466531)) (node (lf 66526426865737) (lf 1103489670241091596) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 6125039689778361270292) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521677) (lf 1116978477548142616) (lf 51129505521677) (lf 51129505521677)) (node (lf 11732696719070564040734) (lf 136353669906516) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12986944727638820388896) (lf 972885279906660420) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244331) (lf 6494019608349008805910) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3359083) (lf 891813892295540772) (lf 1409392645)) (node (lf 125355869642914) (lf 7084369465202851627036) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964805) (lf 9372062987713613070400) (lf 48933166964805) (lf 48933166964805)) (node (lf 893035) (lf 7305676339897124077576) (lf 893035) (lf 893035))) (node (node (lf 647179) (lf 85770967253020) (lf 972881985465417790) (lf 647179)) (node (lf 103915728511141) (lf 15704342568) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 1144050653250650198) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 7969687071156861091852) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558232961156) (lf 1026920777309929483) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015777091735) (lf 9150566939844758159404) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398212635) (lf 1103478675795738646) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162383) (lf 7231871355800711905300) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682645) (lf 14227767320) (lf 121506840682645) (lf 121506840682645)) (node (lf 1441187619047604256) (lf 126458870415456) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 7231754255613330292744) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 7674728322658879438870) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1105927) (lf 3408249) (lf 7305703377987562766374) (lf 1105927)) (node (lf 100617059360931) (lf 1035913683047874588) (lf 100617059360931) (lf 100617059360931)) (node (lf 129207314800843) (lf 1026940568519524424) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 7969849198544423469064) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214731789) (lf 105562176487464) (lf 7969876249829001691198) (lf 2214731789)) (node (lf 7449468971) (lf 136347495497768) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 9150639028225121796196) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583256) (lf 7969741114352389636108) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12215050374) (lf 1035944471588290644) (lf 12215050374) (lf 12215050374)) (node (lf 9076653868811560468630) (lf 12214517814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 1103496268921569316) (lf 6510321755) (lf 6510321755)) (node (lf 3424537) (lf 7305793440084505690132) (lf 3424537) (lf 3424537))) (node (node (lf 4228112407) (lf 125351037042712) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 981884780365283382) (lf 1597507) (lf 1597507)) (node (lf 15369789605) (lf 7453151213295266594824) (lf 15369789605) (lf 15369789605)) (node (lf 3342663) (lf 7969786158045244817434) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 7969930279830390702118) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 8634058096983858167836) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802479628) (lf 1008922871206690900) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 958547) (lf 5682263784414951669772) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 12214919222) (lf 8781623065464292442182) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 116559775957036) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12618104419557713788950) (lf 891787501265010696) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16376365244) (lf 7969885229540465754124) (lf 16376365244) (lf 16376365244))) (node (node (lf 50029859676187) (lf 1117015862219309152) (lf 50029859676187) (lf 50029859676187)) (node (lf 104466222563482) (lf 136352327729216) (lf 104466222563482) (lf 104466222563482)) (node (lf 1008927827197329564) (lf 1103490772168654896) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244321) (lf 7674566193072293806102) (lf 3244321) (lf 3244321))) (node (node (lf 105563922071696) (lf 1035951066443415576) (lf 105563922071696) (lf 105563922071696)) (node (lf 4899512387) (lf 9150566945342316298294) (lf 4899512387) (lf 4899512387)) (node (lf 16577847527) (lf 828747002958528520) (lf 16577847527) (lf 16577847527)) (node (lf 3473749) (lf 7305676353091263610912) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p42063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39413982d50f1d48061dc83048f1f0184917881f0f1e095c0078005240148be03087310eb648ba90dd21b04b51f0642587c0a5430a6418a529f8eae1da2903c015018e481c38c47a3903e1e8a94ec3c706d94a6e035811702b94a6610c82caa3e3045c8f8529780d605723efc7c50fbd45ce0dd91728577015415d9295843208f23a0c741018d4826063920903014a4e1e9836ca52300e403080e5032a02043a6812ea51f03d418a528da48e07c2945c21724254a2636c836882b701ac0ad528580c2037494252878db20db2942c0a901024a0e3968738a503157c2618544a3c701b48f1428181320a02931c6a924c549fe17e83c2a4fb018407281d703e2054c3ab877ea4f7184c12152798dce0db293bc0ff24eb16a410352738f46207c39d527181ea0b0418a5237813a03d41609236a4df21843e5526d93962e740968a38a4d70ba413252698dba499e37b885f10e621c23cbc8510f2d480e03592028dbf1aa425f85230ac21b7a391c7231001478e17491e2a4cb463c2cc52638d6e1b72930c881102b21cc40a525f8eae1e7a430c86310c149763a380c6a4b7125c2da5259901a20a444347fb90e61fea383c6c10e0d479e07991e690fb21fc43e91cc8e9b1d34436872aa4af1294339525589320362929c4a50b1947c603591f08f3b031c903879c8f3721ac3cd5251a49a19f2927c04f22f1493603480fd011d492e10885ed04b91e2e42d878aa4930cfc0af52478efe1cb642d872c82bf01ac0af523d80ca09cc91e408d80d20134046524580c6031c9118158a487028c2335241813a02d2914c79d24520c0291fc04d229948f601c807e8e6f21b439b51eba3d60c02893c6910dee449c429523b8e4e1c1a91cc6a90e4e473291bc055016148c63c4922190da1e7290dd2210f151e1e0fd83dc8e3f0194918471d8fbe031c38f87488e2f1e1c3c787170e3a1ca43ee921aa46b1d0c063521ba436020a3ecc85b0fb148ce3c7881f0fb948c61088258a45f01fc0018152a45b013c8a2522b81520bfc39b922990da1eba913c0a309260362912d223018d487e90f80c68eaf216c3ab52238eae488642d8742a43f1d148b18152a43b031c3a383030f6b1c743da521b800e10b290cc64b1611479e04e81bb23cd1d4e4358752a42f018c01d80e502ce485603f91e9818e47a4394521385ea01b419e82648ed7212c3b55211813a02ca8fed1fd0f0d483e0ed8152a41b21ac3c3476790da1d9a905c49d0b211f5643587d4a4131d9c903c86d0e8148163bd81f2a3ef47dc3a3408781e2021a901c11702b51d663ac884b0f1948060a9807f23ff1d4c8fec86b0e5147ee3be91f990da1d328abc0a322ad47de12b91f58e3a1e3a8f9c881108321cc42051f1867e056a123c78f018e1c743a3423f847e007412351ef8422095a8f6c2ff23d7031c3d691e990d61cfa8f3c0530161479603682f523c7085c13251e189d204fa8efc6b70e0a446688c86daa3bb01bc1f48436a3b7007c018823ca3b3014489b51d78e0a1c9e43e872710df21bc37b511b8d6e446a3ddc6610e251c9639287baa3ab088411186a68dbf136440086df0e471c8c43351d38d661bfa8e8c56b03d216628e7c6b90db5473635b91b68e43218439087cb0775472e0808204a3931b1421384fca38f035c2c751c58d9e1abc1b086e8a387209c39187cf077947068ad8032a37f1b0c38351bd8f8e1ede43f87b6a377165c8dcc7fb10e6208a8dbc6eb0e0d46d6128833090af215c34847fd90c61ff28d9c6cb0e251d863918760a36301f428a8df8a35f1fe4409c87f102546b607f8314a35713f48d4c7f9100b21fc40251a786fe0e0418f8296a34b467c35351a387b24686189830b01b1467e016802f0b9d467611382f3052d466e36485112333053c27f5197871e1bfa8cac2ef052d464e36d91918b2e463e43088631049463636183950661462e3568507097a135a8c4c01b230f00bc209518580b6106a8c1c21b04320e0a8c0c37f070645fe050821905e20a5a8bec4a10b1145ee1d2837ea2f301a40465177823604e28a1c3f1228545d6051849b07e211a28b9c117027145c609c802d048545be180916d8f0e21ac3d6516b87120e0a8b4c0cf0b111ef643587bca2cf0e3437f5165819e0802219c06f0865458e4258758886b10d42fdc5fb0c0a1a9a8b0c0d101aa00ca8afc6ab0bb6457637b883110c621d28adc21b043a1a9a8acc06f093610ca8abc49d08d14556365858aa2a7129406c5151823a13428a7c4970b11453607c9144a297032c10251498d5e1b2c374514780d203ec045514580d2022a8a1c0a30936118a8a0c5b10dfd44fe2d186fea27b08042d286fea26b028c1f59134a277125489cc06f07d210d289bc06901fa022289ac49308c544ce24a8432a2631bdc1dd887110e61f22897c6bd0a521b7a896c3910dfd44ae2b186ef08b618fc2a191298dee204c893c87f10dd449635486dd0baa448e42f882f90e620ba890c6f70f52214443b511f8dde158c22d8548a23b157c2a2511b8dba1c1488cc85d222f21fc43e51158d521aec28b86dea227049c0c851118d521494370510f8d521af436f510d8992132c019510b843e0bbc13651098abe441e37784c30a85309e28684ad2205305e613850f0a26305a613cc130a4a309a882cc2b186e143460f46db8d521b6a881c42708a1) (q (ReplayFast.packedGroup 6 0x4d6e35786fea40b1cfc902535989aa04c294fc155253e060a9abc02304794d560c9930aa6a708443cd8286a6a30154908534fa2b609129a6c4a322714d2e1918362a6930f84216534787920d8a9a2c1bb24214d0e0259210a683015407982c5267f0704058533d8e220be41da533ba2ba176299cc0f324814cde0168244a66b178420b533381ee4cc624b84b8901b2034348532f876e0d92996c05501ee4842995c11103aa1cd43b28180a653204c2a1532781ee4902992c5e125ff0fa420b52f180a602e2965c0a924e60a0a961c1310a0e055295bc10104014ad637b92b18fa20ef2951c1c103861bfa907c3ef07da1a9a8ffc07f23fe483a059c055016548a6169829b041a48a41415291809a4512942c875104e165a925c2d504de485e07080410546485a91dc101097148e6080922b8b5612e290dc7f110e90d7629e859086ab0d5434f835ca42f0254915520180ca4ac28efc065243546fe375923a886b01bc21a471d891a1c7238bc0670e2d45c60eb9216a23b0b5c900511b81364ad2882c2e12595305e033924a90ff042c948487b8dd648e243cc095250921de375911a90e701648b84871982e4412436c1d725fd022e037808a90d701bc978486383ae4ada42dc1d72545215e24492c290a3016411e484f8dd6477a426c6eb237d020e030808280ff018403f408180c20202042c061010918a637686288c4f1bb431346258dda18922a3c6ef0a8d150e37785428baf1aac2eb45d98d5617620c0c0970301095e0328256850702641414183812e060a0c3c097030d10b6033842c81530254054442b80ce10aa218c067086110be033842e830b025c0c2425d80ca097212cc06504b1096e032825a82b3018c0ac415580c605520abc06302ad054e031815289bb1ab426e44db8d5a136a26cc6ad09b10a1e04c828688bb026c22e46dd8d521b72381c6eb0e05152637785488a8b1bbc2a2484b8dde4472370c6a90dc1135e35684d68e0b1bac38247098dd61c22142c0990509176e35585da8ba71aac2e945d58d561752423c86310ad202643188088fc7218c3f147b990c61ee23afc8630ebd20c64318830905321cc43847ed90e61fb23d3c8730f4d1dce4398772802b216c00a474f90b61d3a39fc86b0e7d1c5643587148fa721ac42347d18fa61f423d5c7d30f551e663e987988ef31f4c3bc47638fa61d8a413c829104d206e414881a901b20a44064801905220023f8c8290fe11f9e41487e68eef20a43bb484590a2211241ec85110791fbe42887ee8fcb21443f2483390a220ca38dc87f0e3520fe43f883e907321fc41c47c58f8a213a3fbc7c50fed207e40f884c9023212c408478190961e0238cc86d0e311e1643687848def21ec37b487590f21bda438c8710ded216643b86f690a721d437b469190b21a4238dc8530d21005638d80148e331c6400a47158e2a0052946c0e500c24a32991c1dd05ba0e628f7c06523dd483e0888063241d4c7e0ea931ea57b125495e526b80da49aa940c6ef25011c1e3758706a33b02848ce519581424652899c06f2265118e05184628173027405c426580da0992232c0a308c909b6036826c84d301b4134426780da099a135c06d04d50a5e050829689df1acc277408f80d2023a058c09d016102de04e80b68bc71ac42f144f58d6613d2278c6b309e113b635984ec89e71acc27946e98d5e1ba2889c09f2225064604f8190886f01bc21b443980de10e28acc3f122b14c8607e922ca29b01448a6510b80da442a946d28d00fd4c7e04b810b032a060298ec5cb00651ea642887a8a63709cc900523d81ce48f20e5c38d058d07260e586fd03914c661378300a62f1eb418053158b56453a989c3b9060502ce04e80f301654c462f08414816b027414c80b4a61f014c09c530d8b520802985c5a9040510ee037843aa6131b9c29c53078b52163a982d1650b1d1f0e40f87c2a6071bf41ea47eb8f8a1faa3b2c86b0ec94c0604a80e10546010405452ff821205840a952fd813e4bba97dc11900654be610b92f785ee4b9e03692e6a24f033c2c8479d8f3a0a1a2a0c2f30ce514fe2a0853f224d1d1624b867c818f1d140634087809601a404352f5809e4532979c04f228d4bc6081849501b144ae261912aa5df040c0aec49701b10226035808900360572048c05101214bb606c802702b91d464258750a5d70a6418052e9877207c2973c60304cd4b9604c9244a5c71f54394471d80c2026c38e92c088cf028c23352e1a59e19f295ec06d25794b7e252867ca56b0f8c95a521ba436031a8f7c2db23dd4b763eb87e990da1fa296dc0a105ce036296cc31101b14b5e07f8200a5ab017420a5223818e488c0aa4469814611a2969c06d05d20362965c1dd012e4b2a968c3b914914b3e24b85908f1f0cac3c752cd894a1642965c11125930cac92252c78c3e449a233c49308cd4afe95f84688e8f031c3a3881f109a1952962c72d0f3d4b06243806107c64b02961c0612583111421647438e86031a95fc02501b147de8fb80c68e871d0c3968082a57b182421c47498e92031a95dc61706d94ae6274853aa56f01840b38154a56b188422e527d82ce49f239fc73f018d4ace309823ea563091c12c52af8dce0d9a42ac87310aa1a42956c59309654aae02c8138a5530184138803b00fd4a9e18783d8a54b1cb43d852a382ce) (ReplayFast.packedGroup 6 0x3aac2358ea4aa4b11b42388fbeaa4703442c7552180520992a8fc6cb0b1d5476a4f8598a85b1aeca16551b90be1b6a348c6912a33200426b5517813a009c00c809f027e0742a8ac56d282d474e2be838f23a5544e20584d69e27192438248fd9e423c4c0cb8e8a91f7028c05086430c7e23ec9bd88fcaa23027400c80a10052090c166550f813a0284165550d871a0274050830f059554161c7809d013e5412a85c81f24b9542678e81971d05541e2dd85d4aa0b15ec0fd81ceaa07116c312550188b6150aa7fc0a3013e15d4a7b54fd897a142c26c51a98ade1b240a7850b025a13fc8d484d8a9f715a442954f988b618a2a7bc4c70ab553d600c8029047917e62fc86a6a9e74fb416654f190b220cc2e954ef803200a4121542ba856189a392c0a301424e7a199c6bd06661b6c3928868a9db219c88747238e46136275ec19b032a3af2423c847110550eea1d8852a9d7517426b54e98dfa0f72a73c65b0cf93b460cc8ed0a9cb0bbc10f8266a9c70ba4a6d4ad395c6101456954e18d061a3427e4227844a089c35354df8d4e089c1c154dd81320b4c92e54db842e099aa6cd3270722484296ec48d07c610c496e845ca9af01941058714a9ab03fc1e98314a9a7123c1f185ed086153462f6842ea99f03840758db4a99b09c41058232a99703d415b9240a993187414b54c78d7e1c12a62c0ff01b1530e863844b21b153062518438a97f0f4c1e490a4a97b04440ed80630e8248d492287190f1610a412e487d90fa2172a5dd1230db917662dd85d8a973526c06c809f070552de236846b1d1d43c6202845b21e152d635494b3a4ce443a9f1d3e3085552c674b816b1cf952be9308544a95b118c31d54ab86c61ba2a54c10101e63a52a53c44f08963f02a52c059027d49ce10880a924e60a02a51c1db02220602a50d2830151527e4138874a6b3011c9ac549d8c42194aa4dc0a105e203623a6c44d09aa1d3404054998212044473f474d8e9a04c2a4bc5a503860812911c06324454b169628280a92b0a74a49c2110501524602e948f8bc2090aa46c05d0065522e106829f0501522636a86a6a90f0b4c106829b0505521608f815aa8c3126ca30522583ae48940ab54838ace165c41188250ff6218426c86850db55206313947f872609fc1be547d8d061c0aa3dc3a106320df2a3cd47907b9502e1c9940aa8f34e242da547784a2418aa3ac5b90ba951ce25e850509b151c641c882ca8db12f4a36546f904e221aa36c5050e0e13643fe8882a8d715e437f54698af213b209ec143003604f2a33c2f10769519626384eca8c714bca2c546187e210eaa2fc8311085106e357912c8823104400f841aa8bb200443a545b8abe1662a2cc575098e13baa0dc63d2835515e3fd882f0ba61a3426b54558ada102c2405453898e13caa28c18d03a1513e42c88450c515136148916aa8970e2c37f54498b8218caa23c6990dfd51160fd83d6a8870e4c1bf54418eee21d2a1fd18f0db550f640088670db550ee3fe84d8a8731adc36d54378b8a170c01954118ad6504296cc30925b150d61c486fe8a9315842a454338cd20362a18d26f077950be0fc80d8a85b1424a0b542b908a2162a14c2910c69509e148837ca84b0e94a0f54238fde2062a10c30f0cf9507e32d8712a83b086414b541b81360264a02541990c2210aa0bd2670db550560f083d8a8271c3c1bf5411812e0254a07c1ed034950369409409102d502e0f083d6a813218436d5407892e12dc06c54058b7618a22a4c4bf0a91500e03287dd0fb247d4a00d235001609629ffc09b091e1cfa9fec09d01e603629fdc01b04794fe602b9210a7ef016412153f5885a4b8c04153f3820205729f8c19b01514fbe16b83b907314fb63588242a7d7171c31953e985ae0ee492e87c307314f9e2bd81d2a7cb00f4220842d27c74b8c04053e1a7be42c422690a8a7bf110422390aca7bb15cc0c893db803648429ecc09f0b0a160c06c802103214f5e2aa9112a6ff02a49bf81f2a7ab03ec04853d383be0cac0a953d180ae49029e7c3cb040d4c762e6931ca79b14f42c4460d892e163a305c60b0c1a1a9a9e5c7010b214f262e786a6a77b03fc9de53c785861bfa9e2c57d0dfd4f0e07d808e86770cec1a393c187ea0fcc353520981320b74904479d81320b743ce51fda3fa09629dfc1c324214ef60299344a7770f4437f53b983821bfa9dbc49508754ed692f8286a7670bac07f83cb06294ec625f8542a75f460c12153ad84164aa49d5d1fd04ad4ea60168138a74f0f3437f53a58646057a9d1c44f01021ccc3fb84b2a74318641b651bda37a0eea9cfc65b0c6d4e361da838b27194e762af8852a73701ac06c539985be48d29cbc0d709714e5600b9210a727014c908538781ea01549c3539183ba06029c7c3b5271b0c641c1538b87220b329c4c2eb25dd4e1e1609240a70b197406c5383a52e4e060178432a6ff1cdc3be515385f2454a9bec4a108714dee2e08638a1ef43c489c90f6a6f3491c0f9537787d24dd62508432a6e71d940c152c38e5a1d3c3ab92c301014b2e075819b007e4b2a8c3c4e9230e04fa965c29d25954dc62d58206a6df178420a803104854db62ca81f2a6d7180421d536981e607fa9b3c2c50dfd4d9630c823ea6c70fa42194245848a4d860188414a6bf1cfc3a487290fbe020c9aec0070855))) (q (ReplayFast.packedGroup 6 0x111421e8e4f09d224e44a549578dce01bc03690672b5a226430c959b2b41253e0378069004a005c4a789571ca1253e0348025002e111421e894eab2f23fc72855258ace1662a8fc013000a4fd27afc8bf1139376e322952492b30e3418783dc92af11142258619082e43024a7d5f31c9d25060378941128711142258f5e928301bc034893b9bba10f46ed493980d601a4ae748bf91621b9c45f959711bd22fe45886e711ae250c49d88bf088a112c037806b1f6243040b184e91ea922fe45889430dce1abc06a8939129e053c2c48575232e255c065806b040222fc0f48f7a927722c4373806d00d238bc49d893912b2253a49dc8b10dce01bc034893b12b2185c4a084271ca125660a788b10dce01ac0348df0928714cc45841478296051c90348ff888a112c86048e186562502458c8b111461864470894311fe577c03680170046547c12189592bc640a41e9827520c1256613882732bd60f4c81c49479e8a09c479c48e1916223824a1c8ff1162577c47088a30196081c00b80232bc609c4acc95ea91ff22c4aef80cb00d2547c47f82071286385a47fc06b00d237e48e295ab238a01b40348e3700d637e400b802312b2090c714826f1c920f1c72f832b11fd22c603495df11ae01b403580170046547c46f8947238a22c46fc8e372b5618641218e2904de392446dc3c70cee46ca458d1c500de01b403584452bf63f1483e83c91162438c03e832b11b5251e065806f00da005c0118207128e1114afc907d2bea22624a3c06f00d239bc4a3894b8c2e56ba4a3c0cb040e01a470b806f1cde251c213894b0c2e25d24a5c1ef0c2e252aafdc06f00da1114afc907d1163185c45855f980de01ac2228fc502ce407212ad2a90e52095439f55f7897a135aafac61904e2090c82a55f38c32105a7c1c4f71f054f961f093e4abe301bc03680691c66409e813827520bd57be037806d00d2110c2278e3292b318544ac55e184de09c472455d580de01a473d85ed1cdd568e037806b1f9243ec19585ed21ca4cf488048d791ae227246fc0d50b1d235e30c95d50196081cad18069002e008c12195e12bbe57ac46b8e771c2e237c13795ed8cf6392246bc27111ad57ae03580692bd33e3c71481671fe5579e13981711e5d57966f781651ba95786af095e380da01ac0348e372bb33e740b38ffcabab5754ad1806d00d601a400b802306c25764aef8e371f3a1864121889d2052059c7fe83d320c209d4ad555d9abb2577eaef95e1abc2258c293894eabc3144428a8956abbf22b4451850d115137ee037806b00d237d46f58dfb1bde57762f695db84de23aaaecd5d506c2568c0358069002e008caec8df91cee56ac33d8e4904de566471455d9abaa568caca806b1f920d8400b80232b5609cc13890b520ae0f4c121901f0c2a059c45855d7884e23aa458c8991162228249dc8e51276094430b8964abab568ca8fc0d52a3e1ba2ae9ce5702d237c2ad1c0d52b46163aae7cf212b9e375c03580692ba305846f855cf80d63c840348e0c9e433c840b3816d1e0d3c8679081631ef5573612e875902b1572e0108017027d57260658207071e080246fc8e903de237aae3c395109a0eecae2c7d11111250e4ab88a303de250aae1c16702da3c2a4a3c96303de251aad1c6e72b4522c612888b0ab831bfcadfc57d082556f61598314ab770e94adcc38707b15546aa8889cab6f15dc37f55b580da01ac1d795b386320d7aad8c32b1141568e06a80cb0c2e186425c95a2ab5b01bc03580691f6239440b3900cab47032c03790cd2b5a081cad195af9162228c21388a8ab5b01a472a806d20d601ac7d980170046565cad5827304e2427c821830f048156ae44c88e5029e236aad4c06d00d238bc82e82752045569e13982712061256649c825112b156961398898ab4701ac0348fb31caa059c80755a180de01a47288271207d567e03780691ca25676139909aab37005c011824290171f9440555998c32090aacbc06d00d60ea41aa559581aa032c25c55938aa2118aac8c51311c153ce37d94f2ab1f1cbc3ed84450856001c04053ef83b24fbaac6c2d524011c5e38b8258ab170a5cac4c3192b0f0e241bf558587c210fc2155583841656061718258aaff01448bc557d803e00940158031221a13c28b0d161087555ee251843aaaf3171c31d55778c12536aabac0cf040d55ce06780cd0e2219caab8c3eb08c555be3698712aadb076c0888158aad7155c8a1556985b60972ab3c12302b50e6e38087111cba0ee41cd556584b25586ab08790aac70a0c3d295618f8a1942a85d50b0ca1557e20780590bc555760f7955ba8621b82315c49f0c560fe42325559908a2062aabd29706bd51ee1c3947aaaab271c51a812d1731554e01280170829554645d812d12114bb603592ecaa9f01b4133802901b1553642f882f0ba5552e1c386feaa87190caa1554989de13d42648414aa8f101caa2c5bb0ba5550e20285d2aa8318948f98702a8db159ca36553f8b72190c2e9847d2a7b1fc441a553b8b820a2c31a55398c8e029ca9bc8590fde120aa9ac55f0a8554ce322823105fa0ac2a98c395077954be02b80b8a193432472c844121a154b671790650882419a8fed1fd010554ae2359064aa53201427f51a9897a46a2a93c56f025a53f23ddc6d10f753b861518ee0aa4b08c42ed4ea5aa4a) (q (ReplayFast.packedGroup 6 0xf9c20a85e109f23cd21f3c21500de01a46ee83291ece113c7b4806b1e1216a4792816700de01a46ee894100da3d040128017082a1784ad08f34865301a403782151bba34cc0358f090196005c1f385a70b4616ac7b4816b1152144c28388b3114e518c4b88329109f536437f432980de3c5c79281c906523a421f3c049042a01a40378ddd00da3d0433d89471e95085610a804907ce5654427494784e623a2427c441088a3d8c42795fb1e6d213e0368f4309f309c447443e7842a11042238445009201ac4a38f571eda1b9c2d48f2701ca570c69a8d3700da3d0c7ab806b1e16017c454888b1166109c27c84fb08461b6c42e821307ce0b8c1708f6f1eb6213cacd494781aa01bc036806b0b46169c2d58f651e8a3c3479481672b5e251ca2c84ef0b221a7435086a50c221c447ae835f2b6125c6010944b0321251e0369335128e2262448c025002e17ae20a86132b5d0ca60cb8896842b01a402482151162577c29c8de2842b01a40368dd300d6372c6eb80d500be25dc6e781d71a06378c2d38de11282122421e80ed0dce0ca421384f909f608542f583e70136025c6ef8dcd0bdf155cab845eb80d201b46e982e305aa379433b8dd487cf075c063925d0f0247d41f3421580d2378c6eb86e719e201b46e98cef041608541098dd1105a21742f085d70db626121f3c1d704ba0c8c0a7836b076e07d2109c21504261c6a194c06919e201b46e9806b1b9633bc02f889112d20ca41f382e1065648d492287d90022044c08a84310bde17ac68343e780d237946778970865317b417192350fb210c400883e707ca491419783291a0f1b6c38d885c9a0705a44c4c4f7115125de2d485ab1bc6110c6f049719bb221dc388896a91770ff42db85dd0b8e25c44bb863d0ba5012606a80cb00d2164c25688bb009212e46f049098fb61f648b1923500120552024c593117612b40378069009256547364049916236cc024488d92121bfa024c4ad117601240348021002e008caca8d051c4e39dca5284e7027244b4428478d897239da2cec5bb0c7a1752024c8bb095a22c40248db30b3a2094430875f02f64444459404981aa032c45d84b900910e6e3708457017f1f9c4334049895a22c403480491b6639da024c069095a395468288b10a064ae4732853b07c20124273839b017e391c0a3c6ff079a0db205fc06b00d237dc0eb806d1c6a082c6818d0704de03ac05f8146873701a404a80971116371470181e9036622320a3c2d500be1d0492e958d0e3247d42f785eb0226045412b871b028e217436d88b2817f01b40348e3505aa01ac6fb81d701aa017c05f8491084a123473c82591ce61e243c687190f820444701855707361632484c139071e0db245dc8d71e9a12b401188bb088e2624a4186e110ce21a441387d10b3a165c2ae855f0ad6568c9fb891328ca2422ad1c0d5019601b4b0484b92b4558363f48788846f082c16a803b01ca059c03f87290e5648343c2823704b2582e2dc85d2ab470394036806b1f9241fc82b816703ae00ec105807f251a1ca41db920d2b460eecb03c2e10f1d568e036907f00d63f2416a885b04b20c8cad149899176111c2208f4d095a22c403680232c1a2624b03960f2c164fde2f093f6ac1f43cc33a90f4ac1b01b4011861327ee582e4789609ac1209c413a907f0cf64182b04d02920ae09cc33d9038ac0f111c06a80cb00da17b425c907e917722c46d984ad116201bc03690fb20fa19ec858827311e201bc6d286e110ce209c2cb855d0ad61bfc1c588baac0712e487d559b8e2222d27a6c4ad01aa032c0378f4d09723d9a7a6c4ad0882111caca8f632c063d34acd8f369e9b01b47a1806b1e1622c413896071e9a223c47886e10cee219c7b7882709220b8c8b8859cac0f01b47a18271007601ac78588b12c0e0edc47886e110ce209c2ce85972b86075c2b5928cac0f01b47a182d501ce082c138806b1e16581479395c303ae216c954878f06461ca47ad920d267a09642f68f6eac0b032c103560380da3d0c45885e11e6e09c447886e10ad24642b00cfaf02ce402aaffd0cd2bfb11048625335804a005c99a55a9ab4e56a20e2c1c50161567e037806d20ce19ecacf40b5816a0c02afdc5e12b354e560659394abf3009400b95eb08293f56afc8fd503323b32afcc19b032a3ae2afac75302a557ce0b39014abd71ac437f55cf80de01ac7be81631e4956ae35b8702ab4309c444c51f785860c524abc8b112ae36ce292850d12d1255e03784ab00d2235c73748df8792081a44ac8b10a6112c626f8530895710f4222844300d212ac46b8e66895722c44ab8531004a005c4ab84170bc2184c2228443095612c445880691c52225446f495f81a636ca44ac06900da38dc0358df90e0223848fb87112baa257c44a89890e8e1b840eb8867104e54928fbc06d00d238dc105806b1bf2017c72f871303be0cac17086771c9209bc44791f692af111422188b101aa01a435988d71cae237c2c494590aea1bfc47095b512ad1d1e03680691c6e017c73d95d505c61d1a4abc021002e255c09c4f5f878a0d92470c06d00d238dc0358df90da61c2c368870f2baa238472f4db3878a0ed24abc38f06cd253e4a58dcf1b5e065c6e6494b929636d40cc8dfc9297066c0ca8db291af14e4458c0cb00d2235c4588f5f0dce240c4a7820712ae) (ReplayFast.packedGroup 6 0x5244a08237088e25ac024806d0046039c2128ffd2bc64fdc0eb9029007609d403f872f0f0207cc0fa83b920e60e241b881c51fba065c76f44258292250411b827305aa111c0128017082a19d430985e111d6223c21285ed204245c482c4d078882111c37f892f1b3908de10a84f902922504037806b004608dc1f38d07089a113c8758fc327ee05acad090529a0f01bc87d844b1a0e43b269bc2db0e3d08de4a0814900d601bc69b8fc509f216ac80e816701ca01b483e8049046e43b401e8db300fe09cc33d93e09b6701ac0378fc50b5640740eb816701ca01b483e80d501a6017c01287290e5e1e040fa83b70cf642c416a885b07720c8c87183b5267a160c87f93ff08c643e211bc14900d601bc69b8fc509f208544a085ab203a059c072806d20fa129c01183fd27ee114482a87e1007609c410592a9105e1cac3c2867b216208dc15282329a6f13e42d58d372b5a567c44c4d7f84e24eb269bc941089a13e410a81490b56168c0118d371afe4fdcaa98d350c3223c4ac888e49aff039c33a85ab0b460354037806d00d6009480a8fbb20ea3664877816710b60cac13982d512d21bfc19190dd1df6257c01b858306de01fc231908f0e5243a431093529a6f19d433d806f00da01ac0118d7f27c2417c7d3900521661bfc9fb955302d603940eb82e3206a186413893ad0f1e0c8c7af90a49a6b0bec13995f09283052427c821500de01a44a08d351cde39b42248d071cc134d60348d351cee10f46838e669a6b01a4221843f1a0e3992699c87d24c5341e44689778b6a57e44b5c021002e06f409c496580de01a47288e57088639524a0c4f9029201bc03580690b5625047288df11cae340c706494189f208540a4804912d6168c037806912ca25dc4a089691b8210fc6df497780de01b40348025002e008c497841512d237046dc867b0cea4fdc3098dbd1b9257746db496592d616ac037806d00d601a402f8025002e008c04a89651c6637b4704843f0cf619d427b816903ae037c7188e2d1c7210549fb82d90922186470d922505460c8c997921c92cb25ac2d5806f00d2009400b802312ee10542e889651c22037c9fb867b1c4a3914105804104de0a8c16a8235060233ee3c287ae92cb005c01284150b56008c9fb867b0cea184c6fd84f712ca0254034805f084a17b470c8e4b1c56075c06f82d504de0a8c8f549778b5601bc034867b0cea33ec4bb8e610bda39a24bbc06f00d210fc4bb8e4499f716ac03780690cf619d467d8e4319ff10fc7224cfb814a0254037806b00d2017c16a94cf12ee39846f98e0f1cd213dc0b481d70922488c4848011086125de03480a5299e01bc0358023087e010c6fa8e1102d2075c4bb937f05320a8c4288e2492ef01bc0348021002e064c0cb81411c024f5ca34496b81aa16ac2d1806f00da01ac034805f004a39bc6848df91c6e385c0eb89691b8e025406f896b1cce19ec33a8e492baa39ec16a84910e921f14328861d08ca11c473a496b80d201b471b8025002e008c20a93f70cf619d43098e291c925754aed49698196005c42741c58196005c0e2494180de01a46848cfd087e33e249ac26f2b1924be01280170d661ac420b488d804a005c2758412829313e42d3821509f225040a485a1125e10f4034888d12ee393a446c9350042005c44649358042005c359813e925f13e42d08215128201a401080171a0a3954446c6e7111924364868e729227063418c837e921b11c46e24149928201bc0348e6d121a05244a0806900de39443738503125e1aec36d885d100a13f426189128bd353842f84149928201a40378e510dce13e42d48e1101da01ac6fa81d700da38cc67f8cfb00be160c699814912d225ac35b926310be217488b91b70e060b84195848b248a48d40078113022a1e2c42a85e904b90526034894100de3944373892f00d22504037806b1bea140c0368e331ca213e42d48e1103ae03b4373858319e21aec36d885d222e01a4037806d1c6639440a482e105aa396c94e8e44829301a4037806b1bea052427c8583042a24d469980ed0e06122c6834d3380de01a404d80971cd6155c7004d0780d201bc0358df503ae017c063876b0a7a01a4037806b1bea075c01080170272064c0c1818d1c0133c602f888b116622a445a86bb24c6217488b8805236e1c0c27e82e10656122c262921e928313e4037806b1282112c22085a71f8616a480d81671139250610a84f912822272677d00f088a40324c2d015088a405a4bbc4e92b9525c6012801708252506010801723c201bc0358941088a3eec2d495f29283169c7df85a902ce405a27cc8d709f11e36138904289f313e402482150f1a1114223897112ed1e3627c8049116225ec06a806b00d225046fc878d130a25d44b1858f09f6238436d806f00da217c41788bb0cc218424c2c42712c51e3606a80cb00d2399c21e878c92ef1104222806d21e641e433d894727bd23de1c888f689f3235c037806909f2250473744f989f20354065806f128243b4225960289f30124458897b09f208524b8c06d00464fdcb0488e892830124458894112f513e627c89418a26258a27cc0d5019612e40128017082613a41f3806f00d2008c73793f709f20ca21f3c06f00da41f4af7907a865341542279052842b0124037806d00d2009400b82151e8237741948f671282)))) (q (q (ReplayFast.packedGroup 6 0x22dc2da88b91b72064c0ca8dc119e248447ea4dc180de3bf47008fe89b7316b445b8593057a01240b680e5007201bc03588971b823f0c6dc81d71bbd370615e804902da22dc2d686fd0b6a225c45c859301ca00e4037806b19e236e403f872f0f0207cc0eb81d51ee136e61c7839101a6032c7254cf18a0601bc036806b1b7238042c18edd1d4e3bc40eb86e719e122e615e804902da066c1c58896916f16b415e804902da00e40958969117237d4052819b1b82072473584ad00da01bc83d88b71ce609cc72382bf215d37d62d6896911720124095806f1bea07247ea8efd1cd312b44624df591721bf437d82bd009239a473984ad11d234d49d38df49ce701bc036907b1fd2414c0ca8271071622da45cc2bd00de01b470088b91dfa3b742568e73128e3ba2739c06d00de3b7437e86fb01a6032c9d388e9062a09c415f8ed492d316b415e804902da01bc86684ad115922e6024819b1c02370415e816d007201bc73584ad07160e241b988b912d2424a735c1d701ca034c065937f118a377c14c838f1c970c547238d349b830124037806b1f863a9c2568dc09c03032c00b81b71ce537060cd838b118925a614e829f1c0116b6037806b0b5a075c0ea81d91ee23edc1b885ad03ae01ac0378d47057a01240b6812b2b2a168c6e0896903a6225a2d6c0d5019616b425c4e018dfa1bec0378e471c5640d26fac0d3019647da69acd3500de57c4453c271206916b615e80491bea1dfc70088a70e5a05b4072803900de01b40358e4b1f2e35b408492c30b5a41f2725c8a702da03949548e4b112e15ec4b445ad8b5a25a2725c06f002e008c9f68d5c9c030af4024816d025638049f38dc1112d380615e804902da039401c877f0e5a01fc3be873700de1bec37e8e0127e20a64acf8e2b1c8e34d4af892a92069391e00b93569c57034c06593a706293806037806d1dba48f433d8ee89beb164c15e804902da039406980cb00de07cc0fa819b076e229c7ea8dc107120dc477c83b9062a3ba26e0c193004201bc02488a71faa06442b9819b00de348c37f48a783264e5215ec06f00d201240358cfd1ca237d408482bd114e39bc7008e1102c2075c0aa87570efe38ac7238e6d0b5a392c06f8dc09c9716b42c9806900de01ac6fa81d702c233f40f9819b1b8325a46e04e478b2601a4037806b1bea075c084816102aa1d5c3bf80cb002e03b47234e0180de01a44538e6f00d637d408480d501963b7c70084b91cd93806b0283b700d201bc0358df50792396c0ef806d1c660f4c72282d5065605643ad87c3073a1c0472580ef1cd6491488280951c0206b46e04e6bab9201a40378cfd01aa121c735858d0a9a1bfa785c70107693b7e0378069114e39bc3738e4b03f60db2725c0cb2619229e034806f00d637d40b288a8857b0124034806f00d637d40958025002e38ac7258e6d114e39bc0b285070892398478485b51dbe3c2c72d82bd1c0236e471fd45908250af6034806f00d637d4084806d1c664f4c3aa91f91e6e488417080cb002e3d046e0934101620af471282991c7e082c1404f41807e06640984f3780d201bc0358df50212064c0e08131007e3702785c06900de0dc4700806900de01ac6fa81090196005c1c492411b8200fc0cc94a302621d3c3b44edf9e1201bc0348ede9e13009400b85790825229e034806f1c5601240358df5114e05842d48e10914f38ac2d488a69ceb1bfc1e7836c914f38ac4538579009201a40378e2b0b2638447258e6d01da39d476fccfd0dfd39d6034806f00d637d40eb810900da38cc73a81f30efe1df43ab876727a6396c1b8931f1c0139d60378069033637040658017032639ce1c480b09cd3005c01193670479229e453806f00d2009400b841308063982725c04900d201bc0358df51c5616ac70881610256169c034806f002e39bc28985071166229c2d186192a91391e0f98193033648446e04e398d4213ca715c06900de38ac72840bf8db602fc2294e2d8a1a144c458897a9c5701a403795df261239ba707c06f00d2383c70a843d1c2138661bc8dfe9c0701ac0348df3087a37da6fdd16706d93796195885a9bbf059c9bc807e9bbb19ec84c4dd98c2656bc03e95d711c9373606980cb274e4f1c18a4dc98416095a6e2c1ad242136e60108d07871606424bbc5b32b2925ae6eb8f55088a3d5a4b2c025002e1394209495f92be394422690c092bf111c21f8e4e92831aec36d48eb83da167a468c0e704e60b5439f92230e52000c03f488d80de2594212c425088e13e622290d8884b433c11bc44f219908566d1814988963662024c21509f205244a08237088a11042238425009219ec4bb90f2884b22342d190f28093250411b821509f20524683804912d616d2024c2150292250411b8d07088e1104036806b12d6012480c90c71f8241e49ef80e502ce075c42d827305aa1e3c19190df12be1c441b8836f21ea3f9c84884910bda025c0e2c2112401012610a8149128208dc2238d0700da01ac01180491f563e749fb82731f1e10940e28ead05462342212c021002e0e4409c4049842a05244a08237088e25ac024806d004a005c011842520c240249fb80e502ce075c81c803b04e2082c95487290e561cbc3cd87850f0207cc47582991b6708d42e8841491d701b483081c51dd6065c7ef8373210e0b6ca454425842a) (q (ReplayFast.packedGroup 6 0x11040369065088a431439887b50e521f4c90680d300de01a401186750cf6432484c84910bda0b6413983010e3e194414c94c9211102d61ff83290b5202d403783ff00d63ec41948977219a140c0369067116212b44bd82bd07820e4c195835512790f06037909b03c242ec1e58949078249bc37042bd857a01bc05a83ff065225dc86684ad00da251c8334329857a01bc05a83ff1172109205ac3ff057a012406a80cb00de225405a83292162113c91590ae865302d43a883ff00920af401c884f02c6042419484a907ce48f439591f9116f032c01280172422104c0c988b691db009400b88e79c7e44d2194c84f02c6225401c806f11ce0f9c139923d0e561e14afd832911da3bf42278efe91db082c0128017054636ca473c12b00de009400b8413082a19d430c94590bc2177489a8d350c66239447888e711da564422d90f8909f039c01c806f00da01ac7cb8fc504e6113c0b88fc300fe1cc43da84a91d4e01ac037806d1f2e0b540128017082a178418082a31f1512a649780cb002e4efc42740b58ea2012415e83ff112a00e4037806b0dce57ec69a84a902c601e47d38f8b1aa63edc6dc8ea7272a02d40d6810b1ee136e6035806f00da058c7cb8039019635b40c9930c9adb082c16a92171a460edc39c878b04ae0c8c1b340b580d601bc0368f9705aa032c00b93951ada1db43da80b49adb01ac0378193035a4e447b84d5380d601bc0368f972bf63e2c10582d50dce24bc06583c91aa607fc191819304ae1e2439b8d230b5a3a9a691c2a3015112a615e804907fe225403787512bf634d401c806b1a4603a403f87290ea612a4ad28fa702124f4ca5f8d6c895301bcafd8895007201b482f806b00de01b47cb80e91116017c69a807f0e5236e483882d703be12a439f4db9879235b62d496049aa70f241b34d2380920af41ff806f12ee2254036907b2b4a42ba3a8c3ff057a01bc45c87510dce14e415e806f07fe22e43a88215019616bc37f83cf071607fa4b4c323255d23a60fd9550917316acaca489582560f4c33b867b24f203540378025002e0f9c3a883fd08261054a2c85e10c26177423183290c6609c447688e708b643dc22790f88ea31d44227844d21d51d46876844b21f516b6065960503fe16bc9dc43ff857a0124037806d0b5a40347fc8751200a0ffc3c782c11fe209c40658017242201bc6a980d51b9a15ec25c88e9095a406a3c7c0cb002e49021ffc06f00d63df4084806d1ff204acae7803900be009400b8ecd012a03743c788950e7202a414c8e471fe24aa4105872b0e3247e41ff8131202a134c20948958f1e01bc76680dd00d63df4084806d1ff204acae780390e5a1d3c95481311fe2134c99a867b202a112c80d478f80de3b3406e806b1efa04240368ff90256573c01c80d301963f5445c901303be0b8419593d30f1e1d6c13887c31fe20e641db831505320acc44a8ffe9173034c065806f078e0de47ff92a1112b01b40378ff904220b6c06e809500be009400b82810f3e1cb400a92a91fe20ffc98890148ea30124037806b0b5a3df4084806d1ff204ac15e95cf247a0b54394879b0ea64f4c8098751112a3b347ea8379292a3ffa44ac049057a16b40378751032604acae7806d1ff248f439887b505aa09cc07380cb002e4bac058475180de01ac7be81090256573c0368ff9247a1cac8fc80390262134c4b88403202916b602482bd007201bc036806b02da16b445c8751112a03040eb81d91f623e5c7e18fa70896113c91e82731f763f14394872b0dce48348fc897109a604c4007810d04ae0ccc4594895857a01240b680e5007201bc036806b12d241ec7e190af021248f413987291bbe1d4c2c988631c5a225487d4969857a01240b680e5007201bc036806b089612b40f9877f0e5a1d3c03f8d351a4648f47cb896920e9348e037806b21523e9c4b4d335021222de26981308ea322dc0378db90ea236244b488938af61bfa3a8cd23095a0af42258db9117222dc024816d01ca017c6fa81d70ea20f1c0f9877f0eae4d2c4364751916e36e415e8d23089635b40248df5021222e40b680e5007204ac069806f1b820edc44984d30afa04c40e9874b0ea249c43a9872f27a64aa4824489380920af4691844b0b5a22dc6dc8d6d1bea04240eb816d01ca01bc02f8025002e19dc209821521ba43bc37f82e10656122c2bd921f095a224a6b6c06f00da009400b8d6d2b8241d26fac06f00d6009400b8d472b823eea6e0c16d01ca00e403781d724fa07c4946832b0efe09c486e874f209204c426993349a4736e445c88b70b5a0af40248dc100da01bc83d867721fa0b8c6914dc180de368c012801721f6113437f95bf21d536e645c82bd009205b444b4d2380d601bc7e1806d20f605b40728039002e008c44a92a920a608f414c82c105663bf49399092912b075c084816d01ca00e4395872f23f21e0409881f309a6164c44a48b98b5a0af4024816d01ca032c037806d00d6005c0c9819b032a348c83d8fc31dfa3fa40eb80b1053222e491b82b720a6424c954820b05b64b1245cc06b00de3f0c036907b215e22e491e82730f1e1ca4870879b06f2524c8494d238092064c15e844b089e066c45b806f272a3bec6918eff19e3259437f48b980de0b5417082db214a0de484248b78b5a0af4024816d01ca01bc06580170dfa) (ReplayFast.packedGroup 6 0x140c02f8045041609bc478888f11ca0b54213841f0d76096436d878910ba1c64402810f09fd0e6e05a801701a63c24035824d009204ac01c84450dce0e6c7bf95c3002e02d4035844501a624bc12683c1028e3ea21e0c01700d602d4222806d2b4a3e6a1cdc6e700d63c2449795fb1f1a051c7d480e700d601b47cd827101961bfc1e781ff0b5a064c6b68eaa81a701ac7018441088a3efa00bc0b500de034c00b839b088217ac3a883c10b5226121e0c75101a6093405a839b0882111400b85eb0dce0f0403690770092058c02f83e7215616840a3475191ae034a2f5c0d311ae169c069439b802e034c024824d0736058498485a70b52383a1cdc0d311ae034c126839b0dce22ca1cdc01701a6140c05a8049025601bc03686d9115256bc29b84fb0af213cc36d869d0d42217430891170c921c0c33088b4802f034c281824d00920ff400b86e70bd60584459839b01a6093437385390bd60124069824d0dce05844598503016a22a427d86db10be20bc44c8f090dce24bc1fe8dd9115e376c6fd889a8bd7034c02480b5002e1d442f588908ea3093406985a9125e1b9c29d95c90ea122562b084bf09ad17ae06a80cb00d2058c1948e14846b44643814017816a01240128017046a05842f54783841624d211ac0d3049a08d4984475189ca1bfa11ac235016a1d442d480d28ea33c24222892f019601a400b8db5248244b49084235816a1114069804902120934034803f12e21d4411a878308da384a3c1c52f09ca24bc73a423589ca009400b86e7082a08d4afc4751912a009400b8751082908d62e88095088a24bc03680692b9238242f081471c0e382c10582d504de0a8c11a8783241a535c2108258912b034c2d480d3016a25c4297802501aa1394222892f00d2005c20a84630bc2381c05a844500d201b4704820b01c6012401f80a5012a1224126812b028e155c2c18e0b129607246fe82d5119a233c92594bd111b0e54699488b8e421b82436d49f0b3d213e2d393cc8ea302d42568963084e184c4ba47478aae064238fc1d701d6488a255c23d0bc512a635986af0a610ffe32a83c71e150af649782bc87cf075c0728109247a09cc16a87290e5a1d4c9068863084e108ca0043c1925e366a197c4d10d4d034e02480d302c62272129c19b032a3afa069c04901a602d40b2898881a702d412980d3084622a2069c25300d20124197888b1c2e01b471b83c106460cac72f80d300d202d473b843d095a399c4568f090b69034e0eb806d00d238dc06a805f0cf6392416a80eb018e1e0406986750b1e1c043a340d381a6032c034859303ea07cc1db8193032a0ed49ec8e048783222c0eb80690212017c1e0921f01da03acaf68e76865f094c12680b5009201a445c8e77087a122473383c107ce3c2419784a90956077c1ff8e5e89570424034805f02a6487c3aa8095000247e445b8dc6895301a468480e301de371c6e68e4887ff09341ff83412b6a01a405a88b91cee10f47338049025603544b88425a8b216421ffc32f04a62282197c323049a0124084825300d222e473b80b509120cbc069806d1c6e0cac72f83b507ce10f47338f0911c24cf4095806f2b5e18444b886a109dd0f9e45c80691cee255c48d43c180da01a471b82d505c6392433b8e7a865f01b40348e3700be0f4c1e48e491cbe0b54077832b03be222c90f425380d202d402480cb02c2385c1298e67087a39dc9b8812b2b2a16c427a88e884a701a402481611c2e34240658025002e094c10095c92b810b0e34e86a506bd094e024824d00d2058470b8d091e12094c1e786fe84a73c24034804902c2385c06581ff071601a468486fe849b0124034824d04a60b0c0b181651cad0b0e12980b500d601a46f884471f69094e024812b049a24e406585a9040e22fc29c424d849a094c03480b50586395421e8e4f111a140c0368e2f00de01ac2d484ab116225ec197893d06aa0e4c69989810e221c3c72c835b0bda1a8c3088974865f22c44bd806900d637c40368e2f00de0cac1978e4d1a661b6c4c0885f0e221c3c4178e590bda25d445d8610849b094c03482c31caa02d4244804900d637c4084806d1c5e034c065805f1c1a222c0eb80ed095a22b41e0875727a621b47268323049a031c3c081f503e60edc0c98195076a4f646ff424d80d201b4717824d11310f06034806b1be2075c0368e2f00be1dfc91a81f305c20b6c0ca8e4d1c3238f2161c0d5019612e42d5806900d6094c6f880b51c1a340c2d38e56857b035406580170972536478486fe84a7094c07280e701ba02d42228441057a427c84c8ee70952400215ec67b04a6039406e80b5088a032c0378017111a57fc6c78ef519de259437f82c3267d094e05a844500de01b412982bd2bfe41ac95495fb20850af60248253016a110403682bd20ca48f46ee42bd809200e4129807f0cf657ecad442538e560af412983c1111a16a402480b5088a01ac7d98109111a24bc8fc8039004a005c20984d309ca04c40c9954b22950f0615e88b904a71ca43a9872b009200e405a8447025601b4035805f11160f9c1e090111f6a41b4476886d03ae042486a848d07c6094a1f3c04900d6222c39487530e5602d4222803900da017c8078fb320d621b40eb810902aa107c211825384a61c621e0c0d501960ca62d384b884a7094c39f42bd816a))) (q (ReplayFast.packedGroup 6 0x192c768524b84622aca436c1ef10d948f63e8927ea46f1f2c3af817aa4571ab4a755225a342505290ec6af2a954866401876302e9485e5ec864b17a148260f681e7138947de90c8b0ea25f12ac89751e1906655128d8c6b90db946be253919d8c9219f28cac055017145ee205863f0d5a21d44298e030fe220c4240829f116544be8978464a297142428d8caa895700c400f84aaa25f035c06790f4a23b16f43258624a23716ec37694f0a233029c2405105881602d287cc38706320e841bf50f78c86191c5a450f5862a3b72874c0a721bf21d43f8848089570fe41f584aaa1bb104c2f14a6b8ada15c42b48a6aa19315c45384a4b8ae2292a859c1ed256942ae2848ba4877f1de43e881ed071245ac1be817d0726503c1df80a505f60b2a854c80109b938b6a2b8e2ca14b119476ec4931db9427e2568db4a127124c23250918816190c02f508fa8ba1372844c40b2bed42161f8849b08c941c69588888a0bf06449c750598c7a20a2824c17d0a8d409e0c8916aa0331ac4a1a50178dda16ec31e9015a2ba1752809c097012a2494a7285ed1d614016051910d09da13bc1f581350065400636091be8667053c19949fd9ffe319c29589fc9fff149429489de9ff307b44ce4fe9a87e16627f3c0a309da13bc1f592fa9fbf1adca044fdd871a4d6a7ecc843106255127e1c11902713efe35486ab179539a61ca8e689f6f1aec6f94fa7805e3e5e00f813e9f1b143c6404f8b8c7a50127bfc36d1ab13df636183950e093dce08081ce9ee34b6433e4f6f8986320a7b6c80110693d7e36886109c97392c4414f5d823e064271ec6eb1c793d6e2848baa9e9b217c3704f4b83da06a27a0d44103513cde3738e0c9e17053c8d84f098a0e2e9277cc4bf1df2152277ed1170e0d3be68d784d69dd3530c72b48219026208236fc12d0dbd3b7e00f82429dbb127c33e4ed5861a0b3a43ec87d0db53b4621385f09d7f08642f14eaba8721b6c35d8bae9d4f1c1ca3795249ceb101c8c54e738a32141462b4e6b8d6e1b045d64e69a862443a725c86124c538fe35486ad173d38f6414885f24c538b642f94389207005c4814e2b8d6e449270cc6ab1c05068e0f681a29c2714642828b829c1f07bc4c64e0582320502701c6ed0c7a16eca274e018dd637f635b94169bf7499c3704df7979618f45ea4df58dd61bb45eb4df38a1e505a6f3c51b0a3a27326efc5712a713776294955c9bb301749884dcd81be4dfa6e0c1dd24111e760ee879c914f03a4453414781d6051a6dcc0e92b1d36d6202953e9b6703bc182439f85ba0e7a6d8c2d325951c76074871c916718f445948a9813a22a26b6c0ff279d354e31e95469a6b00eca664d2389225342681c2eb298933ce2bd93dc99e300fc9f84ce78abe151a60bc2dd05012626075911c930b123488d498185be305a43fc16d10fd21e601b887890ef1aa443b48c58442231244dc05d1135176631e85d892f7047c94b4977872a21324bac56728e525c607b94d892cb03ec0454963870e45ea4abc6a9225d0e6e2fe839a929318b48ce493d927a2524920494ba486119426383eb09e5252600e801f052e035c23249478bda1c5a49ec0cd019e0a5c01884649273129449ac2f301b124be43086dc9237085c13248f786320d5a478c52f0dd123b641885d491d308c446c48e5875255ba470c2310c8a51d246bc2e904d5233e118864504f251d43cac82f0f292336016801b0485231619c8268917f085c13448bb81ee02da38bd51f0e2d22e625287110b1922de1089568916b01640a048b388161762129c2531da23f62457c57909dd22b636286bb0d82339a3c7c0370f1d22a603480f122a5229e22785950965228610582e104ad2276078934291370acc2f08219048108d635b823491330ed41c38382912f1804abd4891843e46523c7c0dd294201fa3a8d02704e6229a2f5c0f9011d16b624e85570b1910865048a19046228d220fc0ff03fe081c18a83e78af644b21e0c291058d0e6e34d86950d42475415ec2e904cd093628585110a2e324a06ad16703fd034e0479179019e007c21940b58c86174a02fc6b90b72553436e40498c864492022c5ed2b01005e06a80cb00d6012405a8017008a017c22384451f9212e4035804500da005c05a804900be111c7ce84451f9219ec7d582730b563e040b6889880bf01ac0348df9088610fc6fb8df3057a19ec6d88def2bbe01ac0348df919e616ac89f8de92bf605bc0cd8deb112e0a8c1c8889a808b09340228017016a0e6c220805f01a50e6e034801700d633cc1268045016a034eaca8cf101a509360228017016a0354065824d07fa110425c8e02849b093402295c900d601a400b80b500920354065839b1bd237cc1e084b91bed0f06034801700d6093402484ad2bf637ac1e08def07ce36c4700878f1bce0e440ca88c487cf12b4024819b054623dc73443c18dfa1bec03580691b9a38ac6d88391033623121cdd5c90dfa1bec035812b00da00e4222959501a63e6cafd8f8d04e23dfcae180e525521ca4395873707363ea46e68e2b1d560a649f8439ba41a01ac0368f9b04160b5412c8421028e3aac7008f73012e042ca6b41478336348a02fc06b125e3512022c5a7002e0e6c0358069016a034c02295fb1bd50116035801700d20e6c12680b501a624bc78486e70092051c6f7806d1bda) (q (ReplayFast.packedGroup 6 0x594e0b08598aca31aa4700523d83de48f437b564f90261512b26c1ef2a39592e286852713d146ee28c91bb23155926232801f2c8f04fc0e85639831a15dc1c59638ac8b116c2a35643880648aab20c4d92b1e5472b1fc33d06f958f6af7855aa8cf0e0ca33837eac3b0074016961cac7700b401884d0ac1356fc0c69608ac731a9426794d9003a5872b1bc3af2b21571e17e95c69be72e745ae8b930dda37cab1ac0cf0b1d2086b1a8820ab7f0e94adf4ce98dd61bb467456358aee568ab19c49d08c958a6201918aa9db1bb441453399c022eea894c2192b812086b1895a5049a2084894856929da2e3c5cf8bb917aa12fc22d9338a9db569441091292c620934afc8e3f2c5253b45b08569296553b62b496312bf238fca7694b316b553b625f84032672225422d880129da2da2b14d5a5104244a42b49631049a57e471f961fa4ce443c5ae5129849a2e1c5b18bc3172e44a45d8543d897e116ca07c5192673100c25684d708fa46063f787fea253100c35e943d1129212e2018894904358c4ad2824d2bf238fc18c838b230256040be88210ada503c4258bb924ce58a2425c56d2c6257e4894884a90432e045ca8b9d10422e5a8c0d5a5049a4ce471f856d2c6257e418c88751052206c42f91812c522ee28c0d631071658949a1817d07fa587c8c085e2ac5315b45c28403239e48acb148bb4ac6318fc3238b0aa81f15b45c38bb1168a100c9a15339ab4a2e545ce845b0c26503a425c4bf109507460e6933903a158be00e80310825588e3fd88290dde1a24376962309ad58b61d7956f2c57199c2c45629897616faa44c685245516fe35885bf2911589e2b48c4499a31bb46685625897e15125a2c63f0c8e2d12b11c40318c542ae28d90aaac431bbc3768c88ac3f1a8c2e294d8ac3b04fcaef561b85fa0eeab0ccbe90a3e2f82b0bc4bd2455228e00b88a29df3158477c5615a34e0df2126d6151bce573c4f9824d19095856b0b90ab2c29585e63f8c930a263112b0acc6d0a0e32b2b09cfb520da395c85090111bca42fa607c6b70d7a1ae46075611a52e0d52b07cbb90a1e2e8ab04c3a52bab57548d9482188b612b44105605893a490a199cba517862d8c19989c4ac072eac4e58b692bff130c8cd55fbabc62f0c5d68511139957e637786ed176d57ce35e86bb16bd20862af85971042151aaf8c53909d957be24e858eabdb57b44de8511170557b6293850d1381578eae789f4abbf0e2cae455dd8d5237eaaedc37f070202848d355d7813e02841c055d5894a1622ae7c5290a1e14944ed5513871656040c4951293eb27d428b852b18a127d64ee851313e9544e1c592972a25469e18f8321006524f61c591a70702033449e8207039d56fe1c0837f01421a7cadf55cb874a0f5aae4c1cd03a203cc10355c38dde1bb46674bfd8dde1bb45fe55c185ce0a5aadfc3a5234e0e04adac2f30e25544e18c83af0da6544c1af51fb81ae16224a4c37d12921a9a098c13123f607caad8c3eb08c956be22d8ce696ab18fc3238b54ab5b1bbc437881308b64422a63c52710d952062de864b2902531aad4c63f0c8e2d4a984c27f261156962be95a3871657aaad0c1f707b1567e0be837eab370e8418c9556a97f05f488f4ce78abe339a6f9c6bd1be5339e376886f102621644228ce72a6a05f434686850c5246fc13f94be97f3158c5fc5595a2b608f2ac8c6cf063255761c5955c99a31bac3778cd0ab1f04ac0f081ccab030c641d7837eaad30c641d7837ca6871bbc9a1555d86fe0df40c488912aad554e40b88092335554627e95499012205aaa3c64310e9068e2b581a2aa7f143c2928c569d9b079c7665539872a1c1a661c5630ad2330aa92c5c90d4d547e07a867caa33158c5d8551391220df2a75d4d90d3e18449e3889105ea0e02a6cc38306fe0bc414b54d79766157c5de54d1a9a228cc2b28bb0a9a3157c2b58a30a99f1aa4a598c0a980330042af8bfaa99b12b42cb54c98d721aec65d54c38d52505aa5fc393070152f6466905ea9771a8c1be54a18aea131c276945907d6527e02d8414a92b08c455c54938ae215a4545548b81d61e0aa41c395221e217488b884c950b15a45424a4d8ad215c452654738ae2284a542c57115092a362b48571151951762b485711465513e2b88a34a88715d4263805d00b213caa20c8171106339ca18d1cd02fa510aa0cc5631919505635783190d9e1a9a75fcebf052d503e5d08aff1736190488e5409a486455c249849f284212aaa02c4c3164d1c8617d87210db950068c89438a7ef0c641c253f18c7a52ecaa251f38986321288ed11d23e64d2a9f6c6451051354e2038d5327bf546441a52cb8dfa15ec96553dd897e4f6625e8ca8a79f4574aa253c784ca18429dfcbc917822f3c84f8b8ca773217c3fd95129d7f171475f53ad8c864e56205922aa71f146420384d6a6ff1ab4894537990621f2a9abc64110e94d4e0be827f07054d2e32586bf0e054d0e25f922aa67f102ca2b533584624492997c40b23c347843ff84d6a6233b74921530982fa0e0297dc0f301614b2e0c88382a58b04b44e7505f8322417c1c052c384fe3e2a95cc7831d0942a68548834a5630c64a3d83a10d9e0d844488356a53b0074935528d8ada1bb48bd527da8321892939c5b90d724492938c51b177d3bf61bf86db07263bf442e526f8b7a) (ReplayFast.packedGroup 6 0x337666e8cc90cfe337c65a960f16ea520c5b04cdf99ba1c04664867f19be2e542b68b032c1e59c266fc38b031a519a66ecb3f199219fc65a8b032c1e15a4b384cc9999219fc3558bd522562eb266ac14f1ef533260e8867f177232d60c6838b06fe1acc263961d0e1e537a655c50f281930262ec845b105a204c2a34a01898628025a4c23115cd2cfe0e88b4307162cfc5d0851b17ae4b0c5dd4b3f96862f5c0e88b431742146c2b3838b031a0e0c13f85770d521bb431e88531c061ff422c855b097659020e8cb430cfe20841c58ce903a2338c66a8b4b192e337c2b386410d5a2cfc35283170d460c7c18c8c090d8620a44408b49199212fc67392c726112d2660486c319be0e2c0c685770ab64d2c3818cdd0c924214a754b3f83a219fc4108b4319d2338c66a8c970d5a337c5a586410ace0e2c4148881167e332467393090c3e599c65a4b3f871606341bf83930e0e32d20e8c67f178619fc65586ab168633a41c581d116922d5c5a98b3f0b76339cb338b36969319fc5ea867f1692159c0e8917b177107460e88b431be71a94b0e41d1831a0e2ca6c801d06fe0e4c33f8cab0d562d0c6748b490ace214c3fe857717b20744095840b237e1a1426d4cab8c8a18f45a94c078ace5894930884c969319fc5cf4b43acee37cc5a48821191e2d0c66986410dda1aa4a9a8caa969359dc6f988211732159c6038b490dda1aa459990f72859301eb3b88211be62e6428d8567071659f466396732cf24ee460356798a36159c35490f7296559ce663851b0ace1aa432096792b0205f4a1694170d0a59cc65156798d52159c320851b2cf159f61c5818d2b022f24b3dc6a90dda1904b3cd4b316c959de6f988212ceb19fc5e55673a6ae206c2a256718c8a1aacafc94b316c13f667ec9644a95f03bc16c91eaa92b18f4a4a9122a7730e2c9dc4df39be62e5ca5786ab17822e94376863d2a6b15b4a1654af8cfe2f0a9dcd581031a58b26f9c82121ee37cca9a93b92c5a52bab37d4b316d152beaf993b92bf2146c2b394aea7730e2c0c695810a36159cb378b691756443c25e93b8acdf1bb41c5818d2b021aaca5995c916bd591e5868bb922f62f52a9acdf30cfe159c5d68de717aa12f49974df38cfe2e7c59695352c5a37cab1cd62b0e2554d6596838b031a56046f9c5691be52cb6322863d165937ce3558df2a2471b6c8919506a95f1aaca0b53cf900a2172500c6c9029e2802994c6692342568406c4a019402151295fd329105922c6adf961c8cff22c433f8821177922c633f88b1178145ee376917a916322c433f8bb1174a1aac8954fbb8d82130ca5791b695db158c5764e7381464afa458c18d071622c4adf9646916315dc0c6867f0d5e0e2c73984c729fe156cb0e86cb2c6e577c458815f29be04dc5d289c516c6469c0a783eb07e2185c5c38bbf080a109c7dd4e73a79e58dc2bb818d0b761bb4355867f172e2e947398b63138a1b240a784bd0a160c5c42a880709fd19feb1c92b1104219fcb3795351765591e1c5818d0aee587435284c72113591ca6c467fac721abc410867f2cde42242be954aac07185c5da50898dd61aac958838b0ad243dc4148853100e1ff484496030d5656bab37d6390d5e59b62bb954a8cff1aac33f8baf17ae59b48958bbaacdb2ebc5eb863d1bea587425d84c71742159c28293948a3314645c2566b8fce20d2a9acba717922d944e384c32336201c40a845b2a6942265d18b950a0a4222a3ed47d0c4d58e6b1c867f0b1559a617e82aaaccf157c4378813105222043608707250214fc1c9817d062e0dfa8bdc45b22f54c26356882926122204a3e53098abe20a44378881102620fc38496250c4e0e4c984566582c63eaa838d0710e0d59162dd8626ac7319fc9e7d3cf2c39537ea6f94d8ac3b15dcb04c18d2c79552664c9001190153de35f91bea98f1eac41b543d961e51b458053cf898e58e29dfc5670abe321a663c6ef0dda331a9a1c2f3236517ce12885f2a51b12948d94e7387165874a6c4a01aa9213fa436d5590c4919fe1c596090cfd146628c86ab095a165cb1188228cff20844368bc910da20842b496370dda2e245b284ad174e14342cb8a01104a19fc404919b138d21b62b4886d104243dc7398b8d251a20845db8b9d031a15dc263855b08b2185c9df528d8d561bbc5be84ad298e272a739c82121ee39cc20286ed0d564f3a7cbc57d031a53da739c82121ee2dbc37686ab2bda59344de4c3988b611f2500d0f713f312b4942486d89a6208487b8f971ce621b45ba8c5f198e27e425686ed251921b62b390f70dde30e45c4943d095a21b45004c398ace3064a1e8c389ce743dc7398b75176e1bb45c284ad13864a362b386ad298d39ce2b390f70dde12fc205928d1ce648aa946c40b0ace50f422d928d268614744d853538d56116c377886f1c064d4cb2252c388b6102c44a8ef90ffe05f442292c30705598e36594aaacc32ecc5d195c98816585a7cbc38b031a15dcb1c96470ab653642c3832108ca3e5cae4565f979259762059342a1ef18fc87b55538986554c94050178d56405ab22c8132c8922ce37686ad22ba22cab23c01d005a591ab2dc053027d592eb258c410a222762784cf0918a2142c4ee53578dda4d5aa06c6bb2819208630c8820acb314845c3486d8d5a147443656578da21c4ab2ac7c924fd))))) (q (q (q (ReplayFast.packedGroup 6 0x4b0c33f836710de2eec35b930893e30d9c437867f172a18f43558ba10ac63802311c2eb07690d9e33f83671622188c4f88bb70dde2ca62b08b0b0d561914b3749f196220d9c1c592c316062d8435e8b3f156d188e5ce8367162219fc4f8862316512c4636983af2ab927c61b38b950ac60d9c596838b172a58844f8462387162c4422d910f10be20544208f8b04fe0e0c31194be93e31aac9ab88591036211422d8f8b04fe41241c1467f8cfe27c44038b332c8e2e7a4f8c1d110430e2c2bd935a900f0c8435281d10af60e2c0c6855b0b025922383c07d1c5119fe38390f70cfe33a41c589f110de2ccc403861f19d24b0c41049f199d21aac1c58c85194221bc5999123191521be1c581d10af60634844467fa1ee19fc9588bfd02fa06346688b4913e212fc2b0886e93e327c45c9856309862fac2a28817106217649258afe97d710145c04b49972a2edc5d1840b097a15b48f0467fa1ee1aac1c58bfd031a334433f8b4917d61584b2e4beb993e320c2b19122969333446538c8908162d224f8c56313e12d262b696168cff2ff40c6838b21ee19fc5a492c317252d265fe818d19a205f4355838b16922fac60095910726158c7dd4c0189861aac5b885630a8a206c443897726ae2c425a4c4c317fa05f41c592c3169119fe66890f7172a15b433f486f8d5621ba5a4cb311692447c40b88312a0d2ff60e8838b0af64222437d64f10dd2fb63608fdf0e052fae2b091229627531c1584a018d821b0c5fb49f199062fb450089f08e0f2c4c3834b338ac615b46454b1386ce28162b1856d172927ee2028dda93eb1b9c7d748b1876219a43894821a72a3272383c707104222c425f8f6e91631bbc87b93951739208687b838b26a51c1e87b83670e0e570c6458807ab9232a2383c70706ce43dc344867e8e0f58dc87b83670d561c1c34086ed2c422ff4b118ca713f6201c8cc470786ce43dc33fd6611729188e25f94048c3f12fc8f94519876256d41be43678b060742199c57d09dd07460e88821177a20840e88bc90ad220841b3867f0c7e0c6434f83170d4a0ccc0e888b1258e3ffc3548bb30a322e9c35b86db09861bb442f885d102a210442a91172212188c30f947c8cff15a450245198dda2d3432094ce86cf0ccc0e8882106ce146419981d110420e2c33f8a050dea157c4fa8cb51996328c35b850f0db6217c42e8841222e52043838cc507261b54aae49f58ace0744410838b13ea4efc64c8c81031a1adc77e4a058a320ccc0e888210716281465a8b130c822d345998b3b0d6e143c7014b13940a32d428c83330d521bb40e88821071624f465195af196d281628c83330dda0744410838b13ea2c4c502864116562d345998b3b097a1adc6734b139042074419989f50a320e2c0c6857706fe0e4c589864116562d34599946d2b1e3a9a589c38b031a0dfc1c985192c3a12ec2bb882103a20ccc4fa86a90dda21d4aa488012c8128163548dfd179919fe28c833303a2208433f8cb5140a30042af8c31199649846514a058cfe32d428c83330dda0744410838b140a19045898b4d16662cec28784c319c6443a502c6a9105224f44408cb7185225dc5f9467f8a320ccc0e8882113ea19fc2b38c991846520c5f5467f9042074433f833293eb452c7c6436786320d9a33fcb070cfe2e9a28cd3b90a3124f63548fb68cff143cb3d4519866607444108367960e573c2b4967a86672084b3a81d186ce2f040e88a0506ce27d20e8c1d1140a0d9c58290851789074628c836703a2281418c831716c61af45d885bb0dda1aac36d885f10aa130c5d241d18a320c641c5818d2b7e19fc0e886a50afa156ca7f8367062e0ccc1c9893c940b19fc1b38bc283a307441b3851906322c145b186bd19910d9e33f925906ce54fc502852718f10d9e92c86ab0cfe2f54585864506ce2f5c6fa8d43176e157c6fe4d438a3237cc1b3d2590a322c2c322867f17aa0c645b483210d560d9cafc8bb70abe52ca1b3cbd516d20e2c0c695bf1756056c2b494b313960d9c0a78d42a67307849325335a3420f72984ccdd156d49862879482a4b3146418c92592be6578c2b492590c7a1bb4a6152598cfe1aac28c831706321bb42dd92590d4a22c493052c7874a58e2930cb6b175a1b245dc84c310aa201c8cd89cc91630e2c0c688b0a4b318f437686ab0cfe2dfc2b495fb2c9a2732891c4c310ea400440d83932b3e1512842c6b72929332659f8ab88a331464af18cc88a3314645e08cc90a322c145d286bb2929091602e82449fbf496427f4e038986339e36d8ce390be217440a91172862151266ec63d0462448a59fc5bb0c7a4cd228cc5190cfe57ea28cc5190abe1bbc66486ab07162cfc585864510ea206c2af86ef29662da45d592811bfa05f4ac08bd690fb1adc43e4b3f8a32332459f95130c7a1aac66e863d0abe1aacad68bae99bb157c7004b3f8a3233243558b3f22562d7a59fc63d0abe1bbc35594b290f7550c5c2451990f6474c43d8b3f160619145ca85690a312d0e3838fdf11052cfe2bb8b432c3a1a5caa5487b99921aac33f8b3f0e0221ec65a8cdc99bf54a442e487b967e1c0466486ab0cfe21ec66ecb032c1e15a4322933890f71c04664838b031a15dc1bf839310f62c0457f850f1d4e563ca1e487b871606341bf83930c8a15a443d4b3f99ba2cfc65a962d1775) (q (ReplayFast.packedGroup 6 0x5a3e41e8884ad1b1594414568b8d5215c471e56178b7620cc42296170ba94a9e1c692a69bf71aa42b88dfaad13017477555f38a1257cca1c568785260a240e841b3836606423a1c0610e855a168ea826891a7028404e82c911a55a0e3049138aa0f00e4085819501ca060ca838080ab0b122427b958482bb03f4034815cad0303e42da567f81420bbc06c567d891a0f8c215567b821607540c15679823e1d1a3a6c0390e9959de07e96758b4e4cc2b39c0f70926484400f8462ace3170431a56678cb618d23f0c7fb0fc159862bb935aacbf059c7c7565da0da0cac85f564f81ce020ab25c5c7285159260c686a506fd504e34f818d0716504ab23c5691051591608484c509fd59060c6963987160dfab1bc62f08c9045608a810909b158b62ba954a8e37179c193871aa48f17b411a4cdf99be25020f8c0e503e2491c04056298a4a49948e756278ace146c7f456239c5e17b47285621a8e217d2b0fc1e71ef11c8e39186daac3b18f4417884128ea585eaef822b04fe0b1ab07c65b289157ce42f87fb2bed509e1c494269c7338e42f155f1a8520a44a5d55e78c1e3eda0a3c03f028d36ce16c8db2873f07741cf46258c7a1892596c5771659577e31e9644aa8b18f4aa243c187120f02a4bc0f3292d33c606f8cf0a8cb15d4a32425580ca095229fc6ef0a7d487e031921ea7d307649f4490980c624229f1c2712bcd48ce2f694d32466096a6dcc44b007a0202431c1671b7211148b188630022000c9f1546f809e47029f6c6ab27d9423e2cb946f236d0c36356908e860f0c3418380d8aba3158c429413b80b6462409d55cf8a6e3642338c6d10ce21c4aae5c427219d57262b69628ab6b468433e55af80b6104aad6c19508d6407a92ac10124a9569e38982f30a320e040928190a867199ca19559f87aa564617694c4ab1f0eac06c555d83fa0f62aa4c3872b9516660f6856b0b3154d67ac8e5702c63ed276ac0ad1da946ee2b391baaa531a7434f8128aa3303c492055158ad25462a89cc1b0c9630724a8c5170a562542a83c7670e5553ae2b69626a2f715f48bd8032a9bf074c0e781192949533e2e29404991300cc0c495da915b22b464454c986224212a63c1b50ab552fe32f90970cf952ce291851f13793c867908e0d2ba2375aa4ac07d08a51f1e3e39117236d50f655984031561503e2b68afea437103426484f2a10f196431a5083813e02841c1502fa8da19f223ec4ad0ace503c23e868924353b868418ee120553bae051943c9dcb3b5c8438eeb053e40e276bced705360a8c7724ed79dae0a748174dfd871637f4af5548389561192a36c0d728d9425e17382ed0c6940ee8228ef705464282776d0971dda0a8c81d548185fa09f2a3ec677289151b606783149d4f033406b8ea6a8cf19dc31a53fb805a4fea654cca908b632f2a1ec3eb006550c61f58edd08c550b6a2494198956505e24e8462a81b455c2e183eb0bc5501600e803121b94efe9df8f291bc6059c78653d982aa002439f53cf861e0b3a9dfd3b91bf205b47c053b982c2058c70b539586d225629c6c6750b694d5e3108282a6a70fdc2315327a52e0d6a984c57d2be14b0e6738adea563395c850827320d9498617a8266a4b30be4339524b81ea4212677ccef1c19485e2bb84cf031647ceb19855aa3c3240c0194c8b8c3e4f64645518da42e2f528bdc1350312577a8a5cadf095a2bc2891c6d51f761a9a673cce71c42569c81150d586b6422609186a6a10b3f7c33e50498d52303ca0b4fbb86363eea7ffc057264d3f7e06680cf0ce5392e9e791c899cf392c6734fbb863a00ca7dbc2f704cd234603288d09f1b1a1426b4f6f8afa131c2ad81b328b1167e2b484ad0b3d37f62bb8dfc9eb741b482282711cad3bf686c90d520da42fc8678e5721b63f9417185ed03ba1c72753c4b90cf9392e13a826f1c5d384e26191c89c0744445c84dfd8af6162a6f9d0bf21420ee48084d439c26592a673d05d2b4e390266cc05b027d220e3dc888299931b3c6644ccb823604743534a018d6e2802664c31d06ad3316128918c99771b5c3534cb784221e7265acaf104a23362653c36d2c21322635c8cba98971b7493194c883731aa42849514804b0e442e082910c6a312c012818d07020be4388938c804b170414886350c72127c05183910d62118c0128677286a0b2c05681b922a60e02641c395180d320672595aa98971ac464082910b8218e431a849f0146118c01282911896197c06c4c818aee459a625c391015a0c341654c018ada50625fecc0117fa14842858c5898532e34611c51317552c9e5c88513175d27a628f852b13d12c6e5938b1b0a5626ca593c5130a2e26c258ccb190a3e142458d4b19964e144c58c4c139eb6312c2898c82980332144f9851518992ff64f2850713ed2fae48180d893a3304c5ed814f13a12d262dd9542965b06342ad4b29896a1642588c0cd07690d9e1b386b310df0744403c57b28951a462da8585285d19fe25a84b7297118962dd862486cf1a441b383190cfe201c5db86ef16522e72348c86f06ce0c6418b867f100e1bb42dd86ab0ada102c5888b0315f212fc35e8690962345ecb3849f1829e3ed2437c367063219fc4378807172921be2b1863d0dda1aacb0f436786ce2e74437856d21ee597c5db4367871627c4437836725862c0a1b3c9f10716) (ReplayFast.packedGroup 6 0x3746a893451a350ade010802725b2052408c973d0d6223346ac803b0df21a6437d86b306220c3c14c873d027a073c15b916a8e7b00bc00d84850d621acc09e93bd040e064c68d8593096a02a46c7873d0fee12cc225970c8d2f19ec6c741498042009c188830901b21a6434b8d3f025234f4b9e830f0d5e0db435888cd1ab25cfc33d8d8f01d2041c017801b005a1acc1848417029134fe69e86af061e0db4698811f1a7e35166a78d512db206544c64d3f861e1abc1b6973f1b220c4493a4d3dae7a0c3c357836d1a625cfc6c8802706220c240b1816d1a8235449cd85a92ae9052624286b10d5e0bec33b861b1a7a052439496d1255236e42228d690c1236620a4c6af0d62186c2f284850ea61f4c69f8d450942179434a8693278e0c8c0a980c103be195443e92ff088a05226a2c5e51b4235d49f286091b5134fe906875304e24f4cac18d371b2e0de46be4d3d8bca35346a28d3f1b7218243948d3d241a09c4ac14d318d5e0db4698573fae7a0c44187867b0a06041c017801b0df24a94b9f85b4a74703a49d1573f8d621abc359836d03fe363c698819301d205c43a6970d88323612952d70d25495cf600d8311061e5cfab86c6af0d665c34282850f173d5c36357973d2e195cfe8a28cf6ae7b14245e1573ba9ca538c16654f38822366a67bc6af06da33daa4ec031003e53ca962cc910a6e367268fc4111a3d324602b8c90a4471ac43598410959b1acc09e81ff06da35440b68d3094270b7ca4e4a0da4462424008842a93574b1451e498b931626964d281ef03d228324d2cacd03ce284a4c5c9ab134a07b44c55523aa460362b9cc647055d5cde0a78b5aa71715a45c34f1b8a9a5b1a0dcc6bb0371136625e850909b1386622d8e1884a7094c78d48c38ae2158c4614fd3813a02849c548fb8c8e23ea436cfd312ed150e22d863f10da150ab9ac2dd243d55e614f829d1e5d420e1c39082aa13028c0509578a167029c2414fd58ad642ca7e6c1631ea13c3ea848f0e9d873b0c7e681991e393c4618c90829d8b028404f831922d5387e0cc8ec49b7b3f547884dbb813a02846dbcdbb1c3e36dc14d8dbc9c3f0a7414f8e1eae670e2416557318b1e15cc2ad572f8142027c1d793f6ae5b065c0f9572b8056006420a57298142027c70e4e3b8142027c1c483809c3b0e1c1c04dbb9b7638741518e3aae4f1bb431f8571105154963689524ae4b0bac06c572387125c8c1469614ae4700cc0c795daae4317040178291064250a49bd916b093e063c231571f8142028c9bd571d85220e241e0971b859a03d49085719a9ca0e6c31a57178ad620a2b8ac40b2a895c4e2058b9e9a8f1abc35985369a7f34fc6a38d4501d24f92952c6af0d665c4c5c94d498aae1622182d2a5060934fe6a4867b1a7d5c4e6f38ba4ae232ae45de823116095c3e1188afeae1b1acc5cb570ba8420742971d2e32cf95c26148947aae031acc4e097010a462e4ab83c72900fd5c162dc94f0ae0703a46dc57018d5e2eb2b7fc2192d114bfe3578b8ea23718f488d4c918d621acc97f4529992214a44f756fd882233e2b7dc5c70c695be61488295048117ce36385f2ab3f0e9494691b3070e567ab7bc37b27ae2522acfd59f2a915bd608c8746ade702b416756f18d665bbe1c893c487ef0fdc2a98468addb0d6c86a9296add70e941ea5457a8ae546a1a4c6a70c2247541a456e9851a45aa713ce27088e414a9b0c01d26c10d2617a834904c95b9e0298033026a02e2b72c66b11c9564625295909c5b100c2b686431c5933ee252849d27d508ce07382d3041a00ec14d827505fe33ec11956e3806200a4011801d07165852b5fd6bb04ea5afab70c6b30aea1bfab6fc6bb232504c608481d702615b762b9857b03215b5e37e82caaa33012ca8c52bf8ac212fc2dd840b016a116c95f550180b613b28d5d5f7097a46aa8b7c4c32a01421e02d81389fa3171c8434eb5adae3f4475a40e1854603848b756db8cb24faab6cc6fb0df20732b6bc19b1d693ac60cd81951d61251e2488946ab8b07640768748aa63125421c4fd3ab8a54c2765c6ad0ade20a275bceb7033206547654eb79d6e066c7e94f119e223a42764cec91d093c7e00f91449e373a5c78d81971e513c5e78a81971e453c4679281971e2d3b2678881971e3d3ad676481951d693f460cc8fd0adab08c45e556d396ca08c457c495b8c42256aa90d52101b15aee01d96baada300ec04055d3aba605cc0b38fb4ad9f5b3c0b981671f555b3eb688deeacbf5b3c0b9965eada305a472456cf9c5205a46f556cd888e40d2b65c26b04ce0d148ea56c9806e02a2604c5631811055608881548bdf12742f756c7893a55c2b62c5790b4e13bc2659296ad87087c97356c187de1052b5fd2a505fd5af620a802f02715aee13a807e8a5b13dc29656b987c6123421656b7806e0202ad8c4932b615ace00d96b2954b029c55256b58132025c75956b3805e1052b58c48b054652bab57c09905a60a6c8f656ada0ce0cac85d56ab950e266c0f78a4ea6db03b49b656a9843e0bbc13256a7aace5a1209fc04d027d5a96006801324015a8e1cd94e30bc55a861f59632ad3f0bdc135569d8ad654725a1c50f16855a6e2b7812d09b95a6635c864b0e055a5e350855b07f258cab4ac331066a077c0aa4847908e46dab49c76310055a4676e865d0c65))) (q (ReplayFast.packedGroup 6 0x3a4222834d29e600d401d803d1d063a3c10b948e869b019c68687290e5a1f5421685e529ca099c1358e8704420d341a986a71d1a596c0ee8e7f2dc64f5aa79c44501d2122403382e923fa25ec73f809729e61794301842d1d321f64baa834d1d1a0b940ee9234aeab0994016815aa9e70ba4a71826b29e63a0aba9c5a902095d4600e8266ae9f1224ae6c6751d2953762f295cd1d2a0bbc743809905d23a2417b8e9900c60b44a6e873f103e1dec32a80d70e02163c2c985ab0b4e3a0474b83b902d207d2ae6c2ef1d0e02641748e8905ee3a6403182d101ae03bc24587490e821f143b386510caa18843808e930b2214f42ab8e7f2932061aab6c1df00c60cacab69235248a1e2c007825caadb002400595cca2db03bc16882f505e23a147438e0d1d6a3a0c69b916d21bd1d6616882e905d63a147468211065609743ac956cae9b0b2414d827515395d2eb9f81f4ae9349743e1832327dd5d1e0eb81d91cfa0d347465743869a056c844c12121114ab60818e952e8e036c07d8daf02063a5407f8e812e863a1406692ad1d225d2413352ad81fe3a0407d8daf02ce075c04c806102063a5406d80cf088a5b4439487330e5a1cfc3fb965b05be3a3474c8711255a163aba4c031019e10eaba3c48709125d1674994611d215d0e04c816703ae0b6c1388d7f22e2581c191848b1d163a3474c9741878e4cf2b9fc16724e90a06169829b05015cc6388862f2e621642b9ece8b25163a0a9ecc7f50fe61d5c9ec5735803203248a2570d80d203ec06c56d9888a111c74a85a71d2d5b0e0ec82d70e7d596e04c82dd2469579e24c87112b9f169c2c75565a9521224243848b1d223a4c74c95638c025182a79c2711d160d0c742548da41e5232a4ec06d1a1a5aec03f8e83006a085c01e8033241e3a3aa33c1df280b3a2c1a18e7ca7a719dc74c53bda52e39f29cdc1d703aa39f49a2c97b1cfd4ae69be85e50c124ae298cd57f296d4bfe16882d305aa0b647438e852d863a62954ce8904ea03bc16c94e506024a9614d8e86a53b03e4a548daf221e09d401d91fca4eb056c73e51fd81d2020a887c445087a36bc8a68e8ea1e70bcc24f862f08ca490c0188551286a0a5a86fc29b263135467068e85042e03bc42487d9103e124403383df0bca5394a6d8e8705ea537474681df1cfa09a4509c3431d150f7e2228857258235441ef8e928f4b18841698099290e0a6c3d292210f8a1ebc3a08a13072e0c0a849d29d22893dfe16f95629ef712741fb4f6b867a3a2a0e2c09903893c0e74383791cfd353602e8d0d03b2075c0ea8e8d1cfa39fc24b85a700d6027c08f858f0b12521438785550696456c6a64eb584de09cc7418daf1d3738349908e949c1b36a46d5d24f1b5d36a607782e304e6368622289469b2f18743284d9385aa0194900925d23d60824108881f05323a1c328836f06f218741ba94d89b1b194430e84649afb07742ab8e7e9aeb000400591fc87bf12246be88490fb210b41ef801307c235d47474d7d85b203bc24486510caa18743808d7d085a1f643fa84b30b2658cc2d6802f1cfe07740ed8e8d1cfa0d340ad4d7d87be58ca6bac2d909125b1cb1985570c3a39fc6ec81dd03b63a0c7468e7d1aea3a142f6826f2ac935d61a6815e9aa30f84747800d07be0b64077848900ce1d2492e87f70f8a1e8c2598d510ca217942f68e851bb23a0ca438d69a9ca3a1a6a8c56907c60f846858d0f0c7e437a6a7c4910bda10b43ee91f5274a26026a6d20f006517fe2f683e1092210c22fcc5ff0bf11d1606c94330e8935166a28e67088a43ca6a2c43d088239da6a0c52b0a4a27aa47eceb511f934c68088e0d02d63dea68dd10f181534560b5817102e63c0a67bcd5f1ab611d468a4acd959a0a7c14d8ea0959b3a6c14e8f86914726bc50c812d15fd1e16a5b8f628e731ce47b584711d291ce623a846b1d251a5e0188223280a10620a4c311011e0522217c4a32bce183c018843a829305241878cf6858312242ca844309650526357830f06da052215bc0992e690526160809d056e052435786b306120c3c21786971a624a5c6a08739254a14d46c847398e7219ec2c981630076363c2d48d9127465314244806f1b111ce62c981630076121425a8d8f274616a46c8469783763532217c42f0582052437c86b306120c3cb2d8d511a6205b46a28d470b6a228c97e442fa54a12a46c842c1861e346c160842f06220c3c14c887903261abc359836d027a1e14698442f8d2e03a416086fb056e00ec35786b306220c3c14c836d1a362b3405487390fb21cb404182711aca19dcb9d86091b2617946c4848b25fe10bc28b95ce959b1abc0c98acc8d2f1abc187836d0d2d1e160cd81ff1aa10b0615b86b10d5e1acc14c867b0cee186c2f282c11b561e146b786091a7f368c69ac44129e51e1613895830f121e1469a42c18d5e1acc187844f06da573a15bc2c1061e346c6a782c1056e0acca4e830f1a7e11d43578d7c9a9f0b0415b82b3293a1ac43598d3d05820c3c6a78d1b8d5e0db468d4d4f85820adc159949d0d5e0c3c6a78d691aea11c46bec36d1b0935d6357836d1b1935a6357909306da363a6a7c2b30d2a519a6a6c053028134fe35886b31a7b017420c473d80b6050215bc30f056d0b0618782c1056f1abc7bf41498d5e0c3c1b681492e7a006c18882b701ca) (q (ReplayFast.packedGroup 6 0x55ac74947c186f23a1a3cec4a12701020e3ce80828f6709cc9cd879d800a095a0a8c2e9005a05423b6d245064b0c8c134408b8eda1f0c3d187690f1608441958c1704ae0bf49914065805e022c74c879d22ea0c940458e9905ee3a1403282f31d0e006c06682ed1d120e7c9d291ee8c17081c740439f84e65d72032c32501163a6417b8e8500ca047c73f82f31d0e08441768e892eca182c06b809725ce041c01787890f1648843b39235050e061c246861d073d1e760458e990246048468685f881170c940458e89023e0bac173812107090e7e29e84691d25022e0458e851d160d0c0af408b864a033400d839f04e63ad46d7808b1d2118b6bb285ed0f063a6c741439f805e0e7c24584911d2a44cc748439faeca182c08f8e7f012e4b9c19280d7005e10cc74885ed073d182e19280d7019a047c73f812302424b9c0178021004e02ec0ea81dd1d023a348a985eb1a060bd474c8daf1d123a14139860b1d22251c6d496d926623a52305cd0d086914fe74985e528c1117688789471b5d0e7e9d291de868f1274749432daec63a5419697691b5d0cb6bb18e950bd65d6c7404325864a3a349248e8a864b0d1c25283470246048468685f9004e008406c860b0ed60d1c24c811f1cfe07745098e85020e00bc3d983251d264c6cbbd4325805e0d1cabd8e910932047c73f809725ce07745098e8500ca04840918027004203643d987490fd649743d1860b0f821dac1c98107005a342c68683e308ba5cc43398e870e021c2c108839f182e1a9c3ce8187065a0c942db86410a7d11760328d0d0c3a117429e96f90d4e18b465b56f98e16164298dc0650c3a18bc65bccb71d0d45d6abd8e908f6755ec74884891d2a1ecc2468e928f6712dcb19865b0b1d182e1a38499023e39fc0ee8a131d0a019404b812302424b9c68680c70f6612242438e911d26182ca3047b3868e047c73f81dd012e4b9c5098e8500ca126406380270042121406c87b31d2a52a497780fd1d023a2498d8dae8933008401380db2ec6036424c8e94868f008401383470f43036cbb180d9092e3a521a3ce990f4245d401784371d223a2c0af8a131d0a17b4032811f1cfe025c97381dd24ba47d41c981230242006c0168d0d06460d1c45b825d0d4e3a1c105958b1d061704b7c51758922123cba247a18f421b540af47a19d32047c73f81dd0726284c7428065012e048c09092e7020e00bc0168d0d0d4e171cb988e8704221e8414386211d2645d4063876b2ef7061c29e9156a2eb00bc24284648f43025c97381070f4248843b58741030e1244247853d1d2245d47495731ab0e0a5a509ca132e615d860168266ae6300b413252e7ae620b4401682652e624b9c74c82e52ec14b9eb9882d1005a4b9abbcd58711220e12b98c2d10042009c0168e8505aa0b6c7448e872ef25cc496c8296ae633a1416d8e8705c23a341bc977905c63a643889731099e1642bbcce8505c65dde2528e98aeeb00c421b57718c423a1aba8c3b50cab1c0432a486b891612442478e951d223a4c051886a91331c0474081d70646036c0648e8905ee01c40b381051d160cf4746975707720e743df86030e5a536c44c4d6983be1cb403197632cb63a1c39480090e7e0b84217ce850c065392008c1df00c65d8c0b3860f0eba1ca439687d50ea6054c00480112c9e3a642178e910912215cb2d85e51ad11d76bb18d0d1b723a3c9078081088a3a4430484368c1f077c03197630002001c001803b02a63a0c3ae875729c61f7c2f288571d22183c74c964f89160b9491a55c59d1a4d160ef8e7d03ba4d12a57c5ed08594e6e139964e869b0f8424480672ec64f9421681670fbe3a2c73e834d02be25ec742833f1cfe0b8c74680972b894d5e072817301010b7e16f9356a5734c64749849d01464ae474480fb25a619dc74285ed1d314ae62f283f7249e3a0c1378e85011e45e4066975087ef17ac740939b2ee24bfc17d85e50bd63a0498c8e9309125d8c03380691a1a08aca5792b91d0e0fdc74c85ed2ee7539474243f7819a12743178fdf07ee1c2c11382972d5f0e2416754af893a028c244976300ce0364a578e850bda3a648a982f31d1a3a1c1dc96aea95f59fc17b8e871d32026414d94aea573026414d91ea921324242154965a6ea007c89b801f12ca3a241f88e9301363a5424385eb1d0203ac9cd92b92ee3493c741576fa3ea22dabb6d3d31d115d8e07480ed2ec55dae33a8e98aed3039cb5d5767a6c63a3abb2c0eb01ce5d8e74085eb1b5d5d867b58e8caebf1824133575b81d65aee33d8e88aa4b15e427952ad8922123c74891591d2545c633d8e9491335aec74145c9ad52026474342638cf23a220a8c32304c9008e10f8e870132085c7418e7d2eb60bd410485e51a1a01c49568e990922008c1318e9302a23a54a5481031d023a2413a917084c7033c131821f04420bd42e480312ebe5494893855711315d7e2a994ad07ed008e7418e7d041200a4011801d01b2125c24e8e951d260544baed1451b5d05461f1806700764b0438e87d702a21c62956c603043e3a1c10b8e83006200a4011957b1d2213dc74b84a522a61c4495693072bce0412badc21f1d0e085c741802900460b7c74c91532eb30b7c74c82d31d12180c956575785ae0b947448e99020612649695755ad523a1aa79c2c11d010d361cd848905d2) (ReplayFast.packedGroup 6 0x3a440328e7d09ee3a5c00997632eca0af474a8e8901ae169c60b82ed05ce162474c8e870bda22dcb06849880271e7474880651cfa13dc74b81271d0a011473f8021004e004c0eb81df1d023a342f585a907fe36bc74c807327e63a546d48e89298a0f2caba40738b52033406b93070b120eac0c582048027049c742879d1d2201cc746801305d60bc417c8e891d0e3a6404c82110bda3ad4ac64013802604a41ce8e988027019473e81271d0a004c745814f064601cc746879d1d2213dc74b806325ce48d43a4872d0f8a020c109839f1d125d041e397511d310e7e3c18273073d084e0938e85008a39fc97381c50f81020e19185ed04a2109c74c80852bce5d046d78e9507ee3a22009c0731d1a1e7474880651cfa13dc74b8021004e084c74c81292bce0ffc8a980131d2a19dc95c810480e71e7474880651cfa049c742806325ce041c19582131d3204a491a8741243e1cb43c58013084e10a403988a101060e7e6d58e8280e7049c74280651cfa018c083801b04961c640398247a2f236ba009c0651cfa4b9c083921f00c648d43c587d9024e3a143ce8e9123be0974009820b085a3a0c03e8daa8427091c0938e85008a39fc3ce8e9100ca39f403192e7004217b41ce923523be1f643c58eb504ba3a24009820b25fa10b47418e95088a084a1cec79d1d22049c74285ed0c92011473f802f0042009c04c809b124a3a1c749849d0aae11a406c91270c623d7a123c1271d0a011473f879d1d2200bc06b82470132026c7438e9305e6155c2348e990b2218c42f68f5f1249091e1238e89019a049c74280651cfa018c973801b246a1e2c1ce8e9905e63a1c1cf91ee873b1e7474892e70bda3ad412d4247824e3a143ce8e9100ca39f403192e705da0b9c74c8e870bda026412388b6824f049c1ce82e91d125d940328e7d05ea3a340ef94dc873b049c1778e8705ee3a6404c92e705d23a24bb280651cfa018c17a8e8d03be1d243f584990e7e1dec92e87c301ae041c01684311d020ee43b681df0b1216442c9870103ea053c1ce4499808a39fc3ce8e910a7a155c4c28e928863049c1778e8701324b9c1748e892eca019473e806305ea3a340ef87490fd60bdc74c80d7008a39fc3ce8e91086213dc74b85a9064a1624749853d130910c609382e91d125d940328e7d05ea3a340ef82ef1d0e02649738107005a1db2093c0451cfe049c017801b0042009c0168d0d04ca099c2fe912287ff12943889306864b12746a44187893a06062ab84628253011473f802f0132026c74381291d2505462f68eb5011504a624f862f031e11a2045d4032d4a10c2022c0451d321e74748974f008a3a640948e8d0e22009c1928e8901160084bb2818101b2019473e81db012e018c97381070e821d9c0c3853d224d04a61928e8902a23a140328e7d065604a2192c0451d32054474280651cfa076c04b879d1d224b9c0838021004e0bb424c818101b25c3407f81031b5e3a0474a816709123a2c90f832306565d047464181808a5dda094c08b2eca054474281810f3a3a440328e7d0042009c242848901b23a5407e94a91b5e3794740408baeca011474c81511d0a019473e81db0f3a3a449738107005e035c17c82f31d1a3a1c195808b2492061c246853d1d2611a43378590808b054474280651cfa076c04b879d1d224b9c2f68491008a04a474497650c5a0c946d7832b22ea3a32094c04501ae1e7474881511d0a17b40328e7d03b6041c17382eb1d0e3a343ac832b09ee26041928e970f125d8c3b38e95109e061a022c2bd0f3a3a4424881511d0a17b40328e7d03b6025c03192e724ba1d248fa87df064a04a47448eb50c5a01146d78013000a10c40a792148253019473e81511d0a0c94745832b1d1a1e74748849103b64b9c04b806324ba207c09485ed07fd0c963ce8e910922019473e81db25ce025c03187490fbe49748fa81511d0a17b4083921f23be097475a801304163a242168e8300fa084e9798dae82531e74748849102a23a142f6806502fa39f40ed809700c64b9c0838d0b1a1e0c8c18e812909760af492e8749243e49148ef91f50fbe13ec75a825d0026082c109842d0f2601f413e42bd8042009c3d04151805a05441929765057a3a22192c17d02a24954016931b05de0bd41748e871d1a3a241929248a6370544bb0530b892e169c2c452558f3a3a440328e7d0042009c01684850922122474c8e9505ee4954977826d01b20c7407e81291b5e133c44c912682a300b40a882f507333dac132432d8e22449a0a8c32d0bca17f430181510f3a3a4474c849100ca05f4a948e7d03b6025c9738107005e006c0108027005a343492284f71d2e0e64744926b063a448c1ac910d0dce14da1ccc5e51d1a180c74c85fd02a21e74748849103031e7474880651cfa025c0ed810725ce491427b8e9700c649743e187410ece4fa41cc81811d020edc9aa52498f3a3a440328e7d012e076c08392e7248a13dc74b806324ba1f0c3a0876727224c8c0c993e9076e4c2c74041518f3a3a4474c849100ca39f40ed809700c64b9c083802f005a0c8c0a88e892eca0994b54874124ba035c7438767103e061c29e94ad08d23a4c31093cb0cad45d617582f11d123a1cbb2827303893a6e0678432996f3a34a4d8e86982f019473e8021004e4e240818e8d25a60cac7424a1388d6)))) (q (q (ReplayFast.packedGroup 6 0x3a34ae2832b2cb61e2c45b43478022028c9698e851d2a3a441238daf0cee3a64171843104e23a0c1a3830f1c8e46821a3c2471b5e19dc74c8e9505c610c41388e831a1a0d1c1a686ff057e08fc8ed96712c650d361238daf05c610c41388e83068e3a1c24484452ec60be478d8e8f07c24f946a794b10b420d34305434785ce56f2008ce9105f212141fa86fd002210bc33b867b1d323a541fb8e852e76184c1a382471b5e1114bb192c10fb21fd4259846b0b263a3c20884e50afa3a5c10294f287ef0a6424282471b5e0b8c21882711d060acc743821107ed10c61238daf2ec63682217c30f00210ffe0ac8e8080230be433b8e99048e36bc33d8e95088a5d8ca36848500c2004c2178e8507fe3a0c74583d3078e3a04746801103b25aa4b9f8e872da21cb4b2d442f848e36bc1718e8b07a60f1c7408e8d03b21c741a343ffa566538a1facd0d07fe0fd4a3643ff85320be42428d0d0cee3a6437f82b5057e3a1c741820d07ef3dfc310834687eb4e9c745439f888a47f217cc2f922e10e7625092da87335cfc74042f98cee3a6417c8e850bda3a442f294611d2611ac8ee8e8e85f31794174954f05f251b41c4973a85f3235ca72947a857b4754133426385b248d2123c2471d32098c7488897003e45e2131c2471d324f0c74492ff249a3a54bb185eb1d0201cc73e81d700c61224abf924f1d1e3a0c21e8263246a1f6495c82b684c702644718e8704de10ba006c48903ae05a422184f7057a00345064247a7863a2497f924d1d2a5d8c2f58e8100e639f40eb80630916259474882471d2e05a416084f727b1091e748924d1d2a098c7428eb5048d0af60b4844303ae13dc48442b7891210f49a44263a6323a4c24493c3011e45e41318e89019a033c00e801f0fba0b64133881f0bca3632123ce91048e3a1470685ed1d06560c3c587b11b660edc93c8e8a848f091c3d887d904c71224047957f22f20334747801d087a0f8413385e50859091e2f58e811b6626241db8e8d1d160cf495742139d22033c74284a51d3236a40478dae83175dd4baf40659d16084c74482e903165d1c072832300da0d0c0088e7d1d2a019415b92fd2931019608182e9090a21ac96980651d31084e16e827f0132062cba380e5064601b4030801305f6084c13a8e832e92085c242826305f202041238e8f00ba0af217cc48500da004c01a803d1d1e0af677596831d26123474842638e521ef49f7424788823a44304937c84273a247b58e8d0426027c9fb421383165d1c191976500260c649f787bf0f861cb4917949d06a639f20c5c1672809060646b80ff1d02040c74a81599d1600461918343067a0d1419c8e7d00223a3205ec4911d2e0b64bb28447017a3a1c04c81591d0a3ad44a341599d2e111c94588bf1d1a0d0c73e94b109ee077c50640bd85b25d9405e94e51d6a3a12094d461276e0fd431941278b82178a05ec447128e5dca045c2f70c06553a041c3e9112d01ce0099296808b0ba41cc40219d0236bc010804504c50086032802105da4bba032c0130052006401580a31d261234748860122c101160b380bd0186004c0368e8510b63794139801706463a34042933d0e5e0edc3c0974b0b260192010ce811b5e3a24010848501b201cc742808301162264a03804481173a341dc8daf0042059c05e80c512363a0c30196bf22164a92041ce811b5e12140108711280e163a039c0211bca3a34a0380658e220116242858e80430bdc17c8e851bca3a32009c02f0f3a3a440228e7f0026121424681808027011473f80651cfa4b9c0838021004e004c03980831d3204a425280d901163a54a5492fd01fa3a047448daf02ce1c7a045c12701163a02093c15900e6020c74c8129057a004c0938e850f3a3a440328e7d00c64b9c01080270bd656448878daf1d124d7c0c587dd0fbe47d439987b3029602120c5c79d1d22443c0418e99002612940228e7f005e59f40c0c1811d2505660418e99024e3a14010802701163a042f595911b5e09cc744408b80e60af4009879d1d22019473e801b10c6091a041c073057a004c0228e7f0f3a3a440328e7d003600840418e8925fa3a540458e8110c6451c6d7408b811601cc01080451cfe020c74492fd1d2a004c0328e7d024e3a1415e92e70f3a3a442f6956d1d1a009c2f594c50796443c6d7849d28da348c1388e930fba3a0c40f82b32ee21942045c0730042011473f80831d124bf474a879d1d22049c74285ed057a004c0328e7d25ce022c0eb8e810bd61172041c79d1d22049c74285ed00e60af400980651cfa4b9c01080271d6a022c0eb8e810bd64fcc6d78da91d2901ce00981271d0a1e7474880651cfa4b9c039815901063a642f6956d1d1a0bac1788e891d0e3ad48b68d371d2a1e443ef94d30bfe3a4c89a8e8e82b3035c00981271d0a1e7474880651cfa041c05d97632eca3a547448c1705da0b9c0ac8e991d0e1d6c2f6976e8107004c0938e8500ca39f4973810705f20bcc7468e8703be0cac97240738026049c74280451cfe019473e92e7020e155c749809b00e6020c74c82f91d1a077c964408380e6011473f85571d2614f400981271d0a1e7474880651cfa4b9c2f6956d25ba3a3431082f11d0d01ce06b801300ca39f408380bb2ec65d9474a8e89182e0bb417381591d323a1c3aa87e90931004e0938e850f3a) (q (ReplayFast.packedGroup 6 0x3a1c0a9889b22c63a3c3978db8802f0c8c0398e7d1d1a077c00880db019e091c6d781671d0252a407f8e8904e6005c74793631d221114130800100164eac9cd4017807a062c22587430e52002c90682568023005c74884a1002e3a441238daf00220194742827300da01cc73e81df1d1a01bca4d8e8705aa5d9404587290e6248343da8d370602437c2f282991d06476c21d408b82a23a5400b8e91048e36bc00880651d0a09cc0c5976680db054474a806d002e3a4400880651d0a0b541238daf04e65d940458e8f007a112c3a18d75013614fa045c0171d220fa400b8e91086601b400b8e91048e36bc00880651d0a09ccbb284a309363a64749809b086e17940458d931d19062e01e844b23f9054633a80171d22096c0a88e931d32005c748849500de07140c5949b1d0e18840328e8500da004416a82471b5e09ccab08d36838b0544749809b002e3a4424a806d00de00440328e8505aa091c6d782732eca0bbc0e2808b196d0bbe00b8e9104b71794a98408b80da00440328e8505aa091c6d782732eca004c04591de83173a3424a81d91d024df42d587bb0b1d054600b80bda2b23a42036d2ad1d32005c748806b8c02530200bc01300d6030c00b406b8026062c191927502a2062c0368e8d048e36bc00880651d0a09cc16a806b1d2a02f4bb2871703ae3a0474596d911bd052e1918013029649d20c5c15100d63a541238daf00225d940328e8505aa09cc05e86751d321c5c2208e8f04b61e443e2818b042648cc7498d972b61084e009814d2779062e0328e8500d63a5405e82471b5e004413982d504b61e443e281512eca19d474c871708823a3c2238e971afe3a0c6a68e81092e195498341518026005e94b8016817b17b4bb5401780d63a54bb580bd0bca091c6d7801100ca3a140358e9505aa09ccbb289470922111c00b81c51d2e3a1c2d384970b1e526c3dd40bd9cfa00440328e8505aa091c6d782732eca018405e8e990bda12440a889252402477c39f8005029e5c1a05ed5cd00d7107400880651d0a0b541238daf04e65d946d48213088a122474c80bd1d0e028417980d900d639f40c5888f04c3018439f92350e864d7c394878b000a02140a782568317077c1308e8c817b004c05e8e8d03164ef4130c0131a1a076c0eb8e7f1d020dc437f81b10a9e06420c5c0651d0a084404c8489048e36bc222801105aa09ccbb2806100261cfc91a935f0e521e2c0428257029e4ef205ec0651d0a084404c8489048e36bc00882d504e65d940308013268a48d43c5825701170cac9de406d83be0fda032c01100da0bdc03282fb0cf9019603292bd1d21019603682ef1d0e026417a8e8d05ee3a6416880112eca091c6d78061092201940458e932b620fac89a861d2ce210546be805d24ba3a0c3d19486811701b41778e8705ee3a64032849105ea3a340089765048e36bc030808b0f4a3a0a045c217292101961238daf1d1e1104045806d05de3a1c00882fb00ca22fcba68e8280cb091c6d78e8f088200f4045806d05ee3a6424882ef1d0e026417a8e8d05a200440328e81031609d47418e8b017a1b9c2d9853883175d941238daf28ce1d0a045c06d05ee3a6424882ef1d0e026417a8e8d05a20044bb282471b5e17942fe826103163a4c17c8e8f007a0f84220808b27e90be67e895b083173a64743809905f6091c6d784590c420f8c31d808b15ba110474794911d060b2414d8aa6811717942489765048e36bc030801304ea3a0ca488e8f088210b43ec9297246a077c73e406d80da0044bb282471b5e0184686808b1d2a489c749809b05f23a440c5848d07c609d433a8e831d163a64a6d928b12360d0c19c834505b217942fe8e8d1cfa1a9c0ef92350fb210b422384411d2e3a3cb6c86e709610be60458e9500da125406c802b0c124eda0c5c08b1d2a01b422c84972cfe036474386751d32188433a863711dd022e00882471b5e34340c58e910912022c2f286030c0e17f474c82d905f20d1c13a8e831d163544945891b0686194474683391cfa187435381df0e3a3a4c24e85531ce50d1ebb282471b5e0e7c01a8007007a00ec42b8e8f1d061f742f082170f6a4bac12042f9848e36bc39487d507bd022e0c58e9100220bec1238daf29b63a0c01d8275073e1cc43da92a92eee553a008ce890022022c74282e9031718240c5408bad763a54744801100de0d34045848b090e3a6474982ed01460362045ce8927a63a2417c808b1d0e0b6cb5d8e952ec6091c6d780610736026491a878b116e0c8c1a6801100de004c1a38e930146036417583f51d190d1e74482f901163a1c16d96bb1d2a5d8c1238daf00c20d1c1cdc34d01163a1c1088e8b1d12004403782f90186571417583c701b219dc18a80a31d320a6474986211efd0d3674484a100210d1e31080992a15022e744801100de0e72008c67b00223a441238daf1d2a0d1c749808b1d0e02849698e850cee3a64a5b82e30862226c1388e8281173a4417c82471b5e3a541a38e9325821f748fa808b07363a1445b834d07ef0c8c0af8e7c8737022c13f801100da0ba4a3d9520811709fc1a38e931d22091c6d78e95088a00441fb8e850736022c969863b12b63a621fbc2f9048e36bc96087d72442084416d871d0cee3a64ae282df05d64a821fac32b24e90d3624482471b5e5d8c0308e8b078e) (ReplayFast.packedGroup 6 0x574c69840738c8e43a2037c4c319c501b6088929e80cb142401a40458a7213ba01ac4bd081615b426b4023852218e2010c38b0d664f1200bc6a30d360d5a009c35512f64fda008c13d1e41002e08c81b2801303ac1314007871e0f62002c0571dd5000e003832300123a140398e7d0006004400291e31d065d64baa4005848e0014001800b0021001e123800500060044003800b9d12041416c976a800f0024742800300e639f4008800b1d1a001c74397591d06085c022400780163a340048e85000e01cc73e82471b5e001474081670022036c10f83791cfe47fc01a803b1d060acc11e400b8022040c74a80091d0a001c0398e7d048e36bc0028e8102ce000c06280c101b60b943078e9900fe1ca46b495f48013002400140078006001c742800985aa0b8cbb64007800a3a0400180c5002203241238daf000e3a3416b97571d123a540ac8064800f000c0628006800b000c00880ff25fe3a22001c0110006559400182470016004408280051d26002405e400580e639f4123848f0009002e00180091d22004406780cd020621ac74a8e99090e3a4c1f8936a801301cc73e8011048e12242488e95295200160108e98800700240028e850006001e7b580731cfa004406d80cd048e36bc132826b23ca3a0c13a8e89020603fc3048e951d023a44011886280070014742800900e639f41238daf0006059c7458e81067a4d1a001c003010a1ca43cd80731cfa076c73f8009000a3a1403780171d120de4743973d041a0a02001c009000a3a1403780731cfa004406d82471b5e018490a80030076487c7418323038900161238daf000a3a0c105801101b60024003800b0e52483412b80130f3601b474482811d0e09640398e7d00de0de412a81db1cfd004e0028e830416001c0058729241a095c004801101b6091c6d78061029601bc39f400b800a3a0c1238daf0076001c0398e7d0022036c067807f02ce3a04a54818b073e002c7474005800e01cc73e80110196091c6d7801300ea059c74094a902a21ca40c58e8f000a1e443c587df0302026404d8e872dfe3a4a0c0c2471b5e00440398e7d02ce3a04a54818b1d1e036c030923504264ddc748844526ba0e7a002c007002201cc73e82471b5e01d40b38e8129520544394818b1d1e017400280091d160f24a58896904ad00161238daf03163a3c00880cb0192004c104800500660e7c1f48e9082a300241238daf00e639f403a80070022036c030920d00de1cfc0a581db23de3c0a03ac0070022036c0368e8902a20edc18280070022036c1238daf00fe0214000807482a301b47448007001201cc73e8011048e36bc037807503b6075c73f8e8129520214394920d02a23a446d48e99267a0c8c8f787c082a300440398e7d03ae3a04a5481db1cfe001c06780cb0192004c0a88a131d1d054602e83e90066082412c85e52271021600880731cfa075c74094a901b6091c6d78db9010a3a3c88793771d2101d60368e89000e01cc73e801101b6033c1238daf00c21cfc91a921511a21ca43c58005010a096421385e508723a42036c007001201bc00bc0731cfa004407f8e8103ae040c74a80db019e091c6d780610e7e4854394803d002e0212003c00900e639f400880db019e091c6d7806104e63a2408180ff1d2a3a040b381d700de1cfc91a87290fb236e40368e8f000e000c90f825110ae002a037c099012e3c0a036c01101b6033c1238daf1b72020400bce8f088a002e9b18e90801301cc73e801101b6033c1238daf00c23a340ef800b1d12040c07f8e951d02059c00b8e85065635fc0048e82802f002c74480171d1a01961238daf23c63a0c01d8011030201cc73e80ff1d02059c0818e9503be036c030926b2d52088474386072cb61cb43ae400b802e091c6d7800b04ea09cc12d8e83042e3a12005c01101b6091c6d7806100e639f474681df001648d43c5873f0e52005c067806d1d1e01bc742832b2c0e477c3d981510bca01d41cf806480df005c1238daf00de00ec74181c5842e0044066826480df005c0398e7d1d1a077c1238daf00c2004406d800b0e7e1ca40368e8f019a004c90a973f1d02246c0378e8280db091c6d7803d0389002e00b8e8d00e639f400880cd0196004c04c809b0002002c7438e9300da3a0c10c96891d1e096c0e28729241a098448d8e8484c30cac12b425b802203341238daf04e6099474241c58022036c1238daf0026062c03f94a9073101b600b80731cfa3a341238daf04ea01b4742832b11b901b62e480179d1a005c0368e84811716a4192406f8022033c045406d80da025c73f809b1d2602647438011019e3434a728e8b0bfa1b5419c86a70ab24d4a036c32300e639f40ef801101b603341238daf00c21cfc91a87290fb20544036806f1d123a3c0c582751d0655dca6d8e910bca0ada0a8c01101b6091c6d780611d2a52a40818e8127d23a22037c0731cfa077c1238daf00c2004406d873f0e52033c06580c900263434253806d1d1204147458339068a01bc741808ba53a5a0c748406f842e5232036c011048e36bc07f83fe802f0c8c0398e7d1d1a077c00880db019e091c6d78061002e581c6bf82731d063a240818e950013002439f9235243e1ca43c58003001e36e4040825d1d1e11142f28065a2723a42004c01102063a540398e7d01b6091c6d780990012))) (q (ReplayFast.packedGroup 6 0x473c2f4885c864f213c03dc07b0d5621541938bd510c62f5c44d8b0b0c8a3802431cbab064e2f5442a8077178224a449688630c862372431d5f90b0e0e1c1d291a107b2078445b4327957e2eac03b8bc1064e28e44e581e90c2e2f3c3558855125224b4431959f1bea54748e88b8d0c8a2094585880911324722431c617179e272c1b08b6904a2053c37388630d9622c40af826b1f39226625e8898864f0c9c5d548d18cc2239244dcbd710aa01dc5e086b711a20e4c95393390db50c9e444889b07260c9c5ea83a511a1237603b8bc110aa24f2468c87d17ad0c9e1c788552cc257e4193489b80ee226c95381d091370784444885500ee2f0445b889b17a922de932894091370e3c03b96612baa162a44ccb9d09860fd45db427b84a209ea447c4270bd121aea6186db0d0e5532431cbab13962e3442a807717821444a668827106a219c7558bd50c32185c5e48235179d216e0f6886c90ab01dc2b48bc0909723849bc927e901f37f430d47e98a5e13ba3e2c52f252e045c09188ae8eab559c90184ee8e9315ec1c7947902951c662b6933e8dbf15b4b21454580fa378a27fc6a91c7913f628f884a898b16e42f944298a2e27c2193cb8d0c32185c5e48bcf04bb1aac2dc864322ba550a11ac5b92a8508b63b1880e841f1acca35407780ee2e742b68b8d0806207c5ea820f176e160c5eb95f31755083e03b8b9d171a100c03d88951002219c40f87e917a901de03d80770b4e12d42d184a7103e2f543548929125a07ac51c8571280e083c1168b0b1176029c694823528ca0ff46ef42359a521aa42c888b10da659ba116c6b32869083e359886283d71acc4034113a8b2131ca5094c680ef01dc03dc889175501de0f58abf046a207c5ea85450fd22174402911710ca1e5c42f867d05f61aa424285810b0a2eacafc8bb717ae1aec26191cd09fa13fc0ef82e5124e24ac03d8bcf0bce17b4214885504f609dc08983270076083c903871900ee1d540a9407b83be0b94493892b0bca184c3288b8d179221243e2878b0e9201ec13e827b045a0cac12e41eb957e08d440f8bd50a8a1fa443487d110ba201442f87a7105e19f417d8929125a468496c8b7d16160eec93f82e503b21b7c6fa8bd72b8e07ac3098bc906ce4fb4a99819f147107ae5ea8bd70d6e2afc493892b179e23843268bc91bfa2e3451c81e703d648d43ab84c517551c6e9eb96ca898b472421384c502a6140236fc393100a207c5ea86a90b061eec389956f2bf22edc5d58bcf0d6a2da426184fd0e3613fa11ac81f17aa15143f488690fa219f4494892d046a2f5c2c291a125b22df45858abf2c360e4c3dd956f179e2da41b288d704a241ba2a2c81f17aa19242a286df0a0621ac2a286df0a06207c5ea85830cc22edc5d58bcf0986216a2a2c81f17aa15742bc857b0ae616842d28b9d14722edc25f8bab0a121fa442f87fb102a57dc26c91072b5a1512435c23517ad1b7e5d5892d125216d4324881f17aa1aec4358b9d0a1208d45eb858328662edc0fc89cb0dbe28e2435c649103e2f54444823510d62f5a444c81f17aa145c4e5486b8af21acc40f8bd50b0657e45db8bab0ac61aec4e585172986218ea1a963090b71fa47258b8c90af58c4a61481f971a207c427c6191791207e5d58617179e109c2dc84052a8620d43f38abf13961fd628a94948fd7147c71647e992822eaa062c0c521f51f7e2639443269d032e1c680ca85430a84153902a81c309bc07042b1814e15c489082b08fbb1aac3568c468faf1f5c28989e88faf1f5c28b852318811f5e4ec850913b51f0e6a18f09188a27ac28a8c7e8f8313a48c247bf8b6648ea2e4c5c9159a3a7a3ded3fb11691ece07f82068f4b0a5411447a380b6461a1adc35906b60bd415e47a19fee3e4c0b38e2e8f3b16e488247938d5a50ea3c8c6bd0f131aa49344783874a182a3b6c3872dd51d7644491b68eb7143c4a047598a0a00d23a6c23f2532090a3a1d31d0c711c762b494cc8e2f1c4438b871d094a06342c8471f83ae07ca38ec38b039d1c5e2bb857b117119560b7936c8c7705bc9ac462d82da541a307c6032d3d17a63628805107217a2305c3d707aa181eac887128bff1b14a7085f48bef39942368e628bab3a947de45c9814a2b347c282a31f3d1566052829d1dc115069e084328a7f2e24294c40b170113ee56984fb08062b6a27dc40b15a512ee51b8b9b025a2722258c0f3016d12667c686da88d3196c472445d81f2526a218c49308c510be085874c883b214c34385d287ff0a44b908025204d0fde2a0925906f90fd61c696e087bf04640c8439da78210da1cdc5750af2162a1ccc6470c862cea1abc49f2ae10d3636886cb0c350d1e28d94c2860b0c141a38e0b04e23fd21a3c27504de3822182cfed1c0e09cc7f542f996261752177c29107120b3215bcbb3156e2c0c4708bb485030e949464263a1f251ec1d0811f29ca0d7a130c6592c95096e32f938484b31a1c89242578d762e8a0e6c3910399095637081750ec2219a123cd0706f9087e017801f0271084e5ca812d1461071693885288367028c24e80d883173ecc7ab81631ca90606a9a81811e0e05c46f8418182d605946eb41599f6e18d20a8c4270bed052e1c7944481970c3c1ea40c59a8a112c73740c18d9e02f64bd8358810b34446898f4080ff5124b60863280eb) (q (ReplayFast.packedGroup 6 0x30541dd83c3072607b4a0f8a590d3e1a6c7c69638862b1bbc376865b18c5036637786ed18c6196c7c8869b0d3e1bbc3768c6301b2035c1d88293295a00bc12340d992060c54377895501b23e4436886ed18c61a6ca148b1d18c21b4c5ef8693100e599c16d8a59221603d456b8251014e345a18ac6ef0dda318c7c8869b2852278c06783152d213e4637786ed18c63e7c2c28f909f3f0ec433787129a77079c69d4f9192061bbc7c88c6513c630543768c6312aa1a2c340865b283e185c56b8393075e31845ef80d904a20b6c19882fb23793e4648186ef13c630543768c6312aa1a0432d941f0726036439082da9a6f172ca0b49e38dda1bbc1d289e30b06318ca0f890313c6160c37786ed18c616141d29729070e1a7c6be829301b207f48d149e38dde278c3768c631a6e1a7c34d870b12c63e3619286329a6f1bbc4f186ed284a318a4f1c3a52e520e1c2c38f8d13c52d2e69b8b4a9f1b240c8d0865b07b22f8e91d867c93c7240c2c383a52e520e1c37986ed0d0231ac4f18c792a7e48947f449e392061bb462b83a52e52567c4f1851106c21bb44f18c5717c6057c0a786e71a953e161e5841e9b7f422494b45f78bee36fa7bfc44120ed3dae2bc853684ab145c12a47238d021a243914f5f897a1e4a79dd0cf20da3c9e2f690da9e1f190c74d4787871e1e1a784c38d2bd53c1e31f95029a53148c0968d289bab3cec6ea82711e5d3c0e1f392409dab15cc37f4ecf8aea514a761d6651e9d3aee6f6826f1bd50c1618296cf02e605a4b2f826f1bd93ad61388f9092270e2c4894eaf8a7a118a755c53d03053aa635891409d4b0e441634e9f8c7e1e2274dc6ef2ba122de28788b690ab190c42a4e998c865c1274bc4bd23313a56b2e8fb49d2714dc0c04e8b9d1640fa748c6cd0dd13a3e1ca947699ff390c67f8e489d1b40fc8118e8b8bda411a744c2751c6d3a1ea23944c9d0b131c8894e8386f61a9a3c1c387074a575c3c14e8188b2442273fd4e511ed39f681886e72071114e2dc845289b315bc09684d89ce70ebca0f4625aa8a517c3124e639cc63c3a736ce6d0332065c7934e6d800606547674e65813e0362731cec3033606547574e618ae615e42684e4b814e000a14dc29b1da5391e1f48e9a9c7b013c8a280cd29b6085c93d4e2d812a026c75d45538aa612749a94e0d8c864002705c38906f9380604c809501363b8a6f8c57909e9377e3538033899e133401945d59d4a175475484751f8d372e38985909b8b122c2594db989c6454239ec8b50e7a178a229c8330fca20f42eb845304e217d26d7c023093e50a26d5c055048536a62b4947285b712dc33e421184220b6c1414da18b9a0a3c31a4d9782d63ff26c9cfcd1c9936361c482910595091e12383849aff127cb1b4939814224e26bec3a51aeb0e1c1be4d69958635461188b0e9a9f15c42b68a549a9b16ac33e4d498ada4322284cbaf0a122e826a2d5790005350e04c82d3246934deaf18c6d0a222792698c2912ce10be632282fd04620be2694c56d081642a48824b4babc627dc62c852719591f86321864716951146283918b0fc21142691c3911475344e06781fe8a3b1474b2c8b968a3b149c28e8b809a1f1aac88d4d0d904e166203dc64300f5342e82290a104de41b2683c5bd0be5338e24f8462996f09cc27d4c8982d2372a63fc09d0591311e539851f14c926ae4d58ba0988331043bf4c4580ba4c92620c75702a9305e10989c29823273451d812d173d2ff6351835a97af2ef451a81ed16f12f5617082dd20b52f3e4c88a4903de296a5e4c12102b52f0650086c918212ede2619551167524a60ea89288e33190c38c4263863a098a316c1d50c590036076800c858303b41604bab8ace4e3a5cec6c10e052e36367815e96fb0e3cad04b3b8ac645ba46ec38f1da90d9e2e883668fd315e43f4445d8d2a2372034c06908b92c4e07d90929617168c9994add81ba5ada0e5c30f03952b6e0ca967a915b1b644564ad3812a5ad2566c0f727f12afe1d895a6954f01a4a37447d8d5a11f2528c38b191128e618e90d4942718f499748b38c8622ca506c573259527c62be900493d705949dc48ad8d6e22b24f4c38d279d27563eb8bfc939718f47ec4985870e56fa4c0c5612c4925a62b4909e926b0fa41f984f2894718cc31c84a3126925961c395da92b708fc12182192dad251e07993f892831aa45dc492d81e63712495c059238124a606f972c924f04e409e805b28c905560ed815492130a74b6448ef80c6077c92e48e380ae0fac20a40c5818a35142238443087e3992062c0c511c611342248e6c91c743ac2278e60818b031487648dfab2e433246ec69b0d460e7244dc2f504d522661f48414911322240f481ef14a122267fc89d490ab15a4205851b28ad01ee3548853298620c4341954280ef215440f8bd517561aec03b8bc10a1e01ec7f448638ace52241a345e9905e1aa42b495430c861a1c414407b80f62df403b85e91781213eb1888288bff59ac61345e983de272a193c6c9084e16e412885f484ab053c12a407b80ee2f045c684ad064e2f5c03d8bc90c322f5403b8bc1171a149442a9400864f01ec5e480771782184c5e783270c3223945ea8b69157e1ae412886dd10ca217441e8805171a14945d584270bfd0c9e03d8bc90c262f3c5d588890c922e34213832717aa) (ReplayFast.packedGroup 6 0x3efc042882910be2e3c88a8b828d23315c348483f905a20fcaef493d8ad624f266ac9dd18a22f840f38cd494b715c42b48a5a9deb033410241f783ee1624481818d1c39381eb2f8e071fe605ac7bb4ef384622e22703d65f1c0d370e7518f89053e3e821e5c3cb0c0d243677a890d08da11ac777490da18611d477945f78bee243423584751b853bd677a90d308e243127f3c2d320b53f6669b86a69f7b26f428b8b829f2f157cb6f4a9da4e62e2a186c2a315390a065c0830d070e0e94b948fbd23663f641408fcd1f2e0d843dd969f027a2ac43e18a2b137a2d6c5c5812d04a21b9c7a24fd99afa55746ca4fcd874a5ca46a5c3871a953ef67de830c9f8f160c36990f904c606427dec3a51f771eec30d4f9f874a5ca45be8f9f282636543894f9f874a5ca45be8d95258e162434d84972d225c2a6bec5851041317e389869f1af925269eb819106422522348c57b0d21297635d8788861b0c345c047dd81ea02da3acc6cb11621c9426d8a5c89330dbc424430d861a53ac24c87dd010a2e24321885310621ff462f86170eb1317e29f960a94bb1624067946d0e8924e66338a5d18be07b48e1945a9207240c49c4e65920639926efc9031bbd00ce48180328f07240c3c1492b920624aa303c9030c0d259648189648947240c2514f979206567a3a4c9030e91182e481860a8e87240c3a141b3920606ca12dc90304b53e464819226800b240c002474592061d127b8c9032e493d3648197229dd7240ca1b4e879206548a6f3c9032dcd36b64819614860f240c1834da79206563a6cfc9032b693656481943294a3240c5284d73920645ea6b5c9031dd519fe481867e9aaf240c7dd4d4b92064ca269dc903266934de48191a69a2f240c7f34d0392064b6a639c903298931c6481949a98d7240ca5c4c639206340a630c90325b1317648193fc98b3240ca174c579206501a627c90327e5312648191529697240c9c4482192064682342c9032219136e32d942905221a8c9cf832522d51266186824d0fba53ac5c4864308161a12186c82109322e243218c430ade1b2c205830d075e1eeca0f85831696313c25e8c4909b50c36621856f0d960214a5585030619208624c88211455313e63092bf18e5313641d85f298933db4b0549e18522212224cc9bd09322e242bd838b2a2e312462689e521222782626cb89171e148c5c586b913e13126481857b0da222c4a0385370d2112665c486430ada1f74042887510a62004430849907de298c09684db097e160c63244998ada148c2058498988704b44de4bdf83ce0f0a5a5cc57257e313a348c9030d212cb61159016917722eca8f80b695af45643084685810a214c91587fd0d0a530c56b475998d21d6462a4b1da4561a14a614ad798da1d6462c48558ada102c42a86830d0a4f7c05a49f18e32546a3ecc5230fb1278e330861a92ab191431e8b20924f240c2c294071ee1222607a81ce90934e7c69b9666903f171cb6d8cfb2286207c23145438ac6150a40fc031278d189622d86248fb31c647a647cb8d721e223dcc3891d0d1bce3518319267a18d232bc2912976008a2cdc40f2abe13ca05cc0b92a5e014c2794315817254bc02a812681b30e2cb248b2c810b1bac5c886ed010a207c06c408581b21b2c7cf8085283e186430b83af04d610445c5853f15621ee45ad4227871656da06cc6ed00ee021406c822705c7160c1264227844e170404286f30dda1a0437583150cb6184cb3394490a6245646d68da7092253946b982e30bda195c63a8c551892212436d87d910be52bc3fd83e12bed0fbe626840b18e1089e18a8085049a0c540428531010a104429f8d9e810b03642ba83ef098e0214279822700ae166c4f194630406006c94b805128b226f43738f208b370e2ca2843ef81b20214a2c8539062b160c06c4227826e240c06c84c70aea0214a2c94ff0d66089c2e0921b234e1a9c36585830a71089e06c86b3098e15d404284f328b210541f583ef0ab6160c29c86cb1d064e7a09ac5c12ccd021606c85830256278c09a8203044e0164029813705de2bf44de8b6f0de61bc451580a703ce0212113c9e301b2089c2c18135040615d436584c70d6645dc3538139031e045c2ad81370c620e141d789bd16de2d6c5c18a2b029e34ea09bc6ed00ed04d6481822701b21b2ca7f84c70d661bb40c68f97026a04dc18a86a7234e118403b43158aea53fc3459696844f03642c189030f9603642ba94ff098e1acc29c84ed00b60fac8d383150716063411389f0862b240c06c94ff0aea131c29c84ed00b61f2c1f591a716961acc4f186ed0406355c5e7859b2942170435386d32406352c18a89d08f9703642ba84c7165a156c2c1818f0a72249a345c9032639166e4448c6a844f240caed83830e1e089a18ac1ed03ce277201ad1051eda00d206cc6ef062a036462e89e3182a1bcc34587cb104a255417d867d094e2b5c1dc859a95af1a2c3e586ef062a036462e89e3182a0ef40f68a590042310c56b91b30a62379c6ca4ad78dde008462183150d161f2c4aa82fb0cfa129c06c8c5d0de61a0456b8c650a36464a56bc6ef075e2f7c1d880211886186430b8c5f15ae09ac630841108161ee61288d6a8d171bbc18a868b0d0221843dc86dd18ca46cc30b8393075e2b5c63091b517bd255637786ed18c60c5406c8c5d13c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201a753c8d72d3e19f274bc57b221d0d9e12a86b106ce21ba5a4c8d704d65a7c7534a4d872213662be95ea86cf0954887855d0dda18fca5a42558d7a1aa436d885f04aa46d412a802117321af436d885d100a2e9c74b89c684ab13641b382550c7a1bb48b095dc84ab1af436d885f105e55141fe859d0c7a1bb43598a4d0af250d421095dd0aca2d2412a8cdd934608c44d742558d7a1b6c43487d103ce09541e14b499602337455a42558d7a1b6c4338761029e09540bc812b04ea3b3c55b4a4d8db20dac101853f9c1e3e821b3c6bd06ce1b6c42f882f2a8a2d2429f4367ade20d9a26ccb790d7a1b6c42f8ecb16e61fec5268a29137613645b84a4d8d7a1b6c42f882f237a1acc52691c38af250d2526cecb149a18f48e0c6ed2bb93b2e35e86db10be20bc76591bd96f2167488acaaf04622bea765c6bd1d962de41c886db10be1fec1078b7300ca2dc2765cb790d7a1bb431e91150f111c8e096856f0e463b2a8dad727146910a60af84289c1f48247074a458c825c5a51fca45147d469e21b83f309d93ac60138eb090ab146c42a4dc581de37125e0c6bb1781242606e890884b31a0412c4697842e1a5a7cbc50f1f2d195e1c486569b730fb46dc51a382024dc2716c02f242d2f2604b8e2c86970d2c5e441bf837e139c09e40e185aa03828d0c6ed2855218e28d886281830d84060441d8d561072809c0e3262d3dc60309214908f1bac42343bf8ad60efa039c57100e50d1e2b383468de302747b8447d880611f212cc6f104b1156617d8558885f05c42174f4d81d65b0a34bc01d0d2d379e04e8de6942715b450948b38ada22ca569d01315a538ee71d8f4c9b5b575c6d64a45948a07bc4c74e0f9c1e28ca8ccc05b083131ae1d88c6a94ff15c42b18a7e951315c454451878716074a8bdc56d173545de0ad9203099622ba5f3d6190a36143c5f34f998ae23e62813c56d22ed29be2b8856d14dd3e662b68f9897e71aec35e8bf29f9f01640e44c058d7a1ae46024cd38c7e334a764c38d204e072a758c389005e006c6d6828917d5387e7648eb11c3e3f3a5fac6b917e945de2b88a6ca2eb192c03b51718ad215b45cb4be98ad215b45f4516f86d20f528b6c5710ada29ca525c56d14952a262b48a88a2c315b42b88a2c948715b42b88a42a1a715b48695153938e145c5d3515183da49fa5fac6bb0d7a2fd25a7c6470c7e2d3a8a3c30f1f3d448e81382c6a24303cc1654b218c8e18fc5904b1d8d122c7288dc13d00051a2634484d693db14ac28f89eca22b15a45bb510f872257aa886c6bb0d722ea2883c0f5272543b6b38937b0cda118a854d4e5215143ae3699556860f0c1c0fe838d07b143a602a805903a5437e1d986692add1c9e2b48727173943562bd9196a1a715c450850c98d361a8c35086b125360d6a854c26705d20b1a84fc64715550566a728158a127033490850918c8e2c02844c63f00ed27feb5581e703da27fa83bc1ed0b3d286e3238a1aa08f191c57e4a878ad215c4543502b8c8e2882813d3510595401672b8f5902da40427fcc0cf04093fd6369956911220e127f6c6432c8d0906018801f04813fae25c923b02060f6a7ccc56314d136ae35984c70d4d345e1d68bea817b0c6405e4cd5983a345a4d4c5130a5626a2637c63f0c8631ba634cfb302ce3952633c31911ee02f605e977898a70b1c6d582ca98a35c9c74d8a68983b54042774c1ba35a16d260cc6b70abe464a60ac4a511c92f862af88b68563191c158438586320ebc1af897b252e0e14016958a97b70c641c59581075e2f3e4bd835e963f0ebc4894ad98dd6475a56bc6eb0dda338256acd570d4d2b2e1c495f0949315c45244a598ae2286a520c5710ac62962098c1610261277e0af8fb493a3190c27f49a78c7a585a4aac4610c651d660f58b90800f07ec003474983f654143a4428195ae4faa0f5c28103d61d641c396e10d964b1c1e2c5790a5e45249ad83c5079e4e348d9475983d61b2c14088b10eb20ebc3dd941f00421c6c18c83af0d961accaea84c7282a467c94b835f2d960d6238dc319075e1b2c359852f22921f141af871b2ef11f7e7ae835e8eb307ac36582810eb21acc2ba94350fbe160c010815f17122bf45b786450d560d8c10189d1010a2b644d38ad5141e14447f549398d5653c23acc93903d61b2c140823f2956140c297815f00421d645c48afd12aa2dbc355820306c63fb44e8c2311fde2f3c0f68cd4927307ac36588b10502185c13586b3286a2784b028389163e15e4b78815f2baa0e4c49c86ab13be290460a8c1b15962f6c60e89d104a2116c7cc4a41840602147ea8c6915b231445f089dd04a2053cb0f49df9482296249ccc1913be319c629851112713fb60428ad913165a745074feb83da5a727f4c6cb1f1b196c392941f10920bc44934a61874a0e1c3698a6111c93dde32d941f0d3e1a6c7c6837e83d707ac5c74a61adee51ea0f5c1eb05020e1c58f83a50f76297c0108a5b010a1aa4429886123622e2a52fc387041d290652f8a4114c2295c4c88a0f08b6053c1288f98963f190c140820f0c8e18fc58f84db18dd31562be944a83d726f40f58571171e2e240f58b6f0c861aac04281e710524ad442f8393222a46c43dd8c5483d707ac9c58f7683d728ac0f582809f4314e48084f779f123dda6eec3931bb93e263218b889eef) (q (ReplayFast.packedGroup 6 0x4a2c33e946d2ae12a4672b904504e209d483690a10cee5c624d0ca7b13422a442139494a51719d489a944893e3191c51245238a4627c2694cd290a461a0c4f851d18d6e1bac3c48aa38c862a8a564cac9213e1e42662c51123a1292e93184ff10ba409c8698a4314961edc6624aa38c8e2a8a7b9c0ad1ee51f2e3e595dca4f719d40625279880646aa66fc6bb19bd48c604e8e89246149c67758ddea4633b9446947cb8f9607128f7c67724e108468f79231042149d6a30957b0c6d2aa650a80a7155139162c388209c671d44719826f1c8949c633a81051b2949a632d86d10503171c1404fe5840641b48088ef721b6433c7f281970bda5aaa41fc83f0b392bb63888926950330ec22d8c328cdf456c9e4466d8cde19b45f546c78ad22bb2338c6c704a2588447043ab875619c253ac0cd06120bc48914a698ae2158c5404a6794ea299c2618a689d3308c47b14c4d8b7658746264a75897e12f453a4cb988163a62364c6c917ee1b1460646c98d8e1b2465c5265814e2cda111c2692d52088cb334a1f9436191c2568a1e947f080c77b906d1eb240444c5819b147e0944b555255a37a0f62876c42713c90fbe64b83eea1cf1aac99d43598da64a5c1ac4f17a1da0fac9bd4eb7965e029c53848a19d6e3c5c00140e181c22282840c53928b1408631a86370b96118a7e5d71d00a60bba628ca6f0ada217c4308c50873f00ec1cf4de5a042420473d8fcb216e37948734f2d9a8a3cb2924d6c70c650cbe907832ea42b48541bf524584b618d25a6c643169947968f084610e8525568f280a10d1625548f04cb18d761ae465852338d063d8a0f7c1ef03ce2a2a7d6cfdf05b52d363238b4c94a71aacb8249d793ae3eb4529522f98f2116c63252278ada4eb2906c6492a8117de1da837c8bab1ce42fb81630ba93c06a30934d0c6536de2e481631b6d371e7808dc68ce719cc33e518f82b60602435c68110d539e60828bea9943035c1da4c9b993a326c3258ca087f71a7434d83fa9ce339e4221844f1ce139e673c844721f9323637586ef19192cae3218b2aa02b5c6c1634c97880a100c64b4b2b8c8e2caa7d6c1e903ce30da7b3d0e51cbe11148714f638d5640524e9c9ff13a51e4e9ee87929b27364c7d64c8f8806323a7b0c5e10c353c069068f009c3f387c4a74f25a31e2bd2791d5e904e2576278ac44d129d37866de894f08823adc0018f23032e3c524a1d4612af6512249dc9431ec611047b347859276378239cc7390f0a3d82791cf2308823c92912cdd104de374a7e4cfc9294e37e290fce49216a1114858521b8afa1042731cadf141e5a2c5704e1f9cc609c470f52178ae24fb290ac97b06a9483622784451dfd13e611b84f8a4175aa43079670a3e747cc71749a9a37a0f6a47fc9a911fd48262bc91669e6f41b40b58f9292bf257c79b4e319c6610fc71851ffa0fa41e421e907ea3eb007c21b44f9a19e13e472b51f3a0ce111483551e58c6a18dc051868a86170c2c1e382971ae93a2674495e11c5209cc81c4e89a0c23a2481451e39c52415c2229054a3bf07f46ca4ec3a3be09cc76151df9e8a058c7ce51d7882203128ead141256d470e81f844520851d161d587449eff470c71b4e359c6e41f4222907e9827304c65e8c9d0a0e31e2302cf7f1c6915063028540a38741e4220907ca37b03341005129aca22b9a83dc2b3225138d671a8e31087a38ca7bfcf7f0896111483a4f7f9efe41ea0fac0e503e946d6281844d088e4f8413a904c91ff26b428a8aea91bf237c47f95fd1ca908de11b8e550886394211bc447046d463e22d8aee9e6f3cdc863417780fa05da888c8390ff142ae4fb8cad03d229e247fc8ff087a393a79bce570882433a228c40308a1254679b8e169157100c2138450914b15dcaf5451392a222ac28988a494fb290485585630ae22a0c53a926f14f9443e2b189c2943b15c450e4b598ae22d62855c56304ad4166263853f07d6156a7e9c6b7175d3ef6292859f231e44425fcc56917f12f9e5f395dc883b1b7442f8861105e107274bc577031a5a5a734c0a1013a0b3271cc5bd0c9617ca628c63f18a12fa67e98c612de62faa536c6fd1c7129565338a6d084e29525efc08727aa0b3a5acc563146129de30986d6949b15a453b4a45a1562e4c2878b9694171bb452249918dda1aa482c47618aae482a1a3c63f068d14fe26391f284ab1bb43c4419d84aa06744de84298a26270213dc9950a26264212ac19d0a563ef20cec077033a26e412a819d04f610a429f86e110d21f4457c82fd17be289a29fc6e110be1aa4b938a0a885309ec0ce84290d6221ba1b3c36724fd10a6370885f105e2ab4b69859d16c90d9e0b6827c84f7067413d86e110be1aa4b938a2684f718fc0ce827b1d2e29345f491c084f70674b788b650dc2217c38c8b5c84ab2d640cec36704aa1af436d885f0d5214fc214819d221e1af436d885f0ec221943cb86a92e4e286451582fd00fa09ec3098a368ec31bb454c8a09134619040f387911cd215945618583156d06762148aaf15f62dbc32089bb00fa28a435e86db10ce1d843768b73029e05dc0bc819d2bb910a629f86bd0db6217c36c836b0d523e84214910fae4e2632214c6bd0db6217c35497270db214dc2148a2e9f431ac48e1453f84061b641b5853f0db20dac36c853916e610a44dd4ecb8d62) (ReplayFast.packedGroup 6 0x4e401681591d122b9a070c0e116162912070c03301c217d419b40e18c261ac4aa58b0b0db2089c2bf8315006611a42e081272c5e0564780957f0a760ff419183a121f2154445694490db619dc33a885f1d121fec5338e631c6a487c8f18f6701c2371a52bc57104f709ec295851714ad2c2e5418b0a9343387c4d08a64866f170409386b113d2251c02b8959254e437419b8341241d182e1d486d30c152c2e0198127070e462435886ff13e35b7487c47b78ad213fa05fcf9f1bf900ce01987b713e202fc0ce91471bf902fe0198b0b024e02fc6fe4b0b806627c4452c3911149290e1c784d893e327c43db81d1006527c611380328f6f00cc347838f072206740938dfd0b062552113c6b1024e17d46fe822712a912be6fe92a3095d1a3e35888928beb0e3c2e081270d6237f4adb865b249113063768e9e806727c40198b5d098227c43eb425584aa01da260c4c113e2458403b863f1681130630989f10066533c13486d9024e08dca978ab3173628b457f8251014e0da476d40338066130428f8b5a898300cc26080770c7e27c45218b408983184c0198b670d72289c4f88a43024e0ff411b8b5b15f2147c32386db2ca2217c5b687ed191a42cc2568b6280671af401986dd10be1fec4f891610982049c1fe8237208e462c84844dd8c8e2c22260d089006512be1d292a6806727c48b086bd0066291436d885f0ff612bc09383fd163912be4f88033148a45845a0403393e2458401986bd29661b6c42f87fb1456100c8c58a2e806727c48b086bd0066049c6468d6b0a3e0cd627f8b9080671af4a5986db10be1fec60d803313e24584a5986bd0db6217c3fd8865107a21743db87ed00ee184c3588da9095e341c3248335284227a45859166866b0cd457e95c9160112be5c595c917510cd612885bd1a0e17d43248067066a0ff42f1869b074a1c4a19ad5f709ae13745c1890f0d1e130409690b3066a0cc4b4a84af03be1d5cb274da993e24584a5986bd1ad71b6c42f87fb2ca22e44ae48bae991b170432d86330b065b1a60dcab12b922ad25a0d1c100ed2a4607d82ce93e327c401986d9152227a40e5830f010e5aa41b48ce695232a444f8803315722ac425683f5156e3e5c55a49f1952232345a080330c261ac44f886b928ba1aa48d8878910c202142928c1a991b2d045488c8d027532eea768076992b0e1c1d28f76991b1aa4358803315222d0437088611836311e43388270e39306e74d962d17612d065488c1b0c8e2d0260dc6e110ca1f943098a912c62049c1fe864715fa2c145848c2716012d0657e852516092b9e6d4915109fe1e2456186ed074a01dc1c38f7695931ac4aa54a9fa08a395c13a90a0952300cc541c6b10af2552a539cce715622a6455e8a09156a029c2138ef0949719f42da8a3f83fa096a50fd181223127c65c58525177d1c0e11b812685c71bf41674033833a049c0198237ae3a015c17740bf8cb602fc1f594488277021452d95dc817f196ca0b94488067184c0ce85c1024e482c36c83652e3e1ac405f8503046e533c8c4813b05c61c0c1268ed50ae60cbc019805119cd1c0e36c90d322a213fc731851f15cd0cbe33d9097183504ee05f8237033a049c4aa8c8d14aa462409d952f0b82482c36c83650d6250c49bd870313e2339c04880f9065e0c5c1bd8a4b11fa311a4f8d0d309fe2b22381c19d024e2954a18937b046e1704946864912aa303c8c4813b2a5e482c36c83650d621b7442e911722a2339c04880f9065e0dec47e870313e108de05f82372bc5255632d928c846f0674093840f081a02fc2e08f0124161b641b2971f0d6234dc64a86850d4e55fc35a86dd10ba445c11b8583197508de093928b14aa4a3411b8ce70c92196c3818ae0817f1b640ce8365024e0ff45a094cf0276462451f8c0f0db6217c43487fb0fa202fc4aa8a1f150629ac58e965114e52a0e1b281272e3e1ac476a8573006601445414a1fa1a62c748944955817e1b640ce812706ca2d04a67813b147e303c36d885f0ff646241fe8a9f14ce287c4aa80510a622a4250fc19d024e0ff436c8b4106ca04ec51f8c0f0db6217c3fd8a67153e21943f2920b0cee339c0388d6b1436287c22b4d6b8c8e2c1457e8afb180307b47de4a678dea299a54fc6f5017e1b640ce812706ca2d04a67813b147e303c36d885f0ff646241fe971f0d623b542b9803300a22a0c533ca672bee2ad2541c5371521299e3238a9e806747946b5803306e6156a52ac677251902fe0ce81270db20d945a0813b147e4624a9785c10d6202fc19783171496300454140bf833a17045a08127251a1974ab8937b0cee1b641b2813b147e303c36d885f0ff64624a97920b07fa1ac437a832f06f645446738071012203e447e8a1b017e295453384d6a2a3191c54c4a3faa5e482c32d928d0b0614c451f50498dae36aa7ecd0111522262a65dc4c70dae3f625a0c19d024e103c206971f1a6e32ea541d0492ca21bbc68e8b41014e2a0a65dc6d9033a4544093840f0b825c7c3588c950d0a32ea8a8c19d024e54bc2e08f0124161b641b296670cb64a342c196e106e63f9629c8fe4991b323428f80848d131a244144fdf8ae244623efc7df2b0d325690587a4865f1b5c1974c25a9ca58fa598d3d5210a0242539cc25166229cc8a88c94917702dc7ef88baa5332d54aee528da892))) (q (ReplayFast.packedGroup 6 0x1b640ab822702a617d4143827b06be0a8629c9464850f1b6c42e8805081e3bac14382a10aea077a0a9c69b0d621b642bc82dd2d2e25ec0a942dd915a1b6c42e880510ca20f4150820b09fd0a865908b4f0c7e191c59a8e131679089e00988ad0db6219c41382270bea09ec143d45d09fd09ee38e8b44844f04dc2f1840f0156004c45686db10ca20f442e91170db20cdc1b6963109fe15e42b8820b098e41640ef897b027222bc2d48f21133a5a644cd420b94fa29fa0efc18f20b1055ea7f88c311f613fa0a9c36d044d05466578c2d18b641dc53d40138e06004c18a80ab115a054436c836d04f62c6c05385711a3a1e220a8c647163504ce2e08356802704dc093840f01561b6439191790266004c29c87ca82670c5405585c1024e3c0452a94310c7253945394013826e049c20791790e460c54b8f840d0066355c2e0861d064636ac0098133005a08243d2829502720d4c1a796711b8619dc7708eed1a8a0b7414381df1b6e04240a941338026055c09b8127081e45e436c803301561c8c50382a10b825c7c20688ad0db621943f2831523c205640c7813302a219dc33a825b2ea640ea0a8c12707fa5c7cb38829306de315c1aa867d022e46b447e89a1142d04ce0c78581020e1b6c42e880510be1e9c2699651190221f432482e5072659c41aa827f0526051408b96c525da140466f94590cfa036c033849115a60f942d482fb11fa0aac156804102a20e5c39f92070e96082c0998f3c82a329242138a4e8027055c01980ab026e1c8c15085c12e3e049c206840f1aae22b436d8865107a3c0458786eb2ca2296400987a5052a0924b38864902a237ec5104013a2f21704b8f91e102b2063c45686db10ba201418a971f2ca2320443e801314b219241c9829306aa315c0a281170cfa47cc28091ad248e23f45104157826e5c7c093840d0066103c6ab85c11b5645e439183150c3a2c0426e802d04121e9414a813906a60d3cb38867702ae3b846db8d4489bb1704b8f831523c205640c78baf10fa0e4c1aa811728b216a447e8a2e82a7497c0a9415780660c8c58085c91dda3b840ef815705ba4ed21afd4d12ca10a8601985c1026e049c206840f115a1b6c42e8805222e02ac36c8723140e1bf48bc84dd005a132c0ac909106be1c240c7855b2bde063c18a85c12e3e299cb389245054219dc33a81050b523bda384c127015629549468ce70c9256ac84f435f815600cc2e081372e3e049c206840f115a1b6c39186d9140e424426e802d02b2132c8bc86fd10ba201488b83151e0229ac0c7855b002635fc5338fe48027445cb3880130c920e4c384835e94cf00b40ac86fd05260dbc6bf8c5706aa19f40a2811714ce0cba535c127015629549468ce70c9256ac5554a678b52140447e8a1b084e40aa26ec033026e1704b8f8127081a103c6ab88ad0db6219441e91e10f4a0a5412496710c92411c26e81512121281e093840f041e14e48bc87cb84063f621abc63906ae59c2391c0ab250d1a263698389075e39fcab445138d52144c42f86db0d025222289c7fb0d1104de2898137140e29aa09bc7230f9604dc5414a078b063e623e5c7232111144e36c87cb049a22b43e58a6b0a261c0c50347cb8fae144c1c487ca940f422453347cb8e461ac476a908915a11c8e38185138a261b643918a6b0a6a0934b1887cb027a1bb49368d388e471b644ea85130e4629bc8138f990dc2160c42e916d222e5a62391c5132c6213fcaee8a6d0dc21bb42c1885f152a327c3918a0695a31aa43708c5114d92a0e886878894db57e4aee4a679bea530a522cb210f11144e05586d90a26080c093957f06da093429d8fd893e3154c3194513862a144c01983ad075e0e4c093962f0b825c7c05586d906da0564abf89f12d22339c5f584b705b6041432481e110ee1424aad8ad093e31ac433b8a552ce2223e1b78ed48a2702ac01986d9024e4624b1785c106da0564b0844af8ea238cc71242278d422ff2055c2272bc602aa113c0330156038447290df0a061b644ea85130af2477c62b85b481c337f405595e3015600cc113850301c10f36966867c81c315e487c8e85115e30747e140ab8066038425780aa81c337f4055830f015600cc25780ab044e0384019888f0d620f34b708cd10dfe157442b86b72531223e1c383a128f643e4b7088911eba0d52113c0ab061e089a257c67711c9089e05580e1006651eca6795c08157184c1138a43044e038401984af071a0b1c16780ab0752239460a83d905e63172055c6b124120e3416780ab0d36178c566908527f119ce2f190c914d916fe2c7860d25bd12be01980e10d6212bc2df45f5964204ea2dfc387074243e41ec8a6123aa46f48b28672895f2a0c113435f96722d444478b24844f0d7c1c78227059e1ac42574227844e03840e8835f844e00cc1af838d059e0e84055869b0bc6251c953435f80660d7c1c383a107a90d7e11380e100660c641c383a128f643e4612897b06be1a6c2f1962f24aa0a5a19bd1d9166102aea3d828d04c60e1c78883a106321ac485487df24e202ac10092a6844f0cdc01986b10bc61a6c1318226866f462401986b1044f27c4aa540e19616578c585803308d2162cb8f85c101c219dc319845f1041038636c812701c21034b8f8033081e355c26385bf0bea0fd42e08dab0d6a2c2cabf85392102) (q (ReplayFast.packedGroup 6 0x2e9c5de850f8a1e1662340c647000e1a040ce89d187120b7247dc0070026017c5bc4683977a2e645b28bd70d7a589a16ec3c105ba052476a42dd85ba5c74351801f00c9160632385810d03004c02f8b068ba718f403b458186320b76177971d289a509c1e082dd003616040c8446f8cb61c943414257814e54ca02fc68100be0ebc4e888fb28ba158c321858304ae55bc53f85d30dba19242dd846f24f9274602f86430d020ebc4e880770dda1e243dd910c93a3017c47dc1df0d01017e340831913a2017c8b045d394fe095c9f8405f8ae2190c51e8b5924c6217c417892700be174c47d85b70daa36aa493c40514551a0e86f89268d032744340868528b91a064e885710d021a0c003819d22c2289c51e9263072a21a43e8961b04f628624e8c643083a101427f80130eb11a0e00386830ae228a2341c681000e1a0c0ce49a19fa25aa493446838c86001c19b841d0462102c57d827b16e11a0600986810ae22822340c643083a101427f8758883b1aa420e86830d0253c2435c52510d5259e55a8b0111c22ea2435c64300f61014435493d8ada15c44c948fb8ae228da475c56d143923762778c1d2d7a13b2338c5b90ce1230e2ba90588a7f15d429f41f7894a07da40fc659103d0c1e064830690fb15cc2da47cb8cce352a3d2c30f1d911e1e1db89fe8e8b298487c47238da62f6a379c3750de51c261758f848de31b0484746898326305a16ec0f50de1098e45186452aa909562208d9c800f001c12a8263182a3f344724263800e095436c8263061e543446e874504bd098e131825505ba0742131c00704aa541413183a911ca30546a54263800e095436c950503f60e3c2c283691a75095600382550396098c4f44357aa1a0d5c8ef939486af5434187942105b612d46d38fba84c70e9414492a718ba199c24b942084ab001c12a88d10da60e1c18c878304c63094acd4255800e004c12a8357070e0e947bb90f7074a0e1c7bb80770dda1a2455c8a09127a2ad2344c3a5070e3ddc03b898502fa1eec5fa86890ce62cfc5828b0119562c0a344cb3f160a215457f46858b062d6212ac00700260d5c342846911a22a1487b8cb104a91a160098357000e0e941c38a851eee1eec87b8c0504a919ce1c396e086af1b641ab80068beb16f4291c4c30a85130662b8d9e86af0e943dd97291f8e35f41a9c3690ed90b7636c8013000e196c1d296570c3509eeb8e82371f96006c00f8ecf00ca1a8c0c8944c80cb008c6d78462800f001c0328013179a09ec16e8bc510aa5bc45d042dd84f6004c03286d903f60e341878959254e0da41d38be90c36198c25a867c84f7001c0098bcd00ca0b745e2827b00ee21545d081cb07ea09fc5dd845b1f16210c4308e0285bb001c0328a3d00262f344e78d2906aa2e82143c3690f0d055ead591af1831001e032835305ba5bc4003926310ce209c35b815710aa0a1c5c04157972e148c4e24007861e055c00342dd85ba51744e842dd871a083c16e43558d6648221a9c01306a62ef403283550f6d0d4e52f806500260d4c1aac63f00ee09ee18783c080cb004c1aa827b169a2b0c6a88065178a15a419bc25924661e22032c27b06aa01942fa801306aa09ec5618d5104b22c3c5a686a9147a15c48ae89fb172101965618ba1161e102c6ed8835100201945d7427b866e0d5413d835723a6498c42f86eb09810d5e19b83570beb0e3c107435786aa0cdc13d926310be20bc3759217141227ec515427ba4c6218437586a90c8609eca7d8b0484f71acc2bc919704f50cde1aa8013066e0d5c1bfd26310be45c437593ec86af0cdc1bf926310be1914118835686ab004c1aa8bcc89bb54bc97880b71d9e449a1aac013160e13748e9835489bb004c58386b70dd6191ca27878886ab004c1aa44c1a8ba4fb2239c57d098e58221f2cba110aa2f121bfd26310be1fec1bf838f0af60f94559871900ca5c0437f43e595c615b48e8437fa1a647421abc82f06ae176a1afce21088240fa13dc64304f50d5e4fd852886ab191c1a9c4ff0ada2e6219bc643066d0d1620585da866f503c27f42dd8c86458427f42878a4a1c7213dc4ff0ae2286212fc38f22dd08a636c861a844f1014647420b805a064209dc643177902ae2b6851f0806144a019c38b2ad1004e3098033027602ac36c801306da1a220a9d1691205004e105815303a2004a105c0330276077e3698e7282a73b2c009415186322f3c1bf413b9bfa004a09bc6bb0d72259a05ec4271dfd004e01980ab002604dc36c90df0da60ebc1c2836d017904de01980130da604dc358971f024e1704207840d1aae1a9c6d58685052a3c5a009c13b164e004c09d908914ae13fa09dc137002602ac36c88ad0db6219c413813b02a62a340a883fd0416077c3c4420b854233420efc63f08e630f454a88eb19b5054645686db10ce209c0a88a8d10ca1f942608ce518f6309c66d4153826e02ac01986d9041e054c09d8013026e15e4358943516aa22b436d8865107a077c668820b0f11077e0098137081a103c10785790d6250d40198319027602aca7f853f03be0dcc77591e10b0208a46d5825f06a60d14aa783371f5a46b409c8f21139d055e1c98d3282a70db4339413b82a6004c45686db10ca20f484484ff02762a24543857124de29320a9c1371f4200cc0558013115a1b6c4338827026e) (ReplayFast.packedGroup 6 0xd943d288df17ca31f456f8c1f1d1e31d23d2c2bb1bfa4d4433d8d8d08cd1b5e15d8dfd28121e94187838d254e18bc76e867d1d5248ea11bc2bb1bfa50340938237281a049c15d86191bfa55c4067809107d6004c09986d70036016c207815b06d23a4c4cf46d7819e035c4b290f4826718646fe86130d620194a0685c1024e04cc88986d71d0501962ef898f00ca00bc3a349e5871234c41488677059501960329156931f4fec0c8480b86c61b3c1b645019d460cac76d42bb9992507c36581350f761b4c885849d0d3e196c2e080a3199a140410c82bb101619f4a5f82b318e64fec8ed823d101e1d1ca0b80592886258c2c18531049a0d940ad8253200a3a544c7480b999204d428085e10b82196c666941f0d961eec369910b093a1a74358867b13ca0d9440585a70b4616ac276815f13aa584a4f2cc950b46160c8b391db282d202e2c4923b054214c4126815f2c25140666485c10cb63334a0f86cb026a1eec369849d28c2028c35885e3002655c478d85830a022084681867b06ca03fc29c84f902be01d44f2450187fa507c36587bb0da6442c35a94e7094e1404aa583648a03339c5798adf158e2bac66d842722065ab4405850099b72b7c575850d15e1333666685e323b24f5433e4ccda6424bcc33e4cc98d621274b0294830a9a50d2658cc7518fa192c63c4caf8c26518217fc2f70c065b2a0e9c0eb05464c040f382fe827f074c0e78119027d30d688a8b788f0f5aac3c381e918692ffe143819c95df33345ff825115dd324e32c861a901f324c0e89365195e196c32c880e995f32bc2bb95a3047d32be64981d1285a08fa649cecb047d303635b878897db51343518022973b0634adb869922d5159e2828567097a2e745f68881110e1fec413965329f90b169be8bf7181a2f942138ac7071a0d941c8861b058a324c81f8c9f20ce27745668ea6993f09c41378e5127aa426a649cbf7181a109c1c68365158e0b1481f85c504d2419c138826f1ca24f0c84d42c5857e0b1445f85e121363bc483390c104e611d472893212199323e30c81ea991b1b4c2c84c89807a0204b8180e51ff5306eb1d915a8ea3306c3a88c8904de38cc27b8dec9913389427b8dea8ea31d4413a82731f0531fe0b893e302d63c124f5d3bf1a2a31fc4f5816f1bd131fe68a8c891b9d31ee63d8fa91d4211d47d24c7b82d231ea60dcc1b09ee3e1c75a8dee98f7401c763847520050c161828e8898b7113c2238273215d2a468da8c1b087e390a4f3d57524752776b5488d70591276e0438a91011d276604780fd2d0126c604289d9136227744f389db0d5a191c3934c518322536261ec0cd272d30b677f9055054642c2610c2eb2365306e71990349833226cb4f91b2969b09440a78f04929f253c5a684451b79305e21c8437019e3c7a5fec6cf0dd12fd66ff8fe3088a3f820f7d5fb0a7207bc10f89d7886e433a0f7d5fb0a72080c80889d7215607bc876878686bf0d7c81e431d863a46925f9c6d3075223da5edc5772c7929ce34e8a72979f3d5c7a9843d1ea923fe21380a71dfd02f656f8af315d62aa447f80bc8563298c1588b2296a354c421c94c1205d0ac617e82b0915712b44554b4f914236f421e8b4d9cda3f5c7368ebd1e312d169308fb723652d064508253087e36f259ecc5d059d2ce6a7282672d4603348914b35a9ca49841be4ae795ce0f5a2e2c5c50472178a598d1212245137e36986b10bba137a50fc6470ade57242018a1e964f51b42c84697ad461a5c13349b58d624eea478c6cf11e1267e4cf89b4964b08ac093499f827a304405b8e4b133d150e2de8542963b1b049a5968f24dd2b5635d8ba68947131c35994432b29126e24d84a2842f085c0ac44df881e137c2068ad496371ab45cc4b0b8d563fb2573d2d707a92b8e1c8966095a307ac6104aab92ea46e46624a95a4561a3449c4a8d871a182a544c6c10dd65474a0591be950f2adc1188b02927714345804003800635141518f46926b1baca8e4359843e24d218dc02d06360d623c2c93b0f0927ce4f98c9303d229c2541cdbf233e4a5a060c3190742030487c4a7f9992584253ec97b2c7929ee29791c494cf101c5334a738d421a94b764a6f8d5615b465c45ff880a17fc11a4a6d897a141c6a94a6b8dd64a12533c4270d8a46aa530c319284d297e25691ba949b1b4c5264a57896a4b7a52ac319075e509a527c28d2dc529361d788f69493028463f4a1d84fe272a50bc1890705095612a8da493e300c476f435793e22942143c5810db2174414389ff061e0d5c7cf42878b02474c47d800704560a1c1f2926310be1676417859d00ed0a1e36c8a07061e0a1c2c048fb8ba21b6400388fb0c35281e2e889ff847e001a4fec6451d3127ee14885f693e30a546d6492786d2032a47dcfd1052208fa342c4f300b24cdc09c45818b0215c4321805f04560cda2c0c581147a289c35e864300be08ac12c86850eb751743c4468580be08ac34283368b03017c115864324c6217c41789270bb5017e3ad8013000e017c2c08a85177a2f5c45b475b8026017c5d3458180be004ca27801300be160427f8ba70d761e243778bcd0b062eca340c6a113e11606009805f0b02001c5bc805f002628d44fd875a8b0342242c088fb0d02004c02f8bf3146a27ec4fe475b974e1d6c5de49fd93fa1b6a4fdc867104e)))) (q (q (ReplayFast.packedGroup 6 0x1194081906b01b603c407a80f31c5e369c2fc906500fe0e7c04080391aa501fe081906b0a82419c07880f31b4e17e4832848908ca036c39487310e661ed43fb84b30b26015c0798ff701ea4174078810320d61224033846501b6033c064894520c6371c8378d9f00fe41a447185e100261864961407f85b21f5403384592d724ffc03f85e503ca36cca898ad11b9717846734dc78e2258d24a2c39307723d341ed89448bf303c4717906708ca036c01e80810e521ccc39687f7020641ac0798ff701ea4174244806708ca036c6b2846b096641a42c983251fb6025c0ea8f4d0012350c831906f0bf2416a6d3cff71b4e38ba2a0c0cf1aca15049be4d7f88ea35fc1f590649b5301c40f084650e5a36a21cfce2f19ce0e7c8114dc382e23cf2232c10320d6033c232906d0892110c832936320cd1196081906b08ca4ddc8ac90651a9711ac8344465820641ac06d91f320ce03ec07880f900ce122421e905d1db63fdc8328095028e1cdc232906f05b2352c3a0446581f64174081906b01f23fdc0788edb028e1cd43cd805108c917e631783751ef617e4ab94465820641ac067846d20d20fac6bf8465082a416c30e85e1290e408a0a3c05108da41a41f58147082613a479e4147882a051c2f090229b6f113422390650106419a6d6c193032e0902081c1030cea41ba6a8c06b20dd074e94d8f92820703f471780f71db600dc0808ff701b6074c6d6952d0206369c04041039b5a419c248810320ba0b6407e8e2f00c203dc76d809502023fdc06d87291aa21cfc0ea8fda9b5b074c83280f71db636ae8ac847120d136a656e8da78f4205b46b54d518e561cdc39481d320ca040c82e82d901fa38bc03080f71db602540808ff701b635447a6873f20c6075c7c9847120d259e40c9890906f2416a6a8c491091e419cab5906884835bd47ed41d38206417416c80fd1c5e018407b8edb006e02540808ff701b64ddc833849103a641b422393570e52352c39f41d3a6ee419c248810320ba0b6407e8e2f00c203dc76d809502023fdc06d8d510e821cdc12081d29ad74a6c79e424180ba178420a8241053233c46a9cf3d09d233220e9c0951c5e018439f87ad0e821cdc01b905d19ce408c0e98f709aa304047fb8d4b83aa075c7ed897b1f2535163f988a68f7306343dc4ae78dce42c24e9c239047649c2448c36915cd1e1e3c389d28e4731c44818dca80670ebc36980330e46507c4484d3b85120b2a697ceb117d606441448e1c9a5331744f441b183a24a9c0d8954a9a3b03949024d15a3ae07aa681c6a90c260cd4672cb2124cd337e83f90b504e639da507c08521b23bdc9588a0f08f237ea66dc36d1eb1310e5158c43170133262f0841098ef1d447444c7580724e8a5bec51523912cd60cc810b012e019c24882d9018e1dac757818296370f9c25c4af7892e2faa579c323029e1b9c563815f14c92b1e60b91dd086e54c4017815b1f9129963738fc4948f142c28289c493631aac58d400380063cb2441c01d27511c9e04c93988cbb19743938e150886385a393c445088e407a32ed01b1c22113c80e458d8a7a162a260c1d1002f1634a3d829321f2005c317831908d2420c26085ac8b1b127400bc31921060e8400b858d0cba096c4108b7c8b1b0e1ca3d829506325b6c59a83a1110618cc34d8a46802f0e1ca3d829506325b6c59a83a10b1a1a6c52380168b1b0e1ca3d829506325b6c59a970901c208fc234829321060e8406086330c9219742c696e110422fac1ec8a3f01f204f4003884d0fc230446978f2b1ba23cbc13987268b1b11a4893865d28f60a4c73290f881c311a4a3d8293052a0c64841970921f20e841c380c10b8257ac6fe8a652db618cc59a865d0cea19dc1ec8e65147e317407c89b10bc644e42c6857501c2093429d8a8f9d1202f24d8c64923b608f49fd805900ba55ec0c88ecf0a7625ec93d85d5136129961c395eb21f21544b849418909b2134560488387420e1c18c9214909b5b5458647279f7e2bc457b872715d51c0e012870286631b0c19888831099291e1c38742943708ac0034743863230940a8421d870e0a4418781cb1b1a314c46689f100aa08748c187431b5e564a4f2c3191c150a06b7d96a90501263e1d787128e430e4c3908c5292cb1aac5c44707a3c6389c22784431c491b5e28a870680cb1864032813380262e3a032c2bb0c3237f430980a3171e2e445588b8b0d6e498c432883d026608ec0328965063234dc36b8b5b08c238e403b4133945615c404290470f1101962f082bb1bfa184c358823907122ce476a80652b1204ca4b2c5ad2b0d0cd636e926306691b5e24e82bb0b210cd635c8c76846f0db446f4133857618646fe861328c208dc2f081330dae476c2188463019e48b41b4833511be2bf219ad46111be29043238334929f286c27f8a648daf18641b48133046e0aec6fe80cb033a1b5c9a889e48f4b19dc15996708daf04cc065819d057637f406680cf08c600bc302c3890522417a099c2370bc20aec30994610c3204cc0678463248612ac1b486050cea2b2a302c6191bfa1e9444e89e4826708dc2ef85e1057604cc30c8dfd0c265184051922d26a21b5c8ed843122ae118c06b849f248a4a5402c87a50cfa53545c7894f0c0a291c547825114291e9646f8b8e8daf08dc91685e10576184ca3086190dae) (q (ReplayFast.packedGroup 6 0xb9c0d98120808301fc0059065000a3fdc6b2929b1e7a0104717817120da020c2d4853881074a5c017801b02be1b8c53f8a391ada17743e2841680ff002c8328001012238bc39880010016419404884a71aca020c7c9807f23e60fa4063843702be29cc2fd407f80fe064c76d8001001641940488e2f006e4174044902319ce4c0494191fc8113002c832808920d20fac6ec408988da3b6a041c07f0002002c83280911c5e00147fb81631e7a06ac0de8fdb03b613a476d84a7010647cc0448410810738bc030905d012a020c622906f2046339cb584089a0ba3b6c2f0902319ce0b3c186407f8002002c83280911c5e01fc8368f3702e23cf408b908680ff00147fb80012619001600080051c5e01fc7c9816125223cf203fc0051c5e010600080888077021c76d400d8002023a002c1e100e2369a000c00108ca040c83580db001a3fdc0c2800520ca0104717807f191200f4394872f0eca1e040a38fdb007611d40f881f31db6164c07a916920ba14f41dc818320c60444092403b820e3b6c0068ff7028e3f6c0ca8f3d00a6000408d803b0271041e0029065020600347fb906b020e352a01dc00520ca040c835803b028e3f6c0c9800520ca00040068ff7030a1194081906b01b638bc03f8c89007a11d4394872f03e23b6c3b2878101ea07cc82e8593077245a4831853d0696060c0888f92828f00148328001001a3fdc0c286a30d3e1a94232810320d6036c6b280411c5e01fc0308c8908ea1cb476d80f50bf24174741956b20b641a42438d42808300143b59064807703c4005c4751db50016000800d1fee0614232810320d6036c0028e2f01f603c4028905d1db6025401d906d26ee419c03384890082051c0468f3d039200fc00580a90e6a251439f906305b21c5c8374147801a3fdc0028e2f00a203c476d803b20da010407d905d00021194081906b032e0d2c1bb8f931fb64cac0a34197a0ba3fdc83183db25a101060c9819703363f6c79e84e91c0900ee0028e2f01e23b6c0068ff7020641ac01d8107024100ee0028e2f01e23b6c081906b00760794020412188da41a201dc10320d604840068ff7000206142ca80051c5e03c476d80fb20ba373401d81e588da0fac834418583b2075c831812586963e4a020c0f11db6000434f86a501923594020803f20463cf408d8aa6824300347fb80010d461a7c6b281691b7e3e4a083c19b15a100160068ff7020e3e4c0eb807100c20004081906b01b64ddc8338489030a03d402b905d03ca1cb46a1905b044a048404d809720d23f6c092800482430004038800d1fee4ddc833818501ea417403081071f26075c081906b0912036c02b81e50e5a350c82d812106ea418a0f2c0710002040c835839f0436523a090c071001a3fdc9bb9067030a03d482e810320d612240838f9303ae01fc030846507723d34394877b073e07d42f0859303d658d2083c001018f048494b407f801a0004351869f1aca36fc3d0400d80021a8c34f8d6501f238bc006906500fe36fc7c98f3702c616a479e84e90a6501fe00690650192033c0668c7320ba317476d80f91c5e000434f86a508ca040c8358d6515ba1ca43cd846d20d20fac0c396331fb6187401d887903323cf408d805b23c224ac1129023290e416a01dc00101920a8c811805d1a6d003606780cd18ba031a005c0010d461a7c3528d65053a3a0c82d400185a6419403f906d020e38bc0f28edb01e63fdc0b9810320d6165407a905d00c2119406d80c91aca15048338489065a41bc16c8dc5001a4e8c3f98f93000200e401d8f4d0e7e057c79e902320c6075408b83511fb6483c495855500150cb6081906b0a82419c24481e51db601fc83681071c5e03cc7fb80f520ba1194067847726ae000423c90630e220cb443e858e88f301847a68d4488ef040c835854120ce12240f28edb00fe41b40838e2f01e63fdc39987f7114d0b4e03f906d020e38bc0f28edb01e63fdc0b9810320d6165407a905d08ca17e464487330fee3714235906f2ac641a20f2c0c9019e03340f28ff718e641740838e2f012a0184232810320d6036c6b1846d08ee11e423a906920ca0facb5081870c3a3f6c169906f09160b6459a8add0e521f4c39f86530ca20774a7b4b35820e38bc03f8731a0da3cdc0b88d6a85a7040c835846d20d211d483283eb2d42187406480cf019a07947fb8c7320ba041c6bf905b05a60a74142879b2026376467341e5820e38bc01b807f20da1194081906b0b2a4d5c0b9872f0f0224a47ed873120ca11b40f24ad19b5a3cf2083c10320d603c476d8107058311d48324107820e391c833410781e23b6c07c8ff700fe41b4081906b0ed64194236906907d65b1c0c3853d1fb6065c0ea82c10306041c088876fa52e3e4a160c76f0fee0b02471c4f703a51dae07880c78e623b6a03fc07f1db6031c8328731820611d483540c78e6203e47fb80fb20ba01fc76d8095020641ac2a090670912019c06d80cf00a211b483483eb2d8e061c209853d1fb613a40ea8f3d15b62cd43b5906f018e35fc7f3473180fe3b6c081906b08da41a423a90652d42032406780cd030a3fdc63994e7260d061676d8e2f020641ac0f08da91b4e1da43bf847520ca06142f7c92908da3f6c0f2c5ef20d10616081906b0b2645a429e846d20d2155c7ed819703aa061203fc54120ce) (ReplayFast.packedGroup 6 0x2c79e80db20ca011c0298fdb0216025c0068edb00020a64031801f00960154b198e2f2046187403081b305a20a2c82d820d05061e7c00a83e10285018e06d9065001a3b6c0009211032603747fb81c300c503760058f3d20da014c7ed810b000a4d643a7810280c70e4403140db801a3b6c063c0011aca4f4478d912d27f1014e0068edb0002014c0c993db0e8d014e029906b20da12742ab957120ca002c79e8005018e3e4c08493590e961f54ac280da818f12740518001023e056c68b961080a7003476d80011aca028c2ab818708ce59cc00f85cb036e4904a14913f0cda494a006d06d00163cf400080a5007e00347fb80df0336038c0298fdb0aae44d47c8906509aa031c7c981310b260c92063c557092659e4921838b05264f9c42485ac80a700347fb800b1e7a066c071906d02160754081874f0c76031c832877d226a1d9c755400da0da028c0058f3d000a003471780dd22b2419c2238add028e3f6c0cc842f022e038c0299064828f155c98a80e2828745648334141a0460a8c82e867b01c5049625c81218af21042071d06b0582038c08ec0010121038e83580e300163cf40028e2f08ea419408e8add0e521ccc23687650fee41a4051915920ce12242598593064a5b1c7ed853d15b6045c7fb411da0d647cc8ac8120822f002c79e819902161ca439587650e6e045c0c1411b80163cf47ed81991c5e03748328475085e41ac836811989261efa08bc00b1e7a066400081dd20c612746388c63028d035624980010651031e0058f3d032a042c002906d018e4d6471780d520c9040e0058f3d0ed24c7a06dd14320cd03561f5805111cd031e0058f3d03aa195483580e5085e41949bb913520ce14f4223862c80a714f489a404d81d64ba2021d37722b201068328d4b20d5002e00590671aca0104017811b023a014c83584950869010606d9065018e41b40008041089a0352020c043022e3f6c08180411c5e013409c40419fee036c83280c720da010c0208593000a00f4397878112524c3c76d410381b6419402180410b56040c835411781b6031c021804127ae51a409e403d807a4d5a005c1d3022e41a4000804327263b6c06d9065018e41b421f800509ee002c06a41178002010c9c98edb00a641ac063906d0082164c002929b1f2613dc2d58ff704823104494405381b6014c83240db81b641ac9bb9067018e41b48ec8e2f088e031c06d906b23b238bc0218acd1db64ddc833805b20da001456e87290e5e1d4c408812509a6050408b81191f263f6c27b8154824b031c83680410b26001429681d281b74ddc83380c701b641b2083c67b20b9031e063906b00a64194274805320ca010c00093f92b5e079476d40c78b4e0102029c1030087359402080431db600040298f0280db476471740438082164c0219065011a38bc0638ff700da41ac092810680db050c7ed81b5018e3fdc0468e2f00864194020857b029641b4274806c8297027c06e81930b260014000937720ce111c56e872b0e5e1cdc3c081f303b2418c24b8c711696051e82d890920b9050e0638ff7011a38bc021906500b601042c9800512521dfc3968add024a1e8c836844720ce44ec3098898824b4ddc8f940c7811a064c02081ab1fb6074c2d580c320d638bc002872908da2b74834915923e5030e3b294a281074764832406dabd61042021c04301ba037c0418e2e80870104036906d25363e4c02181930b26001423a906b0b663fdc0eb8dcd0cf6031c82e406d83a601b427b8dab20cd01b60208193000a04943ed80c320ce11c483491430a7a050c7ed81db00d9050e8a180411aca06d476a4125832601042c9800522c61e040aa871f1fb606ac7fb40c387c210fc0218593000a3594ac2842b2cfa41ac061849120d216ac8378ff70e3e37343bf87570cf2055482e8fdb053a43cc82d4111894a2faa083c00515ba1cbc3c085ee8013000400482d720de31248314103800211d49c98eda8083040c02087c320d9040e02085328153186c33d8dca80830104833937701520104833946522f90106054906d008241ac06dc44311c62e0a06ad2911c5d02a6274906509ce010483580010a7211d476d80532726106c920404180024cc2005d2e315b900160068e2f0e6200147fb800100164c3201bc67920b9002e0c980411db60034717803701ba002c83580051fee19d433d906f20ba0b6406380a90e761ed418183b72345031e14c82a3101e408a044d37720cd020e91f8ff680ff04f409c811d09d901060028ff7008207040e180639aca1bfa020c00b20d600147fb8001010e38bc10085b320da3cdc0b880411e79002e0058063010e38ba031c07f00c6002c0028ff7000208042d7906d2726370a03fc063001600147fb889d1c5e01fc8f392fb1e7a006c0b1876e80ff359400080051fee0354031c00b000a3fdc00081bb03863cf40318e2f02c63e4c03f8207252e057c0918bf314fa162a03fc00b000a3fdc0dd8f3d00c638bc0b885a920d9018e043800a8083014c8b9400b8082002c832800100c63cdc0488e2e80c701fc0028ff724ee35940028ff70016419403f80411f2655fc71781631e7a1c24274805b00c6052c0a1406380fe00147fb80411f263594000800b20ca55fc71781631e7a1c2483180631db608040c981ab1fb60444071800126ee419c2448dc120b6))) (q (ReplayFast.packedGroup 6 0x43e010805e821b2f44575842715bd042eb698aac821335a45e64107909a3562081ccdd138d03b61a782bc81d72b7c6998ae081d306342bb94352b021a640a485872c8231ac99e8f730cf903961c789a881c721d43bb8f4a81bf304488d40dda2ee3ab206dc12d16b90356043813e80471704011823904765c8423091e0818f192441f40c38dc2343443340bb84a2002205bc393072a29844dc40b1937e184c4e389c1137a1b2c25e8507142601dc33596e5050102064e480b1016e160c4e186ef0d56214c4188080816f27044e480b1137e291c53389bc816326fc8b885610117160c4e140898d762702041d10f0ad2160c4e2408191c2268a036ca79084e298a031caeb15be2b3c55489ad142a109c766404d815e0b2a025ce5904e6428a023d6231cb1010e92789da808315dc3dc403f9b2e382201ec44d089e40cc89d903680772ad41188b0080733cc47a482751bad00365e884bb038a3d62005c18704b65122004c00500123fdc000800b08660fcc006906b0b56011c01d8200801b0034834952b000a0fa4219800b89420016005800500123fdc00081ff02be25ec87c400b80123fdc002800b252e25ec091815f0b5200247fb80010072081a005d06d000a002c6b2815f14e62ff419989d4807741b400583330f8500e65f98bdb0b1500de252871124b100167c9800520d600247fb8001001f16ac9984005801a41a40048ff708da11ac76d906500ae251c49681931fb60014074914d1c5d0016253800b1e7a00247fb8005229a38bc8f980390102030c3944009801a41a4004848d20ce123c6a840098012003c01b804120d500de01d906f001241b40078db71c5e020c01d906f001241b4007843f00d6419a007c03b20de003c83181d9001241b400690690136002c79e8001006e38bc01c80e50086018a01bc03b20de00040079063007a00fc01b804392062f5201fc009001a41a40339067007e41ac9bb952a807f019c833906d00163cf49bb913320ca55f426a894c807b03b4075803c806f00ec83784a5001e418c0ec800920da0034834809b0002497439f87b50ef600dc76d809d009600fc0c980b105322fac176931320b900fe0ec800d20d2026c39f877b000a01349b6803da0ba19e4835403783b2002c79e80050336038c02680368077003c83181d9001241b400690690136002c79e82e50076419401e8edb007e037c071804300da018e0308062808700ec832800920da02240218e2e811300f476d80e300163cf406f803b20ca003c83182e503b20034834809b26ee419c03387410e6e4c840a08cf080c747a49ab403d80764194007906305ca002483680011aca4ddc8338067007a41ac24b8fff16362b3201ec1d9001a41a404d8005000203b42ca920503264fe201dc00d20d2026c004906d001e418c0ec82e5007638bc04380888077018422680e523d200f2007c00920da003483480010076125c638905b001e41940318e2f00c21134072803d0e5a11c476d809d189241bc39381d503ae3f6c7c9811f1a2e056a031c00f20ca0034834806320de22a40444063801e4194000803b092e31c4006906900c62d2c04e808988e23b6a031c00d20d2416c310800b1e7a00046b2905d2642408c1068db11db602dc25c400f807601b4004906d001e010e2238088801f002c79e8039000200ec24b8c7120b6002483693570e561cdc0078edb03362424083400f8e5647e4394879b00163cf401c8001092e31c482d800d20d2001404e8fff159a312414c819320de0b7c007812e80770024836800b1e7a00148358595007631d4717403b81c600ea020d06d0892110c04490648013010c004804101c600ec8f9405393123d343d64041800259d2004c0012cea00140058f3d00a638bc01c80e501021ca439680410086419c0718edb00ae018c7c981d70011018e02080e31db6015c04e8b830086419c0069069091a0f8c002800b1e7a014c717803901ca020439487d5085a1b1439680670a06026c0008d651ac6359c00481d5030a07647ed9063023e5214624835120de483c2f391e104121c54086810f101a5912004c09d001a41a424680670136000439f82d100122fac82e84a520de1c9ca65905a80a70474020c0010082125c02984b8808300340204053a0ca003483485a708d641aa021c0010086011e2508328801b014c24e8143001a35940238e2f113a54641c880630b421bfa031c0471c5e546444e808b00160c940e685770b11011e023906b00c6022c7fb800b1e7a02ec2c9832510fe3f6a05dc005008e41ac244806701163fdc051800b1e7a00045f582d101763f6c2ab81870b22490c00f83f90cda50a492040bb812e07540ca8d1c80c7018c832843d028502de44e83e72a31022e006811920d6050c002806320ca02dc71797030e5a03a4030808b1db6003400080bb1f264a5c4bd815f00363f6c04b80c703ba418c24e81b307664c1a063c4890146000491a82d117d6127c837872705b2416ca65905c81771224006800500c6419405b8e2f2e061cb40748061000216a419281b31fb60b4404b81db246902de01d808b801a018c04580e32cee046a045c08b0019018e06380539db6038c023c0d5001b12740058f3d00a63f6c085800d1db641b4002800101b6419402380b7248254640c9801f1c5e4d6421784630e9602ec29e9372808f) (q (ReplayFast.packedGroup 6 0x50e30c800b0c9203fc02b8d7d0c26463202bc0130d62050c15f86ff227e184c2f085a1061e004c979800b20f60bec63085850942031445686dd10d21f445b783bb0726015a0a1c00b028651b40ce8c8d131e16420a1c6130283004c6be86b121aa4bcc9c3800b2c0a015433d85e10282004c8ed84370b42031459085790f7a15749fd8191129e13fc28482528283004c2f0867b0d624e1c9d3890c81ff1924358867d0b46552c324867d096a184c30c82db0016581402a80ff06ca06745e8953118ae04cc00485ed213640348658a81077242ec638908b0c422bd41288b688267184c17a910b04d200b4110824682632ca433e40ff8c9219f40768b2880db01b465e40eda1be315a02bc6fd06fa0e0419096dc80ab16940058055136a015c0fe81fb26a23c248ed90a52bd60f3c2f080ed24722432076c055136a295a02ac5ab0c2603b402a861900ae03fc35880ed26ce04c41b680570bc22432098c00b0b064c4207fc05701da19f42f0861900161ac407f86670dfe520c9a0812f86da243207fc0ed0c260152076c0ed00ae178433b93872bd60afc9d980ff0e26202c48640ff81fe015caf582bf164d03fe2d480570016178497a86132bd60afc30c858326fa51946fe80c5010a353c6818b8e81db015c00595eb057e51b4a4140578c32015a075ce7121fd02f63588591286a51b2036c5bd00ca32fc654863f0c965502032c6bf0d8a32fa031c5c30bc5015e02b929300c619ec02b406380c6015c07f806503fe015c07f808f0d621c24031861300161a3c6fe8391037a06bc389956f28da16a49be85830d3a235c921833313aa3bf2032c67700ad018e02b83d10d6207ec07f913c80af018c032801300ad01961e785a52bd5015e6a6806303fa023c03282f700ad0196031800b0c261db492b40639a9a004c30980550cce19a4031893318b1018e0ff84b701e60db403185e30c562432031c00b00ee184c02a934d03fe12dc1b680f917a219242de85a90b0613e45c1852318c9015e6738ac080ab002c6fe8fad03fd002e2e0971f00c65a44075805700aa013c097800b297e39e2005c0eb00ae1ac405e8ed50b82017433a967106de512403284b7025e510c07680630c2601b445686191bfa085c027805900aa007c00d969108725c7c29b89d51efe002c94b8de11bca27ac4ca8993133617b449e9278825f16ac02b80eb017a510c03685c10c3203b46fe80630c26085c02780552d2210e4b8f867d147e14dc1b6812f13aa283a05ec06d0b8203ac02b805d0c3203b46fe80630c26013c0a5801f2d2210e4b8f8463289219d405e8a3f06da237c520813315f902f62e080eb00ae007c031969108c6512433a804f00aa5c7c0a0406d81d6015c031804f00aa5c7c05e806d0cea0502036c0bd01d61864031861317a2170402b805d01da37f4027805900aa007cb4884390d6259c4a24867d08c6129c76a9443171e01b41b98de080db35245388a7900da1142076c0eb003e170403196910d6204d432d944908c6223c15d40bd80c6051c2e080eb00ae0174027805900aa052c30c80630c265a4421c8dfd01da12dc2d985b109ea2e3c05e899f13aa30442a240ed8b8203ac02b86191bfa013c02a822b0296018c309969108725c7c33e8a3f025e03b456f4057829603ac30c801d00c6184c2e096910872004c2f1815900a2015c207813129ce37f44ea8537151d04c607585c10bc6015c02d80510c32018c309801317a200740ac969108721ac433a928b2ce23b542d581310b0637f2098c13106e6050a0a5c0eb04761c0a0a3c5ab29cd050e70f810d1b7903ae8bc80ea8267253c19a88610d52021408ec5710237191c42940ed810a2c8c5318c1f014e0bf468c82b081d7050c08e86190b8203ac0328639252a04ca075c1430c32018c0a394e71bfa0c5433e811d0b825a44b8f80eb02361cf4a738c49020a4c1c51f8c4313aa336a075c3930c32018ca738dfd062a19f42e094bf0c265a44b8f86b11892164408284c7260e28fca328b1106da03ac2f080ed19cd051e08e971f096e19d4b38944900ca0bc457b4143823a5c7c0a184b70cea54ec57b414380c619f432494e70c32184c5c7833510ba445cad58b90823b186408e8f6b00c604742d394e71bfa19f42d4971f20320c540a0c10504b504fe30c85368263285403684ae825f178411b411f884e2eb208ec11d0b4a047430c80630c261704b4884392e3e16ac525836d09f10476031811f0b6a19d4a24811d057637f40318613023e16d433a967129ca512425b86b10dfe25c430c85c12d2210e4b8f812f08c22faca9d81310bc2104c0099459017a4a6c74483050ea227da098c5c1252a178a097c675289259c435886ff0b824a2c23185e3057212aa08fc0630ae604bc08f94492862170430c80630c265a4421c836d12bd047e2b980630b825a4408f412f8ae61bf403185c12d220f6408e811f8cb6164208ec5c12d2259c416d8c7080c7018ca3e971f093a2082031d47d22b2170484b811f0c32184c33b97192ce2532c09780130bc62f441f584130af2083c15a91ad28da0cbc08e84e906da155c0e488fd0012018c0368c9f1d1504be33b96710f4a4a5208fd47d0c32170433b942928da04742b9832f0aa6166c29b411d8b82118cab884ab0f4a178a08dc01b005e4fec86e4119a8da5a4208bc675008d) (ReplayFast.packedGroup 6 0x9f40d7c07d1389065e33a867718b639f20c2c6131779060e09b86171785052e09b8bc30c3201dc5de97110296405a0a3c6c51da1050e47094711c7104de5828143177e051c0c28bbd0c8a04dc03b86ed030504de09b8147030a2ef40ef8580830b04dc0c28c95030a04dc0a186d9177e04d40ef910b030f2d8c55c83650175061658280770c821bb40a38143177e060e35c875a828f2c143238143177e051c0aac80f002504de5e286eb02862efc35c8b0502aa04dc5de86450eb50556582864702862efc6fe8147828e2ef20a1c6a9160a184c5de864502862d8c2c082870d7a2ddc0aa8bc5072a00848b891be82ab184c5de814313422ffa0a1c143075e1eea0a1c6132e222ae45828bbd0c8a1b645e286b724c62cfc42f80770f4e3f440a1827f2cd22dda0a5c1d128b904de5828bc50d6e1bac3548dfd146624bc08e40659786247c09b807700ca0ea447286490f96017c115883f04fe51ea032c13700ee16ec3218bc300ca2f120a3d71124e5050e5de813791f62f0a099d45d165a017a098c389061234ea091c0230e05047e115805e82271b9c7204105880e114a07fd2031e1503ae9328a7880172ee40058bac816f3a0431940b1871a543430586d307521d0a052c5bb21cd015605289c70102015c4e68055138a185c4e480eb137902960008613138a27242b48619139a26f435c8429095a464a045d415075e0c64161812321d5020e2b68e751eda08d2040c083138a00044e3805701022732041c9cf2bda26f404189c7011618644e6408b937a1adca1f871c81132714041c5690ba21bac05b89c700ae185c4e640818c2e27244e38055139e270437586430d561abc4de8405010226fc2bc852f0dfe5c142b8910f02262632040c40500aa273c3758643097a141c2b6922a80ab015404040578db2015c05280b1139d019650d8e2a80af1b6402b8065139e26bc32285d10106040c19b40578112015c4e7858309b5022602b89e1139d015e47d8056810302244de82351066219407f86af010226bc1f3858301163fa403b40ffa3622732075c5ff1381020636585e50c8608d404188350fe210142c189c301d601dc0ef94ab0a5e0202075c6cb0c86227c95f845b137e4464458852f0d22263202ac5d100a9022e31e808b113e185c2c289bd1392101411a88350fe2160c4e18c390c4a129c3248c610cf9022e4c68565011502de12e89c8816301dc31e86ed010629744e040a5939a01dc2dd926310be20bcaa189bc80cb26bc4e686b70c8a1bac931878910be485c2b6898d004226fa02bc9bb016e34ca02ac9c70c86015c032822b02060e3402a89bf137a10149ad83c513d2157430b89c5014a2724036c4ad090654f411a406580ae271c3218065137e02c402a8081135d01964e38643137a10142ed882d1072015c4d18065137201b4044c617139101b619389c080ab1b2c269805501622722032c89f075230541b08a7b151a3fac4de89c5047e040c256904280af271c32189cd050e001c115927313925b9403b85bb0112449202ac5b9071a102c882882d10720e94389864900aa26e426289a280ab2954ab48a1d00ed002e59d8076800300042c1800b00aa18645c7400b80aa18643098bd1023e00042b986b1286a002c02a861900ca3b2c3098bd100ae4df445d8b57014e3bc430c86b100023b541c3836c80cb002c03b861300aa18645e880650b7a192c2f8883d110a4d2a02bca9314c62a5c58e8a7880ab00042c18dfd0002160c309805700aa1bb435488ad0dba217c42e911700da02f631f882880db45b4b4c902680af004c0009443098e002c02b9525043e04e40c7853e80af17840094055801601da002cc430976109c4e040018c264df430c80ff000a002c0009127259a4b3c098805717a201b402a85790b42322c09b842721fa43fc0758449012243ba02ac001259a04149679421017a04c2000c6130c32041407f800500aa002c358858518c204cc33e8d950e161c44183800106da0c6c7db88f6826f04dc5e8414186321f7a09bcc790a863192000c711033a0d94b4f8bd1000204dc57781410dfe083c2d08c8b1be6150c609414197a21b2437e82c50b6a09442818af515d604345db413381fe041430c861326fa001400586b10b4603b433a8c57227e459c0ce82c506ca04cc5e890d10012094408641058c3204140028bb90016184c5e88bad0986150c03b4137987630cc2fa8c2a82634b34970410581fe05043098105026235f409b41058c2605042ae800b000a0674640810519a222b45aa8788820b004c0a0857b232a168c07f80550d62161486f86d317d64fec8ed8e61154e04148f7805682832b240a08b27079a4b3c0a0c00b1592067430980130db203fc2c280ed21be2faca6d81412ae6015c33e4141a7f6329a098c61301fe05049668130826f015400586fd0b460f6401b867c800b001407fc6130016186449981370dba217c40a807712222cec48b400582aa192407f80570c32051c3098bd10016581402a937d0286161463080050b6a052c2f680092d463a9c17484df0d2d052e35890cd2196201c3ee8182800b184c9be8bd10af615e43ee814b000a17b486690cb030711b477841438c92184c9be815501fe015c0a1861917a2002c658806d084e2c9c80c85790b42326c28390ce82ab050c9d0414b85d21a5a0a3c67b01fd))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec5ad96d30dad00e613488830071039674891c50b26039407f91c501760b42182c14f084e14545638fc524063da201cc269117e09ac46b801d019a451401c40e585b2226c13588d701c90bae1c382ea860743ec88085ed20fd0bde7bf8e31089a111c83a42f5843a3f72176c6af22ce16944ac4105a786023c4ec81fd29d103fe7488b8b1d220bb417a91c516ce04145cd8abd0af21ba434e87e9238a276407f805485eb3a4417a8619178d0bd6748818305da0bd42868b8a85eb3a44176914917a60bdc32186ab05ea060a17bc6430d56060c2b4838f00aa144454442f5946e15ac1c38a88820b3a445d491c51d222d9c0828a3716ce46a402a4105897a02243a4818312ea1fe4402919b00a902260448e91020a12ec7488089171604145cd82f50e9207940c142f581120bb67488ba8820b1864374812b0d3a471408284f085d74f548a683dc81131ba4095869d238a02242788619020b5accabf918f00a9022608280890dd21a7c74891c505d600241288ab285d7442c172c89b1ae90b7e288805485b3226c46b83d4820b04140449149175e0b640c18ac3097a18645c88bcd064e44445d542d9820a452426987491355041604486e9020a0154285814f171a3ed2082c1050e9228bc169c12d00a904162699171020a18645c18ba7080e2e9c375864314a5041604491c50306141402a814f13bd022616c86e902561ad474891c50c322d7c5b38aad16b62d94213808916ba0b4c25e8507080e15bc26b81050ffd022630c86e90d3a47143f484f101125accabf918e85b345248e28b6c85a73a448e28b5f144e2d9c3a4818305a318645ad85ff16c90b168e28617061e27a40dd80871d110b0e1ac84328583000430d42b198c6181a149c67b05910a0e3558aba8503000411f42798c86334a13bd5e304f230a4000863f0dda09dc56a878884f309e403b41538da60e241d7956902a61c4a13cc63d0fae09dc19b822b021d09de3eb827304ee140c13c946507fa09cc2c1828105063f4c9f8428398462e0a140c51700ad09e62b18ba30a2e015213bc00122a509ce2b4806484bb36545f5871305d619f2125c24f18fe092c0b28eba849f3754912827504e63caa125cc7f2bc909261768c20848f1e3472a424198f640247d581611e9d00fe01f8f78846f09bc71142258dce339a111c50d14d508869f08cfe842f45c442c407f80fe13d2106c63d18190826559812d14110806202955480eb01d402a405b80b6087c09c949f0bba332a0fbd0df295502c646880b083eb32540e841f3955e2af41b0842715e62ab2091d71f024501361c8804c83e322fc4ee41e58806297a0e1c563038507763238fde83b7160c7f4400f8202003a0ecc5612761075e3558cb880e301c479141d5814248c20e9c6d3070907360fd81f6838b0e445f441c38c7e30e20e0c339184906d618f8c52822b23340c840ef996a300a032c0c10156060c5e18ab9002a2d8c1438369177a184c5df8251036900560c180ab00ca060c5e181c1177e1ae44e28ab9015603045c3852b00fa1b6c43287970fca0054324942111ca129c5e2845708aa192c1fe85ed00ee2c9413c4015818202ac1c6804303062f0c3588015284223945e28dfd10ee0e4c8ea92a6802b060c5e18013018202ac1c695eb0aba060c4e28ab9178607045c3852b00fa19d45df86b90db621943cb885f10821fec358830f076e0a6448c891d0456178497c827d04f2093c12581c3172e14ec66f927b1dd2399c077957b0676102420083031f921ec408a8014838707045df81831786030405583f51762070c03b846919022f120e1c5bd1e0d07063098183015601960328bbc837722fc88581ca836f0f2444d8e091c6e05bc0b48dd323e237b20dac0cb035f226c004418589ca10420c1c61703062efa099cd1714c102ae0608049177e098403b8b87035e2f0c31f813301562e5a099c049177e06140d78bc300ee008409941af8092185c5df40498bca2ddc0248bc503062f0c625885d222e06bc4bb8b62835f06d484485e5030601245e18c4b10ba445c0d78bc4836b03042f2818300922f0c625885d222e217c4208bc5036a01dc0d7c1af239906d62de864b0c4e21dc0d9c27f072627920d7c0c1032f0e4c5304187871227ea024c049030718645c38ab9177a2e942dc9543106a1f9c20284270fea0152024cbc30d521ae402491710dba217c0c181df00ee1bb405e4183978617940ce8223030d052e31f94f880932f0c35c80c12de2052c5de85b900be08ac024414b81825bc45198bc30d5246c442f972700ee170432d9428828f470c71040c183062efc0a5813717862c1430c8bbd170e2ae42dc88e1105a20e40d780c10c6619240a38ba4818304dc5e18619177a060c5df8b051572238441b87992e222e1c0a585cb032e015403e827904a203045b14197835e04dc5e18619177a060c5df8b051572238441b87ab0f32191411f9711170e052c5bb82fd055609dc13e827f24ea065c31b41af826e2f0c30c8bbd03062efc5828ab911c220dc3cc9711170e06bc5bb82fd036506be0c181371786186455c8b87177a2efc58281b5035e233a0dac1b505f6060c09b8bc328c22c1430c823f2e222ae45df814b049209445b183611d16339c043862f0ab23b4a0dac137178618645de8183177e2c1455c88e1106e1e64b888b870367) (q (ReplayFast.packedGroup 6 0xe8c8de95b8845b0e9c5f541f3a82222f20f8c22b21cd078e1b2890c837700c42e6828f02e906de8f08d372dd105d631a8ce30c7105be7908054828b005402a8e0f03d228a2082cacf142a07b457840dd949e0742044c5b913f901c60819555114608c4104403994022f0465f40038c2e000c01c93c30bd656ea001c039000658d404740398c3205bc208816f238a04140af8039119a529402a800f13d500e68e280390112000c082815f2a6230f4135816f0f8603741628c7707a60c4c038814500a904168e2815f0112000c0b787c301ba471402a8175117e233411f89f1036e52940828ec3018a5cdc6fc417580aa0224001816f0f8603748e282c502ea3e3c714814f00fa2d6a0b7d1d302dd01c6b69971102061444038405d80ba4dba0cdd711020607a42104199a2f203120bfc9eb00a905be357803902fe000c2ba916902de162c0cc95ba828b05147c74199800605fc2ba803911b6162a0bfc0390d5e4e9c001817f098e47ec2c584c9238a066448d82650336220c27a4199800605fc263858b22d2132426581bb1fba06620ddc08926ea47140af80dd033631dc94884f4833702248e2815f01ba55fc9ba8c77183218541d5936104c9066611f92ab0bc213d20bfc03901fe02248e2815f01ba13b460e84ef027205fc461855b1fba12749fd8199049623749b1920b18ed066635793a682ff13bc27680030d5e455402d40ffa7ae30747e184ee800700e4001857901fe0f3c9ad40ff800615e42da80b3000615e400083c511ba131c9674003800602ce35790d4800747140af86170006034c8ac843923ba10dca9880cf003e484402a813d0ba9000e09e8089238a000c25d805517161454786814f16cd000e02a80390006493409e86af13d60f3c8a04003807204f406e8089238a000c04380ff018a015462189eb07a602cc12784b081ff021cb1793f904d203d46648c76800704f48e280032c5e09a402a80392afe037466481ba800700e409e80dd238a015407f800313b209040dd40ff807204f406e8089238a493c45f80c513d605fc5a683d317ba142c07f4003807204f402a80dd238a066406281bb18865aa446b81f100062bf20ccc573027a015406e8089238a023c8bc80cd003e09aca0b873902ff036c25d8251029e3e5474e84751f3505d6b698f0b1de62bf207fc05518863b0c6f14071829e01c46fc40dd8112015415580dd03360b941868089238a04ac17a8055155a0d540a78ab700ca07a4aff822d02e9037617582e528b2066c14c82f501fe00e402a8089238a0edc168814f01ba3c341e483d31f723eac46a88d9156e0b5c55885eb1bf201e40f1819902fe3ab48f68947090a37c491d8fc883c7053c7ba955303063a143f4419ba38a2ab48e2808901fe0b9417a81e302be01540a78a9901ba029c2588eac81bb3c347c089eb03d2066c04380dd0305078e54c83b7238a00e4044805505ca0bd490180ff1106087c428830505a2053c7c78ab103e602346fc85e505c22aec17a80551f0207a4558807905ca47141db822f11b2060c2bc81e31f3a5aa49358fa304663eaa170c3d323ce0c920f1c03915620bd402a80891f02496c0f1843314ca108c900948b05c23eac1e38fb8864b3ab41518faa860b04ac30a8ab1086e379c1828a9b11fe2b12182c14f060a2a94756430d85ca1abc2ba916685eb03fc50442e580aa03fc104813d011247141728aad029e057c78642eba38a057a172c0550112142c55940ff80aa022407f82ab8a2a2ac207fc619055610442be80fe85570aac8e2815f071e1abc7e093c509f50b468e28aac855747140448055029e2ab20a2c14f028a042caf48ff32522058411f8f0d1e72053c0854089956a185c044426fa0aa414421e9056837727ac1e981ba849f093c134826b03e200748494241a216231417240db9372036c51341b7861e08fa0b7c3cf227905964508f1504a5022602a8b83175202248e2807d036e2d7c12882412afe023c60b815f249a033407c826b23fe05bc0b28f78848304ac01c91c50d5e0904134826b005a00c40ad89eb079e46f437296851cc24d6a120ce3702ca057c6f641b797062ea40448039238a06dc120826f043e10dc4418269055609445af42ab97061abc17b86e500b509be03e86af1bc6149c3728bf104a2374c13596a7237a27aa120cb83278655fc043808f011a493c0af924d019a03e41358241055609441378bf10a4e3ce2155cf431e8a112479f41b79706022451782ab175200e48e28b5f04a22e0c03e81b705a2374c88588c51ae90b465c1807d238a2ea45af825101120b4458088cf00022e9a168c13d0af23f72155d57f010e023c0469179182e49340fe801b169e5b744ec424baafe023427a40898112185c5d441bb84963a2201dc03b174d050e043922d059d041644b93b7284103fe1c7935a81cb0b3c027895a811347145af825100aa17941c786af0c322e0c5d3807d119e2c040dd80431c6e57b44498064807303fc30c8039174e16e455a91c516be09445c1891122922ebc374869b1d22022411f8b010076259c0a186450ce220b441b807710721eac2f986490c6a09fc88582ab20520bec21f8ce705d64092044c38d061e0bd403b864b189900e607f80891d22471401c8aad15620c1402a40398c3203fc0448e91238a015407280650e920bb4082823f0072) (ReplayFast.packedGroup 6 0x6565c286170d964524357852f2de22a0c9be820305ca0c440ca88df010e493cb574195ad66016cabf819112d63c846778bf5032a265a172c08f11be5acc02d93f9032223f4790899685c31b9c00142d98a660b5e00194aa85a31b9c73742c58dce002214ec36107520a7215dc52f00050ab60019662822b045487c42a9836213043a2429d8d960c6c5a288f68227044c7244265853a0a8c81642419dc2156414f903083eb0e1c36986cb06d207ce0f981f507a908662c38c7283eb5ca472241f387aa5ca46be86cb04322b0436886d30d960b64004821907ae078406581f303ea08be1288b6a84330f5c0f086d10da60b6406586cb03e607d4004821904a201945fc88b684331b4c36886cb07ae07840f980650d8e22da0fac6cb0da22f440608be1176907ce16c81f31752002405d8ab504a22fc42af9629170502ee5fb80bb15d507ce6528bef01762ba20d8c8e507523054369838728f6005c18c851912060c1c7fa41a7800237da0d0d5d71a5d01b6321856900d9063e35886ff026a583c1b782ba826f509c1488393077e1d72070d559029502fe51d80a716190266632852318f1025e79390ce812b37f451e40238342008c42f86dd0d76243a011c0bf00461acc3d387730342025404c88f3012e201c00089210c8a047c157409791e6025c0d08137046607ccad28920817f008c40a8773017e025c1db81a1013602ac0f98041121e090448a409b8712083a049c12307fd008e3f687a7017e0684354809b012a0264070890b0ada008c049801311f2191c156847f10520bec25386eb29ce261a049c7a70456063c47940238046068400989208047205405f80931242008c132418f812a0264b9c40bf80ee02fc0d0941b108621840d240bf813602640d3885f108202fc49280770b7a18fc31440bf8c26248204bc097034202fc93181b1126d02fe0d0818f0d7a02fa0c7c097031d06c60d08097120211a44688277239e24920c7c6dd034102fe04b890103420a1c49f86132362249204bc90110be02fc04b818f07ea24843d38095013223cc32288e9055d063e49080e192161fb404d80950c86515204bc85f102a21040c780e1012e02644b78983223e1a340a540e181c208ac2ce418f802e0684143892081c3001c0d040bf83421b6407081b1061e07d41a980bf02460684009818f26a24cb4309924a831f1ac4aa5854d17920c3c1c382cb0342004c35886d901260dec0c78a7713a502fe1878001017d07d642f88150d62552c2ae809701360b820d8c1f50b8206c4358954b012e025404c8315043212ac11781750aa23aca117c21903620c54358954b0c5e184c657822f0aa25062117c097012a3ae45698ec08433068436c81b1062a1704319937b17920de41c3867722dd07d60fa81a10362000410c822f002645fc83d941d2b72035c1798be2845f026c04a80991dc6184c45d4219895658ca0fac1b10d62552c0008387074a32544c281a10026465415d93fb1c020dec10c854f18a106c600081f51bf903861d090f901c21ac40d08001036202c4009947b20f608bca0e40b180021ac487c80e1074206c418c8387061e4a9c8b291d50cfa184c05883f684cb025c04d890b0a9224520d3c1a1034b09dc37041a1834224040d388f311b20b4404b809501320bf41548265055a1bd40d287770f9e49fa154c2d1126207b40c182a90462000449042a985fa0b4404a809905520b14132c7a90f9a49fa0d3c1a704ca0b5c48a856511790b5e0d3809701360b5c40e82e18a8e245216bc2650342025c04a8779120222f40d282c583ce0152147c54f2b01069e13288bd051e069c2c18064834f069c49b428f851e50443bc882b121e0b7c2cc41a7851e069c1c482c512620b5c2b594110ee21de488b82e102460b12170c6eb0d5e50d413096e1124a1afc17086a3063250a44d886490dee3df4321893e85c30a44a2694270aa20e4c789863685af099416281231192069c04d8261124a25a446041a7858a1bac49882650712048c16b89730c86231c2b886ab012e026c04a88590dee1fbc3bc8481034e0ff4205812b1d9e2e5a16bc57326b50b4613288bc858b0a3c1c486eb1262099416288cb0ae24d6c2b9857512f22584a0886ad0ef21bdc321861913050b16498809b0c7e4474162428f83422402132c93101360a3c16882d704ca25b447a86470042257423e895284cb0b440c1855f00421bbc04b809b11e6242c323826485af0e2cb3042d195c60b44b7891711216245404b809b0dde1524355881b2a8d0b4630c8920851f15ec20d81a1120223cc04a80011242185c49285b905f223620d0c1a11262000c297890b0d5e0a3c86a88bc851f0a3c3ba87fd00aa549c487428f8ade025c04a828e84cb4dfc2a441a184ca06844988915012e0154487890509864a0440b880916fa0b1630b8924834324c402a86af058a134c8b8966d030622f404b809503d204b40d087750ffa25d448742c5870e5b8448542ab84a208261048054851f0b4c0d34265830625f2120ccab04824422127c24f00421602127d17117fe16041198643083a102c12786ef15fe01045ca424fa2e21e445f3424182fa11645f6423384ca09041198a3d0042093a132c6450f6e0192127c24106fe0f92120c0652bc61b8442f85d10bd207aa119c2330456064c02f42338c8a0cdc2b58064845f))) (q (ReplayFast.packedGroup 6 0x6541d28387031e073438980ef04bd063e1d283871121048e09186d10cd654241e583ab031d0666770824105363b9a091c1990246186a0ccc6cb2849063e62794e6824700dc00640a9815200dc091418180ee05546838af8826b1bbcb46412382461e0c05486b105524a22091c3a503e904368c886e081df0f4c0f940a984520e943dd40498c32009404b82eb0092184c45f803706ca06740c04097809217842ef82390476184c00086b1012e02a476283191bbe57bc07783411c76382c1fd82b32a620416035867c81df000402480252bde184c6fe85e10c1a53249a8890c815318640248025006e06743098bd10bc208e46fe838916720d940588008812f00042c54025806e00940918d312e42278432f86048093025c02482eb1bf90126309861900262f4401b8001009218640098b8f0c32004c5d684ad0152025c077956f0cea184c9be861900262f4400084270a1a14e487d40ef8c32004c5ec8001006e1864009861317a2012430c8013020a03bc5c74105802618645d640ef80021864309801317a214340f28b1d0e3a208c41287e31012309c70983fd024e04d41508cce815300dc30c80130002524c1c980a901de041454b8a8b14f212b428686f0820b000401b86190026524c1c980a901de04343098bd1020a07b4024410d986e30fc4388c2b095a1bc2082c001006e18640098393015203bc3098bd1077a01245d687cf104e14342cf40ef983e31b45318c7d170607b483840a9875e025e30c803706ca00043098b49031e025c1c48bde812f063c00986190c26000400480ef015204141c884d9012d041600080130c32184c0c7800901de02a48a58037020a47740cc91cb021a40320ccc10d219902a60048bd104a202a45f284ad048d063e30985c504d2186401b8365002606060048bd1016308bc5604037830237f40008037071a1ac437f839b0afd00de0588613031e048c01b40b18c3206644ac80b106d106661c686b1284222948ea418f914a4a9c0c080012609060630c83a50569055603b8b090c82055403b86ed04ee57720aac001018245c42b58a37008a37f209fc6ef273904d664e8e3f2e4e29c208cc38b06ad02ee1b282e081330004369800d0d6207443a2972f075e55bc3338001013212e412e4099808a000430c853101324fec9278055294a4a5c1b681808133033402280010c3209342988613001a533c0098267052e56a404b80992a325c347728b3716a62cbc59186ed097a1b7a04cc24d0a620db47ad4097a2e22ac45728aeb229604342284063881a018a022c0bb0c320264022800d0002184c5a88135027e128c8a7867d0c92025c08c801d0a72066208cc23d009e046204bd515012d04fe3098045026a186400080130bc614e4350930909e20db40f74135801a011489786190176000409a813f2a5e4f447b79168827f184c5a88f61002600045c78bd1161a02ac5d684270a1a30b209ac619000214e205dc099008a00340008677225e51b438985890aea131cb7083710ab5025e5c180851642297404b8bd081331b440228b51001a1b4c0ce86cb0d3a0004ad4912f013215d42ad94850e1e2d241b28bd1017600240778135021a109c1288be4826b362c6c38fb12d5a2f9413e856913f102660068045225e1b4434d86d30d961a743858b5106ca06740008ccd013217849849195229e078a04ccbd10132410486590d71ca604342f682750012235c84e409997a232a49178f25084e40fc728827104ea002446b909a812f2e0c63c85bd0131011600080450d3a131c96340458c32025c02a957f026a474c358804509ca1d141b4815f030101160008619008a04d604b86b109d6552a04bc6b12c5a025c000962a823314e493d4097801a00048fd8ebf074a317a006c001192a003404b89550aea063a04bc00d2c1e12ac09a85c10bc6046494a944308c500362e0800d012e178a006d60f095656bc0064097901e1ef4006c13f0002325400081df0cb618641b281350c26442c004960f28c200345e8824d012d003630c800102aa093409a86130002077c885960f28c2196c36c83650012433c86d85ed00190c36417809b0c86176c6ed8ab102121fac5594307a49e55fc2f1430585ea217c354882909fe1bbc5dd42f585ea1b7435d9263175d0bd637082f383be09da029c23f00bd008e011805285db008c477428b804648d20d2c02323d5043e145810f034a08ac14582ed0af21acca1a8afc85db191454e428b8fb22e020d2c22b0ba206947e896db0cb208fc14582b30cfa0b6c7c841a58b3a217c0d242eb80020e24af5828f02a50b8605d8bd0856f0e4c12f42b58162249a13ecc0317ee14345f2409b880a14a201ec09b0c2e2a1c01e82fb01362e145da8b030c8a51d441b8799156e09f403e8054807b065404d8b850ba2185c5ba8b03047e2a1c15b8ab7106e0bf43cc827d1cfa00f4b6641958d960b843c140ed8dce237a04dc0ed056a0bac0ca85d10c2e4df437382ed01363452176c6e713b21bf402142eb856a0b9617082ec856b1b2c9638b850c2e2e8c05585ff17690a4e04380e481db453c2e886cb0d5e44fc2d3838d2956453c07680a1013a53bc1494195a2924c2c8a48617170a1abc0ca872529ce3184188937d1092127415a82e50dfe139404788de832b1744b02819505cb2e142e884110c2e4df446f80871219) (q (ReplayFast.packedGroup 6 0x325c6d185a722e20434113412f810a1ac43598411030e1abc097819f8b4e14c20c3c255089a111c6cc41498d621acc2088d9d257a32dc6b841418d6604f209bc6af0d662752097cd991b36111467c4109820231c2083c9f10865001e33b86b10d5e186c00381070d621a5434986af0d6619ec0a4823f021218440978cf5109a2c6429b8d08825f1ac411f86af01f64f540439145003e10cc67b946d13fe2132084c67b0c124f0c3588007010a1acc6828cfd087a5bf2003c67b026e456435886af0d66052411f8109082233dc4268007025d04de04286b10d6619ec09b8411042904de33d80850d621acc2228d34820f1ac414c823f27860a64083867b026e1ac435786770c361a543498ced19ea21340a0861105d227fc94741419a0a45646488d0108d633e209bc0850d621acc0848d270896347a084c6b10d5e186c35981091abe04dc3048c911ade366c13884fa826f021435886b31a7d042604286af0d661114225844f021214dc6d241098d5e1acc96241078cf6351c14c810905ce1be435886af0d66041ca6a85b522e209346758d61054e57744264107820e1acc3eb8d9082131ac43598411026e1a540c3814122b218e435886af0d660fbc13b829921ee03bc4ff810905ea217c1868ad708f657720c3c085087e1abc3598187053e14dc6b041878d5e1acc29b8d7a8283357414f8d78826f356c14f8d76820f1ac4357823f020d042635783650d621acc11f8d59109a30d408580ef0c4604241ca8d82825b213469640e181c22602087c12d155503d635681f4810b043c30b8b8b010a03d403b4085810a2ac441d8137037238e45ad4085821e18645c486ab01ea067c0428140826f06e435f80f503d6067c0878619171225942dc813700ee18f48d081b315b104de0dc917501eb06e40f98ab101ea07ac2f28b6f021e18640018fdd071a0c3c0e5829329ca089207acab10d7e07ac0c38b5b120e043c357943506320bbc1e0944d031203d46798a2b026e01920c3c3b703d607941918251072a0cc418b83c10612061a0f9c10f0c322e242dc819f03e507d625f884683e7043c30c8b89045602143218f6283df0c6409b41eb821e18640cf808517122ac40448afc83cb323c087419f833e157408786af286a4d6c1c58a58833f15740878619171216e4558921d26b62dbc1c5884b05f2067c51541e38dce40f20dcc10f0c321d620c4c0ad015e298418c8d17289a36bc0c4868a821f2e3c0dc810f000206e69c58b8f0372078c354808503ca339417a41e5971e06e40428b5b0d7a29120f1c1e300922e220f1cb8f03722ffc17a885f0ba21aa40428c6f271620a20dcc1e5171e07ac0f186b31f122e0404281b9170507ae5c781e51712043c17a885f010a2c2c032410f9712043c02a41e583ca012457e41e5971e00346fe8299001a00045c88a5b208e13fa0f1cb89039b093c4038580831b04f481e82011e61047e162907c81df047c03b80ef023e06340c782f510be45c44c8418d823e063409dc18f0092026208fc6d9001a186c309811e818728d40618b78823f03bc0f581a1023645c409d82f510be20bc3fd818d039a101c08f84d6839b03bc8b8886b172d047e346811f0bad063609d82f510ce209c07781eb0342046c0548015146a16645bc413b8152046c2c080ef0d05048e3548cba8237020c09d818f0e4a22c41c5811b0aee06342c38beb0246539c62780f7039d048e2bb82191111046e09d818f0362020c45880a901de093c0c7800d0106507c1c991710d52207c60281230dba219c430882700ca146c2cb84a729ce0bec4458b1518621bbc08d41b18082278209dc1df0275068628f8d408283174c414413b827602a4077839101d2054a09dc0ef03a1048e35486dd0246217a077c0ef0106050417a885f0276437c2c280010af60e440e283e72a22052462c8beb21d202b43a641418b0a15ec2c1818f0cb6507c81083790e4607e416d838b111104ee09d80010b060bcc0ef90f7140a1aa441485130816331a09dc0010b061aa4091c82f1656281441486ef0d0e21ec64340ef80be0a04077972f01de437c04185850b0631845f582db0cc2017ca6d8711028103be2c180831f1a063a041c1a1024602dc00081a10d36196c3198459016e020c07786d30d2607ac4038581146a2e9c50f8b06810703bc09d86cb0da22f445d68bcb01062e3a0d0c6cb0da6063c09d80b70b0603bc5998bad179601dc5368b8e831f02a40ce413b800202da077c0b700021b2c5cf8b990da602dc2c186930b0215ec89681eb16562814202841c816f1b4c0c7824f01de1b2c71f80b70da602a40ce86b500ca00345d98b790db6219c41394130b3228d205bc6d30152067400686d30152067435a86db10be218440a813b0d362e9c32d80b6827704ec74d41238d361a7c091419581be55220c7d1710d962e7c3658bad00ca1b440c78bd0806b16e401a418f91562e3a091d4270e1a50a2006c049001903be365824c81bf0e94b948387031e160c0fd81fd01be1c4c55f811081bf063c0fd81950152160c09181a7074a06c40fe8055070e1a7434f896307be064400d802f2422455c0e68c1101be078c0d080ef03ca125c20c873883cb3c241b4930283c702a4ae18a691d6e03ac2858792839b160c1ef930d115d063e1d283870246063c36988e518ce054430181c0831f) (ReplayFast.packedGroup 6 0x41a0fbc39129bd041e0fb937d0c2a05440fb8585020d07de29780850c321044076415182a20c440a881f70cf6186430b858518c25cac9be80850032451406241f782a21614042852f03ee006401597350866104c12341f784922faa0a8c1512d5d059609e816513d626744cc92bf132505460fb86fd058e29240a8858504a9054652481f70dfa0b1c1298617000645240668aed29ca1b2c0a8836284ab2fac638934284a716840fbc1f7010a021c29786190822185c9be82478b4e03b20fbc20d03ed08de17b8e89095e2a448da843f046d07de52485850006091c07b8beb00061b2c0fb4247a6d216d2120c5a50239048609085b4847b244c01e405b8b0600f2003c00700b508ee00382fe8473001c60d4235800e0c72117c007150508a600382bc844f001c3374225800e0e7210ec0071da9086e00395b68433001c86a4215800e2522109c0071b7d083600383e68403001c6ef41fb800e0d6a0fac0072e8507ce003834883d7001c43741e9800e201a0f2c0071995074e0038892839b001c20f41bb800e4e9a0dcc00722cd06ce003954a8343001c9e04187800e4d9a0c1c0070dfd060600386a682eb5c7ca774155803a007c2e7409580f6184c03d8183009205d40778dfd010a00040d086a9181e1b6c42f8865107a019403b8155030e025450591f7030102566fe80951c72289a0c3ca99141628220c1c07b02ea004c664807b0c26004c2e0817501de025c8ed89430db200040428531060e0da44af417580f61b640428183008a184c0c385c10026476c4a181b32abe214494a821b209205d20d9c5e123b617047678175252a013c0d9836911bd06ce33a84312891061e0ce807b030601143098c0f1bfa19cc13b8cd116b2215a0c1c04900f7001c0e68b65000e01ec0c18c550259060e0778bcd16ca01ec5bc808513da03bc0c1885d222e25da0c1d4391a350506263857500be0914342407b810a0a1c03d89ff01520a1c5e6926310be1fec0a041578d52422474d4141800e0e3476a803d050e0d5427e8b9880f7001c0548bcd24c6217488b86eb1246019429289ff071a0c3c0ab803d07ea1bfc5cc840310c60874844405791be021201ec03d0306015a01ec03d000e201c03d403d800e015c01e8bbb0dd601ec30b8bb502822c0c89696f10aba075c5ca414180ae2adc01e8bbb0dd65454044411b83120bba02bc07b00ae2eec5dc80210235015e0038057030e01ec3808bb9028237f46188bfb072a201c6608b431945061e0038bb9028201ec403824e828306cc0c38bb9009206e437a81408373001c03d880717721c040dc8cc10ad20c120dcc18717721bac03d802122e208320d9c007030e18740dc4187800e01ec0d9818717720bd442f87010dd61aa440391711bfa0e6441441b990de01ea0d9c00718aa01ea0c3c007030e5bbc03d419f846a02120c3c00700922ee402b807b07ce061c6188b7110aa30ba0c3c04900ee06ec03d839117721adc148872114c1015e5dc818700f600845ca87d900ad061e5d98bb9015237f403d417b800e0874aa54177880a021203dc05500f6021208ec007286901ee08e8bb90a5605dc5d9805f16b208ac12c807a82ef00040bb4179880e10447b241499bc6021c8bc85eb13b2094c00d96dc823b05dc08e8a3116ea079c5d1817b0a5e2e54a9388030ec605240bc417b974604745ba8a3103ce2adc03e817b172a05e4b49952682f705ec0bb8bfd156e01f45d18515023a2dd451881e70af2092c4a88d1305860b44213960282f72e8c28a811d16ea28c40f3817716c2053c0bd852f22ee3ed437282d682f72e5434492192a4d05e65ca86890a4205ea0bbc1770c322ecc01e8081010a04741018177156e28c40bc806503da149c03e8951010e45e4046801b0322094c37388fc82f304745ba4177823a2dd40328a31177230045c2411d830e05dc0bc8bb905ea02a45dd86eb10c22504518811d1605061e01b8bb302f22ee4054817716b2190c182417982f205dc30b829d0b1505e60bb8085000614bc1b08617053a2adc040813d00fa084c6eb80d32afe49345e7417782ee2ee42c08bb312822d840008065006e2c0c0548bbb0dd628c408e886112ae01520bbc0030a0602140bc852f14622d8402a8b9517461a24a93814f10062adc3b1817682f305e45d141838c322eca0bcc0850006140c0c18a3116c201540f48cc5029e20943af8179029301f455b4143846252020a0c63f09fd04de09b805f075e1eec86f81df29b6074a09bc05f033a03bc09b823e825b0c8c2c08b79025a03bc0298323033a017c09bc4db0cb6160c10782bf0572295c810412d911a0c8c2c08bcc820b102c6044007820a001c07e808f0209001e09680070cf904b60a18137020a001c37c86b10df61abc359924f010e03541678c11028204b20a1c5eb020904de09b8105029203e400386b10df61abc0a189ff06d9052608286f90df61acc92780d500bd04de33a813700d6362209bc0851b1e1ac4359843d08223612097c443010904362248084820b04dc0868d090d661abc0828cfd010a488c67c843d033e3412086c10d025e04149bb8d9c820b001c25485a7020904be08680070d5e1acc0a4812f033e3602097c10d025e05260038104825f1acc35886af010a325c077810d02921284ae7410d810a1ac435786b30822061c097844b0882)))) (q (q (ReplayFast.packedGroup 6 0x1247df80130c7a008437681750dee1de411d81a3046d08ee281964d00a9068ea2c94650256230c0be81a3015108de03b86ed02ea21d440d800a846b00f403b800b0182206440d86c108b6211444391b728fe18a2009c0131795035600980d48163004c05840bb802602ea0d3c013034d02fe00980be8073004c01c400b8026002a075c01301d508ce0098bd08443004c42642158026452a109c013155107e600989f283ef004cb8941eb802629a20eac01307dd072600990aa8353004c3f0419d802630420cbc0130c3d06460098ce8831f004cae1417b8026330a0bac0132925055e00989328283004c4bf413f8026321209dc013195904de0098bac826b004c61b412d80262dfa091c01316d503be0098b9e8187004c61f40c180262f6205ec013161902a60098a3a812b004c560407b80262b92037c01314e1017e0098df680a71b4c1d787bb06320e24ac38049023a4f5c147823503210056263803c8027004c0298dfd0db2005430d4053802a1b6403d861a802704dc037801300a6017c04a8bcd032e34ca04ac013001a014c054805f05ea219c4138013026e28d45bc8ba708de143c032407b801a004a02fc05f00df014c012801280bf004c02f817500a604dc5b2817b0259014e0298001018202142928013001a00546238c4a802b0054309807a802b0c6400986d50b8e06042a996da802701bc309813b01de01bc5218095027603bc037801528f6004ca21803725290056077806f006e00f404a82f510be005435496310269005601e809505ea217488b80bd0186050409182f510c21aa403b8641027e00520a0c0ef006e01ba09dc09501de01bc01b82f510be02f48b880c30d5237d442740ef80de03bc02496308247288c512934b144103be0ce80c3017a01bc077812305ea217c3548df51051048ead2917081df067405e945d05ea048c42f40bd800201be05e806f00a502f606180bd026e2f3205ec077017a498c4308389043a055c01e40bd8c7e01bc09b8a8509fd01be037857b023a07aa037c0c3026e2b5c077814100de0674b78830f017a302c6708c990d7a0d1a05ec19d0db20adc699406f818603bc0a0813705ea0c6442e813b222e02f4037803d12260e4c8e640bd826e04ec17a885f15ae1aa405e8ce080df21841c8813700de510422d8cb28283030c13c813719ae498c42f8ad70d5220a409dd17108e6535a077c0ef13fe0672077c2f510be0194061813715ae1aa487b96468187030c032813b01de0504b78818f05ea21843548583007a43dc74d41418276063c36c90df0282161402f823f29de2fac63089e305b505060618015031d030e09d80ef028209dc05481372de2030a0a0c1410b2607420a0c18f05ea218436980ef0d52050401e813f008a43da0a0c0ef0946017a09bc1370392050402f81d50351050617a885f105e190c0a041158aea04520a0c22b0281076e767803c835304dc0d481c9849e08342c041a9826e06a410681f70456096417a885f0d52190c0e441a985ea217c41781f7045606a417a885f03ee08ac0ed41f783ee0bd443086a91e1e00f20fbc13700be0e4410d41db84b22c2c5cb41d5ade204de5038136828305dc2ed4137826e09cc3218137049e0bd442f82330d5213fc41483370dde08ac01e805f163e244c4db8b471bba2c5a09bc1e90ba204dc0ea81db0ba205020edc03d03b6160417a885f0d522864321813483b707542c086450ba205045ac830483ab0754322858100be08ac17a885f04b21aa40e441d58b02017c115825905ea217c2e88b1911d61c6459595dc8393458441441a98c860d120c6cc631679061e15381a8823f109c286937d023d0596201808482a315ec0dc41278a0e0212083c3a501be4a9a06acd23043501fe271919880bb01fc042810702ca0174076807f0a5e4dd47d38585270601742d486e702dd01762c2973500ba0924b86405d80fe021c0b285a10b52041c042852f00ba1b9c92780d302a2023c8bc808d0332033400e8bcf01aa0a5c093818681ab0e2c06a415180fe1b9c03f808702ca16a408380850a5e01748bc808d179e006c45181510391061e038818c82cb01fc297809c820f169c03f40fd8bba060204ec619082101fe156807f0d9602743e292970426006c01785dd083102761d791b3229201fcabf85830d96015404e89eb1b7208ecad9409d8c320ebc8d9807f013a03340fc91b300fe185c32d871b08210276b958d9480ff021407e807f2292000c1b190df0c2e16149be80c524f619ec25b91b317d6088401480a1013a484c0ea823711a636ec223844d04ca3bea07ec0d30bd61b2c083913701fa00644588af682a3160cb6e91870321041e2da86fd0af605442c18107004e161402e95190d96097404680fb02ca0b6c3888214820f017408386190841041e03f8107010905965a0808482a316d4b6e857b00ba546403f8085011a2d0430c8421020f09bc083904f087e414a083c4430892413203fd36500bb054402e807f0b46061a03fc1db02a2041c30c88cd252e27c42c1805d262a168c12386cb25aa23344f8803d010a01fc02c8df109a207dc0c8816480ff090c11c820d00fd0596a34816480bb01740a8825313e24dd2129c61526f901761238151020e0174062c0c50109091e0a881070b061b2c97a804f264216d42bc82392b31041e0a8924f0b4e) (q (ReplayFast.packedGroup 6 0xe240248041005615fc2c38107003201a438986770a9e2facac380e50642056c1b1801100a901a608e8041005615fc2c388b100fe0e24024800b00722fac63080e5010a4df4208806f0b0e01fc63088b117d604741c48049001603dcb9982cf0a960dd44f8822680330474020802b0afe161c00588b100fe0e2402482b11662006401c818d021201a44f88d3d26fa02140768d1480330e2408e8041005615fc2c3807f05622cc413f81071162012400587130cea0444a4b80e5059e08ac4f88d3d018e10ec00c808480570e2402096e1258e010402983892dc202b48a7808500164df408e804901620c44057808f005502c602980ad00820e24b70914f0cfa012408e8293010a002c9be8019015f0614a5540ad8092002c30d40a1a01a1b9c80e409395762c1c91e8b7880ff01241c4951080f708fc04287c12afe3c84081814680df006433e402b81da031200cc0ed24f5002e3dd83a50c26002c30b80390f75002e03792bb0016198402080190cfa30f40ae40198c2e088411f800b0f7619840208019001e0214368809519ce17f430481f306be0fb403f81f502dd006604286172086051c10a860919cd002e17d80850032184c0058e450b0e318430b802b03be2682015c1a9002608843dd8393008201dc20285d9106e1f442dd86ed21ce0eec2b481348017184c30b8013005633ec03b80432a8a20b4409800a808705dc009402b8032184c30b8013008205ec01e86ef010a31840d48221080a457a00cc0850082006401580a30192034439284b9008600f430b8613028201dc0098415095a43c2037c61702ad010e0688041019212e401584330c26027c392853f0032185c8a285311a29010602e806f0106010ca12804080df0174107806f00ee0e1c020406f8c3a010e2c1803d00ba01dc2b18001002602142028d0e8083010432d85830002077c02180830e2621241d88375052a207c1368225046608fc11083651d19010e32d8583041e010c24c87128087160c0ef865b007a158c00080130d361b44319823308b2450c1b580851b6a129ca7393c32d8e237a020c58313c100e602180370712028401c804100ee012403783af2de201ec16382cd202a2274883801b06ca056c0b7407b823a1574596801280df00e4020807b072600dc024805f00261aac09d80ab018615a48008b72808301ec050806f1fa208cc1c480411d8a0c641c1809302fa004c2dc80ad1b1a0bbc1888c610456096c31b845908be00f40bd854711da205a056c03907125b8403d803909b602840208ec5031209ec18c809307120eb401b94bc80df010418c80930c86004a020c0a11fa208cc01b8365113602c201cc07b015e02b4381801309b6190c079807b006e02840568fd1046602bc381839300de010401c406f802638fc8b881d700dd00e605080ad1fa208cc0578703002616e41c482c7061239a41c98037023600e42fb40ad80ee0124376805f006e0e2405080af058e0bec03d80ac807338fc18b831900720302057c0a100f6010c1c98037045602bc1d780b709b601dc024805f0dda04141c48037022a2e740ad823904860d9402c804f02dd03a62568084815f028403d80af009203cc009864301d103ce37580c081d33f441198013045616e48b881f721cd02be01b839300f608ac03b80490322017c08280a107122e74057837701d102be01b839300f608ac03b80490322017c08280a1008645ac07980af1f9d04561908a16820b004c71f88b300dd03ce024831f048500e601e81970072211a074c0770092004c2dd805f045602841c4838302fa08d401e8105027d02b671f9171015901be0378b96815b0e4c898812c81430a4403b86ed00f60214024801300be16ec0508175080a24e2050c0ad007a0de41c480430aee02840e740ad85220124009807b00ee09fc29e817b1c3101be5b88fd500dd0286148804906ea0a341bc82f1014201ec1c480371d2e03a471680ad015e00840db820108223a1c24e84a107f5032e1b280b18162002203dc3890002083c009807b03ee032a03dc07b0712047400082c701e6233450640f3871206d2065c07b03d20e2453a8001002609fc148837500ee19fc8ce89ca80f701ec1c481e914ea0e2410e803d0dde07a40f580010026083c01b804d00ee069c2dd81f7127101ee00083890b0a5444630404380860c2401b81cc809b0e2410e81e90002181446682dc808701ec12080370712543c0218ef5040a3fe40654043871203cc17881311d4a0134024804281e70e24a87807b048200dc1039575019703cc0c682cb1b1a08ac13f80c780ee012433e80c7002501ee120803713cd010e0d693ae806f010c01b92a70b4a06e201bc03701e210440ea804302a20e34042830f00f619f406581cb0596186c44e88cd0c0222d40ce878481970c3c33e8649006e004c13f89cb192601da03dc0432a1a12d425b822d061e0e340218151096e448c25a836918e2032a021c0f1010a00dc009838d00aa14ec1268043022a067409e8de300fa05e403d4115871a03c4126853b0086060c02a8085006e486c0ea8e6700fa0252078d6f101e20d5408a40f1871a083c1fa830f124e03c445c867c81e30fd48a740e581e203920d1c223010904560d9803728f60e8414492a7022a4594694413b815601dc0248fbf026a0fd401e912b027502ae1db80ab00ee) (ReplayFast.packedGroup 6 0x1864000400d80161632000c02b006604b400980010016030402180ef003201b400a80b9001a00cc012813700ca02fc074808901ca472c692405b813e028a021c00b00ee004e021802b012e032c032801302ee06a435580e900c500de3218036808700ac04b800d0352004c355805b0152010c05e80730129034616f8934811303a40d14083811a55fc0ed4063801a1bac0d180eb2a6d012672b90c70192433a019c03323a60062019c03300260064078804902ee03da019c613006500de0bb8a52806700dc30d8019010600cc9fd80592b4a04e2019c61b003200cc031843701060424000823325e204dc04c95fb017a00343238065017e03a469092848107006430d8001010614e407040838016186c03bc0010b190066077813d003201dc0ce9171004a14d41268f291a7207e47af81c880ef078400c91711c7e002c01280d0803301dc10c801880ef000400c8037047e088400b81d5082204f47994019801604b400c80ef00ca45c471f8025015207b40684019825a38fc012800b003202f402d80010026025c00680a910b21ea406a40738462002c044807301b201da03fc083007a01fc8f0411b80061b9c15d85eb011a023cabf93c3019e53a427993cd00290456061901a814b254470a812f1c21026e22d809a80ef01dc0c880a4822342e406490ba81ef003400980f702131bbc03681b2820f527c27641059f6643640b581691caa48fc80740f78442457a07ac0ad1ca103ce8628e5501924332077c00b1bfa025a068c0c100ca093449a40978042025a051c0a30079025e0f48013012e45c4126813703ee03bcafb87ff1066376c04a40a7a4b60d7204bc02b0179020e04180970079026e0b281d92846070a034c0cf01a2126a00bc0690432005c000819d000601c411f9555033a104404d81e2802f07a415d8055002e00dc00584dd0002004c110823f02ee3b4c81e82132afe01f4710401785760b0400082bb006e08fc1108369002605dc05e81a901ea176c41a88370fe21eac00b82bb0002004c0bb80370352002c26e807701e6029c0ee82af0c423b6207ac2bb0cca198c07a81fd02ae2faa07ac1e90256196433186650c920aec02a8037017a002c09b81570002004c03b85bb0af213744a58523002a00f4279897b104209149b08387052e0f641d085c9029e048a079c2bb015103b67d98161201d039605480bf03da3442070c01500da13ba06fc4931d5d036622c96db0465010e000804280b71bac377805b0181035612b80948197002c0604085887a0212064c4410109031e22280848187111c04240bb8896021203cc079010902de226808480fb01f404240b18a420212057c43f010902b62278084815714540424099884e021201ec55b0079025e230803c8117154401e4083899a00f203fc4cf007901be2bb803c80db15d401e406985ca00da02fcec50265011600585be807301047d6402b8016006600c8649005600e456540198032019404b801301821bac01283890056098408e81e9041e08cc2ae82dd03ee16e40f840198ad2011403b805f006e04b404b8fbf0026030437580251616006202fce6b0181011630e802a8033006456c4025808a422432180250025012601b80458c8e02f2019c00b1bf900664408018805701dc376804900263efc31e85bb0056003442c8845006609fc022814b0079011601b802b001a012400980771f7e18f43768859106604b41c4821d01565c540774033801600dc7df86ed002618f40068829110204b4060803907120df418c8977024500ae01b812d0016030401c838903a6019405580ef0056036401e803307020df40be83191906048a019c0390056036401e800b006e04b41c481d3015603bc06e806500ee012400985bb018209fcb43803302461b0c1ca80f5180e0c5c0be9730806700e401580d9007a00dc096838903a602ac07780770092004c2dd958902fa0382015c0390712074c06e80770092004c2dd863d0016030422c963307f20fc42d6911d2b0e0e04ac482330d3e5a1c09193c70d86483200cc3931efa2984091400d8ae202a2005c00b0d960064020800d00420b62006c02b001600641c896610082054a005c019032601041c580210106002c02480d5007206c4009818f0e2601dc02f86490cee269c71f82168017006402080210716002c11981d1001a004c10d80ef007a1bbc537402b806600660348085005601b400c800b008208cc30d8365008a020c458826b01764df4298824d2b9501a6034808500de00ac00580410c3230640328b65178e094408f8ba680d3021400c806d00160104032807f14522bec0348b7a80ff0214020801900da01bc03284ad28ba10142e8834d1a1e01dc32d941f07261bcc34081810b6e550c41a8837104e1f442cb961b127501be03f806f010901fe04a8619157501be020806500de17fc55a406f80162af2036c019008232541d28985032a037cadd867703761c4c2a7869f04160c2a015c0190132002c30d8319075e01b433a81df0032026486f86d3001601049be802b0dce2934bbc93d7045101b61d7956e80d31014053806c8057021430d8003040600ac8bc801d02aa4bdc045402b847e00ac32e4053827a080c5eb95551e5100ae0cd87068033006402084da8033002c00c869f0da61b2c01c8233006e382c88580ca8033014c458807f023a))) (q (q (ReplayFast.packedGroup 6 0x13a44398269086e015c05480970012042409c8271022d012600280dd02dd010e004801700920cac2808475023500460028533002d0016012804d0082001460b8439023e010c7264005802e03040f4805101b612ec02680670022001485d82ab035d004600b80c103d204f402080111b2603c40704067802e03040f4805101b612ec03382ab0011019e043910b1c7a2c4c0cc82c91145014600b80c103d204f404e8017018207a409e804d1ea2010407880e100cd013600b80c103d204f4020804d00a2375c04f8041002e03040f4804d027a0144044802f0b66019e790808080a3027400b404d9356036c1ca804b81d20b4c0754049a172021485d402b8222393200bc051002e16ac2d189d900d6057c03a4017804a004c01780ad00a201240268067002e01ac01580f70216041c1ca804b09f6104485c90c7023e04bc21c90c0802f00bc02480ad009a019c035802b002e004c0858107072a46dcae38881160e2c24417819e809b48b4a7a91db27f6013c02691e080cf4114097810d207e477481e404b803216d40f0886d155901260128049249a00bc03380f501f64f54097810d0095019e009809100ce0142048d22d009e01341214067810e0b8c4ec4049804a02b401795310092004c33d867500a20b6c25a81250239012605780488057019c01580cb01da03d2033c02b00ce19ec0174067804a00ac086812f015a03ec9ea804ba28a47d4860402b805603b4065402b81ee2f4c07b8ac30096019c06b80cd01ee2b0c009802b019603bc13488bf26c200748a280af153d019e033826b00d703bc065406781ee2b0c025c00904a203dc06580ef16d9011e004804b008e17b4ace405180ce0144926802f00d604bc08690c1020200aa035d57f00cf03dc01280ad0c1a00ba028c02501ee004c06580ef01ea428405d867500d6183c01790cf091202b40338085218e0244028914d009a03c41219011217e342c01140f58cf600bc05680fb27aa4514863801f010a275a05dd251015a00bca988049019603bc05d80f7169230f40198f3b00321d540728e95158902ee95888bf153d02b605680f923ba03d486740ad817604340568e4e8177431c05d8e56820304bc25090c081f304bc0638e56815f02bc72880b7218102be05780c31c9d02fe07c80bf015a04bc72d40f99cba438406190e4817f397c06390e2809b00748bc804c805300c4014801d017d031600c824a805b00b4014801d0d160a5431a404d819e00c4012843b002603e402680c481731ab405c40c5819e002c2c7404d896e04840624001809a02b4063800081f300c406784330026040407c93610189029670a8115203d018e8c285dd00c50176012805c814300bc068905680030284000404d814a0002001c0030099024e00180928273000c3c341138226000209bc2d1000104d657380008267000c0a2413194ca0002096c00316a104ae47880008247000c3d9411f8006328208dc9f50001046620d80008213000c4c54107800630d2082c003134903de8a4800081e7000ca3640f180062c42077c6cf000103b6366800081d7000c5b840e9800628a2072c0030769038600181fe81bb000c10140d980062dea06ac003155d034e0018b7881a31b9c00040cb8dd20002060c52f000100e601c8a10817f046406e40bd80062dca05cc039145902ce00c8015020e0382046d5ef007900be02a808d005e062c08280b322b21e8c07940b38166403c017808d031604142d480030166403c017808d031604140df8533040655d427081ab279a00f2017c003000202cc807808d1caa4a6c94b8f57005a009c00d802f02e2436405c852f1ae6080a05cc0b3201e16a429940b3811a39540b68c6925363d5a046c5eb011a45e47ab801b252e03b2054c0010a061b9c05089510192402a04ac07d00a9017600c91dd234d014e00183628073000c5b8803900a62e5c02e885b16b901760058ba080a7000402e8ba100722d740018b7117260e5402986ab22c23832029c095000100e6559800316e201540f380010c322e640008053172e18645c980a90072168408e970f047e02ca01cc00106321b3c30b82250c3204f411780b902fe023c9e180388173000430c80bc8153000418c86190d9e185c11280a92e1e08fc05980b9017b17ac2d58411018902e609e8ff31e3a3fc405580048167000437385a91fdd02a600083190c320474a2689d1119a5b72029c001000645845c98b710b2607b416f813d040614cc7948d55001618644d580530d82034431e826303de49b2051d3ed2ca9027e8ee95311ea602ec7ab409daafe59dc04791791ea63d5c067801f010a10ec7aa4097a07a0ff47108097017654c48214097a07e40f40648e20802f1afc3608ba8801b10ec02b40038002000c3738001001a025c09e80030a66005c02a809d1ea6027c03e8dd701a659dc7aa80851ead027e006943c813b00040068097027a000c299801700aa55fc2088dd70c2a01f455e91dd156a02647aa40978002003400180b30a65025630c8b988113375c0638f54801b0004006800309ca4872006c0010236000404481db05760032044c00100061b9c30b91d3043e10dc02b82bb008b19ec0224077a6fa015a039c43700ad018e0f28cd880874774a9890b9017642f2019c09d000100ae00086170871009630b8000803315e4006806c8027) (ReplayFast.packedGroup 6 0x1c0098bcd0006015403e800f216e044c33a957f182e42d485680852161003e33b93c31cf50036000800700262e640058bcd174e000c2b38054801300040038013173201542858ba6800f0004005802500122e845e9840b001a015405880070ffe20cc3ce40078002002c5d088952d36001a006c001001600245d0840b000a2c3c04a800e80130004012800500aa01f4004801115fe2e6c00688e080230024008805500fa0094002840b0162003c58485b90d7e000c05a8055105a20d488b88010e0a2254b4d8393047a2862007cddb001b1e540a1400980020094004917b000201545cd840b01621bac3218a948013002437580368013157408e4007801228f2002c013000a009406c40058002015407580b1006a02f2000c0050002002c00680072c69003601480050002033c0058424800b00a402e400180420384008800d0052001400781330001003e02280058022002c0148019014e03fc00a80050079001e0208029003a033c1ae801528d20084003400d80520312002c06d002a00a460e84ed00b603bc1f58d5701fa02ca001c01100aa19242f291750006001400d8013047e00a4055803b001a05c40b980b701863cd48268ff1002e4612006c00322ea001400980ab007619242f2801b047e012c0148047005e5c64703800f0cf9001600191750052179432480050026012c081823f1c52003482a801b8632007a006c0290bca19242f68099018e032481480a120a25394b8c8fff20723b5c4d94005800645d400286490096004c11f802900fa38a42f28319003e012401d40058c9245d402580030052179418c801f0036012400280390bda0e4c0068e36803f007409481a10cfa03cc21d401b80f2000c009823f0c92012c00e80290c961afc01180270056007c01685ed01923e7483c816702c600fc00d8f44805b08fc82a8033020e059c3e383bc804701848ba86490006004c11f80290086193432785e50e020e4c0119055020e0e5c145878b1b9241f4a7286370ec24fda011c39300c200a42f286490bda0264063800d060619ec007906100463ff2006c02d29ca00c40ac863727ee1bf41c586a119aa00345504039800a397c2f6802b1c6d009e01485e5017e438c825867b0bda429c839922929ca423200dc01700c5000e3249175009601546d082990052010c32585e500060264055804d009201f400d80d704ce41f410882912129006e32485e50c9e19348ba805500060264014804b009a0124030807d00f250a46d082990c96006c33e831100bd006e05580290e0219ec01c8301034a1ebc0a6922100660a144bd92970c1a0d7484a80270036168c318807e809b10e422e8068809749349e1867c8007000c0098ba6800719248ba94290c9245d400182910c6d000e35180550e0211640bb8a61289a0eb408e817d0116000c00c851d1df22e4a024c099015639ba023ce1b0bda389201ac03501a5010e1918010800b04dc0024039826a0012019c131000900c60e08004805f0d0c002402b867a0012014c0d10009007e19f8004803b03bc00840178026138c00c88dd037a060a000c001014900460298004801b005c02080550022003414c813d0172004c11f801f00722b0c05886eb141215bc0f3801d00520a941518f40805300140688f38803b15bc0f3801c803f0a64009823f00aa0044006813d05fa01f400f842104622e640f380b1246e49fa00fcf2f2786374200bc0550022003409e80b922e203740098017005234ac00f4029800a04cc029401f853208fc78e927f01461084b8887c901261dcc0c34017802e45c40828d2b003b0f0c3e493ed1575005e14c823f22e202e417e81051a563c742109711054a0a8c071401180aa03ac006813d000a0354074801100fa02c40688148802303a4032810f0179003602580250976004c02a820905fa0a64aaa807111c220dc3e8879906cd00160058017001a0094008801d000a169c02b4005801a00140958032803b001401280ef06320892006c0250019004600280ef011e45e4066801d0036099c18c9326801b005c299800501de16348e3801500da08a447b808d06ee25ec0fd400582be0012004c06f02310016012801f00220014005801300520a0c56186eb00120034551802b004245c427d8829207a220408581072a722ad2015c01300220084208400d8026064c00b82992de2046420884fb1c9e00340df81c72c021e3c777400d9f5e393c7a9816300a9002601480050022007c009800d0012064c11f89f1119a0a64b78811925aa13ec0378e4f1f5e00ac9c38eef0f1e058ca528f528057393c005909905aa039c18087b5008630f49db80df01ca00ac86090c3091a0bb2014c0050022007c009800d005e08fc4f896f102324b5401880290087015cabd867c805301bc00994ef001600142538c3d276e037c33a80e5008e00a432b8a5100b2003c7908a03013627ba018c01325aa19ec039402f800a007c0088013001a005c673867b005e486c08c812d024601ea017c005003e004c0068ce70cf601da006c26b04d2035c61e803126c2003200fc0110092004c00580172cee00bc043957f22f2007400f8269011e033406780f1038a10ec021810b207e021481e40498026021c027823f25e60e443a64011800a0044024808f0106033c9e64049804a005c008800501ba004c0248883043e)) (q (ReplayFast.packedGroup 1 0x489a001c003000e004c0128bc6800700a4000800500060bf400680650012001c0098b0700aa01f41068a352aaa04f40a44003801a019402085e50012) (ReplayFast.packedGroup 0 0x800b0026000c5598abb15861bac55a8127097a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42063 : (runProg 6 (evenMask 217) (s42063,get4 s42063 0) p42063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h76 h79 h84 h90 h93 h100 h102 h107 h111 h116 h118 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42063 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R Z7434 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z806 u76 76) u79 79),(R Z4890 u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1714,Z5488,Z1714,Z1714⟩,⟨(R u116 Z2645 116),Z6772,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z163,Z3882,Z7629,Z163⟩,⟨(R Z1044 u29 29),Z5034,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u38 Z1949 38),(R Z5755 u107 107),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z2938 57),Z6886,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4263 u26 26) u90 90),Z7845,(R u71 Z369 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2214 u47 47),Z6006,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3211,Z7027,Z3211,Z3211⟩⟩,⟨⟨(R Z620 u29 29),Z4670,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R (R Z5353 u26 26) u90 90) u100 100),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u111 Z2429 111),Z6518,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3472,Z7198,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3758,Z7485,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4932,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,(R Z5597 u100 100),Z1768,Z1768⟩,⟨Z2735,(R Z6796 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3990 u76 76),(R Z7693 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1086,(R (R Z5064 u84 84) u107 107),Z1086,Z1086⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5788,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2961 121),Z6906,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4291 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5254 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2257,Z6073,Z2257,Z2257⟩,⟨Z3333,(R Z7072 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z674,(R Z4750 u76 76),Z674,Z674⟩,⟨(R u93 Z1580 93),(R (R Z5381 u26 26) u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u111 Z2481 111),Z6626,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3522,(R Z7228 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R Z7525 u28 28),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R Z4954 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,(R (R Z5663 u100 100) u107 107),Z1822,Z1822⟩,⟨(R u62 Z2781 62),(R Z6829 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4075 u100 100),(R Z7741 u28 28),(R u7 Z314 7)⟩,⟨Z1114,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1114,Z1114⟩,⟨(R u57 Z2093 57),Z5817,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3030 57),Z6931,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4350,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1374,Z5291,Z1374,Z1374⟩,⟨Z2313,(R Z6194 u28 28),Z2313,Z2313⟩,⟨Z3384,Z7100,Z3384,Z3384⟩⟩,⟨⟨Z692,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),Z692,Z692⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5399 u26 26) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2538 121),Z6724,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3610,Z7268,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,Z7584,(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,(R Z4998 u100 100),Z956,Z956⟩,⟨Z1914,(R Z5682 u100 100),Z1914,Z1914⟩,⟨(R u120 Z2856 120),Z6856,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4142 u84 84) u100 100),Z7777,(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R (R Z5137 u84 84) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,Z5859,Z2166,Z2166⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6972 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z547,Z4575,Z547,Z547⟩,⟨Z1427,(R (R Z5319 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u62 Z2354 62),Z6386,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3437,Z7146,Z3437,Z3437⟩⟩,⟨⟨Z758,(R (R Z4844 u76 76) u100 100),Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z5447 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),Z6743,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3653,(R Z7355 u28 28),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,Z7440,(R u1 Z12 1)⟩,⟨Z811,(R (R (R Z4905 u26 26) u84 84) u90 90),Z811,Z811⟩,⟨Z1727,Z5497,Z1727,Z1727⟩,⟨(R u116 Z2649 116),Z6780,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3886,(R Z7644 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R u93 Z1051 93),Z5038,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1984 7),Z5764,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),Z6890,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4274 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1212 120),(R (R Z5203 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2245,Z6014,Z2245,Z2245⟩,⟨(R (R Z3235 u47 47) u64 64),Z7046,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),Z4702,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u111 (R (R Z2449 u79 79) u107 107) 111),(R Z6542 u28 28),(R u111 (R (R Z2449 u79 79) u107 107) 111),(R u111 (R (R Z2449 u79 79) u107 107) 111)⟩,⟨Z3500,(R Z7205 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z7497,(R u65 Z29 65)⟩,⟨Z859,(R (R Z4939 u26 26) u90 90),Z859,Z859⟩,⟨Z1779,(R Z5619 u107 107),Z1779,Z1779⟩,⟨Z2744,Z6802,Z2744,Z2744⟩⟩,⟨⟨Z268,(R (R Z4014 u76 76) u107 107),Z7705,Z268⟩,⟨(R Z1097 u30 30),(R Z5071 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u38 Z2031 38),(R Z5794 u107 107),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6911,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4298 u26 26) u90 90),Z436,Z436⟩,⟨Z1355,Z5269,Z1355,Z1355⟩,⟨Z2261,Z6087,Z2261,Z2261⟩,⟨Z3351,Z7078,Z3351,Z3351⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1586,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1586,Z1586⟩,⟨(R u111 Z2487 111),Z6650,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3531,Z7243,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,Z7532,(R u1 Z45 1)⟩,⟨Z917,(R Z4979 u100 100),Z917,Z917⟩,⟨Z1829,(R Z5667 u100 100),Z1829,Z1829⟩,⟨Z2825,Z6835,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),Z4099,(R Z7747 u28 28),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),(R Z5101 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2117 121),Z5826,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),(R Z6936 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z497,Z4442,Z497,Z497⟩,⟨Z1378,Z5299,Z1378,Z1378⟩,⟨Z2320,Z6214,Z2320,Z2320⟩,⟨Z3390,(R Z7118 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z699,(R (R (R Z4794 u26 26) u76 76) u90 90),Z699,Z699⟩,⟨Z1638,(R (R Z5404 u26 26) u90 90),Z1638,Z1638⟩,⟨(R u121 Z2548 121),Z6730,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z7283,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R Z7591 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),Z5013,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,(R Z5688 u100 100),Z1923,Z1923⟩,⟨(R u120 Z2860 120),Z6862,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4162 u84 84),Z7797,(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R (R Z5157 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,Z5871,Z2177,Z2177⟩,⟨(R Z3120 u128 128),Z6985,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z553,(R Z4614 u107 107),Z553,Z553⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5323 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6418,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3445,Z7154,Z3445,Z3445⟩⟩,⟨⟨Z771,(R (R Z4859 u76 76) u107 107),Z771,Z771⟩,⟨(R u65 Z1689 65),Z5466,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2626,Z6749,Z2626,Z2626⟩,⟨Z3663,Z7378,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R Z7449 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z4911 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5508,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2665,Z6786,Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z3939 u107 107),Z7663,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1058 93),Z5050,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1996 7),Z5769,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2948 57),Z6894,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1224 120),Z5212,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2249,Z6041,Z2249,Z2249⟩,⟨(R u111 Z3257 111),Z7055,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4739 u76 76) u100 100),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u126 Z1546 126),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u111 (R (R Z2453 u79 79) u107 107) 111),(R Z6554 u28 28),(R u111 (R (R Z2453 u79 79) u107 107) 111),(R u111 (R (R Z2453 u79 79) u107 107) 111)⟩,⟨Z3506,Z7216,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R Z7512 u28 28),(R u65 Z33 65)⟩,⟨Z877,(R (R Z4944 u26 26) u90 90),Z877,Z877⟩,⟨Z1791,Z5626,Z1791,Z1791⟩,⟨Z2764,Z6810,Z2764,Z2764⟩⟩,⟨⟨Z294,(R Z4030 u76 76),Z7714,Z294⟩,⟨(R Z1102 u30 30),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2048,(R Z5802 u107 107),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6919,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z462,(R (R Z4307 u26 26) u90 90),Z462,Z462⟩,⟨(R Z1363 u28 28),Z5276,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6130 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3357,(R Z7085 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z682,(R (R Z4772 u76 76) u100 100),Z682,Z682⟩,⟨(R u93 Z1594 93),(R (R Z5390 u26 26) u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2495,Z6714,Z2495,Z2495⟩,⟨Z3547,(R Z7250 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z7542,(R u65 Z65 65)⟩,⟨Z926,Z4987,Z926,Z926⟩,⟨(R Z1839 u52 52),(R (R Z5673 u100 100) u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2848 u56 56),(R Z6841 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4122 u84 84),(R Z7753 u28 28),(R u71 Z326 71)⟩,⟨Z1129,(R Z5126 u84 84),Z1129,Z1129⟩,⟨(R Z2131 u107 107),Z5834,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3055 121),Z6942,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z506,(R (R Z4480 u100 100) u107 107),Z506,Z506⟩,⟨Z1386,Z5306,Z1386,Z1386⟩,⟨Z2330,(R Z6310 u28 28),Z2330,Z2330⟩,⟨Z3417,(R Z7128 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z703,(R (R Z4826 u76 76) u100 100),Z703,Z703⟩,⟨Z1646,(R (R Z5410 u26 26) u90 90),Z1646,Z1646⟩,⟨Z2560,Z6734,Z2560,Z2560⟩,⟨Z3619,(R Z7297 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z7598,Z141⟩,⟨Z973,Z5019,Z973,Z973⟩,⟨(R u38 Z1931 38),(R Z5696 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2869,Z6868,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z361 71),(R Z4182 u84 84),Z7803,(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5176 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2186,Z5959,Z2186,Z2186⟩,⟨(R u62 Z3181 62),(R Z6994 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z561,Z4650,Z561,Z561⟩,⟨(R u93 Z1476 93),(R (R Z5342 u26 26) u90 90),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6434,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3451,Z7181,Z3451,Z3451⟩⟩,⟨⟨Z779,(R Z4864 u76 76),Z779,Z779⟩,⟨(R u65 Z1698 65),(R Z5474 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),(R Z6754 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3677,Z7404,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,Z7464,(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R (R Z4921 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u102 102),(R Z5592 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6792,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3978 u76 76) u84 84),(R Z7689 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z5778,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),Z6900,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4285 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5248 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2253,Z6057,Z2253,Z2253⟩,⟨Z3319,Z7063,Z3319,Z3319⟩⟩,⟨⟨Z657,(R Z4745 u76 76),Z657,Z657⟩,⟨(R Z1574 u29 29),(R (R Z5376 u26 26) u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6602,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3515,Z7221,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,Z7518,(R u1 Z37 1)⟩,⟨Z897,(R (R Z4948 u26 26) u90 90),Z897,Z897⟩,⟨(R (R Z1816 u100 100) u107 107),Z5639,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6817,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z298 u102 102),Z4054,(R Z7733 u28 28),(R Z298 u102 102)⟩,⟨Z1107,(R (R (R Z5081 u26 26) u84 84) u90 90),Z1107,Z1107⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5809 u107 107),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z3020 57),Z6925,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4322 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1369,(R Z5284 u107 107),Z1369,Z1369⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6155,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3375,Z7091,Z3375,Z3375⟩⟩,⟨⟨Z687,(R (R (R Z4784 u26 26) u76 76) u90 90),Z687,Z687⟩,⟨Z1614,(R (R Z5395 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6718,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,Z7261,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,Z7563,(R u65 Z69 65)⟩,⟨Z940,(R Z4994 u100 100),Z940,Z940⟩,⟨Z1871,(R (R Z5678 u100 100) u107 107),Z1871,Z1871⟩,⟨(R u120 Z2852 120),(R Z6847 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7759 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1139 7),(R (R Z5131 u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2159,Z5845,Z2159,Z2159⟩,⟨Z3071,Z6958,Z3071,Z3071⟩⟩,⟨⟨Z519,(R Z4494 u100 100),Z519,Z519⟩,⟨Z1390,(R (R Z5314 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2339,(R Z6362 u28 28),Z2339,Z2339⟩,⟨Z3427,(R Z7133 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4839 u76 76) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1656 u128 128),(R (R Z5417 u26 26) u90 90),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2585,Z6739,Z2585,Z2585⟩,⟨Z3645,Z7303,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z159,Z3878,Z7608,Z159⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5027 u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u38 Z1940 38),(R Z5703 u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 Z2914 120),Z6877,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4231,Z7819,(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R (R Z5193 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,Z5998,Z2204,Z2204⟩,⟨(R u126 Z3205 126),Z7002,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z571 u28 28),Z4659,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u93 Z1487 93),(R (R Z5346 u26 26) u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2386 126),Z6466,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,Z7189,Z3458,Z3458⟩⟩,⟨⟨Z799,(R Z4877 u76 76),Z799,Z799⟩,⟨(R u65 Z1704 65),Z5481,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2640 116),Z6760,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3707,Z7416,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,Z7436,(R u1 Z5 1)⟩,⟨(R (R Z807 u76 76) u79 79),(R Z4894 u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u38 Z1723 38),Z5492,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2646 116),Z6774,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z164,Z3883,(R Z7633 u28 28),Z164⟩,⟨Z1046,Z5035,Z1046,Z1046⟩,⟨(R u38 Z1950 38),(R Z5757 u107 107),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z2939 57),Z6887,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1206 u56 56),(R (R Z5200 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2242,Z6009,Z2242,Z2242⟩,⟨(R (R Z3232 u47 47) u64 64),Z7038,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z621,Z4679,Z621,Z621⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u111 Z2430 111),(R Z6534 u28 28),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3488,Z7202,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R Z7491 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z4933,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,Z5611,Z1770,Z1770⟩,⟨Z2738,Z6798,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4002 u76 76) u100 100),(R Z7696 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z5067 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z5790 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R Z6907 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4292 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R Z5256 u100 100),Z1341,Z1341⟩,⟨Z2258,Z6074,Z2258,Z2258⟩,⟨Z3337,Z7074,Z3337,Z3337⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1581 93),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u111 Z2482 111),Z6634,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3524,Z7234,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,(R Z7526 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4956,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1823,(R Z5664 u100 100),Z1823,Z1823⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6831,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4092,(R Z7742 u28 28),(R u7 Z315 7)⟩,⟨Z1116,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1116,Z1116⟩,⟨(R u57 Z2095 57),Z5821,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),Z6932,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4422 u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1375,Z5292,Z1375,Z1375⟩,⟨(R Z2316 u47 47),(R Z6195 u28 28),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3385,Z7102,Z3385,Z3385⟩⟩,⟨⟨Z693,(R (R (R Z4791 u26 26) u76 76) u90 90),Z693,Z693⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5401 u26 26) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6725,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,Z7273,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R Z7588 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z5000 u100 100),Z958,Z958⟩,⟨(R Z1919 u102 102),(R Z5683 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2857 120),Z6857,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4143 u84 84) u100 100),Z7778,(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5151 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z5862,Z2171,Z2171⟩,⟨(R u116 Z3105 116),Z6976,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z548,(R Z4594 u107 107),Z548,Z548⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5320 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6409 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3439,Z7147,Z3439,Z3439⟩⟩,⟨⟨Z759,(R (R Z4845 u76 76) u100 100),Z759,Z759⟩,⟨(R u1 Z1672 1),(R Z5450 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u118 118),Z6744,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3654,(R Z7357 u28 28),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3721,(R Z7445 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z4906 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1729 38),Z5498,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2651,Z6782,Z2651,Z2651⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z3895 u76 76),(R Z7645 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z1053,Z5040,Z1053,Z1053⟩,⟨(R u7 Z1987 7),Z5766,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),(R Z6891 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4275 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1217 120),(R (R Z5204 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2246,Z6029,Z2246,Z2246⟩,⟨(R u111 Z3254 111),Z7048,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z632,(R (R Z4733 u76 76) u84 84),Z632,Z632⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u111 (R (R Z2450 u79 79) u107 107) 111),(R Z6543 u28 28),(R u111 (R (R Z2450 u79 79) u107 107) 111),(R u111 (R (R Z2450 u79 79) u107 107) 111)⟩,⟨Z3501,Z7208,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R Z7502 u28 28),(R u65 Z30 65)⟩,⟨Z864,(R (R (R Z4940 u26 26) u90 90) u100 100),Z864,Z864⟩,⟨Z1787,(R Z5623 u107 107),Z1787,Z1787⟩,⟨Z2757,Z6805,Z2757,Z2757⟩⟩,⟨⟨Z285,(R (R Z4016 u76 76) u107 107),Z7707,Z285⟩,⟨(R Z1098 u30 30),(R Z5072 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2035,(R Z5796 u107 107),Z2035,Z2035⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6912,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4299 u26 26) u90 90),Z440,Z440⟩,⟨Z1358,Z5271,Z1358,Z1358⟩,⟨Z2262,Z6111,Z2262,Z2262⟩,⟨Z3352,Z7082,Z3352,Z3352⟩⟩,⟨⟨Z679,(R (R Z4761 u76 76) u84 84),Z679,Z679⟩,⟨Z1588,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1588,Z1588⟩,⟨(R u111 Z2489 111),Z6686,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3534,Z7244,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,Z7535,(R u65 Z62 65)⟩,⟨Z921,Z4981,Z921,Z921⟩,⟨Z1831,(R Z5668 u100 100),Z1831,Z1831⟩,⟨Z2836,Z6838,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z319 71),Z4107,(R Z7748 u28 28),(R u71 Z319 71)⟩,⟨(R Z1126 u118 118),(R (R Z5115 u84 84) u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2119 121),Z5827,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3045 121),Z6938,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z499,Z4450,Z499,Z499⟩,⟨Z1379,Z5301,Z1379,Z1379⟩,⟨(R u111 Z2322 111),Z6219,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3412,Z7121,Z3412,Z3412⟩⟩,⟨⟨Z700,(R (R (R Z4795 u26 26) u76 76) u90 90),Z700,Z700⟩,⟨Z1640,(R (R Z5406 u26 26) u90 90),Z1640,Z1640⟩,⟨(R u121 Z2550 121),Z6731,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3616,Z7289,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R Z7592 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),Z5014,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1925 38),(R Z5689 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2862,Z6863,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z342 7),(R Z4170 u84 84),Z7798,(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2180,Z5939,Z2180,Z2180⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6988,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z555,(R Z4618 u107 107),Z555,Z555⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5325 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2364 62),Z6419,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3446,Z7158,Z3446,Z3446⟩⟩,⟨⟨Z772,(R Z4861 u76 76),Z772,Z772⟩,⟨(R u65 Z1692 65),Z5467,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,Z6750,Z2629,Z2629⟩,⟨Z3670,Z7398,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,Z7454,(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R Z4914 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5589 u100 100) u107 107),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6787,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z194,Z3947,Z7668,Z194⟩,⟨(R u93 Z1064 93),Z5052,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2007 71),Z5772,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),Z6895,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4282 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u120 Z1228 120),Z5216,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2250,Z6043,Z2250,Z2250⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7058 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z652,(R Z4741 u76 76),Z652,Z652⟩,⟨Z1553,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1553,Z1553⟩,⟨Z2454,(R Z6566 u28 28),Z2454,Z2454⟩,⟨Z3508,(R Z7217 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,Z7514,(R u65 Z34 65)⟩,⟨(R Z885 u26 26),(R (R Z4945 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5630,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6811,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4042 u76 76),Z7717,(R Z295 u102 102)⟩,⟨Z1103,(R (R (R Z5078 u26 26) u84 84) u90 90),Z1103,Z1103⟩,⟨(R Z2055 u56 56),(R Z5803 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6920,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4308 u26 26) u90 90),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R Z1364 u28 28),(R Z5279 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6142,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3359,Z7087,Z3359,Z3359⟩⟩,⟨⟨Z683,(R (R Z4775 u76 76) u107 107),Z683,Z683⟩,⟨Z1597,(R (R Z5391 u26 26) u90 90),Z1597,Z1597⟩,⟨Z2498,Z6715,Z2498,Z2498⟩,⟨Z3548,(R Z7252 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,Z7547,(R u65 Z66 65)⟩,⟨Z928,Z4989,Z928,Z928⟩,⟨(R Z1842 u52 52),(R (R Z5674 u100 100) u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2849 u56 56),(R Z6842 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4124 u84 84),(R Z7754 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R (R Z5128 u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z5839,Z2136,Z2136⟩,⟨(R u121 Z3057 121),(R Z6949 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z514,(R Z4483 u100 100),Z514,Z514⟩,⟨Z1387,Z5308,Z1387,Z1387⟩,⟨(R u111 Z2332 111),Z6322,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3422,(R Z7129 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z704,(R Z4833 u76 76),Z704,Z704⟩,⟨Z1649,(R (R Z5411 u26 26) u90 90),Z1649,Z1649⟩,⟨(R Z2581 u52 52),Z6735,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3620,Z7299,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z155,Z3875,Z7601,Z155⟩,⟨Z976,Z5020,Z976,Z976⟩,⟨(R u38 Z1936 38),(R Z5698 u100 100),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2877,Z6869,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4191 u26 26) u90 90),Z7808,(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5185 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2187,Z5962,Z2187,Z2187⟩,⟨(R u62 Z3182 62),(R Z6995 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z564,Z4651,Z564,Z564⟩,⟨(R u93 Z1481 93),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u126 Z2377 126),Z6435,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,Z7183,Z3452,Z3452⟩⟩,⟨⟨Z780,(R Z4866 u76 76),Z780,Z780⟩,⟨(R u65 Z1700 65),(R Z5475 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),Z6756,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3689,Z7407,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z7469,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z4925 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5593 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6793,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3982 u76 76),(R Z7690 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5058 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z5781,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z6903,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4286 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R (R Z5249 u100 100) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,(R Z6062 u28 28),Z2254,Z2254⟩,⟨Z3321,Z7064,Z3321,Z3321⟩⟩,⟨⟨Z663,(R Z4746 u76 76),Z663,Z663⟩,⟨(R Z1577 u29 29),(R (R Z5377 u26 26) u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6610,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3517,Z7222,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R Z7522 u28 28),(R u1 Z38 1)⟩,⟨Z909,(R (R Z4950 u26 26) u90 90),Z909,Z909⟩,⟨(R Z1817 u107 107),Z5648,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2771 u125 125),Z6818,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4058 u26 26) u90 90),(R Z7734 u28 28),(R u7 Z304 7)⟩,⟨Z1108,(R (R (R Z5082 u26 26) u84 84) u90 90),Z1108,Z1108⟩,⟨Z2083,(R Z5810 u107 107),Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z6926,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4334 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1370,Z5286,Z1370,Z1370⟩,⟨(R (R Z2294 u76 76) u100 100),Z6175,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3378,Z7096,Z3378,Z3378⟩⟩,⟨⟨Z689,(R (R (R Z4786 u26 26) u76 76) u90 90),Z689,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5396 u26 26) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6719,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,Z7265,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R Z7568 u28 28),(R u65 Z70 65)⟩,⟨Z942,(R Z4995 u100 100),Z942,Z942⟩,⟨(R u38 Z1879 38),(R (R Z5679 u100 100) u107 107),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u120 Z2853 120),Z6849,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨Z334,(R Z4130 u84 84),(R Z7765 u28 28),Z334⟩,⟨(R u7 Z1141 7),(R (R Z5132 u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,Z5849,Z2161,Z2161⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6961 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4500 u100 100),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1391,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1391,Z1391⟩,⟨(R Z2346 u125 125),Z6370,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3428,Z7140,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1657 u128 128),(R Z5431 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2586 u52 52),Z6740,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3647,(R Z7322 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z160,Z3879,Z7613,Z160⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5028 u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u38 Z1942 38),(R Z5704 u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6880,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4232,Z7823,(R u71 Z366 71)⟩,⟨Z1182,(R (R Z5195 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2209,Z6001,Z2209,Z2209⟩,⟨(R u126 Z3206 126),Z7009,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z572 u28 28),Z4666,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u93 Z1490 93),(R (R Z5347 u26 26) u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2390 126),Z6478,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3469,(R Z7192 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z800,(R Z4879 u76 76),Z800,Z800⟩,⟨Z1706,Z5482,Z1706,Z1706⟩,⟨(R u116 Z2642 116),Z6763,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3708,Z7418,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,Z7437,(R u1 Z6 1)⟩,⟨(R Z808 u79 79),(R Z4899 u76 76),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u38 Z1724 38),Z5494,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u116 Z2647 116),Z6775,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z166,Z3884,Z7636,Z166⟩,⟨(R Z1047 u29 29),Z5036,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1977,(R Z5759 u107 107),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6888,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z386,(R (R (R Z4267 u26 26) u90 90) u100 100),Z386,Z386⟩,⟨(R Z1207 u56 56),(R (R Z5201 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2243,Z6010,Z2243,Z2243⟩,⟨(R Z3233 u64 64),Z7040,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z623 u29 29),Z4686,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5355 u26 26) u90 90) u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u111 Z2435 111),(R Z6538 u28 28),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3489,Z7203,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,Z7493,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z4936,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z5616,Z1771,Z1771⟩,⟨Z2740,Z6799,Z2740,Z2740⟩⟩,⟨⟨Z247,(R (R Z4004 u76 76) u100 100),Z7698,Z247⟩,⟨Z1089,(R Z5068 u84 84),Z1089,Z1089⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5791 u107 107),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2963 121),Z6909,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4295 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,(R Z5257 u100 100),Z1352,Z1352⟩,⟨Z2259,Z6081,Z2259,Z2259⟩,⟨Z3339,Z7075,Z3339,Z3339⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4755 u76 76) u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u93 Z1583 93),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u111 Z2484 111),Z6638,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3525,Z7240,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3806,(R Z7527 u28 28),(R u1 Z43 1)⟩,⟨(R Z915 u90 90),Z4959,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1825,(R Z5665 u100 100),Z1825,Z1825⟩,⟨(R u62 Z2790 62),Z6832,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4094,(R Z7743 u28 28),(R u7 Z316 7)⟩,⟨Z1119,(R Z5097 u84 84),Z1119,Z1119⟩,⟨(R u57 Z2099 57),Z5823,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3032 57),Z6933,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,(R Z4423 u100 100),Z493,Z493⟩,⟨Z1376,Z5294,Z1376,Z1376⟩,⟨(R Z2318 u47 47),Z6202,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3386,Z7103,Z3386,Z3386⟩⟩,⟨⟨Z695,(R (R (R Z4792 u26 26) u76 76) u90 90),Z695,Z695⟩,⟨Z1633,(R (R Z5402 u26 26) u90 90),Z1633,Z1633⟩,⟨(R u121 Z2542 121),Z6726,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7274,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R Z7589 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),(R Z5001 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1920 u102 102),(R Z5685 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2858 120),Z6858,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4154 u84 84) u107 107),Z7787,(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z5155 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2173,Z5865,Z2173,Z2173⟩,⟨(R u116 Z3106 116),Z6978,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z550,(R Z4602 u107 107),Z550,Z550⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5321 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2358 62),(R Z6410 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,Z7148,Z3441,Z3441⟩⟩,⟨⟨Z768,(R (R Z4847 u76 76) u100 100),Z768,Z768⟩,⟨(R u1 Z1674 1),(R Z5452 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,Z6747,Z2613,Z2613⟩,⟨Z3656,(R Z7358 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,(R Z7446 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z4908 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z5501,Z1746,Z1746⟩,⟨Z2656,(R Z6783 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3899,Z7656,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1054 93),Z5041,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1990 7),Z5767,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6892,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1222,(R (R Z5206 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2247,Z6030,Z2247,Z2247⟩,⟨Z3255,Z7049,Z3255,Z3255⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u126 Z1541 126),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u111 (R Z2451 u79 79) 111),(R Z6546 u28 28),(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨Z3503,Z7210,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,Z7505,(R u65 Z31 65)⟩,⟨Z868,(R (R Z4942 u26 26) u90 90),Z868,Z868⟩,⟨Z1788,(R Z5624 u107 107),Z1788,Z1788⟩,⟨Z2758,Z6807,Z2758,Z2758⟩⟩,⟨⟨Z287,(R Z4022 u76 76),Z7708,Z287⟩,⟨(R Z1100 u30 30),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u38 Z2041 38),(R Z5800 u107 107),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6913,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z453,(R (R Z4300 u26 26) u90 90),Z453,Z453⟩,⟨Z1359,Z5273,Z1359,Z1359⟩,⟨Z2264,Z6114,Z2264,Z2264⟩,⟨Z3353,Z7083,Z3353,Z3353⟩⟩,⟨⟨Z680,(R (R Z4766 u76 76) u84 84),Z680,Z680⟩,⟨(R u93 Z1590 93),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2491,Z6699,Z2491,Z2491⟩,⟨Z3545,(R Z7248 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,Z7539,(R u65 Z63 65)⟩,⟨Z922,Z4984,Z922,Z922⟩,⟨Z1833,(R Z5670 u100 100),Z1833,Z1833⟩,⟨Z2842,(R Z6839 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),Z4114,(R Z7749 u28 28),(R u71 Z321 71)⟩,⟨(R Z1127 u118 118),(R Z5120 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),Z5830,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z6939,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z500,(R Z4473 u100 100),Z500,Z500⟩,⟨Z1384,Z5302,Z1384,Z1384⟩,⟨(R u111 Z2323 111),Z6230,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3413,Z7123,Z3413,Z3413⟩⟩,⟨⟨Z701,(R (R (R Z4797 u26 26) u76 76) u90 90),Z701,Z701⟩,⟨Z1643,(R (R Z5407 u26 26) u90 90),Z1643,Z1643⟩,⟨(R u121 Z2551 121),Z6732,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3617,Z7293,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R Z7593 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,Z5016,Z969,Z969⟩,⟨(R u38 Z1928 38),(R Z5691 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2865,Z6864,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z343 7),(R Z4174 u84 84),Z7799,(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R Z5165 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2183,Z5954,Z2183,Z2183⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6992 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z557,Z4623,Z557,Z557⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5326 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6422,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3447,Z7163,Z3447,Z3447⟩⟩,⟨⟨Z774,(R Z4862 u76 76),Z774,Z774⟩,⟨(R u65 Z1694 65),Z5469,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6751,Z2632,Z2632⟩,⟨Z3672,Z7400,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7461,(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R Z4919 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5590 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 Z2694 116),Z6788,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3955,Z7669,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1067 93),Z5053,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2010 71),Z5773,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),Z6896,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4283 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1229 u84 84),Z5241,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2251,Z6046,Z2251,Z2251⟩,⟨Z3317,Z7060,Z3317,Z3317⟩⟩,⟨⟨Z653,(R (R Z4742 u76 76) u107 107),Z653,Z653⟩,⟨Z1560,(R (R Z5374 u26 26) u90 90),Z1560,Z1560⟩,⟨Z2472,Z6587,Z2472,Z2472⟩,⟨Z3509,Z7219,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z35,Z3782,Z7515,Z35⟩,⟨Z887,(R (R Z4946 u26 26) u90 90),Z887,Z887⟩,⟨(R Z1814 u100 100),Z5633,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6813,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4046 u76 76),Z7723,(R Z296 u102 102)⟩,⟨Z1104,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z1104,Z1104⟩,⟨(R u120 Z2064 120),(R Z5805 u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3018,(R Z6922 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z473,(R (R Z4310 u26 26) u90 90),Z473,Z473⟩,⟨(R Z1365 u28 28),(R Z5281 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6149,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3372,Z7088,Z3372,Z3372⟩⟩,⟨⟨Z684,(R Z4782 u76 76),Z684,Z684⟩,⟨(R Z1604 u79 79),(R (R Z5392 u26 26) u90 90),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2506 u128 128),Z6716,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3550,(R Z7253 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,Z7548,(R u65 Z67 65)⟩,⟨Z935,(R Z4992 u100 100),Z935,Z935⟩,⟨(R Z1843 u52 52),(R (R Z5675 u100 100) u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2850 u56 56),(R Z6843 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4125 u26 26) u84 84) u90 90),(R Z7755 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z5841,Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z6952,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z515,(R Z4484 u100 100),Z515,Z515⟩,⟨Z1388,Z5309,Z1388,Z1388⟩,⟨(R u111 Z2334 111),Z6333,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3424,(R Z7130 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),(R Z4834 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1654 u128 128),(R (R Z5413 u26 26) u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2582 u52 52),Z6737,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3642,Z7300,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z156,Z3876,Z7605,Z156⟩,⟨Z982,(R Z5021 u107 107),Z982,Z982⟩,⟨(R u38 Z1937 38),(R Z5700 u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6870,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4223,Z7814,(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5188 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2188,Z5974,Z2188,Z2188⟩,⟨(R u62 Z3191 62),(R Z6996 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z569 u28 28),Z4654,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u93 Z1484 93),(R (R Z5344 u26 26) u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2380 126),Z6446,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z7184,Z3454,Z3454⟩⟩,⟨⟨Z783,(R (R Z4869 u76 76) u107 107),Z783,Z783⟩,⟨(R u65 Z1701 65),(R Z5476 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2637 u52 52),Z6757,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3691,Z7412,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,Z7470,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4927,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z5594 u100 100),Z1765,Z1765⟩,⟨Z2719,Z6794,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7691 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R (R Z5061 u84 84) u100 100),Z1079,Z1079⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5784,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2956 121),Z6904,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4287 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5250 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,(R Z6063 u28 28),Z2255,Z2255⟩,⟨Z3326,Z7068,Z3326,Z3326⟩⟩,⟨⟨Z665,(R Z4747 u76 76),Z665,Z665⟩,⟨Z1578,(R (R Z5378 u26 26) u90 90),Z1578,Z1578⟩,⟨(R (R Z2479 u47 47) u64 64),Z6614,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3519,Z7223,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R Z7523 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4951 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1819,Z5649,Z1819,Z1819⟩,⟨(R u62 Z2777 62),(R Z6819 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4059 u26 26) u90 90),(R Z7736 u28 28),(R u7 Z306 7)⟩,⟨Z1110,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1110,Z1110⟩,⟨(R u57 Z2086 57),(R Z5812 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z6927,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4342,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1372,Z5288,Z1372,Z1372⟩,⟨Z2295,Z6182,Z2295,Z2295⟩,⟨Z3380,(R Z7097 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z690,(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),Z690,Z690⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5397 u26 26) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6720,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3606,Z7266,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R Z7578 u28 28),(R u65 Z71 65)⟩,⟨Z943,(R Z4996 u100 100),Z943,Z943⟩,⟨Z1897,(R Z5680 u100 100),Z1897,Z1897⟩,⟨(R u120 Z2854 120),Z6851,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4131 u84 84),Z7769,(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R Z5134 u84 84) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2162,Z5855,Z2162,Z2162⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6964,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4559,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1392,(R (R Z5317 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2348,Z6374,Z2348,Z2348⟩,⟨Z3430,Z7141,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4842 u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1658 u128 128),(R Z5444 u100 100),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2589 116),Z6741,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3649,Z7328,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z161,Z3880,Z7614,Z161⟩,⟨(R (R Z996 u28 28) u52 52),Z5031,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z1945 38),(R Z5707 u100 100),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6884,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4240,Z7826,(R u71 Z367 71)⟩,⟨Z1193,(R (R (R Z5196 u26 26) u90 90) u100 100),Z1193,Z1193⟩,⟨(R Z2210 u47 47),Z6002,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 Z3209 126),Z7017,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,Z4667,Z599,Z599⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5348 u26 26) u90 90),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u126 Z2393 126),Z6490,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,Z7195,Z3470,Z3470⟩⟩,⟨⟨Z804,(R Z4883 u76 76),Z804,Z804⟩,⟨Z1712,Z5484,Z1712,Z1712⟩,⟨(R u116 Z2643 116),Z6764,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3710,Z7419,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,Z7439,(R u1 Z7 1)⟩,⟨(R (R Z809 u76 76) u79 79),(R Z4900 u76 76),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1726,Z5495,Z1726,Z1726⟩,⟨(R u116 Z2648 116),Z6779,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3885,Z7639,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1049 u29 29),Z5037,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1981 7),Z5762,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),Z6889,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,(R (R (R Z4268 u26 26) u90 90) u100 100),Z387,Z387⟩,⟨Z1210,(R (R Z5202 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2244,Z6011,Z2244,Z2244⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7043 u28 28),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),Z4691,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u111 Z2441 111),(R Z6541 u28 28),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3498,Z7204,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,Z7494,(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R Z4937 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z5618 u107 107),Z1773,Z1773⟩,⟨Z2741,Z6801,Z2741,Z2741⟩⟩,⟨⟨(R u38 Z267 38),(R Z4010 u76 76),Z7701,(R u38 Z267 38)⟩,⟨Z1095,(R Z5069 u84 84),Z1095,Z1095⟩,⟨Z2030,(R Z5792 u107 107),Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),Z6910,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4297 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1353,(R Z5268 u107 107),Z1353,Z1353⟩,⟨Z2260,Z6082,Z2260,Z2260⟩,⟨Z3341,Z7077,Z3341,Z3341⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4756 u76 76) u84 84) u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1584,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1584,Z1584⟩,⟨(R u111 Z2485 111),Z6639,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3528,Z7241,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R Z7530 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4964,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1827,(R Z5666 u100 100),Z1827,Z1827⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6834,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4095,(R Z7744 u28 28),(R u7 Z317 7)⟩,⟨(R Z1124 u118 118),(R Z5100 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2115 121),Z5824,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),Z6935,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z496,(R Z4434 u107 107),Z496,Z496⟩,⟨Z1377,Z5297,Z1377,Z1377⟩,⟨(R Z2319 u47 47),Z6206,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3388,Z7107,Z3388,Z3388⟩⟩,⟨⟨Z696,(R (R (R Z4793 u26 26) u76 76) u90 90),Z696,Z696⟩,⟨Z1637,(R (R Z5403 u26 26) u90 90),Z1637,Z1637⟩,⟨(R u121 Z2544 121),Z6727,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3614,Z7278,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R Z7590 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R Z5012 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1921 u102 102),(R Z5687 u100 100),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2859 120),Z6859,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4158 u84 84),Z7793,(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5156 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2175,Z5868,Z2175,Z2175⟩,⟨(R u116 Z3117 116),(R Z6982 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z551,(R Z4604 u107 107),Z551,Z551⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5322 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2360 62),(R Z6411 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,Z7153,Z3443,Z3443⟩⟩,⟨⟨Z770,(R (R Z4848 u76 76) u100 100),Z770,Z770⟩,⟨(R u1 Z1675 1),(R Z5464 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2625,Z6748,Z2625,Z2625⟩,⟨Z3658,Z7373,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3724,(R Z7448 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z819 1),(R (R Z4909 u84 84) u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1758,Z5502,Z1758,Z1758⟩,⟨Z2658,Z6785,Z2658,Z2658⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z3903 u84 84),Z7660,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1056,Z5049,Z1056,Z1056⟩,⟨(R u7 Z1993 7),Z5768,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6893,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1223 120),(R (R Z5207 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2248,Z6031,Z2248,Z2248⟩,⟨(R u111 Z3256 111),Z7054,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4736 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 Z1542 126),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u111 (R (R Z2452 u79 79) u107 107) 111),(R Z6550 u28 28),(R u111 (R (R Z2452 u79 79) u107 107) 111),(R u111 (R (R Z2452 u79 79) u107 107) 111)⟩,⟨Z3505,Z7211,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,Z7508,(R u65 Z32 65)⟩,⟨Z871,(R (R (R Z4943 u26 26) u90 90) u107 107),Z871,Z871⟩,⟨Z1790,Z5625,Z1790,Z1790⟩,⟨Z2761,(R Z6808 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z290,(R Z4026 u76 76),Z7713,Z290⟩,⟨(R Z1101 u30 30),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z2043 38),(R Z5801 u107 107),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6918,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4306 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1361,Z5275,Z1361,Z1361⟩,⟨Z2280,Z6115,Z2280,Z2280⟩,⟨Z3355,Z7084,Z3355,Z3355⟩⟩,⟨⟨Z681,(R (R (R Z4768 u26 26) u76 76) u90 90),Z681,Z681⟩,⟨(R u93 Z1592 93),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2493,Z6713,Z2493,Z2493⟩,⟨Z3546,(R Z7249 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,Z7541,(R u65 Z64 65)⟩,⟨Z924,Z4986,Z924,Z924⟩,⟨Z1836,(R (R Z5672 u100 100) u107 107),Z1836,Z1836⟩,⟨Z2843,(R Z6840 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),Z4118,(R Z7750 u28 28),(R u71 Z322 71)⟩,⟨(R Z1128 u118 118),(R Z5125 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),Z5833,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z6941,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z503,(R (R Z4478 u100 100) u107 107),Z503,Z503⟩,⟨Z1385,Z5303,Z1385,Z1385⟩,⟨(R u111 Z2325 111),(R Z6254 u28 28),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3415,Z7124,Z3415,Z3415⟩⟩,⟨⟨Z702,(R (R (R Z4798 u26 26) u76 76) u90 90),Z702,Z702⟩,⟨Z1644,(R (R Z5408 u26 26) u90 90),Z1644,Z1644⟩,⟨Z2556,Z6733,Z2556,Z2556⟩,⟨Z3618,Z7294,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R Z7596 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,Z5017,Z971,Z971⟩,⟨(R u38 Z1929 38),(R Z5694 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2866,Z6865,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z344 7),(R Z4176 u84 84),Z7802,(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5170 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2185,Z5957,Z2185,Z2185⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6993 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z559,Z4627,Z559,Z559⟩,⟨(R u93 Z1475 93),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u62 Z2367 62),Z6430,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3449,Z7166,Z3449,Z3449⟩⟩,⟨⟨Z777,(R Z4863 u76 76),Z777,Z777⟩,⟨(R u65 Z1695 65),(R Z5473 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,Z6753,Z2633,Z2633⟩,⟨Z3675,(R Z7401 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,Z7463,(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z4920 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u100 100),(R Z5591 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6789,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3974 u76 76),(R Z7688 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,Z5056,Z1072,Z1072⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5777,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z2952 121),Z6897,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4284 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5246,Z1235,Z1235⟩,⟨Z2252,Z6051,Z2252,Z2252⟩,⟨Z3318,Z7061,Z3318,Z3318⟩⟩,⟨⟨Z654,(R Z4743 u76 76),Z654,Z654⟩,⟨Z1563,(R (R Z5375 u26 26) u90 90),Z1563,Z1563⟩,⟨(R (R Z2475 u47 47) u64 64),Z6598,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3512,Z7220,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,Z7517,(R u1 Z36 1)⟩,⟨(R Z888 u26 26),(R (R Z4947 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5636,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6814,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4050 u84 84),Z7729,(R Z297 u102 102)⟩,⟨Z1105,(R (R (R Z5080 u26 26) u84 84) u90 90),Z1105,Z1105⟩,⟨(R u120 Z2076 120),(R Z5806 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3019 57),Z6924,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z484,(R (R Z4311 u26 26) u90 90),Z484,Z484⟩,⟨Z1368,(R Z5283 u107 107),Z1368,Z1368⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6151,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3373,Z7090,Z3373,Z3373⟩⟩,⟨⟨Z686,(R Z4783 u76 76),Z686,Z686⟩,⟨Z1606,(R (R Z5393 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2507,Z6717,Z2507,Z2507⟩,⟨Z3572,Z7258,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,Z7557,(R u65 Z68 65)⟩,⟨Z938,(R (R Z4993 u100 100) u107 107),Z938,Z938⟩,⟨(R Z1844 u52 52),(R (R Z5676 u100 100) u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2851,(R Z6844 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7758 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z5130 u84 84) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2157,Z5842,Z2157,Z2157⟩,⟨(R Z3069 u107 107),Z6955,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z518,(R Z4486 u100 100),Z518,Z518⟩,⟨Z1389,Z5312,Z1389,Z1389⟩,⟨(R u111 Z2336 111),Z6335,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3425,(R Z7132 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),(R Z4836 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1655 u128 128),(R (R Z5414 u26 26) u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2584 u52 52),(R Z6738 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3644,Z7302,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z158,Z3877,Z7607,Z158⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5022 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1939 38),(R Z5701 u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6874,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4226,Z7818,(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R Z5192 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,(R Z5990 u28 28),Z2198,Z2198⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6997 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),Z4658,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u93 Z1485 93),(R (R Z5345 u26 26) u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2384 126),Z6462,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3456,Z7188,Z3456,Z3456⟩⟩,⟨⟨Z798,(R (R Z4874 u76 76) u107 107),Z798,Z798⟩,⟨(R u65 Z1703 65),(R Z5479 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2638 u52 52),Z6759,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3696,(R Z7413 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7479,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4930,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1767,(R Z5596 u100 100),Z1767,Z1767⟩,⟨Z2731,Z6795,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7692 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5063 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z5785,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6905,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4288 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5252 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2256,Z6070,Z2256,Z2256⟩,⟨Z3328,Z7069,Z3328,Z3328⟩⟩,⟨⟨Z667,(R Z4749 u76 76),Z667,Z667⟩,⟨(R Z1579 u29 29),(R (R Z5380 u26 26) u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2480 u64 64),Z6615,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3521,Z7227,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,(R Z7524 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4953,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1820,Z5652,Z1820,Z1820⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6822,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4074 u100 100),(R Z7737 u28 28),(R u7 Z310 7)⟩,⟨Z1113,(R (R (R Z5084 u26 26) u84 84) u90 90),Z1113,Z1113⟩,⟨(R u57 Z2089 57),(R Z5816 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z6928,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4347,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1373,Z5290,Z1373,Z1373⟩,⟨Z2304,Z6190,Z2304,Z2304⟩,⟨Z3382,Z7099,Z3382,Z3382⟩⟩,⟨⟨Z691,(R (R (R Z4789 u26 26) u76 76) u90 90),Z691,Z691⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5398 u26 26) u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6723,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z7267,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z7581,Z88⟩,⟨Z954,(R Z4997 u100 100),Z954,Z954⟩,⟨Z1911,(R Z5681 u100 100),Z1911,Z1911⟩,⟨(R u120 Z2855 120),Z6852,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4138 u84 84),Z7772,(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R Z5136 u84 84) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,Z5858,Z2164,Z2164⟩,⟨(R (R Z3094 u28 28) u64 64),Z6967,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4570,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1393,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1393,Z1393⟩,⟨(R u62 Z2351 62),Z6382,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3434,Z7145,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4843 u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5446 u100 100),Z1659,Z1659⟩,⟨(R u116 Z2590 116),Z6742,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3651,Z7349,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z162,Z3881,Z7623,Z162⟩,⟨Z1023,Z5032,Z1023,Z1023⟩,⟨(R u38 Z1948 38),(R Z5754 u107 107),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z2936 57),Z6885,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4254 u26 26) u90 90),Z7829,(R u71 Z368 71)⟩,⟨Z1203,(R (R Z5198 u26 26) u90 90),Z1203,Z1203⟩,⟨(R Z2212 u47 47),Z6003,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7018,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z603,Z4668,Z603,Z603⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5350 u26 26) u90 90),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2396 u102 102),Z6506,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3471,Z7197,Z3471,Z3471⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4884 u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u38 Z1713 38),Z5486,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u116 Z2644 116),(R Z6769 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3712,Z7427,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42063 ok42063)
