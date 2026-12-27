import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s35416 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 7969660049559096819724) (lf 90117)) (node (lf 10846928735012479320070) (lf 139646432870424) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125765) (lf 9150638997438796218412) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958095) (lf 81372115501076) (lf 1958095) (lf 1958095))) (node (node (lf 110510650499205) (lf 1106006) (lf 972858889278717972) (lf 110510650499205)) (node (lf 1417361) (lf 125355869110316) (lf 1417361) (lf 1417361)) (node (lf 14295916691) (lf 8265042165009354391606) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521933496) (lf 138003608797220) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403094675) (lf 9328836660) (lf 1044923081460154400) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 17046683734) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388194831515674) (lf 8634031099575349706824) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227925) (lf 1103512763877933126) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 1144030862041055243) (lf 1044942872669454404) (lf 4228112411)) (node (lf 6644392003) (lf 1026930672914726952) (lf 6644392003) (lf 6644392003)) (node (lf 16040927431) (lf 1103464381204840456) (lf 16040927431) (lf 16040927431)) (node (lf 3547567) (lf 8560009900915381501960) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138823) (lf 3506559) (lf 5682272796012252938260) (lf 1138823)) (node (lf 102816082665643) (lf 1008916274136809496) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979639883) (lf 1008911876090232884) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007667) (lf 1130514567211335702) (lf 1007667) (lf 1007667))) (node (node (lf 1155085) (lf 9060122664) (lf 8781370837496880168982) (lf 1155085)) (node (lf 1387172460461703188) (lf 102266795671606) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 121510599237829) (lf 1026920777310224438) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056413) (lf 1130534359494672422) (lf 2056413) (lf 2056413))) (node (node (lf 116558232961156) (lf 100064618561590) (lf 891802891542118436) (lf 116558232961156)) (node (lf 69823216705583) (lf 94561490010152) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 1053958868151484500) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 5460866824533992112136) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976808763408) (lf 1117015862219309152) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14295802051) (lf 139646433181736) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365787725990) (lf 1130512367248523272) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3342673) (lf 828755799051681800) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 105562176487448) (lf 7305631310497920057364) (lf 1409392645)) (node (lf 11068532857727317475340) (lf 136347495612440) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14765605004) (lf 1053958868151468084) (lf 14765605004) (lf 14765605004)) (node (lf 1859795) (lf 1130522264061280282) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 125353386082344) (lf 999907978994302998) (lf 1302673)) (node (lf 135802102669479) (lf 125356808634426) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603545) (lf 8633977048683239768122) (lf 48934106603545) (lf 48934106603545)) (node (lf 1148555359906676926) (lf 138001998348358) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 819742003734659206) (lf 102263910252602) (lf 972868784883367974) (lf 819742003734659206)) (node (lf 140200551866551) (lf 116553870114856) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876195) (lf 1117015860944044118) (lf 1876195) (lf 1876195)) (node (lf 3391789) (lf 7231790284410349322248) (lf 3391789) (lf 3391789))) (node (node (lf 3422871587) (lf 12214255640) (lf 3422871587) (lf 3422871587)) (node (lf 47834058006599) (lf 1116987273641361452) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241481) (lf 1130488178260787212) (lf 15638241481) (lf 15638241481)) (node (lf 3539291) (lf 7305793433487435923464) (lf 3539291) (lf 3539291)))) (node (node (node (lf 188423) (lf 11543085067) (lf 8560036929110215540756) (lf 188423)) (node (lf 4228243495) (lf 704552) (lf 4228243495) (lf 4228243495)) (node (lf 1071978770998051014) (lf 1144042956669141044) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523800631) (lf 138003608764448) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 1026915279751708683) (lf 7305658338692754096160) (lf 5435957261)) (node (lf 16644513974) (lf 125357748158536) (lf 16644513974) (lf 16644513974)) (node (lf 66526426767385) (lf 8412670166292385923136) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260681) (lf 1130522266477199422) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421438472) (lf 1008911878707740736) (lf 122059079745606) (lf 10330573015638421438472)) (node (lf 12953575613) (lf 864793387331960872) (lf 12953575613) (lf 12953575613)) (node (lf 57731139018789) (lf 8634103170363527299168) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 7969669054559328321544) (lf 3440955) (lf 3440955))) (node (node (lf 55528894308389) (lf 125351036780568) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874311) (lf 8633977040986658373676) (lf 57729796874311) (lf 57729796874311)) (node (lf 1126030764498567338) (lf 134705073717260) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3441003) (lf 8560262102494514708488) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 675616915288408076) (lf 155659)) (node (lf 57727112241189) (lf 1053942375476805656) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 100061329932340) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114718443) (lf 1130531059751780372) (lf 17114718443) (lf 17114718443))) (node (node (lf 109960357789828) (lf 1138778) (lf 999917874464882708) (lf 109960357789828)) (node (lf 3691421747) (lf 12214255668) (lf 3691421747) (lf 3691421747)) (node (lf 51132995625029) (lf 954863182332723254) (lf 51132995625029) (lf 51132995625029)) (node (lf 1040507) (lf 1103512761596231716) (lf 1040507) (lf 1040507))) (node (node (lf 12013723795) (lf 125353386082356) (lf 747687703466000420) (lf 12013723795)) (node (lf 12953559227) (lf 16643981402) (lf 12953559227) (lf 12953559227)) (node (lf 6510321749) (lf 1026930672914841672) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 1130531063375659082) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 136348770959446) (lf 122059078893638) (lf 12819112095)) (node (lf 15235326147) (lf 116554273030184) (lf 15235326147) (lf 15235326147)) (node (lf 15637995687) (lf 1130491476527284232) (lf 15637995687) (lf 15637995687)) (node (lf 3227975) (lf 7231862342004387381256) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 102263909990407) (lf 828744804740546580) (lf 1204363)) (node (lf 129205167055019) (lf 1144024264971190296) (lf 129205167055019) (lf 129205167055019)) (node (lf 12175328519692063694858) (lf 1144019866924613684) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 111830139851395718072385586) (lf 1130531059885998102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731940485) (lf 102258474024971) (lf 8560027923010472411158) (lf 9731940485)) (node (lf 30239992635415) (lf 12214517814) (lf 30239992635415) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 8634103147273783115830) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1810621) (lf 1130511270018580522) (lf 1810621) (lf 1810621))) (node (node (lf 47830433718291) (lf 1116992772475125814) (lf 122056797192228) (lf 47830433718291)) (node (lf 96111964126363120197550110) (lf 954857684640038952) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401054597152) (lf 1053958868151517268) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260711) (lf 7010393326728413020168) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454609) (lf 1117018060974129252) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369576645) (lf 1144037459110920232) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738601) (lf 1103500665089097736) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473749) (lf 882806691161735176) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9463472261) (lf 9060401176) (lf 8560009907512451268628) (lf 9463472261)) (node (lf 11611234445) (lf 1053965465221333016) (lf 11611234445) (lf 11611234445)) (node (lf 5436465227) (lf 136347495612468) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 1103472079396962336) (lf 991349) (lf 991349))) (node (node (lf 1433739) (lf 139646432772107) (lf 1044917583902015510) (lf 1433739)) (node (lf 105015642742935) (lf 109964048269376) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 1026922976333447226) (lf 66526426882121) (lf 66526426882121)) (node (lf 3252619) (lf 134704671424600) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 1026922976333217803) (lf 1044957170481561638) (lf 819742003734659206)) (node (lf 140200551833759) (lf 136347495333928) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925347) (lf 1144042956669141078) (lf 1925347) (lf 1925347)) (node (lf 3375413) (lf 7969660047360073564168) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 14227767320) (lf 12013838499) (lf 12013838499)) (node (lf 12027664488512367419398) (lf 8412535047308448284716) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 61030076604459) (lf 1130493675819008012) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 8560172030501967134728) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1237127) (lf 12214919222) (lf 101165002522644) (lf 1237127)) (node (lf 1433767) (lf 15704342568) (lf 1433767) (lf 1433767)) (node (lf 1513262256791076880) (lf 837769592289312822) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130743) (lf 1130494776941264932) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 100059182432267) (lf 972878685319921696) (lf 9731940489)) (node (lf 34638576050203) (lf 14227783764) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930377) (lf 1026926274868330560) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 1130534361105285182) (lf 3195149) (lf 3195149))) (node (node (lf 10404224882845061103626) (lf 109960223178824) (lf 14899675216) (lf 10404224882845061103626)) (node (lf 12953559225) (lf 1053944574500093992) (lf 12953559225) (lf 12953559225)) (node (lf 107598678076771388835266596) (lf 9371999954911015813216) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162431) (lf 7305604282303086018568) (lf 3162431) (lf 3162431))) (node (node (lf 94569074278532) (lf 94563771711512) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259986953) (lf 9150539918246993887276) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 1130488178797658132) (lf 7315693613) (lf 7315693613)) (node (lf 3309935) (lf 5534689831825006821388) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548883) (lf 3441021) (lf 7305631306099873546252) (lf 548883)) (node (lf 1333122667058085896) (lf 1144016568389681176) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 128106595131529) (lf 1116992771199516724) (lf 128106595131529) (lf 128106595131529)) (node (lf 1958121) (lf 1130493676490096662) (lf 1958121) (lf 1958121))) (node (node (lf 106507) (lf 15301640203) (lf 6125039690877872898070) (lf 106507)) (node (lf 12550856883) (lf 14227767348) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632900) (lf 9150539923744552026166) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089211) (lf 138001058676774) (lf 2089211) (lf 2089211))) (node (node (lf 7748434236364146507923) (lf 139647037456436) (lf 891813892295540772) (lf 7748434236364146507923)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 8412724213885960978504) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490073) (lf 16846143568) (lf 3490073) (lf 3490073))) (node (node (lf 14966579355) (lf 128649974726667) (lf 122060286918736) (lf 14966579355)) (node (lf 14161633475) (lf 1117009263874179112) (lf 14161633475) (lf 14161633475)) (node (lf 16577847495) (lf 1103475376321282056) (lf 16577847495) (lf 16577847495)) (node (lf 3457353) (lf 8560027915313891016712) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597587) (lf 196619) (lf 7969669061156398088212) (lf 1597587)) (node (lf 8633913991695816810634) (lf 1026937269984591896) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15772246211) (lf 1008916274136809524) (lf 15772246211) (lf 15772246211)) (node (lf 2007219) (lf 1130494776270176282) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 109960223064104) (lf 999890386807996438) (lf 385041)) (node (lf 11437512784544503578646) (lf 128655075131446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 47834326425623) (lf 9372062982216054931510) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544902529086) (lf 134701583564842) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 47830836371475) (lf 864793392365174842) (lf 1071978768111616036) (lf 47830836371475)) (node (lf 106115691405487) (lf 1026915279751708712) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025179297) (lf 9371954912317672259668) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408169) (lf 5534689829625983565832) (lf 3408169) (lf 3408169))) (node (node (lf 1008911880453079184) (lf 1144039659006836836) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907571875973) (lf 1144050653250650152) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621353596925313064) (lf 1130531058946473992) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3408215) (lf 972878683709308936) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000375941) (lf 125351036649483) (lf 7305649324896429572116) (lf 10000375941)) (node (lf 11611185293) (lf 1144042956669141016) (lf 11611185293) (lf 11611185293)) (node (lf 7449731147) (lf 136347495645236) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 134702523744288) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 819749693805658123) (lf 999887088541499418) (lf 1695879)) (node (lf 9076653869361651925142) (lf 125357211287616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 8634085135074296856634) (lf 66526963769429) (lf 66526963769429)) (node (lf 3416479) (lf 134705745166440) (lf 3416479) (lf 3416479))) (node (node (lf 18143619768329) (lf 1116994971229945914) (lf 972881985465417790) (lf 18143619768329)) (node (lf 9371810785588751483038) (lf 900819985864507432) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772442787) (lf 1117015860944044122) (lf 15772442787) (lf 15772442787)) (node (lf 3506485) (lf 5903633718300100444168) (lf 3506485) (lf 3506485))) (node (node (lf 15235080355) (lf 15301640216) (lf 15235080355) (lf 15235080355)) (node (lf 13893165251) (lf 7379535393577343860780) (lf 13893165251) (lf 13893165251)) (node (lf 109412288167125515646877738) (lf 1130496974353940492) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424613) (lf 8560181037701221892104) (lf 3424613) (lf 3424613)))) (node (node (node (lf 22541129293829) (lf 12483387450) (lf 8560145015501272629268) (lf 22541129293829)) (node (lf 12819226795) (lf 100067101294636) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 9371783759039157452854) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 1130507971080994852) (lf 2039929) (lf 2039929))) (node (node (lf 1187977) (lf 105562444922932) (lf 8560145022098342395936) (lf 1187977)) (node (lf 11585104749883086422042) (lf 128657088397396) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136354006204616) (lf 1144019866924826688) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326221) (lf 1103509465208782916) (lf 3326221) (lf 3326221))) (node (node (lf 102265185853578) (lf 1144024265575612488) (lf 1071975470918910040) (lf 102265185853578)) (node (lf 869299194305118368) (lf 105558888153128) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1099005867797004452) (lf 137999045009434) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3326271) (lf 6125039683181291503624) (lf 3326271) (lf 3326271))) (node (node (lf 1026915284114751620) (lf 1116987273641295896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 1008900880974168108) (lf 57730333745221) (lf 57730333745221)) (node (lf 1648378493627121710) (lf 1130493676355878932) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 3391859) (lf 6124985642184786214924) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 828755799320117260) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 1053947873035026456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044945627757707400) (lf 102260621656116) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 974931) (lf 138001058545686) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 16643981323) (lf 720658409120333846) (lf 1155211)) (node (lf 12550824083) (lf 15301640244) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400518164) (lf 1053942375477067830) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007709) (lf 137999850012710) (lf 1007709) (lf 1007709))) (node (node (lf 46732801122309) (lf 864791193073483830) (lf 999903581887250468) (lf 46732801122309)) (node (lf 35738356211759) (lf 139653278580836) (lf 35738356211759) (lf 35738356211759)) (node (lf 139653010940062) (lf 9371972920119112007752) (lf 139653010940062) (lf 139653010940062)) (node (lf 3293467) (lf 1130531064315183192) (lf 3293467) (lf 3293467))) (node (node (lf 8191210140627843104918) (lf 1026943869403299936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940559313576148996) (lf 136347495612456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365787955398) (lf 1103486371437723656) (lf 1108016365787955398) (lf 1108016365787955398)) (node (lf 3342667) (lf 747672310303211528) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 9060122648) (lf 6051252713483388846100) (lf 872488965)) (node (lf 24741897609229) (lf 6040502296) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832722061) (lf 116554004594740) (lf 14832722061) (lf 14832722061)) (node (lf 2023603) (lf 1130511268944838682) (lf 2023603) (lf 2023603))) (node (node (lf 647215) (lf 9060401192) (lf 972878684648833046) (lf 647215)) (node (lf 101717107957911) (lf 109963645616186) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 7822320309438543102010) (lf 1777753) (lf 1777753)) (node (lf 140203773386943) (lf 1130534359763107882) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517438318590189256710) (lf 954865384912748602) (lf 122058140074022) (lf 84023517438318590189256710)) (node (lf 140200686117047) (lf 100059182432296) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709958062240) (lf 9371999948313946046548) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195179) (lf 6124985639985762959368) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 1144050654123114616) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 954857684640104492) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040041) (lf 1103463281961631756) (lf 2040041) (lf 2040041)) (node (lf 3391835) (lf 7305766411889671651336) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 327687) (lf 7305658332095684329492) (lf 13221666949)) (node (lf 1433647) (lf 12482723880) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1053967664244621364) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 1103490771094913056) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574581133446) (lf 954857684640038923) (lf 7305649331493499338784) (lf 7600842271574581133446)) (node (lf 136902151184567) (lf 116561655005256) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865689) (lf 7822320312737077985344) (lf 66526426865689) (lf 66526426865689)) (node (lf 3383707) (lf 1130511271360757822) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233365) (lf 1144016569262653498) (lf 122058945527876) (lf 48930482233365)) (node (lf 21475369022) (lf 1026920777309929512) (lf 21475369022) (lf 21475369022)) (node (lf 59930162520101) (lf 1144039658134208602) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424567) (lf 7010438362724686807048) (lf 3424567) (lf 3424567))) (node (node (lf 29139809902627) (lf 94560953106456) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166964805) (lf 9150449846254446313516) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 1103490769752735756) (lf 131407411765419) (lf 131407411765419)) (node (lf 3309929) (lf 972852292208951304) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79790579942186610048679940) (lf 13422911560) (lf 891794095449096212) (lf 79790579942186610048679940)) (node (lf 16040583343) (lf 116559775957036) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 9150449851752004452406) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988130267224) (lf 1130514568150859812) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1812111379) (lf 116553870114827) (lf 891800692518862880) (lf 1812111379)) (node (lf 105015911276715) (lf 15033172054) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696388745191374922) (lf 9372062987713613070400) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3260687) (lf 1103500669249847366) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 1008922873824018516) (lf 999907982081310788) (lf 2214846491)) (node (lf 5570601027) (lf 1144019866924613672) (lf 5570601027) (lf 5570601027)) (node (lf 16040927459) (lf 1130480481410842632) (lf 16040927459) (lf 16040927459)) (node (lf 3440961) (lf 7305631303900850290696) (lf 3440961) (lf 3440961))) (node (node (lf 88858040197222780681601030) (lf 123151745187864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 8412724198492798189612) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718443) (lf 1130507970007253012) (lf 17114718443) (lf 17114718443)) (node (lf 3375481) (lf 7231790286609372577804) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 999880490532110348) (lf 155653)) (node (lf 12282290339) (lf 954863182198259736) (lf 12282290339) (lf 12282290339)) (node (lf 128106595147973) (lf 9371999926323713490988) (lf 128106595147973) (lf 128106595147973)) (node (lf 1958063) (lf 137998642053140) (lf 1958063) (lf 1958063))) (node (node (lf 79174032212100) (lf 704523) (lf 122055723450388) (lf 79174032212100)) (node (lf 1581201) (lf 128654404042796) (lf 1581201) (lf 1581201)) (node (lf 116562394103954) (lf 8412616117599299239990) (lf 116562394103954) (lf 116562394103954)) (node (lf 1121531563521802424) (lf 1103509463061299236) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013707411) (lf 9060433972) (lf 999917875270189088) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 15033172058) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 9150539933640156676168) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 1130534361642156102) (lf 3277077) (lf 3277077))) (node (node (lf 4228112407) (lf 123154362794070) (lf 999917877686108228) (lf 4228112407)) (node (lf 13356277955) (lf 1117002666804314152) (lf 13356277955) (lf 13356277955)) (node (lf 16040927399) (lf 1130485978969063432) (lf 16040927399) (lf 16040927399)) (node (lf 3195205) (lf 6272631650169745866760) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204359) (lf 3539327) (lf 5903633724897170210836) (lf 1204359)) (node (lf 102815948431523) (lf 1026930672914726936) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979607107) (lf 1026926274868150324) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 137998776270870) (lf 811091) (lf 811091))) (node (node (lf 9887652990688889487364) (lf 100064618266664) (lf 6125057705276382412822) (lf 9887652990688889487364)) (node (lf 11363716796102272647188) (lf 105565330604086) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311307415701) (lf 1053942375477100598) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056381) (lf 134702523826218) (lf 2056381) (lf 2056381))) (node (node (lf 116558232961156) (lf 1008906381149601846) (lf 8560181053094384680996) (lf 116558232961156)) (node (lf 69823216705567) (lf 819749693805658152) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332287299617) (lf 1117009263874195540) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 5903588682303826657288) (lf 3162407) (lf 3162407))) (node (node (lf 10625756950164884619280) (lf 1144037459715145824) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369543875) (lf 1026943867054456872) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365385072806) (lf 1130514566271811592) (lf 1108016365385072806) (lf 1108016365385072806)) (node (lf 3375445) (lf 7010528434717234380808) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 109960223064088) (lf 720657309608706068) (lf 2483134469)) (node (lf 1351139264859242508) (lf 139646433148952) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 120959836651660) (lf 1117009263874179124) (lf 120959836651660) (lf 120959836651660)) (node (lf 1859763) (lf 138003608715290) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 136348502523944) (lf 8560181045397803286550) (lf 1433745)) (node (lf 135802102669463) (lf 128655343566906) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 9371846811632964010042) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 138002266783818) (lf 3162371) (lf 3162371))) (node (node (lf 86871553228934) (lf 1008908580172857402) (lf 122056931409958) (lf 86871553228934)) (node (lf 140200551866543) (lf 6040223784) (lf 140200551866543) (lf 140200551866543)) (node (lf 15772459235) (lf 1144037459110920278) (lf 15772459235) (lf 15772459235)) (node (lf 3440941) (lf 7305577260705321746440) (lf 3440941) (lf 3440941))) (node (node (lf 6644097059) (lf 12482723864) (lf 6644097059) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 1144008871808237612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016073) (lf 1103469879031496716) (lf 16712016073) (lf 16712016073)) (node (lf 3318163) (lf 882780299124572168) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 1105972) (lf 7453250299084138692628) (lf 319495)) (node (lf 7449468967) (lf 737320) (lf 7449468967) (lf 7449468967)) (node (lf 53331750363153) (lf 1144050653250650164) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986667575) (lf 1103509462792863776) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731785) (lf 1053936877918584843) (lf 747685504442744864) (lf 2214731785)) (node (lf 136352328261814) (lf 128656283091016) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622493385) (lf 8634031095177303195712) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 138003609010238) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1026926277485690944) (lf 1044943977549987910) (lf 1269787)) (node (lf 12953575609) (lf 954865381221548072) (lf 12953575609) (lf 12953575609)) (node (lf 107598678076773038304280644) (lf 9150612004428334268512) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 999881589775319048) (lf 3473723) (lf 3473723))) (node (node (lf 55528894341157) (lf 94561490010136) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 954857684774584364) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126029114627145898) (lf 138003608600588) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3457387) (lf 8781623031379431981064) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3375485) (lf 6272586616372495335436) (lf 286731)) (node (lf 57727112241161) (lf 1116992771199516696) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 100061598367796) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943823) (lf 1130534358286712852) (lf 16040943823) (lf 16040943823))) (node (node (lf 109960827576454) (lf 15033491552) (lf 8560262109091584475156) (lf 109960827576454)) (node (lf 3959857203) (lf 12482723892) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 8265096208204882935862) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 1130534359360454692) (lf 1007723) (lf 1007723))) (node (node (lf 14161207443) (lf 125351036878859) (lf 999890387747520548) (lf 14161207443)) (node (lf 12685107373) (lf 17046683738) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 1117002666804428872) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 1130534361910591562) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 139647037456470) (lf 1044943972181082182) (lf 14966595743)) (node (lf 13624729795) (lf 1008922871206674472) (lf 13624729795) (lf 13624729795)) (node (lf 16040878279) (lf 1103472077786349576) (lf 16040878279) (lf 16040878279)) (node (lf 3260743) (lf 7305649318299359805448) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 116557292929035) (lf 7010438369321756573716) (lf 1335435)) (node (lf 129205167022243) (lf 116554004594712) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291233317385788735498) (lf 954873077803057204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 1130534358420930582) (lf 2023669) (lf 2023669))) (node (node (lf 11611021453) (lf 102263909990440) (lf 8781388851895389683734) (lf 11611021453)) (node (lf 34638307581975) (lf 12214550582) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 9371972910223507357750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 137455329837244) (lf 1103490771766001706) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 30238650343447) (lf 1144014369970962486) (lf 1044925280483409956) (lf 30238650343447)) (node (lf 96114251527134608856825886) (lf 94563771711528) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12986944727638820388896) (lf 1117009263874228308) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309863) (lf 7969624018563054534664) (lf 3309863) (lf 3309863))) (node (node (lf 105563922088080) (lf 1117018061242564708) (lf 105563922088080) (lf 105563922088080)) (node (lf 13490495621) (lf 1117018059967332392) (lf 13490495621) (lf 13490495621)) (node (lf 57731139051561) (lf 1130522262853320712) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490133) (lf 891813890416492552) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000343173) (lf 9060433944) (lf 6125057704176870785044) (lf 10000343173)) (node (lf 103915460059301) (lf 1144037459110920216) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465223) (lf 123151745499188) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 1130493677161185312) (lf 958565) (lf 958565))) (node (node (lf 1695883) (lf 139647305891880) (lf 999917874599100438) (lf 1695883)) (node (lf 135802505322647) (lf 116561118134336) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106505241) (lf 1026922976333479994) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260675) (lf 138003206307928) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 1026922978950807610) (lf 101166478917674) (lf 18143619768341)) (node (lf 7084410014100092207262) (lf 139646432870440) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859779) (lf 1144050653250650198) (lf 1859779) (lf 1859779)) (node (lf 3391797) (lf 999880490263674888) (lf 3391797) (lf 3391797))) (node (node (lf 15235063971) (lf 704536) (lf 15235063971) (lf 15235063971)) (node (lf 12027664488512300269574) (lf 8633895976193365557292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 109412288176133265261609034) (lf 1103473177566429196) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3514795) (lf 891787498379329544) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 12214255627) (lf 972878684514615316) (lf 1368199)) (node (lf 1564847) (lf 16643981352) (lf 1564847) (lf 1564847)) (node (lf 12396644407632502259728) (lf 8412553067204515938358) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2089207) (lf 1130496975964553252) (lf 2089207) (lf 2089207))) (node (node (lf 10805715085) (lf 102258474123275) (lf 122058140024864) (lf 10805715085)) (node (lf 11585104751532957909034) (lf 14227816532) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1117015867454554312) (lf 1116998268757917760) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244301) (lf 134703328395332) (lf 3244301) (lf 3244301))) (node (node (lf 10404368998033136959498) (lf 1008916276754251848) (lf 127555697705040) (lf 10404368998033136959498)) (node (lf 106115557171361) (lf 1116994970222805032) (lf 106115557171361) (lf 106115557171361)) (node (lf 107598678076773038304034852) (lf 9150639028225121796196) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3244351) (lf 7969687068957837836296) (lf 3244351) (lf 3244351))) (node (node (lf 125355869642914) (lf 1008900880973791256) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852101) (lf 9371900847131911159852) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 1130491477332590612) (lf 1957999) (lf 1957999)) (node (lf 3342703) (lf 5682263784414951669772) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548899) (lf 3473789) (lf 720652911562194956) (lf 548899)) (node (lf 1333122667058069512) (lf 954868679756480536) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 128107668906121) (lf 1144014369366392884) (lf 128107668906121) (lf 128107668906121)) (node (lf 1949928) (lf 1130494776001740822) (lf 1949928) (lf 1949928))) (node (node (lf 221195) (lf 15301959780) (lf 828750302432985110) (lf 221195)) (node (lf 12282388643) (lf 704564) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632852) (lf 9371900852629469298742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056427) (lf 1130507971215212582) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 139646432870411) (lf 101166076264484) (lf 1220629)) (node (lf 35738356244535) (lf 139653010145376) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862815) (lf 9150593976835685220424) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522841) (lf 134705744511056) (lf 3522841) (lf 3522841))) (node (node (lf 12819095703) (lf 136348770959450) (lf 1044953867785797712) (lf 12819095703)) (node (lf 15235375299) (lf 1144030862041055272) (lf 15235375299) (lf 15235375299)) (node (lf 16577847463) (lf 1130496974085505032) (lf 16577847463) (lf 16577847463)) (node (lf 3490121) (lf 828753600028393480) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597603) (lf 1138712) (lf 999881590580625428) (lf 1597603)) (node (lf 8633913990596238000266) (lf 1053958868151468056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1053955576127045770) (lf 1026930672914726964) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2056439) (lf 1130496975293464602) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 116553870016519) (lf 8560036930209727168534) (lf 647185)) (node (lf 11437512780695877238806) (lf 136351656640566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65426780905495) (lf 864793389076840506) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884832141374) (lf 138000118448170) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 47832446984211) (lf 900822189115768890) (lf 855785095410728998) (lf 47832446984211)) (node (lf 106115691405471) (lf 1053936877918584872) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709890961569) (lf 8634103163766457532500) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457321) (lf 5682263782215928414216) (lf 3457321) (lf 3457321))) (node (node (lf 1008911880453079184) (lf 1117021359777448042) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369674949) (lf 819749693805723692) (lf 15369674949) (lf 15369674949)) (node (lf 1908965) (lf 1103512759717183496) (lf 1908965) (lf 1908965)) (node (lf 3424599) (lf 122058139828232) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 128649974185995) (lf 738671708118220820) (lf 11074117765)) (node (lf 12684992653) (lf 11543085096) (lf 12684992653) (lf 12684992653)) (node (lf 7449731143) (lf 1026943867054456884) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 138001058627616) (lf 2007269) (lf 2007269))) (node (node (lf 1433759) (lf 837764092583575559) (lf 7453223280784909303834) (lf 1433759)) (node (lf 9076626847213796245654) (lf 128655746220096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 9371972912422530613306) (lf 53332287332377) (lf 53332287332377)) (node (lf 3449251) (lf 138004280049768) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 1116994971498381370) (lf 1044939579503476798) (lf 48930482233367)) (node (lf 9371810785588483047582) (lf 954863182198259752) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876069) (lf 1144037459110920282) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 6051207670890045292552) (lf 3522869) (lf 3522869))) (node (node (lf 15235113123) (lf 15704342552) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 837764094731173932) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176132714901618730) (lf 134702523580428) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3457381) (lf 7969903241739952013320) (lf 3457381) (lf 3457381)))) (node (node (node (lf 22541666230281) (lf 12886007872) (lf 7305793440084505690132) (lf 22541666230281)) (node (lf 16040452267) (lf 102266124582956) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 864791190053584950) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164312) (lf 1103489671851704356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1319057) (lf 109960223064116) (lf 7305793446681575456800) (lf 1319057)) (node (lf 105016045559979) (lf 136353669906516) (lf 105016045559979) (lf 105016045559979)) (node (lf 136354476007624) (lf 8634085138372831739968) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162383) (lf 1130514570432561222) (lf 3162383) (lf 3162383))) (node (node (lf 102264984453258) (lf 1144024264971190283) (lf 1044957172092174398) (lf 102264984453258)) (node (lf 1597507) (lf 105559156588584) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 138001460928574) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 828750301493461000) (lf 3350935) (lf 3350935))) (node (node (lf 125355869642884) (lf 109955995041816) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 1026915279752085548) (lf 48933166948361) (lf 48933166948361)) (node (lf 1648386740299874350) (lf 1130496974890811412) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3424627) (lf 6272559594774731063308) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 101164465651724) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1116998268757737496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044953874296258696) (lf 1026922976333217844) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 974899) (lf 1130507970141470742) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 16644137080) (lf 7969714098252183502870) (lf 1269899)) (node (lf 837769598262853778) (lf 15704342580) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307530437) (lf 1116992771199778870) (lf 119311307530437) (lf 119311307530437)) (node (lf 958573) (lf 138003608813606) (lf 958573) (lf 958573))) (node (node (lf 10182981044251920580612) (lf 900819990092513334) (lf 7305793448880598712356) (lf 10182981044251920580612)) (node (lf 35738356211743) (lf 136355146301546) (lf 35738356211743) (lf 35738356211743)) (node (lf 1144037465621381278) (lf 116554273046612) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178785) (lf 134705745477736) (lf 3178785) (lf 3178785))) (node (node (lf 1318945) (lf 1053965467167572064) (lf 1318945) (lf 1318945)) (node (lf 13490495683) (lf 139646433148968) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365787955366) (lf 1130507969201946632) (lf 1108016365787955366) (lf 1108016365787955366)) (node (lf 3178833) (lf 7969741112153366380552) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 100064618266648) (lf 6125039689778361270292) (lf 1409359877)) (node (lf 59926403915789) (lf 123151745466392) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832672909) (lf 116554273030196) (lf 14832672909) (lf 14832672909)) (node (lf 2056419) (lf 1130512368456482842) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044590002182) (lf 5771689995) (lf 122058139942934) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 116560715481146) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 900822185827434554) (lf 53332287348821) (lf 53332287348821)) (node (lf 1148555360443678942) (lf 134702926594110) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 84023517546408279848181766) (lf 102263641784378) (lf 1044936279760633894) (lf 84023517546408279848181766)) (node (lf 140200686117039) (lf 102258474123304) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709823844512) (lf 9372062998708729348180) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244331) (lf 6272559592575707807752) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 327704) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 94564040212524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908937) (lf 666609718919331852) (lf 1908937) (lf 1908937)) (node (lf 3440987) (lf 7969849198544423469064) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221798021) (lf 1105960) (lf 747678907372978196) (lf 13221798021)) (node (lf 3154468903) (lf 12885426216) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 1117018059967332404) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 1130512368859136032) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 94563771711499) (lf 738678305187987488) (lf 1187857)) (node (lf 12886417590) (lf 13422477384) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769417) (lf 900825484362317888) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 1130512370872401982) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 900825487650652224) (lf 1044942878038360132) (lf 48929945329673)) (node (lf 175926223028256) (lf 1053942375476805672) (lf 175926223028256) (lf 175926223028256)) (node (lf 55531981545509) (lf 1117021358502264922) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522871) (lf 7231799291609604079624) (lf 3522871) (lf 3522871))) (node (node (lf 55528894275619) (lf 3489988632) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259987013) (lf 7822320301741961707564) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207851638955) (lf 1130512367516958732) (lf 129207851638955) (lf 129207851638955)) (node (lf 3342697) (lf 122054918144008) (lf 3342697) (lf 3342697)))) (node (node (node (lf 79791760533807327459983364) (lf 14228185172) (lf 7969885233938512265236) (lf 79791760533807327459983364)) (node (lf 1433773) (lf 11543429164) (lf 1433773) (lf 1433773)) (node (lf 6107586627) (lf 7822320307239519846454) (lf 6107586627) (lf 6107586627)) (node (lf 136905775325369) (lf 134701180911652) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570207763) (lf 116557561364532) (lf 999907979665391648) (lf 5570207763)) (node (lf 105015911211163) (lf 15301640278) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388745191374874) (lf 954873077937373256) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3293455) (lf 138003609075782) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 1026937269984591883) (lf 8560181070686570725444) (lf 2214846487)) (node (lf 5033746499) (lf 954873077803057192) (lf 5033746499) (lf 5033746499)) (node (lf 15638225095) (lf 666607519493423112) (lf 15638225095) (lf 15638225095)) (node (lf 3473729) (lf 720650712538939400) (lf 3473729) (lf 3473729))) (node (node (lf 10846892702916925472774) (lf 125351036878872) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 57729796874249) (lf 8634085127377715462188) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943823) (lf 1130512368053829652) (lf 16040943823) (lf 16040943823)) (node (lf 3408249) (lf 7305577262904345001996) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 8559955859918876213260) (lf 286725)) (node (lf 819750800901554310) (lf 100061329932312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 9372062976718496792620) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718415) (lf 972858891627593748) (lf 17114718415) (lf 17114718415))) (node (node (lf 900799099506311300) (lf 1138774) (lf 1044916484390387732) (lf 900799099506311300)) (node (lf 105564794618000) (lf 136350985551916) (lf 105564794618000) (lf 105564794618000)) (node (lf 1744981) (lf 9150485880549023481910) (lf 1744981) (lf 1744981)) (node (lf 1121530463204868280) (lf 1044925281758674980) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14161191059) (lf 6040223755) (lf 1044957170078908448) (lf 14161191059)) (node (lf 9224218816401005428890) (lf 15301640282) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321755) (lf 9371900862525073948744) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 138002265931850) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 125351037157387) (lf 1044957172494827588) (lf 10805829787)) (node (lf 13624713411) (lf 1144024264971190312) (lf 13624713411) (lf 13624713411)) (node (lf 16577798343) (lf 1130488177992351752) (lf 16577798343) (lf 16577798343)) (node (lf 3162439) (lf 828752500516749320) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 9059893259) (lf 6124994653782087483412) (lf 1335431)) (node (lf 129204227498147) (lf 1053952271081603096) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175256455500754599946) (lf 1053947873035026484) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 138003608682518) (lf 811059) (lf 811059))) (node (node (lf 1206973497100812292) (lf 100059182333963) (lf 738672807629848598) (lf 1206973497100812292)) (node (lf 1387172460461588500) (lf 109963377180726) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9003002018649834406084) (lf 1144014369366687798) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007261) (lf 138001058709546) (lf 2007261) (lf 2007261))) (node (node (lf 14228299908) (lf 1026920777309929483) (lf 7969903257133114802212) (lf 14228299908)) (node (lf 69823216672815) (lf 837764092583575592) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401323098192) (lf 1144030862041071700) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211559) (lf 6051162634893771505672) (lf 3211559) (lf 3211559))) (node (node (lf 87046201075363972919787536) (lf 1144037459110920203) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377182403) (lf 1053965465221333032) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 134699301863432) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 999892584891760648) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483200005) (lf 116557292929048) (lf 7969714097152671875092) (lf 2483200005)) (node (lf 11611234469) (lf 123151745499160) (lf 11611234469) (lf 11611234469)) (node (lf 14765555852) (lf 1144030862041055284) (lf 14765555852) (lf 14765555852)) (node (lf 1728691) (lf 1130531060154433562) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 136348770959400) (lf 909809593470238742) (lf 1695889)) (node (lf 105015642841255) (lf 136351925076026) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 954865381355978810) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 16443179088) (lf 3187075) (lf 3187075))) (node (node (lf 100065692762246) (lf 1008908580441292858) (lf 1044926379995037734) (lf 100065692762246)) (node (lf 140200551866527) (lf 123151745187880) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789635) (lf 1117018059967332438) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 7453151213295266594824) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 12885426200) (lf 11208532131) (lf 11208532131)) (node (lf 12027628456416746422278) (lf 7822239236948668891180) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1925227) (lf 1130491476795719692) (lf 1925227) (lf 1925227)) (node (lf 3408225) (lf 7969876220142187741192) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581639) (lf 425995) (lf 882806691967041556) (lf 581639)) (node (lf 7449600047) (lf 15033172008) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502259728) (lf 7084387493895012302902) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114800375) (lf 1130531060557086752) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957257) (lf 1116987274916986924) (lf 999890387479085088) (lf 5435957257)) (node (lf 16644571321) (lf 136352864600136) (lf 16644571321) (lf 16644571321)) (node (lf 136904298930389) (lf 9150539929242110165056) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 1103509464806129726) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 1116998269764829248) (lf 111063023091786) (lf 50031738740763)) (node (lf 106115691389089) (lf 102260353220648) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076773038304280612) (lf 9371972933313251541088) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 8559964864919107715080) (lf 3506491) (lf 3506491))) (node (node (lf 125905692565667) (lf 900814488306286616) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 8412670155297269645356) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742821) (lf 1103509461450686476) (lf 7315742821) (lf 7315742821)) (node (lf 3211631) (lf 1044957168468295688) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 548875) (lf 3391869) (lf 828747003226963980) (lf 548875)) (node (lf 57727112224777) (lf 102260621656088) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 1026920777309929524) (lf 128107668906181) (lf 128107668906181)) (node (lf 140203773485263) (lf 1130488178931875862) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 109960827576452) (lf 15033171979) (lf 1044957169273602068) (lf 109960827576452)) (node (lf 3557187603) (lf 12885426228) (lf 3557187603) (lf 3557187603)) (node (lf 51133264076821) (lf 8412670160794827784246) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007707) (lf 1130496976098770982) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 136348502523956) (lf 7453250307880231714852) (lf 12013756563)) (node (lf 12953559213) (lf 125359358771296) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 1144024264971305032) (lf 1843421) (lf 1843421)) (node (lf 3326231) (lf 134704670638160) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 139646433148939) (lf 999917877820325958) (lf 10671579287)) (node (lf 14161600707) (lf 1026937269984591912) (lf 14161600707) (lf 14161600707)) (node (lf 16040878247) (lf 1130493675550572552) (lf 16040878247) (lf 16040878247)) (node (lf 3293511) (lf 738665111048454152) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 9060401163) (lf 7305586274501646270484) (lf 1597579)) (node (lf 6862972516324592599178) (lf 116554273030168) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 109956934729780) (lf 13893198019) (lf 13893198019)) (node (lf 2056437) (lf 1130491477735243802) (lf 2056437) (lf 2056437))) (node (node (lf 11610988677) (lf 105562176487464) (lf 828753600967917590) (lf 11610988677)) (node (lf 65424633159703) (lf 123157516910646) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834291348) (lf 9150639002936354357302) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089087) (lf 1130512369530224682) (lf 2089087) (lf 2089087))) (node (node (lf 47830836387863) (lf 1144014369366392843) (lf 8781623046772594769956) (lf 47830836387863)) (node (lf 96114251522628260181950494) (lf 94564040146984) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025212121) (lf 8412724220483030745172) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326247) (lf 999876092217098248) (lf 3326247) (lf 3326247))) (node (node (lf 123156108132496) (lf 1144039658738401380) (lf 123156108132496) (lf 123156108132496)) (node (lf 125908377215173) (lf 1144039658134208552) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 138003608567816) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539285) (lf 909828288926007304) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074084997) (lf 123154362794008) (lf 828752501322055700) (lf 11074084997)) (node (lf 95119232770189) (lf 1144039658134208536) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 125351037190196) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 1130494776672829472) (lf 958549) (lf 958549))) (node (node (lf 1302663) (lf 94567060111404) (lf 8560262110191096102934) (lf 1302663)) (node (lf 7010591510958326464662) (lf 12885606464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882073) (lf 1053944574500356154) (lf 66526426882073) (lf 66526426882073)) (node (lf 3318163) (lf 16443490488) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 1053944574500093959) (lf 8560199070791429079082) (lf 13745439023113)) (node (lf 9371810785588751548590) (lf 837769590141796392) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1859747) (lf 1026943867054456922) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 8559955857719852957704) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 737304) (lf 11476983971) (lf 11476983971)) (node (lf 13490512067) (lf 9150404810258172526636) (lf 13490512067) (lf 13490512067)) (node (lf 109412288176133265261609002) (lf 1130494775330652172) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375461) (lf 7969885227341442498568) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1630343) (lf 12214951990) (lf 855765298430066708) (lf 1630343)) (node (lf 1958063) (lf 17046683688) (lf 1958063) (lf 1958063)) (node (lf 1513262256791027728) (lf 8633913996089433210934) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114783927) (lf 134702523777060) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187981) (lf 102263909990452) (lf 1044936279357980704) (lf 1187981)) (node (lf 11585104751532957909018) (lf 123159530176596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123159866671304) (lf 1026926274868363328) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260685) (lf 138001863278660) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897410068490) (lf 1026930675263766600) (lf 122060287705176) (lf 85232590957989897410068490)) (node (lf 12953559201) (lf 1144016568389681192) (lf 12953559201) (lf 12953559201)) (node (lf 128108474179749) (lf 9371999957110039068772) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277119) (lf 999883788798607368) (lf 3277119) (lf 3277119))) (node (node (lf 1026915284114751620) (lf 1026915279751708696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 1026915279752052780) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 1103472078591655956) (lf 69826438324303) (lf 69826438324303)) (node (lf 3482023) (lf 5903624713299868942348) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 6272631652368769122316) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 105558888153112) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258756) (lf 864793387331960884) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1007735) (lf 1130496975025029142) (lf 1007735) (lf 1007735))) (node (node (lf 352267) (lf 15704342539) (lf 7010483406417541988374) (lf 352267)) (node (lf 12282388627) (lf 737332) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 1008906378532274230) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056379) (lf 1130512369261789222) (lf 2056379) (lf 2056379))) (node (node (lf 29138736029701) (lf 139647305891892) (lf 122058140057636) (lf 29138736029701)) (node (lf 35738356244527) (lf 128658162139236) (lf 35738356244527) (lf 35738356244527)) (node (lf 139653010940110) (lf 8634103157169387765832) (lf 139653010940110) (lf 139653010940110)) (node (lf 3195163) (lf 138004279394384) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 139647037456474) (lf 127558247841872) (lf 14966579351)) (node (lf 1613893) (lf 6040502312) (lf 1613893) (lf 1613893)) (node (lf 16040648871) (lf 134702523547656) (lf 16040648871) (lf 16040648871)) (node (lf 3195211) (lf 7010510420318724866056) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 9060024344) (lf 8559964871516177481748) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 1117009263874179096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832722117) (lf 1117002666804314164) (lf 14832722117) (lf 14832722117)) (node (lf 2023651) (lf 138001058578458) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 116557292929064) (lf 891813891356016662) (lf 385055)) (node (lf 105015777091763) (lf 139650191573046) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104419557713788998) (lf 8412580091001303466042) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 140204310388959) (lf 138003608846378) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47832447049751) (lf 900822189384204346) (lf 891813892429758502) (lf 47832447049751)) (node (lf 140200686117051) (lf 1116987273641295912) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709958095064) (lf 9150611997831264501844) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522857) (lf 5903624711100845686792) (lf 3522857) (lf 3522857))) (node (node (lf 123158188531856) (lf 1144042956669141003) (lf 123158188531856) (lf 123158188531856)) (node (lf 14295801989) (lf 837764092583641132) (lf 14295801989) (lf 14295801989)) (node (lf 16712016101) (lf 1130534357481406472) (lf 16712016101) (lf 16712016101)) (node (lf 3490135) (lf 1044936277747367944) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 136348502523928) (lf 8560027921910960783380) (lf 13221601413)) (node (lf 103915460010125) (lf 426024) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 1053965465221333044) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 1130507970812559392) (lf 2007253) (lf 2007253))) (node (node (lf 1695903) (lf 837764092583575563) (lf 7453250302382673575962) (lf 1695903)) (node (lf 9076653869361651826838) (lf 136352327729216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 9371999934020294885434) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 134706147819630) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 1144016568994218042) (lf 891820490707484740) (lf 48929945346057)) (node (lf 9371806279240076607646) (lf 100061598367784) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 57731139264549) (lf 1053967664244621402) (lf 57731139264549) (lf 57731139264549)) (node (lf 3359031) (lf 6124994647185017716744) (lf 3359031) (lf 3359031))) (node (node (lf 8338730055520019054755) (lf 16643981336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 8412553061706957799468) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 1130507969470382092) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506533) (lf 999910177078067208) (lf 3506533) (lf 3506533)))) (node (node (node (lf 40134926016521) (lf 12885426187) (lf 882786896194338836) (lf 40134926016521)) (node (lf 12819226791) (lf 105564659515436) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 8412580088802280210486) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583272) (lf 1103490771363348516) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1204243) (lf 109960491499572) (lf 882793493264105504) (lf 1204243)) (node (lf 105016045559963) (lf 139652204838996) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454554312) (lf 9371972915721065496640) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211535) (lf 134703462613062) (lf 3211535) (lf 3211535))) (node (node (lf 837756402512576650) (lf 116557292945492) (lf 891820483728162884) (lf 837756402512576650)) (node (lf 4765294659) (lf 1026926274868150312) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 134704670924888) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375425) (lf 7010483398720960593928) (lf 3375425) (lf 3375425))) (node (node (lf 1368103) (lf 116553870114840) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1053936877918961708) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538449985582) (lf 134702523645972) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3506547) (lf 828743704692031500) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 891789697402585100) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 954873077803057176) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1044953874296242312) (lf 1053944574500094004) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1007715) (lf 1103489670912180246) (lf 1007715) (lf 1007715))) (node (node (lf 1400971) (lf 17046757502) (lf 999887088273063958) (lf 1400971)) (node (lf 29140480991253) (lf 16643981364) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 1144014369366655030) (lf 119311307530389) (lf 119311307530389)) (node (lf 893021) (lf 1103509463195516966) (lf 893021) (lf 893021))) (node (node (lf 10000416900) (lf 954863185621057590) (lf 882795692287361060) (lf 10000416900)) (node (lf 69823350956087) (lf 139653681234026) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621381278) (lf 1008922871206690900) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211553) (lf 138004280361064) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293657) (lf 1053965465221333003) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853827) (lf 123151745499176) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071984269831225510) (lf 1130511267736879112) (lf 1071984269831225510) (lf 1071984269831225510)) (node (lf 3244369) (lf 999890385868472328) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 102263641554968) (lf 828750302298767380) (lf 2483101701)) (node (lf 1351104630041640972) (lf 125351037157400) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14765605060) (lf 1008922871206674484) (lf 14765605060) (lf 14765605060)) (node (lf 2056403) (lf 1130514567479771162) (lf 2056403) (lf 2056403))) (node (node (lf 1187979) (lf 6040125451) (lf 882787995705966614) (lf 1187979)) (node (lf 105015777091735) (lf 12482986042) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 900822186095870010) (lf 48934106603593) (lf 48934106603593)) (node (lf 1148555360443678910) (lf 138001461477438) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 84023517546408279781031942) (lf 102260353220619) (lf 999903582021468198) (lf 84023517546408279781031942)) (node (lf 140200686117023) (lf 105557411659816) (lf 140200686117023) (lf 140200686117023)) (node (lf 1859683) (lf 1026943867054456918) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 828743704423596040) (lf 3309867) (lf 3309867))) (node (node (lf 6644080675) (lf 11543085080) (lf 6644080675) (lf 6644080675)) (node (lf 1630279) (lf 1008900880973856812) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 1130484879725854732) (lf 16712016073) (lf 16712016073)) (node (lf 3473755) (lf 999903580008202248) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 327691) (lf 7969741118750436147220) (lf 1105927)) (node (lf 4228243499) (lf 13422362664) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1144039658134208564) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 1130514567882424352) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 94564040146955) (lf 999889287967440928) (lf 1140957193)) (node (lf 136352328261814) (lf 13422510152) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287234073) (lf 8412616123096857378880) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 1130514569895690302) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233353) (lf 954868683179196480) (lf 108863999836230) (lf 48930482233353)) (node (lf 21475368992) (lf 1116992771199516712) (lf 21475368992) (lf 21475368992)) (node (lf 59930430971973) (lf 1144042956669141082) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359035) (lf 7305586267904576503816) (lf 3359035) (lf 3359035))) (node (node (lf 29140078370853) (lf 105557411561496) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 900814489246040108) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126030764498763978) (lf 134699570298892) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3359083) (lf 1044909887320621064) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760605864921497911300) (lf 14227767307) (lf 999907978860085268) (lf 79791760605864921497911300)) (node (lf 1581231) (lf 11543461932) (lf 1581231) (lf 1581231)) (node (lf 6107586579) (lf 900819986804178998) (lf 6107586579) (lf 6107586579)) (node (lf 136904835801273) (lf 137999715794980) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812127763) (lf 9060401204) (lf 8560181050895361425440) (lf 1812127763)) (node (lf 102816351084699) (lf 15704342614) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696388745191309338) (lf 8265096218100487585864) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3326223) (lf 1103509465343000646) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 1053958868151468043) (lf 972885277557784644) (lf 4228128799)) (node (lf 5570617411) (lf 109956934729768) (lf 5570617411) (lf 5570617411)) (node (lf 15638225063) (lf 666607519896076296) (lf 15638225063) (lf 15638225063)) (node (lf 3506497) (lf 7969714090555602108424) (lf 3506497) (lf 3506497))) (node (node (lf 10846928731713944436742) (lf 128649974415384) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57730333745161) (lf 9150611975841031946284) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943791) (lf 1130514567077117972) (lf 16040943791) (lf 16040943791)) (node (lf 3424633) (lf 7453151215494289850380) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 8781316788803793485836) (lf 548869)) (node (lf 22542605918217) (lf 1026920777309929496) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 900819985864507444) (lf 128107668906183) (lf 128107668906183)) (node (lf 17114718383) (lf 1103509461987557396) (lf 17114718383) (lf 17114718383))) (node (node (lf 900799099506311300) (lf 737291) (lf 1071938082557263892) (lf 900799099506311300)) (node (lf 1466419) (lf 139649520484396) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 9371846809433940754486) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 1130531060825522212) (lf 2056315) (lf 2056315))) (node (node (lf 10403111059) (lf 123154362794036) (lf 828753601907441700) (lf 10403111059)) (node (lf 9224227823600260169882) (lf 15704342618) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869909) (lf 1008916274136924232) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 138003609108554) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 136348502523990) (lf 972886377069412422) (lf 10805829783)) (node (lf 14161584323) (lf 116554004594728) (lf 14161584323) (lf 14161584323)) (node (lf 16577798311) (lf 1103469878763061256) (lf 16577798311) (lf 16577798311)) (node (lf 3211591) (lf 7010501413119470108680) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 9060024331) (lf 6272568606372032331796) (lf 1597575)) (node (lf 129205167038635) (lf 1117002666804314136) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175328513094792527882) (lf 1116998268757737524) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 679987) (lf 1103509462121775126) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 102258474024967) (lf 999889287296352278) (lf 9887652990688889487364)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 9150593966940080570422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007229) (lf 1130507971483648042) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 1116992772206690358) (lf 972867685371740196) (lf 1237015)) (node (lf 69823216672799) (lf 900814488306286632) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401323098144) (lf 1026937269984641108) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3227943) (lf 6124949611188743929864) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 1053967664244621323) (lf 123708011454623) (lf 123708011454623)) (node (lf 14295834821) (lf 1117015860944044072) (lf 14295834821) (lf 14295834821)) (node (lf 66527500738633) (lf 137997836746760) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424597) (lf 855785093397463048) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630683653) (lf 116557561364504) (lf 999887088138846228) (lf 4630683653)) (node (lf 12684992683) (lf 1026943867054456856) (lf 12684992683) (lf 12684992683)) (node (lf 1695823) (lf 123151745466420) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 1130534358689366042) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302667) (lf 139647037456424) (lf 972859988790345750) (lf 1302667)) (node (lf 100617327796375) (lf 139650460008506) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 9371900854828492554298) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 16845832272) (lf 3195139) (lf 3195139))) (node (node (lf 100066162565254) (lf 1026922976333217799) (lf 999917875672842278) (lf 100066162565254)) (node (lf 140200551833775) (lf 125351036878888) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789603) (lf 1144039658134208598) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 666607517010395144) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 13422362648) (lf 11476967587) (lf 11476967587)) (node (lf 12027664485213765386246) (lf 819749696221659180) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 61030211084363) (lf 1103472078054785036) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440993) (lf 999906878543134728) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122439) (lf 1138740) (lf 891813891221798932) (lf 1122439)) (node (lf 1433771) (lf 15301640232) (lf 1433771) (lf 1433771)) (node (lf 1513254010252492816) (lf 7379535399074901999670) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2040055) (lf 1130534359092019232) (lf 2040055) (lf 2040055))) (node (node (lf 5436088337) (lf 100064618266676) (lf 891813892027105312) (lf 5436088337)) (node (lf 1531963) (lf 139651399532616) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 9371900858127027437632) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178765) (lf 1130531062570352702) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 1116998270033264704) (lf 118759604551760) (lf 50031738707987)) (node (lf 12953575585) (lf 102260621656104) (lf 12953575585) (lf 12953575585)) (node (lf 107598678058756990325784612) (lf 9150639026026098540640) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522875) (lf 6051225685288554807304) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565637) (lf 954857684640038936) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 8634031084182186917932) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742765) (lf 1130485979774369812) (lf 7315742765) (lf 7315742765)) (node (lf 3285391) (lf 1071978766232567816) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 7453178237092054122508) (lf 286739)) (node (lf 1333088032240467976) (lf 1053944574500093976) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119310502109321) (lf 1053942375476805684) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773485231) (lf 1130491477466808342) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1138699) (lf 15033524320) (lf 693636811356061718) (lf 1138699)) (node (lf 3959873587) (lf 13422362676) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 8634031089679745056822) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007675) (lf 134702523793446) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 136348770959412) (lf 7969759141945038684196) (lf 14161240211)) (node (lf 105565801365676) (lf 128657893703776) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810645) (lf 1053952271081750600) (lf 1810645) (lf 1810645)) (node (lf 3408153) (lf 138003205521488) (lf 3408153) (lf 3408153))) (node (node (lf 12819095707) (lf 125351037190155) (lf 1044957172629045318) (lf 12819095707)) (node (lf 15235342531) (lf 1053958868151468072) (lf 15235342531) (lf 15235342531)) (node (lf 15235342503) (lf 1130494775062216712) (lf 15235342503) (lf 15235342503)) (node (lf 3342663) (lf 999889286356828168) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 1105944) (lf 675621313334919188) (lf 1335443)) (node (lf 8633859947400709554314) (lf 1008922871206674456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772278987) (lf 109957203165236) (lf 15772278987) (lf 15772278987)) (node (lf 2007267) (lf 1130493676758532122) (lf 2007267) (lf 2007267))) (node (node (lf 774698310208405636) (lf 105562444922920) (lf 747680006884605974) (lf 774698310208405636)) (node (lf 11437512784544503578662) (lf 125356540198966) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106488855) (lf 9371999931821271629878) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884832141422) (lf 1130514568553513002) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 47832447000599) (lf 864793392096739386) (lf 1044957170347343908) (lf 47832447000599)) (node (lf 106115691405495) (lf 1008900880973791272) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025212065) (lf 9150593983432754987092) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375401) (lf 8559919828922833928200) (lf 3375401) (lf 3375401))) (node (node (lf 123158188531870) (lf 1144039658134208523) (lf 123158188531870) (lf 123158188531870)) (node (lf 117111478853765) (lf 1144042956669141032) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361843598295112) (lf 1103509461182251016) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3359063) (lf 101164197216264) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 125353386082328) (lf 7010501419716539875348) (lf 13221568645)) (node (lf 12684992677) (lf 1117021358502264856) (lf 12684992677) (lf 12684992677)) (node (lf 5302214727) (lf 128649974726708) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 1130496975696117792) (lf 958517) (lf 958517))) (node (node (lf 1433735) (lf 94561490010123) (lf 1044957169407819798) (lf 1433735)) (node (lf 9076653869361651925158) (lf 12885639232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 1144016568389943354) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 16846143672) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 1053944574500093963) (lf 891817192172601406) (lf 48929945346069)) (node (lf 9371810785588751548574) (lf 864791188308672552) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15772442819) (lf 1053965465221333082) (lf 15772442819) (lf 15772442819)) (node (lf 3473717) (lf 8781316786604770230280) (lf 3473717) (lf 3473717))) (node (node (lf 12013854883) (lf 15033171992) (lf 12013854883) (lf 12013854883)) (node (lf 13893181639) (lf 9371765739143089799212) (lf 13893181639) (lf 13893181639)) (node (lf 109412288176133265261412394) (lf 1103475376589717516) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391845) (lf 999907978054778888) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122313) (lf 12482723851) (lf 7969849205141493235732) (lf 1122313)) (node (lf 11745452199) (lf 11543150636) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 9150422830154240180278) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 101166076616740) (lf 2023607) (lf 2023607))) (node (node (lf 10805715081) (lf 105562176487476) (lf 999903581618815008) (lf 10805715081)) (node (lf 11585104751532957843482) (lf 125358553464916) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136354476007636) (lf 1116998268757950528) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293453) (lf 138003609059396) (lf 3293453) (lf 3293453))) (node (node (lf 86871821664394) (lf 1117002667811340360) (lf 1044953873154637912) (lf 86871821664394)) (node (lf 12953526433) (lf 900825483422728232) (lf 12953526433) (lf 12953526433)) (node (lf 1099005867797004484) (lf 9372063010803357253738) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3309887) (lf 6051252706886319079432) (lf 3309887) (lf 3309887))) (node (node (lf 125355399856260) (lf 1053936877918584856) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 1116987273641639980) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648386740300103726) (lf 738671711003901972) (lf 1648386740300103726) (lf 1648386740300103726)) (node (lf 3359091) (lf 6051198665889813790732) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 8781388846397831544844) (lf 1106053)) (node (lf 58827831877675) (lf 1026926274868150296) (lf 58827831877675) (lf 58827831877675)) (node (lf 972888033719779464) (lf 900822184887795764) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974947) (lf 134702523662358) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 16644104312) (lf 7305631311597431685142) (lf 614411)) (node (lf 12550824099) (lf 15033172020) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726246480931749908) (lf 1026920777310191670) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007725) (lf 1130514568285077542) (lf 1007725) (lf 1007725))) (node (node (lf 46732801155093) (lf 837769590141796363) (lf 1044936279626416164) (lf 46732801155093)) (node (lf 69823350956091) (lf 136354743648356) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269275294) (lf 9150611991234194735176) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277083) (lf 138004682096720) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 139646433181707) (lf 1044957173837004888) (lf 14966841503)) (node (lf 55531042054213) (lf 123151745466408) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577519783) (lf 138001058430984) (lf 16577519783) (lf 16577519783)) (node (lf 3293515) (lf 7305658325498614562824) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 94567060045848) (lf 7453178241490100633620) (lf 1089541)) (node (lf 1417261) (lf 1144030862041055256) (lf 1417261) (lf 1417261)) (node (lf 13624713357) (lf 1144024264971190324) (lf 13624713357) (lf 13624713357)) (node (lf 2023635) (lf 1130507970409906202) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 116553870016523) (lf 101165136740374) (lf 647199)) (node (lf 101717107957927) (lf 105565599039546) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419557713788950) (lf 9150449853951027707962) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 140204310388927) (lf 1130531061228175402) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84022336846697872777953286) (lf 954865381221548043) (lf 101166210482214) (lf 84022336846697872777953286)) (node (lf 106115691372703) (lf 1144008871808172072) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958095008) (lf 9371972926716181774420) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162411) (lf 6051198663690790535176) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 1144050653854679160) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 900814488306352172) (lf 15369543813) (lf 15369543813)) (node (lf 15638241481) (lf 666609718516678668) (lf 15638241481) (lf 15638241481)) (node (lf 3359067) (lf 1071957875511640072) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 139647037456408) (lf 8781388850795878055956) (lf 11074183301)) (node (lf 846771849111306380) (lf 12214255656) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972619) (lf 1117015860944044084) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 1103489671583268896) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 954857684640038919) (lf 972878684917268506) (lf 1695919)) (node (lf 9076653868811560468630) (lf 139650862661696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 9372062984415078187066) (lf 48933972287513) (lf 48933972287513)) (node (lf 3547567) (lf 138004682702958) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 1144016568389681163) (lf 107764488208452) (lf 18143619751945)) (node (lf 1581121) (lf 1008906378532012072) (lf 1581121) (lf 1581121)) (node (lf 59930162520133) (lf 1117018059967332442) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408183) (lf 828744803935240200) (lf 3408183) (lf 3408183))) (node (node (lf 1351717) (lf 17046683672) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 9150422824656682041388) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 1103489670241091596) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539301) (lf 8560199052099731406856) (lf 3539301) (lf 3539301)))) (node (node (node (lf 40134926082057) (lf 13422878792) (lf 8560172037099036901396) (lf 40134926082057)) (node (lf 16040452263) (lf 109962706092076) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 8633941017687197483062) (lf 5839151171) (lf 5839151171)) (node (lf 1693419988264583256) (lf 1130512369127571492) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675923) (lf 116557292929076) (lf 999906880153747488) (lf 1543675923)) (node (lf 103916399583387) (lf 737366) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398212635) (lf 9371999937318829768768) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244303) (lf 138001997496390) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 116557561380948) (lf 7969885260326791331908) (lf 1302559)) (node (lf 5033730115) (lf 1116998268757737512) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867796758692) (lf 1103458883646619656) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3408193) (lf 7231844327605877866504) (lf 3408193) (lf 3408193))) (node (node (lf 30239724216359) (lf 5771788312) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333810761) (lf 1144008871808548908) (lf 57730333810761) (lf 57730333810761)) (node (lf 1958123) (lf 138001058529300) (lf 1958123) (lf 1958123)) (node (lf 3252619) (lf 7010429357724455305228) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 7969903243938975268876) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 109956934729752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 1116994970222805044) (lf 1663051) (lf 1663051)) (node (lf 1007699) (lf 1130512368188047382) (lf 1007699) (lf 1007699))) (node (node (lf 1663115) (lf 94560953106443) (lf 8560009908611962896406) (lf 1663115)) (node (lf 1387172460461703204) (lf 17046683700) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 117112149942421) (lf 1008906378532306998) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711434936395595868) (lf 1130531060959739942) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14228299922) (lf 100064618528822) (lf 8560172045895129923620) (lf 14228299922)) (node (lf 69823216705591) (lf 139654620758136) (lf 69823216705591) (lf 69823216705591)) (node (lf 139652943691934) (lf 1026937269984608340) (lf 139652943691934) (lf 139652943691934)) (node (lf 3244321) (lf 138004683014254) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293649) (lf 1117015861950873696) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907571876035) (lf 136347495645224) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108013066850189478) (lf 1103490769484300296) (lf 1108013066850189478) (lf 1108013066850189478)) (node (lf 3260753) (lf 8560036922513145774088) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630585349) (lf 102263909990424) (lf 7010483405318030360596) (lf 4630585349)) (node (lf 1351139264859291684) (lf 128649974693912) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 13557596300) (lf 1026937269984591924) (lf 13557596300) (lf 13557596300)) (node (lf 2056371) (lf 137999044706330) (lf 2056371) (lf 2056371))) (node (node (lf 1187975) (lf 123154362794024) (lf 891795194960723990) (lf 1187975)) (node (lf 101717107859607) (lf 123157785346106) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 8412616119798322495546) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148555360443547838) (lf 134703463465030) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 100615985488019) (lf 102260621656075) (lf 882796791798988838) (lf 100615985488019)) (node (lf 105015911309471) (lf 109955995041832) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 1053965465221333078) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 7010429355525432049672) (lf 3326251) (lf 3326251))) (node (node (lf 2886000675) (lf 426008) (lf 2886000675) (lf 2886000675)) (node (lf 47833655337027) (lf 1026915279751774252) (lf 47833655337027) (lf 47833655337027)) (node (lf 16712016101) (lf 1130485979237498892) (lf 16712016101) (lf 16712016101)) (node (lf 3490139) (lf 8560145008904202862600) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 1138728) (lf 999890386673778708) (lf 73735)) (node (lf 7449468971) (lf 14227767336) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 1117021358502264884) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 137999447359520) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731789) (lf 1026915282100977708) (lf 8781388857392947822624) (lf 2214731789)) (node (lf 136352328261814) (lf 123158724870216) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769369) (lf 954868679890862144) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 138001460625470) (lf 3227913) (lf 3227913))) (node (node (lf 10330320810210796666888) (lf 105562176667712) (lf 972886383511928902) (lf 10330320810210796666888)) (node (lf 106115691421881) (lf 1144014369366392872) (lf 106115691421881) (lf 106115691421881)) (node (lf 59930430971941) (lf 1144050653250650202) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391803) (lf 675614716265152520) (lf 3391803) (lf 3391803))) (node (node (lf 55528357437477) (lf 116553870016536) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852103) (lf 8412616112101741101100) (lf 48933703852103) (lf 48933703852103)) (node (lf 1126030764498763946) (lf 137998105182220) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3391851) (lf 999917873659576328) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605869320014209030) (lf 14228217940) (lf 8560181044298291658772) (lf 79791760605869320014209030)) (node (lf 1581229) (lf 123156845821996) (lf 1581229) (lf 1581229)) (node (lf 14295916739) (lf 900819987072614454) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521933528) (lf 1103500666968145956) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10134659219) (lf 5771788299) (lf 122056528756768) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 16643981398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584816600607743361050) (lf 8412670170690432434248) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178773) (lf 1130531063107223622) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 1117009264881107028) (lf 122058944675908) (lf 2080595991)) (node (lf 6644359235) (lf 1008916274136809512) (lf 6644359235) (lf 6644359235)) (node (lf 16577847529) (lf 1130484879457419272) (lf 16577847529) (lf 16577847529)) (node (lf 3522881) (lf 999887087333539848) (lf 3522881) (lf 3522881))) (node (node (lf 10846928735012546469894) (lf 136347495333912) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 99135754527527676485861384) (lf 9371972904725949218860) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2089199) (lf 81371712847892) (lf 2089199) (lf 2089199)) (node (lf 3449251) (lf 666609716033650700) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p35416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ba292cc09b0d261a541198231005e034c92c519da33a1a7a997c18524f549ce0c69272a65b026c34a9328a657026c34a803b1bf24ca60808172a64f0a3c18f82eca64b03ac96148199036206492753239c66172471e53218d221a540c982bd06a949be06080c724dd4c263279308a4ff01a40c9927ea6130a2c98452ffa5fe38340bc8e0ea63f05dc727817902f638cc9398e14a63b04dc07e80f71bd14c6e3948200a63302ec95287388e6f201c39b51fb809a47ea98bc6931d5e47e47565315837e0802989c7f70e4d37ce70a8df31b264c460a68136a61f1c7c986c7f70dbd051e03481469d33113474c530b80c202ec967813ca52f03d407e9296a6130a7c91a82eca60f206c3ae5305870a111294bd2971c614c0e34991f91ded4c0628f8eb4a5ff05ec0bf8e2ca5fb1a54348863f0c66062494d82d306a91ba640486e8a37318a434f91b90fdd1b6636c86b2a5f7192436c924ea5f33bdc97bd2f11e214bd64048738a59b4b3439352f380c64b82978c45b25bd4bbe0bc80bb014a4b2637988070dcd1c8e22884531de51b3e3c786cd81761b3c37e46c58e461cac36286cd0db61e3496452ed8dee02ea364c0bb0de61bdc36286c90db61e24964d2c900f94bae05d83c50dee4ba63fb8788a5cf1cac3e1878ca5cb018c0328e94a5c706dc11a52e1837e07ea96fc6910a3d4b760178234a4e7026c93952dba3f23bea96cc707026d4b5e03c8003026d4b5693d8e34a5a7012c04152cba59602ea968c7f70e0d4b3e38392cd8fee1bda965c6f923d204da964c00707894b1e2e48e20a58b024c04a8e32a587026493752c1900e1c1295fc5bb0b314af60358082a577018401e80e302a24ae603c80bb24e349c436d52b784ea4ad603582bb04091c5e3f38716a5671a54348836305760d32958c357054e0d32946d28d0e454abe0bf8136a55b201c39152ab90121c5276bc26b0d2a1a4476b8351032e3c7a954c4570a3d4a9e4038784a54b202437a52a383121a54348826b06ce0d42950c71b03454a2694486faa53f09ac1aa529d81820a1294dc6950d2206241b28350a53303a40415297831e496294ac053015d4a4e38487e70e514a4609b8079251f1c14946c8070db507ce04e81f2a517039c78b51dd813e4772944c1f9250f1b34395528584d60d42941c04901054a0640e87df901e1f7a76bc3631dad49fe15e8140a4fb1cac05d86cd0df549ce34a927283e709c411841eb83d600740f9527b8d2a49e604d8170a4ef103c8e25275837e07e2939c10702e949c640386f2a4df0144057526d9e0647e4785526b8182030c1aa526980d609d4933c1c5040949962d98612a4c718ec316804d009e15d2930c6590d6246a4339525f803e00cc0f446d990321b64405c80b0d3d496e350863d0c5a496a92ec0ef0105496e1d684a4a4b31a5492bc09b02e946ae22d851e869f19648d5434d869e034c1a6525581aa0d423adc5ff0d791d5e32a83a70a1e129236bc6d70eb51b46176875d0ebe1b6436887490ff21d5c14f867504120aba91ad2350eb9494e0e781d10c8d488e32884e724451b5636a8802a4a31954355524f8cb248e2915d22b0eb949363fd924b901e1d2a369c7fd0da61de41ac52498d8a1e6c23346838cd2194416c8682a45319449145247839600d2922c6d90ee9490e33086b2a48306741ad475590361d5291fc5c30c2548f6292923b8f4a203c3e252398d121aca91bc819246b206c3a451e385421d3634f91e30e9919de3248676a46704bc15847f38fe618a23d3c7ff0f4d1c4636a8710a46301dc2658f60a45f1e8c3dbc81b0f6d48b63db922b90361fe2914c5b90cfd489e0798284a44b1944911c5c30cfd1d6636987590561488631487bb0ffe1fca90fc4b5243b1e8c3d7c81b0f5d486e34a830106060a5c11752198ffe1d3290bc28304fa036290ac663098e484e09784b6a42309bc117520f8a1e0ecc21e520d8a4a482e3fe87ff0f8d4826329856ea40f193425e8471092148160e481c723ed480e18091f7013a071c138822e8497071c125822ca4030cd418051ff80ce47f60788082a3f7019c20980888207040c08e51f9813e11541c58432a3db47b47ec83e11f9947b68f68fdd07ca3f2a182c69506160c128fbc695060947d606080c50a2d1da64038768a3e71a448f8c30d0d5547be06280d5035947b61fb83df1fa147ae03683d2a3d31f9c38445858af6161432351e78196034401a51e58d3e1f448f1c7ff1021072e0e481cb0c8d4786036845507a5477e04f86931b5a477622b8432a3b719f427a51d9830e06aa8ebc45f01b147562868440a113422481984af20f9474e0c58516a3a303bc8e7c067010547360778067081e02128e5c50d088906d605f80cd036106be0da80c1035d1a162748684a393194434251c78d221a4c34a8cd4a38b019c0788086a387019c2088086a383119428cc785100e1e6a28ac51901aa14528dfc69f06b220344078776a33b2044369874d101a1b443fd919ca37b13e48ddc69f0f6e46e640d880aa36f09cc11851b5839a08b28d9c6490cea15948d8c7fb0f9f203c3e751af847e1a7c3a287ed102546b628686aaa35719d435891a98ff2469e40d8818a34b192432d84cd0ced468e087816ea343192432e8676a33f11fc2408034a33b19dc30d829ea33714148ccc68d08ea13e2339c6490ce5) (ReplayFast.packedGroup 6 0x10ca9bbc23705094dd693981911c494916155818f24894dce12d81bf26354a9600a80bb254a1b1a0a2c63f0c66055c0a88df71c3203fc0348143028a064c16753718ed64dbe3fb872704014d3e0e3934ea6db01a40a2536b80d206540a153638302024c9b1536980d2061c0a1478f8ee61e3a9b2c25926ce3a3412f9364a6cf02643498695049208c274cce9926cb18447505363865205a43b787c30e314d8696480baa6bf071c0f4535d90124d6e37a80baa6b30dbc172535784da184a9aac09d06454d4e3a5835ca6a303b4142534f8d261a5404e824504654c3e98781a0a56f071495b534d81fa4d2e0a88686a6930ba40b4533980be037499c53418ce20b9299cc0a300f64ca698686eaa64f03f409b530985d2086294ac50508ea13ea8fec06b195937a63249326949f1804309417181361a541348285018205c2507c31706b10c86044932f06411d7e35186930d2a095c133823486471a4c34a832286430224939809b0d2a0c84527815702a24ca46f3432181121d7c0c8832106ae49cc7308e250d2a022404d8a0f1ae303d40b94a0f8da20a9c343475fa4f60222359c80f0ebd1a1e02f80e302f6068409b92d10e3d0c8604486931ae20c8450c83590d261a54507869114a21a1c3bb877f101e1e043af882305da186c3594d71a4e6293c0ab8151265a379a527d2731c1e05349968dea83b3019c025925c811302246f481d90dbf019c02591fc83b336140ec933903b202246f48d710da24d0431f86330d221a4c34a86df1c1a0b4416b82d906de38b40a88a51141e293c4fe828b05421d4c3c08805264e08347178057038a390613f81e88dbf02246f480ff26824c24718820725290766368934103b21b7c72093090c7e18cc1678e310416391499dc67d05c94c2636882bf1c69390636f8e411c1a054471680f3261206aa98ec7a10ee61bc2984c18b1c85390671b83218d221a4c34a832083b3390436f81d907f238fa668c38307a51b7e348869504d60d440cb8e4283b307647228e41011237a49a08e3719a21b7c718933b040e03fc94ace2f24c7015c08e4cf38f861bba36fc05f0da209a493192950dbe01ec0aa8e35057e3832668ce410d421a44349869501e638fc716853b0a4633446b4831719e51b7e36f87f70f3a184471f8e47089a11ac29085231c8638b40c581b0a52b039471f5263807200f46e08c599c5e214e07682510509076631686330b4a19fc1728e3482b3026407682512529022671a81d91c5e056434886930d2a02246c28067009a020c06180c115a62c745618351062e38da3a5c7fd0ef11b3636687a0811302240ac86d10d221a4c34a8c1d18c230944fe8317029a38dc15e8e0c8113056471a82e50e9602246c2474b83b20564368934105ca1d2c0a6815b1c1a390415f867d1c62082c722474b8d0e1a44349869514a2283c50c8317261107660ac86d126821a44349869503b238d417280891b0a081c71892b3057e38dc706814d0643294450783171431022608986a10c5a1a4c31e806718ee129c25584e7009e02220ecc1590da24d0434886930d2a30746308c2513fa38d418b82e51c6e0aec15e8e311c1a08240a78e450cfa39020acc6d126821a4c71a82d903b23614033874b13fa317c1908c591c8a0dbc0788e2d011605642098e408e9707646c29341064238bc0f080670d2603c4041926316290c860ec83211b090c8e0e6826f04690c869a491fe83b31b4471a82d9022635c49a086910d261a549a58a51141e214c4fe8a4f03b2203c3fd9327041a082c7178e31040609fc9a481e883b30a2c02f8d710da20a9c9a086870e961d7c14f82ed05e207640ee820706420c8c10d8e310e760afc3fb8e0d0e0e4c729a5c15706de38b29a4c1130d4218b4349863d00b612ac9a3ca9b18ef274c08b8af08da31a4434986d118ee4d1c18f8b1ca68f1a4c55853438a42145296ac26904094b4e33a92718d3e1fec407880c8e671fb43994ee1817649c403d4df98106006c0b94d73818203349694caf80d203fc0a246d58daa1eaa656c26924cd1b463688c778d261a54561475d8d221a541b1834c8da31d746fc86d1195a1a4c1b18c76995b1d7471a818f25a91d7675e86930da2303c6b993430d261b443488caf268218b431d868705160bb43ae881b0e921fe414f82a103ae078465485710b4a4c9c656867d1412053c77053278cb219d294fd27b248b064477147b9901e1ee2368c6d10d0e490c40e880f0ebe4c9a62cc62d0c761a4c2d285a90ae23162368c28f26821a1c3488693248a35bc324865d0da23182922c28f0d261a44630864f0d224d04343869505da1d7440d8749248a3af471a818f253d4916350862d0c761a44349863d18c2294414f82a103ae078408981171ada34e42b8867d094d37e63438df9051e49141764df98d2a1a441ab834d1c6e026c9a1869314123b8c0c88175003604046fc814b029a39548e88d9a8ffb1ffc3fe53458df602ea9a1ce3724e6386a9a0c69314d14cfe9398e34a67b1ed43e588208f4b203c3d253378c9e0a2c15051c7846a3a9a67bc3570d261a5467b9337238d4cee7188e370c7e18cc34986951c1a0b5c1558cf718d94ce61b18e3499ef1a44349933906260c7c67b53398d221a4c657831718ed49161ac92450eb94cde18e8c6ca66b197c359533385160a7a998cedd08a2)) (q (ReplayFast.packedGroup 6 0x7f43ae8ca519e20c4413082ab05ae3b64639931b01ba31940c592451b8a1c9c9b387f71c9e1dac3764c658556049c632531b85563b64639812718ca05dc15582611db231cc049805f0316491439587270f861fdc37d86e30ed602ec19482e9270233cc01e8e5f00fa0fec7324cf38d261144229938698cb0c441e3869503323b3c1b78cf318c931ce1e38c729db30f1c6398207055609840bb805f1db24e040df82e926e20ca276cc18b1db20dbc7674cf183fa049c069936519e132960fe8ca526364d960c581971ca94c6e65281fd024e034c67852fd81761bdc3fb872703f51fc640787f10c5133c677192fd1cc132961ab875d03fa049c1e3863f0c660c4415582d7194a33dc6398cf11db24a5a679c09304c2034c063805f0d261a541748eb5046a08c49b381b7046e378c0fc80dd0072028c679872aa52f1a4434a8b5f169b0c5c5a64ed9812609840bb80c101a6017c103820b1d023c74142934f10a6184411b8eb51bc63c7c78881bf05d203742269319043133c615582610316024c6788e5b1cbe05dc02f869101ca0f8c2258e9f81761bcc726c8070a2a1e6c716c52108d533c60c5809302ee017c348869323f2397428a84210a42397c07280bb0de61bdc40387f70f361c1c3938465264e01dc9224c739c86062c716475d83fa39340c58e9a8e0b1a4434a8ca506260c7466743d38d221a546398cf1063e32ca0fec70507a607f474f82a70eba3a4274fc70507a607f494b934a83fb07f415381970eba3b3a0fec3c7269a38d41b181fc8d0f017c103803d00f10f4e3828151078e0f4c74f86871c6d3a7e0bb83d31d3e1c140a880e304c237ac1058ed90d0e0f1c34980d3018e1a5411892c502ee017c7228e33037e184471f8e47089a4dba76cce9f07a609fc0fe4e9f87a60f1c38281511c621a1e07e86868ddb0ba419443d38336049c1e3819907a63a4c3768dcd078e38c40a880e302ee034c62c82e926ce3a32376c3c71c62024c382815101c605dc06980c70d261a540d08c590e420ba43f38e8d0dda39ac1184c5981fa024c74c81688e0b1a4434a83570e0a0a9c1a68c5907a70aac74f91c706ee00e401e8dd502b239c21bbc3c71c6e03f4049819b024e06640a880e301aa0334063805f0d421a44349807b0db6201c361801506e610cc28a8edd0a760ddc1bd8ed91db610041e953058e3e068a8e3c0d3018e1a4c34a81b7037e471a74fcedf07aa035406683e307de3b6c6688ed89d331a4438a88090e3a39a69a181a298b30d5c34a86910e0a0a9c1a681511d260c4c18e8a108e0b0d5c0a880e3024e0f1c0bb80c101a6017c0fe8e3101264c9c3828709100e1f9c37386db0df2316405d8e991cd200f403c820d1d3e0a149b2823725af028c6e64e99878e38c4049835701c603040698159050a3734735c2371ae300e40514c598c7e18ec31986931d36065c16b8e93194a33dc2108e971d321ca68fc859e83fb054407183c702ee035406386a10d263164394832103fa38bc9a78e3304b637ac1058e450c22391c982932283fb0544071817700be081c0dc92d70f861cac0fe472980be05440bb93270e121f9c3948705100e1b6c3738c5901c639ac6b880e30182034c02f820704160a1411b93732636098c94886111d6e4d3c74353738126034c06386930d2a06dc002823501463742948ceb9269e3a2a735c05f02a205dc99387090fce4dca62cc15102ee034c02f8c59264e1c1438488070fce1b6c3949291040e4d9c4298e6b037e096c100529182a2038c02f8d7180f200140fe4c5982a2038c1e3817701a631646f5825b26ce38ca62cc3c701a6081c62c43c7832235c41e38e9aa4cf165477b43c7a6aa0f1c9ba81850322063c0bb805f1dc6398475a80e3012a097493380bb0dee1fdc3839378a4cf064406a80c70d261a549c292911e0d0f1e9ba8d71030a06440c7817701aa031c02f8693054e3a6c7718e6126aa038c0a88eb5012a09749338e81007a06ec9c192bb00f21b6c40387850d864e1478391f908663bec1b98385002a3bbc09983dd078d4e1622784511df6165478f538383220a9c6b88e9b24ce3a049aa8eb502c60c8406a80d3019a031c349820d040a3c74019858308663c7c9bec5c91e0d4cb61328eb8a4cf034c0669266a5c70f741e25291886600c40b94d71832249cc6b88e24a48b034c06386930d2a49d40fc92e31c9d37ae02f92d70f861cac0fc800f000a4a426b8d245030a06440bb80d3018e017c349869526fa35c41308deb1cc2054496b87c30e5649d40fc932ba5c63ad296bc05f0dc61c2c96b4deba6fa35c41309245030a05dc069805f01c603746e2932d26ce37ac727814d01ee49d49498136a59b4b340ff4d71a48a063c0c28177018e017c34a932b1caa038c0a880790db6201c3828d70a6fb034c9be8207041649140c8805f27064dcc3f393852712214c7405385830a4e14732537b8c223c72732d37b1cc932963488695194a0c5c6345389840e058c19080d503224e0c06386a10d2617249828f06a6df02ec9b786f6a70f39748fc8e5aa70b1c249bc5383a7063a029bec20726fa4e14735827f24b14e160c89383a69e3ad29c0ce4f269e392a9bfc0e301ca397a9bed245030a064402f93730fce1c249bc8e60a6f71844733537982ee031c02f869502a235c66b88136a48b49149ba5305a60a) (q (ReplayFast.packedGroup 6 0x65c0bb869105d21bbc72a4c598dee1fdc38386f3100e1c6c0cb81fd26aa3a9c62c8e4e9c23387c7568edb01fa4d22679ccf31ccd383698b84511d71380e96c8e389bcf38a476c4cad86ee0f1c0fe9355258a05dc02f86910d2a3ad46df8cad0332379c76b825f01761bcc37b88070fee1c6c3838e251c2239826f3c1fd078e066495983770b2a3b02656c1fd06ee36fc9aa8eb5078e4b140bb805f0d26064c77182e904ba02ec37a88090e2a1ce46568169001e087c77d8f1f23f24df26dfc6931df64e147064cbf8d2649b2656c37703fa15be2ca8efa86ef0f1c0fe9355258a05dc02f83770ade32b47238e33197e097c05d4cad9b7e32b40cd8e4c9b7f379c656856f06ee0f1c0fe9355258a05dc02f8e03017636fc0cb8e399d4e097c7744dbf83fa4d541e381991b7e3b5a701ccad02ee1a4437988070e36380c0cb93650ddf1bbc0a88e689c071bdc3fb87070de6201c38d8de703fa0f1c0bb805f0d221a540cc92b31ca6380c708c15103424ac49934e039c4a379e656812703261bba6dfc25f1d6932b62b78377077a0f1c0fe9355258a05dc066805f06224b6405d86f510121c5439c8cbf1c06061c0c58e3902d23ad400780f901fa08646f38237195a4c9470882391b7d38e60c581fd26aa0ba475a4cad8c7e18ec3198cad05a216641b785b905c932fe2b78377078e03540638693263610cc65f83851c71380e9b783c703fa4d54962856f02ee017c1bb92d901761bd440487150d420ba49958169002203f499683d507d20f9c1f18f151e1e388c77681950b7214dc9b880f91c054dc625184f4a6df0f1c0fe9355258a15bc0bb805f06ee4b6405d86f70fee1c1c37988070e36393c62c8eb4a687017c0a88138a65b0f1c0fe9355258a15bc0bb805f06ee4b64975532b80be02ec37b87f70f120f741ba83c4a63707f49aa83c726070c84971d3231c8d10ae2e4842a98b30f1c0fe93551c6605dc02f81951c2a05449938c590626068296cc25d265932fe37b87f70f120dcc02f92e298cb0a9c102456f86ee07f49aa83c702ee114c7238eb91dae3c7c774818b032a0ba47338e0f1c550dde1de81fd26aa0f1c06a80c700de1a84316863b0d261a542c18377089e112c7888eb31c7e3c54782819707d210cc76f838505d210642b78eed088a32fc2b081591cf90dde06a81fd0b060f1c9aa92c502ee031c02f837718ca3c541f192d908cd319602f80c701aa05dc0fe9355078e4b141bb83e925b24c0c0c58eb518ca3c42981d30300be031c06a817703fa4d541e392c506ee0fa496c8e4f1cbe319612e846b0176148437e878f18c94c0e02f80c701aa05dc0fe9355078e4b14348837707d24b64981846b0a4231943c487f70dee02ec12e85151d69319602f8691078a0dec28a8c64a6070ddc1e381fd26aa05dc7888eb31c7e06541748e0f1c454b66349879d0f421fdc3b987890dfa0f1405d837306f609742198eae86ef07f42c183771dce065c78e437786ee39323c2d2490f0939369b28ee3031239821bbc3e90d22017c96c81970dde3b7c1bb83c51c9a1e1296dd34308d50dde003801306ed4b660fe8ee325663b3a922d30d0f393b662e484269c5309741748011002605b4211821e9c1f054462c46c980be1b22679c45119e5319606a80c700be1a4c6324cf38d26383c6794e1381fa05a2707c45303163292706d1f91e0d33c63fb92d898e7054499347238e463c0c2278f0a8ddf3b8c0ca8e1a86571bcc05d41fd98e633c437781fd030e0cac1e3805f1c86398404980e31c1e3834349863b0c6618442cf8f1123f211247834e0f8dde0cac105937a9c1b05dc05d86f70fee1c9c06980c70d261a5497e92e1265537269628e33037e4bf267bc6111c8933c60fe8193065631cc1308ee298e70cac74d46ef83fa064c377876b8ed6098c1328e928ed73a841308ee88ddf0cac78f86ef03fa064c19583c70d263a6c7718e430ed63ad41748c7308a2114c652d2db1e0d31ce3b58eb5037e0f1c721809302ee0354063805f0d2602ec37a86f710121fdc39c8789043e1724632cf0723f210cc77d8373070a4b8c777476b878e390c049817701aa034c063805f0d261a5411a8033036e071c2198e811e0e081c22892fc8ebb081c97e473b9ae23722214c5c908511bbe0fe818726fd07f60fe8e25065707f40ca8e130656082c7148611078e38340cb8e1b040e38449a78e1505d21bbc04982610316383c071817700be1cec715863b0c661a4c10f87390b4620248fc86f51c42114405d473b8c7618cc3498e2b0b4617248fc8e20865707f40ca8e130dde0f1c7068093032e386c130818b1c1e038c31f863305ae05dc02f863b0d260cac67b87050e7638ac30881fb0b3e388c39591f90f86388437d844901751cee37783c71c1a024c13080e302ee017c39d872b0f861bec05d8421089a114c9818e208e770984348869503f20c4c18e8b6c865707f40ca8e130dde065c70d826100be0cac0fd46ef81a6031c3498695036e06fc11a8e14865706540fe818b1c1e038c1e38e0d0126384c0cb8e1b04c205dc02f872b0f861bec05d87270fee1dac39d86ef0c7618cc349875d1c2a06fc174832b043e17b471586110b3e388c8fc84491c411d761e381951c1a024c0c58e0f01c6034c06386930d2a08c49b382371ae236fa0fec17701a6017c31f8633024e) (ReplayFast.packedGroup 6 0x1a5434983e3198218ec31992be82cb111c049807502ce117c774832304be017c0b280bb0de6201c3cd8de28e77059c367c45f0c66116c936432380ea0c8c9aa8dbf1d4d0c8e03a816708be3ba422b844701ae032c04981fd00be1cec9ba832326363a9c74692a304c64cac98f86ce864701d46ea8323254605e46e253758d42373605084408e771a4434986951d5e3b74118827f06a10c8e03a816708be3ba42238dd11b9a098c39d407583fa0c8c072807525f14dce22d8ef680eb0c8c06e80e51bbe026406d81fd00ea4d9c9b7c06b04d2036203ac16708ae01d29b3c3bd26424d829b2cddf26363aca990c63b0c664c8203ac32301ca0374059816700be3c5c7828ddf06f64c6c75982e90b92379c4048787078a1a4c34a807516d1379e38a87390f2a379a9b0c3bd269b18ec31985a28647059c34881fd25520c8a96bc09f0d2610cc1c2802704d2036407691ca8647059c0fe86910646111c28f475d8c7618cc978932086470c8c12e818102ce024c0fe805f0d2202ec37a88090e2a1ce43ca92d7269a379c3ae534da5ae059c0fe869126634cb428f4eff8d2207f428d852124ce1654308846b07f63bfa377c18101261bba996c45b08be3c0a96bd2d706460974049818100be02ec37b87f70f121bd440487950e721c541748de71e0a3bb400881689bcf06040498de6a64318442cf52d786460974049818100be02ec37988070f36059c6f181fd0d22147c78bc45f1e2d378e34893308647059c191869103fa4aa2191c16703fa378c990832304ca06040b3809303fa017c34880bb0de6201c3cd92d726aa4cb49a4d3550d224d229a5c1fd25bd4d26759933187c64b6a96bc32304ca06040b3873b26611d768d58ef28e770274349869504ce4d3c98d8231046a08dc0db809300be02ec37988070dce1cec01e92d700be1d7239dc6f3100e1b9c049873aa6630994049818100be02ec37b87f70f1207f43488eaf26564cb68d58eaca65739a4759432382ce378c0fe832326434bc439143239d72027419183110ed60604049805f01764a4637b87f70e4e3ae404e83231d420c443b581fd00be1a4c34a929104ce081c0dc823503f2009401782a70556050471552e1855637aa777ceef1de63c3e2248ef69ddf113c2258f049bc71a440fe845f0a3d1bbe07e82ab2615059e0b38de30dde4b841e3c3c70126060434991f926423c7c77d845304be017c05d86f3100e1e6c2338f108ddf059c78f86931bc647e477d845301263ad47778f0f1dc606043774eef9d6a099c77753218d2647e49908efa8ddf1a4c8fc8efb013e099c377932187c63c426f1c3c71bc54c6e13393669bc73c1c6f192e19dc63b660fe86910d2a09ac76c83509e1f024c0fe805f0d221a4c34a809d064609c474d823506aa098c0db81c7054e3a0410381f90e561f0c37d80bb02f23c3a6f1c1671e3e1144049805f0302099405d86f510121c5439c87951bc64d546f38eb49cd7003c0b44de382ce3c7c22880930302017c13280bb0dea202439c8e9b1bc63ad42e482e9037e087a6f1c1671e3e1144049818100be099405d809d0de6201c37380930d261a541339367046239ac6f152c7a5663b1a958c0e301ca3b7c9518e5ea5133b6c1a883631d8149b631d85a2a49338549a68e4e9dd33b5c7744eef81ba039475993671bbd1c2605d86fb0f861fa42f945198b12184a0b3c69302ce027c8fc845908663bec1b983851dde0f74788844b01ca119c28c8eec82cf09b478881671d6a1c240c081791dc63c3e9518e608e131a44783844901ca024c0fe805f0d2a384c77183550e1239a477d85950b023a6c78e825b037e082c97e4e698892017c1bd8e689c271124072809300be097405d86f50dee20243fb87150e721e243938e291dda3bec2ca85811d36384c78e4eed80be39a61f183c482cf1a4c0b38695013a0c8c11a8e9b038e39a47404ed986c63b3a384c2a71e0e1124072809300be1e243c587f70fce1bdc38480bb04b63a6c95182c91cc231cc7124e998176492437946ef80be1a4c34a8323046a3a6c0e382610dde3a021bbc377017539a61038a589c9b0e1407684449c27082c9704e118d4211020b3c16502ce384c72682791c223b8a726ce2503fa1a4434a8e111dc60d541a882a706ae4d2c730929b1d9d38e69b080a29c2705947088ee304f24c847674e1181261a4c34a82e91d6a027419182731c1a08d474d8f07036e071c1308e81040e3c4402f80e508924bf2707d2890175383634a809d0d2609cc11a803308b210ca377c0bb040e00f41bbc6f7261a01f20fec37703fa062c1e3c0e51e210dde9bf81fd83fa0f1c34983770dde38ec8fc8595263536fe9598ea499e74d547524cad884a4c5a214d1f908523b7237ec6fd01751bbe1bb83c703fa4d54962817700be1bbc0c3818903163b8c62c8eb51b7e0ba405d86f510121c547098e248ddf0ddc0fe81770d2632b40cb819518b21bbc7068e1123f2165499882e91c72383c6794e399c5611447104e11832a065c1bb83c703fa4d5496281771cb6387c70881511d3138369aa8ead0b2a383262ccc5904ba097c76d85951dd131669aa8ea71d5a165496c46ef995a06540cb8377078e07f49aa92c502ee017c34980bb0dea202438a87391c2247e42ca8c590dde05a400780fd043e4b1c71546ef995a316437988070e36)))) (q (q (ReplayFast.packedGroup 6 0x38dc753809b07a5146e3ca826d00e607f428d932100da0ef42c092bf262e3acc7468eb7012e112413083fb25e20684995451b8f2a09b403980cb08b2117c22e851b0d9e10ac0d082610e091e5606e80e526c91c16223814507351b3e03981fd0d261a5471d83d31d59146e03981fd0d261a5471883d31d1910ae03981fd0d261a5471e8eaf07a74b740ba41a1830638949398e4282db3abc9a78e78828b017c04b816c80e701cc0a280e3034101d61de85a280e7051407280dd00ea1a5476f936505d22d9c0a280750d2a01cc50643c78e0a0f4a1b9c693194905b605d86f70fee1e24734414583fa05140b68373078e07f497c43c786e6111c22786911e223c1496b851a86e7111c348844b089a11246568cbf0a36165496b8ef282db051413481fd02da0dcc0c08dbf1ba90dce0b6814504d24d5404981fd00be1a4434a8373078e4a8c1a8835506ae0a9c16492671dae492412f80bb0dee1fdc383805f1cbe31cc71143c786e605b40a2935500ea0f1c9338ddb1dbd0f1e9b983c719e63b7a1e3c45d1ded0dce0b68145258e05b40a293550126017c1e383731c0602ec3678ede86e7017c3088eb31dbe0dcc78a825d07d24baa1e3c16d028a4d54049805f0736380c05d8edf0dea20243ca816d073605149aa807501263a441e384571e2e10ac782439b88be3c420b6c14504d207f4348816d073606046ea92a30a3e05aa1cdc39b028a05b4959934b1d9d0e6e0b68145012607f402f839b18b202ec37988070f3625046ed8ee325e23b6a6edd35500ea07f4348851f19e71a4c34a8efb1d6a3c7c8fc8dda9283165477f8efa873705b40a2935500ea024c0fe805f0d220e6c70180bb0dea20243ca86cf1d4e3ba4771842b0a364b5c76e46cf8dea20243ca814526aa07f4348851f078f01d40498f1f1d6a0f1c2158f0687370f8c1de814526aa18449a58ee300ea01bc34986951d6a384c174839b1e0d10a604c809f08810e6e4a08cbd08660e6c20c416d828a09a49aa81fd0d221a540b6831125460d549598dd5054e0b2421486cf1dae024c02f8ea504be02ec37b87f70e0e386499381511ca51b3e22e8ec0885305b40a281fd0d2209a434a835505920d441ab83112546375403a809300be10a476b8ed908ae1b3c12f80bb0de61bd440388090e361e5428a8521085639747108151034910ae1bd842a8d9f05149598cf2885305b40a292b308be3b3a0b6c16d085206040b5845b1db510a60b6814526aa180470180750126017c34980bb0dea20243ca86cf1d4e3b6c2148ee88d9f05149aa86011c06024c02f80bb02da01d43498695252210941748ccd0b92184c2c48efb08ae3bca212ceb508b63ab20b6c14503fa05b40c0817f0d9e386a0b6c14526aa180470180750126017c05d86f510121e540b68ee308ae3b741bd842482db05149aa86011c06024c02f80bb0dee1fdc3c486f510121c5403a8e9105d205b40088eec9d234d5475a86f3100e1e6c9a446cf9d7a01ac15f92d5005e05220b5c1811dc505160fe816b028a1b3c74892f726413a4676b845325f11b3e223844b25be32b20a2c14502d607f496f8ed8834307f4348826b0d2a0d441b192a31ca505160b581fd0d2209ac34a835106c64a8c0a281791ca50516367816b1dae1a5413581fd0d220d441b18e9103fa1a440b5826b0d2a0d441b183572546024c02f826301761bcc4038e530e3605140d046cf83fa1a440b5826b0d2a0d441b186cf1d8d3b0e96680ba8d9f05ac22e869504d607f4348835106c61b3c7604de384b649d2367c16b08b21a5413581fd0d220d441b18ec306f639a403a80931bc505ae0b586cf2695376e174937d199905ae788816b03fa1a446ed851e9d0f027413380d89bb71b3c0b5d367195a05ac7714cad8d261124652416b9bb64d9c743876b1df6024c0c0805f01761a4c8fc86f510121e5403a809302d632b497f8f1e995b01b437a88090f2a01d404981fd26ea32b20b5c6f510121c540c08075012605aa9bcc0f325114dd613392be9d0f1a4c99091f90c223a1c74d818100ea024c02f826101761bd4404879526560fec2128f08a657017c74c531f80be02ec37988070db601f400292fc9d0f3a1c74d52bf8d261a5404e823125630a0406c4e8780260604049805f04c202ec97e86f50416081c4048f091d0e1c5439c8e29269e3ada6edcee3088e4d9c03a809300be1a4c0c08ddb0ed602ec37a88090f2a3bec8fc929125624afc97fc42b1e0d4afe350842502ca4c5a958d36700be01d46ed8447012606043b580bb25221bd440487151d361bec3e187e90dee1fdc3938011002605b4100831f0be54a4637a88090e721c540c08093197e4a4471486f510121e5422380750126109465f528986de06aa6edc181088e035c06580930d261a5422c845d1de63a5413080bb0de61bd440388090dce1c5439c8795084a001c7148ead263608c46ed8237014d378e3c388090f2a10920b5c01102d5059698d844080eb01d4958816482cf02ec967813882cb059c34881fd02ca147a1b9c37306f61cec7824dd582c61a4434a817925fe395416483549b7f4a8c76f473b8d260c8e04f843282cb07f434880d70d2a01d40b3845b251207f434880d70d2a01d40b28edf06a20d8c763416580ea059c22b873b02ca3b749598ec282cb059403a816708be3ba4191845b0b92) (ReplayFast.packedGroup 6 0x20a042c63b0c6602140b88089084a05aa0b8c1711c6e1d740d041718eba05aa042d2c500de1a4404281710112108c28d86cf1b363af438184610a3e3b8a230c45b08c11c0e07892888d9f1a4436791ab1e0d1b3e1de863f0c660b5c3678705077a1b3c348851f0e051c1622d87039c4a0aac74d46cf85d21a44349869518da17249988f1e8a3705c49a6443395420c7455b442382e21a449a691ab1d690dce21e8405010d05c6990806d08ba4bc413686a1085603c463980d8810b05c42198423010a05c49a692f102ea3b8c97883bd01124b1428d837305d24bc41de86930d2a11442e4894d1bce398440486f50176039c97c451ba5e23c7a044d2e301111186783844702ea3b8c74d8f1f1cc23c4403180e726ba379a219c06f0c7618cc6d68425a5e2168a0b8c17126424bc4212442b80de36b21cdc39b028110960378dad084701a40a1839b803649720b8c26d00d201bc0b8932125e236b407880d9003201bc6d68069010505c60ba845f02e23984073839a87a73c140738e5c86433b7c0738e54843301bc6c480e71b4d0216962832107a601bc6c98eaf1d721144746806300d205d404280bb04323aca042c06f1b263ae42288e8d00c603c403486f70fee1e24212837b078a0f54042801b02850f4e3489300878f039c759408d809e0232190c06f1b2603c4034826d0642036401481428643117c75a421981c237440fec049253105d60ba825d04b63a4a0baccf31d4d05c622e92e508be111c96280bb0dee1be43fb87e70e4e1db475a81711c86111c22e92e501761bd4404873908be03141368285046e05d41748ee282eb08640df8e9a82e3117c0b882a7018a01a403781410036020c6d6417186ae117497281710dda4c54718417188ba4b9498a8e9280e71f9c381406f83fa49ec037817103fa1a4434a827506aa0aec0398e3482e301bc03981fd0c7e18cc348869504d60d441aa8363267e0b4a03ac05f00ea02ea053c44f0b2a3b6a03ac05f0dee1fdc3838c65026d01be039832103fa1a4c34a817100de38dc774809b02ea00c403a85c91dba10cc22b8ee280eb01bc1e982671d4d01be0b881fd0d421a4c037807526aa49ec053809f086639349b7407580de01cc0fe86930d2a01d41e3809f23f210cc71d803102e90f1e03a817100de07f493d807303fa38ec053806d26e9029e039930280df01bc78880d7019601cc19081fd0d261a5478b84571c7e3c140ba85c9005e08d475940758c6605c431d807480df111c06880cb02e201cc0fe805f0d261a5407283c708460684037935525b2029c9398175005e03d4080842b083e47e498b8e1f1bf602540a680bb25aa1bdc1538cf088571464230406f80e60f1c21181a102e21dac037442381ae032c039832103fa4cb497884570d9e1724779406f81ca111c06b80cb03fa017c3498695014e49cc0ba802f01ea040411a806f083e47e498b8e951c3e37ec04a82ab029a4b2a037c44700e60c8402f806f012a02ec37b87f70e0e108c2e48e971c42146c6fe442380be38ac705851b1d4101be22380d70196017c037842b1d1a385404b82ab01764b3c6f940a781ca111c06b80cb00e60c8402f86930d2a38ec72391f9264638f49a7931b0462025c7178dc1046e02ec01e92c9014d0f1e06b80cb02e201cc19081fd0d261a541e3927302ea00bc080823525b2108c22b870507c6039422380d70196017c0a2842b1c4237f404a803b029a3b82211c171078e1a5406581fd02ea00bc06b8693046a4b641f180e5088e01cc02f81a108451c160c18e2b1c42172470a451b85564c42211ceb5012a3a621e3c3e301ca111c039832100be391c132936126aa4b14991845718b105c603981fd0a3601cc0fe89410e0a07f46df8ca502e24c841e392f1195905c603981fd00d616549b792171c760a040b843c784da1c143088423141a01cc0fe805f0c7e18cc990806d25e24afc90b81a1078e0b5c9398e311c8a09841058dc8994b0ef4990934b194936fe3508428994b01cc03581fd26de485c14081711c851c163828ca507351c16039845f0342117422380d10196283413681fd00be1a543678e3b012a097493981750176387c07a81010dee37ec3fb814d0e0e04dc38282ab1d29329622f84591e0e32949aa807308be06842238a0d028a32fe12e8eb4994b117c22c8f0700e6117c0d08447019609b40fe86930d2a32940ba802f046a32fc12e8cf384c23a3265fca0d02893296039845f0342111c5068e3104c20512211c07303fa108c28dd27b1c6d108e03981fd128201cc0fe84230a36165493d8e3a98e70264220451b941a108c28d825d012a01cc0fe805f0eba068465680bb0de6201c3cd8611141a119c1fd8f1c88472834211851b04ba0254039805f08960f8c9a58c5983423a62506c07303fa03944a0d27b1c7d108e039845f0342117422c844701a2032c28d825d012a017c05d86f70fee1c1c211870512820e6a382c07303fa017c34a8e3b24e605d470f802f01ea04046fd814d026e0a9c96a44238a36025412e807308be0684223805f01761bd440486c708ba11640658423141a1c147824423812a01cc19081fd00be1a5471d8e951de605d40df842301ea040400a803b1bf52836039845f034211642238941828a3c1a28dc07303fa146c9aa927b1c651e5695386da87a701cc0fe86930d2a)) (q (ReplayFast.packedGroup 6 0x29e0788067010b026c34a8df88087058c3689273013601bc6c78da31b12360c0318261012e05f415580851b6a11442e48d9324b24d3c98d82371b1a35e406f80431c71021604b806300de1a4c34a826d1b4e086422480bb0dee1fdc3938201036e06fc11a8d928107020c042806f1b0a01ac07884108107029c042808300de366c077806b082105c60c58534814f020c042935500d61a8c07983211c06029c0fe83c702e24a0c12b417181e609a4035863f0c660a140b8836f003a006496a82d1030e4dbc045821d8b76293a0fec2e926aa4b140378da30856062c9788da106f601bc6da85c908a203cc13481fd050a08dc10e873d0f861e5c2134321810603cc042806b00de0c842088da28643021404180f300d6029c1908411a50638421e9c18701b10f1e035804d24b90c862ca870300de3684708837b0b2a01bc6d08da70c2236c41f0806504ba03cc1349355258a07f41428853046e36340dd86fb261107f6037836f1b2d029e042808326aa01bc3508d93014e01bc9aa8d9302e303cc95e416b8182031428f40a78092013c2214083814e0214041806f1b3603c403586a11c22184c0248411010d029e0b580a7064201bc6d180f1010a020c78593551d5e060470192c51e0a0f4c309844d017605c40fe432180c2019471084231de507f607882690dea1be440487e70e721db4984832126ed05c69aa8eaf00de368c03581bb1cf201340b840a78106021405381fd01664d5470183c70b92379c40487e50be10f1e9458e6683fb4d541e38e4e814f02149aa92c502d6020c05381811c0607f4174861308c2162434986950e4602ec032894d0b923c0a230c2e901e209a403586f50df220243f387390eda0c841428237043a4c240dd8171009a1724745432181e2060403583570dda0a9c0b8801d25a907f69aa8e031d723acc22881fd0a323ab20fec0f10d22019405d86f3100e1e6c96d935500d60f541eb8087009e3aa2053c18126aa380c03786930d2a36d46c984510b920ba44a68de710121bd410c80ba810702142ca861101063b740538edf06423b6c2b78ee681070214348816b0c2216549aa92c50302020c7578f0507a63bcc784825d00ca112c1f08e9e81070604042826902d618442ca85eb26aa4b1423080f10e06020c142823703fa0974174862d0bda1b3c72f8e5b1cca03841bd83e11b8a0f1442987871c9620240dd873926111b3e12e82370b2a1c0c078806b01ce037c38292670d9e01241bd81bb010e4c241ea86fb8e7e1e3c1e245ed846e17b2367ce7d04a2377a316c59508be1a5403080651052387c0ca936e8bdb0ba412e8703030202ec37a88090e2a1ce4735930883fb1c0c9aa8e4f0bda3aca041c0850b2a1c0c9aa92c50c220604230806b0c5a18ec1ab827f084215c436782e90df6020c0fe87051cbe03846e2470581ce037c6ef4703889e3c3a37dc69500ca229c4a388d303be39da041c25d01e2060403580bb0df21f9c3b686ed054e020c96a46cf8b2a4d547278eb31dde17b675b8ead01ce15be1f0806506f61e141e2446180de364c10c8da71b4236c412e844900ca0dec212c3e125d505ae7718f07010a1094215816b26aa4b142108f111cc2039c22492d90d261a547408f1f1d6a0ba42e481bb129a4c6410f4425810a4d5465f856f0b2a11842f684248adf113c2b745ed9e22039c730446180ca3bea212c16b26aa4b143088f1101761bdc3fb87890dea202439c871526aa3ad478e8e290b2a3bec1f083c4884706549784405813a46da1b9c067009a021a0bac04902e316ec043416d8df202ea0b2c04900ce4a62044c04d23a102163498695010a031c069817702ca38dc71e8e31012e018c130816d0112391c9a7931b046211447178dc1046e010c71c80e11c7d05b6718826100c638f404b817701a6031c349869519ee38fc2248171269e4c6c11a8e2f1b8206dc104816c82e338f471f844919ee4c84718806f1b0a05dc0b880e106e637020b8c26100c601bc6c28dc904121084717416d81c24bf20b2c08502da10940b2863300de366c06080cd0c76384402481710b350596350816502da3b7476f8449010a18447738e93238e018c0378d9b012605dc0ba840503160c8497e82091ce2108602691fe880b05b477143738092030406686a106e505b6212808501a6031c037863f0c661a4c34a84210ed610146d18e9708c20b5c71082ab0bda3abc11a842302da3c222f6ce9700c63c2c04981770d221a4c34a82e9037e31c463685ed1e0e08040c5872b0f860f4c9a2451b81be4bba230c085032a1084212842b0182033431d86330116102c2cd4421812602140bb80d3018e18fc3198611080a3a5c784806304c2108416b8e2101fa0aac0b682e9037e080439587c30e3205a20b6c6930d2a3abc0b68231041209fc94b8b4e8843065478344058d42059431f863308c20b5c042842501260304066806f0d4205d428d8e110d9e0ba42028d8f00920dca202c18b01820334037840505564a0c6c14405837e018c34981770d421a546368c69040210f4210872b00aa1f0c37d80bb043210148e246cf8182033403792831b25146e212808501aa033403786a11b5a10f42028cd088c302140ca86a101820334215928308811096319932124d91046208843c884703c4012801d02e3102c0434085810a4c6c7084083803a) (q (ReplayFast.packedGroup 6 0x1a7c30a86769cc3150c2b84e5fa4e219ca72ec22705fd396e1888e558bf21af2729c28b05e1390e04b80951c85393e3fe87e09c9b49c433b4e4b8ede391e72287ba86e3066c1b84e458ffa19da721c53f0ba138fe23984fe9c77018c3c692e9250e4bb400581fa9c73006c0f44e378d5210f2200c383080247aa71ac2e9065938c61918385239538be02b81ee9c570dec1f48795878a1e5403e4e298082018406f80a30106389696086e69c47194c0f74e218a92177270fc03f07ba0f1470dc79500f53866011816e9c2b03c402791c29c27060c15581369c1f024c03182610302383a708cdb5015d17b62a885ec8b23162c2c886469c1703cc0d54e038cda1aea6fec4e905c90e3e1c7838d0c8d37ee286843c9bf34a340fd436d86da1aaa6f9c6050d75379e0dc8687251a07e26f1c0ed2585377e034819301b1376e1b486aa9bab0fe403d86e50f4211aa6e8d27f0036473a6e4c543241137160c9826b06c60af41a54dc18bf217826dfc5050fdd0f4e03483d29b6b094c3554db186a60a448fb4da3832e368a6d6c5490bc517ee2fd80d89b57068c05286e90e39369e1c383ba9b4709e48eb4da18a86178a6cec7010dd5366e22d91ea9b2f1bac0524d9385160baa6c7c7a108d9363614f924b0eee0d626c4c40323d5361694982009b0709543554d7f870647aa6bcc67d09e135ce00383c29ae319443554cf786564a82679c48f02350056039801499e300940f44cd18d72147a65fc50f0d5532b63658748994b0dd41e24c7386ca0b6a638c6b90a3931b635c827906a531968f2856898b315b41dd4ab78326051a506c38307750e263bf835a870f0e241c38646929b01e494787e4928f20443e4852481ff03fc6b98142928303fc0a148d382a21f9216ac3d509e50b36166863905a9229e97383c480eb01ac03a481b812238e240bc06325f920560318ec28db31a2436c4145889e0512362c0650d89204e0bd92ba8ddf0984377480f80ca4c52406c68925f520260489338869f1a241a748078b4a47b23ffc6952405020e0bd808282eb019c0ba47f782f64d0a3f9c44b1dd91fb60488d708fd71a2493047e98d12490a3f3c69524011a16328868480fb017c03e407980be01e203dc05f00f501fe02f807e8ba71a2c2e945cf8d16173a2e8c68b0ba1173634585cc8b971a2c2e545018d1a140227ec68d09f913e634684f88acf192c2b345698c9615a20b4c09302d107e603181f88437025410d43c580ca0f12051c0910145109e04b8426878701941e143cb80ca0f2a1e4c06507910806031820083f7018c0fd41ff80c607fa09ec061027904e603081388277018409d413780c204da052c09101490a8e32782a28543193c15042a58c9e0a9224ac64d092912663268498892f193424b44938c9a124a14fc64f053d087e04a821e8ceb192433a46af8d121aba175c68f05d513fe34684fe89f71a3427d42f18d1e0bc2177c68f05dd0bb634782ec8cf3192433c44918c9a1242358c6890d6115ae325856a8ac7192c2b145658c9615921e3c691078d1f463ff87f28f671ffc3d947cb8ffe1f423c0c80f10191d0640787408e031fdc380432b900e0caa361c8070d851dfe3c0877e8ecf1e043b347538f021d4a3a3c7810e8d1cd63c087348e271e0438947c98f961f223dfc7cb0f7d1ed63e587b48f571f2c3d547938f961e4a3f1c7ed0fc51e463f687908fa71fb43e946cb90361b2a3eec81b0fb91dce3b987ea8fb71dcc3ed47a18ee61e823e1c7c30fd11f663e187d88e431f9c39046c790121b1a3c1c8090f051a7e40b869e9023205434f480d901a1a7a3fac8130d3d1fbe408869e8c531fd431446cb8fde18a200ac6cb00291b1e36380148d871b0c00a46cf81c6017c367482980c6378a3f2c0fd00c24aba316c1790c591e6603592d48f13193c999476f8d1a4a523b6c68926691d7633392228eb71a443ad4745813a4842081c0570205092e04e824a8ae3194c2b8420580d608122efc6930bbd08d604e8234845b0274116422f813a08ba118c09d04611cf604e91b48467027411946c18d221b0235ec6910d790c0634a83008d771a4435d46bf8d221afa33fc6510cfd129e32a84a68bc71a4c2f1414980d20522045c067011502be04c80ae828701a40a145778ca615da2b9c6530ae515d63298574895b195425644a98caa12a2252c655094912ae32a84aa8bc31a4c2f045dd8d261772043c067010d1a063288680860f1a5418343038d2a0c0a17fc69505fd1ce604d91a282df026c0b74173813605ca0d0c18103411cae333922887170e2c8f04727809a4712391c04f23991c660378db48e2b01bc6d5470780de369a382c06f1b411c0e0378d9c8df701bc6c646f980de362237bc06f1b051bd60378d7e8de701bc6bc46ed80de366a368c06f1b611b3e98780788c5b024c07c81688bdb153c01a456f8fda1d120a0c069030e05021cdc069030e0e6a232c79b08d111860c5851e884719f427944118a62062c28e43c78bf21b02190c7c30edd08663b98798810b07f434a804304d61a441b183510182033420880430d2a09ac348836306a2065c215408381ee052c09b4043808601ac041821901e2021210cc08300de36b40c8927a8087020c997804283fb01bc6cb40438106010c94f40a78a461192021c08324e618fc31982d7014e010a05dc1e12365) (ReplayFast.packedGroup 6 0x19c011801708320e548a282d90366048490e9375120e25764228979033a2572483c06900ce48f44839377109948f6284937b109211c491e8490a6f701a4033819d11de4dde08b902f02a23d1a9bac06b00ce3dec871820b2201487601180170242033405f81b3106a22fc45a88ad1142067408b9042a28b0e548a288b9117e22d445193650cc6142423884b7243a12428a2cf992213005c0128e4105b53e660358067228a3e64884820b1f193e660358067041208347cc514580d6019c7ee9145040e44aa9b9c66526cf16e43405365906a4d8645c812f11454d760eb81e10aee25b29a7c06d00d617fc2d0534b80da01ac9a4c5410b3d4d0e00b802503dd4cfe2389339243a485299cc1171dbd388e3538e22a66b104c0455333a39e007410243c38dc21e2c1f183c3000e01ea998c5d90bb61662997c6c503f54cb611a822f05224cae1858300a65306340a1532786ea0f641e1532395f61314586531b83724c0e13181fa809301249815277809e49da98cc0d5018a06ca98bc66d0d794c5692982048f2f109c2f887c30f2d03ae07580aea6230e4c323530f84b60802984c18302794c0e07480868e7f086c39f87730be140fe81f85f0a603067473bce770cf14bfe0d485368fc71fd43f185caa5fb38c48ea52fb82860b5a97cc30906013b8e1848ee2a5ef107c2e549099532274408b8aee90f7218c08b887a91834bdc46081dd12114bde0f181df11414bc634a83090d554bbe2ff866b0d753b0e02591c48f530e5c3d484950c46189c2b4923105411ea63d487ad0fa61d4c76152eb872e4b9e29f8562a5c7186430d927ea5bf19b419c86be9e0f062478352dd8cb219ca75ac3971d69122e311848b0ad14b6e2a08eaea5b3141427c439f873e0ec401a52d78bd2077c12152d5813e02746d650238c9e408a967c11305454b363f79219053d4b266fc807c8f471e8c3d784b682bf4ac40af52c786221d6e335875aa58b14243269201851e0c7c90052bf83be15aa0afc15f110921b6333868082bf032c063851710da057c9368833257b04bc85d52bb80560812959c5c30d0133ce6798526a563143421446298c524abe3d58490a543145c360529f8bd61ac294cc3a924114a5e08b929585424a463a988050ced4a3604c8019013a00ac0f78256a51716a48d9528989c61292918c7d30e9d41be14482a0a0bb1144384503f8f864d12815c649063e0d3a813c36b0d55408e3a68788a043194c355415f82be0b824bbc7fb24961e2249cc53f0ac92226269884788e6124a0afd26d02be006405e91cf10da20cc42f8847110a04bc918875d10f1211e06580c709ce139443c88850a2e01dc0978f6282bf0ac40af886c856320cc433811710fd057e158815f0e23141c44442b18052006408e926d013a026c423893911f60a3c15087490eaa25dc331812f20420ac20afc02900320474064802b040a02f48e7926d013a026c438883310ce0a3c15087490ea21d543d5815f0e22408c798812f1109408e147815102ba4084158861909251c4681d902305560d8c81f415f851e219c15087510e22217c41980290032047405e91cf018e027404d819b06ca06b40af807710f213a4815902702aa0aac82e415f82be3cfc1558f38a057408481550279e7e05548375021a04e0ba481052338cc648ca941c4710982124a93fc49324f70a8493ac7530f5949ce00c802b03d149b60638029029115e62bc86469c47388c12b4e2b889e38aa933c25724c3006401581ee9ce339c42e6525d8d1e1e0292cc09f013a3702900c68f2401492632e92488eb31d6440f46d78dae0ac2908c7532421492615886770daf1b5c4025245807201ec99487eca4871f4440f4e919d221fba914ceb9092148464028674a407185c31184b4a403179c10b880b260e0baa8f6d19b098a1ee43e285268d87018c0dc86c2a3c303cc1b78284a307460c29190f6a3af063c17d9256a39b03cc0c480d8a38f03cc0c580d8a387099c12281c7045946de0c4826b06ce0d2a40cc8190ff146c68d88674a36b14fc2b451a39e0e036404d91f69e3f192493891a09c37386c1e14f1da00205547f44f1781d63ffa78ac05702413c460bf80fd02d13c3e135834a9e1709ac1424f09a48a119a679c7c91021011e0238cf29e0f027413880d89e0b09d41024f0381ee03f47f54eff8d8e1b720b3c06102cd3bee02d80349def152c779c66f0c8d3bbe22983c49ddb063408381489dd3063c17d827106951f1e28485250f8a1f1c3d287fd0932124c1ed86190ce53b9e90c87789dc70cbc14882fe9dc30c7c8d091a924710dc618883709dbf11c425d84929dbb1f244104edb8b5219ca092c50b0949047e092801b023d3b66188876c9daf0e9c2564ecf8c824822763c7cb0fc13b0e15186250ad13b061448753053d3ae63d588109d6f14142934e438bca390a75ac7a50f9e158c311849085df0c5c1774eb38d261aaa757c5c124113ab61d684ac9d531fd43f185d09d4f0ecc2ba47618ec2486499b4ea5844e0c12750c5430bb93a7e18883009d371f142924e998a8e00d274bc6af0bd6184a74ac7ab100619da749c093012e38fc23987bb1d231e9c2494e8d8cb219da745c7fb0ced14ae0ce852a9d0309ec9584e7d86161aaa71fc5071c7d39e630380d89cef1d2c1ad4e718fc61fd2735c31106b5399e11385de9ccb))))) (q (q (q (ReplayFast.packedGroup 6 0x16f405f882f03661cac7a9891903fe05440a686c509ce256c479923d094622c49ae82a5120f492c439c77706b91b160ff882f0d8a24640a68151019a16f405f81b30e5612e403680670046005c2768419072a21cc4838121207622d2483c471092a1e943e287a290e7008c00b8121207622fa3d1c5090a4d1b1648c882f03fe05340a88f530e5612e4036806712d2260c273841912ea0e542848527247612620ffc9191ea603342de80bf105e06cc39584b910e601b403381ff0d8a42fc0ab84e7083225741ca89070cc611c43d184948d8b039406880cd00da01ac034909d213e425c848851d0416112c36287951ee207ea3cac013000a1e520ffc873123203947a980cd0b7a02fc41781b30e560344036806b00d23d4484e909f212e424428e820b08961b140ff8f7184c6098485086b921293d4603580690046005c85f815709ce048481a902504164e1248ccf53019a16f405f882f03661cac03480670046005c48c8f51217e139c09090a8923303342de80bf105e06cc036806b00ce2464153812f12be260c483938d1ee24e2415593931ee9246606685bd017e06cc068806712323dfc9c4934f0a3924667a980cd0b7a02fc41781b30e56008c00b90bf1232139c334812111464d3c82f4f53819a16f405f882f036621cc068806d00d601a47a993890a3a41cc7aa8907216604bc48c859f0b42190c35c82d6a16701b403480671eca0f847ae507380da01a41fd83e32186054487e4f5580da019c7c083e11ef1211633286808b7b1cac25c806d00ce21ec2de867d05b2213441a883910760a247aa884309ce10644248845072a11c428484910f5a1d4c41c83a9109e078414f4f558b7a21ec41c883505b21cac33e88730ca201b403580670046005c3098369221209fc99088370d5607742878121119a3cdc1fd90548b7b21ec39585bd09ce210c2dc8f548b7b16f4436496d8bd24afa2dec5bd10f621cc2e1806d004e005c42183e307de16fc1dd91548b7b16f443d884300ce009c00b896d272e3ea24b6c87300da019c1eb8faa917301b445c83e307de41ca45cc06d00ce3d0c1eb8f40914701a4033933e90f716e443d48a187c60fbc8aa487b8e56008c00b90a312da139c43681211142228c43d806b00d222e4812815706de424245cc151029a0dbc81d487b80d6019c0118017024221ec79c48a3a1461cac4b684e710da228433d88a3117222841048023002e0484033802510f64dd479b50a990f63cc245cc06900ce42a47b248a38046005c0908069041642a481a836f02ae427a450c8bf114622e445088b4a153008c00b8121215201ac0339061029a3e7a854d3650046005c0908067004a4d2c0f790a9029a081c82a50a38cd20b64340496d8e5621cc4b68f5500d2428c1f1806707c23d941eb8fc90cf6009c00b934b0776128c854cf4d02960dbc7c050a380da01ac03390a31f2e3f44854820922123e2a854c06700da01a49b08f5ca14701b403483fb00ee4df48614f5380da019c7a9918f07f63f3a7aac87300ce1a049c493831ea70f8c1f08fe492db246c034806726ee01ac458896d215a42cc7aa820d2212428a4b6c8f300d2019c00b80251162199c9a5896d03de0784854820b1ea54e7608b8498a73701b40338fdf07c646329ccc471092136361448d8ca72f16fc1dd4e1f86ea387a656ccad053d4e56918829ea72731b42d05391a7224e4c4c184dd12d14e4e26384cb12d54e464268843098621229c4c0d1019a4e229c7c06d00d2019c7ef8f63095e3f3a9c6c0cd017e019c0ce81b31efd21ce439872aa717199c91253898cca1472860cfb102a63d5a439c0d1019a21cc28e90c0a67f4a4c99f8f3d00d2019c9c3c14b1ead4cfe034929300ce3dca949d29302a2055c8145293a07a0534849523d80da4104824903b267d04f61009293027945a67af814b1e8d43ee0a690b6a18320bc8b4923d0cfa008c00b908d2182047486750c180d601a487d90c1216143ee03690faa47b20bc034908d247a42ec0a890eaa47b019c7d950fb82a248f488290fb267f0fa445850cf80d2019c7b193891efd43060368069219e43041f4820b116145a6417887301a2033405f84e70a3a45a499f905f270e0dbc0d9505f819a034428e8023002e0484034806720be3d8c9c4c14b1e95417e034905f02ae40ca9c3c06900ce3dfc82f909ca70b22fc0ce88aca67f033443980d10a3a45a4436508d819a02fc0d648a19142142499f505fa0be033405f8023002e05340a8908d03660484823508d8046005c16c93650242082c846505f80d601a40338023002e3e74858814d0242417a8b4c67d22d14e0e0369160a7031a5418585030d554dce18e87e910470d643bf88229233248c0ce8918a17f25ac421819d12b53e660a88157205d241e4c1819d12bd21ce9b9867d00da01a4483887305b23e64458938126ca42fc1f490c8a70301a403393651ebd4dfe9a583baa6fb0b649b24f99a6e619f47cc5377825e25a27ccc665002e00947cc9375a69607ba439c85b26ea21cc9bb882ea6f74d2c4275377833a222a9bac0cd017e06cc9ba4907a6e619f425c84e7120d48f6035806721ca3dfc1059104a43b091414248df90721e2441e48cd90f620ba460c8c1119a07740f088dea07701ac03390492076082c79a514580d601a41a0829105ad241e06680bf00da) (ReplayFast.packedGroup 6 0x455a0d1c1a300da365c380916307f64572380cd9700da1c047008e770a62458273bcd9700da1c0403490b51c0245742d284b900d644d40ff9025133e39dc18882ab059a248a73bc06d0336453c1b38e7712c138060d1806d1c02365e6cb87009cb339641f783f5231539668ba83fb22f5365e1b78f968e03068c0e1806d257e439c380806d1cb2019c3828db5087643ca380c06d0076404406e8d9700da404406e8069212e03dc03590e10226430c01d83d5261a1c0403c86870236082c86c848521fa22d4879d0f307de43e2979c52120494afe0d181c302ae20ba445d025111533c600b8cf0a537033c05f8ddb05094a4605f8017049a02ba92bc095037e1b1a8a0c0df01490d7e35683528347019c0368fab2282068c286853b06be3ee61b58f97819a02fc0d542f5819a008c17a92568347019c0369141038601a47ae8fab0346052c7bc806700da14cc6cf87051ed3033405f871d0d55068e033806d22823eac06680bf03460d7c38ec36b0355068e033806d1f9645042908fab03863de407381a306bf019c0368d9f0e0a46b20d1c06700da01a47ae817b01ee01ac7cb80cf019a01740d1871f0e3a4b4495580831c260a9c7dc835f06960b9c17a862d1ed122c602080df1161480e90491938c8212aa8a2c3b320f94506033806d07aa4e4448c8fcc9eef01b40338f771ef60f5c7bc5127a12a3f241eb8fdc9eb701a40338f5b07ae3d7a84ac3e12129421e2d285a7109e41f62a09208a0f7200433c506d8f4a12526dac0cf017e376c6da8284a0b7201433c505989421aaa36ac6d50cf141063a982a4a05f3cf483383e320d140b632d86769e9f19d492682a09e731c546d486aa9e6b034406780270e764a6c021484780da211c700ce0107ce3cc61f191669c03457c6ffc3f922b9201e03680671bfe201c70083df1fb937fe1f38dfe9c0301b403388071fc137fe1f183e92325379e0df88169afb48c42b54d7b84b64bca4d4c2071bcd22e640c8de8908f01b40338fab1f620f7c7d7482d82a605ec0d24827804e005c32a865307751fae19584648b7b034403380270e7602122d0c66d228911de283884683873dc40e1437fa5224cda1bed0f307c643d2156c61b05410aa63fd924b20dd070e15481c300da019c7a185a106f90aa60e1806d00ce3d0c83c83fb07f20fbc07288b907aa019c0368f4300d240b483e907b0a6241040a8907f20ce19f4035905910aa13c4412805d07662124427865b0ce61fec3fc87cf0f5e480c25a856708ee11e401e81b91dfe1a1a0e1c1c307c60fa484281c30b420aa41ee83e3055a41d21bec84d00ee22fa156c2ad2122414a156c06b20b6081c45f42a983860f9c1f483e30b4201a48419069210219f4298904301c63e646ff8e0100d6416c8348069205e0174424882510aa12c425983c10ce61fe40e082ad04c60984843906d0fd6209a0e1c0671e9616841ea81c303fe4e442798f488387019c0358f3900d23cc479e805d22823cd40bd92bf1e923d1c45c85bd08960f841eb80e70cfa0aa425884b303860df41568091012e3c8421b8f4486fb019c0358f3904c618447a742ad82f605b49a28721250e0ab20e1c0671e923cf433e8d7d00d63ce46bd81b90386070479b87cd0ff215b42b3867313510ab60bd8201054e04bc1718357034907060e181c10d950aa60338d7d00d63ce40348f311af60174416898705520ab413082ab25da4c2c974801107950ab60338f4f1af6449a154c26325da4ba41e5801106fe0df498582ad05524b8633986cb0ff14afe0a9923d895e21228a0c5311e920f7c7a351279e7e0d3c35c898a8b43019c29085a103fe449c7b882d51e91449e290923ca12b0f6c7e14e2f8a7e17942b2490390aa19dc33c86570b4a169c9bd47c78a8215c23c9c67907fe1e4c40146cf8d560da4172451b8126146a2d0c95d0b421694812909507ce1f1c33c87fb1006201492587c90efe14a429285050d9e075c15289028d9f01ac95f80e300d601a48639141224e05440bd803d0d9e0d64461c26125c11f1e84a83e707ba16843e3902503fe01ac012917d118615b471748c391864afe8938207228142560ff9095204a4cfa2d0c7c7204a07fc9a1934f257e42542d052bf87ce4afc8cb534fa6860f540ff9371269e4d761ee9180a69f01b48c5534387aa07fc1fe83e909e6168606880cd00da16848c6533f80da461a413c6b910ad1f1e81287c7104e0fa48425321a4960a9295fc0d1019a1682413c7c701a20334036907d0b4341cc28e459d8b4218d42ce47c7a04a01b483c902507ba0f9c83a87c70766209c9a19052904f01ac82d8069205e16940ff8207104e230c33c86111006421c3e4845304c6204c29447c787ce0f541ee907500d6416c0ff88b520a6081c3e3523d83fe425291dd15d18b30f748ab48b5804e005c62c47c791861f1c45a50918ada4d0a812d09107f240928aac6270c3612d2884d2c1026d430e0368069212e053482050bf8cb21aba854c207106942861298284a12307fc848909589b6130c4c3509180da40ec033895d1f9941ce335934ea0bf0c5c9274e19819a386281dc3df204b0344066895d0a2e4e6a7b8c023002e04727a9c7fb1ea3492c14f4d9d83c21e224aec3d5123307fc27948b1814a367408d41ff8b7207fa362c8a11f5516f603680671e9a0f847a141ff819a)) (q (ReplayFast.packedGroup 6 0x4e437b81a303860f54361803b07ba0f8c1f483ff08ca1aac70c850f07aa01ac03481b5215e4324804908f086a22d4048914101f2431442390a488cb119421d81b488cb0f541ee83ff08c91b0e09c806900ce0b54361452983ee0b5403480670272068c0e185290d87222c7af4529a11a1aa4353806900ce1bdc089806b00760f8c1f481b5219242bc84890a521323e6407186870dba1ba46da929b201208dc051446580d2019c37b86aa87ff01a44138e1c85ab01a409c806705aa3d7c1ea81f70dee068c0da88270a1a35e485942d5834604e4286806903ee0f8c1f490c90cfa04e40d1806907aa06d441380670dee1b3c0fb41b580d23d6c1ee83e3217904e61ff81b503ee068c16a83dd07c60fa409c91810cfa0f54403806f22fe14b436743ff92ba06d21bec50f09550b5609c81b5038607dc0d1837d02960b541ff86f907aa13c432a850b1ed23dda16ac2d507ff019c1ff437d836a0f5448c8139036a07dc0d1806706fa21541ffc67d224d0df609c81b50972068c0e1811307aa01b40358671210e212427884b30a1612ac33986370c821fe42d191a70bd61abc2ff8856827306d425c81f703860e5409c84650b4a19f41be814b10aa1e4c0da81f708ca19f41ea84f306fa070c0da81f708ca19f40a588550b4a12e40d18849096619cc3fd87cf106a0f54286806f0cfa169441383950b66213c4b6883723e20b921bec1b503ee119433e83d509e206d40fb84650cfa070c09c85290d8616941ca84b906fa0ffc3c8880112050df60da84a10386068c0fb81390a521b0c1be452983ee06d4232867d027212e40e19091109a053443d85292416240a43dc14d00d614c48a190a9225121360da813900ce42342988fda8e3b141c23984908a5312e4294884c8d87019c0a68f7a88cb04e40da81f703861b0c23283d5104e053438e84a10df21aac0338fb91ef51c76013801707764d2c33d84f08df3019c79a86f888cb06d4232871d09ca07fa38ec1f7036a119433d83d5004e005c9bf46c3836a0f54361852109e61b0c29081fe8d87070c0a581b503ee0f540138017109a1b0c33d84e526fd1b0e0e1814b08cb0f540da885509e206d425c81a300da01ac42483b30966213c2ce85a70bd619cc3fc91a70d5e41cc42b44238d5e46a433b413987aa070c211814b25e6213428680e702f6068c1f083e3104e07dc06780670e3604e43688f2f086e3f5c2328ddb008a214c7c8446583460dec03383e307c201ac7cf81c3029605ec07392f30e363cbc3688825089603dc0fb80cf1bb6214c7c886c308c91c6e0208daa8273070c211814b036a07dc33e885507aa4bcc426850d104a039c0bd81a307c20f8c41384b901ee017442483bf096619cc40088050e661dfc38e887b008a365c36181390e3609841ac81a49b2f16f403580671b6a3c9a43dc0671e4a1bec6da471d83ae084c41a442383460f8c1ea81b503ee1c7484684231ea91c7638e81a307aa07dc286887b104e3cd47b4487b80ce0f8c79183d5104e143403386f91b691c760d181b503ee1c7443d84a11b9921ee0da81a303ee1c7425083e307aa209c06880270e7621ec8468f551af319f4367487b836a068c0fb871d09ca009c068873b09420f5441386ce8e3b0f546bc83d5104e0f8c01380d1014221ec39d8d97019a02fc7aa871d2359365e1ea84f50cfa42347aa487b87aa033405f91d509ea06b433e8f54908f1b9c1bd86c285e71b4c33c413981ce05ec225813925960694155835884970bcc125471f83d215d21e0c2a71dd104e638f871b25a20cac1e0813886bf17cc1b1835e86fb0f541ee83e3100e0fa401d80f700da01ac02e837d21c6440443d90130122037484890db0372211c34383bf1dfd21ee0378db4908f06e410380dd0d0e1b6c96092ad027202d40fd4807904e3baa38ac4830c8d06d60e181b5029a20ba380c1ff10a906d60e181b50346053c91e41b5908e06d40338fd925e6213417ac50d0a7506d642381f70346070c03388071fb20f5c2258fc510f606d42868d970e021c540c182f51f751c5607b806700ba4b2c04880971e5610dc7e9470180ce36a438a80e11b6a3caa17ac067036a14340bf8f6b05ea1c026cbc06703ee0dbc0358f9b019e033415382ab1f760d2c0da850d03ee0dbc06780bf050a0c2c38041b583ee0dbc0da487b80d6019c7cd82630c223f8a3bec7c90ef9211e03381c302963df406680bf035a070c0fb806702963df46d487150a1a409c03381c302963e5c7be470180ce3ce20fbc1c300ce07dc3808847029a053c7d848478e02068c03480671eae0f9c85c4701838607dc03381a300d21c047ab83e321f51c060e1811303ee228c1ea80cd017e019c0a68fb30a6206cc43d84f283ef07dc380806703463ebc4238fb30a6240ea67bc6430b4507de38080671f5e068c22581c300d23d5c02e8f73104a05ec07392f31b2e4b440418cf700ce01ac7c981f71069365e03380691eae05ec98247018e0203740d183e300ce07f405f806d002e48ec762901b08763842380c1a307d20f8c036806b0e0248ec89b916b0d0e4244889470183460fa41f1916b0dba1c046cb81c303460f8c374803b086e029480d4d978386068c1f18069216e03dc0359137108e1b7436d803b07aa01748b2809706f61b0c92b9113229622d4250929108811c060d183dd07c6) (q (ReplayFast.packedGroup 6 0x1e4e58284730f2638fa05dcad115aa2b5c52d85e50a7e196405d47758d2a0c2c8108695061635c45788ad305323084995831106b21dd458e91a70eda2bf2610c163181f2c7458d865921cd27f634a830b1ae2085481089fd06222a7c54e8a99184229524fed01105324cac0b18a9713fe2a7c54a8a9d153229544fe8e3e8f2748bc24842218492111413f822323f2085404f841f006a05bc1db80590756013c110864f0d2a0c2c6b886ab0c2618c42d2932b0622303c7cd8c248443088410a8695061635c435586310c5618bc99585a306a60aec16484eb0f2530a686d8df2984f0c4445c4c0f981e2c72612cb1911722c5a4e2c1171389303e45c8b1a93fb196487d42fd84fe1a5410a809f083e0c8c0138031003e0e441c9838502460bf41248281048a3a0471885751e721a946708c0f0c9e309418882f9068a0cfc78386470cae30a44fe8f9b226a2c345828b17184e2aba614cad3163a0d643ba91a7247130961118221042a107c995932d0c720b7435f8c250c9e449c4fe4c25844608849968ad320b243840f09114981f0c8c018801f02460e140138215083e4244607833f1e0e30a454d4c0f864600c400f8123070a088c1108215083e4cac99682870c721afc607819b1849303e0cc8127181d44d669b93731919449e7cd90e1a2822c6282ccbaf26e62d6a670c32307220e4c34a91f920b20be4670505984460884995932d0c7208142dc859e9e730c8c1c282490889338e34a834521c127f632789fd05123e6c63a4c29a1b22a5454e8a891522309e79c8473234248b496c49fd8c9e41644fe868b0c9e2b3c56a8ad715a211cc32c853f24424b62612ca97152a2a748f68a92984316a445c4c0fa122303c8088c21184a3ce454b4c259f36317462d8ce3181930866148c2318423ce46134c0f9882309462a8c5f181e318479c8ce3863a492217ec32300620e141c9839104fe1a5420f816305fa05bc0c28249048a38c42ba8ce3224e15d422286a50c8e44d432b864f042a4bbc89b8f9b16323bdc8a0d373155d44de56a8ad114b6179429f80bb8b5202ea89acaf10cae439e58d8b1514d216a487351278062007c091838507260e4420f84450d4a191c32b8a9515222a5c54e8a9914aa38fc79c90fba45a3b6a671c32307260e443288ce18cce191a4fecce31f3633823c9d0110c9a27f47cd8792a1e7007c0f7479398a61e4c4fd50e7960e2c6c71f90e3a45a19d2870c6bf21b718ac35550c3a1862a6a86ccf9b18a5394e72992350f11432640c8676a18f16fc2b850c5872e481a861cf9b153142ce09384b6a15f0eac2224e459c8a1de2154c2a9234142a63d6875320dd27f662a879313f942961db90a183ce15d284bc5c10752106284ac7fd1bd14246324864d1885423e0c280d8a10f1e043fd8de8a0b3193c7cd8b0ca077045c4e750278d121e043fd92dc91e703e44795025899e134468b487781f221da80dc499202749d41525011987e31043258f9aa01306744df4fe3839a09bc11a4fd7848e1aaa7e9c6650d7d3eee26784d10976342a7dcc4cf0976287a7cfc66b0d7d1e4e26987929d5306140d84c1d987e310460e864b1d513e6e3458ea98bca3aa27bbc4930c4e0a82754c53f1d513dae3448f698cb239327afd2710cf13ce625c8f390a46460c24790469e733ce48bf4c138cb219746094c29984a17946114c1d8d1e1a2c60e4c27984e30a42d48b3c9eb70b747644f55899e134461a4e4f8d121a2c6304c29984e30946118c2925ba14fc72785d09e73123c84149ff89a2134c4ff479788a21e5a79ac4df26013b863308ee08def039437b471b81be1c6a1e1c0e507853cbe077808a9c6b097471a414581ca0512795c50926713c9e03192569e4b09a49994f2387d24252444c50711113bfe2f292ea9dd7114c1e44edf84d64732749c4750a01203e28284fc9013097c4074039807220221a7c649069d39de285928883db016c0f64e3d832205ba1ffc0ed07fd38ce02091409c3b17948da4e19820e4ca2708c31d0fd131b60cb8c6c9c1b142476f4dd18a0e3a4a0bac0f11ba103a607481748107018404147ed81ba1fb23f3c3090fcd01be03791de9c07024c34980971c7a47e404a8e3326aa38349a641738d2a05cc018869324f20354191818f0085092e138824a8e7b09bc39e4e01870a12aa6e6c093012a394a6dac45f04e603626d5c45b0801365e31c82fe9b03078c1204d7989c614d24c1c1c5040925e614882ce92bb045c941491986724c5a481c7cf0e6122d6017801b03dd222e134887b81da4282426c66f05a6211e321859e906f054446148278c8a0b4a40dd28f00f51e563ca932e900f06fc9874793a5263ec23c8c3e31cb11d1633785410b311be68fb82450ffd1bde1fc80a683db09142b681c703d91ba6070844d10350d561aa8353061247da36ec1cd0e891b0e1a88e03069514a62a784310bb91196232852914de0784540452983ba077c54c446594a6299c0f18a5487ff092416ac055015d07de26084c7099a34ba0e1c0f1266906d604591c5018a068e00f91ea827304e44bc84c512e904e626884bf130503e603481a3027203e40da83e707c6431a0dac06900ce3d841ef8f5e81f301a403381390dee07dc0d183d505aa14a407c81c31b0206d47af90b320b2476a0e1c3e3019a02fc03481ad213103e6294806900ce) (ReplayFast.packedGroup 6 0x391c3e885e50a7e48ec3f792f32372123c3e58d528fa32fe42f391db25e5121e243869d0a1235445f88d4d0cb2078c29f8b9c890f2c24345864d0cb2312c2f2853f24761fbc97984870f961f442478d53853a3872625cbf31a9a179c26892f29883495c6258bbf0d1619346a98c4118ad354e7238a969897495c5df868b0c9a312c7dc8c5097ef107c54f8bf708e64d94345864d163217948de4bf7a6ca1a2c3268d531abe35645fb84d10bca078c8ce53738c360a7a9b8c5070a122c0a945d3710176141c5814b9da5162e729b8c50901754d9628385091aa54d8608b8f76a5ff00cc117521b8612027c28692ff25e214dc06b80d50c620d9c90d82ff02de00bc11740eb864603ac71853558d1619346b18bfd1aae179c620534da39a4d329a7c1e322c148ee345864d24754bfe191801f0a1a38c497f80aea69b14341918e3101d614da9a1c62b0c5e166299fc4590c2503ae00f80eaa673143429a52cd8c9e4b3299ac1dd17193c960788f24a65f1f643c64b3783c22cda996c50915592efe2f285e7177d4ca6276872a9d3315dc2b883b71d314c461888358a61f07845945305983a34b2980c5a917154bce34486591ded4bae8ef920684431f243da87ab0cbe11c411052e585224b8e33782d2a15342a470652bf89da19fa94dc4bf09aa341a914c64d24514a4608b89c6a513078c7a9cf53234149c632c8f9aa4af142454b524d8dba25e291ed27b12b91c4e3d6871302c148ee2f287ef24321ff43d382a50542189c30d84970ac219d277fc5a71dfd48d633286baa45f13a4912522d8b76184a915c0f1050948863118491241712e4395520785120a7a902c39126214106820869ea3e316fc30951ed8b6643cc2ce874523f9477e0eb90f2a3b712fc2688d3c8e3f00cc00f871ea39b035c06282849d833b0434f51b586120a4419783008e3f0e4c1c2871e9eef4b8c7bb5183897e311a8b2c5a50c25458e2dd859c9f7319647dc50f38a8216cc2b850e3868219b435f49fd8b7227f277bc64f1c993ae675c84989b2f1a541488ef6901b1054027841a817702ec6cb8435101a035419183931b61203605d8027101a49926d8c5b32411365e8b180ba901b027c22c8e80817702ec13f80270616027c406843904ae09ec45a8d9721c636c406a818f064648148794db182de36c2871c2ff06060a5c87181ee9b2f0c2c69d83451d0205bc6f9863923ed34ee6cb86be981f17943c0480d901a0c2c05d8c0f031e34ea607c30b181e0bfa406c30b0176203469dd1f7181f18c473e480d8d2a0c2c6b880bb04fe058c0b7803105320c8c17f8c290622303c5488af10c9e34ec40685e515dd20364068af49a7734ec69a8d230cbe4592607c41f0c9a303c3459183237e0d642f28777160a1ee471f51838d16193456885e510221efc71f8acea2cb179436c51638ca639f28b0c68b0a7e17948a7d1e50ac93d4e1448f52a04f179481347e38d1614fc2f287e2a2971d9c43291439b9a21ba8a0cc210ced44de28786551cfb1a5473e5135a49a19e2893cedd0a49380604f8035023a380287dd0fb1a22138452350fb89b6137c51150e781aa0d4a126c24d0889438e00d801f21c305bc06a8322a1b719243258c5aa1b3143c32a8e7c92df03e44b7495b81f2256a84ac50f074e4252861c6490c9e243284ac11d0955421e1da84448efb1df41ae4e9b8f723a6a7ebc11305410a8e14482a28247045c1504027804e048a7cdd3530ced30762628d1e975f16a45d7471985ca39b2379c661063a1ac2376c65d0ce91ba6018801f0241048e0688322817702ec37481230de6307420f82150c9e3e6c3768fe323f22c64560859d0b4a16e458b89090e31307637986ed1fc647e410a8c1d16362c745618fd70b4a16727ebc27f15a60c5c6f4922b1b2530762dc86ed0c251dae3d587d48e334cdc9268de88de71bb43608271046a00cc19180d504fe1b0a376c45904e6421a374c0bb024630720d0c66b0b45048e13390950b823f5c3298fe323f208dc11a801d005e00cc0e981c702460c8c2ba80c501aa116421a8437010e091c13f86ab06a21bd4383871925ca1dac37686f3034201043745095a12a08d406b832307260e149044fd79fae08d413882730d813f5e348865303a6071c2ba84351fad42560e981c70ae1307610a841f183a19348615087846a00cc1914e478cb213447238792a0fb425440f5059a46e1ac2808c3a925b53ee62688e4c9eef19dc3fd924b0f4a3dda79cc6270925391625c927e9a8b1a248434ce19ade356c3448c40855b1e043f787fb24320ab433a4c5f8b6a15044fe4c55a026124a627c5b520f931068dd8792984b19f47b949fd8cce16623bac11713ad0bf62698fb88177085420f82fd08b202ec28686130b4a16e497787750b66193c4fe8f9b15de193c7cd8b0d16322c142168b1693fb2bc44fe8b0e98434c843fd49fd963a2c1c23992d90f761ff46f48b1a8eeb16943ba85b32122404486c8f9b189a31742168c5a8f2711cc96c47759882313c62a8c5f18c210b623992d90cb2438a110c491096a0f5c29240bb88b210b406a80c501a209fc1858695185202ec0d8c1ab0a6d02ee12484450d2a0c2c6b8827f042a107c0d8822113fa1dd4810864f072a02ec7cd8aef161a0a643c9932b06222c6458b865909a239141ac479382c61e4c25d84d11a89)))) (q (q (ReplayFast.packedGroup 6 0x48360ce835c9de7483433b4e658c0a145a726c6530a823bca6aec68b1ab934a67328753053e188430d8e4c994f1a343458d28899f329c2678c84855f0a2432e82ae9eab3d5461a8c57099e310a7aad28b1eaa136c615528b9862135461e4c8b99161354640484381f2210a7ddc29905fd34be6978fbb189628d40fb8d229a5f34bc94d928a9a5f347469784c919f94a2e68984bd1a814a060a182cca4e313146164c098cba196c60449f9a4ae27e42668c46a4af137c26289f69ebf19247af524d81360274181523ba47613342708d06a47728842648a3a85330a5c14c8034a3c7193c8f14e65900a399290dc267045d325632d865d1929479619a86bea377196494a4f5188de189c7a851b98cb6132477b51b1850e0a7a8cec637093619fa870c8230d61409e197829125f53f5e0ee829e9f73167c2cd8f6988ba47aa7a8cfd709553b6e0f08b329abb1a243468d5c9d830a441a083009d3f0a441a082fe9d17077490348738f0221ca72fcee3065e4932700d24b0f611eee3d987ba9b6337a46cbd1b30ff618947a84d8d8c364e5205dcc210cf1009e01380ba9adf34fc2668a489abf17a46af4d69962a17a45414d678a16139429a4027804e19542878d67064600cc018801f072238026b3d2f11cfa47326b0c31d0ed92cbe0f181e1165d357e0f1827c9ab719bc6abc54d0c8d35560f181e11669354e5888505161134c632086371a6109c68fb830104e208ba6a8ca970a0a2a526a7c6550a1e4bc26a6c6491c992dbe2d38b6e8fab1f545894d378a0a298a698c2030b4534ae58285051619349e3248e5e99df16a45364ced822641ba673c3b319c715046d84c6187161672625c4db09be271a620c1dd17452dce2f285e715011f562628b00890f016c02b84aa86631eec40f880f01d7493c0b18e9e817703ac05d8af084fb193c76040bb866202ec01391f9013e09f42dc861326ae116419180330726312a13ec331017647e48e6832300660e441c9827d0b72199c4fe859f0c060812198cb73017509f63288695052219a432340bb8faa02ec34580eb083e121c327827f243609f46958d351a5e1794620427d84fe486c075802723f2027c13e8459064600cc018839318c20c24069833104e605bc1814c61845e3b8c6258c1d18c1312e1178ee305061e6462586390b3d3186327868b0b4a3182625c30901b208bc19982fe84fb09fc90d80eb0c2609f42d28c1d0c9e1a2c6258c6198c2197433a87fb0f9e338c2f3878099c72f9459485e51aa5312e77191b5045e00bc01990e0890f02ec24380eb083e30ec8488c43188a30fc2f2853f04fe486c61e8505189617ac9168c2b09b6169c8134ce183c64cd2630c64f191a4d3c5e240bba5de02ea60ecc1d15d52fee3698674817702ec3ead1f90a8216cc8f6920908b20e8c19140bb81d6107c05d87d50bca14fc5fd8ce719ca19642868535097219dc3fd87df0b9617ac91684f097f703ac57980bb0a1a14dc29a819b097249c40758af48fab03ac57740bb81d61f545fd80ba9897172c94090be97f71794327868b083e2fec6958d2f1883141440887bf2336348a614c291060d2fee575841f17f630762828aec98070c746c64bfb8bca193c34587e30fde1ff45fd8d31260237a25fdc64f0fde1ff42f58bfb22ca37a25fdc64f10221efc8cd8d24963b17948d892e6817703ac3ea868b1a4e34dc69a8d2d0a0a2c742f380bb17c92c7632c8c1d1ded1f560758a908e3f17a43c04487890e1c7a3c9d2af0fa903ae97780ea890f009c34a809f0616121c6148ce31d011c7e18483350d8234ec22c860725fe0c8a216d1e525cd03ae5fd842d01d633b438f80bb18811c7e075841f0e3e2c743448ced0c9a2c3c5838a83162a1e4c2f491ba885b10b45fdc71f18952fd608b84928e3f03ac5838507017510b6075841f25162fd438f832308b2184c5878b07163a2c6c2d2842c97eb33b420f8c0317ea2fec6008d6b1ace17a46704bfb88e61a243268e471ac22fec2f491bc97eb1a24676864d17ea35546ad8d4f0bd23ee2601cd6d19da19346ae8c61180635bc6b4868d0bd2078c268919c99c319347238ce099db141c2848d4e977f133c1cb849081d72efc0754c4ba4364d32620c71f064611648f84bbf8ca247e42dc861326ae1164191866700660e441c98d97040a167a5b9c6511cfa121e28180ba81d7121c075865316e61c7c19191cd173f14349784b738ca61de62868e7c81d7121c3bc8b730a1a14dc29a80eb097211643098b9f177e141c58485a503364b74402877f06ba486c5674bbf8b4a19345df8a85269e2c5a5dfc5a50336193496e88050efe0d7490d8a75269e2b425cfcc410b4a193458c934f150d2dce3bc84870a1a14d425c8d4d153a2a7c5df868b0c9a3da23bcc487083e312c6a8850d0a6e14d40cd84b90ef217ac05d869d0a0e2c14584853f0cb2172c3f087fd1db6298a3bcc4b904fe184c2d280bb0d3a141c5b98d5719de2e7c29f81e106ba15943e5877896e74b743fd88050f9e1dfc1ae8ced16e6354e29f81e10ac9354605d8d4d8a0e2a52625c0bb1883141c5854487a3f2121c945871f064611648f64bf78bce20425f8c2890fe23a2a5cec1df23651f462d48ba08f6f17ac9164487a516107c5fb8c41090e141c345864d0fa24d542f2880b0f6e1e4c58847d188e6141c345864d0cb2) (ReplayFast.packedGroup 6 0x4be441e413982722662846c06b00d2451c15590caa0e70b8495e4139869e131409c502b8c22106209cc0f912d218dc09c49a3898a137c424413989721d5c09c499f88e212d2488c66b069e23f448880d1019a14744cc84c5133e01ac03480d1019a147485880671f3a20e40a8908d21c9267e036806b0cde267c2d2859d0bd6108a4cfc8e70ce22064170899b80d20aac85d49998cce225a4b5c14d02963e024b0c68f05161b2a4a1d24b0d1e0a2c36587810a063d4245fc40d09550d3e45f834f03fe267a1a7c06d00ce03e41a7896b0b52425c4cc49238ff617363d29398869f033c036806b004a03e44b585bb0b3a41cc2f585f71346266c6f4834f0ff60c443ef9303124640ac18e894312c20c242e6863905fe09fc11745cd80d601b42ce85eb0b3e4d2c321899905fe08542e6530380da01ac034866f18de190c16b4e5d861639728c9d1930ae94b6e1d692da9c6b060471a45cb8bca172a2e6c5e50b991f2e28787ca983b4dc460e52e78bca4b9a667c689199d33563448cd4a1b7193c86d505d812e4172965c0612595386e45393028fef0fbc01f807a878705441e183e323d21fdc00880031c35241e4839336a7d3192c38f4edd8a4a3b7491c4eb98c9a3ae29f3c50d0a6d49ee4ae828b24f5152e2a591eaa7cb199435d82791fa54f8e2788ec88c0f19ac30353e18a2614da9efc50d1cf31a4435546058c0a39e26f9c5111be54f7613691c6867b0cf419d80d89dcf3b9c64053dba0d63ec40a690b89033206496e53d98bbe1cf42d153d78132027c22153d5a32e46341f48fdea7a718dc31c8110a7a315141d29208a79f085c6c953cda546010a9e5c5930c8d4e1e0cb835098df19bc2cf44cf98de133a82cc54703ca15c267cc5f70c0608d2642cc8519f1336e18b90590f110b0e161864697df2fbc25f84d519b54a4e9498f73270e3cf29e4c51f0a6d3356347868b19a9333e346868f199d4f1e1d2847f09554f162fb85dea787026c04e91f69ec3027c7b053c1832e0c029dfc0bd01920a12980c0f303654a76133826d0bbd48ee2a190f30bee470c2ef509b84ce08b2848c04f2389411602d9208a063034c94e41c98c8607249804e39805e38e27b0c38500693d267b090451e9205448184f61a1223d840ab909aa123052c0a68f7c99171cec0214c6f9916136c6374cb18c9e4242642ccd7062632c2640c31706b531be63d8c8109a2321236bc6590dae3a325b0c66f196e191a50dcc6f14352d3e61b8f53190d2d365b08b4d169d312e625923aa77b07743c453bb85a64ee6085864697432e4c38e8ba0a353030c0608350996f0a4c14a803496c30c7418f8b6098f319648d444238cb2108a50dccb7063e31e250aca151435133e2678c90a74b135465d4a3b862e0baa17ec2fd14754a0602c812098df0c7418b8c6ea46f0a54167507d83120d42690c9771bd1346e91b86f299cb0b949404be9a0fa42fa51cc6b70c8d286e50d8ce4942b2fa425f8be909b22852516ca2d097e136451c4cdf9a4212fc26c8a3e97d3337c2668a12945b28b42668d1a946b28d45f484d70982342a675d3a523a9286e67584c114352f7626a84e1145527964f28bdd09c227a24f2c4c9099a27929dbd3b7097e13644f453b797c613344f34d219a4213345194d039a06135425f8bdc9a072f8c2648bda97df33642648cde946b348c51a84cb1a052fa651384bd148127c65f48bef098227c26becd7d053d4ed620d880d239d36c60f18db083b3076420b512d85ca0b32892c0c301820d4a887d10f224a172489645cb8a7e172a9d9c12f21714ec6337859aa75f1a243458d38a75b0c741ac521388ea484a9d5c2db0d014c3e0f1930e8ed71dac38e53a987f6362a9d3c669245d4cf632f933d0d5d1f5e3eb8242a74b115c71853a38cce48ba9bec47526f9181e30386bca74314443604d8d9b1a15923e5c3a70879123e2f2868b0c96078c3f792190f96123a9cfc65d17392ea62d48ba8a72b0e84255533da67a12da075c7fb0ff21ee48d380eb09f52e7629f85e51739432632c90c8a0f741ec2b24e1da72a3872725c4c51c954e6e26284df14712e762d48b9ca72f107c27c4c018bd2179460053938bfe184a83dc7d320f54e462d48b5297e319745f8448f9c3a123c152538d8bfe48b25f3c5e90bca2f9a9bec66326f91d2e1ad874b23494d9e3339366a6fb04bc9be5389877a16629bed37d09f51dae3b58e1c9c030a8470084b6995b0a246564f3985b62112091c28902452cde0f18b3717851e9e26981170fde478c3d38f38a70b142408b9040a46f48dc90345cd8a7e173249cc1e1127110b6345842c8faf1d1c3eb49db83be276a49cd207246224e29c1c1e326ff4e5449c49039206084a920d2411dcf3b9c150537d8f7612da9bdc4570a2d4dde22c9205064539ae0ce8e6aa2c3192c8b0527b822e49ea9bac05102414d9613b931491130a244445301a412016c0f44a3ba60233ec2638a1c944328ec68384c114412fde3458bf6a35319dc8d486b09c97196c72552a181ae09cc950536182164db29aac14b0a4d3dae3248f6aa69f1e0474bc81d1d2d3a6e2828e9b09f121ce0ce8872a69b06746794a3b897a135c51d5301898613745154e978cbe3a5a444c11724f6222297fc395245148f608b923ca5e71e0440e86aea55f1814309529b838e486a945c4d926c1)) (q (ReplayFast.packedGroup 6 0x314c0ef8bbc965f2cbc6208bf89c1b189414f4ce199c2194c32a8e0d16513386329865519c138360f08be49a5b194c32a8d2d1716078461e499b8bd2266a6d8c2271dc535e632a89cb1af2365e26c8ae89af319446bc41ff838e07fa216c5e5085935e662486510caa35e46914d939a22409467f4a0d8ca619545064d8d95e6045c54e4d8592be184a6bcc117148133de26c8a3c98b719bc16b4bf18a92177a5eac1e11a412ed62fc8612976715240394b2584de168a4f8c1df1c5d0e461c883229347044c4d149b78caa26b616782d303264eec0a149a3a66e12e489a499b83c61bfa4ccc6090b3126561628204931716e49c9498783c21bfa4b8c50f076612924b2c5ff24c9257e22f93dc92ab117c22b8e2092a306449e0493b8cd618242cd492f8cb217a46d8492b97aa2ed40f08b24924f322c1c2804292474e64238921e92430c7c14782ea923f089c18182ff021a38f2488c549278924362fb8e20920f114c3ca48ef82fa039c37e48e78a1e12b246fc4e50cfd231e5d58b4903c62cd2451c1dd03be316a44ec89d181a07745e4489d83c2077c5d94897a5760362440c03d00f521a6860815d02a242e2431c50b24a1215684283e320fd213e1b086aa85db0a3c176484b832a051a420c05b006a0e940f8483d812a024c805483b889a114c80e48398a82431a137c1cd04de0812412c04b02411f6e0a3936d0182006c0434759a6361cb43ed85b0801b003400988168e272b340ce89ca8e032b5c589819d13ad029e1ef80a68a4b113429242b380c2018c15946ff8dfe185c6c646ff9b2e19d22d0c64f17e107c602d81f08963080c0f444798a1635e21c0d24324710dde3898498862b4edc4f842af8a1e1112118c5490b3507fe02d8f6083a713a433f41bd897e248c74641ad8cc21d643f4419f835a06ac286836c8273017c1bb4135889612bc9934133846208b40e985dc810738cc71280828253150c2ef40738bf2177a02ec88103fe0d3c094805d00e604bc4174129898a228a02ec05d00e60a9c03482e1217101760ff805c81a349d4706405d897201cc33182a709de13cc23c883910aa40b43fd924b00ba0b7c42092070252143c1a7902d0ff21ebc3fd87b92496034406680671ea2145c425919b033e456425a8fb3089e387a094c3ad109e078441a405d897211e442a90c3062a01cc099813502720d3c81688030f921fe43d787550ff61ee4359924b10720a24412866302520344066805d0a2e212c35f91e50d1a141423a919b062220f446f85250a4e1fc425a844f07020abc6c9811b037a039c12d804525490c5609c84b908f22154039883905120c5223cc863112e01cc1448139025e12e418ac12901a2033492483110a2e1afa039c073019a034428b411b8cb60dfa039c0f902720d3c06680bf00d2019c0ff84b110aa20e441d84c50cb640b496f85a10ff61fe440281b3108220f492587af0efe067c1bf878908f2011418a84ef090a046c37f807325821b8403d8f7f01063d8a18ac06b271e451c4d4831506b112c60ff8139069e1c04258892725be16844b2891112a20674089890689631c041a784c70cb621a41a780cd017e4b7c2d081b31256044c1bf84b1125d1c061a784c703fe2434473865b25be23bc258c19d1f3504e6431812909621c0409c889d097240b43fc91a70ff6492c33880cd00da01ac034802309de13cc17282e1204e231c3b68423062217ac67b82d6918f231c4aa878903c24b6c4d648fd81c6020c01d881a913b12e481687f9234e0344066851d123e23f444e491f8972227481687f9234e03e4036806b00d21db421183110bd60b348b1891a91fb01ac490876c82731c0425884b9025223f44b881130272262c32c80cd00d6008c746837f0ff624ec925902720de247a424c5491ccd04e64c5834f097201ac034895f109246ec7468139050e201416b877f1cd525c606880cd0a3a033405f8971109104e648f828912be04e492047019ee21c0406880cd0a3a02fc4b8c1ad125701a4867892b208e0544819492b829a055c84e4911869e033405f806903662594867819d208e053484e48578cbe1d643b644b19ee20344066851d00da01ac03488570d1224ac324865912223a343fc91a712e21db49c7918d228e432c844908d04c212c407b8183029a04dc0e08d8492e324447b880cd017e01a40338849035a3d22488c91112570d3c4958971098e1c024b8c0f9025225a4912898692573dc406880cd0a3a04a4495898701f248944b4492b80da01a40ff938f219642240a6885490af3dc4094898b069e01a40338857098e3d240cd892b136e40b440187c91d6e2652495c0f9244a25c2490c99b227104a60ff81289223268c1a748a3898e2152094c129112d067e402877f033e0d7223cc0f708f212da09cc95f063a247a094c66f025202fc06681b3105e19c416f8023002e047445141298cae0d3c4cc89110cd604e4094898b132a215c2828475234a392c3fd87f91006058c92587af0f92485425b85271256052c8da933712a904a609c80d1019a19ac28e8911069e2664440867106ae195c85891a52192108c3fc82650f5e19bc4909213025124860349073124104a68d288030f921fe43d787fb2496141423a8e4b0a4e12dc094814b266e4d8a858c639109619bc85850bb883e1772858c83b2192392c188831f02c6) (q (ReplayFast.packedGroup 6 0xe613d827f0072038c06e8e4910a6370a01cc9b300720f5410d82511ce639ec4788e3284370f54352803b1cf60f8c220838b1ce900ee1ea86a51136111201cc9b3128a09fc11b89b90e3200ec72b8dd7136200e201dc6a50ca209fc22089ab0ca6016c0f781c5036e19541228929128a09fc11b89b11e2a49146e78dcb1b72096c01d807b0db61cdc10d85c523ba3782506c27f0e3126ce4d989b984fe094438cc6510e3126ce1ca8c52936319540ab8f1512c526ae1728e509343194c35382811d023a1c04c926693332dec2688b7e928b251432a811e928b2514328827f05ca194c45a8e6d12c6265632986551212264e4df81e1137525164a2827f0ca20b944b18281029a055c70b91d91ca114662ca85189313194c3288d171706078461a49678ca23d6a4b1c65105ca37d24acc0e51ba924d649a8d78928b006c140827f128924d6328865512b224d425d84c5188524d64ac8651126a34b24acc6530ca2256469684bf1ac607845d349598ca6194432a84bb098a2e424a5c4bf1a1125168e78930926b12fc62b49318ca20b946ca49298066007c71148f180aa283244dc6a50ca6195402d8441070a0eea118c6670bee08c244bc893222e44ec1038fb49127224c10582091f09224e883820d1f25223e1378910860b0c140c782fe910b1dd454f487f839207aa3bec77d137521e62848a5e8efb29940ce8a5a8a4f06743be852690e30f8c1eb8fc890cf03c404541f1877600cc0f8485f8a1a35c23f1c5f70c251c4629f82b18cba32b200cc8670562006404f87cb0e2221fa00cc879003216b442f42b185621cc43f1483389c614ea3f1c019112616a442f42b180320ac4419887f09b23dda3bdc3ad1d9e39da398c50f07664f5a00cc01911350c0e1fd83f520e9006600c80cb013e02643958401087d083e18493c28193192c3f140c78c72190c2cc404185163b9a016c5a507d2396200cc0191136217c020802d018e19a443385a50cfe08343c487510f5620cc03b887903a6139c44788851e5621fa063d3bf004221c2020c041005a0b6a020c5a510d900b62d290a302be031c06485a52146027404d8fa1066a0d5431c83630d01008604e809b05220c1200cc041003200ac87981e9008243cc0eb80210b4a1504637830303ea027404d827f005a23144878967041e1cc4399924b0ef61e241ac8953062230a2016c5a519c61504637866f0196027c04c808f005a00a400c809d01361a0415d82b7191639348ce812105623cfc7908f3b1e863d147998f4703020974227837b0849008602085a500420c0e05e80192022021a010c0cb0192031c01080bd125224c4181889711e124c649493bf00563e843cc88f09253057c06580c9018e008405e834b112e4d243ad866712520b744b38fad137123c606480c7013a026c9a488470cd60d52465c0c9018e057c1a548478c72211a455cfef0ac23fe2020c041017a00648e7483f863e1b6227bc09f013a178a020c0c9018e027404d8999008213dc31c866f06a913de455883f00820c444cc901d0192031c05e809d01361694465864306aa13dc851835111db0c1414244f78a92027c04c808f013a026c4dc89931366262425784b31faa3cb47b68fa5089e0dec2e4817f09ee3f9c2c692b11f3a268412d84251db9232e02080c9005616942cf89950b4a167c0208999204a22ac7d9483f9332032c063883f25621472455c999204d20fe7b180c70052050a020c999203a26ac41f926d115601047b1442580ca038421248afa5d20f1228dc78f11dd0106333883f115e027404d8f6d1f4a0ba412e88cb013e3f541bd844f01363db404c8f2d00ca031c05e802d003216941e583c5095e0f541ed93d51f8e0eec46f84a31e9640cc02081b30a363dfa465c78725563c42457cfbd1157027c04c8667005a00642d288ab2746237c1dd843e9157032c063851c907f199c2d286810136027461485a52146031c05e8019005607bc70588cb115e252c455883f11da24c42d581e1126a4e8c4a281b3033a3dba457c019005607bc04e809b062e258c4788e29115d232e00c802b03de027404d89b112b2232c48a8e2983c23d9a705c019005607bc42f809d1f4602647948f8704720a9c0638029003208247ca82bf1c163d647ba8e29023a3cfa4d5cfb70136027461489531356006401588c51f06243a7dbcfb705ba40ce7d0815e9f6f26644dc890f1356006404e802b01363edc6148953118a3e0e0f781e11f0e3d9e7b382e91f053ede4d58019005624a47d689671f42254c46281ef063e07847c34fad863a3e9a7d0c09d01363e824ccc9990eb50c0e04e809b06160c0a7d0c309060526662d28999206621144d9809f013a3e847d685ff0b923eda819c5a50bfe032401592b50b39266633585491331409e06580c70a3d409606480c7013a026c15d8354a03b006401581ef1f16219c44981e110bd3b5e2738ed6984330846f4500b848e01ca14dc03300620a6a592c54116493e6e28783b3232524e62f289389aaf1a443358d5684930c2c124826b23ee063c06c4f718d3a261e2d489869e9314245774e6b957a141c55d4da1813a027c6d04e678772428271ec54703ca3a9a69acdaf1a6a3c4a719c3e31ce93896328865509e134d61f18efc98a71a942224b919a6a07845c84c41963207845364bf98cba48449034bbd968a) (ReplayFast.packedGroup 6 0xcfe07e809302ee034c03a40b181aa030406980cd1e4202c412f82651fe63fdc0e68f070326063c7f68fe91fd6054419f8fef007a08344a68539854e081219fd1fd067e470a09cc0e50271073e0cb9002826307347f98095038a3fbc7f4853904ea400c0cb81b71b7216bc36381cf1ffa04c47ff41cf818a07340e7854d0dc6355c0b546e38bbe0e42363cfef1fd2400c0db802b004a007406c84571ffe3ff409891cf1e4104c61bd8065007a39a40a2878702621b1a2d7c1cd1fe607147f7802b004a05244dc4539839a3fcc0e28fef0056009412f900713720e6612f8149200d03de1378ff2809b03c402691ce81bb03743d0870c809b3fa40448fed0dc6401401b804d009e22ac2bb8ff505763fdc7fc90051ffe0fb404480f104d2022c07b84091ff6112c1ba83c50f0e1e0c1cc40f79ffe3fb4802801900d6400420a852302a616541e78a4710a2401c06c8539089a064407b8fea87a70f8c072844b00ca09a470c8feb0126160c1e2900725d20f4c1648ff704ca060497643d3840a00bc9b640ef81e60f4a044c08901de3fec4d98721200902260778ffb136640140448fef0b5e3ffa077c75901de3fd404584091e4a0dbc160922505c91d667f889b3200a03bc3ec90070842022c8e78fef07aa013c10488ab0eb11c86390898920011c864d9900501de022c0448fff08123fbc3908ffa8fb3019c4d9899520091c8649a898912b104f60c18061055604f4976930b0def4c4c0078200827b0024005813c8dc705ec0be8fe905923fda0a4c0c50182030c05e81490b632e4479041498b2a3fec2c1900501b600f41f4820d00fa1b6c7ff81490377112c2268ffb034b1654803414981e63fb47ff80db018a030496092a7007a02546de8db903763fec1f187f31342004437087210b6202d412e825f1fee401c2c6859302923fa40a8813720060a9c35c8c6d0a3a0d5c29081a482930b240a48109277116c602f881306563fa40bc817d1fd63fdc1648eec837703cc7f68fff018a00f42c4900507f626840eb86db0dc61b9495687d90f4206ec7f88589200a08341fd85b10dee22ac2009000837706ec12d820703f531be1b18c6c986b065c6684c299fea4adc7f74b9180ce03c406c4b83812a0974976495f889211347fe9003200e027c4af4b7f870e3bea3cecff5057e3fa209ac611200d029e8018e151ff203c407384490386473c800801b014e1e74974813526d63fa250dce191fd528360a48fe8937b47ac06280869373368c80149b381de16ec04549b186de3fd24d5c3751ff124d61ba89670896158449a45af841a16bc79049a181ca01f249ac935078916be2d78067132b0064391c95f200516be4c490010e463fe41ba8967200e3bbc3c684210fb222ac2d7867126b23fd24c4c5a501de0ef425c8989082a022a4c4c04f23a1259e1f183df07ae3c844acd0010e463fe24a2c2bf1fe924d699785b085f30f541f082f88e7f097c39f46f988ae0e422f7c2bb1fe90be61c58ffa84970be4356824b0df2171430685ef200d24a604a8de6914f0a9c44dcff31dd23faa429c3e3120d20ee0c59002901311347ff457f8b8a17c228dc00100164b220a0c44b1ffd01c622981bf012a098c0318e1b078a1e1c3c692e9250e2024153807107364bb2038c0e300e23fb479380f502810e6e0bb814682eb05d4802820908423fba0bac86707aa38547fc840b1ff620ec1ba88a71c2a3fe4078809504c6018c404845306ea0a9c1cd8fed1fea05d47fb808b07aa0f1428d8ffe8af315fc2bc482d905a3f141f1917c905b0f5c1ee8fd886331a2c18c482589c2136c51747ed9392273c26889d48fcb32ac67a831319a51e7e3cf8c75063e32d23cfc31d062e31aa378d0e91ee6055484946eb94363212182c30b06090fde4de8a79022e29ba18cc68d0d1e333210dc2e9043d03de073806102a6148c1fb846b0f3a1e6c3cf92d106561c843f28319105900e613f8039126203dc352865104fe1bc416e8e5104361fb44b3421b84fe194437882dd01ee39441cd8e17043637d40338d79095e3afc766818b0dd51bc6328827f05ca03dc3528e510de23b243f6c7230e33059422246f1843637d407b8e5100ce25146bc936901ee394431586311c2e0b4425781891d7e3b34375c45b1341086e4a2821a8a33013c22240f781ee00e413f8519126103de0cd894504fe03dc32a88250d4a1944172842112c63b2429d89351cd91466352816524ee111209dc17b095e04ea10dc655104903de01c827f1261037622580a6807703dc96540398ca209fc172803b013200e44a286510caa09ec13f80dd26ea258c9b48e17043624d42778ec884371464290814d007a1a94762821b1d9214d44ac91c7089601b475f45198a42053401e84471d8a2564764821b8a623b3206ec03b0072251432a827f26ea39444b18157132900ee13f80dd0e32039401d88530e32039401d8039007a194432a827f046e0b9406e80a30dd64ba4986807d041a081c7688e8f0c22146476a85bb1d7e11344c483c9099a4f8a01dc65104fe086c32883d50caa09fc1fc82e527c500e64dc8a0d007626e413f80dd0e3226e4506865324c200e44a286a5050209ec13f8237088a03943288655248a1fb437882e52502258c3d0814d08ce385c22383d290a708dc922471984fe194410dc2e51d89037632882e51ba5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8d622385971fe2018c0838feb012605249a287c308ce401c2eb84570afe00bc01382348baf041c7f580930292111c2cb8ff100c64bb497480c500363ff4801845b1ff63ffc1bd8e69078a3c841ea808688a3114423384510d92041c7f583110b2e3fc40858109005200bc0078dbd1b7216442bc8ffb200a16c43058ff30bae400a305c181029200c40df82e9125235ec22787251ffa4bd419185c5043d16c6007820b0b61175e30585d70c8e1ad428f445188a21b260728ffe88a3003c228866f028d114680381071fd6060418885971fe2018c0858109029200c40178dbd1b72191c2a4860b1fe606fc1748451043e17247fe91dd20051146049814925ea4d6c22984511ff647e47fe460b846a4cac1174597928a1b2212cc58f0b2e191a0a4c259200e052400786090c161b1e28f900284b31b1c12c802f040a09947fb85ef0d8d1b26017820482931b1c12c802f040a1b1c0a4900704ca0e420a4c4670d8e09640118029005e003c06c86c9046a3fcc12e8ff7029230a2364c02900461b1c018801b1b7a36e414c86c90dc716349e546c9806200a4011801b05321b1c007810f060e33448014307a6561b7418346c79fe209847fb86c704c6401c61a90028d8f3fc413185afa00e119e22f900285f317247f9425f805e003c506844d01ca01842d786c71fe207342c48ff3200a025412f934506561f0c3cd85f10b923ff417c84668d8f16bc07281b70056009400782630d8e025404b8ff31ffa099c0e384551fde2e4406c8f2101e6081c7f681fb02a24ab436d86868d8f098c030844d01ca06dc00792ed268a4c4c3e1820105563fd47fb826b06bd17ce1a986ad0be516be015802502f6060c8018fed1fee148e22d8ede88db0a4c6988d5a8023060c986806101ca2e0c7f986db254e049c0048011065609847f8852308da3c82291c26f0b06013219fc18300c203940a8800307a61b6c98692a7258204dc0048011067d11b62ca87f31ff50f4e072807b07c60fec7fd85892009000e0c1806101ca00040038003026e1c34968878f067f1fcc7fd8595200e113413292ec85873fdc0c18fe90302286a0d1c00f028505de7fc8ffb06ea112c032809f07aa0394007845703463fb40bb806701e22e44743826b1fe63fdc0be88af170505de04f8177200e068c7f68ffb1ff20f54790841904370dd4225806501ca387c1e281510f1e3fd47f483d3109638647f882bd1fd6098c7fb809311dd068e007808901e6105c29889b1036505de22b800f04da2e4481540dd852a042c16140b187aa148c072846c801f02c4790800f07aa03747fd80d50182068a058c00f1ffe03747fd80d507f20fbc3909000801f3ffc07280dd1ff602c47f8800f089a401c80181771e421b1c10581d18b0240120c2c7f71ff105de7ff800f08923ff406e8ffb02ee4004204838a82ef02c47f88fff2006065c7fb81951fd2062c7f681911e06039429181531c26363c386400f8d920cfc79081851fda16bc0588ff100c63ffc07281d102ee0984976931301ba3fec1558201001e086c965859382a640020e8c09303a10cfe0c28fed1ffe03940588ff1067e024c00080091fd606340c78fe91fee054440d8e12867f3ffc07280b11fe20cfc802820b0d8e400a19fc1351ffe039406e8ffb01623fc4031817701aa0cfc13192ed261a1fdc7fc8413870636220c2cfff01ca02c47f881770eb2061c0c281891e423fa47f58f031fee024c13082ab067e4b2a0e7c1352009039607280e7082503762d78fff089602c47f8806302ee0374800883b1fda039c801819703223fdc7f58f0304c20aac04992ed25964ba40a88f210e6e04ee1ea840f0b2503767ff844b01623fc425780dd1fda1d640c281891e423fac7fb80e50ddd03767ff80e701ba054c0588ff10276073c37147378182022a390c4011ff11b1e0588ff102ee06540cb818b1fd21b1c7fb46e385563fda363c8371fd9104e7f680891e410e462f78ff68437035406084090347068c04340b18182034c1c880b12666086c3ce439184363fa406080d3067e3c848e7801d128a081210dc41304363c841c880b0882703040698205003a104c8e7833f1e41104e0698205003a03048e780b0843702247f680c10d8e160c2c490071ff6086c0a9808b0826400210dc2a701123fb47ff80e704361b260e78ff68d8f049c02640b18b5e400c0cb818b01623fb219fc33f02a216be7f481952005164e4d583c48723054419fc83b1fd902c605890051e42038c7fb817701a6017c19f82a7130609bc7f78ff30b12160c7fd900708a62e0c986888107c63ffa19fc0b1200a3c840718ff70c22401c10d85891ff5086e0bb826508a6400c0c88feb1e06024c96540b19e42038c06980b1200e086c1068fef130616541538ffb07d2400c0c88feb11a61c348f4878f0dc201ec00387f31ffd086e05890071e42038c7fb80d501a636f46dc833f054e47f47f7803d040a09bc03c85930b2a06dc7f986db24a63fec12e87371c563ff480183910322171410d8fea867f02c48038f2101c616547fd83e900fe400c36d81912582234c7f540b19e42038c05881d19fd6064480140b1816205dc790809303a23fec22983e90d920cfc10681c51fdd074604980b101aa17ac7908dbd1b7216bc0e881c5039a3fbc10685971026494c22886e31ff916be0588f211012) (ReplayFast.packedGroup 6 0x400c1558013809a0434803811108be018c7f4814901ea4b2c03092ed26264ba40008ff100fa3fec0148815040216c400981b9200a0f147f7807723f63c82086c04d00023fc403e8ffb00c63fa4030814900ea4bb497493130402004c0dc83c51fde3ffc1f184211e4101d603e80010bd6400c01880230052003c04a80971fe63ff422b832301b205ac2ed81a0809b00047f880631fd201840a482671fe6025493e8806800309a40008fff00fa3fec0318fe901ea00bc0268f2107c60f243c591e9040a0a9c984839080033ffc801807d1ff6018c7f48149095e4004000812d009a3c840a88fed0a6205d40a28ffc80030004790804d81663fac08780630062006c0118029005e36f46dc820516c215f4026400180c63fa47ff86c9029203d4017800100ea060c7fb802f021905d622b91d2800301f47fd83e32006003c04b80011ffa01ec22b86e50a2e1e8471641118062025404b8ff302223ff209dd00102764712088c4590bb20c8a006ce3b001a0f2a059c111200e02cc7f880631fd205fc049807d1ff6052407a80230052003c13686c902ea03645c880f31e423fb47ff815108963fd49659003054e0aac6378ff682eb16bc088c11101663fc40318fe904d63fdc15586c902e9044636480631fd202cc7f881751fea0aac7fb807d1ff6114c0bf8149012601849a287c30222003c1af417580fa3fec22980631fd205fc0a4809300c21bf43c79345250e02cc7f880f525962054100801303720f147f783d500ee1c9c790411180fa3fec22980b31fe2018c0b18fe902fe024c030814901ea36dc6dd82a7052a044423786c9268a1bf4965930b102a4a1c3c784b30402004c0dc81c1078a1cbc7ff807707c2084a059c02f016609d4086c5ef040902ce36480b3200a15f42c181b300fa3fec803845300c6058c9e98fe902fe024c030814901ea00c400d8023005200bc6de8db90dfa4c2c3c784af200640043cc81c31ffe0a545b082d11e42467c33e8e6909e23ff4206817681673fdc03e8ffb0282018c03e81630b4a02cc13b86c91fd205fc0498ffb00c2052400793450dfa0c843c781812006117c7ff83e1078a0dec7fe810d0d5a147a086ce35065a3fcc17385d91fc502ce9e980c70b321904088407d80fa018c7f48023005205d47f882ab1fee02cc0bd90030a463fb2059c0631fd201f40ba8ff11fea0aac7fb810d1e4202cc1538061029200c400d80230052003c6de8db904d60d8c7ff835306960394356866b0532061410590050af616043239007021e3fac0498708830b00c40318fe900fa0aac7fb814901660434790826b054e003c7fa836306963ffc072835300c224a47f98ee91fd6024c40b931f268a06e41ea87c31fde092c8f54175836601f2086c07d054e018c7f4802f02ea04347fb417582ea008c014800f079e03c413580d882eb00c400d89bc821b0aac3cc8ff0816701f415380631fd23ffc2269007200602cc7f882ab1fee31bc7fa410b82a23fb203ec07d0163116c801407d806247ac03e80b11fe102ce22681a48163042c086407d81623c840ba91e90dc21c2c943807d01660432058c1750e1a1e8404484091fda3ffc058900080fb0f54031814900fa082c802840708063c740c28ffe80fb01f400281f882eb05d405b810c82eb08d47fb80631fd203d40118029026e05d479081511dbe3fb211ac0631fd203d40118183026e05d479081511fda3ffc4af810c843f082c28d881482eb022420485931fd904360318fe900c20524086826904d6099c7f88ff71fe6060c04a81750d924bb2086c0631fd2052407a80230052003c6de8db901b22e4406d80f31ffe3c847f6815102f604dc96591e9012600043708feb00f6043408783fb073506ce1348181805e14e20bcc0f30b023fb480281510b6237aa0bad313100d042e2ca8809200d041e0d98fec80c708d4031826d200d018e0bc8235020e3fac049810b021205246de8db904ce09a47f98ff103021c946bd81751e42082c80285791fe2018c22986c926b506060838feb046a09ac7fb82671fe60ba41348ff1037e035c0a4803125ea087c2e285c9089d05e611a80d7020e3fac011802902f206047f68edf1fed08d60148235059611421cdc58520090b2e16590071012041c7f581790b2e3fc403181071fd6024c0a480290046003c11a80d901b64d143e1839b1ffa0b2c80380310afe0c8a2c8c967120e3c821cdc39b0d5a0b2c80380290046003c11a80d901b6165c7f88063020e3fac0a4905d02f211460778fec8737003c11a86c6859736e46de800f020e042408584511fee175c1658ffd0b220e6c7fd42cb8baa176416586468baf08d40858109006236f46dc85911ff60e6c227c3231ff90e6e1cd80290046003c11a80d901b611447fb85971fe2041c7f58149089e175c0bc8fed01123c5c4b387951e41175e0498815054e2ada1cdc029046a165c7f8810b021236f46dc85b1200a0e6c2bcc5851ff50e6e0148023001e08d406c80db08a23fdc2cb8ff100c6041c7f58093029200c41cd900708a62e4476f8f211fda3ffc0bc8ff5268a051415e83630f863ff489286ad0bea1714191439b8052165c7f882350b62401408581091b7a36e42bc43558baa0c8a165c6b705960d5211ac4511fee041c08480c50d9208d47fa8dc506c623b211ac4511fee08d47fa82bd0735)) (q (ReplayFast.packedGroup 6 0x3ffc7f68ffb02620f0a003c0051fe202240068fe900ea3c8400381511fea3fb415d8c72800f02240048001012a024c03d4005800a3fbc0dc80071bf200147f780751e4200f4003800d1fd2018406d80c500f23c740a88fed1e2e029c03e80cf1ff10016003800d1fd2018405f80751e42000401f81511fda3c5c00586db014e3fe4002872d26261e3c0098095012e3fcc0ff8ffc802701d47908061001a3fa40a88fed1e2e029c7fc8f1d01b6017c9768013200636ac7fd83e31ae601f2002c00700c200347f480751e4200fc0a88fed1e2e002c36d80a71ff2016c0fd80751e42029c7fc8061017e02f400081b7000a00d403e83831ff5002e04480751e4200347f4803f1fea05447f68365000e018406d805f00024ab4005832b00e205fc414807b9fd6475c7f9400b812a024c0058ff31fd60f040fc403f800e02240068fe900c2036c03a8f2101e63fb40bd8deb1fea0a9c1b18009012a024c44d4009801a3fa403080f31fda05ec7ff80db018a01d4790805f06564ae436d803f00fe02c40728ff8800f02240068fe900c2036c06280c3017a01d4790805f0b62081c8028fef1fea03cc1b18fff1fda05440bd800906564bb436d92e90fee01ec7fc80070fe6104c7fd4009801a3fa403080f31fda05ec03a8f2102a2025404988a7001101ee03080db018a01d479087f700f63fe41fc80e587c64004067c4011ff502260068fe900c2036c03a8f2100be3fdc0c180f31fda05440448ff10556033a044c0891fee02ce03a8f2123fa3fbc01e8061001a3fa40798fed02a23ffc0c180db00be09bc7f98b83261a0f4a044c0b31fe23ffc03080751e4203cc04440b3854e00347f48ff70306018406d80751e42017c05980cf918626a41058fef200a002497686f7259500260308fff001a3fa406d80751e4202540048ff3026e07b48f48ff90dc21fda059c00d1fd2018403a8f2102a203cc7f640b187f2057403f40a7807e0fbc4d04071854e0004007812b1419004e000800f025a004a030c061200a01c405385891fe1029e7ff807100da003c05880a7089a11248038ffd04da027c06c40a780c2401409a80b31fe6096c7ff80e500ea3c8402f80f5012a4bb49898807054e02c4038806d0002003c0678ffd013e036413580a71fed033e0598ff304b63ffc07280751e42017c06780f5816202cc7f981bf1fea01c40368061200a003c05b82c304d60d8c06c8611050a027c80382371ffa172439f40b1816201c2067c5c9012a40fa059c07100da003c0588e8680e33fec03a8f211ffe03941f1844b00e202cc7fe40a785562832038c0cf001e027c9b78ff11ffe3fec030900500ea3c84308900704c6029c1038fef00e209fc678921680e301d47908061200a18448038fff04c6029c1038fef1b7a36e403886ab049e07ac2b6844480e301d47908263014e081c7f780f51fe6400c22583e301ca0184802800f086a3fe41ba8e1f00e23c74296821b020d03d6133921c819f3fec2238fff01ea01d479083e301ca02ce3c28e68814f01d479080e510a502260268fec80fb0f8c4d0406180ea3c84030806d00d63fc410580690b4a211c044866f05a601a47f480751e42003c03e883481133fd4030808900da01ac2d2859d019e003c637836325de0d4a044c0751e4201ac7f8820b00da3fec3648ff704c205040534061803201d47908001001e36f46dc8089041608347f88fef1fea4dbc8fe81c50582111c15b86c916fe3fe40598ffb1c3e01849bc8fec8167115421f40898112401c00c85a500ea3c84007810b1fe2167413180b301b21b241358ff7021a00347f481830556202410f410d80ea3c841fa83fd1ff240046d590028217022480380190b4a003c9b7810d1ff6031c7ff80751e420fa400c80011b7a36e4072810b1fde47f40e2866f16fe3fe4031803f0f1e1b944d0410d888e00041e88fff021a00dc8f3820304bd043603a8f211ffe0fec0728f091341042e03a8f21007a38ac07acffd08ae400a059c26300ea3c8422386c9014e02c47fd40a787d21e52044c019001e09b423380d880fb4de40854075801e019c03a9005003201f480380f104da180406c404f809e473a03ec5eb0c2601d64338e151ffe02247f6840b1ff6029c80181771ff9018e22583d7194901860a8879c809b3fd415382bf05763fa419f8ff68053150c2ba401382863fa2006c1a3000301f47fd81411ffe00040068fec800300a401180010e46401a006c001200e0444364801300fa3fec0318fe900c2052407a801b02f60f0c0b392ed1e42054c974813a80031b24009807d1ff6018c7f4801b1ffe00047f683c323fe3c82000c00d009a400c0118fff0026018c7f480011fe21b240a4807d1ff604f47fb80290112471c1b389671e42115c8e68eeb040e3ff43c68fef0f86091417c85f0801b3ffc03e8ffb00023fc4364801300c63fa40a4800d02f63fb40448590809b004c0008ff100c63fa40a486c9027a09ac7fb40138d9201f47fd80631fd212bc800900301663fac0118029002605ec0c18fed1fee14c402691c706ce4c62026c5310186035c208833b1d51004e0268ff704d6004c0888075200d004e0318fe900263fd4153804d1fee400c0308149001e1bf43b98c6f06c617cc803401380fa3fec0318fe9095e40040099002809b01f47fd80631fd212bc80080011fe2) (q (ReplayFast.packedGroup 6 0x32fa0ccc30905fd049e23a876f1d6e12dc0b1819b024e06622facb371696077c0f08bc28be717cc2fa8a0b097e28122fac4c109b2326a2f9ca031912133464844c79896344c2638a268bdf143422080ed0ba904a61138128826f17a40ef81368baf312c5208d0b09ba35022eac44105aa10f22c8cc0117fa179c6b5421f86160c3457f8a9d15aa2b142d88b17043e2b949c6922d14d62c7c2f581e10cbe336a10fc5b1162e087c5798aff153a0c2c56285d5218a16443d645d5843e17265798507161116c612790f2880f255428b421f843e101c58b4347868e181a2d7c4810239101e54e8a6b03c20c2c562828b080e2c6c2cbc2471221101e3548e1d072a101a10fc6a90d4e1a8c1d9821f1b0611122c9c9710c823a9a2c8c7531b3a29aa2c2cad5162206744ea457f8d1a1a3c60c442d8c9610b2067c6a9019d115622a87fa8af7135433c42ad8c920ab22bccb1309a22bd229cccef16310f462d386d507a1148e582851b83c2298a265c53d0fe112d657a84d515cd12ce4428af4895f12bc2d485ad19b912be5b78b7488cf01b420d895a84eb01f413a82e8886710cc228c45115ae0c7c55144558f4a11da229cd8d13a90bb618982ec88a30c5c1898ab4889f41244b5909e88930a2c1c6c1e10719104e52385e51491104651885e51465103602490910889101e1298444880702b408e42c185822c3a1fec9c71592067456f43f38f3e1f921ecc47509690f4e32e86591939088625e822087a314245df43cb8cbe1aba1e4c3e110e10f16185891e878716a45ea432b81a60caa119c50b046508c62dc82308783143c9ca439f8a1e3b5a1cdc54912750e66048883c87231934314438d8bca4dfa1bdc64f1a510d7e32f92128697179c9c1433f8bd23602195c33b254107de0fb8a34864302a485742fd87060e3425542fb8716110217cc6490c9e314202bc057248d0ba631b8826859718041e791ec80f701ec41683e707be0f647e1407b80f60b2c1f983eb1f950b2e8ba83f91f8101ee03d917685871b148ae42c193a6067456942ab8a1e39f211ac313046909ce2ff891884db04bc12d42638cce317c9a487c704ee260a12fc46f216601f212dc31f051e215a110c5090441092e10181d4846b0a3c919423389ca129a10fc5411d4d086e3248d44841313349d9407b80f6461a100c5b5214507c602d81f083ff05f440c41fb8c1238820fcc3a91d5d07de0fb84c917b907de0fb84cd09b233ea0fbca1d097e287a0f6c2fd144233f451784cb1a39074628784a482bb128c0ae41cf8c9a3a420e3c65d0383192496941bf83c206da0ddc68f051e1fc20dbc64f0fea1a7c3e98753036d06e62f481e30f9e492c0dbce0d0ac906ce29e8617253e177a0d2c64f2709068e4bb8e8c8343142432787a6833f136c7464185862e1db20c0c0331f7105fe266896882f7045c5654179851635f20bbc0f3033d05d63358df282cf0ea42bb40bd88ae02f20aec0590dd20eea0adc38f23d5055601780331d320eea0a9c323087d053e2fc891882931704730413984c2081c09c4145970a16a468c41418bc610dc12b413d806608b411982730a51036e0f080db054904ee2688d26826f1f5c2b241358a2a04c60cb875a825b089c18582568257143c6b841118c9e46fa086c10d0222442c1058f8e822308341048f9c821b44bc7f282072291042e2fb8848820f17f42fd40f7876a0df207ac61d236503ae2fb922c81cb196c57b40dba462159a067c445088202f61c2832281731b7462d40b78062007c08e40b5822e2a5a059caeb022e2a52058c1f70162136426f8d1c816307dc6a081f709a6348a053d0b720d205347d7408983224dea03fd3db00fe40a40ad8f5680ff05540a78f3c80fb18dc32282d080f720b41f78fcc80f319a403ace1905a101c643486f080c30e9c473405f875a12a4026c6411d5d00fe23a80ea806f1d34745401384560e7c6e44011863e0a3c09784cd0dad003e10b8920801b16a45cb400b8b4e15aa004cba91ac9001e0cb851c800b047c9494003820205ba000c001054e002c7f8800500c247f47f7839901ed00060058ff1000a01840018ff700023fcc1cc8c288003000c7fb800b1fe200240068fe900ea3c840038fed02a2018406d8001039a475c7f5894d006e00f47f7824503d1000e0308fff00163fc4004800d1fd201d479080071fda054400280b9016a036c1328003200e01e436d80112211002e7fa800d1fd201d479080071fda054403080db00163fbc34386e50f4200141308ff704c6401c7ff80b9018a003c308900507f611ac801852118e1002e00282611fee0d8c12d8ff304c6401c0308fff001200347f480751e42001c7f6815101b6030c00791c3048a071c17d822f1fd618442fc900506a60fec153807f251e234a004c00500c2031406180bd00123fc413185b1039d00260038fed000a02e403a8f2100123fdc7ff804d0165002600280b90011001e0798060800b001c00281411ff602dc0068fe900c2036c06280c3017a01d479080f310123ffc7f69007037605448018ff11fea31bc7fb800b1185001e00281411ff602dc0068fe900c2036c06280c3017a01d479082a7000e3fc47ff844d02f2401a005c5b103a1001e0dd8ffe800b02240028ff1000e00262f7800d1fd2018406d80c300ea3c8410292691fde083480280f30b12) (ReplayFast.packedGroup 6 0x1fce6a385a9173517b63f9867105ca13cc62585ec8fe71e8425c91650bd617fc21181448fcb0b9416881950a3d1f66148897900eb01d4183454b8b3a166c22d854a869f1e9c3ec85a9069d1f665be84bf16f51f1e00f91c48bdb06bc87484af0efa16a42d685ed1a2105160a285ad0f8d1f5e01c90308f8f169c5d6417782ee4f9a3e1c6710f4e364c2d489988f4f16b42d384d517191e8600c85a526721cbc17a479f8cb21414779479d89c234323cdc79b13ea133461c479b897e13644fb45618f2a1584580479588f2118436245618cb62c6457a87750ac11e4630083cf0b3915563478471097e192481685550ff5158633b9141252a1fec2b0862720d91556925828b0f1215543f8478da5be117c48c4711899a12fc51846c98a0e2c12363c6890d1635b22fecf49161917763638ad885bf2b94008c2df080e2ae44e3801115b506ee23981ba880f03e4573434f929633fa16fc0f9190e320c16f8c668047136401141ad825e06b2180c26f18c10b7e60383c316a10ac61a78ad885471b2471041fb9caa1954348850f109d03e64c580f882ff17e418d9234811317e472a83c70c7218d4044830081f32b9407c817f06120b7a0bfcadd02fe09cc07c417f880e05fc5708115154a29dc56f8a8f0a0a357a0bfcae101f20ac40bf82730bfa07ec63f82a3185e0a3c0f1829f0e924c1c3ad8311279e343a151c6550a1647cc2fc866b0a920a8c48641fb8caa142c8f98a7682ff03e41398ae10bfa195407c850b23e629dc55281fb0c9204545478adb02fe2b8c23a871083f717f4285865501f247cc53b8aa50bf2192408a8a8f15b605fc23a81fa856332f460b85fd1976195407c850b23e62b8423a82b104e61772158cbd103c6192408a85f9029e319c0fdc2b10a7a07ea2eec649022a32ec5e88cbd182e3304633847503c61c42203c6910bfa03e418685fa85bf0b7c2fe4135a5de04d4203431b8a22177207cc0f9138d0b7e34885fa81f303e4572878b15c103e618d90db15ca2b8456480f9035e0ff456f878d0cda0b7c3c7c4f321d11e3608a934d0bca066c5718e5b1e690c6e08a8ae515c22b6c32d84cd1a9a17a42f28a7706362b8a3c5ca8f1ee229720fdc1fb0cd60a8a3c3c50515b91b0e28786550c8e4ddc24d843c8d831b040c486c28357031406a81aa8f0b07740ef8c328f070a2c1a5476f8672232c19e45138a261afa39fc73f167d1d6668b8a23099a34223a5c3950b433d442d0473f83c62c9a05fc663017d0a6e14d815a8e6f144c370c2830dd218149d046db866a1b848f245fd8db62b6200bc0170bf9114600b84508137005c04d4057802e015a397c0171b09004e00b801282ab005c0aa4107802e041a396c01716fd092600b82488e4b005c5b04723802e2102390c0171f750cf600b833c8c0b005c302470d802e3d82385c017196d0a6600b82988e13005c74c46fd802e3a1a37bc01723451bc600b8ede8ddf005c74046e9802e485a06cc01701b100d600b80348dcb005c8cf46e19cca1af236dc98b138e0d3c572928b151d1b5e809895c8dab179457146c98716168a363c50915bd17b60ce8a228bbb005c95885131d01175e057801f23b916f62f485e517c1131e2a493d8869f141c56e431b8d2200e48d6854920150a8e1c593d8837706ec2ab871c83a3005c6f98e80833716949c9417f951e078c57041398236191a090c54300e5046e00b85ec822b1a3456e40898112177207cc4c70bad01b62d28bb480d71a348de4069802e02649ba8035233e0e840e8406784064ec202ed2750545009623881ce802f216c00b88768047045c1bf401780ba01a413f850d00d216f403580670046005c01281e9023a03e4036889709c60da44669021118237b48d640f9802e008c08e802503d201a42de85c1118203e44668ded1bb6413207cc0690b7a19541b686c4819b13a434140bf825e0a24700406980d202fc99d8f9705ea017205fc05d00d221dc6fe806c814f0a2491e406d80da019c20d407f89de43a2034c82f019a02fc03480670046005c03f8485024206ac949407f81f20f541a7806d00d601a40338023002e05fc08d88f7024220ac03f92930972066c0538975234a1fec402924b0efe0d6c18882cd123a41bc7a9812f0636045485a8f57215a112c09c411b823603e20bfc0f926ce25fc08dc11b09c6017208dc0cd017e01a403381ab00e103e6479817f26ce25bc42186c7022603e4035806900ce01c425c89690cb6046c94a893305124b9448d417fa6ce25bc07c834f0336210c364891b02fe4d4c8d046c980d201ac166831101f21d2c4b446c780d2019c9498842869f256c2dd834f00da019c00b8025212e07ba1a7c34f00d6019c44b88ac8a6b11c497044678a1614d21a7c6c708ce0d3a363c52100b9119e172895b00ce170c27484668d8b142c41943c987923f749ae918a818f190c31c863f0c8a167c9b280c687931e441e48fd08d6f0ecc28792028d6b17ac68d45478d3a406a0e2c547038a15c2357c28b24961e243f881d70a7a15c22e5d2e71d8e172a343cb2f1779026e04d908e88d31f1c1dd40a3814611a2314c091012e403a1e9c65b07a5028e98e80a28c17138c28584ac8bfb467c25540b181621fb20b8c1710a7507660ec853a8aa31a243478cd6844b154411285de88a302746da44338866114456345fb8caa)))) (q (q (ReplayFast.packedGroup 6 0x9fc0a2834f039343cc671805b0b4a06661848e3926be07243ff8199066605ba1ceccd50c920e74558434f8b5a1354002814512ca338c87981d714ae16941a785ef0c2610dc3008e30873b29c42f38aa114e2085c91486231ce10e261d183230bdd0d3e7a98a9b16422d2c59d92c5168905160cd834f028a0e241dc827f074a0e721dcc145077200142d385a916a20f4c33b88050efe169c9d68ac8877309fc1c4c00507720e246418bdf170230cc3c28f52874b0e942574389877200141e985ad071227821dcc5a7075f16a452e43a59d1a0c74369439d800a2d642d68c82871316b42d387a707122d1c5c68289252d0e260028b510b4e2d6219bc3b30aed0ba61d19208826715049a483831f710016099896500090b261d282c885a70ecc90442cfa3f21052164c541077203f2163c54303f104ce0029011026506c628580d508be06c2099c00519ce04ca162c3e907c23d1a09fc27f0c26194c67190f30c0216c41d191ad027e322a099c1330ce2097e27887a084a31a3c66342039d2a1242099c133202200120eacfb120d6055c87441978e4e42442bb419387663b3c4b841778aee0e8c38441338ce200140998ce3076613ac6978515035e440c3be85ad07f904fe34a86a10e764a142208251206104ce67190f300b6150433785a507463ee41018e40824f19b41a485128097184c02585ee81ff1c4467b8d1e809717ac97b400982661782002c005023e0022002c0050096002205ec6010dd1012e2d286130c02012c19b827f0032143c05e926f088902f628786550cde016424f83a1124e1c2c6ed86e3059d012e00c86e88013001400c85a504fe1f8c9ab86130506180406c80090a1a069c29b8ceb0bae17ba004c0050b4a1f8c13f8071000a169430985eb001209cc02581450f86108a025c0050b4a4d5c14180190c26180406c833704fe07ac3f180090ce2012a05cc5e51665012e33780190b4a13bc9da83cd0b2a11ac1d5870b00960b5c09f803481031fdc6a640098cde169400488e706fa184c31e86410c8a1f8c361404b8a9a012a038c291065e01c2004c0050b4a09fc3f18009017a143c14185d48013002484880050caa02042338c4b085645b42878dda8103169400287e304fe12841d086130506180419185d480eb14dc0d3817680e346d47718e190171012e1018067080a0752004c009000a0cdc00c85a5149e1ba2004c06100121954337804b0f960df4916863d0c8a17dc9bb404b8caa19bc00c85a5073a0ebc24d870b0c8e293c49340098c820e9c1be4005800a45942ff85ed0012180428f818b0d8a1452004c6710bda00148b285ff0fee180c30085eb05ca195433780190b4a00241888071009601d4101858d058a020409386e501fe2032093c0190dc640c40fe816508421d7a040c655003216941a880d90d2a191c37283af0102106203ac04b003217b4002867122ca1804301807100120c442ff87f70bd60b942d2884d1bbe03fc078841a8097006433785ed000a19c48b286010c0601c400483110bfe1fdc2f582e50b4a0f342ca858b00ea46a46ef82d305d21c2c02580ff897219dc63c880510121c041c440758d2a0a444db4009803219bc2f680050ce245942fb82e5032601d42ca82030bfe1fdc2f585a500121b9440684b90cee0b243fc87af04bd002633785ed000a19c48b286010c0601c40c985f705ca01d42ca858d0bfe1fdc2f580ff05a218fc14a8197097219dc16487fb0ff2200c3dc87af0f92108c2878009058e049c3e88d58858f006406c83212129065e32a80190b4a1054406839d0e4903fe32a82c70dc61a8449381fd01fe12aa0c9c6710bda00148b285f70c020b9433785a5059e211c1e6819280970ebc025841c83270c8c3e540fd8caa1b943924071a5de1e52025c04b095100362e6881c800f001c00685a9260900365c384c51715001e8ed84bf09a20032002c5ed0cde19c42d28005000e18041e787910b3213bc0c94007832e00142f686710032169429680b109de001c16382b7058a42e43ad851d0182062c0c890d7012603f48b393b5056e43a407382c522a20b1c85c8183054e0f342ca870b22e2113413292cb00e2052c025906a800f001433881970b4a001c337875b0fc914b60cb80050ce216942968007a726001a296c75b0a3a0654896446b883a05940a942c98fe6204c63c8317199216a45b24197800a19c405884ef05ca45b20c9c58f083620348ff40058bda45942ff87f70bee180c30085eb0a420f5433786710b4a0b940c982030b2a15843d084b90a5a14c421187f3000a33e49c381970fca18fc14a82c70d56222c164846b24ee472a235c41925024a4a164ca37149a28442aa8a00832f394475d8ebf1d8a3a8c0be806501ce112c235809504ba1b32002c01900ea0b240cb8b91000a275a2b0d1650bee180c30085610a1a18c431f85370d56489c12980ce8fef19643fb45618a1a00648b286010c0619c4172866f0a6e158407782d08ac30064378853680eb0a4403a41938ce20b948b286030bfe064c14882950ac24e1c166819519c915868b285ff0c0619c4172819305220a54286853720fa4da416641938ce20b948b286030c0217fc2f585ed0cde006416782d30622064c0a188b50f422e4425c889318f215845a5481396e216a4674480996f216a467a4807967a16a461147f78cb6) (ReplayFast.packedGroup 6 0x1fe03f8007069e061c24480070cba19cc402877f0809009e8ee8026880b4eb44b28a9e830f119c20a867105c6122420289bf091219c427881871525101624486530cba19cc3fc87550a1639f420244898cba19cc3fd924b25d511ae0eb8f9a82f727140bd8a1288cf197433987fb2496296c5468e8b14e910560d7867105c643cc0eb846717f21052233d0f303ae197433987fb2496481c546441586f61e3a201c5c11da6194c879824f23590d3e808807e82cf17040b343338b8213ca11ac50b10c6119c1998eca80ff197400386730ff6492c1a7807f046a24248378a98846b2a6432e86730ff6492c90384650cba19cc32a87f90eaa100c2858e7d0469100e32e8673100a1dfc1d2835c866749dc0fe407f800e197433987fb0f9e38bc1a7840308ca19c417180070cba19cc3fd87cf1c5e0ccc03f92e7072a17943458f5f0a06472c0b281fd04a600e4355407f835e0dec03f433383c20ccc52f44038cba19cc3fd87cf25ce38bc2f2924b0d161954201846b0a16105473e8464882b197433987f90eaa1052235c67105c606bc4df837b152604bc849884b21d50d3e56880070cba19cc3fd924b0f9e38bc1a78a8d03c241bc0bd89dc869f001c2358503069e2a32235c0070bca1a2c7af446790c618f40fe84ab1cee3b0a212c5e702750cce2f291a10ff21a2c32e828906663bda104c397092907569488a8e830f061c3ed8208830f08240a38caf030e075220dce771c6e1be423c4403838e140c201439d873a2a8a20ac405069e08d64e88afb15a208d4560440595262a344df82351515100e7a983950ab616821fec64f12c10f6619a876e82ab197c1ec40f58c2a03d2015c02b02a9019e2a6806685d3151417443f3812618a21e0c47f07810e4e327894280f30b6403c438181221092124c689070104ee284813a813b02641244013813a004a07ac69701e9055600e815486ab0e4c1aa43cd8d1e408a1dcd24d0e410ebe16085e5074b2b444e8819d16190e76556819d13810dee8048a96869f19e43fd924b0f9e1a2c29f874b25cd08fe2f292e7047e0e5428184ac868713842648a3e8667192429f8b1d09121b2a189c14d2199097e1a283430ded08fe7af81c10cb6197464a84df1409085e1de899e837b1a343458b06833713448c140818cb6197464b400f874e143c3ab80610902100c2224007800e0204007819b0d52094c1d3844483370014040827f0336085c1a68007001e4b6c0de867105ba3af42fd421781020c2c34a85fb000f066c0039011001d001e0408217047e1a541858007007246b2003c0050ce20b8c00384ef035e43a43be85a904bd0b3e37782450609097e08f890920d508fe29c800507a616940de86130bd619c463c86b11046285210bc27f0101006600c86ee818f18c40634153a55e059c1d481f902b215140a942038d721cda0e4d32d154d06f600283f3039216a440481bd06262d7a0e4c005169a16a41f941bd96da16a4669414596e635a205ccbe717ca179c6994081801e404404080b9037a294a05cc00f017216a40a281c9097246843fd924b042d07262d282cf0f4217f20a2c005155d02e605c8a67001e051425c928914a905162d287a1059e072443c8b8a8173001452b40818102051405c81bd8b522a0205cc0b9166105162f385e91629020604081450cba003c2d29393047e353425c87a1059e001a0a2c005179216a459140818102003c32485a5272608fc3f79219028a12e416781bd040616a410bce8b1531080e1018d5f14cd080e324880704062d2a0dec1bd04be085a167c3a7059e1f2a0a2c0051ed6353432e814516bd097e002825f0b522aba12fcb39091e2d620a2c0050b5222741bd8c0c810302042d29393047e003c916860105063c7c25c87a1276a0f3400383a708d502060de85a5272608fc007922d0bd60014338864910161f740a285f30b4a4e4c11f8080828b353c3e5841f028908fe344868b175e1b1a10bc005272232320dec005195216a45ad41458192173c10b8c6a801f16940079145028a06f2101c80b234e38420dec3af15c106662de8bdf0bce34520a2c5a5028a0662016c02d1e463f041f68fca8333169c2d68a66828b4514007c145000a259487981d7001e06640de820319b2341463d8c031855080e2d6823e837b0014199825f1d1a16b43fd924b037906660a285a5001e43cc0eb8965000a066426a84bf0c262fbc63e8d0d0d6a30b20ccc1450b4a066487981d719c60e544b2813f000a0d3c2d685dd169e196474682030ff6189c925829f151d0d3e002834f07132d7c7a98b4a869f072432c8e8d04061fec313924b053e29520ccc199097219c43d08d2e866731147a98c9284bf2d047a98b52839314245324199828a43cc0eb800503322a947a98a8e833319c40a290f30b4a497c309825f000a003c33882dd09d63da48af83e122cd003e0a290f303ae259432980050c92072413f81991a0a31ec6808bdb001e06f663d92071855003e2f381150e921d4c983869f001e140c9788cb8833305148798ce300b616940cc81c9037a12e426887a115bd06f62d2814521e6338c30986010bd607240eb839512ca0e2400285dd073a3d4c61681bd186d072613f81c8847f13245c341c9828a072419985ad028a43cc4b2800503ae2e4c5a98b8f16522d8c00785e7042e1d8c2b7823e8667)) (q (ReplayFast.packedGroup 6 0x154c23280f4801709fc0054709874e0762005c00b1bd21fec3e7855308ca38bc54d899b15051ae685f86b925b11b8e3718aac8dff34dc53246f794fa141453f46e38a0a2aaa005c27f001637a436bc7fb0d12192c2a986cd0f023544369c4650dfd002e13f850d1bd21fec3e786890c96154c366878101d6152448886d3253a0a0c008822d003a02bc222839508ca002a369c693061217ec2c6c58d06291b362a985e914e229bc2328bf88c0b0e5c30241d989c6076222ac45525b90746336812724b20742365d3111cb918fe1a0863e8d8b152439242a3922209bc1514615842a28ea156c21b09660ab430a86211e9d16364cd85988a9b045c36b439d8a1a0e721a7d2b1069d092e2a6824a8a9f19542c6435588b20d5229cc54f0a71168632f883e836303140d8406980a201a21c0c44b07010f4626883d0813b03b404e453587ee17a448443c5844e0f1469d44df8c9212fc29a44c59ade131426f8a3e81eb03d42d081c08d870e2c247419b833612fc9d24451a3ea114235cc5eb21751ad635a84cd099228a235ac79d14851ac6344868b1a910ff623a83fc8d2f035c92a463f8bf24c5a125c29304950b3691b936b059902261848335011112360d3848c8c5318a426d92708147038405141418616089c0a04629988e1324618460f88e22982303d29d26a1181626a871c8c071694730800682731a4c09c45fda4ee1aa438c45f389de4ed2151c5f90cd64e342a482a28b83183c30680d886770cec303455583be155200ac01509be133457c41538b82054a2f6c5a51b92001a001c227000517763258c648b9717ac2e545d78d1a1a3c65945cf9f3245a22dec3870e2916c608385de8b4f19c419987588b43185c2aa459994f2141c53e459590aa3d32001d1f7031e000a24fc3a7055d08be069822f031d016602c805123950d4e17f8353031f0bfc0c791f6889f113c24f8f4c8b1f3efc878815720e116362878eb28b17035c873448b8fea3ae491487d3091504f62a7813d0a71158634492f28ab7192c3268a308aab192c8a745458d1a1a3c66545398862178a296c6a1124e111228ec3dd2241144e2f38d268627422c1898fe0898f09a498a44afa2020f8c87e444f889e055c0a89034895300c41dd449f92d63d92180c5f7121a0c04488448f8bee131a233c467091d125e2fb82a2891f457c7988fb0891b06a43024489a2220f8c889446b848a4a6a1e4cf8b1f1a0f5c7c4402d805a0f2220ac7070e060f5c3824405880a10541fd83ed1f5110567da83ef22b50b0e161841518b23eba233c4671f5e0f7c7d5446787ce37fa20dc5b510d9105645083d71f5110168b58faf07ea455a201cf81184a3df2029c0531f350e7618d853680a71cc41d9850f278e111402980171c7a02bc0628323241d0de628693391bf605c4954434fa6720bd42dd872e83b3142c256847903b205c48d5433389c2132451e4315952a141c54842b394c6141c52f42978d922bba11fc99b14e106ee3d281ba846b188c24b41f79f360ecc71e81e7002d071e0e384d5099230e20e3cc2d097e30aa0cdccb90992331207dc65d0cea1fec925906f022611ac5fc407f833630e42628c3c809b141c567404586160a5c11191f7060a000a007c07f001e011450484cd1931011632e800f000e011450c86750ff2469c03f8a3f19be0d0c2628a251492011c7088a50808f1a441d3841b0bf5011603f84cd15fa003e00789c100fe003c2668aa8801f197400386750ff6492c022800f0d1601fc33883150bce071c023848d20de1e6a023c04500fe001c0078671062a011c3cd865d0cea1fec9258e8b13bd0116007807f008a03ec00381f7000e1a2c25c925b075a08d42f381c70a06013425242358caa27a426289eb083646b20fbc4b9047e2fe40eb859281f701fc02280070cba005428586750ff6492c25c80fb0992271c030811320de26fa0c3c9c9097e272a00ac9cf098a272a007c07f000e011c0c3800f0f36197433a87fb249619c45fc906f03ae0054484816703ed005632e86750ff6492c8378bf90ff21d5414482b30029003e25c8235001e08fe4f984c913ed08d632e80070cea1fec3e7850b09720a247a78113095a0e5497383b3097219c457d84c9001e1d620c3c0470ce201fc00387ed0a1e08fa023c07f008a13346cb4045808a01fc27084cd0972061c0238ada830f001c28580fb8cba19d43fd924b15f62c741ca84ad022641bc54940478b821dea022c07f09be1364576807f0cba001c33a87fb2496061c2878234802b011433a87fb0fbe1a2c324853f1c862c740ed87f101f60de400a8046847f27e432e86750ff6492c3e7868b097241bc08984ad189608fc1d69322846b137c27084cd1a0e12e47568ced13f1061e26f84cd0cba19d43fd924b0f9e1a2c25c89f91a7a41bc089823e80ff01fc558807f000e197433987fb24962a6c903906f14d2075c0f0811318ee3e6c58a407f80fe2704003834f00fe061c52b8a711512072633c88050efe2004399835d03ba084c0ab80ba830f01fc0038235030e2a2403f81c90d3a4a2c55341c9800e01fc345867105c63d7c0e4840314ae2a9403b84f105ea3cbc7d842358ce20b8c20283330b6208d2199c40500fe001c33882e3035e0e74874833321d9101603f8007030f2a24557818714ad0d3e03f8aa2830f14fc2f281e120f5) (q (ReplayFast.packedGroup 6 0x81c830424d885e1102042c63b049a0ba490483a921221a4c042933f064509363508257074615b412643a38c7615d41d18e1500de021212bc63b0d46117c12b8575086e3854042445f8d4215b40ac844488730b942cf42358f5608d221ad19b0f76055220ac64f24b90ca608b85470f510b7e484800b08a508be594923d13b1083e89383ca832f492c74b418d8c9619ca0c1c4af03060fa41f08f7a830743e41fd8f788137117c29b4083a36a3b8c1148291041e36c419783090d260d5c0a78033121a1764043819705061ba404d818d045e17ec9f38c1d08ca047c00281eb0d260a9c0418183209e12cc29a821a81073a2486f90ab20ae1aac0418439202d08be0438ee3236a0cbc48685d90522065c6d8803303d601e41ab80312232060c8984197841e0c244a886e88307099417385c5054e3864853818306521dc43b98197089a44a20cbc2650be1021e217890c806724343498309204210d46714031918e00c44518d55178100c65d588a317f9007e0188033045d004600f808700220214349801f006200cc8fc870d0829004600f8087006600442d287990c7618cc349872901090046008801f010e1a540cb82df0b721b42043c6910d2a012404380c524d614b20cbcae50b7e065c3684011951e1a5455c86930d2a0044003869115ce477c69047399d4e0b4c0eb85a51a4105062a18141005109de2a085b50cce3ee44c180d704ee47ac62f4737a4961e94150862717e91c8618885688963001449744698cde1504174914524120edc7dc84b108d11c562a4890d071627f2388c175024e0d1c06c46f9986e1e2466141e783ce079401a46f785b619a417244af895e3e02370cfa72266082c8a946d79396275c00689c88d9b2ddc5b5831717611b2e5f29335187d187633393aa8c2b187439f4305800a002a14cc5b3060106ce3128615036509e625d850908e20f2c99e881d10421e943e493552505080e18586950ca6150c0948227214a14e41dc829904f23a9418282030e7228e214dc29b23d51b1632790408d87138c0304683800e19d2031d1c100c516be3fd87f90f72469c35c418b8312062c7e944a9803612a2138d13d1f7a082c8b9422f845e05bc1384339a0863dec0a69098859b19b419c82cd25bd167e31b85ae894f22fc253451fa0d241941eb906688f316ec2cf42238446092a13ac4e70d0505de82c803503ce05da0b8c6411cce1b9203ec27500f903d628684e308f203d40b8839b0a3d016e3378ce30b6643cc099805b096119ce326864f187d18a623a806a820f041c30941a583c6069230ec1e103be2eda305c1e122c10dc632f868919e60dc436c448b8c960e5c24545e18d1233ca288c51113b207844f142fd816e0bf203cc291065e01e48da45c1816e0f021cdc0c5085e175202cc4e300c201641cd45af8c8219144d642518d1209422c6c689128d003600683ca8ad30a4472e448b8916187430f87930ad1162e62b89ff188515fe88d911d07c60f22001c30b0005155614883411cb91466287843c815302a4222451183c6276a26fc505273500262178008897f19b41a087d888671b0c48643d38e4e1b421e3c6930d890f160248519010d0eae05683ab23950d468b08a9a80fb0d4403e439b8eae16bc030434b886200d209cc6e50271097e29485df045600d211fc5e90aa906ee5d9826f0735058e0f186f68017002c00785f722ca058a096c30b044e04b405680ab0a72026414c83b9031e097c2e0842f0bc102761858227025a14e404c80ad05320ee42c5809c82c7002c00781630376496411f830b044e0f146e08345085e1bba11fc00b001e06ec0b18135073a0c6c8db83c68377058c0dd823f0016003c32a850f06163aca11fc00b047e0d2c5898ad7001610cc79a89d68377002c0b1800f021606ea1ddc12d0d9602b414c41bb847e307466783d30cea07043fd81bb0697002c21988b8865702b41dd423f8016003c0b1822d8d26244401c82472359080e113835282c7058c00582a3001d058e101822d02c61b5c33a422d8cb219742888c1284072a1c4cd8a9e82c71434005800f0a92243494e842f2062489c9e4400b8016001c2d287e281eb14341d3847909c639dc305853b0df24c9421f400b8016058c32a850f040647cc116820302c6143c32a91f3001603d411f853f0d162c741ca86750ff6492c287864b1ea21fc41448ab4847f080c0b1850f0caa47cc366420382c6353c1958202845b197455a416384fe058c07a823f040703d45448a6f273e29520b1c22d0406058c07a800b156a14fc32e85e50aa631048d9420386120cd49268695235a18ac8f282030d79058e00580f5045a3024544853f0d162a7c5488315152a2a4c25f84df050e1f9c4df816326f908b613f822c847f1794345823f0cba0a241a58a7f027629e2116c22d065703d4195828912720d2c529432b94e21e0c550422d81ea1a2c29f8c0915162a245488a93051e137a0fdcf71056506ee2bc864b158e2bd455a81bb161503d613f80f5045a07ec4cd8bcb1db62fe20fdc32b0cd607ea195c00b0a222cdc5fc422d81ea353c54d858d0d9a07ec2fc857f1aa218dc31a86570bbe0cac116801d005e425431486730ff64fa453746cd80162a7a2c6cd4f02be002c0d38a9e8a23266c5e741a78a22069c1b386e08a234f9c28693e10a221ba207ac6cd0b1a) (ReplayFast.packedGroup 6 0x1d4978827f0dba14740b385fb1c32007c16b80270c6a07b427a85750876407a28ec46b1dc5121e243886e8a0f23543dc924b0e82024c04b8091012a075c120829f0d3a189c26fc4ff127d121e3fd86b3090d136671f893e8983024c04b84c0899b1acc8a144c583ee24da260c8f91c7e241225fc083153512be54d8dcd129d12b611988e3057223546e688ce88ff08cc0038451802a19e21e4ce2f1d8e390a119c2330122025443083c910fa219442e81dd047a1d0c90c845105490f2643288990792139439588988793221c446864f0466218444c8093012e024404a8505101e1ef43df856f17ee0cfc44a873f112108ce0b98097046611fc443888d10ca220c8cd87c10ece373486c886e846712b44328233110e141c43e4233913212b42818651046639f443742339132024c04b8dcd07921d9408987bf046611bc2808886895b024c04b84ad0f8213f444344ad88fe2264328850b1cfa452a243cdcd10c911fe443886510fa20c408b8dd10982220a228c117106110b604780d901da0e62205c1dd116d05ce0b98e0287931d846e643bf877e1e5a182c3c9060a266a1e4c305079217a46a884bf15290f2692b800b095e2a5a19cc5cf067107be24381ee869715fc1e483ef0a39027e04f834a86f70dec546437988a640f21a1c58f152d0bf62b0890907ee077c39041fb9bea37dc35541e78d1200da0ecc40b036906464e08aa7022e2a220c3d0911d8612b202fc1e100bd058e08b89ca820b0bf48f540ff80ea07aa008c011191501860eb816680bf07745f64047890211fc0f38592802b001c07f8015008e01843ea84b92646164c0eb8c4b13f2017c0898c2080c301d4023801501fe0ccc3848104808f005407f804726464b6c6254047802a011c0b1401581fe00542628343020a1c2400a8343020a1314023c04701fd00560308014824b19b41858ec106823a7c871819108a21af2030c5e50d1603fc03084b9000e086c21681c1072a195c092847f030e076435a41879be60c8c6fd40ff80c2001c5168cdf0d1a07ec07f85e50f3607040df81870cb613645c341fb8ce201d40584105938e133456d4061820a01840fd831480c304142a980610972169c266865b0992274c351839509be03e41bc45a780c2169c27089ca8b4f2b6c26fc0470e110416030810502c701d42d3410580c212e41a7406189be307428184b9000e2be432d84c9152e2b7c3ab83a700c2041408986751e9e1fec145924b157e0a940eb84450b2601a4695804502c514ae3e2852a86530e5c19445b58d3e17743a98e0c8b1f1e2455f4573898616322b6c67f0dee472219dc9f1137509de30d8201800a19d2015c5410b6a0cec10082770ae6163c01582048663171c19845118ada12b20bcc5b902f2271c333872b0a5e237c25c89ef13ce179428883f70f5105e60bc823589ca1caa0bcc9c7137616ac328850d1cfa270c4e481e10f121d443d5874f0fa60e5c0bc85670d3a488206dc1e1054a036c11a87508e43297c08b8a5486b71c841ad473f8b7e1b662a182d28d6f16fc19b86b704fe38e4931414d829a23f21cdc50d0735093e0418e5e8213042412741f78e6207da357c68f0d5d01c604180708b9b16d42bb45578cbe11c418b81850db20926124881d0aae17320d9c31703651cee8d28ada84ef16d413b4735800a37a20b7c8b502dd02d605a8aec8e5f24342fb854913fa48fc1c54729821648ea38dca9b0d16303a1a4c3490ddd1c569888e54891312247c2458f8cce16d40998572857b113c15e858e85d342141f7907682ef0ba40bb470f8cd2488a342c47118a907de28781f6844b17dc1124231911e08c202ec11700ba4e722efd013092916de0bd8a8c897f1a347af43ad875a12fa297c5f70e2912fe2db8dc8883748bc2e186f70d09095e2da8256876f0b9425f42b98106002a127c2b926d909367bc824782963d720acd0450ae104fe0768f0a80eb43cc03a93e7027e056467540758b66093430993570a6614c48798653049e489c03a8159048e1112127c24f010a4082126d0f30ca64ce4297872f013e4f341b686ab049e4efa123d2a300861164493413f8ca614347598543048e402c09f4247848e1434349865306da150c94e9226848f150c329850d1d66091c129815901da15d41db80ae848f150c94e86530a1a3684349824d0e1e03649f0813f050a376c20d413f8ca614347598543027e091c30885de8837150c8e583b303f20bd420d84f08e1f4f9c17a91cb0766150c0fc816b0bf247c4278470d97ae301418b8bd88dfb227459c8b2303c62d622fac5f5175a2ffc0ee8c5c8b8b00c473645618a22171225bc0b120d500ee32f847109761a243268cf3004a163440885610db205f407387b5089a099401d84b68dd30fb47a0447388e616ba351c007163919ce27487a08c6703ac180461da39a40c437e40138b6e004a13bc2e904ed17c633385b9275517662df861c88970b6433492b2806f193c01b40638896018a2e2c9ed13f607744f04351836e0d422c5c38b1bf501fe03f858a8adb047c08e81050949058638781608a8f382470386aa8a5b497c71c8482851b077434e87fb100a1d04925828d048512be002899a88bf055c4d4428d9fae0a94146877f0e6a0d641ae821302ae05f445885090e350e8e808805a84af199c33f41d583aa2b62103d0551e9a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec00f82010cb601cc46d823300521fec00f82010cb600cc0498095006a155449e88bb130a133447f4035846600a43fd8035003d01ce11980290ff6007c100865b0e6a25944c6401f80e62294014881d003e3844039823300521fec32e86750b4a00cc5da88c880e700a43fd8033046601cc044865d234219d42d485ad011e26bc4b98075075a15e2047c01f005202243bb93ac811301cc01487fb006624b4075830080e70a8c019406da58e0d62014c06d005200cc11984af00e6155401ac735006a0802039c07303ae01b42578033003e0d5c096809c80e701cc044806d249600cc00f83570466023c101800b090d02260368029249600cc11985550e6a08049b9891280e700a411980730d66492c00f809301220bb46e688e880e70224100406d80521ee4049809700e60404057806d02ce38fc0b9814f02350406039810111b2102c47c410190c2025c04987b91c7e0404039814e8203075c0398029020201b408dc0330466180c0a4811b0af625ca08dcde9046504060eb823311b2260447c81e31bd2180c4bd40af8052492c11988cf240e0a7c13b88d0812323ac903891681131acc9258093012a186c178829f11d501ce0148073046621841828ce7112101ce01986930466007c1ab886300ea0c3c03980eb15c22614264902c80e700cc119800b0e6a080431f80358cb62632014c86501121acc3a08033012202546e680350052235419f84ad0a86141c7534029806a02243598033015e075c03984ad076600a2039c089006a02bc3598dcd00e502be3598dcd046612143dc924b0126025c152829f240e044c31286270c36245c2628005095a46cc34e84de80e707844544035a49600d40eb829f0c4e05bc3a08091012a01cc11e88dc80e71ee43a08093012e024404a84ff0d3a09044304035811200cc0b78035076a00a43a08091012a224419f8860806b0224019803508620e8428c4035811e0224119850f02de1ee43e780330126025c04880730c4a189c14480af045600d47cd801703ee0e54002810100020a742b38501131d0406287808f006602bc11580170126025c1138437206e0a748694035815e378c0478033045600d40808693003e0d5c1198671012602441f9900d0bb603f417140af851200cc04781ed05de02bc1cc8101023600d4753824b03ed0bbe019808f0126025c04a90d50bc6040408d40af8066023c2178437005207dc1258035020202bc93780c3085907de177823283db0a242878233011e3e6c0f681f7086e005c12582ef801624920fbc097012a443414e906283db024404a9015053a0002039c0890ff2469c9258033011e0a840898f9b03da190424086e504be08ac2f5824b0066007c119800b124a1bcc03989ae83db022492582a10226143c25581ed07fe07da113c227006507de0198093012207dc806822785ee153a0fbc08f006619541e3801f06ae08cc33882e283db0224287924b0542044c25581ed012a024480c801f06ae4d0411941ed806610dc6d6416f803e0224402877f249600cc04782270a720eec019830b0282089c0eb829f050e3a940c7816e828305040eb82a5022607da044c08910f905ce0eb87410122025411e41678e82024404a823d11b101b60368741012202541978860829f1ee49258033098222f40f68e8b0c7e21aa044c09701261ee471f888680db1ee4049809712f638fc4c74033806608cc003889500da390a019c033012602244da801f04660d5c00787350ff61ee44d3809700ea26744078990806708cc003803300db1f843fe8450806708cc00f8357001e024c04b80330c2e188c31282010ff6492c3dc806d19ce01d48798c1d03ae13fc14f890480db024c04b898f1d262612019c233003e0d5c0078089012e02542e885d30bce17ac03689af11c200cc3fd8734806705cc00f8093012e025435987b905de2524185803280db08cc00f8357001e19bc2a090f30b66166c3a2846b00d9022623f87fb0d6608cc00f8357001e1d6c1a08965095901b61198007012e02548fc85892299007e119801f09ea0224003806d0ac21bb4492406d84660224003806d003e21d400583c90e6a09cc4da408980da21d400f823301260254044800b05721cd40a78166811313d400f82330ac202244d78de90b4a18ca044c4f500da21d40478093012a242c7298949034e0222036c06d09ea08cc28e800b124a197400f868280db13d4119851d001615fc4d789250cba007c03686748aff1474119801f1bd2169431980068a3b007c43a82330e6a158428e827312251586119801f0e6a13d443a8273135d14760f081e310ea09fc44f44f592ca01d400f8ce309ea0ea418044f58466024c4cb89a51c96263226cc3ad00290c0611986590e6a08cc33a85a50602001a266c1e11ca5059e4898e5312ad007e43a801f02cd12be266886482cf059c3fd4487924a481c48541678fbe1ee4359816703da12b47218487095d12b64858dcd129107b63dc86b30126025c26081ed1b9a1362243c54f0fbe390c35987410122025418684ad065f0cfc43241ed8f721acc49b8dcd0981059e1198093012e1a5418481671c860ae44c88e3f0bf625f20b3c3090d2a024c04b8033931e38fc2fd897a803f121c00f83090d2a17ec3fd87b924961304975886a803f0cbc8da8ee3052200cc18486950ca608cc33880970122) (ReplayFast.packedGroup 6 0x1456482471572309c2b4424780761fe48d3905e848b00fc203419384fe2b9401f80f915c2050415c803b0ff6492c0028615032502ee05d89c6828300ec3fd800515c20c140dc80bb137d00fe122803f151e2b9401d87fb249629747eb862712ca01d42a18ae515ce2b742d78ade807f2a3c53b8ae5048a00ec3fd924b0a8616cc2b881d70f122ae42d982450a862b9401d87fb249615c40eb829f050e259403a8141061600fa122c5b315ca259411e8aa500ea150c1208f55152e30ac61b91a108e630ba120c5430ae2075c03a8d2f1ea508f62a185b305a5088e0ee8a5c81131654162808882a719f42c0902e8243112c276404d8cd601340a9860902423a84808822307162c92111c03300990856338829f17f21d4c267905a82a70134036c03302a50136099821502a600ec402877f009a01b4568404d842a054c01d87fb009a3074324871b042a088c0268007183a2bc43058a5e844708540a9803b0ff61e943e7804d271a03e460e90c51dfe2bf210ac04d271a03e40de8c1d0446001401d87fb0f9e1e9411e821504820e5c30284910c46146c2b34241807620143bf81330cd61c545654215809a19ac54b8a91007620143bf87fb0d6604cc1e886271766395431f821506220bac38a8c14847b088c0998ad1007620143bf82338cd61c52111c00b155e04cc026938d01f206f4335865d0cee20143bf871500162b42004c60d001106f626a8824824f1d6c18882f2809b04cc324866b024e088c002803b0ff620143bf8075009a2b2c38a82270172329c3c0404d80ea088c093803b0ff60014324866b009a051411381bd0f01089e2cc831513360a5a026c03b100a1dfc3fd81330c921c5431f804d0bae2b4438f8a7484470a8c0a941e980162aba047c175011e1c42093d2b103d20d1c3358df303a2049c04780d883d319ac0a985f906361aea0a9c133001d00b60a9802c83cb428c2c18918838b179c7eb8a9a82672594099415f8d0e0d0a099d38d272619ac13985ff0eb60cd40af812502ea09cc0058d2b0eb60cd42a2815f0bfe19ac2d2812504fe021c87d800b0102051469341258d7a0a0c19e4085a0220212087c689269d021608786b70109043e092872a818f307436240479376011c52e40858bb202142df80c7038a016c62790f3076207a2063c5d9010a016c6278541044d022683c8f4307f641fa042c085011216cc31a901100ea4afa044d0110b6609fc2b682d3024902162d9808502560ecc2bb850f03c900d62d990590f3209fc010800f12ca0d3437590110a8216cc13f82dd050202243708a6a8043088c18585b304fe15042b892092022008409986390cde00d41c191eb01ae09141a9403586164f0c2ce8601059d00862d9815924120c2c82c80211e0a09bc17f83b90706031a010c5b30ae2482434a905904fe01d43298021052219bc0198e4d05921cb40878307256e4d9c01a42278596199c12b840108f1088e2d980750eb60d1497792af0a2d079612a844482e305c40f24203853e0a241458aa083cb13cc4b841cf86924c5a0cdcc1d02dd060e3468dbe82df078c0b741778bca1052092c07509d903768f18627039d02361a380d90f1a4732044c373011a15d2023c339089e060c1fd83e1048e3d0a019c0330d2a194c2a0866f0522191c02383a3004202240b84047a022016c02380332022001433880750b6604940bb408983ca088a01fcc1d15b62b9c01f8adc808f40443388089202200546d084b900661a5432985410cde0a44323804700b500ce8ef80dd202200cc01d87fb24961e240cd80050ce2259403a85b302ef13ac28a919681bb404402d803300761fec92585411d4e075c39886530cde07940b880dd0d4246c432340dd8a823a9c0f281d7202200cc01d87fb249600140b880dd0b660f4a06ec5410ca619bc16486470c8a0a1c96784aa8067339c4b285b30076200c8088075152e080c33884eb1a5e1504329800508d245bc78c8177006603744338313137d080e48088fb122a088447a420180761fec00286490f02086c3468b0a83ef2a7c4cd8b18807700ec00286791bd2005407586b4807707dc002803b0cf107de002867903ee4e3462541f7800a19e46f487d4807719b46f984b9002a496472a86f105e9007e00f803a83db007c47741d5803e1faa0b6c01f02d906de94989d481772a3c05d81e114b902ee0028a8f133602ec32a850d036e1fec39d40bb8aa603e400280bb186e30ac0e381d508aa30ba05dc00501761cd43fd81d5264102ee2a980f91a0a12d408b80ba836f492c3c48ab91cfa29da0c9cbb70df234845e8418b8a92125a0bfc3b50dc9049603a812482e70c7c147864b0cc211c43b684bb049216820b7c5e9036d059e356810107aa046e0b3875b0b724d9c08d82bb1e7104c609892ee82cf1d6c1b1936682a719f4161414f8cca37cc1ce831b02fe023c958818b27ca036208dc66525de17fc2dc854a8203040458540d181a22a52080c101271a03e2080cadd058e054a068cc1d03222bac57b80a7139902be1d485ec8157045c39b409d89de12da04bc0d1054902567c8912b07c6448a049c19d15d902468f286db06122542047c0ab25f9022603a8d2e80e70b9401ac11f035e16141bc40338326047a014c365035d007e0398033046600a43fd801f0402196c0028985133623fa019c2330052)) (q (ReplayFast.packedGroup 6 0x48e03a8cca824309fc53e411580722e7a038c27f017e01c408a8a9b0fc619bc2dd8432822b01e45848133161609fc5dd80f9152e196403a8c4d173a2d0a038c27f00e202fa07dc0390ef103e613f80bf00e203e42908079161204cc58580fb022a2fcc5e983c31659045605f8079161204cc58584b1160903ee5dd8305189903e605f807900662c22066cb05130e1bfa059c0ab0f8901e605980790e56048405f40b3952a01e405f82d904ea02140598515007e298c4e68b0500ee07847d98727222902ce16c81e5059901e605f80cd007e1cac272807921460b6407c89cd023e01dc05980fa820f045c57540fb9e7a076470a851e81f30acc4dd8b9516862e2493d8b6681a303ec55540bf817e2c2406880ef80162c12068c0bf161204cc58586590d12034413f8075202200fc077800701f2001c3718c9f178e328c26d851281df04cc13f9011161602fc2a180ef1a9e0ecc39c85ed01f631a2077c0ef0b4a2aac07ccbf914fa077453140ef84822aaa068c0bf18a2002c626827f1776302c6738c3b00ea2a5c0998b0b0d12197480880d10276179c14c8a9a81a300fc2d68b42817f2a5457b89cd01a21cac05f803f097203bc0428ca116aa03ce0f0832881df021407740d18e5603442728aea81df045c2388123014e1d4436487ab0411034657b80d102ce2c2a071c0851609034639580bf09da2734555826d1a9e2af205fc27f0e56139c2748a950972298c57580d115ee038c2388c9f017e2912071c0d115d642a404b81dd178d02ee0ef8212814719c4051863f076d028e0f48065854e002c0328ad0813700e42878e79176a127c2538641253a21ea032c065054e002c58c809b0b4a0a9c0dd800e81370a9c007865d0cea20143bf8233054e002c58c8065863a19745fd85a50c2617ac18e865d21c1013e576903b152d00f61f5803e807300f4032809b0ca6194432a803903d6013c6c580311a0613c46d4403d813600f41c586a501de0bea01ec065013600fc32986510caa02ec77a83fb07f23bf477c84eb0072184429081eb1e0239d4079844d007a028a05dc09b007e194432a83e302290196329823703d6026c03280f1025d019611b80e301e602ec04d86530ca218442d2803f0c5e18ac32a8d771b4a362c6d98031089a01342fa8d9501f2168c6cf826900ca0f7c9a891e11b520d8c6c384eb1b32039c0ff852104ca0752079c09b007e1a940798ddd07c60bec6ec40f381361a9408380f3013600fc32886551dea04561f384f11e19041e04d803f0ca219541f183f901f213c477c40f981361a94079c38b01df23c421e40bb813600fc0778f131bca012469a8daf11e202ea077c09b007e194c32880ef1222001c0188dc71cf601249d440e381e608dc07180ef04ce026c35286530ca2195407c91e10a7630746978d751cfe08ec7af803081f3050404d803f0caa39b476484d519c2071a079c09b1c4903be04d862f0c5616943f1921b0dba0602071c6a50136028407782fb01c600fc84880f307c63ac411c8e7a81e7364411c8d8a81df028462940e39cea08e4755409b81361a94214409b8b76026a027c6a501e2059402784448137194404d935901f2045204dc0ef022a03cc04d8ed1020e001a04dc0ef022a03cc328862b0c620b941708363000a398c07182d701364dba071c65105ca0d8c77282e1054e1a9432986a7057e050c4a08e9d003622d42a3826123fe3a0c6d780e308bd03be32a81150ca20f5435286a70fae03bc07c82e106c6001401d8e6310021ccc08f85470296065478d414b8ca20b84153862b0c62389c16b814b029a07d410889ba81f33b4400280f881df0354069862b0c620dbc1b380ef05a203e208ac6510ca6195401c81eb0062047c2298dec813703cc35286510caa0f3c9a1809b0be503ce14180f301e2030432886530caa0b944988ed1022a27544dd804d000a16a410689bf140e29346018a16822b19441728e511262055c08a894112c5045608a8e1682971a943538151029636bc36f85468283194c32881eb0b8903e635286530d4e194432a811f01f104be35283c4822b36540a88e5081f30b7c0fd40bb87de3bc201fca8f007e199c05d85b911be2b644e38adb14ba03e4158854c81f300fc0eb81e110722b8205dca8f017604bc01f80f921462b2207cc5b9007d02ee01f8115007e021407c8141007e194457085b90e5e02ec0d281710bca0aac66041a595b6193c0878ae681f32b7c01f808501f22b8452e8d9d138e492c0ce877719022b9a0ccc5e50341064e2f481a482834ca401f412f807e271c3958adb09da064c0a08aa5025e2b9c12d8ab88327353c2f8803e82e300fc042872f0331050601f8115810a03e205dc78715bd00fe572803f022a2b8405d800a822b01d401fc14115c2045460e803f0e6238f40b8403f807e05045708115183a2b940c9803b0ff6492c5478a7700a6044c11182a4832700fc0a08ae1022a2b940038aa50cba19d43fd924b183a2a3c6768052822b2b9401f81930c9204540e0803b0ff61e0457185e714ed0706572803f000e0454552865d038219d43fd924b14ee179c54d8e8b14b9064e0a08ae1007e00d40108a8f15ca00ec3fd924b1572477c3c44141807e2b943248115001600ec3fe81410daa1fba0a0c78b15c900fe01f8ae115ca002c01f8ae50282064c1228a7715ca) (q (ReplayFast.packedGroup 6 0x2c002803b0ff606e44df84e10016001401d87fb03721fe43d788010e66154c01181f7152605541ee80bb14a9026e002822704010256005803b0ff60014011868d012a17a40dc879b062a3d7a04ac023001600ec3fd87a5276e0fdc23b8a78811305541df919880ab12f401f402d8afa161c02c402b8b72021439584e5023e00ac274803f029e07ac01680551b560224484814905fa16ac04a405583d6047c09c890902920bf42d5912b1f220fbc88f402d8bfa048a015c72b005a48d433284e9007e13940a7805524ee00ac0f8815d01364eac16d858102a60bf4244409b8a1a14dc958848d246900ae016872b09ca13a401585d880ab1cac91a84e9007e015433e858105863cbc9f34055805a199435f884506c64eaa016d2350cca1afc39584e9007e026c02a886700590156332872b0276190c274923509ca1a4404280f500aa0d548ea413b8e5613a433286bf246a13940a78691029604ec3088844827719f415a8059027614b42b884a882971a44332872b09d2139491a86bf013600fc016814b029a0ad402c91c50036120a0a6c72b09d200fc33286bf246a026c01681c31089052e39584e9007e199435f923501361f1c016409b8cca1a442c08f69108a0ad404d41498e4226ea03dc07b082e00fa09cc13906061ba47a3413985d23d3201cc0390271050e01c86ce828300e414d413b807216f2097c039240904b601c84c6824700e49ef41078072056a081c03904b1040601c846c81eb00e46d340f38072376a062c0392629026e01c838e812300e48d6408d80720db2040c039070d01a601c81ca80cb00e435540598072191a00bcabb022e2a2a001c75d2022005c02c800300160204695932300460e9c287867701221fea001c9d5002e000c9c68aff163e02345624045807239e2001c3a70006019427186c301ea39dc8e58045090201a2032c0030a2a005c0328d4f05c616140d790ea80cb00e4287801700164bc400783ad00c902463dc843d083e466457d400380b2170408083a70a1e000c25586370c8a024404d4003818a04b40818002818b378c24f408d84da2aca03ec7fb2496057a037c2b7108d014601c8eb2802f014424f80ad074e143c21e93d70b82041c00b86930a92089407e40178a22139c0b291f90646106406a845901e601bc2558d31002d01be01c849d00fa01bc367407d807207f4971857d0e49014602885c1093e1f2c19180c5258600e42878051093e1f2c2e08323018a035404c808d074e03cc083875d095618dc31e810100fa213c36782d080fb0b9403e405180a22442090d01103d5014602881210072143c1d384ab073e1a4c041873d0d9e167a090c50f074e12ac1cf93d70242005c190861c824300e434981cd0871014601c83a70a1e10f49eb849f086201441e3849f074e059424e85bb0839041e322870b00a20df2080c0270f9503ce4a08143090212aa02bd30f0d95014e202803e806b015c0808671006a001c029803f00ea06f467183950cf2200c3e487f9234e1fec3dc87a524961ff40de864900461c745768183020e03cc2f381c515360a2464740f3809a2f145dc88d701e62faa083c0230e3a01345d088b316822d4c079c0f30551015e14c810080a704042d9803902024f44083833724e638e436c81210c8218ec31a805700a504861698100820f0404338823d0069040600580f981f201960328aae81f3002c01f833301f2002c0998b1881f3002c74681e90ff21ebc0118afb06be2742079cee10a0a1fa485f879f1d6e0c9c192852508c607b40b682190e2e18b440784fb0b8e11ec21340e59632391c57740c7890a045c06340e38cfa1b42066c48b007d008e01189cc80e30e5c01f4041900a1dfc50740238046038c0204023952a033408086ad007e0104384803900e2002c0668101096229f40728aeb2516008c2818e7d1cd501c6066803f00822c24038841a81df184c2f787e303620c8a068c0391cf903360668041152a2c2407284e10cee1fec3d280d1020e2bac94a862701e61252068ca630072010428580cd161203940388acf09c219dc3fd924b152a16b40e480d114fa00cc5828d9d1cfa2af2068ca9501a203ba079c39701c701d458240cd8e56010427284b9152a298c57580f301c5010654a80f9019a01c40d7812102462c0c4e68a63033a01042818c1d0e1e103428a803f00ee3dfa020c0cd010a2c140908a6303c22c0c07c89cd033a048c58586890276010436282a5157a17942f4924b160e04bc53e413b960603e44e6819d019a04845318085160a01c40d781070e1e00fc26e85ab00ee219c201412f8eee0d6a091c16701990486066816701f22c2c55589cd05120c740d68af6819b033407cc071159d03365818b0901f203340908abd00e2028c58580ef00761fe48d38b05060a29f42b48ed915ed048667380cd12ca2c2c2a181f9007e067c4018aeb04422bda066c0f900e2003c0668abd00420e8a066c0f9157a01c454a80a302421a7406641219aba01c4007803b0ff60be43c08b050bca2c1a07cca9501f2075c58487890ea620143a491a7007603bc4b2905f161503e6145807101f21e243a98805161200ec00780ef0292180c05f821481f343cc29140bf8c06164c4d18f9a80f300e49c0407181f22c0c08a8071017e01e4584803b0ff6492c0998b0b024212c409193bd14c5) (ReplayFast.packedGroup 6 0x2be00288e4815b00146a5409f800a254a04ec00518c5026e0028bcc812b001456a408f800a2b12044c00516d5021e0028b1e80fb00145cc4079800a2f02036c005166901860028a9c809b00145a44041800a2dda01dc00516b900e60028afe806700145594015800a2bca007c0051635002e2a484f70186034c11485b0800b0054007800b000a03ac07c4015806600541498291000a00d6116909b122100ce00280870a9213dc2fb8033039e003c01d87fb249600541488005004600cc01a82950526243404f841f050e19143fc91a7001609fc01c82a118ba308c82f8c1a8073002c08980f701c900d60058b0c8067001400a829312220a4484d4015800a03ac00285490cde1a4c02c803b0ff61ee4007800b002a008c237890d083e34ac27c4015800a021c349866f020e00542a48059001e00cc28685490cde17dc24785290106120c30384a9088900ce00280870d2619bc083854909ee005402c84810bee123c6a7825f0c0e025200ac005045a001496a85490cde1a4c02c846f00761fec3dc800f00160054240850f004634ac112803902fe02b49cb8442802b1524337869300b211bc01d8023009a1fe48d387fb0f72002c58c86b91619003e00280078a9243cc2d9891102b21ca49af4005800a00cc0208005806a001c005800f00c22c640a2821b002a2bec6f487f90f5e140c0058a81000a008c0aa8003077a00fc0f58a9908ca219c244828d0df603cc5684061801e00d40a2801500161b1c00382971ebd003e01a800b1632002c58a800f04fe0184005806d048e2b42036c00b1581018607d800b161a0184007c27f001d01860038de90ff2469c3fe800b00c201b4560830b0522008c19890be80db37a43fc91a7001609fc568818515f50186003800b1a56086a01ac06d002a04cc003800b024e2b42002c07912ca0014536402180062e3a002c07900c2001403e8021025217ac5f484230b4a136c01a4061804601f4030808909b600fc0018a5e8113018403e850500f200141738e8d0f3e432421187fb1006113413287b90f923adc073817d0112107c27c84fd08fa05a438b885902d902269078a5e80c301f403c86590d1213447238423083e17ac750800714d2109452940358a864a6401f40058016299c52a800500c200d401d87fb249629643c481d7017d01860448a5514b2018432c814906fd01860268a6c800b022452a8003009a296403080050c06075c0d1838880c319e43fd924b00c21e22044c07d09b600fc26c807d09b600fc2688a5516c602bc026807d09a22e4c26d803f00c2348203ec07900ea299203cc00b14cd0106808803480170104324800b000a00ec3fd87a5013a00fc044807d0d2a0c2c03c808f009a02440de80230c0a026c2f28af081373ad49d78780811f01f489b804080f3010403c807d8112027401f809b001600ec3fd924b0ff2008c18c80bb0f12023c07a807d0ab246e207ac08f0136002c01d87fb017602240bb8afc811f026c005803b0ff6492c05d878903c2008c04487cf0ff2001434e85030a0a03d403e8563072a4f5c159800b00761fec3e780050ac60e5404d804101121fe41c98af90cb2023c58040f58a7e29a205dc09b0176078452c40bb8016001401d87fb01121f3c7178ac281471104195843c811302ec0518041045a0222051c67101760b9404e80410a1e10340518693007e119c2cb886309e5028e1c5890c813b000c02080a301ea09fc044c04d0136002c020809d02f612cc0448311062e15a400b409d823e19c4172809c81eb028c1168040802f005c4e140a38006026c005803b0ff61f3c00280410ce2028c28683ab01a209fc172813525ce0e548ff80f503fa024209ad24b268e4c8499b81e116d1028e020827f000619c40268c1d0136002c00282e5055a06bc08f85530bca0ebc9a3903c8137002c04d80a3026a008c54b803b153e15242d784751525028e020809b0016074405d850d014502ee13f80408137010413f80bb00162a6c2f2803b0ffa026c01140bb8176002c020850d008a028e06880a281eb094c8e540bb80820c2c186800b000a00ec3fd87cf15364b9c1ca85e501761ff401180a3011e026a05dc0410aa64a3435493d6813719240c18a96812b143c8434089800a22e2020c0890082002c01d87fb0f9e00140998553012a17a418281b9097e07ac54d850d027a0e6c04d8003007e47ac20684650ad60e541a5409581122a0c2a9846514de010415c800b00761fec925878914e50226005800500761fec3e78e2f0aa6119203ec65b07f9010603e804100160254044830f0a1e0114290830514ea091c543409580fa1484182808914e5010603e8521060a0224539807d0a420c140268a87001600ec03e8521060a010453a407d811201f4187850d012a154c0288144812b0224005803b0ff2469c04a80bb03c603d45398a7520be2a1a07ac089061e048a05dc08900160c3c09180a3951a00ec3fc91a7153e417c545409581120c3c005803b0ff2469c3fd86b324961f3c0028e2f0aca189414f8a9b02462a2c54681b3153d01f62a98089001601f401d40898aa6028c05d809501ea008c00580050aa61b4c00189e5007e002c01d869d0bca29ec54387f90f5e469c3fd87b9217e0224132924e81eb29bc05dc095001600ec3fd87cf000a154c2f480bb08ca15aa05dc003007e)))) (q (q (ReplayFast.packedGroup 6 0x2a430e401f802a001c001810b026e16940058005003e184c2f787e30bd6107c064800e803f001400380030202002c004864b00da039407385e90b190056003800300120014009809f002a04040a68005000e000c080800901ca16940038003000a040403e865f0026184c2f590e10081005604f808f0272018400280150d26003c2248126802b17ec00340138012001c13f817519ce000c6a780050bd2007c33784330016003c0028031002a004a00fc175000e339c00285e921b6007c007890d083e008c00586290071007e003827f19ce00c40ba80050bd2436c6a78003001600ec00ac10122c1004e02683cd0111001e08f813b0026307400384ef0162381400a80250071004e03a801f04fe004c0f580310116143408f8df101e5004e00f827f006607ac02d80350066075c6588009000e018c00f827f006638e49398309002616cc94d887f0c26063c05e4013803e020c2fb8bf100260a6202dc033003e09fc07f8c1c806b002c00f827f006a04a41848009013a00cc658800703d601d454b807f06e100d6019801f04fe00d491d81ea806b00cc00f827f01fe007c13f8033001e01cc07b8009013a01e40eb8cb1240200d407a805b000901ce00f827f024200ce0308127003e09fc01981dd01f100ce00f827f024e39bc0398c1d1962001c3f79219010e03e474580330cde093a043cc1d000e0f340474073824e01d40a1801f0116047c8264063827a1a7c3a980c280ab193c34f87530f1209f40be87f50ade1b148d782430232097406f80a5065a1da4373403581d6001c7aa80cc803f01cc00a801f000e00d409f800b025211c491484b9069e015201ac075000a32c4004800700c61d4c01a868f00161a7a031c063266e045c0a9406380ea00140048035810e1a24005801f000e052c04781e302d9007e04a8015006a041c030800b1962002400380870d121e0440e81a10072021c6b0801e806b00d400583951962001c03a800500c601e4026813f23961a7c050874725ad018e03a8031001604ec003813f0d8900d6004809f027a01840058007011e021c18b8110800f002400380050bd203e404f808f0072005401a827f000e001434e869b00c20a2c083808700c6025201ac007000a1794007869302720242003c171000e018401c85b3002a0024238808f010e025432f8185006a2072003c007001e179c0bac27f01f105c6003800f0bce05b604f80f882d70e2c1c180a282d304040df41679e8e421408a907882271dfc906408b822604ec045815f86d24d9a045c0910226057c03a86a10d22044c0718f2f011605ac29b40e382760524484872b03fa0404071415fa74604ea089c23504fe01d42858003022606a42ea838b02bd044e11a81130782000c03a850b0a6e366c0afc15f000608d413f80750a16103401881eb0df603ca0afc27f081a00c40f591111f0a0494889415d82ba43e488081151ef505760ae8125026e3e020aecf79023643f20adc11b026e09320abc705026e1c1a0a5c64b0b69050e00281e100c10236046820e827f1a34011403f87ae00fa09bc3e1007d04d6231803e82670f7c01f413187ba00fa092c3e3007d048e1f3803e823b0fbc01f411b87f600fa08ac3e9007d042e1f2803e80ef01dc01f41018b5600fa078c3ed007d03be1ed803e81d30fd401f40e189ae00fa06cc3f1007d033e1fc803e811b130c01f401d87ae0072006c4bb0019018e25d855680a3307436b40358c9e1aba00fc509003d00760708062801b1424006400b8296000c01f800b003a003c04780cf000a049c2d5844900c10076349800b0296000c09a850300a2243411680350bee0c3c1c5801d005e040408e936d10ce050c0468156801704d406c811500161a540a58003007e140c673810b121a0e2c915814303d600c424440d9829604d4281800f19ce03446a780050b8214fc07c802701de11042d280a1026e049a067c0750269030e3c4808e813308bc5954045804e1102015c1eb040e119479b820b209500660b29277087d0026015938d02624bbc00c86910236002413f80450bf601ca022c6a90a2e115c2204009a71a046c2ff875b04d600241b086130b6600c40f586a900560a14078803f0d220bec0a1848880134e3408d875b04d64bbc2ff80190d2217ec0228283066a0f6400481f308ae259400784eb1a5e07ac018910e808b00643ad826b25de47d4142402b8bfe026430980e913164e343ad813125de0064348826b01da036422d802b0bf60114275843b00f500ae135825306c24d4200cc69101860064958809102ea17fc3ad866b019e049409f401980560e7418d80191f3d030e2fc80c304fe03ec1ce831b04f61b02061d2590246069c151863f061d027e89b80fb04fe01ca00cc189003209fc07d93008033062413f92851e1e19b40ad807503a237cc002800f0dde0064099809f0892030a0adc27f03124c0201dc03b01ca02242d0807c82b315cc01f4005800a2c5a039c00500e5055e00281b682a700144ea414f800a1c32018c0050061053600286cc829700142e44145800a164209ec0050aa104ee00284528273001410f4135800a354a099c005121d04a60028c48824f00145354107800a2c4207cc005150903de0028c1e81eb001460840eb800a310a073c005174d03960028bb08187001446240bf800a2f6205dc0051809) (ReplayFast.packedGroup 6 0x2b66b38004815300043be40a791be0012052c0010e0102860008712813f074c002409d8002473204dc00500024eaa04cd22f000902568ce800481270004187409189d20012047c67f0009022e33480048113199c002408789ce0012042c0011595020e0008a5a80ff0004568407d80022b4a03cc67d000901ce0008cf480db1394002405f800a017c2e18005210a017c339800900da00040d78701208501b6356806d0a2a420a036c0050002017c02d86f703a500b62af802c80c34e8c002405f800a016c02f90850cfa1caa02fc05f20ea03a44338f4680bf169402f83831ed2184a02fc5a520f2059c08580ef210249dc83a405d800a16940e9810080af000416d4053a4160012028c001159900de00081ae805f0004546402b80020b6c02d4029800206ac230401d8a1e1442008c0091a490006002801100b60b64014800104622bc2000c005002200a40428aef0056014c00e828900023872014c00500560024029801d05120004008802927463074395805b0cf619f425c805d1396275c02884710cc61a242f58391124614f49c4401d803a00ae002808504fe119200ec00500b60b640088191000200a49d18c1d00a61cac25c901b154d0006002805b05b2014c008808504fe000402b801d054a481c0c8401d800a0074000802f0e56016c33e8196803b001413f80850002015c036802f0d12004401493a3183a018402d82d900a6347c6448be30aba00da000c005003a09fc042805b00560b64792842106c60dbc014872b08120594008811f00c2014c03c807300be0004827905320964144036903902fa09841ba8380803b001413f808500561084014872b081205949d18011023e014c0278b2f0002414c00e905080f3001413f80850012004401493a3183a018402d82d900a601f43448079032214d401b83f680f3001413f808500b60b64029809721521bf2017c00900222bd2015c395005e00aa039c16300a500be002805b05b209bc1b4872b005e19ec1b191fd025a11bc32285cd05fe01e4002801100524e8c60e805b05b2014c39584b9001209fc03982030ea21eac2498bf503221dd44848017139605cc0274073800a004401493a3183a018402981e103ba01ca03ec053002212cc2fa809680f3001400880292746307402d82d900a6193c004827f111e094402b80b90e9a080a015c005002200a49d18c1d00b6047c030872b0cfa014c327807d0012021413f802b0a6a12cc087807880fb001402d801100524e8c60e811f00c20b64395867d00a60024042827f005614d41fb819103ce1dd2014c029000901b6002805b03d6004408f872b0cfa014c7429055011624240cd83f680c301b4002805b005e0182036c00500b602144dd82d900a600440368b8d1746020c5ac406d802230740a4827f00da01f403f40839112008a03fc011029209fc0368c1d010501f64dd80530022052403f819300f901b60028011183a0214004805317264c3c03686890d89015e029801100ad020e002805b05b2014c4dd8b57014e2e5a03fc0050d32188430f80531c8a1caa03ec00500b60b64029801101320a24591407980222ba203ac07101b501ce02989ed17da49ec495406d965217a45c640699fca3f3c09b8fda80c30da442f4053800a014c014c0110e5613b4286840d0052057c0484053800a002400893a3247e2a5c4df85eb15222a4c13c8a9e808f00140808085121100be002872b0d2200bc274851508560014350872b005e103c38c402f90ce00a60028011023e021400880e30de9004613f80050e56016c33e867b05b2014c250849b09ce00a4084936d028e2adc01780d30182035400882051afe01642ce83550ba900a6002872b09ce016c16c8235008e00a48f7836b002204aa023c00500a61cac273805b212219f433d82d9094601840238a4f0801018600284e72122128c24d8069080236ac06580d708560184062810c80d30014848826303d6119403489d10202448c7c88125225501a603b844f0672056c79b40619c7201a4391405ba6ce0012029c0050b72001439584e710ce001439584e700b619ec029405b800a1cac273868100b60dac35490a3061201cc036806108b600ea02dc0050e56139c02d85fa80e732bc9b084aa80db016c0a0806180720184031918080c30184035c0e901de3f2a01cc039023603c409b8fc0807300e47e4803f1fa1018e8c581311fb901867e190bd21ea05444dd820b041a44fc8fe911c80b71b4438180f10e0d01360ab86d0807700ec020c041023603c47e340419fb603a48bf403b9fca461408e919480730474092917a806b07842a64033823614aa018c11701560582016c55d203500962dc800480432b2c04989c8803f1cac00240158bca0082009c5c30009003e8c4919102463f6a005c0850009001e11a8005800a339c0034005802a00e407c8061000e008c346800b0006003c002864b0bd21fbc90c93e90f62078c0b7814b053e03648aa400f802a03e400a8013003e003c09f80050a7e001c001800b024e040411f401f827e002c07c80050bd20024325890d083e008c9f4806b103a186423a92390159004e09f801f0026005400583bd00120014030816f017e053c05d831d013600940a2803106a1009633782910d2a02bc00380030a1e004c488822b0bee24340c58549266214a401680fd02fe)) (q (ReplayFast.packedGroup 6 0x359406c8000802f002c0118009002e004400d801f0012024401f80291a8600c60ce8031000100a6008801f012200fc00a801b004f00d4000401b8022002c00f8009012200345268a430066292c0008993006e025a006c0110122006c005803f018a00044e5800d0826010c007400d80221edc008865f001a0f2c1ca881f01c61ecc10b401b8022002c048803f008e00a40628039001600ec0874015803e002c008801b0122000401e8009007e26ec5368045000a009c0ce80c5002a1782022c00b007e00c408b819d001e2e8c2f280c51749006e00580228023002c00d400380060042021c003009d01060018aec807f000c60e403d8006063201dc0030ab500e60018410806f000c2594033800628da014c0031455009e0018b8c804b000c69c402180062bba00dc003003600845868c1d004a001c011800115de014c48489d1023e02c4018904901d200a2010c0030036007c012800727ce00cc4338909023e015a00dc0030002001c012801f018a006c28693e710ce047c0198021009a12a4032936b00aa030c11b80930bde0e1401340339b56162a00dc003018a00240008c1d00362bc49d785e502d2297a00dc0c50002006c534800300e2307400f84b90d1617943079228805f000c08f80b92091006e0018c1d0202006c3058c768047000c000808500fe020c0f08089004a023c06284b9005e01c403e876b004500be001808500c2014460e80bd0d0900ae0048d468053067424c83770f4a00ca000ca550002002c54c401d825e0c8a000c0030002192c00480c5003e12e454d85e500c200bc54b89bf183a393c9a64001820200744df80770006022401289bf0136001c004802f10ce2a7c08f805d1e9a0c5c000401d800613b400f401780062bd2000c003000203ec00b4001800600041fb401b820201d2007c0dd0c3e188493f40038036000c05f800f0a1e1704022401b803a006c007850f01a20df407682d4803b000c7618003004a022404780b7094600846cd803a8037006c0128637014e002428a808f010e025401d401b804a18dc047808710cd003e0048003004600a4034800f0a2a43fc00d803f21ee011c01e811d0a1e061c7be401b80d2003c28a90ff2122006c7bf8047019e440a00dc02b006e01a4045808f012a424454b864f157e0a2c28a8b13085600e4200805b0036034c0288b97062e09c2007c02b006e2a5c3278abf05161454589808b01be003c848842b004a023c04a801b0152022c02f80591c9a152405880bb02020e3200dc4b908ea197c346808b077a100402d815508ba166c26587b0801f00ac045803f008e143c0c3801d001e1294082801b0c8a162406a80d325f500fe01f919522fe010407781b5231100fe01f80f1008204dc0da9178807f461408e803f1fca06d48c740378a4200dc00f84b9008e008c28a80490086019c06480a90096002c058810103c24614897811d0e4e3f92033d0ff220a03c487b404b8a0a148406f80c9014a11d4327808d02b23a6c2f585c71c4202ea021c01f094200ac848849b006e008c02485210a2a011c153804b020a032c06a844701a6117493c804300ce016c16481ef021a299c0548a5521fe437487290ef21a204d40ed8e0e8097148428a80388093148428a80470972107c1c580492122057406f80a508ea10d474d804b024a3f92024c38b008e008402482ae806f148401b405580d6015419c406b82ba173c0ad844e80d3142c036853a80c7067426980b30f45016e035805a80bf01bc02d405d857a016a023c07900b500a601b80290159001e0128006804310640104007806e002c00f8089000e027c29885331e5e011c02e816b0075017600f804700ba0274200405d803e022404f8f2f0a6200ea023c05b0112027c00f80071e5e008408f800b009a026c0378057072a020429981490002242402383f70146107c06286130b964d1a02bc05f00ab015409b811b1e8501567a6812520fd012e09b81151fb500e603480db232a04548c440058122021c576400180b600e40028001046e030400580990096297c0708a6714aa1194038860f0bbd012e02d8237001607ac060803901320014000811f00ee11944338f368073000408f8c1d006e002c02582370192119401c404b846e07ac2329038800b000408f89bb137e07740028c1d001600e601b823703d637bc81c80b10bd21b12002c05b00ae02bc02d89c9137626fc00080c100160774152874f0fa6274402e807112d9000606b814900c603149a3868b0bce00e44df81dd0096307402791bf259a1fd43c086270fa61ddc1ae8001000a242419d85a500aa3a5c0504005800a338c25c92fe8097012c00589088097018402393470bce08dc19d853f0f9a1f74012804a807303149a385e70d16052411b80630072002c030890905fa01dc023890313e100e660e88730169008602d807b00f200e401040e380b601ec03c841881bf028457c40db80d2049408d918e81b33cac08987ac80c719343278a90801f003c0318fcf02663f7a031c0cf024a4632010c063004101ae15b810280c701ac03140219f86460408a91748003000401040d7800216da069c0010d2d001612b8004819b4e2c00240c980020dea062c72f0009030e0bc80048183000437b40bf8a5e001205ec00102f502ee00082c0817300041d740b180020e92057d3a70009) (q (ReplayFast.packedGroup 4 0x111400c821d0d420072000c003002a004400580010046018401f80cd0972149a000c00b002200040028013018a018401f80cd0972001c0208009022e003c016802e80130044006800380220004002800900c200fc0018a4b0082006c6a140038022000400280c50012018401f8003002e2944012801b806a29b200bc0110016008c002864b0012018401f868b0bca1e043bb8017241a00ca00bc011000a018401f80010bca002406684b9006e003a001c001000a03140048a43000635243588198802b0044006c0cd09720032002c00b002200240308001004600146b28021149a03640154005800a26ec0088061007e006c00a8011001601845d140058022002c011800100c200fc06684b9000a003400d80ab002e1ddc106854d241a34f200dc0110016008c030803f019a12e42938040802f00440058013019a12e4006800100c2031401f8007022e00bc0074015801600040318022800b004400284b90199001600580230022006c00f8091007e00542938004802b0044005801b003e024401f8027002a00c469e40158022006c00f8091007e00c40088027002e1a2400d8015003e024400081e1018e17940628d3e804f004400d8015003e024401f80270022002c048800101b22c3200bc0110016006c00f80090122005c03980210056) (ReplayFast.packedGroup 0 0x8011019a059400984090112026c02f80010022033420780c50112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35416 : (runProg 6 (evenMask 217) (s35416,get4 s35416 0) p35416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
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
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h47 h64 h76 h78 h84 h88 h90 h102 h104 h107 h109 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u51 := (R u115 Z2613 115)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s35416 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,Z6897,(R u1 Z4 1)⟩,⟨(R Z943 u51 51),(R (R Z4798 u76 76) u90 90),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1846,Z5308,Z1846,Z1846⟩,⟨(R u120 (R u115 Z2857 115) 120),(R Z6151 u104 104),(R u120 (R u115 Z2857 115) 120),(R u120 (R u115 Z2857 115) 120)⟩⟩,⟨⟨Z180,(R (R (R Z4086 u14 14) u78 78) u107 107),(R Z7163 u104 104),Z180⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z4931 u14 14) u78 78),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R u121 Z2119 121),Z5447,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3119 u128 128),(R Z6392 u47 47),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4280 u90 90) u107 107),(R Z7481 u104 104),(R u65 Z418 65)⟩,⟨Z1496,(R (R (R Z5028 u14 14) u78 78) u107 107),Z1496,Z1496⟩,⟨(R Z2321 u47 47),Z5668,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3415,Z6650,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),Z4587,(R Z7810 u104 104),(R u7 Z719 7)⟩,⟨(R u1 Z1678 1),(R Z5132 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u115 Z2645 115),Z5962,(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3620,Z6791,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3885,Z7037,(R u65 Z24 65)⟩,⟨Z1051,(R Z4842 u76 76),Z1051,Z1051⟩,⟨Z1885,(R Z5345 u90 90),Z1885,Z1885⟩,⟨(R u57 Z2944 57),Z6212,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z247,(R (R Z4126 u84 84) u90 90),Z7201,Z247⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4952 u14 14) u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2173,(R Z5482 u109 109),Z2173,Z2173⟩,⟨(R u126 Z3198 126),Z6448,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4338 u109 109),(R Z7547 u104 104),(R (R Z490 u76 76) u90 90)⟩,⟨Z1568,(R (R Z5057 u84 84) u90 90),Z1568,Z1568⟩,⟨Z2454,(R Z5757 u107 107),Z2454,Z2454⟩,⟨Z3472,Z6713,Z3472,Z3472⟩⟩,⟨⟨(R Z779 u14 14),Z4668,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u102 Z1743 102),(R (R Z5171 u84 84) u109 109),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u115 Z2664 115),Z6004,(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3696,(R Z6819 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3998 u76 76),Z7075,(R u1 Z40 1)⟩,⟨(R Z1101 u30 30),(R (R Z4874 u76 76) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z5378 u90 90),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2961 121),Z6280,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4166 u84 84),(R Z7275 u47 47),(R u71 Z320 71)⟩,⟨Z1376,(R (R Z4973 u14 14) u78 78),Z1376,Z1376⟩,⟨Z2246,Z5528,Z2246,Z2246⟩,⟨(R Z3261 u128 128),(R Z6544 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4392 u109 109),(R Z7623 u104 104),(R Z540 u76 76)⟩,⟨Z1592,(R (R Z5078 u84 84) u90 90),Z1592,Z1592⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z5800 u107 107),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3528,Z6740,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4736 u14 14) u76 76) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1770,(R Z5206 u90 90),Z1770,Z1770⟩,⟨(R u120 Z2704 120),Z6040,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3741,Z6856,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4055 u14 14) u78 78),Z7105,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2024 u104 104),(R Z5414 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3031 57),(R Z6340 u47 47),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4231,Z7416,(R u7 Z338 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z4996 u14 14) u78 78),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2262,Z5611,Z2262,Z2262⟩,⟨Z3355,Z6588,Z3355,Z3355⟩⟩,⟨⟨(R Z572 u28 28),Z4442,(R (R Z7751 u28 28) u47 47),(R Z572 u28 28)⟩,⟨(R u88 Z1634 88),(R Z5102 u84 84),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2576,Z5839,Z2576,Z2576⟩,⟨Z3593,Z6760,Z3593,Z3593⟩⟩,⟨⟨Z879,(R (R Z4762 u76 76) u84 84),Z879,Z879⟩,⟨Z1824,Z5254,Z1824,Z1824⟩,⟨(R Z2769 u118 118),(R Z6090 u47 47),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3805,Z6879,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R Z6912 u104 104),(R u1 Z12 1)⟩,⟨Z974,(R Z4809 u76 76),Z974,Z974⟩,⟨Z1853,(R (R Z5318 u90 90) u107 107),Z1853,Z1853⟩,⟨(R u115 Z2862 115),Z6164,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4092 u14 14) u78 78) u109 109),(R Z7167 u47 47),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1239 57),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2141,(R Z5464 u107 107),Z2141,Z2141⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6398,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4290 u90 90),(R Z7496 u104 104),(R u65 Z427 65)⟩,⟨(R u126 Z1530 126),(R (R (R Z5034 u14 14) u78 78) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2360 62),(R Z5674 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,Z6668,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),(R Z4616 u107 107),(R (R Z7824 u47 47) u104 104),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R (R Z5149 u84 84) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u115 Z2649 115),Z5972,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3645,Z6798,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3918,(R Z7043 u28 28),(R u65 Z28 65)⟩,⟨Z1064,(R Z4848 u76 76),Z1064,Z1064⟩,⟨(R Z1895 u38 38),(R Z5351 u90 90),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2948 57),Z6228,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4135 u84 84),Z7213,(R u102 Z286 102)⟩,⟨Z1355,(R (R (R Z4957 u14 14) u78 78) u107 107),Z1355,Z1355⟩,⟨Z2186,Z5495,Z2186,Z2186⟩,⟨(R u126 Z3209 126),Z6464,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z497,Z4364,(R (R Z7558 u47 47) u104 104),Z497⟩,⟨Z1574,(R Z5063 u84 84),Z1574,Z1574⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5764 u109 109),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3503,Z6722,Z3503,Z3503⟩⟩,⟨⟨Z804,Z4686,Z804,Z804⟩,⟨(R u102 Z1750 102),(R Z5177 u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2681,Z6014,Z2681,Z2681⟩,⟨Z3712,(R Z6840 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4014 u76 76) u107 107),Z7080,(R u65 Z62 65)⟩,⟨(R u88 Z1105 88),(R Z4885 u76 76),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u7 Z1981 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6294,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4187 u84 84),(R Z7285 u104 104),(R u71 Z325 71)⟩,⟨Z1384,(R (R Z4979 u14 14) u78 78),Z1384,Z1384⟩,⟨Z2250,(R Z5553 u107 107),Z2250,Z2250⟩,⟨Z3322,(R Z6554 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z545 u107 107),Z4399,(R Z7630 u47 47),(R Z545 u107 107)⟩,⟨Z1598,(R (R Z5086 u84 84) u90 90),Z1598,Z1598⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z5813 u107 107),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3563,Z6744,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4741 u14 14) u76 76) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u51 51),Z5216,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨Z2735,Z6048,Z2735,Z2735⟩,⟨Z3762,Z6861,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4062 u14 14) u78 78),(R (R Z7132 u28 28) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R (R Z4917 u14 14) u78 78) u84 84),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5423 u109 109),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z3048 121),Z6352,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4255 u90 90),(R Z7449 u28 28),(R u71 Z361 71)⟩,⟨Z1461,(R (R (R Z5012 u14 14) u78 78) u107 107),Z1461,Z1461⟩,⟨Z2285,(R Z5619 u107 107),Z2285,Z2285⟩,⟨Z3373,Z6600,Z3373,Z3373⟩⟩,⟨⟨(R Z620 u14 14),(R Z4478 u107 107),(R (R (R Z7760 u28 28) u47 47) u104 104),(R Z620 u14 14)⟩,⟨(R u88 Z1643 88),(R Z5111 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2585,Z5849,Z2585,Z2585⟩,⟨Z3606,Z6772,Z3606,Z3606⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4775 u76 76) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1828,Z5275,Z1828,Z1828⟩,⟨(R u62 Z2790 62),Z6108,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3824,Z6884,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,Z6939,(R u1 Z16 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z4825 u76 76),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z1860,(R Z5325 u90 90),Z1860,Z1860⟩,⟨(R u120 (R u88 Z2911 88) 120),Z6180,(R u120 (R u88 Z2911 88) 120),(R u120 (R u88 Z2911 88) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4099 u14 14) u78 78),Z7189,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2157,Z5471,Z2157,Z2157⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6412 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z436,(R Z4310 u90 90),(R Z7524 u28 28),Z436⟩,⟨Z1553,(R (R Z5040 u14 14) u78 78),Z1553,Z1553⟩,⟨Z2435,Z5687,Z2435,Z2435⟩,⟨Z3437,(R (R Z6680 u47 47) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z746 71),(R Z4635 u109 109),(R (R Z7843 u47 47) u104 104),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z5155 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u115 Z2656 115),Z5982,(R u115 Z2656 115),(R u115 Z2656 115)⟩,⟨Z3656,Z6804,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3975 u14 14) u76 76) u78 78),Z7049,(R u65 Z32 65)⟩,⟨Z1073,(R Z4862 u76 76),Z1073,Z1073⟩,⟨(R u102 Z1903 102),(R Z5356 u90 90),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2953 121),Z6244,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4142 u84 84),(R Z7224 u47 47),(R u7 Z305 7)⟩,⟨(R Z1364 u28 28),(R (R Z4962 u14 14) u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2204,Z5508,Z2204,Z2204⟩,⟨(R Z3233 u64 64),(R Z6474 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z506,Z4372,(R Z7565 u47 47),Z506⟩,⟨Z1581,(R Z5067 u84 84),Z1581,Z1581⟩,⟨Z2487,Z5773,Z2487,Z2487⟩,⟨Z3509,Z6731,Z3509,Z3509⟩⟩,⟨⟨(R Z808 u78 78),Z4692,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1754,(R Z5192 u84 84),Z1754,Z1754⟩,⟨(R (R Z2689 u51 51) u56 56),Z6024,(R (R Z2689 u51 51) u56 56),(R (R Z2689 u51 51) u56 56)⟩,⟨Z3718,(R Z6844 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4027 u76 76),Z7088,(R u65 Z66 65)⟩,⟨(R u88 Z1114 88),(R Z4900 u76 76),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u7 Z1993 7),(R (R Z5395 u90 90) u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6310 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4195,(R Z7304 u47 47),(R u71 Z329 71)⟩,⟨Z1390,(R (R Z4985 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2254,Z5568,Z2254,Z2254⟩,⟨Z3331,(R Z6562 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z551,Z4414,(R Z7737 u28 28),Z551⟩,⟨Z1603,(R Z5090 u84 84),Z1603,Z1603⟩,⟨(R u121 Z2551 121),(R Z5821 u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3569,Z6749,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4745 u14 14) u76 76) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u115 Z1803 115),Z5223,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨Z2744,Z6056,Z2744,Z2744⟩,⟨Z3778,Z6867,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4068 u14 14) u78 78),Z7143,Z153⟩,⟨(R u71 Z1169 71),(R (R Z4922 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),Z5430,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z6368,Z3071,Z3071⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4264 u90 90),Z7459,(R u88 (R u71 Z366 71) 88)⟩,⟨(R Z1472 u30 30),(R (R Z5017 u14 14) u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5631 u109 109),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3380,Z6622,Z3380,Z3380⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4510,(R Z7765 u28 28),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1655 u128 128),(R (R Z5118 u84 84) u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2608 u118 118),Z5890,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3612,Z6780,Z3612,Z3612⟩⟩,⟨⟨(R Z915 u90 90),(R Z4782 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1832,(R Z5285 u109 109),Z1832,Z1832⟩,⟨(R (R Z2848 u51 51) u56 56),Z6116,(R (R Z2848 u51 51) u56 56),(R (R Z2848 u51 51) u56 56)⟩,⟨Z3835,Z6888,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R Z6972 u28 28),(R u65 Z20 65)⟩,⟨Z1044,(R Z4834 u76 76),Z1044,Z1044⟩,⟨(R Z1867 u104 104),(R (R Z5332 u90 90) u109 109),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2940 57),(R Z6196 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4115 u14 14) u78 78),(R Z7197 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2162,(R Z5477 u107 107),Z2162,Z2162⟩,⟨(R u62 Z3182 62),(R Z6432 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z460,Z4318,(R Z7536 u47 47),Z460⟩,⟨Z1558,(R (R Z5046 u14 14) u78 78),Z1558,Z1558⟩,⟨(R (R Z2450 u107 107) u109 109),Z5697,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3447,Z6696,Z3447,Z3447⟩⟩,⟨⟨Z754,Z4650,Z754,Z754⟩,⟨(R Z1735 u38 38),(R (R Z5163 u84 84) u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u115 Z2660 115),Z5994,(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3670,(R Z6813 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3986 u76 76) u90 90),Z7068,(R u1 Z36 1)⟩,⟨Z1082,(R (R (R Z4868 u76 76) u107 107) u109 109),Z1082,Z1082⟩,⟨(R u102 Z1959 102),(R (R Z5373 u90 90) u107 107),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2957 121),Z6264,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4154 u84 84) u107 107),(R Z7253 u28 28),(R u7 Z316 7)⟩,⟨Z1370,(R (R Z4967 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2242,Z5522,Z2242,Z2242⟩,⟨Z3257,Z6492,Z3257,Z3257⟩⟩,⟨⟨Z515,Z4384,(R (R Z7594 u28 28) u47 47),Z515⟩,⟨Z1586,(R (R Z5073 u84 84) u90 90),Z1586,Z1586⟩,⟨(R (R Z2505 u104 104) u128 128),Z5785,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3519,Z6735,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),Z4732,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z5198 u90 90),Z1758,Z1758⟩,⟨(R u120 (R u115 Z2697 115) 120),Z6030,(R u120 (R u115 Z2697 115) 120),(R u120 (R u115 Z2697 115) 120)⟩,⟨Z3735,Z6849,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4049 u14 14) u78 78) u84 84),Z7100,(R u65 Z70 65)⟩,⟨Z1129,(R (R (R Z4907 u14 14) u78 78) u84 84),Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z5404 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),Z6322,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4215,Z7404,(R u71 Z333 71)⟩,⟨Z1427,(R (R Z4992 u14 14) u78 78),Z1427,Z1427⟩,⟨Z2258,Z5588,Z2258,Z2258⟩,⟨Z3341,Z6572,Z3341,Z3341⟩⟩,⟨⟨Z559,Z4420,(R (R Z7745 u28 28) u47 47),Z559⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5096 u84 84),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2567,(R Z5827 u109 109),Z2567,Z2567⟩,⟨Z3575,Z6755,Z3575,Z3575⟩⟩,⟨⟨Z866,(R (R Z4751 u76 76) u84 84),Z866,Z866⟩,⟨Z1820,Z5245,Z1820,Z1820⟩,⟨Z2761,Z6074,Z2761,Z2761⟩,⟨Z3799,(R Z6874 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4076 u14 14) u78 78),(R Z7153 u104 104),Z162⟩,⟨(R u71 Z1175 71),(R (R Z4927 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),Z5441,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6380,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4275 u90 90),(R Z7469 u104 104),(R u1 Z392 1)⟩,⟨Z1484,(R (R (R Z5022 u14 14) u78 78) u107 107),Z1484,Z1484⟩,⟨(R Z2316 u47 47),Z5652,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3386,Z6638,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),Z4562,(R Z7800 u47 47),(R u7 Z707 7)⟩,⟨(R u1 Z1668 1),(R Z5126 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u115 Z2640 115),Z5956,(R u115 Z2640 115),(R u115 Z2640 115)⟩,⟨Z3616,Z6786,Z3616,Z3616⟩⟩,⟨⟨Z938,(R (R Z4792 u76 76) u90 90),Z938,Z938⟩,⟨Z1836,Z5292,Z1836,Z1836⟩,⟨(R u120 Z2853 120),Z6136,(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3858,Z6893,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R Z6898 u47 47),(R u1 Z5 1)⟩,⟨(R u115 Z958 115),(R Z4803 u76 76),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1847,Z5309,Z1847,Z1847⟩,⟨(R u120 (R u115 Z2858 115) 120),(R Z6152 u104 104),(R u120 (R u115 Z2858 115) 120),(R u120 (R u115 Z2858 115) 120)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4087 u14 14) u78 78) u107 107),(R (R Z7164 u47 47) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z4933 u14 14) u78 78),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R (R Z2131 u107 107) u109 109),Z5448,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R Z3120 u128 128),Z6394,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4282 u90 90) u109 109),(R Z7483 u47 47),(R u65 Z421 65)⟩,⟨Z1497,(R (R (R Z5029 u14 14) u78 78) u109 109),Z1497,Z1497⟩,⟨Z2348,Z5670,Z2348,Z2348⟩,⟨Z3417,Z6652,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z722 7),(R Z4594 u107 107),(R Z7812 u47 47),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5136 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2646 115),Z5964,(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3633,Z6794,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,Z7038,(R u65 Z25 65)⟩,⟨Z1054,(R Z4843 u76 76),Z1054,Z1054⟩,⟨Z1888,(R Z5346 u90 90),Z1888,Z1888⟩,⟨(R u57 Z2945 57),(R Z6216 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4130 u84 84),Z7202,(R Z268 u14 14)⟩,⟨(R Z1312 u28 28),(R (R Z4953 u14 14) u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2177,(R Z5484 u109 109),Z2177,Z2177⟩,⟨(R u126 Z3199 126),(R Z6454 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4342,Z7550,(R (R Z491 u78 78) u90 90)⟩,⟨Z1569,(R Z5058 u84 84),Z1569,Z1569⟩,⟨Z2472,(R Z5759 u107 107),Z2472,Z2472⟩,⟨Z3498,Z6716,Z3498,Z3498⟩⟩,⟨⟨(R Z780 u14 14),Z4670,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u102 Z1744 102),(R Z5172 u84 84),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u115 Z2665 115),Z6008,(R u115 Z2665 115),(R u115 Z2665 115)⟩,⟨Z3707,Z6820,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4002 u76 76),(R Z7077 u104 104),(R u1 Z41 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z4875 u76 76) u107 107),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5380 u90 90),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2962 121),(R Z6284 u47 47),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4182 u84 84),Z7276,(R u71 Z321 71)⟩,⟨Z1377,(R (R Z4975 u14 14) u78 78),Z1377,Z1377⟩,⟨Z2247,Z5531,Z2247,Z2247⟩,⟨Z3317,(R Z6548 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4394,(R (R Z7624 u47 47) u104 104),(R (R Z541 u76 76) u107 107)⟩,⟨Z1594,(R (R (R Z5080 u84 84) u90 90) u109 109),Z1594,Z1594⟩,⟨(R u121 Z2538 121),(R Z5801 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3530,Z6741,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4737 u14 14) u76 76) u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1787,(R Z5207 u90 90),Z1787,Z1787⟩,⟨(R u120 Z2709 120),Z6042,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3756,(R Z6858 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4058 u14 14) u78 78) u90 90),Z7112,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2048,(R Z5417 u90 90),Z2048,Z2048⟩,⟨(R u57 Z3034 57),Z6342,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4239,(R Z7418 u104 104),(R u7 Z339 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4998 u14 14) u78 78),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2279,Z5613,Z2279,Z2279⟩,⟨Z3357,(R Z6592 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z599,Z4448,(R Z7752 u28 28),Z599⟩,⟨(R u88 Z1637 88),(R Z5105 u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2581,Z5841,Z2581,Z2581⟩,⟨Z3594,(R Z6761 u47 47),Z3594,Z3594⟩⟩,⟨⟨Z882,(R (R Z4768 u76 76) u90 90),Z882,Z882⟩,⟨Z1825,(R Z5268 u107 107),Z1825,Z1825⟩,⟨(R Z2770 u118 118),(R Z6092 u47 47),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3806,Z6880,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3873,Z6920,(R u1 Z13 1)⟩,⟨Z980,(R Z4811 u76 76),Z980,Z980⟩,⟨Z1854,(R (R Z5319 u90 90) u109 109),Z1854,Z1854⟩,⟨(R u115 Z2863 115),Z6168,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4094 u14 14) u78 78),Z7168,(R (R Z192 u76 76) u84 84)⟩,⟨(R u57 Z1242 57),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z5466,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6400,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4291 u90 90),(R Z7498 u47 47),(R u65 Z428 65)⟩,⟨(R u126 Z1535 126),(R (R (R Z5035 u14 14) u78 78) u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),(R Z5678 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,Z6672,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),(R Z4618 u107 107),(R Z7825 u104 104),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z5150 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u115 Z2651 115),Z5974,(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3647,Z6799,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3935,Z7044,(R u65 Z29 65)⟩,⟨Z1067,(R (R Z4859 u76 76) u107 107),Z1067,Z1067⟩,⟨Z1897,(R Z5353 u90 90),Z1897,Z1897⟩,⟨(R u121 Z2949 121),Z6232,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4136 u84 84),Z7214,(R u102 Z289 102)⟩,⟨Z1358,(R (R (R Z4958 u14 14) u78 78) u109 109),Z1358,Z1358⟩,⟨Z2187,Z5498,Z2187,Z2187⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6466,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z499,Z4366,(R Z7559 u104 104),Z499⟩,⟨Z1577,(R (R Z5064 u84 84) u107 107),Z1577,Z1577⟩,⟨(R Z2480 u64 64),(R Z5766 u109 109),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3505,Z6727,Z3505,Z3505⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4688,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u102 Z1751 102),(R Z5181 u84 84),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2682,Z6016,Z2682,Z2682⟩,⟨Z3713,(R Z6841 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4018 u76 76) u109 109),Z7082,(R u65 Z63 65)⟩,⟨Z1107,(R Z4888 u76 76),Z1107,Z1107⟩,⟨(R u7 Z1984 7),(R (R Z5390 u90 90) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6296,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4188 u84 84),(R Z7287 u47 47),(R u71 Z326 71)⟩,⟨Z1386,(R (R Z4981 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2251,(R Z5560 u109 109),Z2251,Z2251⟩,⟨Z3323,(R Z6556 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z547,Z4400,(R (R Z7647 u28 28) u104 104),Z547⟩,⟨Z1600,(R (R Z5087 u84 84) u90 90),Z1600,Z1600⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z5816 u107 107),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3564,(R Z6745 u47 47),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u51 51),Z5218,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2740,Z6050,Z2740,Z2740⟩,⟨Z3763,(R Z6864 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4063 u14 14) u78 78),(R Z7133 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R Z2055 u56 56),Z5425,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u115 Z3055 115) 121),Z6356,(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4259 u90 90),(R (R Z7450 u28 28) u47 47),(R u71 Z362 71)⟩,⟨(R Z1469 u30 30),(R (R (R Z5013 u14 14) u78 78) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2289 u107 107),(R Z5623 u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3375,(R Z6610 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z621 u14 14),Z4486,(R (R Z7761 u28 28) u104 104),(R Z621 u14 14)⟩,⟨Z1644,(R Z5113 u84 84),Z1644,Z1644⟩,⟨Z2586,Z5858,Z2586,Z2586⟩,⟨Z3609,Z6775,Z3609,Z3609⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4777 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1829,Z5276,Z1829,Z1829⟩,⟨Z2825,Z6112,Z2825,Z2825⟩,⟨Z3825,Z6885,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3877,(R Z6941 u104 104),(R u1 Z17 1)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z4828 u76 76),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1864,(R Z5326 u90 90),Z1864,Z1864⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6184,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4100 u14 14) u78 78),(R Z7192 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z4943 u14 14) u78 78) u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2159,Z5472,Z2159,Z2159⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6416,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z440,(R Z4311 u90 90),(R (R Z7526 u28 28) u104 104),Z440⟩,⟨Z1554,(R (R Z5041 u14 14) u78 78),Z1554,Z1554⟩,⟨Z2437,Z5691,Z2437,Z2437⟩,⟨Z3439,(R Z6682 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z748 71),(R Z4644 u109 109),(R Z7844 u104 104),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z5156 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u115 Z2657 115),Z5984,(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3658,(R Z6808 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3976 u14 14) u76 76) u78 78),(R Z7050 u47 47),(R u65 Z33 65)⟩,⟨Z1074,(R Z4864 u76 76),Z1074,Z1074⟩,⟨(R Z1923 u109 109),(R Z5357 u90 90),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2954 121),Z6248,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4149 u84 84),Z7225,(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),(R (R Z4964 u14 14) u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2209,(R Z5513 u109 109),Z2209,Z2209⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6476 u104 104),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z509,Z4374,(R Z7588 u28 28),Z509⟩,⟨Z1582,(R Z5069 u84 84),Z1582,Z1582⟩,⟨Z2493,Z5775,Z2493,Z2493⟩,⟨Z3512,Z6732,Z3512,Z3512⟩⟩,⟨⟨(R Z809 u76 76),Z4716,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1755 102),(R Z5193 u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 (R u115 Z2693 115) 120),Z6026,(R u120 (R u115 Z2693 115) 120),(R u120 (R u115 Z2693 115) 120)⟩,⟨Z3719,(R (R Z6845 u28 28) u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4035 u76 76),(R Z7090 u104 104),(R u65 Z67 65)⟩,⟨(R u88 Z1116 88),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u7 Z1996 7),(R Z5397 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6312 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4197,Z7314,(R u71 Z330 71)⟩,⟨Z1391,(R (R Z4987 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2255,Z5576,Z2255,Z2255⟩,⟨Z3333,(R Z6564 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z553,Z4416,(R Z7739 u28 28),Z553⟩,⟨Z1604,(R Z5092 u84 84),Z1604,Z1604⟩,⟨Z2560,(R Z5822 u109 109),Z2560,Z2560⟩,⟨Z3570,Z6750,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4747 u14 14) u76 76) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),(R Z5227 u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2745,(R Z6062 u28 28),Z2745,Z2745⟩,⟨Z3780,Z6870,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4070 u14 14) u78 78),Z7145,Z158⟩,⟨(R u71 Z1171 71),(R (R Z4923 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z5435 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3092 u64 64),Z6370,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4266 u90 90),Z7461,(R u88 (R u71 Z368 71) 88)⟩,⟨Z1475,(R (R Z5019 u14 14) u78 78),Z1475,Z1475⟩,⟨(R (R Z2293 u76 76) u107 107),Z5634,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3382,Z6632,Z3382,Z3382⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4511,(R Z7794 u47 47),(R (R Z650 u78 78) u109 109)⟩,⟨Z1659,(R (R Z5119 u84 84) u109 109),Z1659,Z1659⟩,⟨Z2610,Z5918,Z2610,Z2610⟩,⟨Z3613,(R Z6783 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4787 u76 76) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,(R Z5286 u109 109),Z1833,Z1833⟩,⟨(R (R Z2850 u51 51) u56 56),Z6124,(R (R Z2850 u51 51) u56 56),(R (R Z2850 u51 51) u56 56)⟩,⟨Z3837,Z6889,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R (R Z6996 u28 28) u104 104),(R u65 Z21 65)⟩,⟨Z1046,(R Z4836 u76 76),Z1046,Z1046⟩,⟨(R Z1869 u104 104),(R Z5334 u90 90),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2941 57),Z6200,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4116 u14 14) u78 78),Z7198,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1282 u90 90),(R (R (R Z4948 u14 14) u78 78) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2164,(R Z5479 u107 107),Z2164,Z2164⟩,⟨(R u62 Z3188 62),(R Z6440 u47 47),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z462 u14 14),Z4322,Z7539,(R Z462 u14 14)⟩,⟨Z1559,(R (R Z5052 u14 14) u78 78),Z1559,Z1559⟩,⟨(R Z2451 u109 109),(R (R Z5753 u107 107) u109 109),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3469,(R Z6702 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z758,Z4658,Z758,Z758⟩,⟨(R u102 Z1739 102),(R (R Z5164 u84 84) u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u115 Z2661 115),Z5996,(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3689,Z6814,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3990 u76 76),Z7069,(R u1 Z37 1)⟩,⟨Z1095,(R (R Z4869 u76 76) u107 107),Z1095,Z1095⟩,⟨(R u102 Z1968 102),(R (R Z5374 u90 90) u109 109),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2958 121),Z6268,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4155 u84 84) u107 107),(R (R Z7254 u28 28) u47 47),(R u7 Z317 7)⟩,⟨Z1372,(R (R Z4969 u14 14) u78 78),Z1372,Z1372⟩,⟨Z2243,(R Z5523 u107 107),Z2243,Z2243⟩,⟨(R Z3258 u128 128),(R Z6534 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z518,(R Z4386 u107 107),(R Z7595 u28 28),Z518⟩,⟨Z1588,(R (R Z5074 u84 84) u90 90),Z1588,Z1588⟩,⟨(R (R Z2506 u104 104) u128 128),Z5788,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3521,Z6736,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,(R (R Z5200 u90 90) u109 109),Z1762,Z1762⟩,⟨(R u120 (R u115 Z2698 115) 120),Z6031,(R u120 (R u115 Z2698 115) 120),(R u120 (R u115 Z2698 115) 120)⟩,⟨Z3737,Z6852,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4050 u14 14) u78 78) u84 84),(R Z7102 u104 104),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R Z5406 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z6324,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,(R Z4219 u107 107),(R Z7406 u104 104),Z334⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z4993 u14 14) u78 78) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2259,(R Z5589 u107 107),Z2259,Z2259⟩,⟨Z3351,Z6576,Z3351,Z3351⟩⟩,⟨⟨Z561,Z4422,(R Z7746 u28 28),Z561⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5098 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2570,(R Z5833 u109 109),Z2570,Z2570⟩,⟨Z3579,Z6756,Z3579,Z3579⟩⟩,⟨⟨Z873,(R (R (R Z4752 u76 76) u84 84) u90 90),Z873,Z873⟩,⟨Z1821,Z5248,Z1821,Z1821⟩,⟨Z2764,Z6076,Z2764,Z2764⟩,⟨Z3800,(R (R Z6875 u47 47) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4082 u14 14) u78 78),Z7154,Z163⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R (R Z4928 u14 14) u78 78) u107 107),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨(R u57 Z2100 57),Z5444,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3107,(R Z6382 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z396 1),(R Z4276 u90 90),(R Z7471 u47 47),(R u1 Z396 1)⟩,⟨Z1487,(R (R (R Z5023 u14 14) u78 78) u107 107),Z1487,Z1487⟩,⟨(R Z2318 u47 47),(R Z5663 u107 107),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3388,(R Z6644 u47 47),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),Z4567,Z7801,(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5128 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u115 Z2642 115),Z5957,(R u115 Z2642 115),(R u115 Z2642 115)⟩,⟨Z3617,(R Z6788 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R Z940 u51 51),(R (R Z4793 u76 76) u90 90),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1837,Z5294,Z1837,Z1837⟩,⟨(R u120 Z2854 120),Z6144,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3859,Z6894,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z6899,(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R (R Z4804 u76 76) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,Z5312,Z1848,Z1848⟩,⟨(R u120 Z2859 120),Z6155,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4088 u14 14) u78 78) u107 107),(R Z7165 u104 104),(R Z189 u76 76)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z4935 u14 14) u78 78),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2136,Z5452,Z2136,Z2136⟩,⟨(R Z3123 u128 128),Z6395,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4283 u90 90) u109 109),(R Z7486 u47 47),(R u65 Z422 65)⟩,⟨Z1498,(R (R (R Z5030 u14 14) u78 78) u109 109),Z1498,Z1498⟩,⟨(R u62 Z2351 62),Z5671,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,(R Z6656 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),(R Z4599 u107 107),(R Z7815 u47 47),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R Z5137 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u115 Z2647 115),Z5968,(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3642,(R Z6796 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3895 u76 76),Z7040,(R u65 Z26 65)⟩,⟨Z1056,(R Z4845 u76 76),Z1056,Z1056⟩,⟨(R Z1893 u38 38),(R Z5348 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2946 57),(R Z6224 u47 47),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4131 u84 84),(R Z7210 u104 104),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4954 u14 14) u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2183,(R Z5487 u109 109),Z2183,Z2183⟩,⟨(R u126 Z3205 126),(R Z6456 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4347,Z7553,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1571,(R Z5059 u84 84),Z1571,Z1571⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5760 u107 107),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3500,Z6717,Z3500,Z3500⟩⟩,⟨⟨Z783,Z4671,Z783,Z783⟩,⟨Z1746,(R Z5174 u84 84),Z1746,Z1746⟩,⟨Z2666,(R Z6010 u104 104),Z2666,Z2666⟩,⟨Z3708,(R Z6826 u47 47),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4010 u76 76),Z7078,(R u1 Z43 1)⟩,⟨(R u88 Z1103 88),(R (R Z4876 u76 76) u109 109),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z5381 u90 90),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2963 121),Z6288,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4184 u84 84),(R Z7278 u104 104),(R u71 Z322 71)⟩,⟨Z1378,(R (R Z4977 u14 14) u78 78),Z1378,Z1378⟩,⟨Z2248,(R Z5542 u107 107),Z2248,Z2248⟩,⟨Z3318,(R (R Z6550 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4396,(R Z7625 u104 104),(R (R Z543 u76 76) u107 107)⟩,⟨Z1595,(R (R Z5081 u84 84) u90 90),Z1595,Z1595⟩,⟨(R u121 Z2541 121),(R Z5805 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,Z6742,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4738 u14 14) u76 76) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u51 51),Z5212,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2719,Z6044,Z2719,Z2719⟩,⟨Z3759,Z6859,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7129 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2052 u38 38),Z5418,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z3045 121),Z6344,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4248,(R Z7420 u47 47),(R u7 Z341 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5000 u14 14) u78 78),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2280,Z5615,Z2280,Z2280⟩,⟨Z3359,Z6594,Z3359,Z3359⟩⟩,⟨⟨Z615,Z4462,(R (R Z7754 u28 28) u104 104),Z615⟩,⟨Z1638,(R (R Z5106 u84 84) u107 107),Z1638,Z1638⟩,⟨Z2582,Z5842,Z2582,Z2582⟩,⟨Z3595,Z6762,Z3595,Z3595⟩⟩,⟨⟨Z897,(R Z4772 u76 76),Z897,Z897⟩,⟨Z1826,Z5271,Z1826,Z1826⟩,⟨(R u62 Z2777 62),Z6094,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3820,(R Z6881 u47 47),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R Z6922 u28 28),(R u1 Z14 1)⟩,⟨Z986,(R (R Z4818 u76 76) u109 109),Z986,Z986⟩,⟨Z1858,(R Z5321 u90 90),Z1858,Z1858⟩,⟨Z2865,Z6172,Z2865,Z2865⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4095 u14 14) u78 78),(R Z7170 u47 47),(R (R Z193 u76 76) u84 84)⟩,⟨(R u57 Z1245 57),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2149,Z5467,Z2149,Z2149⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6404,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4306 u90 90),Z7506,(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),(R (R Z5036 u14 14) u78 78),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z5679 u107 107),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3430,(R Z6674 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R Z4619 u107 107),(R Z7827 u47 47),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z5151 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u115 Z2652 115),Z5976,(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3649,(R Z6801 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3939 u107 107),Z7046,(R u65 Z30 65)⟩,⟨Z1070,(R (R Z4860 u76 76) u109 109),Z1070,Z1070⟩,⟨(R u102 Z1898 102),(R (R Z5354 u90 90) u107 107),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2950 121),Z6236,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4138 u84 84),(R Z7217 u28 28),(R u102 Z292 102)⟩,⟨Z1361,(R (R Z4959 u14 14) u78 78),Z1361,Z1361⟩,⟨Z2188,Z5504,Z2188,Z2188⟩,⟨Z3211,Z6468,Z3211,Z3211⟩⟩,⟨⟨Z500,Z4367,Z7563,Z500⟩,⟨Z1579,(R (R Z5065 u84 84) u109 109),Z1579,Z1579⟩,⟨Z2481,Z5768,Z2481,Z2481⟩,⟨Z3506,(R Z6728 u47 47),Z3506,Z3506⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4690,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1752,(R Z5182 u84 84),Z1752,Z1752⟩,⟨Z2686,(R Z6020 u47 47),Z2686,Z2686⟩,⟨Z3715,(R Z6842 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4022 u76 76),(R Z7085 u28 28),(R u65 Z64 65)⟩,⟨Z1108,(R Z4893 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R (R Z5391 u90 90) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6300,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4190 u90 90),Z7288,(R u71 Z327 71)⟩,⟨Z1388,(R (R (R Z4982 u14 14) u78 78) u107 107),Z1388,Z1388⟩,⟨Z2252,(R Z5562 u109 109),Z2252,Z2252⟩,⟨Z3326,(R (R Z6558 u28 28) u47 47),Z3326,Z3326⟩⟩,⟨⟨Z548,Z4405,Z7676,Z548⟩,⟨Z1601,(R Z5088 u84 84),Z1601,Z1601⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z5817 u109 109),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3566,Z6746,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4743 u14 14) u76 76) u78 78) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u115 Z1794 115),Z5220,(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨Z2741,Z6052,Z2741,Z2741⟩,⟨Z3775,Z6865,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4064 u14 14) u78 78),(R Z7140 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R (R Z2056 u38 38) u56 56),Z5427,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z3057 121),(R Z6362 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4260 u90 90),(R Z7451 u28 28),(R u88 (R u71 Z363 71) 88)⟩,⟨(R Z1470 u30 30),(R (R Z5014 u14 14) u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5626 u109 109),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3376,(R Z6612 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z625,Z4490,(R (R Z7763 u28 28) u47 47),Z625⟩,⟨(R u88 Z1646 88),(R Z5114 u84 84),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2602,Z5859,Z2602,Z2602⟩,⟨Z3610,(R Z6776 u47 47),Z3610,Z3610⟩⟩,⟨⟨(R Z913 u84 84),(R Z4778 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1830,(R Z5279 u107 107),Z1830,Z1830⟩,⟨Z2839,Z6114,Z2839,Z2839⟩,⟨Z3830,Z6886,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,Z6947,(R u1 Z18 1)⟩,⟨Z1023,(R (R Z4829 u76 76) u107 107),Z1023,Z1023⟩,⟨(R Z1865 u104 104),(R Z5327 u90 90),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2938 57),Z6188,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4107 u14 14) u78 78),Z7193,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z4944 u14 14) u78 78) u90 90) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2160,(R Z5474 u107 107),Z2160,Z2160⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6424,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z454,(R Z4312 u90 90),(R (R Z7528 u28 28) u47 47),Z454⟩,⟨Z1555,(R (R Z5043 u14 14) u78 78),Z1555,Z1555⟩,⟨(R (R Z2448 u107 107) u109 109),Z5694,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3443,(R Z6684 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),(R Z4646 u109 109),(R (R Z7846 u47 47) u104 104),(R u71 Z749 71)⟩,⟨Z1712,(R (R (R Z5157 u84 84) u107 107) u109 109),Z1712,Z1712⟩,⟨(R u115 Z2658 115),(R Z5990 u28 28),(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3663,Z6809,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3978 u76 76) u84 84),Z7051,(R u65 Z34 65)⟩,⟨Z1075,(R Z4866 u76 76),Z1075,Z1075⟩,⟨(R u102 Z1955 102),(R Z5361 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2955 121),(R Z6256 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4150 u84 84),(R Z7250 u28 28),(R u7 Z314 7)⟩,⟨Z1368,(R (R Z4965 u14 14) u78 78),Z1368,Z1368⟩,⟨(R Z2210 u47 47),Z5515,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3254,(R Z6484 u47 47),Z3254,Z3254⟩⟩,⟨⟨Z512,Z4376,(R Z7590 u28 28),Z512⟩,⟨Z1583,(R Z5071 u84 84),Z1583,Z1583⟩,⟨(R (R Z2501 u104 104) u128 128),Z5777,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3515,Z6733,Z3515,Z3515⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4719,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u102 Z1756 102),(R Z5194 u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u115 Z2694 115),Z6028,(R u115 Z2694 115),(R u115 Z2694 115)⟩,⟨Z3722,(R Z6846 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4042 u76 76),Z7093,(R u65 Z68 65)⟩,⟨Z1119,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z1119,Z1119⟩,⟨(R u71 Z2016 71),(R Z5399 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6316,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4199,Z7337,(R u71 Z331 71)⟩,⟨Z1392,(R (R Z4989 u14 14) u78 78),Z1392,Z1392⟩,⟨Z2256,Z5583,Z2256,Z2256⟩,⟨Z3337,(R Z6566 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z555,Z4418,(R Z7741 u28 28),Z555⟩,⟨Z1605,(R (R Z5094 u84 84) u109 109),Z1605,Z1605⟩,⟨Z2564,(R Z5824 u109 109),Z2564,Z2564⟩,⟨Z3572,Z6751,Z3572,Z3572⟩⟩,⟨⟨Z859,(R (R (R Z4749 u14 14) u76 76) u78 78),Z859,Z859⟩,⟨Z1818,Z5229,Z1818,Z1818⟩,⟨Z2757,Z6068,Z2757,Z2757⟩,⟨Z3782,(R Z6871 u47 47),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4071 u14 14) u78 78),(R Z7147 u104 104),Z160⟩,⟨(R u71 Z1172 71),(R (R Z4924 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5437,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6374,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z387,(R Z4268 u90 90),(R Z7463 u104 104),Z387⟩,⟨Z1476,(R (R Z5020 u14 14) u78 78),Z1476,Z1476⟩,⟨(R Z2294 u76 76),Z5642,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3384,(R Z6634 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z651 u109 109),(R Z4554 u107 107),(R Z7798 u104 104),(R Z651 u109 109)⟩,⟨(R u1 Z1663 1),(R Z5121 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u118 118),Z5939,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3614,Z6784,Z3614,Z3614⟩⟩,⟨⟨Z917,(R (R Z4789 u76 76) u90 90),Z917,Z917⟩,⟨Z1834,(R Z5288 u109 109),Z1834,Z1834⟩,⟨(R Z2851 u51 51),(R Z6130 u28 28),(R Z2851 u51 51),(R Z2851 u51 51)⟩,⟨Z3840,(R Z6891 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R Z7017 u104 104),(R u65 Z22 65)⟩,⟨Z1047,(R Z4839 u76 76),Z1047,Z1047⟩,⟨(R Z1870 u104 104),(R Z5336 u90 90),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2942 57),Z6202,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4118 u14 14) u78 78),(R Z7199 u47 47),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1296,(R (R (R Z4950 u14 14) u78 78) u90 90),Z1296,Z1296⟩,⟨Z2166,(R Z5480 u107 107),Z2166,Z2166⟩,⟨(R u62 Z3191 62),Z6442,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4330,(R Z7541 u104 104),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1560,(R (R Z5053 u14 14) u78 78),Z1560,Z1560⟩,⟨(R Z2452 u107 107),(R Z5754 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3470,(R Z6704 u47 47),Z3470,Z3470⟩⟩,⟨⟨Z777,Z4659,Z777,Z777⟩,⟨Z1740,(R (R Z5165 u84 84) u109 109),Z1740,Z1740⟩,⟨(R u115 Z2662 115),Z6000,(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3691,(R Z6815 u47 47),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3994 u76 76),(R Z7072 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z4870 u76 76) u107 107),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5375 u90 90),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2959 121),Z6272,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4159 u84 84) u109 109),(R Z7267 u104 104),(R u71 Z318 71)⟩,⟨Z1373,(R (R (R Z4971 u14 14) u78 78) u109 109),Z1373,Z1373⟩,⟨Z2244,(R Z5524 u109 109),Z2244,Z2244⟩,⟨(R Z3259 u128 128),(R Z6536 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z519,(R Z4387 u107 107),(R Z7602 u47 47),Z519⟩,⟨Z1589,(R (R Z5075 u84 84) u90 90),Z1589,Z1589⟩,⟨Z2507,(R Z5796 u107 107),Z2507,Z2507⟩,⟨Z3524,(R Z6738 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4734 u14 14) u76 76) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1765,(R Z5201 u90 90),Z1765,Z1765⟩,⟨(R u115 Z2700 115),Z6032,(R u115 Z2700 115),(R u115 Z2700 115)⟩,⟨Z3738,(R Z6853 u47 47),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4051 u14 14) u78 78) u84 84),Z7103,Z88⟩,⟨(R u7 Z1143 7),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z5407 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z6328,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4223 u109 109),(R Z7408 u47 47),(R u7 Z335 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z4994 u14 14) u78 78) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2260,Z5592,Z2260,Z2260⟩,⟨Z3352,Z6580,Z3352,Z3352⟩⟩,⟨⟨Z564,Z4430,(R (R Z7749 u28 28) u104 104),Z564⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5100 u84 84),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2572,(R Z5834 u109 109),Z2572,Z2572⟩,⟨Z3589,Z6757,Z3589,Z3589⟩⟩,⟨⟨Z875,(R (R Z4755 u76 76) u84 84),Z875,Z875⟩,⟨Z1822,(R Z5249 u107 107),Z1822,Z1822⟩,⟨(R Z2766 u118 118),(R Z6082 u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3801,(R Z6876 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4083 u14 14) u78 78),(R Z7155 u47 47),Z164⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R (R Z4929 u14 14) u78 78) u109 109),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R u57 Z2102 57),(R Z5445 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3117,(R Z6384 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4278 u90 90) u107 107),Z7472,(R u1 Z398 1)⟩,⟨Z1490,(R (R (R Z5025 u14 14) u78 78) u107 107),Z1490,Z1490⟩,⟨(R Z2319 u47 47),Z5665,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3390,Z6646,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),Z4575,(R Z7808 u104 104),(R u7 Z713 7)⟩,⟨(R u1 Z1674 1),(R (R Z5129 u84 84) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u115 Z2643 115),Z5959,(R u115 Z2643 115),(R u115 Z2643 115)⟩,⟨Z3618,Z6789,Z3618,Z3618⟩⟩,⟨⟨(R Z941 u51 51),(R (R Z4795 u76 76) u90 90),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨Z1838,Z5301,Z1838,Z1838⟩,⟨(R u120 Z2855 120),Z6148,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3860,Z6895,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z6900,(R u1 Z7 1)⟩,⟨Z973,(R Z4807 u76 76),Z973,Z973⟩,⟨Z1852,(R Z5315 u90 90),Z1852,Z1852⟩,⟨(R u120 Z2860 120),Z6162,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4091 u14 14) u78 78) u109 109),(R Z7166 u104 104),(R Z190 u84 84)⟩,⟨Z1235,(R (R Z4936 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2140,Z5453,Z2140,Z2140⟩,⟨Z3124,Z6396,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z424 65),(R Z4286 u90 90),(R Z7491 u28 28),(R u65 Z424 65)⟩,⟨Z1499,(R (R (R Z5032 u14 14) u78 78) u109 109),Z1499,Z1499⟩,⟨(R u62 Z2354 62),(R Z5673 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,(R Z6664 u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),(R Z4614 u107 107),(R Z7823 u104 104),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R (R Z5148 u84 84) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u115 Z2648 115),Z5970,(R u115 Z2648 115),(R u115 Z2648 115)⟩,⟨Z3644,Z6797,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3903 u84 84),Z7041,(R u65 Z27 65)⟩,⟨Z1058,(R Z4847 u76 76),Z1058,Z1058⟩,⟨(R Z1894 u38 38),(R Z5350 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2947 57),Z6226,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4133 u84 84),(R Z7212 u47 47),(R Z270 u38 38)⟩,⟨Z1341,(R (R Z4956 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2185,Z5492,Z2185,Z2185⟩,⟨(R u126 Z3206 126),Z6460,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,Z4362,(R Z7557 u104 104),Z493⟩,⟨Z1572,(R Z5061 u84 84),Z1572,Z1572⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z5762 u109 109),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3501,Z6718,Z3501,Z3501⟩⟩,⟨⟨Z794,Z4679,Z794,Z794⟩,⟨(R u102 Z1749 102),(R Z5176 u84 84),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2680,(R Z6012 u104 104),Z2680,Z2680⟩,⟨Z3710,(R Z6839 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4012 u76 76),(R Z7079 u47 47),(R u1 Z44 1)⟩,⟨(R u88 Z1104 88),(R Z4883 u76 76),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z1977,(R (R Z5383 u90 90) u107 107),Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z6292,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4186 u84 84),(R Z7283 u104 104),(R u71 Z324 71)⟩,⟨Z1381,(R (R Z4978 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2249,Z5550,Z2249,Z2249⟩,⟨Z3319,(R (R Z6552 u28 28) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4397,(R Z7627 u47 47),(R (R Z544 u76 76) u107 107)⟩,⟨Z1597,(R (R Z5082 u84 84) u90 90),Z1597,Z1597⟩,⟨(R u121 Z2542 121),(R Z5806 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,(R Z6743 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4739 u14 14) u76 76) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1789 u51 51),(R Z5214 u109 109),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨Z2722,Z6046,Z2722,Z2722⟩,⟨Z3760,(R Z6860 u47 47),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4060 u14 14) u78 78) u90 90),(R Z7130 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5419,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 (R u115 Z3046 115) 121),Z6348,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4254 u90 90),(R Z7446 u28 28),(R u7 Z343 7)⟩,⟨Z1447,(R (R Z5001 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2282,Z5616,Z2282,Z2282⟩,⟨Z3372,Z6596,Z3372,Z3372⟩⟩,⟨⟨Z618,Z4464,(R (R Z7759 u28 28) u104 104),Z618⟩,⟨(R u88 Z1640 88),(R (R Z5107 u84 84) u109 109),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2584,Z5848,Z2584,Z2584⟩,⟨Z3596,Z6765,Z3596,Z3596⟩⟩,⟨⟨Z909,(R Z4774 u76 76),Z909,Z909⟩,⟨Z1827,Z5273,Z1827,Z1827⟩,⟨(R u62 Z2781 62),Z6104,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3823,(R Z6882 u47 47),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,Z6926,(R u1 Z15 1)⟩,⟨(R (R Z991 u24 24) u28 28),(R Z4822 u76 76),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z1859,(R Z5323 u90 90),Z1859,Z1859⟩,⟨Z2866,Z6176,Z2866,Z2866⟩⟩,⟨⟨Z194,(R (R Z4096 u14 14) u78 78),(R Z7183 u104 104),Z194⟩,⟨(R u57 Z1248 57),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z5469,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6410 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4308 u90 90),Z7508,(R u65 Z431 65)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5038 u14 14) u78 78),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z5683 u109 109),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3433,(R Z6676 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z745 71),(R Z4627 u109 109),(R Z7830 u47 47),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5153 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u115 Z2655 115),Z5980,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3651,(R Z6803 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3974 u14 14) u76 76) u78 78),(R Z7048 u104 104),(R u65 Z31 65)⟩,⟨Z1072,(R Z4861 u76 76),Z1072,Z1072⟩,⟨(R u102 Z1900 102),(R (R Z5355 u90 90) u109 109),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2951 121),Z6240,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4140 u84 84),(R Z7222 u104 104),(R Z294 u78 78)⟩,⟨(R Z1363 u28 28),(R (R Z4960 u14 14) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2198,Z5505,Z2198,Z2198⟩,⟨(R (R Z3232 u47 47) u64 64),Z6472,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z503,Z4370,(R Z7564 u47 47),Z503⟩,⟨Z1580,(R Z5066 u84 84),Z1580,Z1580⟩,⟨Z2484,Z5772,Z2484,Z2484⟩,⟨Z3508,Z6729,Z3508,Z3508⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4691,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1753,(R Z5189 u84 84),Z1753,Z1753⟩,⟨(R (R Z2687 u51 51) u56 56),Z6022,(R (R Z2687 u51 51) u56 56),(R (R Z2687 u51 51) u56 56)⟩,⟨Z3716,(R (R Z6843 u28 28) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4026 u76 76),Z7086,(R u65 Z65 65)⟩,⟨(R u88 Z1113 88),(R Z4899 u76 76),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u7 Z1990 7),(R (R Z5393 u90 90) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6304,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4191 u90 90),(R Z7290 u47 47),(R u71 Z328 71)⟩,⟨Z1389,(R (R (R Z4983 u14 14) u78 78) u109 109),Z1389,Z1389⟩,⟨Z2253,(R Z5565 u109 109),Z2253,Z2253⟩,⟨Z3328,(R (R Z6560 u28 28) u47 47),Z3328,Z3328⟩⟩,⟨⟨Z550,Z4407,(R Z7734 u28 28),Z550⟩,⟨Z1602,(R Z5089 u84 84),Z1602,Z1602⟩,⟨(R u121 Z2550 121),(R Z5819 u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3568,Z6747,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4744 u14 14) u76 76) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u115 Z1797 115),Z5221,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2743,Z6054,Z2743,Z2743⟩,⟨Z3776,(R Z6866 u47 47),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4067 u14 14) u78 78),Z7141,Z141⟩,⟨(R u71 Z1167 71),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z5429,Z2083,Z2083⟩,⟨(R u121 (R u115 Z3059 115) 121),(R Z6363 u28 28),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4262 u90 90),(R Z7458 u47 47),(R u71 Z365 71)⟩,⟨(R Z1471 u30 30),(R (R Z5015 u14 14) u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5630 u109 109),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3378,(R Z6620 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4506,(R Z7764 u28 28),(R (R Z647 u78 78) u109 109)⟩,⟨(R u88 Z1649 88),(R Z5115 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2607 u118 118),Z5871,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3611,Z6779,Z3611,Z3611⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4780 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,(R Z5283 u107 107),Z1831,Z1831⟩,⟨(R (R Z2847 u51 51) u56 56),Z6115,(R (R Z2847 u51 51) u56 56),(R (R Z2847 u51 51) u56 56)⟩,⟨Z3833,Z6887,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,Z6958,(R u65 Z19 65)⟩,⟨Z1032,(R Z4832 u76 76),Z1032,Z1032⟩,⟨(R Z1866 u104 104),(R Z5328 u90 90),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2939 57),(R Z6194 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4114 u14 14) u78 78),Z7195,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2161,(R Z5475 u107 107),Z2161,Z2161⟩,⟨(R u62 Z3181 62),Z6428,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z456,Z4315,(R Z7529 u28 28),Z456⟩,⟨Z1557,(R (R Z5045 u14 14) u78 78),Z1557,Z1557⟩,⟨(R (R Z2449 u107 107) u109 109),Z5696,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3446,(R Z6688 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),(R Z4647 u109 109),(R Z7849 u47 47),(R u71 Z751 71)⟩,⟨Z1726,(R (R Z5158 u84 84) u107 107),Z1726,Z1726⟩,⟨(R u115 Z2659 115),(R Z5992 u28 28),(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3668,Z6811,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,(R Z3982 u76 76),Z7062,Z35⟩,⟨Z1076,(R Z4867 u76 76),Z1076,Z1076⟩,⟨(R u102 Z1957 102),(R Z5362 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2956 121),Z6260,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4151 u84 84),(R (R Z7252 u28 28) u104 104),(R u7 Z315 7)⟩,⟨Z1369,(R (R Z4966 u14 14) u78 78),Z1369,Z1369⟩,⟨(R Z2212 u47 47),Z5519,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3255,Z6488,Z3255,Z3255⟩⟩,⟨⟨Z514,Z4383,(R (R Z7592 u28 28) u104 104),Z514⟩,⟨Z1585,(R Z5072 u84 84),Z1585,Z1585⟩,⟨(R (R Z2504 u104 104) u128 128),Z5778,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3517,Z6734,Z3517,Z3517⟩⟩,⟨⟨Z811,Z4730,Z811,Z811⟩,⟨(R u102 Z1757 102),(R Z5196 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u115 Z2695 115),Z6029,(R u115 Z2695 115),(R u115 Z2695 115)⟩,⟨Z3733,(R Z6847 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4046 u76 76),Z7094,(R u65 Z69 65)⟩,⟨(R Z1127 u118 118),(R (R (R Z4906 u14 14) u78 78) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2018 71),(R Z5401 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z6318,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),Z4213,(R Z7358 u28 28),(R u71 Z332 71)⟩,⟨Z1393,(R (R Z4990 u14 14) u78 78),Z1393,Z1393⟩,⟨Z2257,Z5586,Z2257,Z2257⟩,⟨Z3339,(R Z6568 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z557,Z4419,(R (R Z7743 u28 28) u104 104),Z557⟩,⟨Z1606,(R Z5095 u84 84),Z1606,Z1606⟩,⟨Z2566,(R Z5826 u109 109),Z2566,Z2566⟩,⟨Z3574,(R Z6754 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z864,(R (R (R Z4750 u14 14) u76 76) u78 78),Z864,Z864⟩,⟨Z1819,Z5233,Z1819,Z1819⟩,⟨Z2758,Z6070,Z2758,Z2758⟩,⟨Z3783,Z6872,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4074 u14 14) u78 78),Z7150,Z161⟩,⟨(R u71 Z1174 71),(R (R Z4925 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),Z5439,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6376,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4274 u90 90),(R Z7465 u47 47),(R u1 Z389 1)⟩,⟨Z1481,(R (R (R (R Z5021 u14 14) u78 78) u107 107) u109 109),Z1481,Z1481⟩,⟨Z2304,Z5649,Z2304,Z2304⟩,⟨Z3385,(R Z6636 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z705,(R Z4556 u107 107),Z7799,Z705⟩,⟨(R u1 Z1666 1),(R Z5125 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u118 118),Z5954,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3615,Z6785,Z3615,Z3615⟩⟩,⟨⟨Z922,(R (R (R Z4790 u76 76) u90 90) u107 107),Z922,Z922⟩,⟨Z1835,(R Z5291 u109 109),Z1835,Z1835⟩,⟨(R u120 (R u115 Z2852 115) 120),(R Z6132 u28 28),(R u120 (R u115 Z2852 115) 120),(R u120 (R u115 Z2852 115) 120)⟩,⟨Z3854,Z6892,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,Z7023,(R u65 Z23 65)⟩,⟨Z1049,(R (R Z4840 u76 76) u107 107),Z1049,Z1049⟩,⟨Z1871,(R Z5338 u90 90),Z1871,Z1871⟩,⟨(R u57 Z2943 57),Z6208,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4123 u84 84),Z7200,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z4951 u14 14) u78 78) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2171,(R Z5481 u109 109),Z2171,Z2171⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6444,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4334 u107 107),Z7544,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1566,(R (R Z5056 u14 14) u78 78),Z1566,Z1566⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z5755 u107 107),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3471,(R Z6708 u47 47),Z3471,Z3471⟩⟩,⟨⟨Z778,Z4666,Z778,Z778⟩,⟨Z1741,(R (R Z5170 u84 84) u109 109),Z1741,Z1741⟩,⟨(R u115 Z2663 115),Z6002,(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3692,Z6816,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3996 u76 76),Z7073,(R u1 Z39 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z4872 u76 76) u107 107),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5376 u90 90),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2960 121),(R Z6276 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4162 u84 84),(R Z7273 u104 104),(R u71 Z319 71)⟩,⟨Z1375,(R (R Z4972 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2245,Z5526,Z2245,Z2245⟩,⟨(R Z3260 u128 128),(R Z6542 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z531,(R Z4391 u109 109),(R Z7607 u104 104),Z531⟩,⟨Z1591,(R (R Z5076 u84 84) u90 90),Z1591,Z1591⟩,⟨(R u57 Z2512 57),(R Z5798 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,Z6739,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1767,(R Z5202 u90 90),Z1767,Z1767⟩,⟨(R u120 Z2703 120),Z6036,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3739,Z6854,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4052 u14 14) u78 78) u84 84),(R Z7104 u47 47),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z5413 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),(R Z6332 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4230,Z7410,(R u7 Z336 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z4995 u14 14) u78 78),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2261,(R Z5608 u107 107),Z2261,Z2261⟩,⟨Z3353,(R Z6584 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z567 u28 28),(R Z4434 u107 107),(R Z7750 u28 28),(R Z567 u28 28)⟩,⟨Z1633,(R Z5101 u84 84),Z1633,Z1633⟩,⟨Z2573,(R Z5837 u109 109),Z2573,Z2573⟩,⟨Z3591,(R Z6759 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z877,(R (R Z4758 u76 76) u84 84),Z877,Z877⟩,⟨Z1823,Z5252,Z1823,Z1823⟩,⟨(R Z2767 u118 118),(R Z6084 u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3803,(R Z6878 u47 47),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4084 u14 14) u78 78),Z7156,Z166⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z4930 u14 14) u78 78),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R u121 Z2117 121),(R Z5446 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3118 u128 128),Z6386,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4279 u90 90) u107 107),(R (R Z7480 u47 47) u104 104),(R u65 Z415 65)⟩,⟨Z1495,(R (R (R Z5027 u14 14) u78 78) u107 107),Z1495,Z1495⟩,⟨Z2320,Z5666,Z2320,Z2320⟩,⟨Z3412,Z6648,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),Z4582,(R (R Z7809 u47 47) u104 104),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),(R Z5131 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u115 Z2644 115),Z5960,(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3619,(R Z6790 u47 47),Z3619,Z3619⟩⟩,⟨⟨(R Z942 u51 51),(R (R Z4797 u76 76) u90 90),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1844,Z5302,Z1844,Z1844⟩,⟨(R u120 (R u115 Z2856 115) 120),(R Z6149 u104 104),(R u120 (R u115 Z2856 115) 120),(R u120 (R u115 Z2856 115) 120)⟩,⟨Z3861,(R Z6896 u104 104),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35416 ok35416)
