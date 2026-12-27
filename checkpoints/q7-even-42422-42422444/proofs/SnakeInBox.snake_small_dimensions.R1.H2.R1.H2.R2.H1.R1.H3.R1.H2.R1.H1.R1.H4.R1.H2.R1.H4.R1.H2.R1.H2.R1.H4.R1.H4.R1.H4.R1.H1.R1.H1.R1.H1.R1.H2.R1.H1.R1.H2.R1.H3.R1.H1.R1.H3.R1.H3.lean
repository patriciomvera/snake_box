import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s25105 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654567012) (lf 90117) (lf 90117)) (node (lf 127005338427555) (lf 125358956118106) (lf 127005338427555) (lf 127005338427555)) (node (lf 12396576851988690042896) (lf 1044936278686892054) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2105537)) (node (node (lf 900803498022609030) (lf 105557411659816) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879702695) (lf 1103486373316771876) (lf 11879702695) (lf 11879702695)) (node (lf 122610245066907) (lf 101166076330020) (lf 122610245066907) (lf 122610245066907)) (lf 3309873)) (node (node (lf 936845489248239752) (lf 954865381221548084) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 104466155389082) (lf 6272586614173472079880) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504007363) (lf 127550328864838) (lf 15504007363) (lf 15504007363)) (lf 3244399)) (node (node (lf 14698373275) (lf 116561118134336) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106405347334) (lf 76970511826956) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1648378493358686254) (lf 102263641554996))) (node (node (node (lf 1204359) (lf 900803493189976088) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 15435907174) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 828755800259641370) (lf 6107603027) (lf 6107603027)) (lf 3326217)) (node (node (lf 13758505101) (lf 1008926169741606952) (lf 13758505101) (lf 13758505101)) (node (lf 11215841098488869093392) (lf 134701986136112) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832853205) (lf 999900283486847014) (lf 14832853205) (lf 14832853205)) (lf 3440961)) (node (node (lf 10182836929063844724740) (lf 112157300195380) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819325087) (lf 6494001586253917896712) (lf 12819325087) (lf 12819325087)) (lf 1892455) (lf 3416479)) (node (node (lf 4228112411) (lf 8412724213885960978504) (lf 4228112411) (lf 4228112411)) (node (lf 128107132035209) (lf 999876089399148556) (lf 128107132035209) (lf 128107132035209)) (lf 679987) (lf 981886982677020730))) (node (node (node (lf 9463472261) (lf 8264979098121896673304) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1103509461182251016) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 91265370996768) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3211543)) (node (node (lf 1187979) (lf 1116987273641361452) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703204) (lf 134705744511046) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101321423) (lf 909820589123387434) (lf 15101321423) (lf 15101321423)) (lf 3391829)) (node (node (lf 10268893331) (lf 1117015860944044084) (lf 10268893331) (lf 10268893331)) (node (lf 140750441873584) (lf 101164197281800) (lf 140750441873584) (lf 140750441873584)) (lf 66527500755017) (lf 1008889888475185176)) (node (node (lf 2885984291) (lf 119860458373196) (lf 2885984291) (lf 2885984291)) (node (lf 12249124504285802504204) (lf 6494001592850987663380) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 8121147495) (lf 981896878281670732))) (node (node (node (lf 1237127) (lf 981868288764755992) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 1103478675795738646) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426865737) (lf 1044949469739221024) (lf 66526426865737) (lf 66526426865737)) (lf 3162407)) (node (node (lf 1140957193) (lf 954857686116761644) (lf 1140957193) (lf 1140957193)) (node (lf 104465954029718) (lf 6493920521460625080328) (lf 104465954029718) (lf 104465954029718)) (node (lf 12986944728738600517664) (lf 114361557975110) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3318163)) (node (node (lf 10330573015638421454868) (lf 9150539925943575281722) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15369674953) (lf 6124985642184786214924) (lf 15369674953) (lf 15369674953)) (lf 109412288176133265261609034) (lf 123154362794024)) (node (node (lf 55528894341157) (lf 8412724220483030745172) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 101165136347158) (lf 5302214727) (lf 5302214727)) (lf 1711434936395595868) (lf 1008926169741606923)))) (node (node (node (node (lf 155659) (lf 126453166194790) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 136354072559706) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573321) (lf 1044917583901933590) (lf 123709085573321) (lf 123709085573321)) (lf 3162371)) (node (node (lf 352267) (lf 1008908577555300392) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 134701180977188) (lf 12819226795) (lf 12819226795)) (node (lf 999920078253867162) (lf 999889283538681892) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473717)) (node (node (lf 1812127763) (lf 12482723892) (lf 1812127763) (lf 1812127763)) (node (lf 1432179870104141854) (lf 101164196823048) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 13134604257418583777378) (lf 1044946171204403274) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3359091)) (node (node (lf 14832328845) (lf 8486511185782886891584) (lf 14832328845) (lf 14832328845)) (node (lf 57729796874311) (lf 828753600296828940) (lf 57729796874311) (lf 57729796874311)) (lf 131407076245678) (lf 119852807651339))) (node (node (node (lf 1335435) (lf 7379472332187444281368) (lf 1335435) (lf 1335435)) (node (lf 96218878664867) (lf 1103458883646619656) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698586323) (lf 101165405241370) (lf 14698586323) (lf 14698586323)) (lf 3293453)) (node (node (lf 7527046280383705464964) (lf 1117015860944044072) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 1103509463866605616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305037) (lf 91265371258918) (lf 15101305037) (lf 15101305037)) (lf 3211591)) (node (node (lf 14295408787) (lf 1026937269984591924) (lf 14295408787) (lf 14295408787)) (node (lf 35738356162593) (lf 747672310840082440) (lf 35738356162593) (lf 35738356162593)) (lf 61029808136231) (lf 3539325)) (node (node (lf 10671579287) (lf 9150611991234194735176) (lf 10671579287) (lf 10671579287)) (node (lf 58829979639883) (lf 828744804740546580) (lf 58829979639883) (lf 58829979639883)) (lf 2007219) (lf 12482723851))) (node (node (node (lf 10000375941) (lf 105563317338136) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292772) (lf 1103478675124649996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916693) (lf 96761721258016) (lf 14295916693) (lf 14295916693)) (lf 3326231)) (node (node (lf 1695889) (lf 9150449846254446313516) (lf 1695889) (lf 1695889)) (node (lf 12819308723) (lf 1103512764146368586) (lf 12819308723) (lf 12819308723)) (node (lf 14967070879) (lf 101166881636400) (lf 14967070879) (lf 14967070879)) (lf 3539285)) (node (node (lf 1302679) (lf 15435874356) (lf 1302679) (lf 1302679)) (node (lf 1728707) (lf 936823494653034504) (lf 1728707) (lf 1728707)) (lf 57731139051561) (lf 83569997447179)) (node (node (lf 12013838499) (lf 123158993305676) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 8560081965106489327636) (lf 121509793849485) (lf 121509793849485)) (lf 1693419988264583272) (lf 13691314252))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 134701180551200) (lf 1433647) (lf 1433647)) (node (lf 53332287234073) (lf 828753601907441700) (lf 53332287234073) (lf 53332287234073)) (lf 3309863)) (node (node (lf 2214731785) (lf 119858310889516) (lf 2214731785) (lf 2214731785)) (node (lf 16711622809) (lf 666607517547266056) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490641) (lf 1044946176573243466) (lf 141302345490641) (lf 141302345490641)) (lf 3514795)) (node (node (lf 101715094462601) (lf 9150566947541339553850) (lf 101715094462601) (lf 101715094462601)) (node (lf 14295867525) (lf 7010429357724455305228) (lf 14295867525) (lf 14295867525)) (lf 1941613) (lf 126453166161960)) (node (node (lf 94569074278532) (lf 125358553464916) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027448523) (lf 1044917583901622294) (lf 14027448523) (lf 14027448523)) (lf 2007277) (lf 119856096428122)))) (node (node (node (node (lf 548883) (lf 868363) (lf 548883) (lf 548883)) (node (lf 57727649128487) (lf 9150612004428334268512) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085524113) (lf 1044917583902081046) (lf 123709085524113) (lf 123709085524113)) (lf 3350935)) (node (node (lf 1400971) (lf 1026926274868150312) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 1103478676869480486) (lf 16040583343) (lf 16040583343)) (node (lf 1810525) (lf 792724798580326438) (lf 1810525) (lf 1810525)) (lf 3506491)) (node (node (lf 14161191059) (lf 918844280247222324) (lf 14161191059) (lf 14161191059)) (node (lf 12953575599) (lf 6125057697579801018376) (lf 12953575599) (lf 12953575599)) (lf 13134604257418583777316) (lf 3449251)) (node (node (lf 120956615032972) (lf 136352327729216) (lf 120956615032972) (lf 120956615032972)) (node (lf 57729259986953) (lf 828759097855049740) (lf 57729259986953) (lf 57729259986953)) (lf 974947) (lf 126453166161972))) (node (node (node (lf 1597603) (lf 8412490000317058220056) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 1103472077786349576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728707) (lf 1044919782925336602) (lf 1728707) (lf 1728707)) (lf 3244303)) (node (node (lf 647185) (lf 868392) (lf 647185) (lf 647185)) (node (lf 105564995944592) (lf 16443179096) (lf 105564995944592) (lf 105564995944592)) (node (lf 1810637) (lf 999890383050309670) (lf 1810637) (lf 1810637)) (lf 3342663)) (node (node (lf 14295408773) (lf 1117009263874179124) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389105) (lf 828759097586614280) (lf 106115691389105) (lf 106115691389105)) (lf 130857454854370) (lf 83571943735320)) (node (node (lf 14966579351) (lf 8043735291414593568844) (lf 14966579351) (lf 14966579351)) (node (lf 8043708269824413548682) (lf 101165002129428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 134155586912434) (lf 12885426187))) (node (node (node (lf 1220741) (lf 109961363914776) (lf 1220741) (lf 1220741)) (node (lf 130304007577771) (lf 1103509461450686476) (lf 130304007577771) (lf 130304007577771)) (node (lf 1818834) (lf 114361557975072) (lf 1818834) (lf 1818834)) (lf 3277083)) (node (node (lf 1302663) (lf 7822338316140471222316) (lf 1302663) (lf 1302663)) (node (lf 12819308695) (lf 5460866824533992112136) (lf 12819308695) (lf 12819308695)) (node (lf 1826975) (lf 8560199074089963962416) (lf 1826975) (lf 1826975)) (lf 3342681)) (node (node (lf 48929945346069) (lf 109963645616186) (lf 48929945346069) (lf 48929945346069)) (node (lf 14295834819) (lf 936823495189987336) (lf 14295834819) (lf 14295834819)) (lf 136904835915977) (lf 9060122664)) (node (node (lf 15235080355) (lf 13691076684) (lf 15235080355) (lf 15235080355)) (node (lf 14832738445) (lf 81369766608916) (lf 14832738445) (lf 14832738445)) (lf 140754200461544) (lf 1008922873824018516))) (node (node (node (lf 79791760605869319544422404) (lf 10201415704) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449485359) (lf 16442245152) (lf 7449485359) (lf 7449485359)) (node (lf 12691900407449987383320) (lf 8781397866791225835556) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3195179)) (node (node (lf 5436088337) (lf 1008900881645305900) (lf 5436088337) (lf 5436088337)) (node (lf 32439015923739) (lf 6051207670890045292552) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589652176) (lf 1071984267011932264) (lf 140752589652176) (lf 140752589652176)) (lf 3424613)) (node (node (lf 101165338640520) (lf 125356808634426) (lf 101165338640520) (lf 101165338640520)) (node (lf 954875284611940484) (lf 666609716570521612) (lf 954875284611940484) (lf 954875284611940484)) (lf 7315693645) (lf 1138728)) (node (node (lf 1026915284114751620) (lf 1117009263874359380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 828753600967917590) (lf 16040714443) (lf 16040714443)) (lf 17248805055) (lf 1117012563415990362)))) (node (node (node (node (lf 1138821) (lf 16643981323) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 136354475212896) (lf 57727112224777) (lf 57727112224777)) (node (lf 1008921229322190992) (lf 6272640667264605274138) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211529)) (node (node (lf 9887797105876965343236) (lf 981896874993221672) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416622121) (lf 1103509463195516966) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510321749) (lf 101166210400294) (lf 6510321749) (lf 6510321749)) (lf 3277119)) (node (node (lf 14161240211) (lf 1117002666804314164) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 7674584199774221926408) (lf 12819325103) (lf 12819325103)) (lf 15906709733) (lf 3187075)) (node (node (lf 2214846487) (lf 8265096218100487585864) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745161) (lf 101164465717260) (lf 57730333745161) (lf 57730333745161)) (lf 1007699) (lf 918836583665713163))) (node (node (node (lf 1409359877) (lf 1008889885857579032) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 1103486371437723656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1744981) (lf 90165859352608) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 385055) (lf 1008900880973856812) (lf 385055) (lf 385055)) (node (lf 1466531) (lf 1103509464806129726) (lf 1466531) (lf 1466531)) (node (lf 15101321435) (lf 101166478835754) (lf 15101321435) (lf 15101321435)) (lf 3211601)) (node (node (lf 10256524826167014998022) (lf 1026943867054456884) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115624272048) (lf 8560081958509419560968) (lf 106115624272048) (lf 106115624272048)) (lf 130857387704486) (lf 900803497686532120)) (node (node (lf 10625756950164884619280) (lf 9150539935839179931724) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 981897982089117834) (lf 1044916484389994516) (lf 981897982089117834) (lf 981897982089117834)) (lf 958517) (lf 13422878792))) (node (node (node (lf 188423) (lf 8412670144302153367576) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 134700107087892) (lf 130304007577765) (lf 130304007577765)) (node (lf 14899888278) (lf 114354578571296) (lf 14899888278) (lf 14899888278)) (lf 3277089)) (node (node (lf 1695903) (lf 9150503889449974857772) (lf 1695903) (lf 1695903)) (node (lf 12819161239) (lf 5534689829625983565832) (lf 12819161239) (lf 12819161239)) (node (lf 53332689952801) (lf 1044931877553242160) (lf 53332689952801) (lf 53332689952801)) (lf 3490139)) (node (node (lf 18143619751945) (lf 9150503897146556252218) (lf 18143619751945) (lf 18143619751945)) (node (lf 15369674947) (lf 5534689831825006821388) (lf 15369674947) (lf 15369674947)) (lf 128108541542600) (lf 109960223064104)) (node (node (lf 1351717) (lf 8412697198885266473044) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 999880487445659668) (lf 5436465227) (lf 5436465227)) (lf 1007707) (lf 14228185172))) (node (node (node (lf 684626317392527492) (lf 1008900880973791272) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243495) (lf 1103473179177041956) (lf 4228243495) (lf 4228243495)) (node (lf 104576584825608357357961242) (lf 792723700276658212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178801)) (node (node (lf 14026940557) (lf 9150611975841031946284) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 675614715594063880) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 1044939574134636606) (lf 7181492323) (lf 7181492323)) (lf 3359083)) (node (node (lf 10404368998033136959498) (lf 109964048269376) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1026937276964864132) (lf 8559964867118130970636) (lf 1026937276964864132) (lf 1026937276964864132)) (lf 15906676909) (lf 1026915282369413164)) (node (node (lf 10847144904496058220550) (lf 123159932829786) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 53331750412361) (lf 792716002487304214) (lf 53331750412361) (lf 53331750412361)) (lf 17181687998) (lf 15033491552))))) (node (node (node (node (node (lf 155653) (lf 15301927012) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 126458467762266) (lf 15503515811) (lf 15503515811)) (node (lf 12396644407632502259728) (lf 8560145016600784257046) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17249018081)) (node (node (lf 1138699) (lf 123151745187880) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 134701180829732) (lf 12819243183) (lf 12819243183)) (node (lf 122610245001371) (lf 1044936279626416164) (lf 122610245001371) (lf 122610245001371)) (lf 3375413)) (node (node (lf 1204243) (lf 981886979388424244) (lf 1204243) (lf 1204243)) (node (lf 102816283967642) (lf 738665108095631368) (lf 102816283967642) (lf 102816283967642)) (node (lf 15504007331) (lf 1071984262045827142) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 8043618172539877081226) (lf 981890278997311552) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12027736546106338197510) (lf 909804095509102604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13503516619794991923246) (lf 112155286732811))) (node (node (node (lf 1335431) (lf 1026904284635398168) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 136354877866086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933443) (lf 7453250302382673575962) (lf 5704933443) (lf 5704933443)) (lf 3178765)) (node (node (lf 11610988677) (lf 14630469672) (lf 11610988677) (lf 11610988677)) (node (lf 11215908654132681310224) (lf 1103492971191943216) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832853197) (lf 1044936279760633894) (lf 14832853197) (lf 14832853197)) (lf 3522881)) (node (node (lf 10182981044251920580612) (lf 13690830900) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564847) (lf 828753600028393480) (lf 1564847) (lf 1564847)) (lf 61029942616135) (lf 3441021)) (node (node (lf 4228112407) (lf 8486511190180933402696) (lf 4228112407) (lf 4228112407)) (node (lf 127557309112456) (lf 675621310113693716) (lf 127557309112456) (lf 127557309112456)) (lf 111830139851395718072385586) (lf 1026922976333217803))) (node (node (node (lf 10000343173) (lf 837753100688637976) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1103512759717183496) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623764) (lf 101166478606368) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3227927)) (node (node (lf 1187975) (lf 8412553061706957799468) (lf 1187975) (lf 1187975)) (node (lf 1387172460461703188) (lf 1103496271471706186) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101321375) (lf 8560199070791429079082) (lf 15101321375) (lf 15101321375)) (lf 3424597)) (node (node (lf 10671562903) (lf 125351439925300) (lf 10671562903) (lf 10671562903)) (node (lf 1597507) (lf 1044936277747367944) (lf 1597507) (lf 1597507)) (lf 66527500754985) (lf 1008889888743620632)) (node (node (lf 2886000675) (lf 9150566957436944203852) (lf 2886000675) (lf 2886000675)) (node (lf 14027432139) (lf 828753600833699860) (lf 14027432139) (lf 14027432139)) (lf 2039929) (lf 1008918473160097803))) (node (node (node (lf 1368199) (lf 119856968712216) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 134702523662358) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972287513) (lf 127550328864800) (lf 48933972287513) (lf 48933972287513)) (lf 3211559)) (node (node (lf 2214731789) (lf 116559775957036) (lf 2214731789) (lf 2214731789)) (node (lf 104465551376534) (lf 828743704423596040) (lf 104465551376534) (lf 104465551376534)) (node (lf 12986944728738332016672) (lf 12348751942) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3408225)) (node (node (lf 10330573015638421454856) (lf 8265123232001670463546) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 14295834757) (lf 6272559594774731063308) (lf 14295834757) (lf 14295834757)) (lf 109412288176133265261609002) (lf 125351036780555)) (node (node (lf 88255274378863047984037892) (lf 123159530176596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989323) (lf 82468069965846) (lf 6375989323) (lf 6375989323)) (lf 2105589) (lf 1008926172627337306)))) (node (node (node (node (lf 286731) (lf 15436144742) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 8486529217773582450784) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085556937) (lf 8560199059796312801302) (lf 123709085556937) (lf 123709085556937)) (lf 3187075)) (node (node (lf 614411) (lf 1026922976333217832) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 1103503965503078436) (lf 16040452267) (lf 16040452267)) (node (lf 999920078253801626) (lf 8781695104366632828964) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522869)) (node (node (lf 10134659219) (lf 981890277923356724) (lf 10134659219) (lf 10134659219)) (node (lf 1432179320012783646) (lf 74771488571400) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 107598678076773038304280612) (lf 999913472794493008) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3252619)) (node (node (lf 10335977612) (lf 123158187999296) (lf 10335977612) (lf 10335977612)) (node (lf 44535120453641) (lf 828755799320117260) (lf 44535120453641) (lf 44535120453641)) (lf 958563) (lf 123154362794036))) (node (node (node (lf 1597579) (lf 7822194189957278826520) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 1103463281693196296) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916739) (lf 1044936278955327514) (lf 14295916739) (lf 14295916739)) (lf 3326221)) (node (node (lf 139275) (lf 15301640232) (lf 139275) (lf 139275)) (node (lf 105564995961004) (lf 1103512762401538096) (lf 105564995961004) (lf 105564995961004)) (node (lf 1843421) (lf 1044926379994955814) (lf 1843421) (lf 1843421)) (lf 3227975)) (node (node (lf 10268876933) (lf 1035944469373550644) (lf 10268876933) (lf 10268876933)) (node (lf 175926223028272) (lf 8560036922513145774088) (lf 175926223028272) (lf 175926223028272)) (lf 131407277777123) (lf 3383707)) (node (node (lf 12819095707) (lf 126457259802696) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385788735498) (lf 675621313871790100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859795) (lf 1116994971229945914))) (node (node (node (lf 11074117765) (lf 7822320290746845429784) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 134702523580428) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14832803989) (lf 96762929217568) (lf 14832803989) (lf 14832803989)) (lf 3490073)) (node (node (lf 1302667) (lf 7822320301741961707564) (lf 1302667) (lf 1302667)) (node (lf 12416606375) (lf 1103509466014089296) (lf 12416606375) (lf 12416606375)) (node (lf 14967070927) (lf 1044936280431722544) (lf 14967070927) (lf 14967070927)) (lf 3178841)) (node (node (lf 1253401) (lf 868404) (lf 1253401) (lf 1253401)) (node (lf 1859779) (lf 74772696842248) (lf 1859779) (lf 1859779)) (lf 66527500509225) (lf 10201653272)) (node (node (lf 15235063971) (lf 9150593979034708475980) (lf 15235063971) (lf 15235063971)) (node (lf 14832771277) (lf 101165002588180) (lf 14832771277) (lf 14832771277)) (lf 1693419988264583256) (lf 13690830859))) (node (node (node (lf 79790579942186610048679940) (lf 1026904285038542872) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 134701314785312) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769369) (lf 747687702794911780) (lf 66526963769369) (lf 66526963769369)) (lf 3326247)) (node (node (lf 3288473609) (lf 9150566939844758159404) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261784) (lf 8191020976244990836744) (lf 136352328261784) (lf 136352328261784)) (node (lf 1153045214564942032) (lf 114361558040656) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539297)) (node (node (lf 101715094446217) (lf 123157785346106) (lf 101715094446217) (lf 101715094446217)) (node (lf 15369609349) (lf 666609715362562060) (lf 15369609349) (lf 15369609349)) (lf 7315742821) (lf 9329000488)) (node (node (lf 125355869642914) (lf 9150611997831264501844) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966989007) (lf 6493992586751244533782) (lf 14966989007) (lf 14966989007)) (lf 2007261) (lf 14630838362)))) (node (node (node (node (lf 548899) (lf 1138794) (lf 548899) (lf 548899)) (node (lf 57727112241161) (lf 126458870415456) (lf 57727112241161) (lf 57727112241161)) (node (lf 1008921229322191048) (lf 765696601867157530) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3449251)) (node (node (lf 1663115) (lf 12885426216) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715651750) (lf 134702523793446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510321755) (lf 792724799788285990) (lf 6510321755) (lf 6510321755)) (lf 3522875)) (node (node (lf 10403111059) (lf 1008916274136809524) (lf 10403111059) (lf 10403111059)) (node (lf 1581247) (lf 6493992579054663139336) (lf 1581247) (lf 1581247)) (lf 15638241507) (lf 3473785)) (node (node (lf 14765162636) (lf 7822338331533634011208) (lf 14765162636) (lf 14765162636)) (node (lf 57730333810761) (lf 8560081960708442816524) (lf 57730333810761) (lf 57730333810761)) (lf 974931) (lf 1105972))) (node (node (node (lf 7158066364012550996100) (lf 94568200896536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 1103473177297993736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728659) (lf 747687700647411744) (lf 1728659) (lf 1728659)) (lf 3260687)) (node (node (lf 253963) (lf 16643981352) (lf 253963) (lf 253963)) (node (lf 1466419) (lf 134705745166440) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 8781695105466144456742) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 954846693886673028) (lf 1008926169741606964) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 141300197744825) (lf 792708305905909768) (lf 141300197744825) (lf 141300197744825)) (lf 1071984270166999206) (lf 83571943833624)) (node (node (lf 14966841503) (lf 8265096220299510841420) (lf 14966841503) (lf 14966841503)) (node (lf 927853687049044106) (lf 81368558338068) (lf 927853687049044106) (lf 927853687049044106)) (lf 991349) (lf 954873081225707592))) (node (node (node (lf 1351813) (lf 112160387203096) (lf 1351813) (lf 1351813)) (node (lf 95119232770189) (lf 1103512759985618956) (lf 95119232770189) (lf 95119232770189)) (node (lf 14899888278) (lf 12348751904) (lf 14899888278) (lf 14899888278)) (lf 3178785)) (node (node (lf 1433735) (lf 8043699245025388494892) (lf 1433735) (lf 1433735)) (node (lf 12416508055) (lf 828739306377019400) (lf 12416508055) (lf 12416508055)) (node (lf 1843297) (lf 936845485422542896) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 18143619768329) (lf 8043699252721969889338) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369576643) (lf 8560226073697495678984) (lf 15369576643) (lf 15369576643)) (lf 136904835899593) (lf 9328558120)) (node (node (lf 12013887651) (lf 1117004865827848268) (lf 12013887651) (lf 12013887651)) (node (lf 15906480269) (lf 1044916484390305812) (lf 15906480269) (lf 15906480269)) (lf 140754200461496) (lf 1026937269984591879))) (node (node (node (lf 79791760605869320014209030) (lf 1116976278525526040) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154468903) (lf 134703730999328) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 8560054952304818077732) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 5436219409) (lf 123156845821996) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909034) (lf 6124994647185017716744) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 1044939574134489150) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 1269787) (lf 12483117114) (lf 1269787) (lf 1269787)) (node (lf 1026932878649868420) (lf 8191020978444014092300) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 7315693613) (lf 136348502523944)) (node (node (lf 125355869642884) (lf 136353669906516) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 747680006213517334) (lf 16040845519) (lf 16040845519)) (lf 16040845503) (lf 1026943867054456843)))) (node (node (node (node (lf 1204357) (lf 16644137080) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 126459138850916) (lf 57727649128457) (lf 57727649128457)) (node (lf 1008921229322158224) (lf 828753601236353050) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227913)) (node (node (lf 81000834017446539126980612) (lf 1008918473160097832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 1103509463463952426) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321741) (lf 909828290939273254) (lf 6510321741) (lf 6510321741)) (lf 3309887)) (node (node (lf 7748434236364146507923) (lf 954875276826345524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325087) (lf 738665111585325064) (lf 12819325087) (lf 12819325087)) (lf 15638241445) (lf 3219847)) (node (node (lf 4228128799) (lf 8412670170690432434248) (lf 4228128799) (lf 4228128799)) (node (lf 15638077641) (lf 1044936278015803404) (lf 15638077641) (lf 15638077641)) (lf 1007667) (lf 954865384644313146))) (node (node (node (lf 2483101701) (lf 1026904284635496472) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 134699301781512) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 792724797103849504) (lf 48933972369429) (lf 48933972369429)) (lf 3227925)) (node (node (lf 647199) (lf 1026915279751774252) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 134703730999366) (lf 1466515) (lf 1466515)) (node (lf 15101321423) (lf 101166478983210) (lf 15101321423) (lf 15101321423)) (lf 3244369)) (node (node (lf 1252013892092182534) (lf 1035951066443415604) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1153027620231119024) (lf 8781442887394336833544) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1908841) (lf 918817891967762443)) (node (node (lf 10625756967207516225552) (lf 8265123241897275113548) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1679437) (lf 6125057704176870785044) (lf 1679437) (lf 1679437)) (lf 2040053) (lf 13422911560))) (node (node (node (lf 319495) (lf 954846691000483864) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 1103509461987557396) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287332425) (lf 5906153504) (lf 53332287332425) (lf 53332287332425)) (lf 3326241)) (node (node (lf 1695919) (lf 8265096202707324796972) (lf 1695919) (lf 1695919)) (node (lf 104465954128038) (lf 666607513789169672) (lf 104465954128038) (lf 104465954128038)) (node (lf 53332555800609) (lf 8781695110963702595632) (lf 53332555800609) (lf 53332555800609)) (lf 3539291)) (node (node (lf 48930482233365) (lf 8265096210403906191418) (lf 48930482233365) (lf 48930482233365)) (node (lf 14295867593) (lf 5682263784414951669772) (lf 14295867593) (lf 14295867593)) (lf 136355080093896) (lf 109960491499560)) (node (node (lf 29140078370853) (lf 981901274113589332) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465223) (lf 1044916484390453268) (lf 5436465223) (lf 5436465223)) (lf 1007675) (lf 14227767307))) (node (node (node (lf 7379382255801213173892) (lf 94565113888808) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468967) (lf 1103478676735262756) (lf 7449468967) (lf 7449468967)) (node (lf 104576584825608357357895706) (lf 8560081973902582349860) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211569)) (node (node (lf 11879456905) (lf 11543593004) (lf 11879456905) (lf 11879456905)) (node (lf 102816351084699) (lf 7674521149379438624776) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504023779) (lf 1044946171204288582) (lf 15504023779) (lf 15504023779)) (lf 3391851)) (node (node (lf 12550660251) (lf 9150503900445091135552) (lf 12550660251) (lf 12550660251)) (node (lf 12027628456416746422278) (lf 6272586616372495335436) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 15906480301) (lf 11543085067)) (node (node (lf 10847144907794660253702) (lf 9150593986731289870426) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 53331750395977) (lf 792716003695263766) (lf 53331750395977) (lf 53331750395977)) (lf 15973728446) (lf 15033171979))))) (node (node (node (node (node (lf 286725) (lf 15301640203) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 14630600794) (lf 15503581351) (lf 15503581351)) (node (lf 114912858317001) (lf 936831191234428950) (lf 114912858317001) (lf 114912858317001)) (lf 17249018049)) (node (node (lf 106507) (lf 426024) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1103492970386636836) (lf 16040468655) (lf 16040468655)) (node (lf 120410684874907) (lf 90165859631140) (lf 120410684874907) (lf 120410684874907)) (lf 3391797)) (node (node (lf 1543675923) (lf 1008908577555300404) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 747672307484590088) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 8560226109981379395658) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3309935)) (node (node (lf 10403094669) (lf 119859653066816) (lf 10403094669) (lf 10403094669)) (node (lf 1646665) (lf 1044912086343483404) (lf 1646665) (lf 1646665)) (lf 16040911055) (lf 116557292929076))) (node (node (node (lf 1597575) (lf 10200875032) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 16643981418) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933395) (lf 8560054946807259938842) (lf 5704933395) (lf 5704933395)) (lf 3195149)) (node (node (lf 13758472325) (lf 1026943867054456872) (lf 13758472325) (lf 13758472325)) (node (lf 106114751783085) (lf 1103496269726875696) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810651) (lf 1071957877524906022) (lf 1810651) (lf 1810651)) (lf 3547567)) (node (node (lf 10268876947) (lf 981901273039798324) (lf 10268876947) (lf 10268876947)) (node (lf 1564831) (lf 747672309632122888) (lf 1564831) (lf 1564831)) (lf 61029942616103) (lf 3473789)) (node (node (lf 6375596055) (lf 123158724870216) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 6124994653782087483412) (lf 1663051) (lf 1663051)) (lf 2007267) (lf 1035930178205564986))) (node (node (node (lf 11074084997) (lf 102264782405656) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 1103463281961631756) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308438262509879316) (lf 93463186325536) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3277079)) (node (node (lf 1302673) (lf 837764095804915756) (lf 1302673) (lf 1302673)) (node (lf 11363716796102272647188) (lf 134703731114058) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967070927) (lf 1044928579018358826) (lf 14967070927) (lf 14967070927)) (lf 3473749)) (node (node (lf 1253527) (lf 15301640244) (lf 1253527) (lf 1253527)) (node (lf 5033746499) (lf 855758701897170952) (lf 5033746499) (lf 5033746499)) (lf 66527500738633) (lf 1026904284635267083)) (node (node (lf 11208532131) (lf 8412724216084984234060) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301387) (lf 7674593213570546450452) (lf 121510062301387) (lf 121510062301387)) (lf 66528440295513) (lf 1008918476045942860))) (node (node (node (lf 1122313) (lf 8412724187497681911832) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 1103509462121775126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426865689) (lf 1071984262045827104) (lf 66526426865689) (lf 66526426865689)) (lf 3227943)) (node (node (lf 3288473613) (lf 9150539918246993887276) (lf 3288473613) (lf 3288473613)) (node (lf 12953526425) (lf 666607516339306504) (lf 12953526425) (lf 12953526425)) (node (lf 12986944727638820388896) (lf 127555697705030) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3440993)) (node (node (lf 84122774184073) (lf 981886980462428218) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369576581) (lf 6493920523659648335884) (lf 15369576581) (lf 15369576581)) (lf 109412288176133265261412394) (lf 125353654517800)) (node (node (lf 125905692565667) (lf 9150593983432754987092) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 936831191234117654) (lf 6375989319) (lf 6375989319)) (lf 2105581) (lf 1026940568519524363)))) (node (node (node (node (lf 548875) (lf 15435874315) (lf 548875) (lf 548875)) (node (lf 57727112241189) (lf 1026943867457142880) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724066449) (lf 936831191771381782) (lf 114912724066449) (lf 114912724066449)) (lf 3252619)) (node (node (lf 1155211) (lf 102261695397928) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 1103509463061299236) (lf 12819226791) (lf 12819226791)) (node (lf 990912328639266970) (lf 828755801064947750) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359035)) (node (node (lf 10403094675) (lf 1026926274868150324) (lf 10403094675) (lf 10403094675)) (node (lf 12953575611) (lf 936823494652723208) (lf 12953575611) (lf 12953575611)) (node (lf 13134604255219359170596) (lf 1044949469739286608) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3408249)) (node (node (lf 14765211796) (lf 125357211287616) (lf 14765211796) (lf 14765211796)) (node (lf 57730333745223) (lf 7453250294686092181516) (lf 57730333745223) (lf 57730333745223)) (lf 958547) (lf 125351036878859))) (node (node (node (lf 1335443) (lf 8043555118842196099096) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 1103464381204840456) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916691) (lf 909811792090808346) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 253969) (lf 1117018059967332392) (lf 253969) (lf 253969)) (node (lf 97318457409680) (lf 16443179078) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832804045) (lf 936839987864404006) (lf 14832804045) (lf 14832804045)) (lf 3260743)) (node (node (lf 14295441557) (lf 116555346772020) (lf 14295441557) (lf 14295441557)) (node (lf 175926223028256) (lf 8781397851398063046664) (lf 175926223028256) (lf 175926223028256)) (lf 131407277777063) (lf 83571943604235)) (node (node (lf 14966579355) (lf 13422641224) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 8559964871516177481748) (lf 120410416455883) (lf 120410416455883)) (lf 1859763) (lf 900825487650652224))) (node (node (node (lf 1155205) (lf 8265042148516679974936) (lf 1155205) (lf 1155205)) (node (lf 97318390292645) (lf 134699570216972) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098999269653364884) (lf 1044931877552914464) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162395)) (node (node (lf 1433739) (lf 109962706092076) (lf 1433739) (lf 1433739)) (node (lf 12416606359) (lf 134705744511064) (lf 12416606359) (lf 12416606359)) (node (lf 14967070879) (lf 936845484885590064) (lf 14967070879) (lf 14967070879)) (lf 3227993)) (node (node (lf 18143619768341) (lf 16643981364) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161633475) (lf 1044909887320539144) (lf 14161633475) (lf 14161633475)) (lf 136904835916005) (lf 1116976279532273688)) (node (node (lf 11476983971) (lf 125358016593996) (lf 11476983971) (lf 11476983971)) (node (lf 15906513101) (lf 8560145015501272629268) (lf 15906513101) (lf 15906513101)) (lf 1693419988130267224) (lf 13691347020))) (node (node (node (lf 79791760533807327459983364) (lf 125354526933016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 134701985955872) (lf 3288719399) (lf 3288719399)) (node (lf 66526426767385) (lf 747687704002871332) (lf 66526426767385) (lf 66526426767385)) (lf 3424553)) (node (node (lf 5435957257) (lf 8412724198492798189612) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 8559955857719852957704) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 1044949475108126800) (lf 140752589668572) (lf 140752589668572)) (lf 3375461)) (node (node (lf 84122707067016) (lf 9150593969139103825978) (lf 84122707067016) (lf 84122707067016)) (node (lf 15369674885) (lf 7453151215494289850380) (lf 15369674885) (lf 15369674885)) (lf 7315742797) (lf 1105960)) (node (node (lf 1026915284114751620) (lf 126458065109076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040730831) (lf 738672808166719510) (lf 16040730831) (lf 16040730831)) (lf 1941725) (lf 14630469643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959466) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 15033253984) (lf 26940786647049) (lf 26940786647049)) (node (lf 8265082710607389065360) (lf 1044919782924877850) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3514795)) (node (node (lf 1155085) (lf 109958276907048) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1103486373450989606) (lf 1450033) (lf 1450033)) (node (lf 6241869909) (lf 8560081975002093977638) (lf 6241869909) (lf 6241869909)) (lf 3162431)) (node (node (lf 12013723795) (lf 1035937872303685684) (lf 12013723795) (lf 12013723795)) (node (lf 12953575599) (lf 828752500516749320) (lf 12953575599) (lf 12953575599)) (lf 128108474425509) (lf 3506553)) (node (node (lf 1302559) (lf 8265060189303468556360) (lf 1302559) (lf 1302559)) (node (lf 48933703852041) (lf 101164465569804) (lf 48933703852041) (lf 48933703852041)) (lf 974899) (lf 425995))) (node (node (node (lf 1089541) (lf 9150359763266782461976) (lf 1089541) (lf 1089541)) (node (lf 837765199746654346) (lf 1103478674856214536) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14698569923) (lf 792723697592205344) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 385035) (lf 864785690750517292) (lf 385035) (lf 385035)) (node (lf 3959857203) (lf 134702925660222) (lf 3959857203) (lf 3959857203)) (node (lf 1576312652513787934) (lf 828759099868315690) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3457357)) (node (node (lf 1237015) (lf 119853881704500) (lf 1237015) (lf 1237015)) (node (lf 141300197744817) (lf 7674638242969750470664) (lf 141300197744817) (lf 141300197744817)) (lf 127558852821158) (lf 837753102634795032)) (node (node (lf 53330676293657) (lf 954875278302806092) (lf 53330676293657) (lf 53330676293657)) (node (lf 981897982156300426) (lf 936830091722489876) (lf 981897982156300426) (lf 981897982156300426)) (lf 958565) (lf 1008916276754251848))) (node (node (node (lf 1105927) (lf 9150503878454858579992) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 1103472078591655956) (lf 130303739125901) (lf 130303739125901)) (node (lf 1720470) (lf 127555697704992) (lf 1720470) (lf 1720470)) (lf 3211553)) (node (node (lf 1695879) (lf 8265060173910305767468) (lf 1695879) (lf 1695879)) (node (lf 12819259543) (lf 630578719320277000) (lf 12819259543) (lf 12819259543)) (node (lf 53332690018385) (lf 8560226095687728234544) (lf 53332690018385) (lf 53332690018385)) (lf 3391835)) (node (node (lf 48930482233367) (lf 8265060181606887161914) (lf 48930482233367) (lf 48930482233367)) (node (lf 14295867587) (lf 1044909887320686600) (lf 14295867587) (lf 14295867587)) (lf 1117020816129425608) (lf 102263909990440)) (node (node (lf 15235113123) (lf 136353133035596) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898132620) (lf 936830092259754004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136905574121656) (lf 1026937269984591883))) (node (node (node (lf 110511187370117) (lf 136349643374616) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243499) (lf 16442392608) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 828759099465662500) (lf 52232909840411) (lf 52232909840411)) (lf 3391789)) (node (node (lf 9731940489) (lf 9150593961442522431532) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909018) (lf 6493929528659879837704) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 8560199081786545356862) (lf 6913040483) (lf 6913040483)) (lf 3506533)) (node (node (lf 50031738740763) (lf 1116994970223198266) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276696379524) (lf 8559955859918876213260) (lf 1026937276696379524) (lf 1026937276696379524)) (lf 7315497005) (lf 1008900883859898412)) (node (node (lf 10846892702916925472774) (lf 8412724223781565628506) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1071978771065200842) (lf 747680007421476886) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 17181819102) (lf 1026943869671735392)))) (node (node (node (node (lf 1335429) (lf 774702701744554008) (lf 1335429) (lf 1335429)) (node (lf 10920940892388331913224) (lf 15301689444) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1008921229187940496) (lf 7453232287984164061210) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260681)) (node (node (lf 9887797121270329483274) (lf 13690830888) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 35737416605713) (lf 134702523875376) (lf 35737416605713) (lf 35737416605713)) (node (lf 6241820749) (lf 936849888703545382) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 1220629) (lf 981896874993221684) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 8560027915313891016712) (lf 1564859) (lf 1564859)) (lf 15906676901) (lf 3375485)) (node (node (lf 6375612447) (lf 116561655005256) (lf 6375612447) (lf 6375612447)) (node (lf 14027399305) (lf 1044912086343794700) (lf 14027399305) (lf 14027399305)) (lf 811091) (lf 954865381221548043))) (node (node (node (lf 1409392645) (lf 10200973336) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1103492968507588616) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133264076821) (lf 101166210138144) (lf 51133264076821) (lf 51133264076821)) (lf 3326229)) (node (node (lf 647215) (lf 94565113954348) (lf 647215) (lf 647215)) (node (lf 12550824099) (lf 16442392646) (lf 12550824099) (lf 12550824099)) (node (lf 1843423) (lf 1044936280029069354) (lf 1843423) (lf 1843423)) (lf 3260753)) (node (node (lf 1252017190694215686) (lf 123152416636980) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 140750441922744) (lf 101164197134344) (lf 140750441922744) (lf 140750441922744)) (lf 66527500755045) (lf 954846692946640920)) (node (node (lf 87046201075363972919787536) (lf 8412697194487219961932) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388921869) (lf 6493992585651732906004) (lf 44535388921869) (lf 44535388921869)) (lf 2007269) (lf 954875276826345483))) (node (node (node (lf 581639) (lf 116558433779736) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 1103472078725873686) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769429) (lf 127550328717344) (lf 66526963769429) (lf 66526963769429)) (lf 3195173)) (node (node (lf 7600842271574581133446) (lf 8412670155297269645356) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 104465954128022) (lf 6051198663690790535176) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332287299617) (lf 104465953390654) (lf 53332287299617) (lf 53332287299617)) (lf 3162463)) (node (node (lf 48929945329673) (lf 954865382698156090) (lf 48929945329673) (lf 48929945329673)) (node (lf 15369609417) (lf 666609712812425228) (lf 15369609417) (lf 15369609417)) (lf 136355080077512) (lf 112159246352424)) (node (node (lf 55528357437477) (lf 119860995244116) (lf 55528357437477) (lf 55528357437477)) (node (lf 6376005711) (lf 6272586621870053474326) (lf 6376005711) (lf 6376005711)) (lf 1007725) (lf 14228217940))) (node (node (node (lf 900799099506311300) (lf 11543085096) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 792723702625468452) (lf 7449600047) (lf 7449600047)) (node (lf 104576584816600607743361050) (lf 8781442902787499622436) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244337)) (node (node (lf 14026940553) (lf 1116987273641803820) (lf 14026940553) (lf 14026940553)) (node (lf 104466155454634) (lf 675614716802023432) (lf 104466155454634) (lf 104466155454634)) (node (lf 15369789635) (lf 114355115524166) (lf 15369789635) (lf 15369789635)) (lf 3441003)) (node (node (lf 12550627475) (lf 8412670166292385923136) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 7453178237092054122508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130307430383788) (lf 11543863340)) (node (node (lf 10847144907794593103878) (lf 8486529214475047567450) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750363153) (lf 8560081966206000955414) (lf 53331750363153) (lf 53331750363153)) (lf 2105593) (lf 15033524320))))) (node (node (node (node (node (lf 548869) (lf 15301959780) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 1117012562409242714) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085573325) (lf 82469278236694) (lf 123709085573325) (lf 123709085573325)) (lf 17248821441)) (node (node (lf 221195) (lf 136347495333928) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1103496268921569316) (lf 11745452199) (lf 11745452199)) (node (lf 999920078253867210) (lf 936838888352776228) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424565)) (node (node (lf 1812111379) (lf 102261695397940) (lf 1812111379) (lf 1812111379)) (node (lf 11732417495893935505438) (lf 792708304429383688) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1876069) (lf 999910174259609674) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 14832328853) (lf 9150566950839874437184) (lf 14832328853) (lf 14832328853)) (node (lf 48933703852103) (lf 8560027917512914272268) (lf 48933703852103) (lf 48933703852103)) (lf 16040911023) (lf 116553870114827))) (node (node (node (lf 1204363) (lf 774702702281457688) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 134705744666728) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1745107) (lf 7453277323980437848090) (lf 1745107) (lf 1745107)) (lf 3244301)) (node (node (lf 13758734477) (lf 15033172008) (lf 13758734477) (lf 13758734477)) (node (lf 106114751766673) (lf 134701986283568) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305045) (lf 936839987327451174) (lf 15101305045) (lf 15101305045)) (lf 3162439)) (node (node (lf 117108257235091) (lf 1008922871206674484) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581121) (lf 7674593206973476683784) (lf 1581121) (lf 1581121)) (lf 57731273252903) (lf 3506557)) (node (node (lf 6375858207) (lf 125357748158536) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 6493929535256949604372) (lf 58829979623499) (lf 58829979623499)) (lf 2007251) (lf 102263910383674))) (node (node (node (lf 1122437) (lf 8043645190834743672856) (lf 1122437) (lf 1122437)) (node (lf 59926403915789) (lf 1103472078054785036) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262711230484) (lf 909820588183601184) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3293463)) (node (node (lf 1433745) (lf 8412580083304722071596) (lf 1433745) (lf 1433745)) (node (lf 1387172460461588500) (lf 1103509465611436106) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1827035) (lf 909828291610361904) (lf 1827035) (lf 1827035)) (lf 3490133)) (node (node (lf 1237139) (lf 1117018059967332404) (lf 1237139) (lf 1237139)) (node (lf 1663171) (lf 909801896486158344) (lf 1663171) (lf 1663171)) (lf 66527500738601) (lf 1026904287253135384)) (node (node (lf 11476967587) (lf 1008918473831350348) (lf 11476967587) (lf 11476967587)) (node (lf 13758980237) (lf 828755799856988180) (lf 13758980237) (lf 13758980237)) (lf 13872496543863466164312) (lf 1035940073810214988))) (node (node (node (lf 40134926016521) (lf 1008889886529028120) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062946280693858444) (lf 1103475377529241626) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769417) (lf 6494001601647080685604) (lf 66526963769417) (lf 66526963769417)) (lf 3260711)) (node (node (lf 5435957261) (lf 8265123224305089069100) (lf 5435957261) (lf 5435957261)) (node (lf 16711688377) (lf 7674512142180183867400) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212113) (lf 130854232637510) (lf 123710025212113) (lf 123710025212113)) (lf 3490145)) (node (node (lf 101715094462613) (lf 119859250413626) (lf 101715094462613) (lf 101715094462613)) (node (lf 15369674957) (lf 828743704692031500) (lf 15369674957) (lf 15369674957)) (lf 109412288167125515646877738) (lf 126452897726504)) (node (node (lf 125905692565637) (lf 1026937270387376212) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 82469277925398) (lf 7449731143) (lf 7449731143)) (lf 2105565) (lf 1035947770391609434)))) (node (node (node (node (lf 286739) (lf 1106026) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 125359358771296) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085556881) (lf 8560226081394077073430) (lf 123709085556881) (lf 123709085556881)) (lf 3318163)) (node (node (lf 1269899) (lf 12482723880) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 1103512761596231716) (lf 16040452263) (lf 16040452263)) (node (lf 999919527894007962) (lf 828759099599880230) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391803)) (node (node (lf 12013707411) (lf 12885426228) (lf 12013707411) (lf 12013707411)) (node (lf 12953575611) (lf 74772696530952) (lf 12953575611) (lf 12953575611)) (node (lf 13134604257418382426148) (lf 1044957166320730200) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424633)) (node (node (lf 14765211788) (lf 1116998268758081600) (lf 14765211788) (lf 14765211788)) (node (lf 48933166964745) (lf 8560054939110678544396) (lf 48933166964745) (lf 48933166964745)) (lf 1007735) (lf 125353654517812))) (node (node (node (lf 1597587) (lf 8264916047727113371672) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 134699301470216) (lf 102816082649251) (lf 102816082649251)) (node (lf 1794259) (lf 1044919782925189146) (lf 1794259) (lf 1794259)) (lf 3211535)) (node (node (lf 385041) (lf 15435874344) (lf 385041) (lf 385041)) (node (lf 105564995960976) (lf 134704134553680) (lf 105564995960976) (lf 105564995960976)) (node (lf 1810645) (lf 8560226090190170095654) (lf 1810645) (lf 1810645)) (lf 3293511)) (node (node (lf 117108257235077) (lf 14227767348) (lf 117108257235077) (lf 117108257235077)) (node (lf 175926222913568) (lf 828755799051681800) (lf 175926222913568) (lf 175926222913568)) (lf 131407143526567) (lf 9060024331)) (node (node (lf 12819095703) (lf 136352864600136) (lf 12819095703) (lf 12819095703)) (node (lf 120410282221763) (lf 747678904554356756) (lf 120410282221763) (lf 120410282221763)) (lf 1728691) (lf 1026926277485690944))) (node (node (node (lf 11074183301) (lf 8412616101106624823320) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 1103492968776024076) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967005335) (lf 12348604448) (lf 14967005335) (lf 14967005335)) (lf 3195163)) (node (node (lf 1695883) (lf 9150485875051465343020) (lf 1695883) (lf 1695883)) (node (lf 12819308711) (lf 1103512766159634536) (lf 12819308711) (lf 12819308711)) (node (lf 1827023) (lf 1044931877553094704) (lf 1827023) (lf 1827023)) (lf 3277145)) (node (node (lf 13745439023113) (lf 9150449853951027707962) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 909801897425715208) (lf 15235375299) (lf 15235375299)) (lf 128108608659657) (lf 94567328481320)) (node (node (lf 12013854883) (lf 126457528238156) (lf 12013854883) (lf 12013854883)) (node (lf 14027432077) (lf 936830091722801172) (lf 14027432077) (lf 14027432077)) (lf 141303956185273) (lf 1117004867103031372))) (node (node (node (lf 79791760605864921497911300) (lf 126454038577176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 16443179040) (lf 4228259887) (lf 4228259887)) (node (lf 12691792317210304249880) (lf 8560036937906308562980) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162411)) (node (node (lf 3288604689) (lf 8486511174787770613804) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 675614713043927048) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564942032) (lf 127555697705048) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391845)) (node (node (lf 101165338640532) (lf 1026922976736215098) (lf 101165338640532) (lf 101165338640532)) (node (lf 1026937276964864194) (lf 7674512144379207122956) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 7315742765) (lf 327691)) (node (node (lf 125355399856260) (lf 14227947604) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972619) (lf 6494001593950499291158) (lf 14966972619) (lf 14966972619)) (lf 140753864851676) (lf 14630871130)))) (node (node (node (node (lf 1106053) (lf 16644104312) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 1117015860944126048) (lf 57727649128485) (lf 57727649128485)) (node (lf 941365585509941392) (lf 7453223280784909303834) (lf 941365585509941392) (lf 941365585509941392)) (lf 3178761)) (node (node (lf 9887652990688889487364) (lf 13422362664) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 134701315194918) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241869901) (lf 855785095410728998) (lf 6241869901) (lf 6241869901)) (lf 3244351)) (node (node (lf 12013756563) (lf 13422362676) (lf 12013756563) (lf 12013756563)) (node (lf 12953575583) (lf 738665110377365512) (lf 12953575583) (lf 12953575583)) (lf 15369789605) (lf 3539321)) (node (node (lf 2214846491) (lf 112163608428616) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874249) (lf 909828289194442764) (lf 57729796874249) (lf 57729796874249)) (lf 1007715) (lf 1138740))) (node (node (node (lf 872488965) (lf 954846689523826712) (lf 872488965) (lf 872488965)) (node (lf 837764100167843978) (lf 134702523547656) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698569875) (lf 90164651393056) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 647179) (lf 918828887084269612) (lf 647179) (lf 647179)) (node (lf 1532083) (lf 134702925807678) (lf 1532083) (lf 1532083)) (node (lf 15101321435) (lf 8560081977201117233194) (lf 15101321435) (lf 15101321435)) (lf 3178833)) (node (node (lf 10256524826167014998022) (lf 14630469684) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 141300197695665) (lf 792708307113869320) (lf 141300197695665) (lf 141300197695665)) (lf 130857454854310) (lf 900803497418096664)) (node (node (lf 10625612834976808763408) (lf 116561923440716) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 981896882577490058) (lf 81369766297620) (lf 981896882577490058) (lf 981896882577490058)) (lf 958549) (lf 1008916277022687304))) (node (node (node (lf 73735) (lf 8265096191712208519192) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 134702523645972) (lf 97318390243469) (lf 97318390243469)) (node (lf 1818774) (lf 104458302767136) (lf 1818774) (lf 1818774)) (lf 3244321)) (node (node (lf 1433759) (lf 112161729380396) (lf 1433759) (lf 1433759)) (node (lf 12013854871) (lf 630578720528236552) (lf 12013854871) (lf 12013854871)) (node (lf 53332690018337) (lf 999895880608448560) (lf 53332690018337) (lf 53332690018337)) (lf 3473755)) (node (node (lf 48929945346057) (lf 112162668904506) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369609411) (lf 8781695088973470040072) (lf 15369609411) (lf 15369609411)) (lf 136355080093924) (lf 105562176487464)) (node (node (lf 8338730055520019054755) (lf 8265123246295321624660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 8560226080294565445652) (lf 1695823) (lf 1695823)) (lf 1007723) (lf 116557561544788))) (node (node (node (lf 110511187435657) (lf 864785690750451752) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449468971) (lf 134705744511008) (lf 7449468971) (lf 7449468971)) (node (lf 104576584825608357357961290) (lf 792723699068698660) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3457325)) (node (node (lf 11879456909) (lf 125355869110316) (lf 11879456909) (lf 11879456909)) (node (lf 11585104749883086422042) (lf 828744803935240200) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181475939) (lf 8560226103384309628990) (lf 7181475939) (lf 7181475939)) (lf 3539301)) (node (node (lf 10404224882845061103626) (lf 136351925076026) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1026937276964814980) (lf 8781316788803793485836) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 15906676941) (lf 1026915282100977708)) (node (node (lf 88859811084653856798556166) (lf 1008926170412744794) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 8560054944608236683286) (lf 1712209) (lf 1712209)) (lf 17181819070) (lf 1035951068926492768)))) (node (node (node (node (lf 1597573) (lf 83566373699608) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 136354743648356) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 6494019610548032061466) (lf 1728595) (lf 1728595)) (lf 3293449)) (node (node (lf 11611021453) (lf 14227767336) (lf 11611021453) (lf 11611021453)) (node (lf 91880723694654925561987088) (lf 1103486374122078256) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101305051) (lf 101166210547750) (lf 15101305051) (lf 15101305051)) (lf 3408193)) (node (node (lf 46732801155093) (lf 1008918473160097844) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325103) (lf 8781388844198808289288) (lf 12819325103) (lf 12819325103)) (lf 9003074085041039229092) (lf 3391869)) (node (node (lf 2080595991) (lf 119860189937736) (lf 2080595991) (lf 2080595991)) (node (lf 15638012041) (lf 909804096448970764) (lf 15638012041) (lf 15638012041)) (lf 811059) (lf 981886979388424203))) (node (node (node (lf 2483134469) (lf 7822257240352062128152) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 134699301928968) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262711230546) (lf 91264163037216) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3162391)) (node (node (lf 81605370723245044590002182) (lf 11543150636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 134705073340486) (lf 12550824083) (lf 12550824083)) (node (lf 15101321375) (lf 1044928579018211370) (lf 15101321375) (lf 15101321375)) (lf 3342673)) (node (node (lf 1252017190627065862) (lf 15033172020) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 140750441922736) (lf 936849886690279432) (lf 140750441922736) (lf 140750441922736)) (lf 57731273498665) (lf 981868287690473483)) (node (node (lf 2617548835) (lf 981896876067078220) (lf 2617548835) (lf 2617548835)) (node (lf 12249124504285601153036) (lf 7674584206371291693076) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2007253) (lf 981896874993221643))) (node (node (node (lf 1122439) (lf 8265123213309972791320) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 1103473178237517846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287332377) (lf 114355115524128) (lf 53332287332377) (lf 53332287332377)) (lf 3309861)) (node (node (lf 1187857) (lf 8486457131592242069548) (lf 1187857) (lf 1187857)) (node (lf 101167016493206) (lf 6124985639985762959368) (lf 101167016493206) (lf 101167016493206)) (node (lf 12986944728738600517712) (lf 1044939579503476798) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277151)) (node (node (lf 48930482233353) (lf 116560715481146) (lf 48930482233353) (lf 48930482233353)) (node (lf 13758963845) (lf 6051198665889813790732) (lf 13758963845) (lf 13758963845)) (lf 61030076604459) (lf 116557292929064)) (node (node (lf 55528894308389) (lf 9150566961834990714964) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449747535) (lf 747680004065984534) (lf 7449747535) (lf 7449747535)) (lf 893021) (lf 1117009264881107028))) (node (node (node (lf 900803497552822404) (lf 1116987273641295912) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702699) (lf 134702523777060) (lf 11879702699) (lf 11879702699)) (node (lf 104576584825607806998102042) (lf 936849888569327652) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260721)) (node (node (lf 14027202705) (lf 136350985551916) (lf 14027202705) (lf 14027202705)) (node (lf 104466155454618) (lf 8191029983444245594120) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369789603) (lf 1044949469739221062) (lf 15369789603) (lf 15369789603)) (lf 3457387)) (node (node (lf 14698111123) (lf 8486457142587358347328) (lf 14698111123) (lf 14698111123)) (node (lf 12027736542807803314182) (lf 738667307118886924) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1957999) (lf 1116987274916986924)) (node (node (lf 11745419427) (lf 1026940568922259546) (lf 11745419427) (lf 11745419427)) (node (lf 101553310987325458780586000) (lf 101165136805910) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105569) (lf 1117015861950873696))))))
set_option maxRecDepth 524288 in
private def p25105 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38da326c7190c99392604280e5048600fc04b4137820a053409b407980c603ec03c82811c85391e1328e4581ee0aba721c2e5055d390601783769c7f023c0d68e389c7b00c41bb4e3b838a07ba08dc141023534b60a284549a4302446904633808e34b205fc633017d38e607f83eb01b91846308809a9c6f059403c4e35850a0aba6c3c057017e015c6c34e33865206da355c0f9032518c605f86310e161aac7064e318d4e185a717c0570116183c70843ab868a0eaa716c2731aed38ae0af81b89c5303fc71346b38e361aca713c09104fe03721dac0930769389606e8e23811a063a316c0bf0c5a18c438c870b0c2e1aac036800706f50ee604983b89c43018c14080dc9c3f37040de4e1d8192386e06d82ac9b6b02fc318870b0d5636d270cc037013518d605f86351c2f1b8438285809c2b03241574e0581d60f847024e1187b2015c1a28e109c27015c708c38b06f9382e70580be9c1f1adc2004e0d80ae0e2c1c04e0b8c62186c03746378c6e02fa09cc05702a604e2704c0c501ae0ab21d5c55f075534c626c8d309c0f186c35d4e0584360e44306c0570c1936160a98d849c0718b405f4e0184760a826bccd7903ed37fe18282e29bfb015c105803b00d537ee17783069bf3054c074820f04da19a2151c329054537de26c84029b07065406280d706120c9c157466980ae36c4370866903ea003c0028d829b63015c30f86471b6137d602b815302791a6638186989b1b02fc6c681bc9be7031406b82ae9be308ec1544d95812236526f7c1c704c51ac634e86b09bdb0cc415746118c2202fa317c62f017d34c605f84031a6218b26f5cdc1036d37a619882e29bcf0b3c19f4de580ae038404b806d1bc7186c313422385de088a6f0c10d032519b614d832e8c27184c3364ddf823a05b2347c7210d1d361602b80e9033236126eec2d308a919ce28d81ee8c571afc34e862a8c5319cc37086289bb70a041574dd98e1e1a826ebc04b032137562e48dd38bc21c34390871e9b0b06dc6c286568b9716cc2108465092a172a30ac6150d8d1b5639086d48e1f1c443874dd18c6a02fa360c7210d81373e2dc82b50585373615a82c09b9714f468e4dc987da03726e3c1c503d1348e2dc82b51a4519be38c866e9b8b070c29481fc9b871c2c3324dc18cae186e385861a8e13016c10787089b5309c46d44dbf80b204e26dbc153036d36a602c8da89a470b046b082f48d1b1cac346467b8b720b046b585c88ce319c433d82a08e1300e403546258e36189233cc6790541168e2d185e11a461c226d3c08900b6070c6db82250cc6198638d86708c47016c6db46118c5a1c64311460f8d6202fc30886368c171984334860b0c1e185c3578da69b7b18c405f460d817e18b4318860b0c1a185c3558da79b4e01ba6ddc70b0d5536e633486e10d5d36de0e181f69b6b14a46d9c345070536c60358003026d34de0228d369b5f025c14f86250cf71c6c33d4dad81260fa406e4dab9b5602fa321c70b0c8536ae321870b0c6136a605f86310c1a190c09f46818c1e1a026d3c00706f918fe38c863e9b4b077c45f4d8b80b2362a6d1c06b1aeb02fc6ba86168ca31c0c3284da18d4e194a6cfc16908a935fe6bf86609b3b067c09b4d9b851a0b7a6ccc7190cc1365e02f80788c9f1c6c3274d95838e08e2353c7190d4d364e05f86310c1a1aac1bd4d918ca606e26c7c0bf1b1b35d43294d8b8212362605f8d878c62361630686430271360e09b806b1b0318fc6bfc7190c2d18e638d863883e702440f94d3b812634ea6bec60f0cd11bee39086fa9af703dc1564d798cd202fc307863483e70a2411a41eb83d600740f94183811e060a6bbc1c303e9060e08981828cf302fc33c8d758e3218b203fc05f00fd35ce00f803103d134be0238d2e8e3b1c742f04d71811e060a6b7c2e5028a0ae416e4d619ac21a322e9c5bf0ba5073e0e781d10b6115462dd85510ba1172e22086c70b96185630a87149adb051416f4d6b8e1a1a1639086849ad316ec30282e70ba5359e0e580329acb06d41964d638b7e109c257812d0899184e30986a09ac31cac3414d3d85861a1e2f08d3d0d0d357e2d985ca8d871c44361464b8c2a192a6aec04f03d91b4e39586d29ab70bfc18082bd0465356638886869aaf00b401785049aab12c46a84d5383aa0a2c1194d518142063a6a7c28904611b961438232883b137c38787110dc9104e20980c90839353617f83030122071c14482329a97017c07d80789a9327344ea853d139d351e6a38b5107122d2a6a3c39316a60e345a446958e321a525a6c6010bdd0e4e1c983871699351635686458e0619126a1c0cf01aa00ca6a0c5b50a2234fe2f086f11a7b1c4439141cb8392072c2d84d3b87de0ee269cc3f301b91b7638c86dc9a6f017c1d0807c9a6b16ec2e94d3380be0e7c03e4d318e321ada273c4e909ce17ba695c093068e34aa697c05f01fa0e7403e4d2d80be03f41ce807a9a570f0c1f483b09a531784195871f0e421a7a693c4b10bdd349624b85d9074e15b423b85e10da6348e395871c9a430a2c11a4d1f8bb215b41d385649a3b16cc2e4850b1a371c34377c7210ddd346612485e10cee1c1c3924d178bb2125c1d3847c9a2b124c23c441182320632204c40908220372689c5b30a96119c2e6442b885610b40194d118ade22c22e3c5b30b8d) (q (ReplayFast.packedGroup 6 0x346c2e44f4180c2115a79fc4f70a1d3cf61a283e1071e3af675e837a9e772dc40ab8b589d873b0c1c04f39806e0ef404c4f37809e04ca692c4211a493cd66f180969e671b9c3924f3181220a2406e4f2f9a562db2796c10502122d6a795c1171ae13ca602c8d888ce7014c3394f2780a600ca792c5010b613c8e13581c1047a0892790c3e70a460df26d5c1991b5604f26a7c2f91a9d137e24c84df0dc61b042234f1f84b60ac607b80a885570ac406382aa9e3b35643504f1b861a3c6615b82fc9e2f12c405381929e2b2534789c8850a8e2512788c4f50a153c3e30285ee86f31bc437e42c5858a167c287436f86de007c1bc4f0d81f202a2785c04d078e0d1c1b84f098d8e1c92783c4a108521132782c56b1da53c0e36086ef0a12167421f4f018302064277fc7230df2159a77ec5ab0a3e014c1a483709df7129c77cc42708993bde0a282dc9deb05142294ef389fe00ca778c6c308813bb677682c29ddf13fc27e80329ddb16546af4eeb8852121a774c1811dcf10bc2444ed1892a3b426eccdd906593b96096844c9dc71be43914ee18bc2163c6af4edf8e3a0ad434682f69dbb374c2e34edb8d6a1b5a76cc2b505ed3b5e0e382329da7022c0448ed29dab374c6af4ed389ee159a768c42108f93b3e02d86af1b7635f46de800b03ed389600d81e89aab12c46aa8e249d9b013c0f74ecb8c4a1aa2764c21b1d8f0d141c88ec586fa3b0e718806e8e4f01643938d45027d3b062de81ee9d7f12ac0c94ebd9c6201b275dc4c51d7310bc2434e83812e3a0c0dc4eb781f634ce0238d329d6b0ca40cd8dea9d67068c6df4eb1885e127c25b84868ce308f43384eaf81fe0ab2756c03b00dd3aae25785ee9d5312f42754ea78d620dea752ce3706e13a8e09984af031d3a860df8e651bf939f673e81f89d3f03fc1574e9d80c206bc06e4e9b850a17da74cc5ff097a17e274bcde301313a5607d8e6d808639b2749c4930c113a4614282a89d1f0a141564e8d84ee36f2745c6010bed3a2625685ee82ef0bbc0d081769d0f0adc1814e85850606cc71c4d39836634e21ffc4dd07fd3a0e31286549d0307dc009837c9cff0b542d84d39852234e273ecdb907010bce15a82f29cf706e432b8643026d35866e68d6105e52e7e0ad8b9e9cf313740dc4e77839607ba73ac25d0bdd39ce290855a9caf395c30b4e718d4a18dc30b86b100de39be003837a82431c1c0904d918d4a3642707c6a51c1d39b60b58d969cd7008c0f442f185e2168a734c1cb03e1399e6bf8e2c9ccb185c6cc81f49cc734fc2874e618a360dd272fc6d308ed397608885b09cb704240cb8e529cb3146c0f54e578c7e04e272ac0f9079e02a2729c6270c8636fa338c26b038219c41124e37869638be1a485b09c3301ac6c08d9c9c2717f469a4e058bfe12f42fa4e0380d637e630b8df78c7e36fa6f2c4970dd137160218d969af3039401f82431af136ce0a98d9c9b5f36e41be4da7821204fa6bcc0851b5d184604286109a8f016c6bc4d238116381268ac3e11c5d182e02e860a84470224111472b87ba37da151c26f05450eae04583aa8e5301746e2472787c636ca390c0851bc91c7e29d8d46826f066409b4139833204e238dc1991bf11c661ed8e128e23021470c470b84e6369a383c5db1a451c1602781e887270e541c9406f80ae01ba035c05700d501c602b807080db015c036407380ae01ca2b2c5d70ac9159e2eb85668ac7175c2b145618bae158223fc5d908fd11ee2ec847a88ef176423b450d8b6a1432287c5b50a1d05de043817683eb016c0fa409b810a026a112c089044905e6043817886ff01741bf437d80ba0df204bc085012d0dee02e837a870701741c1438180ba0e020fcc05b03f107f602d81fc83ef016c0fb41fb80b607ea09fc059027d04ee02c813a827b016409e4099810a026204ec08501390b162dc82c4858716e416142c78b720b1a221c5b70885111e2db8446888b16dc22244418b6e1102160c5b9058117262d985c885e7176c179447d8bb211f223cc5d908f11c0e2ec8d1485ef176c17b42f58bb60bd22e6c5b30b9910fe2db843e844f022411345118b6a1442284c5b50a11142e2da850a8dff018471b46f18e221bc2374c7210e3d19d639086748d9b1c2c366463b8e1618ea352c7191c05005638c80148d471a9435146938d4a1a4a345c6a50d151b9e37486e68db31ba436c46c78dd21b1a37cc7070dfd1ad638386b48de71c1c37946d18e561be234ec69d0da11afe34e86be8dc31b84382465f8dc2197a36fc7030dbd1b3e38186ce8cb31c0c32c465d8e3619722f0c7290bc11c9639385e08e3f1c7c2f047238e4a1782304c7230bc1005630480149bd703a402b8dea9c5b016c7164d9d821201646ce4e5181ea01046cb4dcd8b7237326a9c0911aa51b9604886e49a9f02446a743b181260ec2054c08d0151147e2de851e8767024c1d943b781260eda103c063040d08e60488238846302441184233812208ca11ac091046908de04882368ba316ec2e8444d8b7e113203dc05f00f5020602f808080fb017c03e45d58b76175269bc0fd1a6d393e2ff85ee9c9b15dc2f74deb9bd601aa725c3cf082d37ee34486778e0e19da384c0eb0e110a7e13780ef06520a7a6bbcdb10d371b8434d466584f2016c0d08dfb1aee199438586969a9701146a54e378086) (ReplayFast.packedGroup 6 0xe1421247eb84f236aa212c025002e340462d84250f6a0dd2212c061180e06640318ca90a3632147ee8dfc88470fe402f842309ba2c2a211c3f900be2d2a1fcc3f90dd60e1c1c4838b102e173438687150d821b9c6c58dff0fb21264223843f09c2109421184210fd62bfc0a68e730e952bfe030805f098e2bfa307c60f070539ce0a58385033236fc32486b11ce60e0a6ffc3fb0f92362c375838506ce15726c5c389070e0e2c02f8b549923067c6c54c6b8e1a312e34282c09873077c6e64bdf9f2a1732002c013000a3b123d6c6170d4e0dea39bcecb0131146601280170a320dd2399c5790bdd1bae6b4878517be1bac39987370f5a2f962fe85d08f5b1d2c06180d3002e008c620820b041e30e40f785530f5a0abc625473780c2008400b87311fee2f9c0a7873697bf1bac3c2873301a6030c031805f002e008c59485fd0ba235a458787ad0aa60abc59b81ef163608247fb87308dd71e1439986eb17be1d2c02f8b0f00c22bf40108017029a3ff45744bdf8e961e2e030838b180e054c62d47379ffa2eda399c76d1ad21bac1fb806300be005c01187850e6e1ccc1d18be503be154c0f78bdf18663ffc26e87408f0b0ba470947338e661e2c22f87b50f092f961fb805f0746154c4014bdf83be030c06982af00c2017c5ef8b1317d631d40ab82e90e952f7e030805f041e2c5457882e9160605543a54baf80c6017c59287b398d6085464846eb9c260ba437547678412082c59b47579f1e0b0239bc7370f6a1eca375c6eb0e951cde3a087370f6a116c39e4751855e334a375cd6900c2017c01080170dd61d447fd87570ece05540ad8ffd15b11d9e3ab806100be008400b8b0d15de3fe40a88ffd175d1d5e031806102ae057c5ef8be504263fe45f4475198821d443ab8c5f18b63fe46318fe70a4e084c3b3475780c2054c7fb8c0d04263fe460847519882034c061805f16a22c3c7fc8ff716aa08441578b368dd735a4069805f002e008c0f78fff200230e43758b51161e3fdc1048e9f166d1bae031806104161d843ab87511fee138c5f386e30dd6053c34286a305860cb41598dfe9873018402f8bed1636054c61c500181863ffc00b802303de034c030805f00423fec80087b502660abc8018add02a22bc2801c20f02ba2ef27fdc7b51ff5400606980c300c2017c0108017041608243da8133055e2bd40a88ae09fff005c0108c411ffa2e92620c06300c2017c5948bf502a631027fec7b502653fe606a80c31ff12e96031806100be3ff4579815d17493ff6031805f02ae054456f47b580c23d4a3d9c7b308c6117c3da47b38fa211a43d94ffb8ec2117c3af4ff98aa6106a66bce9f19ad2f8621784549763053457b4ba99762054c0ac8ba897632ec40a78be09fef1d840da87569673082459c4ff5894a06040c647ad8f6a1cdc0da87ac8f37034c06182ae8f030c3c19f477783b6077c3bb47358f361e0408f87349fe712942f74baf80c6017c5dc8baf04262b6a7f8cf811b9d3fbe0318061063a0adc1714fed8bfa174a7f5c06300be2c8c647821518d13fa6107820b18e93f9e0318fa29fcb005c01181ee9fc70354061841a9fc3018c030831305c13f7e30e86ad07160dec003806c9fbb360409e4fdb8c1607da7ecc2391faf0adc17f4fd5894a064a7e9c1bf1fa309ec0fb4fcf808203d403d4fcd850e09441564fcb878e0ed27e4c4811ae13f1e2638d709b4f067c6d34fc588620d3c2d84fc384e607f27e0c1a3027d3aee25183ad1d753efe07a807c9bb306d46ec85cc9f7b0c7474c44eb89d63d042044fbb895613b27dcc4ab1ec13ede0c78ebf021a35c27dac49f1ec317fc7b04fb3897a109c22846f98e461be42b046d78df21b5a7d8c06100be05b2364c063040e00a406e46c5884e16c2287c6070bdd110e021807e858b0b14221859d0b42143c7c782c2858b1b1436486f30d160b127d7c4f70a113e0e2c985951f0513be25584ee9f5b0c4c7bb4fab885e11627d4c57b014e098a7d3c35306ca00ca720c01b1c811d962dc87649f4b323464d855f19493e8e27d85349f4318246ac82c09f3f0234047818a8b4713d42da85a29f3b3ccc270440b881613c27cdc6c7087d3e6604680270032023c09981909f2f12c41ea4f958e1a1a146e74f9385861a2c38b8d5e9f23142c7c7c6f30d11201e3b88547100d1d963438dcc8ea71d4c0ed81e10ec91d4e3a981dd0f1d3e3627b850a88ef0e9c23b4f8b88be3e2621084408acb08842b24f7f8126023c2508f7e9f0f126c3044f85874e159a7c1c44105863e0634586c89d4702340138019011e3a8c0c54f7f885212327bec0191ef700a40f44f79806e01aa7bbc6010bf13dd6157825e8a5714ac2d84f738e461bcc2844f718df2158a7b7c263019a03041574ec787c23b1a7b6c4fb0b613dae00c802903dd3da677185629ecf024c047848f885e131c2474f658bb61ba23bec8130ade1df27b1c8070ad6204a7b0c4bd09d93d7e20d83d49ebb024c047842f09193d6e046808f0956063a7acc0cd01820ab2778cef10c113c26784843e9eaf0a1c0e682069eab0a047a74f53884e1152123c5b90d0a1ba412382c69ea3074c0ea85b09ba302241358dd09e9f0714103401580b606fc00a4f4d8a520e027a5c279034e36f27a4c15702793d1e26a84b49e8b09fc156423184fe09340e382309e87))) (q (ReplayFast.packedGroup 6 0x1541fc472d81de3ca202ac72d0332017c082838500aa2b4c6c480f101c62d445a38ad695a7018c02f8b2904da09e459b8fd716891d8602f841d029a2c3a3afc5af05c50fe620e805f07f21d7c0a7815116811d7e1e8806100be2bdc1c78bfe87f32f641fc83bb083a017c3af8385168e2b4c01e806115ee041458481991ca62b521fcc41d023a0e1406a80c3004a005c1fc475f8ebe03841e8838f070a03540618761082e0f3c5cc47618ebe03a4575475f87a20e441c580630ec21d7c64e8ced1bfa108c63f475f883a00e43b0806b070a2ecc3ef84230ebd1f7e5e28bd101aa034c0618e9f082e106c1e5850e8ec3185c31f841d07a20e3c030805518a604dc5ff475d834a36fa31dc025002e0ff61e18d2b1e0e0dc21fcc4151df60dc21e8c7df083a018c1fc8c4f187e2be462483fd177e096c1e88257186e082c0618a71070a03547f1875d095610543b083fb18b10f465df825b14e20f447f143fd80c22f8c0828063187e04741fe8039070a009400b8b8101c218ec3138097013208ec1dd8aed186e37f430c8639024610e41b8463b970203840308be3020a018c61f811d07fa00e41c2861b0c7601ac6fe8123042630dc21c878b18b92be620e83f90fbe01845f18105023a0ff40318c3f0e12185c31f8eb318ae186432e86390c4a03ac01c8385024610e457c8c59004a005c1b883bb079e02645c04af980c630fc10780eb070a009400b8023072e31743c5837106ea30dc1dd8507037e02640f18b81047608f41e88c451a9e06321fcc7df00c22be466b83f9033230141ca8c0687f31f7c20e815900c601841fc8ca7180a33340828c7687f31f7c20e815901d200e41c2806300c20e5c1fc81b90cae186c31d806b16962fe43848bf31b0a32aa5fcc061199e2fe46c2c78b020a10e409143f989a60fe266bc41d0fbe36141ca8cd700c2301a6c2caf90fbe10740308c0519af04143cd83271b0931de72b8708975f189404b4af9870a03540618af908352d2e66b8baf1693082c63b4af995f20e145a3c0d50186392a57cc41d023a3afa576c0171cd51f7e02f841d167a1f7c5a543f989b20fe256ac0e301311f7e7fb843900be116c0308af902a204143ef805f15aa2c2c0718e7a8fbf0e14012801706e212c4576806300be2c940308af914763c2c1e78b471692022c1ec8fe3166609b407987df1e513fde02f806115f2054408e816d0e7a31462578ef88fbf066458547d18fa2119c3ef44a7804a005c2538c509cf7017c0308af90332015473d4feb80c614d204dc24301351c4e38985cc9fc71e6c7eec3370bdd3f5e198879a9f631a2c1634f958b5e116220ec41d1f1312cc7a04d6b8b9235ac1614ea181d6083c13686a51e52185c001806a97b32f64750838f1d970e2c6754ea199c639ce1ca8ce09cc3017c6c5871f1cc20e1c5a94d8b871e362a730c05f0e3e2d526c5c38b07223432311c2730c452f1606a80c3178933f61058ea099af0a541078bae97ab181c069838b071e1464274879b19a5146666b8d0a889701842748e6118bd107620e851917aa0e142ff84f1004a005c2258c5189520dc25ecc05f167a2d041c38b3e97ab0e1406a80c3082e10747a08385079a2f442734bcf82aa06640de4bc5879a105a5dfc0d301860ab25d5c1811fad2bfe24a8f8895db009400b83750aee0dc2575cc510716313a573caed190d107620e87f895cb1654161439987320e541cb8d00873333f41cc8cfe8a33146402f8ae515ce2bfc5e74ae7870a2bac5d5451995ce0e441c78bdb15ce10741c285191fc60e2c5e28423177d2f160318bc515db082c3b04519870a2b9c1c7838b0a312bae06a80c31c963afa28ccbd91df62f545e88025002e1462573c05f15d62bb4375860315d217441c38e7315cd2bb620e805f15d63ec402f8d8b070e0e345738aed1ce61d0423687fe9ce7017c5158385004a005c77d851989d214646ffcd2706e1362e02f8ae899531ab46dd86451b7a32160048dbe883b134c20e475189ee15ac285441d883a0e1406a80c308361d4259cc4fb0a3d2cae2d584548ee72ce4595475187f21bac02f8d8b16a11076642853b083a0fe41c2802319520e3c3b985cd0e2a1b9c2718dff0ea10cae074806300c230346568c8702a6066401d8deb1ce60cac762c2790cd11d4606a80d30186018c030841b181a32b46438153033200ec1058deb064e1d44739c063195a0184730c71b18191dce654838f190a10741fc83850dd6035406180630046106c6568dff190e082c3b94dff8a363b32654c6eb1b160fe41c28ca89b17119c22d87b50fbd32a606a80c31b1532161fc838501aa030c6428ca90732362e20d8cfc99530e1406a80c3083633fa642c38f07220fe41c280d50186106c686441d87f20e1406a80c3083a32141c8841b17ad32161fc838501aa030c642441d87f20e1406a80c3083a321620d8bce89bf12b477c441d87f20e141c78fe309be1074375855c883b018c5e2853b0dd60d9c28d8bbf04161dcc3ae85cd0936107226fc38f070a3f8c0318bc50f162efc10584de97a3009400b85bf0b7a0dd25d9cbb307320e3c6724bb399c60e446774bab870a3f8a3c5c025002e39823afcfe91fd5137e26f875e8847146c7f243f988460e543c583f895ff0e545e8442582a62eaa1fec06117c6053c5d943f988460e5c1ca83f907fa) (q (ReplayFast.packedGroup 6 0xc7417f4fff856e0c7417e4f778bb23dda7fec6e91ff71a7c1974d4183c235024e8c243058d23ee4e8857511f53fe61a383b69f2717f42fa4a1d943a15cc47d4d079a0e163c2cd8f9298973474386859f18953fde2ca87569fbf15c439249bf8936124c4df4f119f1e3c424dec49b092626f243cc1e103be21e24e1c9c3092e124c4e549c393f6126c4e14fdb8a0616c27ebc1e103be21fa499c91f092e24ca7e8c6e505f93efe2d58fbe9f930c0c17f82890465341e2d98d069f8716cc76a49c5938a125c4fa4fbf840614e276ec5b31db93ede15b86c49dc701441b94d079dc618242ca8d06914b076c4524f359e6a2f527d8c1dd11053e467c882c686330adc18c82fc9f5f0a6c6944fa18b760adc2d84f438ad63d0c7d74f9b9f361bd243bc1e103be21da69fcd3f1f5d110608f84409e9b1a2c7a64f8b892a12644fb4f8988b610fa7c1c05306e93e062b787249eef10847844f4d8b2a0b027a5c495093224ca4ddc495093a12644dd4f47823e321a778c45d1de13d062d285309e7f16e47d04dcb89ea17046e5493b88ba24ea779c51f06d63bca79acf8f058d108e0da84229e1316dc7844f338a8a2fca78ecfb10bc122de2b7856d116d3c3e15b830d05fd3bfe22e8c879f06321a774c31d0bf131fe63f84449dc716e476a4edf856e3c9276cc04707453b4e2b586e89d93175c27b856b1d6734fc28546f98bae13dc2b586f89d07151448b484f909e26842368864909f119c235884e9cf700bc1dc4e6b8dfa1bc47d74e618b6616d44a34e578bfa17e2729c27f0471392e016802f0472036c1dc4dd381ae03646e9401f805e007c099440d881a0372715c5bb0c0617ba2e5c11f0b9537fe0a284569bb30d3c1dc4cb1863a17ea5aac6010be916361f8828b1ba5162e5aa858b0b1a159c23ec6d708f92d5638e8cb10da62d526e9c23900620ee26e3c433006536ae22e84611349357e2d58450990f357c38686850d82321a6c5c5a1088131ae63585cc9b130c3c7bb4ae58dd218243868d5915ca17221ccc4330b610e4e1cc83929b0b3c741974d4f803e07ba68ac02301a608e2687c5bb1e1d342e34582c29a0f35641614cd78b6616dc4984ccd80b236aa658c5d71dfd26a622d845d135132ae38685c6888f111c7c082c698b316d462c4ca7839a0a1c11c4c898ad627a262cc5d70ad63162643c44118ff16841614c778bb63b7a62cc4f71dfd315e6e985cc901f203c2b58802920f176c2eb890698a725142b5894a989f12ac7db4c4988d63762622c3e11d9130fe0718e828f1703b43c54c3781da3f7a606c42f1de9301e02d8f4a980b03a47154bff87ba3d1a393c1a50e4d2fe60768d14813700fc04d4bf5892a3e2a5f9c56b1f5d1b162df86c497c70f9c7a64bd9807a025a111c27504451cae078872a854703bc15143ab87c20eaa394c2770e511c8601b87208e83014c3a04bd58ad63cfa5e8c4a51dd104de02c81368e2303843884b478c022d1a3d9c1ad0f652f163018d34977f01047df4bb38bfa17da5d0c49309361efa5ccc0db07652e062948ae696ab167423e4b4f810e022476c476f90221dbc3ca4b4b87e60a2c06e476f8b722d2c2eb85690ef61c8c04280890cee092c0ed876e9697175c2b48579100a3b8c7694b49856e0b6a5a3c3130bed2d16016801b03dd18b63168001001a3af257dc00503f12be62d782de95ef01146e34aed87e22bae145858895cf00147ed4ad783863f0a56ac42f098e1142569c4c71dcd27362ff85f88fff33a4678855f19791f7e3ef8a1d0ae227423efc56d0ad6273238fc4fb0a610e661cc871e8fa303ec157439387322d4c1c98b548733362c1cc4709806e1c223d9c1191f911e2e1ca84dd08051d860df827903e91d06126851b038e07b239ec42909111cc62d88e370e5b140c01946e5839a1b92384c0e11e6a01aa375c119090a35c231dc7b3041e2d2228cc601067913a6140820689c7197433144df808e0e7c03d441d8ae214221e8c5291fa100560308063002a0f4420e84df071e2fd41c2805f071630343ef8bfb041e04740b68be702b21cc226fc06100be04741c28afd070e2bec5e284df1e82018402f8a2d09cd129e258819288971254210843e80ab1254210805488473ccc272432b83321cb202ac6c1087d00561c2832b07a201541c5838f002a129c0318cad1f12342c27883d107160e3c2258bd4802b0cac20e8055029e04147c484bd070a2f4420e811d0c762d1c5e284a70a1e0f441c8838b083a00e41c780d300c6343c6588ba11a0e146404283450e12185c00a842319110cae7c4832b00aa10740a7811d00c2017c375873c87f33e24375432b870a0354061841b00aa0f441c8838b071e0e140308e6108ae12cc3da878b07f2173438a87170dce1a8c19543f980c632b43c58ae68657018c6568c8704160cac2714055883a047402a83f909bf0e14012801709be1ed41b843f980aa0fe420e8151070a129c27487410e9b180c278474180be0474030873d82da1d32274c05500be10740a8811d00c2118477d816d0e790fe620e83f900a9137e030845709be12cc37587d108b611843ff43f982a204741c2806100be05b422b84b307f213a477d8025002e2f445e28dfe87f31d0437584670e99015620e83d1023a0e1402f805507b60f845a8863b169d01563b0805f083a0474030816d161e) (ReplayFast.packedGroup 6 0x40747ff8fd102e60b4c10f8ed50b9a16442c985c10a76158c381857f0a6e27f20b1c16317a242020b1c8dd13ce15bc2eb897d0faa1f4c2d98f810c121ba432586e70e1e1a7c5e889d9200240747ff8173026a087c2c583a70752404442c8ffd036a11ac2118d65053a0a5c27081630b9a069c1cb8e0e905b1b0c42a9025143d1b0e4248bd10d8641442da882d11e222e4473856b092a1c9430486c71ab231fc08f9011105d20b62b986c3109220b45e890510b6a216c49e8f8b03c23b84232901110cd216e81f857317a9212636189e2905b2f443619051204a27944fd903b207a0c748128a1711ea13dc2b585b520023ffc0b9821f0e073e0438e86d90da211e47d885628d872f4442a870311c21b0c22e8499117e321c08f882d143a211a416d0111059211e22e84991eed1b0e38188e108ba12642da8573063a08cc36188eb17a240047ff8173043e216c4a546c38ae6117424c8bd10b6a260c423890f0c121b0c42f90111091211e2b9890b2022211c08f8d0691fb16b429848eb83c23b82470c70309322f442da9025140e238446088fd11d615ac30486c310be404441a48e1a04a2f445038703093216d42b988e10c121b0c4a6885f202221d2470d02517a2282242dc57308ba12642da85d71f021c7436c86d1210e15fc2fd84b31f3a417c0da901110c51c4e37987128e072f443818f8c8467362418786010bee356c0be8f1b056e404480e90671aa6113c11985b1003a17ac0998d7b03251c0e18e88e32096276c47085b5202240047ff8173043e1c7436887030afe421c496885b03c211ac77047038b6a1c9436c85fb09661c0c4ee4e6b9cd6421a381c7030b263b54846c46b10b9346e68d85cc9f6312cc2bf85fa9f1b40944f94e5f843e15fc2b148e18ae615ac4704d1b9a363e32376ce5f0dd92f562da87230de62f540f08fb09fa30adc7e88b489143226c24b88a0814b0294253508b8a761742844c499125d3ff64948859036a3ff26c5c45f023e182469e86c31b15287650e856f0ad623da843c4f70ac542161748d349a7f175c69f50258b764092841c4992095420624c849313b1207e0ee881ea0ff116c22547578eae3e3283ec5d90bae27fa7b8c72309ee3dc283dc5d90bae281283cc5fd176641de1f985f8a0eb00740168132a0e7133c22b440d880a1032838c53b17c93b262da8ec8a0df06340c78049809204ca836c05303d141ae2a98be49f03175c7c050698afe12cc7c9506785163a2a832c0150f71418e1f783b4a0c31b4c23c485590aa16f4812505d85d21752825c49313b940962fe82b7063a40747ff8ee91766354c82749c99392278a80bc2030a69400e24d849912353d7e2f283409ab70c3c6ad49c9893a272242ac85503020adc7e4842f202d2fd621785b093af0fbc1d949b1893626da42ac855126e21544a68f5f10aa24fc8129061125d21ce2bf85f490bf047c5fa48559ebe217c5048a0711b216e481289210e4a1b644d8842113ae21cc801845f200205cc68b901110a9400e8128921140e16e446c87250db2400c82e4873942e117c4399011828a40724ebc9b1204a248446c8f76936340944f9485f9ebe26c4812892110be275c22e90110b7240944908a050bae412a4ebd02513b9217e81289d7203a051442f89bb88ca3d1a4d8cf5f136226ec830d025124223ec22e8f76a08f0b9477b49bb942a411c21085d90b72409449087250db227248018d16936712cc2fc49b19362409445e85d9124240047ff8173043e26cc4f749b58966115a4d8d025136d24864dd89b091a3119c4ce48bd917a15d42b688e0917b26d42b788d0916f22dc49088bca0bf1084381505d939640ec4fd8d17142d416e0a282e2a0b300740188370a0af163c82450558d821ba4829c599087d41462ec85d713ed413e22785b093670e9c2c549b19366126c24989b0936726cc24b89d6a09b0154808504b9daa41262c98f089edb16f47b649939326126c4cc4ee19dc21a2c160859b0b2a3b52823d0470ada15bc46a5047938e15d44784bd1898e2f427afc35d1ebd40e622e846108ca2132804c9ef0ade238a7afd0090c0215dc2588f5f06d60d5c81c49db8bb2175c4ed5039a03a40e40a282eaa08b229c2a589a4a087112c49b504187e614e215ec2bd05f940fe24a89f8a07b126424a89faa07727ec21089e4a017032c8054f5f811a024c06080cf1ebd40e618e8b4900c61b9415f82fc845f008c0eb822f01b940de24989dea06b023c0148fc8a06716cc3745031876a40be1f783f11f2524d62ec85d7126935ee17e833f04fe35ea816c8850a96245a815c5431291315e2d98c56924315d4490491d8936124c48e502985fe0c0404882bea04f023c0488300a04b0db41ac8d631d46109c80b87b520470afc019817d1f910afe15e82bf00650646047808d0321408627f81d69ab70c040488d5a9a7b16e469e4a078bb2175c50349838bb2175c4c14ee18e2e3b826adc601061e356c180901f851617da80ec2b7063a3f44171501b8e3a1b4c68b5019868e0eca80bc5bd057a13fc2d85015823a341a47dc8fb0ada15bc46b5013940a15bc47449d3944a15bc47f48d993a615b42b788d893a723f42ba89d2a02323ec2b689c0a01f076c160500d8ade23ca805c0d70366356a804c5bd200f15dc6935005839607a27fec5b91ff9400e0b99001856e)))) (q (q (ReplayFast.packedGroup 6 0x31be6378215192942ee02b80eb04d602fa6bcc32904de35e2499c5ed031d010602089329e1b012c78646ed892a108427b841d074e1bb285cc0511df542de2f5818ca16b09e40fd4c258112021c6124b8187ce2e02859c0e100dd42c60cd80f10c6d41de83b858894370a2c11c48878a7a42c4459487f915a221c0f0887e928f076c0ee89468a7b286c455853d115d286e2a18547143542c650f853f144542962a48a1e97f700ec8524bed843601ca33fc03b00d906ee0dd86590cfd2bd657a815f02a62fea57ad0b115e92bc6578815f17d942c60aa8b3695e32c6c0aa8af0a15f073c10350ad806e025a855c1cb1d9942a61f784830769429e0e6852d040d429610a806aa1470d141f0837ca14300dc036501987d240625d3ce271e351d0e5d3874315c139e6044808716f538f669784f09a8f03c473c4043808604ca625c00d0026351a1ffc38707fd275e1a389d68913127c25c84888753312c2c883a89897312c2e441f180a638f40f848db8a0214d21a7c5ab091212341a789d6905f0fbc1d8482b91b620bc22e882a91b711ac23288da886710cc22a433985ca0ce284fc05315d1180e30185d0941b131c5064f718b6a3dc284ec5290a4a339284dc8b10ada227284cc22b02c5382e02b8e0a8e9f0244046825f0e9d425e01c810701d205e480d806ca12b024414380dca1270f841a2837aa123041c0cb8178a11f135c0ce8c04a10f069409f4ba782b2054c5d34fe185ca3f8239ec4a10e792fb60a98bec93670c144d9508181d601ba836c4991dfd0c1e13c830693a30f9c0df89d0a0cf0ad417a4dc181d206dc6e0806ca0a301845f04ffb85c616bc22a4c3787b630da2b0c56b0ac13b962578ee49d7b15ac843409b81ca026a5ecc0e317b139862fe905092c7127c4b148e1894a23825d8c579176136e62dc8e609b5f180c8424d8384fa360a3f5c05b0fd532a602c8ca89b0b36e40fd49d18a5236bc1e8413982a630dc1c58645027200440018ebc848b09144e842479b0a373a122c5dd048a091c7fd49d18dd2182434f8d5913a20cba830c2a7054a037282fc4970c1141462fa82910bf101ee021807aa09b161c2fb43ad80a20dc218bc3ad090d0c5618b831501b9412e2a588b0a07f28942b689d4a077099c13282a5047140d6023807ea0530134028818a9c47023c7115025828e2caa811c14708a9407e0a382dea03b35ec1cc411b857e00cc092817d0866046a499c0f50151247648e89328f6f147c27e83708e8705640a68af48e731d0c233846b0e711d0e3a1846d0f6d406e3278618975312945d449958e1a413445e49939326126424e8994a02310a42168d709dcf12bc0c8812d1d452ec627f81e50a3d2ea67ae890b00652c26019817d20512b8e27e8e2e849308841244963896e3b9a4aacba916122ec4571495392a6258c24b895492a7124c24d8952a017087c1794ffd811e02441814ff79ae2063a574c09315d13fa616d905b05d53f466bd8bf491c305fc47042a981b603241544fc9838e08da712c1c920d92f9e0a28170976f06ac6b84afd805a3892574c3470065109657e8bb7084a2ba241fc45d107d2bf60a78afd02b22f9a0a7c14d029e2c3a7d8c289047108962af8224869b0d341d84f9d968233241078c9e99af16e466b4f91851a081a485c4a5086e05fc4858f8d93ae1232485c4a5121612241d9817f1a853e2e6bd85b09f0306d4336497d92fa2c547f48c689eef076c6e64ed58366115a75dccc9190208f465d4ea9859a1152750c389072e2cf26bdc2b91af539560268e549cbb358c1754e0f828205b2506c42f121525f6506897c9af70aec0194d5b87d610523acc0150eb1266614782069097356c425846b1331356e232845d1099354602d8ea09a9b12bc214848d030a3c1a63bcc9f1902082c5a04bd5828a05b2506c21504122c8a4fecb431996083c65149fb9f4e0456219811493eb12bc2158033025211324ecc0a71f2d27260a282e0938f16bc16d49b18b7231da4becc8f1fd22cc2316c05d0c59250e0288132927b12ac715410f821e3972465c8cb191e084c598492d835a063a485c4a5090d23d64e48499136104562d8811508a923c604f818e91d7037404f8c4e91c310dc24448dd82921162465c21104362c8a45dc92307f6245a435c4350765219e0f08f90845f0adc117482990ce1184232882890cf232c236882a8da3108424a86d090bf0e8c76c8d9690b714f44a4470984861c222b0c4f70ac115162a28547112d215624a8f769093277424b89b6905b151c44947d38bfe3aa2396cfbd02c51c0e25e8ee88daf05ec80546d1a0c21c72361c6030aa10c86190817b05fd0c7e18f901f05f9101e207840701b9172e257844c82c70adc0b1447b8ac21b5c23d4563892e271a211c5d7092e406a1d4cff70a150a76280872c852f117449741d58e26142a0b1c1631fde1b142df90351ffe31440ea81311c6e408a119c31d1fa108be81a818105fe0c0c7e481d50dca35342528d5106363aec11741638d8621540b188ed105a278449c8a0d0ade175c2d98bd113ea1254210831d20023ffc8088173043e219438185910b95058e119882d0d8621540b1849908ba0a5c45d8c87023e40444184297905a2154361816308ba12645e882971286321c08f901110d50a5e83e845d093216cc2b786e90e3a1c34368831d2002) (q (ReplayFast.packedGroup 6 0x10f40654e0396d60f9488d8f2e9b4706bc76a4d8395a206540e28b5f007644746c18b69035e06ac5ae8b591e5a03a47014d8396ba07345b18275060a2b440e2911d01122d7c01d8057032a03a46d1911f1b062dcc5ba81b101962d6288fc3e516d544765af82191b062dd288dc19501ae081c290852d16d62dd409e838d2233192435883809e5f2d640d4818a9b672dc40af8b5c9b63032c5ba8ad101d22da46c18b7706362daa6c1c0d901ae14b42c4431b832a09f41f38ca9199a02240068b63070614847ab40cb95a203a45b480d10196291418d8b771b0636c410c8b5f16ce07147aa82cb0a4214bc5b585b1072244645b981ad16b636cc32486450d621874793806d086e001c38c837d16de0f847974db195a203a40ca8db116be00ec87e806a9b632b440748b6916d60e4488c807316e6185c0d6863f1b662d6a6c1cad116d206545b2826f1aed0c6e5688b69032a0c6c6c18d7716c9361e5fd8b5e9b072b440748d8716b606b45b98b691b0608645af911916d5360e5b480e9032a36c434d8d829aef03a4194821b1aee0c2288cc0e9032a031406b839107ca18b4137827516ca2d8c88bc24d0559361e18d8ad116d60f9c0848087032a361a18dcad1015e09dc13e827116c62da45b281af03562d745ac8b5b02a60c6c5af803b0432386218dc31b0461445624791112227437c5b4511184de09f45b28b7701fe0fb47104afb8722084c2938afa9c1b1484706510f87de2dca886c1a31b7901e607d80471b2e01e40b7510b81e2319c884cef10d7e1922721c0fb1c85441e7aa90f116bd44161a2837ca20734bc5b7510186521a9432982d31b6e2d6287fc1990336433a87dc0ff21f62dba6bfcd7f00dd43f66c08df4a1f70f6c5b54d3187ba34c287cd0df16c143de3568645027943d602f80fb01b943ce0cd826f0d4936f604482751b7907ee6bf81fa9c5309b41398b651c522d8a878c20b16ce0b4c5b04f279c6e3c9a877c063148a2fec0358b5f006a071471b8032a14f09a4135826d04e22d8c5b090a716ed0a865b2821501e609c47ab82a1047a2d8a876c1cd038a0994875c5ed032543a61988b6681030e8404040ed81da01ba873c0f3080537461c38b708e03436c5b080f30e0236ec37083e700ba43842908f571e9e2d8c1468dd116d2068c872cb5921c70b4c5b350e187160f9c1c050df859e2d9a86ec2110412083c5ba8b5f15a2436c69b8b6ea1b714a41f380f316e22d74778838721b3433435d50d781e609ec10790d587162e0280cc3c32031434e1688b66a1a32d6479d8668a19f2da416c8b589c2f09c4291838907b60e0470b86aea19b36ec1c050c595a2430e1c78b7083770a7c194819b037540e612b8e5492cb027c0c948578bae2592425c84b207211b4233885691bf23bc22e88de9747055c0ae815f174536de0748db6a16335ec16e49658bb2176c4b2501d8dfe296652c8ab09de716f471d4ef187b613741c384029c0f022480e4c67833204f2590c05306ed292e2dd82eb14952c5602685bd0b7e0d1c8614a578b760bac52b4b1381da0e542018e0700d929661e08a569153077c454462b87822962200c62b08012c467ab8f5504c927f617582dc919716ec1758a3691233ca4654888180220dea106c20d1906328c1058b42841b2204109820d16292206634821916451ff646589fc8fc708341098b1e8ee71dcc3fe8c670fc61dcc3fe8c67162501ee07e807a900f220443b88908ffb1dcc10b8219041a2c823f1c21116211f7607d877d808e01f2211c56d0845123e8588807091e176485885b3218a3bcc3be87e3092e1f742108f9f1eb6047477887fc8fc71f341ae87e29de7433406680c1055e3bca866cea321970b94864c3130a3143161b087e38f761f8c858448f8126023c24787eea16f176c2eb87a68fc7152c3b847c58956393a3d0c5d90bb61e823e0c7e30f8a124c3e047e3892e126c3f150b1903614ec2e885e71c45407613a8f289e870c4c74c46f98b6a1be2693c57b1a4d319e109821b0432319a779c08d012215e41314e878122023c7434edb9b760df2685c6b1216127de2bb8ef28def2fcc7a186f70b2a342a4dfc5df1273151c80e4563937e158c4fb48ed898e17d242dca4110b62b2a388cde30e21216e1c58ac08877216c4a243c1878210ea45cc105027507e60df820b03f122961ed8380878305141e04883910624e40ee88b890f321e445288ec90cb167c16048598b7a16ec2ab46cb8b7a16ec2ae44798d4e1b2a21dc5a708a90f061e0815d02b6047421d443d808e365a21dc5eb0326394451743c1878216ec43a43c18b7e0f0442e440ba0c20cfa1e0c46110a2117443490c9096e12cc21e843b10b204742f585e3081613c40c990b710c6214c1fb809502e615c41e08edb08f121662de85bf10b211748628864a193169c22850c79c62424a781c5731e0543162f58f608993132446e50c3878e0dda39bc0e721260ef439b4d3f89ea3dca508c4bf09d927ae2b58d3e935327ac4d48a1093c311844f049a1934226a44cd49e188ce2782860c45d08ca21a268fc5bd0b76221a23ec47b074e347c2ce847c88f715b41d3849708f53aae2df8eaa9e0707841d44cab9e0632aa85fc22d060542f60288ef8a03b077c1d44c958af2147a637d01d00652c7626885f88ee731bc3b98b1c98df31bc107820b18f5) (ReplayFast.packedGroup 6 0xbbe13a821f011243fc074806300ae3cb414a82ef042a2d9c5af9101038a014c5748fbe85df3d2487f8b6500e23cb486f8b6906520bbc5b382d305962d648778da31bf10bbe5b48b63011e2d6c18082ef0ea93d260a990e49b932d7407f8c8596de20865b3875b85a60b3c5ac8dc916d11d6601d888116b91b7e5ac81a321a107ee1f38b7104e201c41c781fb16c602241848b6121ba2e02184cb71071e0b3c5b482d316b23cec0d1889083f709c403881fb1eae43745b041fb871e2e0436f40cb8eb62dc4290875901fa2b448788b6516ce0c245b0820f04da2d74038815f019607ec039475b8eb203f456890f116ca2dd45b3830916c2083c5ae875b16e2057c1cd855b05d220823adc0cb16e10c26169830916b11d665b88b7521e22d946428d2f15a22d74038815f019601cc30e8659073601c41f6805b08361d6c3ac84d301ba0a445b4819b1e9132161f6805b21fa2d841078c8515a143f6147852d0d9143de80c8b6ca1e32dd41f68a4501fe0a141cd84171b062d9c07f8e9f1fba15ec1564d83882e12a420d40ad85b23a7c6c18b6880cb3cec5ac806517c62dac1c880b1015a43dc648838100c6149c5b04be395a201c45b28285050209fc5bb8b6116c6149410986230cd61ac45b5839117c5324602d80df00ce2dbc247807116ca32445bb80dd16d60fa47f1834516d9421e35390929fc70e447904f49865206f2797c0ff19210f165ae8ad102a63d247978b6516d60f845b680b1017a018c5b08b6701a6030c1eb8a4519fa2d7c15682591fc6139c1e284189e933f6402d8f49050a38e27ecc0931f7d3cbe0318f2e9e932d745688b651e920f5c02d80dd0e360c245b04fbf96da0f845b54f49851e3cbe38d8b609d9f14a486e8c4b9d9e312c1c14f2d828e10ca76ace1116d938a60b48d969a8b016c108821316ca43d4568413f827e351484947278e4e2d62706c52f0b61380e13d8b7700b60fb47144dfd89aa0f745894deb8aae221c5ba4d8785723efc7ed4d7787ce2daa34bc28501ba0abc1f98fac86132d740cc80df01822d94147805b00ca054c0808b67059e2da488883291aee0c245ba86970a5a186c7a78d869b47054c0cc80031bd501e60d1861b00b2019c6de8b630c2e1a9c09a800900221a9413c826f16c22d9403c8ad11b463d5a6e4c1a302a636c487e806706370c6c0364db18346001c001803b1b7e2d7c3248f550d62368e290871916d535465b4819b16b918d613f86349953083c8404c91850a3722642c20904222d7c69b8b7498cf0b4c79d488181d2057c03646318c6218de0ce8b5c8c630e2c03383e700ba09dc04480bf0d4a18dc32286170d62319c318852916c23d545af803b00de441c5ac8881210d18c6044827707ce0174033863098cf017403386370d623832370c5210701160e14082ad055e0f6c1f78b1116da384435786e118ce2d8c13b855f0b05319e1f78b6d1c221ac4310838b00ce09340e6825116be40ec01d830d00de2da4878827d16b2068c5fc422584ee0892588c52118ce2d8414082af055a2c442bc855705ce2d9a633c5210a522ddc1f98bff850a16223aec27900c22d640d1879b16ba0c9c0a983090d2e1a643218c85017d1b7e7ab8b608d3732a41bd431b872a2dc20d7c6bf0e55019e0788b5c80b72dac18d8b6f07b61a6c5ac81a916b6021c0ca806716c2016c5ae80f1035e2da413c80bf0dbe06c45b98bff16e11a6e5b88b5d06362dbc07891090c8f055463346418a4e2daa18dce0316d619045b481ab16b6021c5ae80e903662dcc0d78b591e5a0c6c0338b61032a035c1f2875d1aa232443228b6504e618745b18dfd0c6a2d7a320c06716c2065406b82790c822d640d481b116b62dcc5ae808701d236cc34d8b651b62191c3298da28c8f019c5b0805b032a191a6d8c3271d3d1a6e6d9864116b22d7407481b116e60654194869b1b4706f426b8b708d3719045ac8b5d01d206a45ad808703622dcc0338b6104f2016c0ca86530c8f447c35246419b66065409e806716c209e40ca80d70c8e1a6c6be8641041e2d9474f8d83864e0c22320c06716c2065406b8ec50ec238b40758b5f16c62d9431ac24d1d5d0c6e0d78f3a82ef3d4411c41438786105a038c0ef16b9019e871806716d6050c5ae807116ee2d6403c8b6501de0c6c889406796b2019c0ca8ad11b662d740748b711e92191430e807301970e3c5b5407180ce032c038814396b218d45ae40cb818a00740a180cb1b2d050e5ae8ad116b2054c6c140cb82de052c5ac8b5d18ce19043278457059e035c0d68f2d019607347ec40cb835a2d6c5b4817716c5019e87280cb15a236cc03340cb818a050c065463582aa2dc20a1c0c51a65032e09a8b5d16ea01e45b2821716be01146cb814b16e234bc5b5910b16dd019e06b8ad100ce3d3c5af90f116b22d9c167814280cf032c5ba8ad100ae0654290852d16ee2dac1f3806716b206bc0d48b6916b62d7413e808701d218d2033c0cb16ea14b45bb8b6b07ce019c56841439b622d72033cb6b16ee14840ca813d0c921ac41c0838300ce00340088f2904fa444a065cb6705a60b3c5ac80cb16b901c606b82070a5a2dd45b58521032a2dc41c68da302862d6409e86490c8a1ac430e837f0702001c1ed807116de380e6978ad09b47035c103852d16ea2dc40628da31c062dcc0d88b5916ba))) (q (q (ReplayFast.packedGroup 6 0x2b4470886a90cc2070c1398bf91c6a2ddc6a88225050637c2033cb6b16de0f6c0de8ad10716019c002821100ae09ac1518b63055e0a0c5b48d51219a36f2151c05b0f36389a135c00500b6024c7108b6116d60f6c0338211037a2b4402b826b16ee0a1406e802305462d8c11c830f0eba2da2151c3db037a2b44033805716ce0cc45b48d511b7a370c56b426b87b606f4568806700ae09ec177820b16be2d9c1988b5d16d2066c7a48b631b7a370c394400596d6036c00282af1c360f5c1088065037a2b441358b6116ba03a41c18b6f07122ddc1f983f105462dcc5b68dbb0116301c1e5d0e916d10e260de8ad104f60bbc1058b5f16ce09341988b631aa218c45fc8dd0870706f45688b5d01d20f5c06d80d5019e015c02d80cb1c720fa47018b7716e62db40ce808b1b690bbe0de8ad100ce4352151c1bd15a2032c1f88ed516dd09ae0328b7504b22dbc1cd83cb0956104a12cc1bd15a220845ae400581b6001415680db037a2b4413582af04a209645b18b5f04162d845b3833116ba0bbc5b4426b81b60abc056ca45054500161088b6b037a2b4452280ad16de00147478e3507e22db470886b10c4203b401d8b5f04b20a8a002c3d716d606f45688211015a2dbc033838b0c16001406d8a4516ee0f445b0826b16da0fbc5b9863116c63f3415782a39fba2d9a135c3d716d608440de8ad1015a2dbc1c58067000a182c5bb83d116c201945ba83a50b060fd2056c06504220f5c06d80d5019e2dd40de8ad100b6032c74f8e3907d22ddc1568b7316da02b401d8b5f0736146c12c8d0f0ab902b611d8e9f015a2d841358b5f0c6a2d8c2af870a84d73f4c271826a815b0d140de8ad107061ab43228699034e02b45ac8df516b902b60d380ad05b209f45b4426b868a08ec7e981bf13a2198c0f183850cc2141c2ae82251a1e09445b140ed871603b2108c21116c20a8c71a826a854708445b082a31d1e09aa151cb6b0a6e01941088b61054614845ba8b110c820e246f546798076197e863806e8c832dbc1c2823b00ca2dd40de8ad10a0e0c0428d8b5e8a6f01942908b750ab62dac5888389a1d2395a180c20b037e00ec07681e30cbe187a151c0cb04d72ddc2948b6a842314841408f551eae08445b78e9f055a09942bc8d691bd50846290806516ea3d5c5b1805b04222ddc5b581bd15a218c45888b7284230a0436480cf00c61a5a032c1bd15a2123c032852104d608445b083011eaa19e45af803b16d6148c1c88b7700de0fc430b908716d90846320806483f307e401d8d7e80cb2d9c108806501a637b2032c1bd15a2018c5b0821300c201945b482790dbd084624781bd15a23cb45228211042608645b08b5f16ce07141658f268423084429d82a30a6e0a8c108848f0a76016c71083d716d623f41c48b6f07d20fac88a8b6d16e606f4568808b0722069c30680e916b90e262478f2d148a019c1c48b5f0cfb071479342a3891e06f456882a316c20c047aa8b5f0cf20e245b54679837a2b448718064871306f4568839100760f5c76142a384222ddc24781bd15a2016c13d82a301ba2f8c5b583e705510a8e13d81bd15a2036c1eb82a316d60aa61c88ae6854706f45688d8519210846247805b050a084406e426b837a2b44109821916c23d545af421180b6123c7978b6f037a2b441f88b6d16d6384435886210d5e35f41f98b7307ae0e5c033821116c209ac8718f3b00d909ae0de8ad11e5a2914001803b16be071479382d70e4d08460de8afb15a106f60de852104d608441548b648423440c13581bd0a422dac7408b770d362dd4247805f00b60f6c1c48211051e03741f88d9316da1aec1a28eda84d706f434d8b7501f62d9407e8b6f16d60e241ed85211b46436487341bd96d61a6c5ba848f04d62d840de80c7019203ec07e8d4516ca2dbc6d18890837b2dac34d8b7504d62d842938e8116ee123c5ae805f00b608440de8b6484232d847408b770d362dd4247805f00b6084406e83ed0eb62dba108c69b16ea08445b585271d022ddc5ae828b05222d8c5b482a30c450aa65b58e8116ee1a6c5ba848f16ba017c02d81bd9e5e0a146fc82af16de03745b6832700ce0f6c1c483f3068a2dcc1be819d09b21ab432c81bd029610f2135ce8116ee1a6c5ba848f16ba017c02d828f1eae26647a790ff16c600745af867901ba365c03e814b070a43b45ae8e8116ee0fb45b783f316e6136403383d701122dac02e84031a621af4135865916ca06f419382a88cf302245b5805d0d362dd406f80fb01fa2d945b7826b047a085c1ed86788547370c33e82a29d031a6c5ba8e810a462daa740ce8122053d2613f91169d032dc45b5869b16ea0e2403383e716ba43647784dd1a21e2db2448c26d07b60e2429390e70d7636ec6e18e808d372dac75b8b65214e34bc5b7806716ba37445ac8b71001b0f6c0cc8155070e1a6c00688908d3705541c3869a9bf30fc414290f49ba3011c1cf8b6702d201fa6d1cb5d09ba2dc234dc1990d35364e5ae83db07e62dcc6e884d921cd1d6e5b58b6104da017403383d721b62ddc1f883f316da2dcc04583451ba218dc6c9475596ee0fc45b683f316e637441a2808b00ba019c1eb81cd16c609ac6c981a7834a069c867430180b6372471042ef96ce0bbc5b2827501123d2407482d30eb62d645b78ccd01fe016c1eb8fd91c41) (ReplayFast.packedGroup 6 0x2dca001c00316c2437c0044003802606f45688f3b0006004c5ac800501be06f45688b5d033219a2001c01316b2001406f80c9018e03040de8ad100ae083c6a2820b16ca2dd45af80ff16de2d740a9819900ca1a9430b803500063ca201ac00501be06f418d8ad08013004c5ac8b690346001406f80c3037a2b44796803516c202b4044808b00122d8c5b681cd213e2d7c0388b6f01fe2d745b281531b7e36045fd40ad80262d640d1800501be06f456880570d4a194c038801316b2068c00281bd15a22dbc07f8b5d16ca0ca46db4071837a00141fb8259020100d60098b5916d2068c00280df037a2b4402b80351d8a33f4109820f16be2dd45b280ff16de01943528f290c2e000c18d406581121d045b14035837a36cc5684013837a2b445ae801302be2dc2009d0e316c202ec01a800500262d7406f81bd15a2015c038820b16be2d9c1688b69033609e4352808916c608c4056832700c902ee00290fb002502b68718b61037a2b44038820b16be004c039c24d055501c68718b61006a1a545ae807105da434c5b4819b04f20c2a038d0e316c200d46cc8e2d16c61b74002801316ba03fc5b780df037a2b441188b5f19fa1d8487d80b904f62da45bb85f316e6019e26c84b480cb438c5b080350d2a2d74176830d16d2066c1834035800a06f45688013006a37245b040358c2e00140098b5d01fe2dbc06f81bd15a200d4109820b16ea2d7c5b38b71072a057c3a08b6304e62dac1ed862d05a2354201ac00500262d7407f8b6f01be06f45688b71072a057c039401396d62d948718b6104da06f4568820f006a185c3538d9902ea019405681f700260dfa032c0350c2e1a9c0ba8b6521c62d8413681bd15a2083c6cc8b6f07b60dec00981f4806b06f45688b6521c62d8400280c301823cb4522806516e6113c5b8838f0eb22d7c01a81cb1e4d019613681bd15a2083c1f28637000a037c0de8ad100ae312c0568b6f071639c400080ec800b00145b54035859a2d9a002c0050176019a002c03516c201945b780ad000a09b40de8ad1041e01c48618ae6815b14a4065406780ce018409f83e1015a2db209fc06516de001401a8b6104da06f4568820f00e2312c76780cb8a4e032c5bb40ad80ca2dbc0de8ad100b636b4861806516de001401a8b6104da06f4568820f00e22e045bb80cb0516149c5b186230cd63664358861706fe001c654406780ca2dbc002803516c209b40de8ad1041e01c45ac80670a4202b45bb80cb0a76123c1c882a907ca2dcc09f8b691a722cac7f5413f841e42d43338d990c8a185c7e08003195102b6002803516c209b403880ac80cf001401a8b6104da01c40338b77015b0f9c767406780ca2dbc002803516c209b40de8ad1041e01c406585270722348c5b68aed16c6188c6cc86171e7601ca032c005006a2d8413681bd15a2083c038805b21ae1d6c1c583db16ee01945b18091051603740308b59015a1cbc03340ad83462da40d285f316e5019e02b8e7080cb00d45b081c307b606f4568838b000a00d45b0826d041e07d43358d990c2e32a40038ea6806b06f4568800500e200d4134828f16ee0a1c5b1806516de2dac1ef808906122d9a032c035000a06f4568806500ce086c1cd8b7480cf0a1c5b1828d16d20e1403881bd15a2019c056861700e6319c5b340ad811201c40de8ad100ae43cc5ae4067851e35dc5bb4065806a0a1c5b1828f16ee001403881bd15a201945ba821b00ce2d7c338855f21ed019e0328b7500c63cb40e2909f000a06f4568821b006a0a1c5b1828f16ee2db42af8b6b07222252032cb6b037a2b440328035051e2ddc00281fb16cd019601a828f050e036c002820102862ddc5b182950abe01943398b5f04be08f443d4065837a2b4410a867316bd00d6031800500e206f4568805700b600d45b78dad16da022c5b5806507c20d1410d821501962d7c5b38b771e9e0b3c16982710a422da45ac81a30c1d019601a8b6f00c6016c0338b7307d6425406e8b63091e032c0324067837a2b4486183e1011600d45b78063000a01c40de8ad100ce032c5bb8271034e1834705852100763d3c5af4067800a06f4568805b091e03741f68b770a4609c431b8d22806b018c00281bd15a2016c01a8b75091e086c1cb80dd16d6385c5bb83f307e22dcc5b681a721ca04fc84980030d6218840764035800a06f45688b6b07b6019c290852d16ee09c40568035042a2d7c3808580806b01c40de8ad101da00d4003803b0e322d7c357851b038a1a0470081ec815b06f456886170d4e4382033cb6b000a0a540de8ad100b63d3c5af803b042a03b430f86810542081c3aa86c8800b00145b2406596ee157c3b5400580ca2dd4002806704220e6c20b8d83079a02b2108c2ef00ca2dd403380050422050e5b6839b028508465b5806500ce032c5bb83e704220d140ba837d0d52198415782ab04fe08ec5b181c3044905d60de90c480cf00145b5821100b62dbc0338b6d02ea2d8c0488e271c422d84151806116b206f4568826b17f209e41e5426b83322d720bacb6b042206f45688b6f00ce2db470886af1afa05d456b8b6082eb09ac10f8b6b042206f45688b6f00ce2db470886a90d6600140328b7500b643f47108f1b16ee023c13b855f07562d6c5fc81750f4d09ae0338b6d16d62dbc13582ef9bb62d82135c211037a)) (q (ReplayFast.packedGroup 6 0xa1e07a8262833f34bc08480f103320274022805f018e09a4147828d0502365c56b89e5029602f40cf81051a1234046628cf907c2381a0cfc0f10332016426e800d197e33cc681808906520f7c6c78bce821334bc1c28cff013a2f5c09b86490d62424c682804500be02f60e28ae905763bcc0f7851706ba16c421b8ff8813b34bc04e8027005e044408480bd033e05ac676419f82220aec0e280451b2e031c33e8f4e8213011477981c500be052c6cb80c71d9a1c147a785790e3102f604e8103033e0a1c0cc83851b7e190c32b80bd1a8e340205ec103033236fc32486b101e204340e283db0dc23d5c6128582813b017c0e2909f050e067c6978385008a23f46cb814b15a2023c0668f4f0a42027467f8d0507c22b6204ec09d0106023c0228d97029639b4143819f01e20424672409d819a3d3c290808d011e01146cb814b050e067c6978385017a2b6467f809d04762bda56cc3810d5a19143238d9d186102760578b9d19f630bc1de8e5b013904260cc83db001a3ca40848c3095af2b5c66748fd808a071402f8ad8850f01140e2805f050e23f437f810b15b3030456848fd97fa3a54600467d9eda07ba143c2870cfa300c1678c008cfb0114779805f0cf90a1e0228ef300be0a1c33ec6ff02160b5c060867c850f067c194826f033603bc69780451de6071402f8c0f18120f6c02e8c01050e3b347368f4f059613ec060810f0cf90a1e02280c7050e365c37f8bf7029623f40448d8c95af33540068cd8833f067c0b58c54833f31746978c6107b6011477981c500be352c6cb8e51189a030406380df170a3d3c0428ad102060aec085810d02222fa460a8e0d033e36a46324ad19f4e07ba522c71f13b127965e68bdb17ae2f4c5e4826f001927660228e3a8e332ce427d87188ad317942b4831d1ffe397c2fb49d1809607ba4d8c571136126ce848901b00d5266e1f88999076a10dc706496381222d2a485c0c501b2106a481c5bf1d1123f660884dd181d23760f08764912b04940c548919122062a035c03901d2056403548919faa060a3c0c6010f0121960ef8c390a7e3c42410c1d91b991f8e25c89cc8ed70c8c82647618d0a1b8a3aec5d90bb6240a3adc5b315c91d662e085430b911d5e2a78b388eab27bc2b689b68dc71b8c34f81b51aca26cc2704741897e2372399cba302b61cbe0aa8ad88e5315b4491472792e615b44ab471b8aae1dca38cc10f009d1c2e5d88fa6869b0d3422a4701819a35ec6cd90b08d4303847bc408181fa0202196c32d0d3e1a84342870f1dd91b7e7f88afe8da312dc7d546c98b5a0cea359c2bb1f4d1abe60f8c1318322f7438d8b008d37286422f89f28d3321b42b5887084eb09e413a8c8c824f1ed4093412f8b5216bc0bb4127824e04bc01945d3832e174a136c19704d90036078800c8d2b03c4778467389323e22124c56f049119c604490ba8cd703ac5f6401b805a006a334c0ff072d199e3038fba8cc3134c0a1464b81fe3a42320c0e1214118de01b90b284d717fc135463589423baa318c0851cf1060e0d481828b1717642c546238ad61d5a310c5b91dc1006e00d890a8c1f03ac622414f82a2053a306c56b1cd5182e15c8fda809f013c6b345d381c606e22c1c20704d23ca203dc16b00f5160611f90ac8a6f06ac7984529890634ea286c28b1dad142e0988129053913ae24d845d1955138e24c904903ed12d618d85d288f3349c0b14417840e3d5427f851e87eb071c50d43ef8406075a1ebc4a91c9d0f462bd8eaa879b15ec2f743cb8b7a1cca1e2c17312c50eae19185f6872f0fb420d438983b607744a243838b6a16dc4cd437f8a0608e219dc2dd05be0a34857431b884e3be402883730696115416686c4861715fc4764309839e2662183c5b31ba90bbe187851885db0c142fd42c783be0a8a154c4c718190a8e2dc87230bc21bcc34588650a150a8624c85b91b1504e61ed813884ef06640dc427382b6351a136c159212d09ae26082598b0a17d2126c051003e0dd2118c2e50679084e1f284d706f611e42374211842a3ad2100c04f1bad07ee30485970a1106960ef81a5058d07de22e8edc83eb07d40fb8b07041630ea0fbc21504122c120facc351606083c61941ed808a01fa0e6c56b1ee1070e2dc8d28837b06f46598c8b04162d5a0dec7e3165a086463841a78b2e34720d2cf8f0a1905862e681610c961c520bace99064a12f42ff84ab09d5050e7dc89f88027004c5c98b87047a2e3a09fc5e5067503b64e085711401032e0d68d7081770adc79540b98af6105a056c0630cf901e66fd82c080e715ec0b14071a07a40dc4f240658bb216dc368405b8af6276201ac3c71ff1004e0098cb7048231ea009c243047e31ca004c5e70325001607b824f1e89000e004805b16c2444c00280ff16de016c5b0803500262d640de8ad116ba054c00180bd0172037c6d8806b0c2e01e46fb405b96ce004c5ac81bd15a22d740a9800501be01945af803b000609e45b4827316c600d4796805b1c322d6c17c8fd51ae10196001827916d209b45b2833104e601cc5b14035800606f4568803516c209b413c827304162d945b48b6316be2d9c1988072806b2d740018005018206f4568805b21be2da41379111190a2d92004cb65000609bc5b4826d21f1000e0018b6b00262d640de83db07ce0f945b78b77078a) (ReplayFast.packedGroup 6 0xcd41fc89a5093236ac02f8edd083b15ac4d643f989463d8219ac99d00be0bd44c98997135e36ac06883339e12164c7e142f59f6a0352178c4c71f590bb62bd8d0e8513127427585910b263e6c20e41c18472286c14485f681ab26740e085fd2116070406a82e1133e12544d388cd122e15cc0f0805f05450b862fe85bb1a4d088e8428850838326744cf852f038226ba0f4c57b014e09920e0c9a7092a017c4d6856b18ae3ee46d54157874e158206ac997133e269c06a89ad133a41c41d386ed20d2158206ac99701aa26720aac2ed05e903563ef838300be25444d3899f135a26bc27b83a70842127478489eb084631642e282f081a73cac2d840d18ae2269a02fc0d117a2017a068c5d9133d018e2638e5680c3047c22f87610585017e2ed8950804b05f444a4017807e09040e080970c52088a00ac017004a00541738bc4804b0fe400bc76d20ca005c38c82e50029005e3a58793004a41447f787b5002e12443fc87d908be047c77f87ab0dbe1fc200bc7b5002d008e1048a3280432c9c58c82091669005e00a8fe1002a005c0108133032641bc06880610046017c1298f1b17c235c202fc0150326017c03180c386260cfa031c01500c6018412d85ef0b5237a40ab405f802a018c030805f066e0cd4170405f802a179403180610dc2098419982e3056e3452011c017004204cc0c9906f01a6030c031806100460ab40f480a90f26017c7fd8173002a0c1418687350e0e0d743bb405f80c6017c0aa80d515be082457040d5841608545e04025802a1c64172874b002a1c6417284ab004a035408e8023002e07a406980c3055a180a06ac023002e07a406980c3055a00843da81330f26018c02f801503ea181c06180171d7e055406a80a91c9a1dda012c01500c60184012850f0b520c4c17140d580c6018402f874301aa297c1078a2c81ab054c0a68a2a804b005406a80d1004a15ec1d9871b04a2096c78d8eb1189d1c6e012857b01aa0ecc00a86070e320b940688021067e0c343da906f1d6235c2301c06300be07d40308af515e210941048ba482af018c03085a905bd0556031805f17762b741078bbc82a32f04570820b1779005600a81510eda017c0aa8b1b0f921e6c59b415582aa1db4107879b02ad05560a88c41101d00560119065002e07bc00a871b0c061c620a8d065002a203c38d871900c2017c01181550e3e1ccc0a841558f36203c3b6806300c2017c0fa8af502be0554578820915e51c7e76686038aa60baa0abc80f0eda018c301815718f2082c649460380c601845f5820b17dd00563b680d30186018c02f82af0ee63f9438c80150f72017c061871b01aa0bac1d186030e3d203e38d874a90170f6c1bd417988e605e2401c5791d550546030805f17462bbc0a88ada8e371c6c3b647c980c6017c10a820916511c6e01180170e321f240f7880305d2034c061806300be0abc38d47c98e320ba440b8803101641943b687930eb21c34360868500c2017c1b0835d0fb21f2424e8ddf18fd200e83288030a9e3f9a401c71905d21db43c9880f100624e440b48a58bb2417a441c0a710f315ec133482d8af224f238fc35d083113ae2b884ea8e33018c0308af908a91c160ce81b88dc3018c02f897c8d630854594467d9eae2d22223c5df088d192627f81c50a3d15865f983790ac1191e43c88828b0714bc55945458c0e13b2297c52f0a8a269c2a588aa8a5f26bc85288b287b328646d589e283db062c0b18d7080b30714022805900fa0304779805f047e01640a281ec851b02140458b7c850f02ec17e8d70847f115459585af0275067e14d88fe827738bc63741098bfe4132079c5b1086e03ca081c4550862371a079c435006502f622e889e80b301640228d97018e02f47a74059873e016424780451de6071402f80f320ba04ec44340f3808a02f60e2805f073e016424780bd13b23e9c2978ef3022902f60e2871f03dd02764c6882d132101666978059013a303c69782d319d9027602281c503de067c0e289990a5e0114779805f013a02444fd409d838a067c4cc8521020604241c2809d00b202f41ed8287011a0a345d68c0b17fa2fdc5bc910501e600f411f8baf0d510a3602280c1028a365a143c19f038a0114779805f1f4e26642978114833f011477981c500be291410380cd03de04ee28b89fa821304241a381c5008a291410380db03de0d741d94109868e011402f81c515d2024c7798d7b13360d744ec4103813a352c14087d105ca05bc16c8518817b30241698ce480b302746978385008a3bcc0e2805f00b22f5c6868cff02a222e40f7864906a60d7435890931a0a024c57486b313361c7c5cc820680b30e140e2804500be02f42748f57040e3e444cc80cd018e036c6cb814b03de0d4c1ae8fa70766040c02c8d03199e32fc67983df01e6068c703405982760f6c02c86490c861ac48498cc319a233d4079910c817b0e142908109017a192435888a4817b02f404e8bb918c604140a8813a8213317405ec09d070a066408480bd1eae14840cf81370c92190c3588657050e09cc68042878a4222920cfcbdb17a60f6c88c8646817b04d404e819f017a352c721816e817b2bdc1c28d2f0212067c7a7852101e2066409a809d008a017c4ec851d050e365c0a5816f059e279408281370c921ac405e88a5197e33cc67d83d91c0d))))) (q (q (q (ReplayFast.packedGroup 6 0x21bc47e835d0a8218840ec8145091e0d941a9862920b62cac2de848f0a76147c09d85e503fe0aca2c9ce99064605d22a5c4ef10de23f4355889f1e8e20922a1ce991c0a0c8c2c4454188a6150c84d44ef80be12fe08185bd091e14ec27d81151f46080c2754453944215b44e7405f8a82040c2de848f00be109c203c60b05af0d643c0405f85ae017c08f906d1f72411216bc89f0a96267202fc40705ae4114468805e85af0514081848f0a7617fc25e810909860b5c2298f610bda3bf2203c8250a96214216bc4bd0bfe101c277405f891e040c25f90590b7a13ec08a853b00be15e464a81e71dfa1cd41b888db05ae115202fc05f112a23ec7e185931e12188444f81db11c5017e2eb904b00bd12fe24781030b7a13ec08a853b06d60d5c40b86290e3e02b425f48d19b56234249ec4c71d711c0e2de8bf509fe1c0a287c4ab0a1d21c6438856f10652466860908d13c5245624e89c0808301040c94913a0b6045405646b385721aca488c20302750446088894291fb23f405ec0bd114d23f62a18a1308ba27b2475c6291ad92376103828104c121be467854313da126450946ab8a8621bc4a489ed0d56284a467c8a70932227a45ccd1110f9226e06380db083115062a088970a8626aa2a0c54b0a8222ba44ac9930a961f4e3e9889e8f0313ec1b6878087b3119c1ec4125824a383a435c6290d89211e1b6871a902f123c29d85c586ae1712407ce250a3d1fe66ab810e89870c942614127824e3c1a3f8c3510dbd18d62ed86348fb310bc264417182de05c4095807c8fa7126424e889a8f9316fc21485b08f7342f401947818b7e0fe438f474b8646037236bc5af05ae11622a3c26113a2098a25fc5ab0a6912ee0d980dc8207170c443853b097e170c25d85470a5e229c3c0889f1e2a126422e848f0a761aac6438825023a051459581030a69199e08486668a7b3eb41f98b468977170c44385c30a5e14f47da8a010976123c3a589e921721b5c3c9c35104061b7a3a5c86d092a26ec4a2423f828e08fa36bc53b11b6123c2df84271df642e436b44bf9d3212f46af845705b214d225dc145091e14ec22a85ab1bfe14d425f84bb040a037420480770745199e2ff8666824f0d4409346678e962844204453d941e170c4a2852f0a7a1e044f4845d0ccd1e0624787778b7e12bc2138ef906c60d4436bc1290c521582333c66710da1aac4f484af06b61f7c56a8ef9137a4052333c48f0a76358c0a289e908aa2cac24c8c870b4e14d408e82030cce08fa355c4991e8d16162c3858501b9040e10181030ccf01d40b646358bae25ba218c4310ac1181e05384b1031d1306303833e881f16d47b943d384423af2159d0770bed034615983d301a21e0430084af0b7e1aac31a84790cce13c436b84c1081e1c62355c4af0b7e180435585ee8e27133c06e46ab8f0209447ff43cd8f660f321e9c3d301a212bc159818f0c6a1aac094860105e212d21e6c3cd0bf10f4e06882b30c6a12bc2df860107a617ba261c4c30bf1096626782588d5712bc2df86010bde0f4c0c9463585660344257831b219112d65db8b1d1ae10f3631a8bb68567034425785bf0e260acc2fe83cd08f212d21e6c713079a0aca0c8c19101ba1aac3a5476d823a3c5a389c2b30bfa42144bc8793134e0acc2fe80d1095e16fc4a8891710a226940da87131a4e23340f08dcd0d0a1a7c33688968e2717f425a80d082130c8c08442b381a23b9c29780d11ac6034421389af0f260acc17ac9a508d62142159c0d10f26269c2e58131025204742df82b306aa1c4c027803305ea0cd67a881e8856703442df8373066a38dc15987b88e27109c09881290b7e0d54314804f0dbe16c42b08f5109e61ddc0f485090e261db23dcc05f0b9a315c38686850586244c24d89108f6b34840f985fa8f57346c4a547778eee0ea44d7476d8eda24623cdce4704c11e4e7d980d08eef24646e589148edb078446747618a5e2b323a5c4ab0fa5005600a8962847f005411f40f3802a03ca09dc0150275040e00a8102809f00540274701802a1c02385c0150e151ace00a86b28a1700542854537802a14da14ec01505391d0e00a8dac8e6b00547934733802a427a398c0151e5d1a5e00a869688170054205471f802a3e2a38dc0151ddd1c6600a8ba68e0f00548304315802a0c52381c01517511be600a8b088237005408d46ed802a2ba2370c0151fa11b7e00a89f4880f00542034629802a35ea301c01511d5103600a840c857f005415f45c5802a27da2b0c0150e6113ae00a8fa68973005471344a9802a3cc2245c0151aa9122600a8d38885700547424423802a38fa20ec0151c71037600a80dc881300542044033802a00ca1fcc01508550346068899c870712a47b040d1870617f42dd80d100be0fe423c8993134e0cd448b85d10a760b1c44b43f981a20e0c1e6c5fd0e050e0e4d789a7070603445e889a5133e107442343839f7a034219ac571132d0bd62b988cc82ab0f3439640d589721224435848a81a3267417a80d112a205542fe85bb1a4e269c4d288cd0ae6126402f88dd122d03460aa85fd01aa017c4ce899701a23ed44d2908510a20a8448b4155935e03542638951133a035419a84a3134e0e0c02f83f9134a12642118595085e2b4c24389ad02e60e942b586f90e3a15fc3468154884714bc4ce80d5134e) (q (ReplayFast.packedGroup 6 0x34e31d8899162d02a606982a509f6153c1b28757192a17b47a18163015207cc1f78e2302230d4c2de8629082213aa054c5ed0bca0d4c1b084fb0b7a08c47cc871f0c520444208818d0b2602a2152c0d306c20c4c1888703054a180415947038c020cfa274c22d11a50c461898aed062102ee0c180ba86231304188805f05e2246447d816313250ce61b283530e050c4606983110af20b942de814511e61b2457a431181a60ce418882e50b7a051447986c900ee2bd41568f5e867313a419c46c98b561b22274c2e5139235bc2744af5873e147a574c7390e33109c811851986da0d6421640d38b7a030c3008313168e0a14069880320ee0ab47048af315d203dc28c82f1050d034e0618b471f5a0a140698579054e41640bd903b011a16020bdc53d1e1e05ec38c40d381862d1c1428af30b7a432c7d683130c0241dc15684fb01ee0bc406981151286062a579cf4302c52bc6257813103250a1e2578331031e064c09482868e0718a438149b791ea173438686c10daa10fc4f789b71a2e2772576c60106262d1c14290768ccb327c63b8c291976199466e4349a0b20dc41a48edf15b3329c50d8538927723ec49d42d789f616f416b8ae907dd030e30080c28fa72b643e9493b9efe42dc49d43ef85720fba574c2371a42361a3dbc55b009a1eda479c2e517cd10c62188d7091cf413c16e48d78c023aaa469c36506a61be2452c8a50936124c469489d914e126c44e4333916e248c199892e91ab358c428454b82c6152c47d85b311e63e1c46b48a591ce229446a4ae7a08624ba56ccc811682085466449878af2099a17ac86f05e922f649f8467122d1c4638886a08aeb16cc2ba88bd136e22944ee4575889627042ba88e890733d5c0ff879a88db20e4236846513391186230844a890b3a7c242805a91c723cc24c88e2833f067c459496983a21c6c066820692b3271c56c82e2874f25641d38968839b15fc0e6497b8122023406080cd1ee900ae014802b0a090a4e19182929143226c74f48998c762c941048b32833f067c4c8483f92f6263c1d3898684af012c12b47b388d620fa268c8991141034e26887b301a52b9657288aa9083119442048af86620aca32ec8af114e197444f4ae58ae2227244cc49309362262570ca250ad6287a56fc5b51cc5162e1d3858a95bb34840f985f695b3113c16885f887f70fec4284ad78b222b424abc957093a257a569c96b0932257a52fd08313f212544f149e18b6a34fa4d4ca5f11fd02a60c980a9018a35c24d0c9a113c226a2429c8530ae221b2568c5b51d6529162ec85db12d11a6e34d8874906729144194a5f8ae6287a522c57310d9090612088fe853b0a7429c490b89620f3c4858ff6886306b422b4399873210c40194a3395ba082456f48299052239423188349427284c51943fb87f621a23b3c76716450fee1fd88528a4b2914292852719cd291664c8523194928ce6718ecb16811d9e64c838b19391ac635887671636083c63c46b199261ac46364a2d98d22e241208c8c93f71c1c12f4391872227ea509ca13167e0e1c59e4a13871e39ca4fdcb4319da0e2c67249f787f6275248acce7194a149c678486b9f220b7a2dbc5b70e461bcc284859d1e110f666d583d88da3051436843d987b22672424c915109110b638d886a879b10b41e6473d88521cf41a3848c93eb220c0f4827f02ed1cce4418fa900b6071c0488053068e1ccc37c88e11c95185630a85c883f71724386870f0dde07ea4f6c09113d702347b749e5894a06041a749d981220234132497f88ba25fa4e8c7550dd11f067bf87c0939f15bc45f4905977e3adc133490192021264482473d88523e3439e483988da214241bc83708ba20e20eac4f70ad6077c0ea49c589f61b124d6c2651ca6099a45ac6ed00b521de2eb8c568e2721dc40381dd116919762e081f68b03134438945758aea0cce24e833283c719740f1428988ba0a220aac4b102a90f760708580834f163c0d3406787ba019a1ffc0f107fd04e607481388893153c7d1411188920442093cf7f024d26ae2528f00803700bc00d44c38bfe130a146c087051909162dc8244934f175c7b444e388ba138a0fdc5b503f507de24c81f6882f0a0420b4211807608420e6c5d70399069e2ee81a6933f03bc8794067833a019a0fcc20b03f106ee07781ba88fb125c23e43ff87b60ffa3b2c5db0ec9266e2b18bf3137a27124cbc05f1327215c4908c5692df01441bb49638b6238dc22483ac92771f0462b43d98b860f62236c46108da2172280c5011c5d164e7ae8592899f3a2c2678314861f0c3c15944118bda16c40878410923f087c1814915892a2452158c8111e0a201212bc257056123f63c086e891bb32244f74297852e24fa46dce31214522362ed85d7111911de210847691a324ec49548c5a006249c24e891e912b15e4441826701461eda437c46d08ce21a21c8cea1167e0e4467048178b7a15dc1eb47818bb6175c4b946ab83b6225a199d0530665164e21785608a97176c2eb88c4817702ec17145419eae237225fc7291295040e019871b1c5d017e02f810320562212081c4bf020513be22782e2820740b402fc10300be0d8402f848f0b26152c277814520e6150c27788fd10de017c0a2907302060d7424785411a0e04746ff84d10d560c8c06e807702d91aae081805f09de) (ReplayFast.packedGroup 6 0x38523e6cfc507611f261418bb28f6f015c02e8b3c87cb32641f28ca08f671f342b688128f3722ac14d88f682af08b40ab470186ca0d4c38084ea867716f42d584fd067517161ab8f2d176200cc0f385c4867718a419d80328e03051c2688701040d0fe61b683f884071124101854f0b7a3b6411f84ea85bb04d416e479389f2269a3adc9c91ade3bdc4cc85ad0a5a203a39ec4290b7e014c8024739921a06d441d47138a3e014c09d4703929e09244c746f5910e155c63d4673855614bc2ae8c7a8ccb286432ec49913e518ee1ad89c28c43077c7644615a11224fa301c98b093226022cac29b117d13a64a581df09d107760ee8da510f907760ee81e1110915d615c90bd0fe114262b9887c89d3252c0f0887a86930d2440e81df104d134615d901e876f3f141db44cd86c61fc2265ca1909362752236c5db0bae210a229c355087f0da436f44119282126449842d78a12166416b86f487df28644fb89ae8693078440f43398ae63502199c5070e250c5e2578ef90262142c3c9853486030244046826285af1b1c33942bd845a0af2135c0a709623c5c135818e854f378c31b42a589960c5a148ce7b1ae109ae0868942814b04ac052425b906e1194235892684a33d2c49742378aba2b32118c0311a9d08a63d9884112b508160f5801683f715cc45f41278b7e10a43058126834f16cc0fd85910b1e3dca0c8c75b0b1e166c6b5417b89421cf20abc50307dd005e00d86011f5a030c102822904d612bc755825b125a006c02f80c3040a08a4300826b1d56096c128853d054e2d1c142817b1f5a0c4c11881a7046e106434b8287011e055c66f8c8319da32f46158b9b01ce005a0abc01b00be2d1c0618285040a08a4153817b1f5a18041898231034e08dc34b808f04d63aac12d8251050e2bc46cb83270a5a19945a3857f03221fbc40981570f9909ae061801b040a08a41538b47050a05ec7d68601062608c42c08029011a3e642f689ac846f14f47ad84c30c05069e25284cd034e1a5a114cb47050a18041898231055a15f47048af301ee235c1788c4f0452064c0f6818b112217ac15d81191c1a0b8a114c01f12dd08165a380c30a7a2ffa0ebc193021a2eda0d3cf7f1f31064650790cb08d621b20c6cf0310f904460ed88f682131c343778bf3129503560d38ad7060d02a6685837a813f0a4419f401b8152006c06a809f06da0d644bd86291389027e084801b09f603542bc8757015216f482c89ad009a0d24130809f055e38d410285388213006c27d80d50af21d5c64a805f0b7a0adc7b68963120a107c15b8ea517aa11b402689ab20523afc0b989b681ab006c06a836109f604247db811105ae05d67d987388223006c06a805f09f63edc47d811110ae05d2088c01b022203520bac5cd0e1a1a143878fb309a104462de8f7f0852101a084cd6301ab006c06a87570bda17942a7811109f602a402f85bd0b860aac1758c83199608cc56e8cbd047a05d4415811504b204242618943032105d62e1811101520bac02f801b02ea0356088846d0b86044405482eb00360aac02f9035031a1f4c11980d4831b044402f85c301520bac47d823303ad05d62a78cee8223006c27d818d06ca1d5c2f2817515ba0fbc088808f011a24ca0c6c18d045105d615b81631d0e0c7c0ba40d58b9a1c34360870f0aea09ac24885cd0e1a1b0434787e301aa0c140b9895720ce0cca114c8fb0202058c154899683af10441888c56831b0f64080c4bd1bfd006e00d8361020105060518264820306347dc8919046e15e4054867d00360d941a984e912f618a4080802d0281040611b8579015219f400d836506a613a44bd8629031a3ee402f85bd09d61c6c5d881d704522bd42d8839b083e0d941a986290672051482d8dff1242215c1828581013e04040b68295023a0c042d98d2905490c0622987550b821854222418d8b8602a411b801b0b7a0d944bd818d0602325431d871a831b006c1b28353015213a411b857912f618a433e818d09fe1c6c0a0c14105c60c8c7d8879a831b006c1b28353015213a411b805f1f7217344bd86290e1a1b042de85b1083e0634490843f0eaa265a0c6c18d003513a611b801b1d0e0c742748ffe8a970bac2e3423780360d8411b43cd83b631d211bcfb900be16cc0b188fb046e2b5449088570c120c1c6ac85950b82234446f900f0cb908de7dc805f0b9a1c3c0b1870311f6152c47a8c570c42076c446418d9ece0ce200dc0a90b86006c0c68ee706da16f42ad8c950e36358c31d418d80363ee42de85c320b206342bc855b0f6e22547298264831b0adc18e8fff1c6e3a9484c83ad01460024159401b846e3ee40b185c30ab61f2400d8ff915d212bc0968ee50b56147c2f283cd0319006e1ac836d1efe18a400d47c9846e3ee40b188fb00be173449d870d0e1e1a141b683590c52006c42b84d08037006c38d87c8846f3ee41ec80a90556170c2ad8fb902c6416411b805f0b9a20e4387854b00263c2c506433b828e0cea268c5b318ae254c48e88a51eee134241cc5cd132a265a381c8c5116e241c62b46c9a04a0452180c57904760e14283839f07360bac6408b4119d60c0464f867d90721502145c2b7063a17dc159828b05f918ee0a382eb0d91171e18e867d1ffd10462d990550e1a415c2e343118bb6175c4ae42a593060c1c2e0897f1311))) (q (ReplayFast.packedGroup 6 0x65c6508d471ab63272109c051009e01f20b8cda1212504ce028810d02e204ca0b2cc99193e084c64e8f5308e2327c1098c9d070e0b5421c806d109a11bc0b286cf186e2c8a16ac2d5070a327c1098c9d087201b4027842719323b9426f8b23186e1b3c237847189ba30f216ac12d04260b541d14401809e106a109c401009e084c20dc3e90831084e20d83850802013c64c8c9f0872326c1098ca107d61062109c34500da084c61e441b882610062008c9888230594319440186ce0d6c64f804f01a20e34651812d071e137c59143f59b3a306a1f3c38f06af0d141f087ad0c8101b60368c3c85ab013c21e424999361cdc64c414d92321a6a09fc0e708020262036c14b009e0924591806d17e205346e28bc280db0924591804f193e056c37f8bc280cf0ef41a38c9a809f01b464e8067009d02a602f8470809f02a402785af08aa0b5402740a9987a325c1f38b23008e0f9c59180fb191e09bc09f8b89010a013c1ab806d193a030464c862900ba0d0c05443e7833604fc5c4835700da327401b8c9f09ba0ca6440861d0cb2301209fc35700da327406f80f501ee2c8c6478c3d0652066c64f83e7000204fa1f3c4dd02be387c440404f80da3274027806787b63262027cc9f07ce2c8c61e815f00da327426e8b13187a0f9c591806700da32740608a93007200ec5e18c69193204e45f8844f009d04fe02b899f027d0f9e64c80f51712019c0368c9d07ce0eec1de89d719350f9e0368c9d07b630f464f835707fe1aec35c8dbb0c4a39bc07a8b8901be02621d7cc1b2152326a033cca1187a0d5c0368c9d0e561adc36e806686af01b4173cc9d04a3327c0f0c387193101b606f80ff01f203f45c48b23006e09440f0806d0d423e74135c38f1931078630c862503c2329407e8b2301f22e2401b80ff191e037c04b8e4907ba08ec634850d1919094607e8b23187a09260af8c9e83c303fc647827101fa2c8c02b80f9171200dc0428c3d01be2a4c64c83e7193e0e3c44086170c32267c3528625192e06740cb81991942306c5f881e11c9231a20f0c11301820b542128734827f1adc3c5407994b617ba038c5bb0bfa11e2002c615000a08ec0b18079000a180c5698071100e233a03cc8f5119e0c7c03c826b137e185203cc61500f219942de8605200e23d203cc26b092201e4687866480f3199400281e10476058c56982b500e2088403c83051ac101e603c829505ce04fa03cc2b5000a078403c824880e327bc24c8a14800b23d41ab80710cba0012038c00511c6164c24c85df125e24e4467400586ae238c2c9855b000a285c0388bd10836104415a88a90c450016471800507ea297a002c8e30b26177c002890112722222002c35711c6164c2ad85df000a09441d482a583b2143a002c35711c6164c2ad84910bbe10bc242800503b21514154825a800b0a94264857b03d2220c10f84b9000a27d44a58607075e178c306852910e512162e283a903b207a4441848504fe0f040bb45c58eda2f7a2c9c05b04d5156e02f86648a1f1db4242cdcf0d061a3415a81e9043e0bdc0b986068837258424c896c86af0d5c47143f58302181a1abc2e111e90bb65d8855320b109ae4f48499141d088e44183f51f51074e0de82230ee5029631482da80b73c5c303810d011e016c05281e880b73c5c303810d011e016c052c3570a29016e78b8607021a023c02d888303a60dac1ab8033045a02920e9c88304fe181c02d85bd030212140bb40a59be635c202dc41b0a36106c02d84b10b7a029c2bc81e906ce3c5c303810d04d602941ae83570066143c176822d03a6156c2c98d711216374c7cb45938962164a20dc5c500b7024c06080cf1eb6016c1ae841a881b179c4b2435f881a0d7c45a482b8b72175c4d3859f1a79209e2dc8f64888f03a46c842c5823e111c162481f9cae384c1688456903b32b4669820f16a1205e241882e89770fac25d481381123a32401c1eb151a1aae355887e8f771dcc4594005800a03fc1ea46ab8d56251c7eb88c08d5722b44a388f8863f16f4300900680c301844d7805f00c226bc48b831f12a20ad435581d918d63ee44d283d908d62352355c31f12a2018448b80d1135e006c3dd86ab06ce205c4ce89a50eda41b23ddc01b056a31ac1b38fb907b11aae46686ab122d0c7e0688061135e1eec18f801b102e0c747ff836b100608b40b1431f81a216f47ff82b710261f142ff8579063e3b5a409cfff038e40040be82b701a21eec08181e702c5040e2de810290070d5c37c46e38bc23d3418342ef83d208b4229406180c2245a111c7d317fd0186030895105de25e47de822285df0b9c17742238bfa088c4d285fd00c2254418e85f701a21a7c4ce8fff1006354c7db469f8932047c22f86e30b431a1436085a080c317f448b82b51f7226943c288511ad21a7c4bc899d0932018234fc9171026233415a8fb9134a225c80786850d3e35a47c0897890270344407c5fd1005168616185a10881201e14d81db049237ec7bb479b8f3626323f8c8e90536228a28ac1e703ca00ca085c5151689013e0858e37009d1f8e0c9818f021a010a199c333100e24340ed88c68f570e7c81a472f8a9a32522a2c3a90f5512de2dc8f1c893f246425b849f0a89109622781ca84bb3c3412e84e6829f10945d1872f029e056c577472f97461cbc56d47d381b6) (q (ReplayFast.packedGroup 6 0x3284003804f0152025c0338275002a06c40b78633194200f4652804f001e325c054809700ce09d400a81b117e2327c0368c9d09ba059464c40a981e234bc64e4067807a32940078c97193e066c04c8c9b01161a94329806d1b2203bc6a384d3191e32741ce86688023066c0038bc300da00445ec80ef036e08ec64783270c9500f60078c970336327c04c8c9b0116001c5e1827d01522e2401e80e30022019c10980b980ae039a033cc9f00ce09ac591406781522e2400880071786038c0078c9704fa066c64f80991936022c64c805d071a18bc65186251a6e019c5ec40a99942013c54980a9070a094464e83eb1caa0f3c05c40a9801e325c13e819b193e026464d808b000e2f0c0548b2300ae00e407480e79aea2202054c00f192e09f464f8ca1009e2a4c64c805d015232741f58e55079e0e7405cc0b909ce1052054c19b0132326c045806d01e213746c8409780ba3262007c0a90426327c13580e9000e2f0c01c8ca10366013c05483eb0952323464f88810c3218940078b89012e0f7411d8c8f05063aba007c6190c72185c337861b01d2001c5e1803900ae06cc02783eb095232341828099193601b40468e55091212ec215823b194a3e941348c8f044a204c1138f23001e065c09040a9993e001c5e1806d193a13740548b2300722c4a054cc9f193a013c6508011171202342448ca504a2326404c8c9b068a039c651839f0151039e0738f208153004405440e79b761aec34a40a9977e2e2204cc09904ba2e2204cc007009e025404c8011194202a460d81ad0e86129c75f889a815330f40038bc30022041c0cb81710caa34ac327817881330e9404c8007035e004204ccc9f1936001c5e18b23007201b480c8dfd193901f60038bc3007201b41f48c9b1e7a3262033c23b18d2090c6478095145a09fc02782ac802300443b380111646001c5e180a9020e306c64e803d00da04d41dd83bd19360d1c40b8ca1013230f2008cc9d009e00440298007178601f464c83db193e30f41c2803d04e6019c09f4011812a013c6348011047628b41218f45191d004664e80e7000e2f0c01e80970c4e36ec0f08ca30246011c05481071836023c008806d009e01f41c28c3d193e326426e8c3f07b60df40cd819d0a4a325c2448ca083c3048c0278d32824709b4591806d0ece1c82054cc9d000e2f0c01e806d193e09241a381e101522c8c09a86410e420eec30c823b0c72048c21c826d00a607c41b8851b074509b611d8095009e09b47a28a2c8153327464f824903c2001c5e1803d00da09dc1dd80a9024618f434e89d71942135423740a9993a09241a382770776011c21c8371073e0b546518c9d19320f6c64f81e101ce01b420186bb0d9a02a216ac471193d09de64e8c9907b6327c0f08007178600f409f4249993e32740038bc3007a01b40278c9b077a09dc5918249070a1df2124c007178600f41248c9c84ef0e5409a427387b6001c5e1803d070e04fc1de8c9b0776039c03684dd0d2a1af432c81b90ba6067460d8817194109b65918c6900da323c4be870884bb001c628804d078e0d1c1bb809304ba00d454988e10e361b8212ec3c713ad026626c809882e3001c64f8171164606be1a38047073a0ff20b8c0071786065c1398c9d1a563264239838f04d903be0778e32826701b40d88bf104ee30f2003c133171230f40c28c1b032e001c0b881af042734bc59141af9932134c03680e90372195c32c861b035e31a433f838f193d06be72a83cf152640e4129825d191e32341f2867082e304cc5c48c3d030a306c0cb800709a601b464e80f10372196c35f8c9907b605c43b3840282e3327464c83db187a001c269806d01e2013c64f8387035d04ce00384d302662c8c61e8213193a05c404cc0e100da190404c861d1942196438242138426306c61e81331646001c64f808f01c2134c036804f19320e3c32086190c3a189432c81b9211e066c6508c9707d614dc2158c8d07ba323a109c095000e12ac0b9818e82e30e5464f4133987a04cc64e800702e2013c64f84d300da32641c383db035f059437f8bf082cb066413b81650ca504ce0038171009e134c036839d082218cc5f8812d187a09dc32b864302660fd20b8c0e3187904d632080e11d2d003613480dc800f0034003838500da0e745918c99026a2fc40b88c9b06ae424c5c486ad0c8a06141fa41719646326464f82d5080104d6006804f026a0f0c20d4135800e003464c839d16460e140368c9b026a06141ab8b88826b013c003800d0736328c2478c3d1836065c64c8c9b07c20e7459180e9193e0e14036813519420fac0d880dd04d218b209ac171211d003664e8c9f08e2327c64e8007070a01b40278c3d01e204d437f8c9917e20f6c006819904d2059432986b7179e439c19387d1191d0596353863f06f600446df41359646327461e81351942001c1c2809902ca2e2204cc0f100da00dc32086190c3a189432c80991e72174c1dd83ae82cb2c8c64f8c9d00da061460d81971a8e196461b8c98826b327c64e8007009e04d45f886ff164630f41c2908f035e196a09ac1351369001e64c8c9f04262c8c0b283bb05aa327461e83db071e0ffc35d8dbb0c360dec003888085ab01b41e783c317120f9c64d416599320e3c0b2806d009e0eb41a38c9b07ce424c5c486ad030a196461e8c1b211e) (ReplayFast.packedGroup 6 0x22f2020c05f1f6624fc6b1883d08d604242e64031808a24dc7da8045126e0d9c4a2894b00be16fc0208d27117e0554484893f0062173438686fb06160f4a022c3671296017c2eb8c531f6624fc018849318ad01062ff893f00d600c4300805f0b9a1c5c351870d0df6243c2f3806d008a24dc2148d63098e20f40da8c49065e0c1414a804080db01ac5e88045126d01ae2ff829700d61c3402f85cc80d701b449b85d90bfe00142d9806a80db17fc14b80050b66017c5e885cd12121c342ed806b8dd2013e4a58c5300b6273a022c5fd129a0d6c0228e8306ce2512022c5fd129a17fc49f80310c02243c6b1883d036a124c2e687150dce138425984e507ee1c5c351870f0bb216cc3048c49065e0c1414a894b0e66273a020c9090bf6121c2bf8223074a252c45f89cf0ac900c6269835b1179003670e800c804b10ec4a6401d906220ec0ed8822802b00540f582ab004a1e6c47b88ab128a076c00e82eb18f2358c4f4845d1f72283a012c025002a077401888bf143a0ea2018c015004a00c40ee81eb055615cc020890f0f2e165406a8c750dea19cc24882eb0cce358c0024041802a00947814031831a2212012c05f00290076155879b079a22aa00ac8ff0556067c0f586ab0dea19cc63a82eb002a123c78a8a7d135236e404e801d0922199c012401d916634647d78765043e0c1478c8976802b0aac0f5819f0d5629f433986f51352007450f80150922206c333401d855607ac0cf86ab18ea0bac33986f5004a007450f4025800a049c31d401d855607ac0cf86ab14fa26a400ac2a31299004e8068a14801b180415683151d35001e009844917ca001c006803100be288c2938025003a2e54009800f089200c402f8be5000e288c2938b3d0062004c0038be50892017c5118527070a005465c4031801a004c003800f070a2d0c00e80251736005465e400d801e004c00684d10e1639541d1402580261124008800d038e1c0200ec0250026003c3fe800d008200740188bb1014a38741418e9d01fe0e8a020c0130892003438040258026003435982de802b399c31b400d801e004c2248015000e003406780cd002611242c440158126123c06780910ed220243fe8bff0ffd004e0078385002614843db8015011e02440468093091e2e6c5a18cbd19d2339461580e121460f843568dbb0c8a369c60082d919be06846de40158b7a004c27d8011038a0454275401380223d3c06681c50e0100461ae801b17ca22cc008844906ca16f427d8be506ba006c00983530e3e16bc48840118022003c02085bd002a10bc2638045055600940278b54808b1dcc1848044802b15fc47684c70bca17ec28f801509fe3e443b94041802201ac2bf804117ca0d7400d806b0afe0044007877300da17dc1678313033e2cc4665821918e901b65f2835d0036004c00785e50c02147c324836512d21c0409282ea80d72f941ae801b0026003c0358773008a0a3c4cc8589003a00b4018864907e610b42f285ed1dd237fc25a906e80d700441558e1d17fe2d1a022c04500d62d5c10a8c8a80d7086c10b8b1e809f1804147831320ed011666d8b3b043231f2020cb470555005615584171d160cc4106401197ca0d7400d8013001e2ec464a857909d616b427d85410022005413080f711660834012857f00ce0abc175828320b5009610681bd03a60a1419b88ae802b093c3dd40118af22ec464a84fb0a82006c4c38265135a09fc459820d002215fc00a8601004a0baa00ac31d0bed004610681d3066e0c3a007cbe500220d7400d800f0027024404680130af20992009c48f011a02447ac80130efd003e008835d001e00540b4816b1656147c64a85ed00810056007839d17ca10f406380c905d6080c2c48b46801f0054007807506a623aa00ac39d0406003c03b87011bfe07fc2c0400f801e3944008835d00362f941b2843d01f6261c37280151ebe067c63a8cb504822e4200ac51f1672192419d400f80220d7400d8be5089210f451180c701921624007401180b2011400a851d002202447bd89eb05ca34b40a28af880230d4c00a8077002201642758515038e013c03382ab1bfe0a4c2c04067899e2d52027c059002a004427581c920b617cc6ff403d9ca21f8a00ac361002201146cb80c1128613ac0e4871b0e1603240628e5100b211242de8bf50a8607b2008c0450b7a009c016823e801f001c006d09d1229001e61e806d001e06740038c9d01e213640dc8657000e327464c800d070e327a006c09919360d146dd800710163272003c00f033a001c5e1806d001a2fc409b86430c8a195c30e801104d202bc0db83271a5e2c8c00a806a8023003c0068bf1000e2f0c0828011070a026464d83e3033a022c0368f29065603a464787dd164500366978b23007a306c04781a9193e03a402b80991936003c1f1819d011601b402784d700fa0034223403d964603a40038bc300ae026464d800f07c60674045806d08ea26cc84886510c9a02fc3298269036e0c9c00ac2991d3e323a008cc9f001e06740038bc309ae084c01c8328801f026464d800f07c23262007c00f05ce327c007826b0425003e01e8ca5001e325c0cd8c9f1942026464d808b000e2f0c0278067164600e407488810172186430e826f04ea189432c8c8f002a00440998b8909ba093c72a8c9c80cf00f4652800f192e)))) (q (q (ReplayFast.packedGroup 6 0x38ac2f782610b9e3a5445083a280ff418c1da83f1026501ae15d82b902aa1bb4035808d006614641aa83511ac63f3c7d981151ad208c400b84130aba01fc1f7852f059a0b2c1648b531a0a33dc67f8c61181e32bc074808b07c2054c3f54115884e045422a82cd1c2504560aa82b9057601ac04680330a323ecc1a88d631f9e0d54175807f882615741c880d080d70adc213806b0e823ed4627406b884e055415c82bb1dce00cc22a82cd056e01ac1a884131ac601fc08a406b895a15ec03583671ed626b20aac4af217904ce15d86d7053902a65a380a90b110456509806082033a8c01940e783ba23da052c147057600b405289fc8083315c2cd804081c728345db407586ba41ac0038f671d0e206c3d9800f01ce1e84247801b03b20c1c2e08074818f04cc49f40ad80be064462b883d08d624fa04ed009137621c2020c2c10081004629e86010815001e83585bd06a60d9431480ad0022145c489800680230d941a985bd013a13fc3708010813b0d941a986290b7a063409d4011a0d60d741b0836506a618a405680e3003640fc503800519ae178434587250d8e031c2de84ff0b62107c080809d022a004204ed06b0af219f47f440118b7a0d941a9862909fe16c40568011194e13bc3da401186ba006c008836106ca0d4c31480e320d6408415581ff0b0237fc0a682eb0139040605680c9857a058a008c0c701c60d841b283530c5202b40028010818f0d941a986290b7a153c27d8101073100468358fe906a60d7406483b3018e0d8466b85bd1e9e16245068f57215e006c00885fb1ffe107c2d5844f140e40fc1cf88e70e4a178417586c70d1605b408ac11d088a24c46e7896081c741ac1b283530c5202b482380070b7a00442a7851301c616c2056c19d063a16f40cb836506a618a409d86e1060a41ac1b08cd7000a0d7442b80ad0af20794130801b043e40fc38e868d129a0bcc4bb40ad863a16f41b28353032e1b8442b835d1ff20674314813b06260c14835836119ae00140f980ad0036408446c819f059e34a441f8cc6815b0c4c18e85bd06ca0d4c0cb86e110ae0454314830520d60d8466b800506ba0764056844902aa23640cf81a082ab0d84002835d00be055402f8005127e22dc27183070b8224aa0cec31d0b7a065c08a836506a61b84189830520d6067428a82aa83431c8c69486770e0623220cec29506c2335c002835d0036291481f8d291321065e28b818d8a260042071c601168e14f40718179851e1622003c36506a618a42de851d0a36145c38985b1038a001c17586010626038a007c5bd0a9e0d74364835306ca04040078d4309d60e8c060841882e32b8481f805b13a5019e20c83ed00cd05be6f38340813b2f2c75d809c82d70dbc1ba804d10f105961ca806082b70e3c030413f8d62056c09f4161968a3cda0aac8fb018905462b487c4827f05445198215041e2eea09bc2850f9104d63b98072826737344b54069853601a40da821d0c2619b2096d02f0765049e02d801a824b048441e41238b72070c3b285e1052a0764349900b04c101f62a6807c8243077c03941098ae2126c163410789560f2a05ec01d0ec901ce0848107111e3ee4039889d017a0474442831d1ffe2ecc84d821f0afe20ac45841099f7201cc44e80bd023a2214459805f21360642083cfb900e6227405e811d110a176c15a909b1a7901ce0398107116617f40398107116616ec44280bd023a223c15a85db1f7204240028d27117234f2084c073020e22cc05e84b10ee204a42dd842706ce0d6c2e8806b0c161562083c88f017a04744428fb9114e41b402f889f17be04b4235882480e702f408e88851f72229c039810708f2240c2dd889f000a3bfc45941079f72180408380711165041e4428893017a04747dc88a70b8641b444f812d104a0bac23581b5065a0c1415b805f05ba058205ec0bd095e3be405ecfb9000a041c459889f017a017c2e6870d0d8204847fa8108824322cc02f85cd0e1a1a14442888f104e37340ec812100362b92090c8851166017c44785c51171042622588a2820f227c4428fb9114e17f46b488930d3e1e144124105892e11da077c19b01dd0406281901681ff13ec39740f180622532073c7c10009038e2d7895881ab0e14414407d89f616f42bc8bb100fa0adc1cc40c58b661b8a05cc56d1f0902be2fe828a81533b9c3bb40a585d621aa04ec8351182047c472409986ce006a04bc5fd1f420c7415b895880fb014c28f40758fce1e443e387a5092e1d92036c3a712e900761a4801c80d70d543dc404f963a102a022c05f0b9100c64a580311f720a5c02f892f008224dc24a85d90b66173438686e9009e1ca2020cfb91296175c02084bf00be00c44978923093a0a5c62b4041806224bc020829708ca1b4441e40418082011402d822e808b017c2e6870d0df61a3c484894b0bae128c0208031125e016c02788bf044224f41d285670b22167c0fb82f7078a24fa020cf13008224fc018892f008a20f423285cd0e1a1b047da8ae6808b0104080893e808300c4497849908ba017c4a58c5310ed00c602f8041128a00c44918fb3127e126c03588b700da24242ed804480db01ac7d9816280d700c40208945003616fc3cb81e503ce0fe403582b70dbe13f42d8406b8082251401889231f6624fc24d89090bb612fc022cc5706c2) (q (ReplayFast.packedGroup 6 0x17342e0880d1f722b5400082b7001600d403f89c507b101fe00180610fe6344c3b14035800601d46b187f308ba1f52005c003001601d407a400b909627144274001800200d408085e3024d000665380010016035c19180ba8017060c6538239025e00b45db82e28003329c03f8003008a170440680ab046a0dfc000858d0a71000611d800b000202d4043808b051a305c60e824f03fa309c331820903c502ae00180450b82203405580b7016602d4043808b01b609fc2c38129182e309c60e8209189630b203fc003008a1704406807f022a071c6538fc91b2a286c7d8825301ae036c05d828d0253376429c4115822a178c01a812783061b242184035810e022c042808916f600d46114115800601142e0880d010e022c042808904b204045338b7b184639d46b983b880ff000c02285c1101a179c3b58d9500fe04060c18433096901fe2f58003008a17044068083010e022c042808916f6308c02583c900fe0eda07ac74508d61fca054c0f5100a1e54090800301ea201402f80a9102103d67dc807301ea000c3fd8d130eb20184007880c81eb1ec438686fb02020ac206cc6d50d1e021c04580d9022a2d3c07a41158daa1a3c3ce8b4f01b10406080870d0cea16f404182b71e360c343ca8811021a1dec116811503ce2b8c37c4115824e000a086c085011215bc031824a82031ea4386868f169e00c400140f59da21e7a06cc08701161e1c7688788815b20f45a7884481531d441bc8f0480c7076c039402f9da21f6a001c81901523ee40018163000617f4017902f015a018c72b8e6115ba0c9404180dd010e02243188c2101ea03dc16882cf0d5d018e08080ad000600bc06c8631205e018c7e54101815a000c01780d90c6240bc04181b3098e40c4050874a81b317f456e40ad8bfa000c56e802f205e02b406c8483035a0a4206cd02f0bfa16ec72b81ab1fe60a42056c02f015a17b43b7800501b2120c065810d1df1036681785bb010602140448e571f2639840d586eb052205fc5c582c91f8a04b41b485610b1100be00185fd010e022c044802f15ba308a017c003005e02b62fe85bb031206142f7876f1df20012017c5fd011602140448add1719000e08a8003015a00bc146818301b2115a017d02f01b2000c08a80ad025218c40808fa91be600ba080c1010c6100be6b8802f021a3c5c1d8412981b2000c08a858d1f25036608a80ad025203640d681b1051a181c1a64129822a000c05682e120c6022c0428089171a0a346b8802d0bfa0702001c071015a022c042800302520ba45cb4003822a3fe405680850262000c08a808b01122e3414682f9010e022c04280891cae2ecc259857f1706054c39f873b08fa1d220a9c08b010a2e7a098c0ad0b76022c042808902522e3414682fb05f208ac09885fd0a020aca098c129015a0a340c3808b010a02245c682f9045a16ec04186f9026200143b785fd0bdd04a67fc81158b76009400285fd0ede3fca056c5bb014e02b42fe81151fe61dbc0bd8004822b04542fe80ad014e021c04580890252054c75582552062308a0a9c005010e02240aa81530f7e1e7c4d8878882a7021c04585d902a63b420aac08701121ef43ce89b10f0d054e2da86d902a63f7c3c141538db61a4c36c85b5169e3f7c3cc4129822a17f40538087011604a43d187f30fca1e345d08b4f0ede1a4475586d91da21f52094c115015a029c40782ed0bfa021c0458089206207046114115a00202b62fe80ac8203060c2dd8f9508b21f3406c86ea815b06140c480a70b7617bc12a80ad020200143b741019e0e3fe2056c08b0112311c660876f000a136c78387c3092e1f82054cd69103101b62e1801480d7170c02f8f0301e1019e6f78266806700a40138100805700cc15f90be804b009402984270b7e04cc73b80259ac604cc08a806b084e16fc0a9835b18a20474257812906c60d44033802b00663ecc56a8f510fbe3ffc42b80a9012a00940aa806d015a158c48e86f7137901b642b87df1446270c4f08a1e804b215c3ef8db900be352401289c30e4634f435a82b500da0efa0aac8570fbe0552054cfff04ca179425a818e805700ac2d8406782a6109c1b18c51025201ac2df856112f6109c2e580a9026601ac362802b02a60d6c21385bf095e13347a880670fb20d3c6af8185098a27ea033c42708aa16fc0a9806b084e02a409986c5005613347a88f1b095e04540c188f10aae0d6c42f8fb300cd02a60a984270b7e182c2668153019a033c0544153895e109c22681530af604cc03584270b7e05b47928ee282db054c2bd8133022a15547d980d10826110c1c941539ea62764099806b084e16fc0a380511c6e0dcc19a8032822b0454099c57900d61b1428b89d90e3104566b184af1df2109c85e806b1ad216fc71b90ab12f61b7c7a881e91dc604542f285d107361d3403584270b7e12bc85e8ef91c6e3fb46b490ab12f61b7c7a881e9022a17942e8845505a20bf43628d5f13ae1eac29d87df03a213cc08e813304be353442b815302ab24fc0aa896a82a7215c3ef815302aa247420788ab0e7207d20aacdcf056a1a2469e86f31335054e42b87df12a6103c4b8413380d6109c2df84af217a3be47f68d69215625ec22a82d1025215843e98bff1765045625785bf1fda109c77c90ab217a01ac71b8d6912f61b7c7a881e91dc6) (ReplayFast.packedGroup 6 0x342e1802f010e01a42a540879f720014001870d0d8200bc5e8808b00be021c62b408b8bb216642eb89db126a110443040878b8603c434c89bb11b900be7dc8005010e022c2ee802e8117000c38685b311f9021e0438fb900061c34342805f000a016c00d81d9004e0102043cfb900061c34342805f000a021c02d801b03b201f6013807c810f215c7dc8005005f000c386805f0b8616cc37480f10fbe1a6401785c512bd01f62d986e9010e1d72013c4bf1b9a1c9a008c4950b450036300800d011602841898133163a0044865808f004e01f2050c31f0019022e00682f101161cb442b8313168e3d0c03a857706ce0284172875a8143001402f85c31096315c04e80f08027004c22e9008813f404c225900881170bc4006801b0e5a3df46b98afd1f5a432c065807d095e0804216407d801a006c79b80c304ae062a035c5f907e617da027c1d7031d003617886010a7a0c4c7d68b47009e3d6c2608fbd098601ac383800d0409013e03e90cb062614f43008ea3009d01f603e8fad21962d1c189853d05e21804102816309623e6419f806b001b12c4704800d091602846f080ca80fb2d1c17890c9004a058c69090cb168e0c4c3008ea3067e382434b80f7050d01b67c1816a80d70a1404f402b8bb23a4a007c2b70b7a003c4f28bf4801f15e401581e7028200ac0f3801b001e1b54035859d200202bc0b989b913e2345c4ef406b843e00ac0f3801b13b61bec035402b80da3a1c015871b09e60adc4ed86fb02fa0c0c10f806b80d620b4002807d0b72274203ec91b129602e4492406d9d0e00ac38d84fd09fe003c2e1811b014900ae15b8e870b7a00ac00d81e5027500ae00786fb0daa0adc74385bd0b6201b42dc808b137227c42eb807d13be10dc21a81810055022e15b8e870b7a0bb409d407d8ada3792036c5bd0b62107c498891b1256252c17684f901e6249468b80b902e6247a007ce8700d2003c03e8930801f01a427d82b70af216f42dc800f03ce03fc3ab875513e2258c02685d70dd23afc002400f856e003c27d8e870b7a0e62035c9b913e202e44ef4069801e13ec15b8e870b7a02a409d4045833609bc077865900d100c61fc800f83ca055a001c0031f66000c012805f0b9a01142e0803100da432c437800f134623bc03a806b1415003e01880030b7e003c02f85cd219621bc213860b01161334068408b884e16fc203400f808a170402f85cd000600c403690cb004a1fdc045800f02e901b60188003004a017c2e6846700c201d41ad82048063017c2e6803100ea0bd46b180028063000c012806c80073ee402f85cd0062000c1ec403180be17347dc8005006202ac22e8a0f00be173422e80730c422852055c031000a27a402f80730c4227ba054c1e706d6006a001c0ab015216f42bc80030d920d4c4f6851481573ee4054805f0b9a170c1ec8075002902a68658f4300be24642e6408b8eea01ac3fa4087818a163c2cd867a80030004705407f80023332034c001017d005e0d581ad1cad001e6b48985126e17f4451801711d2076c3c28863000e00d44fc908b00d100d625e881e802f24dc3c28863002e28042fe802513ba1a7c08389f8802f005c01a84911ec2001201ac937000e005c4ee803513f236bc431846302420b1201ac007006a15240394035926e005c4ee800708b6141c01a83390b6e23a417080ec806b165c2ee82d6802f17f48428d69130a3ecc4fc893717ca14ec00388631146077c034802511d1001e0038a0900c2005c49b86c3140641ac50088a31f7a259c432838301d9005e00b906b1401005e6b489f9006a27744c285fd002e24da01acbe50a7624dc45181df130a141c1ad802513820aac0f587f114fa042200bcd350d3e0ba44314007806a0184003893700be3ef486589f9140a228c431807508d607545004007800e24dc300831f2196280443188a300d626fc4dd88e907a22772003c9671f72005c4e089f909361fbc49b81d90eca001c076403580fe021c030866112ce24dc045803501d9022e4e089f909361d940ec801b140224e4039408780fe021c49b89670152017c01289dd0b8a11740a1408786ba018203fc08b010e016c045808701a21fbc15b90011ffe08b4115807e8117022c054c05f0111022e04385bd0aee0f5c0b14087810e018401a806c811324dc4748f031401021e03080871f7a017c50089f913820a2401289dc810f3ef403a408585c6059c0c9407f864205f41af40358cc201d2017c11f0b41002e1c3806080070d7400d400190220004001805f1e0a1bf43788bf280032014005880d00021c3437d8675011602244088795021a13e43bd85670ada016c3e5400b80021c3400588050d1e00d403f9001056e3db420f86d5010e022c01784b3090211fc3f64083845a0fe2017c2b71eda020c36a868f139a03241fc802e80ff000c05483270b8602b40428f6d05d6271c653807e810b13ec15c8ad9000602a419385c305d601fe0438085011230845c5818518862f1c7288159165d00d627d85bd0d1e021c0428089063a0c8c05680351eda05dc73f82c9171630840c28e5112a900d61918325063a00d421780d8806b000c05483270b86021c0448099202236541758c20805f021c04587db0f2a3b445a787ed17561ea2005c0010e1a05146b18be10daa021c045802f0fd90006001805f008a))) (q (q (ReplayFast.packedGroup 6 0x11430e8a810cb212ec8478a8a806f013403480550002019c043809b013a2a0c523803700fd02761c2803b00f21864312807f1c92293203fc5bd0b7601fc307409b80aa000400885bd0b762a8453d8219007601fc763408b809a01a402a800100ce00fc037838500220eec20283cf010e022c5508a7b043219e2045c0870436022c5418a47006e197a045c03b00f21864312809b149a183c29085230b12294a026c06900ce0e1402a8011009a0eec1e183cf150a2a8c0458a4e809b01a402a800100ce00fc0378385091e00442de85bf013a03e458a804d15762a145518377007601e41a186170c3a1a9c32c8fe315920fb420c80dd09a606546028a72813b01a402a800100ce0e140438011010a2a145518a4f042e3ab46f18e48810b17ac2de85bf068e0212034c001007e01bc2f585bd0b7e01a451e8347162a0f0c042c96f032501be29d85a5051e14c468f406980d200040088a3500aa28c410b8085091e17ac2f1806f01f2395420c80dd0476134c51784ed037606cc51c406f80ce28ec02a8a31002228d41c280010b7a16ec5148e490c4e36ec03f90a280d3019c51d8345010a01545188011146a00fc1c2800107760f3c514809b0c4e36ec79090a3148614840bc406780d2000202ecd1f000100fe000853b0b7a16942dd8018800300fc02e8001007e0154033839b00dd01e610a908080df0e140088aa9151a2b0410a80eb007601bc30b86a7214640645634067800200fc1c28055002217ac2f185e9013a2aa45468ac1042a03ac01d83c10cbe01e4563805100cd02762908858810b169c1f58450800300042d3845505a228da01fc0550b7a16ec2ae8a41151a027c566400180aa00fc000839b1519000601f800107362902000c03f070a00442de85e30b7600ec0008aa1156a0854075806f0c3e1a0419f808514e1000601f839b00022ae202ec39b159900fe02a85bd0b76018404e823700aa00442de85bf013e28d451c8a3b04de01741b783c3079e0eec51e8a2907c200fc07282430c22066c517409f80c200442de85bb0b7e17a41c78aa106de0f3c10a83bb04ce293412187110296035204eca3115060e3c5444091878201e2045c215054e026a043c01101d603845244085853e08ec00a4001948200ec0088aa9042a09bc53b819b00020f845638b151af22942000ca4100222aa40758001071e2b3203fc521110d01f62a381ea80d316f42dd852e80cf16f42df834707860dda02ac053002216f42df85e903d608c47608377079e019a027c21b00e5006629a88868023021400c805500fa013c03f81470292051419380110a4216f42d285bb0b7e169c22890410aba0e1404380690782022c4a18a54811700ec0458a6b152a057c0cd8dc0811706fc10581f9016203a473e8a7080d329d454b8ab7151203a413c8068810f16f47b5870703d5021603e80110b4a14d200cc5a900fa013c16d807f029200442d285a70a7211441429041010a03ec714801921e9021603f8147028a16fc51f83c1128628aa027c07f00aa0cc40278a3701f64072027c055061a0cc403f8147028a29bc2f585bb0b7e2ac452c815f009221d424f804e80ff01f402a85a91bd20b7a03ec5a708aa0b6402a85e305a60cf2035c5a708aa05a480e40558b5216ec02a828305023fa202ac0110b7a16ec00a8e9f1c8a1f4411d80550a4216ec2df85a7070a34b417588cb149629bc5578aad07b604e41c08a630d52051c312894317b2295a02ac0610aba14bc42d40118b7a16ec2ab8010808317ac2f18a10802316f42dd888700822acc19885e3163a010402a807d15660cc400885e300d61c1a03ec5bd0b76200a020c0110b7a16ec4438df315660bac0a5814514ca29dc0cc813d0c8a187403e82850e621f447228041148229441c2864080fb178c56785f70bea0eac167841d0b022a6456580df04f60f7c03f4069837e082c7328eac80ab16fc00740118bd616f42d485bb0b7e024404980cd019e123c7ae8ffd144e2a6c56385891ec62b3c2af8809102a1f5c4a587a70fd220042e082b50021010642d8060805f03341594027917624fa008c4210021004e18e8fe8801f000c3868fb9000a00342d9801300aa016c013800f06222742013c0550026016c00d81d900061c34342805f1f7200140178bd1018e009c22e8040805f0154009805b00360764001870d0d0a017c7dc800500fa0c7402a801300b6006c0f2802f1f723ffc15b80690b8e4264129828b040e179c042405580263ee40438bd100aa1f7c7dc800500061c342d9907b0dd101567dc8013010e3ffc116909917a240040be82b706423a1c001870d0d8200142d9835f01a2015483d808b013a3b4c4f7409d8d821bbc83f8f331409022e4f1846113f101567dc8013010e3a1c7ff9099056e0c84800817d045a0d7c5e880030e1a00142e185b320fa268404586e919120154500408b93ce01544ff40878b86021c04580f100be27a44b8809d141d022e043805f0b861e0404580f10ad627bc50a8973013b11742e2408b80061c340029032810f000c386805f000a16cc3ef81a70c6a1ba2009cfb902c61e047dc85b3000a000c38686e91f72000c3868013005e1b04154809e805f3ee4017816300061c3400285c3010e03c4001870d0d82017c04e8c570b320c44220846c810f001412d8013104e08a2017cfb91232) (ReplayFast.packedGroup 6 0x56155811d091e1e5c0d28509034a219c3a740119df204740128011000603c401c8f348027004c00a856d0021004e05485d9092212bc66b871d0da6004c00a807d020a004200ac4b1010d004e258802b0966004c00a84af015200c442a807c802b12ac04140138956004c03a80028027124405485d90bce17e418285ed0026141c045801501e2048c03f400980121cb2018c0af00f9004e004805f02c500260098003002240047ff81730156087c00480310bce12bc77484b3008900c60098003002240040b980ab1ffe087c0048031007a01042bf8cb1096600940224031801240040558173063a004c001801109ee17940188ee8808b15ac02d40099ffe08b4115821f200205f415b83211d0e0c74009857b014e01bc1af804500b20024036405d815e215202dc06501420222004c05f204e004c001801105de001400481cd0bf500260278607001205f4211807b00f101062ff8013000600442b584f70b6a02ac04289a6806317dc259857f0165004e2bc8013008202a40488d88802715e402f80f100b6006c05a8091016e004c15b8ee91ffe32c4190821f00ba02542c28757006201141d6840c80bb15fc04285b90f260042009c57900be004c84c83188027079c0f280b5012202dc00984fb056e0172009c1e5040e0adc00940b78af2030406683011b120aba048c0f10b72004402d84b3016e3b9c05d8090816f02e425980f10b72004405b80bb9a4a01f205cc57900be3aac1b683590be2032436f40b780b6021a05ac0ab200102ce23d8086814b0d441aa8412801b0034052844c810b124c24b808480c30e2c03040b18a920182057c45b00c102b62398d70800f123400340ab8302001a054c4a5000d0296250800680e310bc0034035806a01c2050c4970b15027e46181db1115027626380068007000c50f409b800621d204cc003099502560018a228123000c3e7408b80062642044c0031371021e00189d4810b000c4e540838006286203fc00312ed01f600189f28057000c81f401b800605c2008c0031449003e00188fe801b10a40034003801e000c2e1800d004a0052001c01b001e00342e1801100060262008c2b7063a3a1c17f817d108e004472e82328007076400780030e1a1a147d980c68037003c012800d0b860054001870f001e16cc03e801b11f61cf4015407d86ce003a03dc12b116901e60be8942805700ac003404380d2010a03bc2a50ec901be74382b7008a10fa018ce87056e00c47b6406b9f6a001a000c001200901a600087f880cf0004212405f80021f1202ec00102750166000873480af0004295405580021c7a027c0011a4d0136000810e808f00040e74045800238da020c001169900fe00081ca807b00042f7403b800216c201bc0011d5216c2011c00100a639a200cc46900c1001e0038a050046282400c805b00061c342d985d7138215b437480251091008e50480030e1a1bbc02f8a0517e6280200cc93720f628242d9901300061c34374868500be022400c8163000a259c4108098803323a4031800114122814001870d0df61a141608dcd0b3e05444b3401180020adc7ff80830b6100060118011003200042f585bd0bc616ec2df85a7073e3d044438ab31c7a367c0a640238b7a16ec365852f0046000401d807b002217ac2f185e9012100462de85bb00221d84365801180020e7c2dd8acd0b7a221c00c8011154e2b3400085a50a660164544821700e5006600085eb0b7e00f400c80010b4e367a00cc019006e00fc000807700d500fe55885bb0b7e053201bc019000200dc01dc0010bd616f42df85e9008e0dbc1ba8347177e0f5201bc0fd072d006600c85eb0bc613c200cc0010b7a16942dd802307422acc00c800100460e84559848f051e010420440238b7a16ec2ae85bb0b7a160a000c073006e17a400885bd0002008c0f58263046216fc0538b20806f00dc0e380531d8100de0008073004700dc0118a31041e29e2011c215004500de0088a3514f6082c5484001802216f42dd85e90002155c4438f5714822aa401b803b151a098410a887c807700442de85e9038a01f201bc5bd047607ac0088aa9151a08f454d40018b7a16ec00081eb006e28c401cc0f100e607740884037800200fc2de81eb0b4e01cc10a8ddd14fd00062d380011bba28da000c03f000201cc10a80371505000601f80390a42000400885e9008a14b4565885b006e099c5468b15007601e40268ac6808b00fc29080010b7a16942dd85310aba0e1400885e9006e099c58a8045150e2b0c01d88db00f101160228a8f159200ec03c804d9c623842022c27100e608545428a7f17f20b3c1698a810346297201fc0390a4200040088aa9154a28d42968aa1155601145248a9d059e0b4c54f8a6104fa068c5fc803e808b004401b85bd0bc616ec2f4809504ce05bc00a4039806e004401c8a3514f60864039403f962a2a8a01cc04f00e6085c518803780a63bca000c037007200045624039962a0f0c0424001806e28fc0088aa700aa2a2401d8abd0002183c290805c806f0044034804d006e026c0748a6c806f015401b800100ce16f42df808b1c820134034803f00de0e142478039007601e403f861d0cb218ac07c85bf1286052c5388211211e2ad425d8abe807303ac07c805700de0e1424785bf15060f8403f803914aa250c0a58a690cd6)) (q (ReplayFast.packedGroup 5 0xfc006801b0052013c0039075003e14140238fb9000a047450e804308da0022021c013001a006c003802b0052013c0218025007e058403986b1143a41d400f8505008e3ee4002811d006614ec3c0805f00b612dc02e400d802600ac003800d006501460078932807f004c167803300620a3c2968029056500ee009809d00e20142017c003001e062a013c01300a600a401f806103de009c28b835300760154164802e807b000c01e40019f7203e40258419008a0002030cddd002500d600b80350159017e1c480e680bb24fc22f892880b72b4416384f51291016608c81170075009e0138fa2804302bc42e4015802a05940308c5a8017008400586b080432074069815b0041014601b82c90075003612685130019000e09b8002802f005c001404f8aa2000a026c12d0005011e04b8002806b00d4001400f801e3912022c2e1000501060078df2807b003c74f4039a0f2000a01bce57000500ce5f2800280632ecc001402b85d2000a014c5fd0005009e2a68002804b003c15540238aa6000a00ec04f032600f40518f1e803741ac001401982be05745da40139c26000a005c00b01a5003e6b48002801b01344a14009907a007425b4003800e006c03e8003001a03c4004807f00ee03c403e800d00361d940788063001d0036002849500d5000e00980190bb600ac0788003001a01f4150809b013a01c477a400d8006004c26980f10032026401585db056a34f408e800c8007004c26980f10032026401585db056a3cfc003807d00ba008c09080028047004c26980748027020c01180131ec1008e7a180828033002403f4015961e2c340058b0a8023040c0f740079ac6001c796836d06b200cc2164007895e00942138ef9023a00446b180150032023c01480930ef2001c6ae8fb30bb21d1c6b487af0f1e02343fa81b5092609143a98b7e803300448388015128a005477c80111ac635a408e80251f66058c00c82ab0f36009c0f58c7a80333ecc213802500463be40088d6302c600546b4811d05561e6c0138c750b9e00dc01e850b0031009e3cd83330c8e00740da8247013d00662ac835b0af900562138011002a13cc01384f70032252a013c53b006e175200cc0150b3e3be408e802505861a2437984f7143a13a42884015804a07ac7d98ef9002235a421382ab002a358c01880190a160d2c2828047004e110c2ac8134804f3ecc012803102c6241c0fd835b004e077456f4027927e126c4914019884e00642ba803a8033358c41e893f1df20144213801900760ae43148453014a009c18d8cea8063009477c80111ad207ac00a811d00e6077c0d28f350a7602c429f83171441) (ReplayFast.packedGroup 4 0x3002a0002001c00d001200cc01480250082000c007802f21d6007405480ad005a016408589ac800300cc0058e59002600ac000883d001a211400581d91b9a3ee40038073007e00cc02280050046104c1fd881d00423ee4434400580263ee400380050056000441e85b9003d002e0098fb9000e00140158001107a003442285b900220114005801b003e3734092886c80170044022803f00e63ee4209800a80233cb401f8073001200cc00880230a2600ec0058fb90826395401a818a8023004c7dc8007000a00340158001108a20f441980bc8003004c019802b0002004400ac01300561eac019401180123e7c01f814f002e00bc0c58011027e01ca008c01305a200dc166804b028e019c008400180e61eac0098001001200fc0a7801905a2005c01b802f03ea00c401380148003004c004803f006600ac040803d029e07d41688017007200dc0c5844f0001006662f80191619005e0098017001a0b440898fc7006d00c6227875e803f004c006802b108a176c4298686801b00fc01982b7063a011c01c80310b56015c5758ffe8013004c003802b001a006c0b08029009e007c83a803f0a0a01a4023804903820024022825f009a0994001805101c60aca004c0130056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25105 : (runProg 6 (evenMask 217) (s25105,get4 s25105 0) p25105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h90 h91 h94 h98 h99 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25105 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4680 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z956,(R (R Z5825 u56 56) u120 120),Z956,Z956⟩,⟨(R Z2053 u56 56),(R Z7255 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R Z192 u84 84),(R (R Z5075 u84 84) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1161 71),Z6366,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2334,(R (R Z7527 u28 28) u108 108),Z2334,Z2334⟩,Z3550⟩,⟨⟨(R Z386 u80 80),(R Z5330 u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6767,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),(R (R Z7828 u99 99) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3821⟩,⟨⟨(R u78 Z635 78),(R (R Z5614 u56 56) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1790 u43 43),(R (R Z6939 u80 80) u99 99),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z2850 u56 56) u63 63),(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4756 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1032,Z1032⟩,⟨(R u57 Z2089 57),(R Z7333 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359⟩,⟨⟨(R u78 Z288 78),(R Z5165 u84 84),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1205 u56 56),(R Z6506 u99 99),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u126 Z2380 126),(R Z7594 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3616⟩,⟨⟨(R Z461 u14 14),(R (R Z5369 u90 90) u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u127 Z1595 127),Z6807,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2613,Z3875⟩,⟨⟨(R u7 Z719 7),Z5687,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1863,(R Z7031 u108 108),Z1863,Z1863⟩,(R u57 Z2947 57),Z4392⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4819,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z6022,Z1082,Z1082⟩,⟨Z2159,(R (R Z7419 u80 80) u108 108),Z2159,Z2159⟩,Z3424⟩,⟨⟨(R u71 Z318 71),(R Z5206 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6646 u99 99),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u127 Z2435 127),(R Z7674 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3708⟩,⟨⟨(R u91 Z522 91),(R Z5401 u90 90),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z6844 u28 28) u108 108),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,Z2674,Z4022⟩,⟨⟨(R u1 Z817 1),(R (R Z5729 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1950 u34 34),Z7096,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u57 Z3020 57),Z4524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4879 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u94 94),Z6190,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2256,(R Z7481 u80 80),Z2256,Z2256⟩,Z3498⟩,⟨⟨(R u7 Z335 7),(R Z5273 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u91 Z1392 91) u123 123),Z6737,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2477 u64 64),(R (R Z7749 u28 28) u99 99),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3756⟩,⟨⟨(R Z569 u28 28),Z5549,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u98 Z1752 98),Z6888,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2740,(R Z4162 u84 84)⟩,⟨⟨Z882,Z5768,Z882,Z882⟩,⟨(R u7 Z1990 7),(R (R Z7192 u28 28) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4696 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,(R (R Z5835 u56 56) u120 120),Z971,Z971⟩,⟨Z2061,(R Z7276 u99 99),Z2061,Z2061⟩,Z3317⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5108 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z6386 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2344 u125 125),(R Z7561 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3568⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1578 u27 27) u63 63),(R (R Z6783 u28 28) u80 80),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R Z2581 u34 34),(R Z7838 u108 108),(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3833⟩,⟨⟨(R u78 Z687 78),Z5633,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1824,(R Z6961 u28 28),Z1824,Z1824⟩,(R (R Z2874 u117 117) u120 120),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4772,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1050,Z5954,Z1050,Z1050⟩,⟨(R u121 Z2115 121),(R (R Z7358 u28 28) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3378⟩,⟨⟨Z296,(R Z5176 u84 84),Z296,Z296⟩,⟨(R Z1229 u84 84),Z6526,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2388 126),(R (R Z7614 u99 99) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3644⟩,⟨⟨(R u78 Z473 78),(R Z5376 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1614,(R Z6814 u108 108),Z1614,Z1614⟩,Z2632,Z3879⟩,⟨⟨(R u71 Z742 71),Z5696,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1885,(R Z7043 u28 28),Z1885,Z1885⟩,(R u121 Z2953 121),(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4835 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1098 u30 30),Z6058,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u98 Z2171 98),(R (R Z7437 u80 80) u99 99),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3430⟩,⟨⟨(R u71 Z322 71),Z5245,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1368 91),Z6670,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u107 Z2440 107),(R (R Z7693 u28 28) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3715⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z6864 u99 99),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2682,(R Z4035 u117 117)⟩,⟨⟨(R u65 Z845 65),(R (R Z5735 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,Z7126,Z1959,Z1959⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4542 u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,(R (R Z4886 u56 56) u120 120),Z161,Z161⟩,⟨Z1129,(R Z6294 u80 80),Z1129,Z1129⟩,⟨Z2260,(R Z7491 u28 28),Z2260,Z2260⟩,Z3505⟩,⟨⟨(R u7 Z339 7),(R (R Z5289 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1430 91),(R Z6744 u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2488,(R Z7757 u28 28),Z2488,Z2488⟩,Z3763⟩,⟨⟨Z580,Z5564,Z580,Z580⟩,⟨(R u98 Z1756 98),Z6892,(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2772,(R Z4172 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5776 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R Z7200 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3204 126),(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z977,Z5841,Z977,Z977⟩,⟨Z2074,(R Z7288 u108 108),Z2074,Z2074⟩,Z3328⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5121 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),Z6406,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2348,(R Z7581 u99 99),Z2348,Z2348⟩,Z3595⟩,⟨⟨(R u65 Z422 65),(R Z5352 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1584 91),Z6793,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2586 u34 34),Z3861⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5650 u56 56) u120 120),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1828,(R Z6982 u28 28),Z1828,Z1828⟩,(R u57 Z2939 57),(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,Z5974,Z1070,Z1070⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7393 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3385⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z6554 u28 28) u108 108),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7627 u108 108),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3651⟩,⟨⟨(R u78 Z484 78),(R Z5380 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1637,(R Z6829 u28 28),Z1637,Z1637⟩,(R (R Z2660 u99 99) u123 123),(R Z3978 u84 84)⟩,⟨⟨(R u71 Z749 71),Z5709,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1919,(R (R Z7072 u28 28) u80 80),Z1919,Z1919⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4846 u56 56) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1106,Z6094,Z1106,Z1106⟩,⟨(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R Z7448 u28 28) u80 80),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123)⟩,Z3446⟩,⟨⟨(R u71 Z327 71),Z5258,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1373 91),Z6713,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7721,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3732⟩,⟨⟨Z550,(R (R Z5529 u56 56) u120 120),Z550,Z550⟩,⟨(R u98 Z1740 98),(R Z6874 u108 108),(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2700,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1968 98),(R (R Z7154 u99 99) u108 108),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R (R Z3118 u108 108) u123 123),Z4562⟩⟩,⟨⟨⟨Z165,(R (R (R Z4898 u56 56) u117 117) u120 120),Z165,Z165⟩,⟨(R u7 Z1139 7),(R (R Z6322 u80 80) u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2267 u43 43),Z7500,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3519⟩,⟨⟨(R u7 Z343 7),(R Z5294 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1464,Z6750,Z1464,Z1464⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z7768 u28 28),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3778⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5574 u56 56) u120 120),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u98 Z1760 98),(R Z6897 u108 108),(R u98 Z1760 98),(R u98 Z1760 98)⟩,(R u62 Z2789 62),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z915 u90 90),(R Z5784 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2019 71),(R Z7217 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z3247 127),Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4723 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,(R (R Z5850 u56 56) u120 120),Z986,Z986⟩,⟨(R Z2080 u120 120),Z7320,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3352⟩,⟨⟨(R Z269 u14 14),(R Z5140 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1187,Z6442,Z1187,Z1187⟩,⟨(R u62 Z2360 62),(R (R Z7590 u28 28) u99 99),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3610⟩,⟨⟨(R u65 Z431 65),(R Z5361 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1590 91),Z6801,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u98 Z2598 98),Z3866⟩,⟨⟨(R u7 Z710 7),Z5665,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1838,(R (R Z6997 u28 28) u108 108),Z1838,Z1838⟩,(R u57 Z2943 57),Z4379⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4792 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u117 117),Z5994,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2136,(R (R Z7407 u80 80) u108 108),Z2136,Z2136⟩,Z3413⟩,⟨⟨(R u7 Z314 7),(R Z5201 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6594,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u127 Z2430 127),(R (R Z7645 u28 28) u99 99),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3690⟩,⟨⟨(R Z515 u43 43),(R Z5397 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6837,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R (R Z2665 u99 99) u123 123),Z4004⟩,⟨⟨(R Z780 u14 14),Z5715,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1923 u117 117),(R Z7080 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4502 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R Z6142 u99 99),Z1115,Z1115⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R Z7469 u80 80) u99 99),(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,Z3472⟩,⟨⟨(R u71 Z331 71),Z5266,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1384 91),Z6731,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2463,(R Z7728 u108 108),Z2463,Z2463⟩,Z3739⟩,⟨⟨Z557,Z5540,Z557,Z557⟩,⟨(R u98 Z1746 98),Z6884,(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R (R Z2715 u84 84) u120 120),(R Z4142 u84 84)⟩,⟨⟨Z864,Z5762,Z864,Z864⟩,⟨(R u7 Z1981 7),(R Z7167 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5066 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1146 7),Z6350,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2318,(R Z7518 u108 108),Z2318,Z2318⟩,Z3545⟩,⟨⟨(R u71 Z364 71),Z5301,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1487,(R Z6757 u99 99),Z1487,Z1487⟩,⟨(R u57 Z2518 57),(R Z7792 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3801⟩,⟨⟨(R Z621 u14 14),(R (R Z5595 u56 56) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u98 Z1764 98),Z6915,(R u98 Z1764 98),(R u98 Z1764 98)⟩,(R u126 Z2816 126),Z4232⟩,⟨⟨(R Z941 u27 27),(R (R Z5820 u56 56) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2035,(R Z7241 u99 99),Z2035,Z2035⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R Z4662 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4682 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z958 91),(R (R Z5829 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2055 u56 56),Z7263,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3302 126)⟩,⟨⟨Z194,(R (R Z5081 u84 84) u90 90),Z194,Z194⟩,⟨(R u71 Z1163 71),(R Z6374 u99 99),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2336,(R Z7529 u28 28),Z2336,Z2336⟩,Z3563⟩,⟨⟨Z387,(R Z5332 u90 90),Z387,Z387⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6779 u80 80),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),(R Z7832 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨Z651,(R Z5628 u117 117),Z651,Z651⟩,⟨(R Z1791 u43 43),(R Z6940 u80 80),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z2851 u63 63),(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4762 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R (R Z5866 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u57 Z2091 57),Z7337,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3372⟩,⟨⟨(R u78 Z290 78),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1207 u56 56),Z6510,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u126 Z2382 126),(R Z7595 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3619⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z6808 u28 28),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,Z2619,Z3876⟩,⟨⟨(R u7 Z722 7),Z5688,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z7038 u80 80),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,(R u57 Z2948 57),Z4399⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4822 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,Z6026,Z1088,Z1088⟩,⟨(R Z2160 u34 34),(R (R Z7424 u28 28) u80 80),(R Z2160 u34 34),(R Z2160 u34 34)⟩,Z3425⟩,⟨⟨(R u71 Z319 71),Z5229,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6654,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u127 Z2437 127),Z7676,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3710⟩,⟨⟨(R u91 Z525 91),(R (R Z5404 u90 90) u117 117),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1659,(R Z6846 u28 28),Z1659,Z1659⟩,Z2675,Z4024⟩,⟨⟨(R u1 Z823 1),Z5730,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1951 98),(R Z7097 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3071,Z4527⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4880 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),(R Z6194 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2257,(R (R Z7484 u80 80) u108 108),Z2257,Z2257⟩,Z3500⟩,⟨⟨(R u7 Z336 7),(R (R Z5274 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z6738 u28 28),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2479 u64 64),(R (R (R Z7750 u28 28) u99 99) u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3759⟩,⟨⟨(R Z571 u28 28),Z5559,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u98 Z1753 98),Z6889,(R u98 Z1753 98),(R u98 Z1753 98)⟩,Z2741,(R Z4167 u84 84)⟩,⟨⟨Z887,(R (R Z5771 u56 56) u120 120),Z887,Z887⟩,⟨(R u7 Z1992 7),(R (R Z7195 u80 80) u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3200 126),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4698 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,Z5838,Z973,Z973⟩,⟨Z2067,Z7281,Z2067,Z2067⟩,Z3318⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5109 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z6390,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2345 u125 125),Z7566,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3570⟩,⟨⟨(R u65 Z415 65),(R Z5344 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R Z6786 u80 80) u99 99),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2582,(R Z7843 u108 108),Z2582,Z2582⟩,Z3854⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R Z5635 u56 56) u120 120),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1825,(R Z6972 u28 28),Z1825,Z1825⟩,(R u57 Z2935 57),(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,Z5958,Z1051,Z1051⟩,⟨(R u121 Z2117 121),(R Z7360 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6530,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7616 u99 99),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3645⟩,⟨⟨(R u78 Z477 78),(R Z5377 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6816,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2640,Z3881⟩,⟨⟨(R u71 Z745 71),(R (R Z5699 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1897,(R Z7049 u108 108),Z1897,Z1897⟩,(R u121 Z2961 121),Z4414⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4839,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R Z6062 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u98 Z2180 98),(R (R Z7440 u80 80) u108 108),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3437⟩,⟨⟨(R u71 Z324 71),Z5248,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1369 91),Z6682,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u127 Z2441 127),(R Z7695 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3725⟩,⟨⟨Z546,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z546,Z546⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z6865 u99 99) u108 108),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2686,(R (R Z4038 u56 56) u120 120)⟩,⟨⟨(R u65 Z847 65),Z5736,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1961 98),(R (R Z7133 u28 28) u108 108),(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨⟨Z162,(R Z4890 u117 117),Z162,Z162⟩,⟨(R u7 Z1132 7),(R Z6298 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2261,(R Z7494 u99 99),Z2261,Z2261⟩,Z3506⟩,⟨⟨(R u7 Z340 7),Z5290,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6745,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2501 u108 108),(R (R Z7759 u28 28) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3764⟩,⟨⟨Z586,(R (R Z5569 u56 56) u120 120),Z586,Z586⟩,⟨(R u98 Z1757 98),(R Z6894 u99 99),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u62 Z2777 62),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5777,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z7204,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3205 126),(R (R Z4638 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,(R (R Z5844 u56 56) u120 120),Z980,Z980⟩,⟨(R Z2077 u120 120),(R Z7295 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3333⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1177,(R Z6410 u28 28),Z1177,Z1177⟩,⟨(R u62 Z2351 62),(R Z7584 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3596⟩,⟨⟨(R u65 Z424 65),(R Z5356 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z6795,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,(R u98 Z2589 98),Z3862⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z5653,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1835,Z6990,Z1835,Z1835⟩,(R u57 Z2940 57),(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4781 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),Z5978,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7398 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3386⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1235,(R Z6562 u28 28),Z1235,Z1235⟩,⟨Z2401,Z7632,Z2401,Z2401⟩,Z3663⟩,⟨⟨(R Z490 u90 90),(R Z5390 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1639,(R Z6832 u99 99),Z1639,Z1639⟩,(R Z2661 u123 123),(R Z3986 u90 90)⟩,⟨⟨(R u71 Z751 71),Z5710,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1920 u117 117),(R (R Z7075 u80 80) u99 99),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u62 (R u57 Z2966 57) 62),Z4474⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4856 u56 56) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1108,Z6098,Z1108,Z1108⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R Z7449 u28 28) u80 80) u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3469⟩,⟨⟨(R u71 Z328 71),Z5260,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1375 91),(R Z6721 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2454,(R Z7723 u108 108),Z2454,Z2454⟩,Z3733⟩,⟨⟨Z551,Z5534,Z551,Z551⟩,⟨(R u98 Z1741 98),Z6876,(R u98 Z1741 98),(R u98 Z1741 98)⟩,Z2706,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5748 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1969 98),(R Z7156 u99 99),(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R (R Z3120 u108 108) u123 123),Z4565⟩⟩,⟨⟨⟨Z166,(R Z4899 u117 117),Z166,Z166⟩,⟨(R u7 Z1141 7),(R Z6326 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,Z7510,Z2295,Z2295⟩,Z3524⟩,⟨⟨(R u7 Z344 7),(R (R Z5295 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1469 u30 30),Z6751,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2507,(R Z7780 u99 99),Z2507,Z2507⟩,Z3780⟩,⟨⟨Z599,(R (R (R Z5581 u56 56) u117 117) u120 120),Z599,Z599⟩,⟨(R u98 Z1761 98),Z6898,(R u98 Z1761 98),(R u98 Z1761 98)⟩,(R u62 Z2790 62),(R Z4182 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5786 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z7220 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z3257 127),Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4724 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,(R (R Z5854 u56 56) u120 120),Z989,Z989⟩,⟨(R Z2081 u120 120),(R Z7322 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3353⟩,⟨⟨Z270,(R Z5141 u84 84),Z270,Z270⟩,⟨Z1193,Z6486,Z1193,Z1193⟩,⟨(R u62 Z2362 62),(R Z7591 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3611⟩,⟨⟨Z436,(R Z5363 u90 90),Z436,Z436⟩,⟨(R u91 Z1591 91),(R Z6802 u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u98 Z2602 98),Z3868⟩,⟨⟨(R u7 Z713 7),Z5666,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1856 98),(R Z6999 u28 28),(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u57 Z2944 57),Z4382⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4793 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z6002 u99 99),Z1076,Z1076⟩,⟨Z2140,(R Z7412 u80 80),Z2140,Z2140⟩,Z3415⟩,⟨⟨(R u7 Z315 7),(R Z5202 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6630 u99 99),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u107 Z2432 107),(R (R Z7648 u28 28) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3691⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5398 u90 90),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R Z1654 u94 94),Z6838,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2666,Z4007⟩,⟨⟨(R Z782 u14 14),Z5725,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1924,Z7082,Z1924,Z1924⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4504 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4864 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,Z6162,Z1118,Z1118⟩,⟨Z2253,(R (R (R Z7470 u80 80) u99 99) u108 108),Z2253,Z2253⟩,Z3475⟩,⟨⟨(R u71 Z332 71),Z5270,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z6733 u80 80),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2467,Z7732,Z2467,Z2467⟩,Z3741⟩,⟨⟨Z559,Z5544,Z559,Z559⟩,⟨(R u98 Z1749 98),Z6885,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R (R Z2717 u84 84) u120 120),(R Z4144 u84 84)⟩,⟨⟨Z875,(R Z5764 u117 117),Z875,Z875⟩,⟨(R u7 Z1984 7),(R Z7168 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4579 u56 56) u120 120)⟩⟩,⟨⟨⟨Z189,(R (R Z5069 u84 84) u117 117),Z189,Z189⟩,⟨(R u7 Z1148 7),Z6358,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2319,Z7520,Z2319,Z2319⟩,Z3546⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1490,Z6759,Z1490,Z1490⟩,⟨(R u121 Z2535 121),(R Z7821 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3803⟩,⟨⟨(R u78 Z628 78),Z5606,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1787 u43 43),Z6920,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u126 Z2818 126),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R Z942 u27 27),Z5821,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2041,(R Z7244 u108 108),Z2041,Z2041⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z4663 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4683 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z961 91),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2057,(R Z7273 u99 99),Z2057,Z2057⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),Z6378,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2339,(R (R Z7548 u99 99) u108 108),Z2339,Z2339⟩,Z3564⟩,⟨⟨(R u1 Z389 1),(R Z5333 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z6780 u80 80),Z1553,Z1553⟩,⟨(R Z2556 u117 117),Z7835,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3824⟩,⟨⟨(R u78 Z683 78),(R (R Z5629 u56 56) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1818,(R Z6944 u80 80),Z1818,Z1818⟩,(R u127 Z2868 127),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1046,Z1046⟩,⟨(R u57 Z2093 57),Z7341,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3373⟩,⟨⟨(R u78 Z291 78),(R Z5172 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1210,Z6514,Z1210,Z1210⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7596 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3620⟩,⟨⟨(R u78 Z467 78),(R Z5374 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z6811 u99 99),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,Z2620,Z3877⟩,⟨⟨(R u7 Z723 7),(R (R Z5690 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z7040,Z1871,Z1871⟩,(R u121 Z2951 121),Z4404⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4823 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1092,Z6030,Z1092,Z1092⟩,⟨(R Z2161 u34 34),(R (R Z7427 u80 80) u99 99),(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3427⟩,⟨⟨(R u71 Z320 71),(R Z5231 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1312 u28 28),(R Z6658 u108 108),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2438 107),(R Z7683 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3712⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u1 Z1672 1),(R Z6852 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2680,Z4027⟩,⟨⟨(R u65 Z840 65),Z5732,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1952,Z7102,Z1952,Z1952⟩,Z3079,Z4528⟩⟩,⟨⟨⟨Z141,Z4883,Z141,Z141⟩,⟨(R Z1127 u94 94),Z6226,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2258,(R Z7488 u80 80),Z2258,Z2258⟩,Z3501⟩,⟨⟨(R u7 Z337 7),Z5275,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1426 91),(R Z6741 u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2480 u64 64),(R (R Z7752 u28 28) u99 99),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3760⟩,⟨⟨Z574,(R Z5562 u117 117),Z574,Z574⟩,⟨(R u98 Z1754 98),Z6890,(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2743,(R Z4168 u84 84)⟩,⟨⟨Z897,Z5772,Z897,Z897⟩,⟨(R u7 Z1995 7),(R Z7197 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3201 126),Z4627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4699 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z974,(R Z5839 u117 117),Z974,Z974⟩,⟨Z2069,(R Z7283 u108 108),Z2069,Z2069⟩,Z3322⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5111 u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z6394,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2346 u125 125),(R Z7568 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3589⟩,⟨⟨(R u65 Z418 65),(R Z5346 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1580 91),(R Z6788 u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2584 u34 34),(R Z7844 u108 108),(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3859⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R Z5640 u56 56) u120 120),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1826,Z6976,Z1826,Z1826⟩,(R u57 Z2936 57),(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,Z5962,Z1054,Z1054⟩,⟨(R u121 Z2119 121),(R Z7377 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨(R u7 Z304 7),(R Z5181 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z6542 u28 28) u99 99),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2391 126),(R Z7623 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3647⟩,⟨⟨(R u78 Z479 78),(R (R Z5378 u90 90) u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6817,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2646,Z3895⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,Z7051,Z1899,Z1899⟩,(R u121 Z2962 121),Z4422⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4842,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1103,(R Z6074 u99 99),Z1103,Z1103⟩,⟨(R Z2185 u108 108),(R Z7442 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3441⟩,⟨⟨(R u71 Z325 71),(R (R Z5255 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1370 91),(R Z6694 u108 108),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u127 Z2443 127),(R Z7713 u99 99),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3727⟩,⟨⟨Z547,(R (R (R Z5415 u56 56) u90 90) u120 120),Z547,Z547⟩,⟨(R u65 Z1703 65),(R Z6867 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2694,Z4042⟩,⟨⟨(R u65 Z849 65),(R (R Z5740 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1962 98),Z7143,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4544 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,(R (R Z4891 u56 56) u120 120),Z163,Z163⟩,⟨(R u7 Z1135 7),(R Z6306 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2262,(R Z7497 u108 108),Z2262,Z2262⟩,Z3510⟩,⟨⟨(R u7 Z341 7),Z5292,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1447,Z6746,Z1447,Z1447⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7761 u28 28),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3775⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z5570,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u98 Z1758 98),Z6895,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u62 Z2780 62),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z913 u84 84),(R (R Z5780 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2013 71),(R Z7211 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3207 126),(R (R Z4639 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4716 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R (R (R Z5847 u56 56) u117 117) u120 120),Z982,Z982⟩,⟨Z2078,(R Z7305 u80 80),Z2078,Z2078⟩,Z3337⟩,⟨⟨Z247,(R (R Z5134 u84 84) u117 117),Z247,Z247⟩,⟨Z1182,Z6414,Z1182,Z1182⟩,⟨(R u62 Z2354 62),Z7586,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3606⟩,⟨⟨(R u65 Z427 65),(R Z5358 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u127 Z1588 127),(R Z6796 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2590,Z3863⟩,⟨⟨Z705,Z5656,Z705,Z705⟩,⟨Z1836,(R (R Z6994 u28 28) u99 99),Z1836,Z1836⟩,(R u57 Z2941 57),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z35,Z4782,Z35,Z35⟩,⟨(R Z1073 u117 117),Z5986,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2126 121),(R Z7400 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨(R u7 Z309 7),(R Z5195 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1242 57),(R Z6574 u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7633 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3675⟩,⟨⟨Z493,(R (R Z5393 u90 90) u117 117),Z493,Z493⟩,⟨Z1641,Z6834,Z1641,Z1641⟩,(R (R Z2663 u99 99) u123 123),Z3994⟩,⟨⟨Z777,(R Z5713 u117 117),Z777,Z777⟩,⟨(R Z1921 u117 117),(R Z7077 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u62 (R u57 Z2970 57) 62),Z4486⟩⟩,⟨⟨⟨Z88,Z4857,Z88,Z88⟩,⟨Z1112,Z6114,Z1112,Z1112⟩,⟨(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R Z7451 u28 28) u80 80),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123)⟩,Z3470⟩,⟨⟨(R u71 Z329 71),Z5261,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1379 91),(R Z6724 u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2459,Z7725,Z2459,Z2459⟩,Z3735⟩,⟨⟨Z553,Z5535,Z553,Z553⟩,⟨(R u98 Z1743 98),(R Z6879 u108 108),(R u98 Z1743 98),(R u98 Z1743 98)⟩,(R Z2713 u120 120),(R Z4136 u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R Z5750 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1974,(R Z7163 u108 108),Z1974,Z1974⟩,(R (R Z3121 u108 108) u123 123),Z4567⟩⟩,⟨⟨⟨Z182,(R (R Z4901 u56 56) u120 120),Z182,Z182⟩,⟨(R u7 Z1143 7),(R (R Z6334 u80 80) u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,(R Z7512 u28 28),Z2310,Z2310⟩,Z3528⟩,⟨⟨(R u71 Z361 71),Z5296,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1470 u30 30),Z6753,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2509 57),Z7785,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩,⟨⟨Z615,(R Z5582 u117 117),Z615,Z615⟩,⟨(R u98 Z1762 98),Z6899,(R u98 Z1762 98),(R u98 Z1762 98)⟩,(R u62 Z2792 62),Z4228⟩,⟨⟨(R Z938 u27 27),Z5817,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2024 u99 99),(R Z7223 u108 108),(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4751 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z996 u28 28),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2082 u120 120),Z7326,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3355⟩,⟨⟨(R Z271 u14 14),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1196,(R Z6494 u28 28),Z1196,Z1196⟩,⟨(R u62 Z2365 62),(R Z7592 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3613⟩,⟨⟨Z440,(R Z5365 u90 90),Z440,Z440⟩,⟨(R u127 (R u91 Z1592 91) 127),Z6804,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,(R u98 Z2605 98),Z3873⟩,⟨⟨(R u7 Z714 7),(R (R Z5669 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1857 98),(R Z7020 u99 99),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u57 Z2945 57),Z4383⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,Z6006,Z1077,Z1077⟩,⟨Z2149,(R (R Z7413 u28 28) u80 80),Z2149,Z2149⟩,Z3420⟩,⟨⟨(R u7 Z316 7),(R (R Z5204 u90 90) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),(R (R Z6638 u99 99) u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z7650 u28 28),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3692⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z5399 u90 90) u117 117),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z6841 u28 28) u99 99),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,Z2668,Z4010⟩,⟨⟨Z783,Z5726,Z783,Z783⟩,⟨Z1928,Z7084,Z1928,Z1928⟩,(R u126 (R u121 Z2996 121) 126),Z4515⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4865 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,Z6178,Z1121,Z1121⟩,⟨Z2254,(R (R Z7472 u80 80) u99 99),Z2254,Z2254⟩,Z3489⟩,⟨⟨(R u71 Z333 71),Z5271,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R u91 Z1390 91) u123 123),Z6734,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2472,(R (R Z7737 u28 28) u108 108),Z2472,Z2472⟩,Z3750⟩,⟨⟨Z561,(R Z5547 u117 117),Z561,Z561⟩,⟨(R u98 Z1750 98),(R Z6886 u80 80),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R (R Z2718 u84 84) u120 120),(R Z4146 u84 84)⟩,⟨⟨Z877,(R (R Z5765 u56 56) u120 120),Z877,Z877⟩,⟨(R u7 Z1986 7),Z7176,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z3181 62),(R (R Z4580 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),Z6359,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2320,Z7521,Z2320,Z2320⟩,Z3547⟩,⟨⟨(R u71 Z367 71),(R Z5308 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6760 u108 108),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R (R Z7823 u99 99) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3805⟩,⟨⟨(R u78 Z631 78),Z5611,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1788,Z6926,Z1788,Z1788⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R Z943 u27 27),Z5823,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2048,Z7246,Z2048,Z2048⟩,(R u127 (R u126 Z3291 126) 127),(R (R Z4664 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4684 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z5833 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2058,(R (R Z7274 u99 99) u108 108),Z2058,Z2058⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5086 u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),Z6382,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2342 u125 125),(R Z7557 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3566⟩,⟨⟨(R u1 Z392 1),(R (R Z5336 u90 90) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1574 u27 27),(R Z6782 u80 80),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2560,(R Z7837 u108 108),Z2560,Z2560⟩,Z3830⟩,⟨⟨(R u78 Z685 78),Z5630,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1823,Z6957,Z1823,Z1823⟩,(R u127 Z2869 127),(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4768 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1047,Z5947,Z1047,Z1047⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7347,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3375⟩,⟨⟨(R u78 Z293 78),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1222,(R Z6518 u108 108),Z1222,Z1222⟩,⟨(R u126 Z2386 126),(R Z7613 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3642⟩,⟨⟨Z470,(R Z5375 u90 90),Z470,Z470⟩,⟨Z1606,Z6813,Z1606,Z1606⟩,Z2623,Z3878⟩,⟨⟨(R u7 Z725 7),(R (R Z5695 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,Z7042,Z1879,Z1879⟩,(R u121 Z2952 121),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4830,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1095,Z6046,Z1095,Z1095⟩,⟨(R Z2162 u34 34),(R Z7428 u80 80),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3428⟩,⟨⟨(R u71 Z321 71),Z5241,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6666,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7691 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3713⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5406 u90 90),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6863 u99 99),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2681,Z4028⟩,⟨⟨(R u65 Z843 65),(R Z5734 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1957 98),(R Z7108 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R Z3092 u64 64),Z4536⟩⟩,⟨⟨⟨Z160,(R Z4885 u117 117),Z160,Z160⟩,⟨(R Z1128 u94 94),Z6246,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2259,Z7490,Z2259,Z2259⟩,Z3503⟩,⟨⟨(R u7 Z338 7),Z5285,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1427 91),Z6743,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2482,(R (R Z7753 u28 28) u99 99),Z2482,Z2482⟩,Z3762⟩,⟨⟨Z575,(R (R Z5563 u56 56) u120 120),Z575,Z575⟩,⟨(R u98 Z1755 98),(R Z6891 u28 28),(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2744,(R Z4170 u84 84)⟩,⟨⟨Z909,(R Z5775 u117 117),Z909,Z909⟩,⟨(R u7 Z1996 7),(R (R Z7198 u80 80) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3202 126),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R (R Z5840 u56 56) u120 120),Z976,Z976⟩,⟨Z2071,Z7285,Z2071,Z2071⟩,Z3326⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),Z6398,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2347 u125 125),(R Z7578 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3591⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u127 Z1583 127),(R (R Z6789 u80 80) u108 108),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2585 u34 34),(R Z7849 u108 108),(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3860⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R Z5648 u117 117),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1827,Z6980,Z1827,Z1827⟩,(R u57 Z2938 57),(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4777,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,(R Z5970 u80 80),Z1060,Z1060⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7381 u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3384⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6550 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z7625,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3649⟩,⟨⟨Z481,(R (R (R Z5379 u56 56) u90 90) u120 120),Z481,Z481⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6819 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2652,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R Z5705 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1902,(R Z7069 u80 80),Z1902,Z1902⟩,(R u121 Z2963 121),Z4448⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4843,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z6078,Z1105,Z1105⟩,⟨(R u107 Z2228 107),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3443⟩,⟨⟨(R u71 Z326 71),Z5256,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1372 91),Z6710,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7716 u99 99),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3729⟩,⟨⟨Z548,Z5519,Z548,Z548⟩,⟨(R u65 Z1704 65),(R Z6870 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2695,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z5744 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1963 98),(R Z7153 u99 99),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3115,Z4548⟩⟩,⟨⟨⟨Z164,(R (R Z4895 u56 56) u120 120),Z164,Z164⟩,⟨(R u7 Z1137 7),(R (R Z6310 u28 28) u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2264 u43 43),Z7499,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3517⟩,⟨⟨(R u7 Z342 7),Z5293,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,(R Z6749 u80 80),Z1461,Z1461⟩,⟨(R Z2504 u80 80),(R (R Z7764 u28 28) u108 108),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3776⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5573 u117 117),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u98 Z1759 98),Z6896,(R u98 Z1759 98),(R u98 Z1759 98)⟩,(R u62 Z2781 62),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z7216,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R (R Z4640 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4722 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z983,(R Z5848 u117 117),Z983,Z983⟩,⟨(R Z2079 u120 120),Z7314,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3351⟩,⟨⟨(R Z268 u14 14),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1184,(R Z6434 u108 108),Z1184,Z1184⟩,⟨(R u62 Z2356 62),(R Z7588 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3609⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u127 Z1589 127),(R Z6799 u99 99),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u98 Z2596 98),Z3864⟩,⟨⟨(R u7 Z707 7),(R (R Z5660 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1837,(R Z6995 u28 28),Z1837,Z1837⟩,(R u57 Z2942 57),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4789 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u117 117),(R Z5990 u28 28),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2128 121),(R (R Z7404 u80 80) u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨(R u7 Z310 7),(R Z5197 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6586 u108 108),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u107 Z2428 107),Z7641,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3689⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1650,(R Z6835 u108 108),Z1650,Z1650⟩,(R (R Z2664 u99 99) u123 123),Z4002⟩,⟨⟨(R Z779 u14 14),(R (R Z5714 u56 56) u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1922 u117 117),(R (R Z7078 u80 80) u108 108),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u62 (R u57 Z2971 57) 62),Z4488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z6130 u28 28),Z1114,Z1114⟩,⟨(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R Z7454 u80 80) u99 99),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123)⟩,Z3471⟩,⟨⟨(R u71 Z330 71),(R (R Z5265 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1381 91),(R Z6727 u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2461,(R Z7727 u108 108),Z2461,Z2461⟩,Z3738⟩,⟨⟨Z555,(R (R Z5539 u56 56) u120 120),Z555,Z555⟩,⟨(R u98 Z1744 98),Z6883,(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R (R Z2714 u84 84) u120 120),(R Z4138 u84 84)⟩,⟨⟨Z859,Z5761,Z859,Z859⟩,⟨Z1977,Z7165,Z1977,Z1977⟩,(R u62 (R u57 Z3129 57) 62),(R Z4576 u117 117)⟩⟩,⟨⟨⟨Z185,(R Z5060 u84 84),Z185,Z185⟩,⟨(R u7 Z1145 7),(R Z6342 u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2316,(R Z7515 u99 99),Z2316,Z2316⟩,Z3531⟩,⟨⟨(R u71 Z363 71),(R (R Z5300 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1472 u30 30),(R Z6754 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2512 57),Z7789,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3783⟩,⟨⟨(R Z620 u14 14),(R (R Z5584 u56 56) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u98 Z1763 98),Z6900,(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R u126 Z2815 126),Z4230⟩,⟨⟨Z940,(R Z5819 u117 117),Z940,Z940⟩,⟨Z2030,Z7236,Z2030,Z2030⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4752 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5860 u56 56) u120 120),Z1023,Z1023⟩,⟨Z2083,Z7332,Z2083,Z2083⟩,Z3357⟩,⟨⟨(R u78 Z287 78),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1203,Z6498,Z1203,Z1203⟩,⟨(R u126 Z2377 126),(R (R Z7593 u28 28) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3615⟩,⟨⟨Z456,(R Z5366 u90 90),Z456,Z456⟩,⟨(R u127 Z1594 127),Z6805,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2608,Z3874⟩,⟨⟨(R u7 Z716 7),(R (R Z5684 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1860 98),(R Z7023 u108 108),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u57 Z2946 57),Z4391⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R Z6014 u108 108),Z1079,Z1079⟩,⟨(R Z2157 u34 34),(R (R Z7416 u80 80) u99 99),(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3422⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),(R Z6642 u99 99),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2434 107),(R Z7671 u99 99),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3696⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6843 u28 28),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,Z2670,Z4019⟩,⟨⟨(R u1 Z814 1),(R Z5728 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1949 u34 34),Z7090,(R Z1949 u34 34),(R Z1949 u34 34)⟩,(R u126 (R u121 Z2997 121) 126),Z4523⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u94 94),Z6182,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2255,(R (R Z7479 u80 80) u108 108),Z2255,Z2255⟩,Z3495⟩,⟨⟨Z334,Z5272,Z334,Z334⟩,⟨(R (R u91 Z1391 91) u123 123),Z6735,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2475 u64 64),(R Z7739 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3754⟩,⟨⟨Z564,(R (R Z5548 u56 56) u120 120),Z564,Z564⟩,⟨(R u98 Z1751 98),Z6887,(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2735,(R Z4150 u84 84)⟩,⟨⟨Z879,Z5766,Z879,Z879⟩,⟨(R u7 Z1987 7),(R Z7189 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z3191 62),Z4582⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5071 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1158 71),(R Z6362 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2321,(R Z7526 u28 28),Z2321,Z2321⟩,Z3548⟩,⟨⟨(R u71 Z370 71),(R (R Z5310 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6761,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R Z7825 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3806⟩,⟨⟨(R u78 Z632 78),Z5612,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1789 u43 43),(R Z6932 u80 80),(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2825,Z4248⟩,⟨⟨(R u91 Z954 91),(R Z5824 u117 117),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2052,(R (R Z7253 u28 28) u108 108),Z2052,Z2052⟩,(R u127 (R u126 Z3293 126) 127),Z4666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25105 ok25105)
