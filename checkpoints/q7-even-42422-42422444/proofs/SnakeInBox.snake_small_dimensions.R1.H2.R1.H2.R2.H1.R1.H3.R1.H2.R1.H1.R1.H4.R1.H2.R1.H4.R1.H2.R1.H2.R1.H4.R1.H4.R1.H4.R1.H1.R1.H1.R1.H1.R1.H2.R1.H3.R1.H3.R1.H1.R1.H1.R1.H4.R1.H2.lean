import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s34799 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9328607284) (lf 90117) (lf 90117)) (node (lf 90068884532267569981440010) (lf 94562295431212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1513254010252492816) (lf 1130500272620437512) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056403) (lf 101165808320524) (lf 2056403) (lf 2056403))) (node (node (lf 1269899) (lf 1026937272601968724) (lf 1269899) (lf 1269899)) (node (lf 11879702701) (lf 1008916274136809524) (lf 11879702701) (lf 11879702701)) (node (lf 52233044189211) (lf 1130496975293464602) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293443) (lf 101166076461092) (lf 3293443) (lf 3293443))) (node (node (lf 117108257235077) (lf 8043600154838469885976) (lf 117108257235077) (lf 117108257235077)) (node (lf 1597507) (lf 8486529194683838267446) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 137999850209318) (lf 6913040483) (lf 6913040483)) (lf 3506491)) (node (node (lf 123705863905425) (lf 954863182198259752) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933703852041) (lf 1117019159478976576) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731139051561) (lf 1103512763877933126) (lf 57731139051561) (lf 57731139051561)) (lf 3482023))) (node (node (node (lf 1597579) (lf 100059450884103) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 8633977040986658373676) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 1103463281961631756) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 693635712381304852) (lf 974951) (lf 974951))) (node (node (lf 1433745) (lf 1053965465221333003) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 1026943867054456884) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 138000119103530) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 855777393594843178) (lf 3326221) (lf 3326221))) (node (node (lf 153937533673492) (lf 1008889885857677336) (lf 153937533673492) (lf 153937533673492)) (node (lf 11953940565910847266820) (lf 1035937872303685690) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 59930430971973) (lf 1130511270421233712) (lf 59930430971973) (lf 59930430971973)) (lf 3293511)) (node (node (lf 12013854883) (lf 109955995140136) (lf 12013854883) (lf 12013854883)) (node (lf 12175256455500754599946) (lf 8486529204579442917448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411962027) (lf 138003608305758) (lf 131407411962027) (lf 131407411962027)) (lf 3391869))) (node (node (node (lf 11074084997) (lf 116557561364538) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 9150611975841031946284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51133264076869) (lf 1103496267310956556) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905708437688) (lf 891794095985967124) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9731940489) (lf 83567179005976) (lf 9731940489) (lf 9731940489)) (node (lf 16644513974) (lf 1035927976698921014) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034719) (lf 1130494776941264932) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490077) (lf 122058139484248) (lf 3490077) (lf 3490077))) (node (node (lf 6107160603) (lf 9150566928849641881624) (lf 6107160603) (lf 6107160603)) (node (lf 1630279) (lf 1053965465221333050) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 134704134553680) (lf 61029942616135) (lf 61029942616135)) (lf 3277145)) (node (node (lf 125355869642914) (lf 1035944469373550632) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027366541) (lf 9150639019429028773972) (lf 14027366541) (lf 14027366541)) (node (lf 16040943823) (lf 891813890416492552) (lf 16040943823) (lf 16040943823)) (lf 83572212318232))) (node (node (node (lf 79791760533807327459983364) (lf 119856096297024) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 119852807700532) (lf 11879702695) (lf 11879702695)) (node (lf 2023647) (lf 134702523645972) (lf 2023647) (lf 2023647)) (node (lf 1153058959936684220) (lf 101166076919844) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12013707411) (lf 9150359763266782461976) (lf 12013707411) (lf 12013707411)) (node (lf 4362592303) (lf 8633977046484216512566) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348696) (lf 137999715991588) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211569)) (node (node (lf 156136825323532) (lf 1035922479140667432) (lf 156136825323532) (lf 156136825323532)) (node (lf 48933166964805) (lf 1008922871206674496) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 1130512371275055172) (lf 131407143297191) (lf 131407143297191)) (lf 3391845)) (node (node (lf 1035927981531652258) (lf 94562295382060) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449862223) (lf 9150639028225121796196) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 6051198665889813790732) (lf 974947) (lf 974947)) (lf 119856096297000)))) (node (node (node (node (lf 286727) (lf 116553870114827) (lf 286727) (lf 286727)) (node (lf 783720904639398026) (lf 1026915279751823404) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712335) (lf 1103489669972656136) (lf 1712335) (lf 1712335)) (node (lf 1728691) (lf 999887087602483212) (lf 1728691) (lf 1728691))) (node (node (lf 9887652990688889487364) (lf 1117009263874179083) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 1117002666804314164) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 1130507970409906202) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 792724800862027814) (lf 3514795) (lf 3514795))) (node (node (lf 116558232961156) (lf 83567179153432) (lf 116558232961156) (lf 116558232961156)) (node (lf 5570617411) (lf 109955995140154) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 138001058709546) (lf 15504023779) (lf 15504023779)) (lf 3375425)) (node (node (lf 123156108132496) (lf 1035927976698888232) (lf 123156108132496) (lf 123156108132496)) (node (lf 110514274869385) (lf 8412670170690432434248) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757233557544) (lf 1130525565817438282) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3506547))) (node (node (node (lf 873787397950750852) (lf 900819990360948790) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11068532859376786243596) (lf 8486457131592242069548) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107586579) (lf 137999447851020) (lf 6107586579) (lf 6107586579)) (node (lf 2040055) (lf 909815095591780372) (lf 2040055) (lf 2040055))) (node (node (lf 1695883) (lf 1035953265466703883) (lf 1695883) (lf 1695883)) (node (lf 1396180759832092722) (lf 1035953265466703924) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 6510321749) (lf 138001461280830) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 891817192172601406) (lf 3260687) (lf 3260687))) (node (node (lf 10268876937) (lf 7822320290746845429784) (lf 10268876937) (lf 10268876937)) (node (lf 15369543875) (lf 1008922871206674490) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076773038304280644) (lf 134701986283568) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244363)) (node (node (lf 8338730055520019054755) (lf 125351036977192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198019) (lf 8265123246295321624660) (lf 13893198019) (lf 13893198019)) (node (lf 1126030764498567338) (lf 5460866824533992112136) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3506557))) (node (node (node (lf 13221601413) (lf 125351036928011) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 100059853537332) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 1130525561656688652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958573) (lf 855771900465889306) (lf 958573) (lf 958573))) (node (node (lf 10805715081) (lf 1008889885857480728) (lf 10805715081) (lf 10805715081)) (node (lf 16644513944) (lf 954863182198341686) (lf 16644513944) (lf 16644513944)) (node (lf 6376087583) (lf 1103486373316771876) (lf 6376087583) (lf 6376087583)) (node (lf 3211559) (lf 909831584239665214) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 8486529178191163850776) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736546106405347334) (lf 1117018059967332410) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029808365607) (lf 16443179112) (lf 61029808365607) (lf 61029808365607)) (lf 3490139)) (node (node (lf 56628540153895) (lf 1035947767908483112) (lf 56628540153895) (lf 56628540153895)) (node (lf 120959836651660) (lf 9150593986731289870426) (lf 120959836651660) (lf 120959836651660)) (node (lf 131407411994831) (lf 1071957875511640072) (lf 131407411994831) (lf 131407411994831)) (lf 1116976279800709144))) (node (node (node (lf 110511187435657) (lf 126453166161984) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226795) (lf 128649974464564) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 1103490770289606676) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014640652382) (lf 96767761383472) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1728659) (lf 900803493190074392) (lf 1728659) (lf 1728659)) (node (lf 4228341791) (lf 8412670160794827784246) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212065) (lf 1130500274633703462) (lf 123710025212065) (lf 123710025212065)) (lf 3391797)) (node (node (lf 6375858207) (lf 3892740136) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 1117009263874179136) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071983720075411622) (lf 134703328460868) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359079)) (node (node (lf 26940786663433) (lf 1008900880973856812) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 138004682154094) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 828743704692031500) (lf 811059) (lf 811059)) (lf 128652189450280)))) (node (node (node (node (lf 548899) (lf 125351036878859) (lf 548899) (lf 548899)) (node (lf 1053937981793255562) (lf 954857684640202796) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101206729) (lf 1103496267042521096) (lf 15101206729) (lf 15101206729)) (node (lf 958549) (lf 891813890684928012) (lf 958549) (lf 958549))) (node (node (lf 253969) (lf 1035947767908483083) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 1035944469373550644) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287955624935450) (lf 1130517866014703642) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211529) (lf 909828290939273254) (lf 3211529) (lf 3211529))) (node (node (lf 12282224793) (lf 1008889885857628184) (lf 12282224793) (lf 12282224793)) (node (lf 15235326147) (lf 125351036977210) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 1130514568553513002) (lf 15772475619) (lf 15772475619)) (lf 3522881)) (node (node (lf 2617548835) (lf 109955995090984) (lf 2617548835) (lf 2617548835)) (node (lf 936859236700815496) (lf 8265123239698251857992) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 59930564976683) (lf 1130525566220091472) (lf 59930564976683) (lf 59930564976683)) (lf 3424633))) (node (node (node (lf 2483101701) (lf 1053942375476805643) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059301) (lf 8412697176895033917484) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 1130496974353940492) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 828752501322055700) (lf 2023607) (lf 2023607))) (node (node (lf 927837191354318986) (lf 1117018059967332363) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819308727) (lf 1117019159478976564) (lf 12819308727) (lf 12819308727)) (node (lf 14832853205) (lf 134704134357072) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 1071961177267748926) (lf 3408153) (lf 3408153))) (node (node (lf 12416393353) (lf 8633977029991542095896) (lf 12416393353) (lf 12416393353)) (node (lf 13490495621) (lf 1117009263874179130) (lf 13490495621) (lf 13490495621)) (node (lf 107598678076773038304034852) (lf 138000521297968) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3244369)) (node (node (lf 55528357437477) (lf 1008916274136809512) (lf 55528357437477) (lf 55528357437477)) (node (lf 15772377291) (lf 8412724220483030745172) (lf 15772377291) (lf 15772377291)) (node (lf 7315742765) (lf 7010456377123196321800) (lf 7315742765) (lf 7315742765)) (lf 3408255))) (node (node (node (lf 73735) (lf 128649974464523) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 1008906378532012084) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364932) (lf 1130534357749841932) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056413) (lf 828753601236353050) (lf 2056413) (lf 2056413))) (node (node (lf 14027071633) (lf 1116976278524985368) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814629402) (lf 1035927976698970166) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321375) (lf 1130512369127571492) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 891820485338775620) (lf 3162411) (lf 3162411))) (node (node (lf 119857170497674) (lf 94561490010152) (lf 119857170497674) (lf 119857170497674)) (node (lf 13893181639) (lf 954873077803057216) (lf 13893181639) (lf 13893181639)) (node (lf 65427854647335) (lf 1130512370872401982) (lf 65427854647335) (lf 65427854647335)) (lf 3293535)) (node (node (lf 88859811120685952419553286) (lf 1035951066443415592) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 9150621008329054142554) (lf 5436465223) (lf 5436465223)) (node (lf 17248936113) (lf 882780299661443080) (lf 17248936113) (lf 17248936113)) (lf 3892641803))) (node (node (node (lf 109961364447364) (lf 1026930675532202056) (lf 109961364447364) (lf 109961364447364)) (node (lf 16040583343) (lf 119852807749684) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 1103503964429336596) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105593) (lf 12349341784) (lf 2105593) (lf 2105593))) (node (node (lf 3556941843) (lf 1026904284635496472) (lf 3556941843) (lf 3556941843)) (node (lf 12819284126) (lf 8265123229802647207990) (lf 12819284126) (lf 12819284126)) (node (lf 141302345375905) (lf 1130511269750145062) (lf 141302345375905) (lf 141302345375905)) (lf 3522869)) (node (node (lf 14966595743) (lf 119852807651368) (lf 14966595743) (lf 14966595743)) (node (lf 57729259986953) (lf 1053962166686400576) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 1130534361507938372) (lf 66527500755045) (lf 66527500755045)) (lf 3391851)) (node (node (lf 57727649128485) (lf 819749694476828716) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 1130488177992351752) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 7453151215494289850380) (lf 2056437) (lf 2056437)) (lf 94561892663307)))) (node (node (node (node (lf 1335429) (lf 128652189450292) (lf 1335429) (lf 1335429)) (node (lf 59926672416811) (lf 1053936877918748716) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101206729) (lf 1130525561388253192) (lf 15101206729) (lf 15101206729)) (node (lf 2007253) (lf 7453340366678639755276) (lf 2007253) (lf 2007253))) (node (node (lf 647215) (lf 1117012563684425818) (lf 647215) (lf 647215)) (node (lf 1387172460461703204) (lf 1026940568519524404) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956933029675162) (lf 1130534358689366042) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 101166210678822) (lf 3326217) (lf 3326217))) (node (node (lf 1499295) (lf 1116976278525132824) (lf 1499295) (lf 1499295)) (node (lf 55530236715075) (lf 954873077803057210) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772442787) (lf 138000118644778) (lf 15772442787) (lf 15772442787)) (lf 3162439)) (node (node (lf 11476967587) (lf 125351036928040) (lf 11476967587) (lf 11476967587)) (node (lf 114362699776136) (lf 8412724213885960978504) (lf 114362699776136) (lf 114362699776136)) (node (lf 13355938164705535475754) (lf 138003608223832) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539321))) (node (node (node (lf 4630618117) (lf 9328656442) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 8412724198492798189612) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1130507969470382092) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583256) (lf 101165002588180) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957261) (lf 1117021359777448042) (lf 5435957261) (lf 5435957261)) (node (lf 12819292327) (lf 954863182198292534) (lf 12819292327) (lf 12819292327)) (node (lf 1810645) (lf 138003608764510) (lf 1810645) (lf 1810645)) (node (lf 3277083) (lf 1071965575314260038) (lf 3277083) (lf 3277083))) (node (node (lf 101715631349897) (lf 8412670144302153367576) (lf 101715631349897) (lf 101715631349897)) (node (lf 14295801989) (lf 1053962166686400570) (lf 14295801989) (lf 14295801989)) (node (lf 1099004218327990436) (lf 134703329247300) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391829)) (node (node (lf 88255274378863047984037892) (lf 1117002666804314152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027415693) (lf 8486529211176512684116) (lf 14027415693) (lf 14027415693)) (node (lf 7449960551) (lf 828753600028393480) (lf 7449960551) (lf 7449960551)) (lf 3539327))) (node (node (node (lf 22541666230281) (lf 109955995140107) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228243495) (lf 1116992771199516724) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269653250196) (lf 137999447916564) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105533) (lf 101165405372442) (lf 2105533) (lf 2105533))) (node (node (lf 3422773267) (lf 7379472332187444281368) (lf 3422773267) (lf 3422773267)) (node (lf 1564735) (lf 8043681236124437119030) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 134701180977188) (lf 1843297) (lf 1843297)) (lf 3326251)) (node (node (lf 156132396138508) (lf 954857684640038952) (lf 156132396138508) (lf 156132396138508)) (node (lf 15503843527) (lf 1035937872303685696) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526567) (lf 1130525565012131902) (lf 131407143526567) (lf 131407143526567)) (lf 3490145)) (node (node (lf 100067236438178) (lf 1117018059967332392) (lf 100067236438178) (lf 100067236438178)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (node (lf 17181819056) (lf 891787499989942280) (lf 17181819056) (lf 17181819056)) (lf 109955994943495))) (node (node (node (lf 221195) (lf 1117002668079775816) (lf 221195) (lf 221195)) (node (lf 35737416572945) (lf 128649974513716) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426767385) (lf 1130534358286712852) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 108862389289030) (lf 3187075) (lf 3187075))) (node (node (lf 5704425477) (lf 819738698957897752) (lf 5704425477) (lf 5704425477)) (node (lf 175926223028272) (lf 8412724203990356328502) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005126304) (lf 1130517866820010022) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522871)) (node (node (lf 1564831) (lf 136347495333928) (lf 1564831) (lf 1564831)) (node (lf 57730333745221) (lf 1117015860944044096) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500754985) (lf 134703462678598) (lf 66527500754985) (lf 66527500754985)) (lf 3178861)) (node (node (lf 58827831877675) (lf 8264961094718503436332) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 1130493675550572552) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 666609717644263436) (lf 2056439) (lf 2056439)) (lf 1035922481624170540))))) (node (node (node (node (node (lf 155653) (lf 4295393291) (lf 155653) (lf 155653)) (node (lf 129204361732267) (lf 900814488306401324) (lf 129204361732267) (lf 129204361732267)) (node (lf 1513262256791076880) (lf 134702523547656) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2056371) (lf 855771899526365196) (lf 2056371) (lf 2056371))) (node (node (lf 1400971) (lf 1035944469373550603) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 1026930672914726964) (lf 11879686289) (lf 11879686289)) (node (lf 51133398212635) (lf 1130500273828397082) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 90166933520420) (lf 3318163) (lf 3318163))) (node (node (lf 83572884127876) (lf 8264961083723387158552) (lf 83572884127876) (lf 83572884127876)) (node (lf 4765294659) (lf 8634103147273783115830) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1103512761730449446) (lf 7181475939) (lf 7181475939)) (lf 3522875)) (node (node (lf 88521290481808) (lf 981884780365135912) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729796874249) (lf 1117021358502264896) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 1130534361642156102) (lf 66527500509225) (lf 66527500509225)) (lf 3359091))) (node (node (node (lf 1335443) (lf 100059450884107) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 9150485875051465343020) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107603027) (lf 1130484879725854732) (lf 6107603027) (lf 6107603027)) (node (lf 974903) (lf 765699907515662356) (lf 974903) (lf 974903))) (node (node (lf 1695889) (lf 1053965467436007520) (lf 1695889) (lf 1695889)) (node (lf 34638307680295) (lf 1035951066443415604) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321755) (lf 138000521756720) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 855785096081817648) (lf 3162383) (lf 3162383))) (node (node (lf 153937533673480) (lf 1026904284635594776) (lf 153937533673480) (lf 153937533673480)) (node (lf 13490495683) (lf 1053952271081603130) (lf 13490495683) (lf 13490495683)) (node (lf 59930430971941) (lf 1130512369932877872) (lf 59930430971941) (lf 59930430971941)) (lf 3342663)) (node (node (lf 15235080355) (lf 116553870213160) (lf 15235080355) (lf 15235080355)) (node (lf 12175328513094792527882) (lf 9150611991234194735176) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411765419) (lf 1130534363252768862) (lf 131407411765419) (lf 131407411765419)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 119852807700491) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580123788) (lf 9150620983040286703660) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 51133264076821) (lf 1130517865075179532) (lf 51133264076821) (lf 51133264076821)) (node (lf 140754200461496) (lf 936830092259754004) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10805715085) (lf 900803493189976088) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475160) (lf 1053942375476838454) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510338127) (lf 1130496975964553252) (lf 6510338127) (lf 6510338127)) (node (lf 3522845) (lf 12348883032) (lf 3522845) (lf 3522845))) (node (node (lf 6107127827) (lf 8412724187497681911832) (lf 6107127827) (lf 6107127827)) (node (lf 12027628456416746422278) (lf 1117015860944044090) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029942616103) (lf 138002669437008) (lf 61029942616103) (lf 61029942616103)) (lf 3359067)) (node (node (lf 125355399856260) (lf 1053958868151468072) (lf 125355399856260) (lf 125355399856260)) (node (lf 120960239354052) (lf 8412724223781565628506) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040943791) (lf 936849886690279432) (lf 16040943791) (lf 16040943791)) (lf 954846693215076376))) (node (node (node (lf 79791760605864921497911300) (lf 123151745286155) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 123151745237044) (lf 12819243183) (lf 12819243183)) (node (lf 2023623) (lf 1103486372243030036) (lf 2023623) (lf 2023623)) (node (lf 7986864223) (lf 90170691616804) (lf 7986864223) (lf 7986864223))) (node (node (lf 14161191059) (lf 819738698689445912) (lf 14161191059) (lf 14161191059)) (node (lf 4362592287) (lf 9150485880549023481910) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 1103512761596231716) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244337)) (node (node (lf 1302559) (lf 1053936877918584872) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 1026937269984591936) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805189808295) (lf 1130514570298343492) (lf 135805189808295) (lf 135805189808295)) (lf 3424613)) (node (node (lf 26940786663461) (lf 900814488306352172) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 137999045009434) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 6124985642184786214924) (lf 974931) (lf 974931)) (lf 125353654517800)))) (node (node (node (node (lf 286731) (lf 116557561364532) (lf 286731) (lf 286731)) (node (lf 8633859947400709554314) (lf 1053936877918699564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573321) (lf 1103490769484300296) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056518695862450) (lf 828753600296828940) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11611021453) (lf 1117009265149542484) (lf 11611021453) (lf 11611021453)) (node (lf 3959857203) (lf 981901273039798324) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 1130511268944838682) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567))) (node (node (lf 116558434312324) (lf 900803493190123544) (lf 116558434312324) (lf 116558434312324)) (node (lf 13356277955) (lf 116553870213178) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 1130507971483648042) (lf 15772459235) (lf 15772459235)) (lf 3408193)) (node (node (lf 1008894837821472912) (lf 1053942375476805672) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912455614601) (lf 8486457146985404858440) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 138002266128458) (lf 1925227) (lf 1925227)) (lf 3252619))) (node (node (node (lf 1089541) (lf 981884783653765174) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 8634031084182186917932) (lf 97318390292645) (lf 97318390292645)) (node (lf 1745107) (lf 1103472078054785036) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 87970863054868) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433759) (lf 1035953267949748324) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 1053967664244621364) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794717) (lf 138001863934020) (lf 794717) (lf 794717)) (node (lf 3293455) (lf 936853188446388286) (lf 3293455) (lf 3293455))) (node (node (lf 12416393365) (lf 8265042148516679974936) (lf 12416393365) (lf 12416393365)) (node (lf 125908377182403) (lf 1026937269984591930) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280612) (lf 138000521166896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293515)) (node (node (lf 1351717) (lf 126450682822696) (lf 1351717) (lf 1351717)) (node (lf 14698537163) (lf 8412697198885266473044) (lf 14698537163) (lf 14698537163)) (node (lf 1126029114627145898) (lf 828739306377019400) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3539325))) (node (node (node (lf 11074183301) (lf 125353654517818) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 900819985864507444) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726246480931749908) (lf 134699570495500) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 909815095994433562) (lf 893021) (lf 893021))) (node (node (lf 11879456905) (lf 1026904284635398168) (lf 11879456905) (lf 11879456905)) (node (lf 34638576115739) (lf 981884780365217846) (lf 34638576115739) (lf 34638576115739)) (node (lf 12913153249393756454942) (lf 1130507971080994852) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 999903577189843006) (lf 3227943) (lf 3227943))) (node (node (lf 120407194820755) (lf 9150611964845915668504) (lf 120407194820755) (lf 120407194820755)) (node (lf 12027736546106338197510) (lf 1053968763756265530) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 56631493189671) (lf 16845832296) (lf 56631493189671) (lf 56631493189671)) (lf 3539291)) (node (node (lf 88858040197222780681601030) (lf 1053962166686400552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120960239304844) (lf 8634103167064992415834) (lf 120960239304844) (lf 120960239304844)) (node (lf 131407411994799) (lf 855758701897170952) (lf 131407411994799) (lf 131407411994799)) (lf 94567328481320))) (node (node (node (lf 83572548509828) (lf 136347495432199) (lf 83572548509828) (lf 83572548509828)) (node (lf 16040452267) (lf 136347495383092) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332377) (lf 1103496267847827476) (lf 53332287332377) (lf 53332287332377)) (node (lf 210014640652350) (lf 104465953980478) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12013756563) (lf 954846689523826712) (lf 12013756563) (lf 12013756563)) (node (lf 96111964126363120197550110) (lf 8486457137089800208438) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025113761) (lf 134702523793446) (lf 123710025113761) (lf 123710025113761)) (lf 3424565)) (node (node (lf 10805829787) (lf 4295393320) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 1008926169741606976) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108012517094375590) (lf 1130525565414785092) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424615)) (node (node (lf 57727649128487) (lf 1026915279751774252) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 1103458883646619656) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 7010429357724455305228) (lf 679987) (lf 679987)) (lf 136348770959400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353654517812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 981879282807078956) (lf 1417261) (lf 1417261)) (node (lf 1712329) (lf 1130517864806744072) (lf 1712329) (lf 1712329)) (node (lf 958517) (lf 936849886958714892) (lf 958517) (lf 958517))) (node (node (lf 647185) (lf 1035947770391609434) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 1053958868151468084) (lf 12282388643) (lf 12282388643)) (node (lf 12765561280206010400794) (lf 137999044771866) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227913) (lf 936849888703545382) (lf 3227913) (lf 3227913))) (node (node (lf 1302681) (lf 1026904284635545624) (lf 1302681) (lf 1302681)) (node (lf 13624729795) (lf 126450682822714) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 1130517867088445482) (lf 15504007363) (lf 15504007363)) (lf 3547567)) (node (node (lf 2885984291) (lf 116553870164008) (lf 2885984291) (lf 2885984291)) (node (lf 936859236700815496) (lf 8412697192288196706376) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030076604459) (lf 134704133898320) (lf 61030076604459) (lf 61030076604459)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 1053942377691824182) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 8486484153190006341676) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794259) (lf 1130500272888872972) (lf 1794259) (lf 1794259)) (node (lf 2039929) (lf 828753600833699860) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 1053968763756265483) (lf 1187857) (lf 1187857)) (node (lf 12416639143) (lf 1117021358502264884) (lf 12416639143) (lf 12416639143)) (node (lf 1810651) (lf 138002669240400) (lf 1810651) (lf 1810651)) (node (lf 3424537) (lf 107764488405060) (lf 3424537) (lf 3424537))) (node (node (lf 88520954912905) (lf 9150485864056349065240) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377215173) (lf 1008926169741606970) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909316706469) (lf 1130534360165761072) (lf 125909316706469) (lf 125909316706469)) (lf 3293521)) (node (node (lf 55528894308389) (lf 1026930672914726952) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058124478159274122) (lf 8486511196778003169364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693613) (lf 101165808287752) (lf 7315693613) (lf 7315693613)) (lf 3441023))) (node (node (node (lf 319495) (lf 128652189450298) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1026920777309929524) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364884) (lf 1103466581033435156) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056381) (lf 7010528444612839030810) (lf 2056381) (lf 2056381))) (node (node (lf 14027202705) (lf 774702702281457688) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814563866) (lf 1053942375476887606) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14967070927) (lf 1130514568150859812) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 936856480538820676) (lf 3195179) (lf 3195179))) (node (node (lf 981871590588432522) (lf 819749693805658152) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 127007486189767) (lf 981894675969933376) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 1130514569895690302) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 1053965465221333032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 9150639022727563657306) (lf 6376005711) (lf 6376005711)) (node (lf 16040730801) (lf 882780300735184904) (lf 16040730801) (lf 16040730801)) (lf 9328607272))) (node (node (node (lf 109961364504713) (lf 1035937872303685643) (lf 109961364504713) (lf 109961364504713)) (node (lf 8781505959783715651750) (lf 123151745286196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769417) (lf 134700107366420) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018081) (lf 12349341800) (lf 17249018081) (lf 17249018081))) (node (node (lf 3556974613) (lf 1035911484024455192) (lf 3556974613) (lf 3556974613)) (node (lf 12819218590) (lf 8412697182392592056374) (lf 12819218590) (lf 12819218590)) (node (lf 1153045214564942032) (lf 1103490771497566246) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359031)) (node (node (lf 1302683) (lf 123151745187880) (lf 1302683) (lf 1302683)) (node (lf 48933703852101) (lf 1117012562409111616) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498697) (lf 1130514570432561222) (lf 57731273498697) (lf 57731273498697)) (lf 3441003)) (node (node (lf 57727112224777) (lf 7379517379178834346028) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 134700912934920) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 7674512144379207122956) (lf 2007267) (lf 2007267)) (lf 94567328596012)))) (node (node (node (node (lf 1597573) (lf 136347495333895) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1116987273641459756) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085524113) (lf 134699302060040) (lf 123709085524113) (lf 123709085524113)) (node (lf 991351) (lf 855760900920426508) (lf 991351) (lf 991351))) (node (node (lf 81605370723245044590002182) (lf 1026943869671735392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703188) (lf 1035947767908483124) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029609626) (lf 134701181567012) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 1071957877524906022) (lf 3178765) (lf 3178765))) (node (node (lf 100066162573458) (lf 900803493190172696) (lf 100066162573458) (lf 100066162573458)) (node (lf 55531042054213) (lf 981894675969933370) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1130534359763107882) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 12013838499) (lf 126450682773544) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 8486511190180933402696) (lf 1663051) (lf 1663051)) (node (lf 13355929156955920744490) (lf 16442523736) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 109960491499578) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 8634085127377715462188) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 1103489670241091596) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988130267224) (lf 101165002719252) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3288473609) (lf 774702701744554008) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 981884780365168694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 16442982504) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 111063023157322) (lf 3375389) (lf 3375389))) (node (node (lf 828750302635262088) (lf 8486457120597125791768) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15369543813) (lf 1117012562409111610) (lf 15369543813) (lf 15369543813)) (node (lf 134155788124324) (lf 134703463465030) (lf 134155788124324) (lf 134155788124324)) (lf 3424597)) (node (node (lf 125905692565667) (lf 981901273039798312) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713357) (lf 8634103163766457532500) (lf 13624713357) (lf 13624713357)) (node (lf 7449960527) (lf 828755799051681800) (lf 7449960527) (lf 7449960527)) (lf 9328607239))) (node (node (node (lf 40134926016521) (lf 109960491499584) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468967) (lf 4295442484) (lf 7449468967) (lf 7449468967)) (node (lf 1827027) (lf 1103472078591655956) (lf 1827027) (lf 1827027)) (node (lf 2007261) (lf 7231979445490303877146) (lf 2007261) (lf 2007261))) (node (node (lf 5570256915) (lf 7822194189957278826520) (lf 5570256915) (lf 5570256915)) (node (lf 35738356244535) (lf 8265042165009354391606) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690051161) (lf 1103503965503078436) (lf 53332690051161) (lf 53332690051161)) (lf 3391789)) (node (node (lf 156136825372692) (lf 981879282806915112) (lf 156136825372692) (lf 156136825372692)) (node (lf 1035941177416278210) (lf 1053952271081603136) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 127008828350631) (lf 138001460822078) (lf 127008828350631) (lf 127008828350631)) (lf 3514795)) (node (node (lf 126455515504802) (lf 1117019159478976552) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449731147) (lf 9150621011627589025888) (lf 7449731147) (lf 7449731147)) (node (lf 15973613744) (lf 936823495189987336) (lf 15973613744) (lf 15973613744)) (lf 109955994943499))) (node (node (node (lf 352267) (lf 981901273039798279) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 136347495432244) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12691792317210304249880) (lf 137999447965722) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195139) (lf 111061412544586) (lf 3195139) (lf 3195139))) (node (node (lf 5704687637) (lf 819738699360550936) (lf 5704687637) (lf 5704687637)) (node (lf 21475369022) (lf 8486511180285328752694) (lf 21475369022) (lf 21475369022)) (node (lf 1153045214564843680) (lf 137999850078246) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3359035)) (node (node (lf 1826975) (lf 100059450884136) (lf 1826975) (lf 1826975)) (node (lf 48933166948361) (lf 1035953265466703936) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273269289) (lf 1130525565549002822) (lf 57731273269289) (lf 57731273269289)) (lf 3285391)) (node (node (lf 90067113590792198824411146) (lf 8412535047308448284716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412361) (lf 1130494775062216712) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023651) (lf 8781316788803793485836) (lf 2023651) (lf 2023651)) (lf 1053936880133685292))))) (node (node (node (node (node (lf 286725) (lf 9328656436) (lf 286725) (lf 286725)) (node (lf 129204227498147) (lf 954857684640153644) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396644407632502259728) (lf 138001058430984) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 909815095054909452) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 1035944471856726100) (lf 1663115) (lf 1663115)) (node (lf 97318457409680) (lf 1035937872303685684) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909905995) (lf 134702523695130) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935))) (node (node (lf 116558434312338) (lf 8412535036313332006936) (lf 116558434312338) (lf 116558434312338)) (node (lf 5033730115) (lf 9150620988537844842550) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 1130534359494672422) (lf 6778806339) (lf 6778806339)) (lf 3277119)) (node (node (lf 1008894837821472912) (lf 1008906378532012072) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57730333745161) (lf 8043735289215570313288) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282128667113555558440) (lf 1130517869235929162) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391859))) (node (node (node (lf 1597587) (lf 100064886734902) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292772) (lf 8265096202707324796972) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5704933395) (lf 1130488178260787212) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 101165808386068) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 1117015860944044043) (lf 1302667) (lf 1302667)) (node (lf 65425170161703) (lf 1053965465221333044) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241869909) (lf 16443179168) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 101166881636400) (lf 3211535) (lf 3211535))) (node (node (lf 1261056275853246472) (lf 1053925882802470936) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 125907571876035) (lf 1117002666804314170) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139018789) (lf 1130514568956166192) (lf 57731139018789) (lf 57731139018789)) (lf 3162443)) (node (node (lf 12013887651) (lf 119852807749672) (lf 12013887651) (lf 12013887651)) (node (lf 12175328519692063694858) (lf 9150620998433449492552) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1126030764498763978) (lf 134706147213416) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3441021))) (node (node (node (lf 10000375941) (lf 119856096297018) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 9150638997438796218412) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 134699570364428) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056427) (lf 765699907918315546) (lf 2056427) (lf 2056427))) (node (node (lf 11879456909) (lf 954846689523728408) (lf 11879456909) (lf 11879456909)) (node (lf 136351858475160) (lf 1116992771199549494) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510338079) (lf 1130500274499485732) (lf 6510338079) (lf 6510338079)) (node (lf 3227941) (lf 122058139566174) (lf 3227941) (lf 3227941))) (node (node (lf 6107389979) (lf 8486511163792654336024) (lf 6107389979) (lf 6107389979)) (node (lf 98531217785703672605851654) (lf 1035953265466703930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65427989127207) (lf 16443179096) (lf 65427989127207) (lf 65427989127207)) (lf 3391835)) (node (node (lf 125355869642884) (lf 1117009263874179112) (lf 125355869642884) (lf 125355869642884)) (node (lf 114362766885004) (lf 8486511200076538052698) (lf 114362766885004) (lf 114362766885004)) (node (lf 16040911055) (lf 101164197281800) (lf 16040911055) (lf 16040911055)) (lf 1035911484024225803))) (node (node (node (lf 79791760605869319544422404) (lf 125351036977163) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040468655) (lf 125351036928052) (lf 16040468655) (lf 16040468655)) (node (lf 135254830104774) (lf 1130507970007253012) (lf 135254830104774) (lf 135254830104774)) (node (lf 7986733119) (lf 101166211137574) (lf 7986733119) (lf 7986733119))) (node (node (lf 1269907) (lf 83566776451096) (lf 1269907) (lf 1269907)) (node (lf 4228341815) (lf 8043735279319965663286) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457315920) (lf 1130534359360454692) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309873)) (node (node (lf 4228112411) (lf 1116987273641295912) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 1035944469373550656) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846534) (lf 1103496271069052996) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457381)) (node (node (lf 22542605918217) (lf 954857684640104492) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 138002266234954) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 6272559594774731063308) (lf 974899) (lf 974899)) (lf 126450682626059)))) (node (node (node (node (lf 286739) (lf 119856096297012) (lf 286739) (lf 286739)) (node (lf 1053937981860438154) (lf 1116987273641410604) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027448521) (lf 1130512367248523272) (lf 14027448521) (lf 14027448521)) (node (lf 991349) (lf 828755799320117260) (lf 991349) (lf 991349))) (node (node (lf 11610988677) (lf 1008926172627337306) (lf 11610988677) (lf 11610988677)) (node (lf 3557187619) (lf 1008922871206674484) (lf 3557187619) (lf 3557187619)) (node (lf 12765570287955625001034) (lf 1130512368456482842) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3383707) (lf 882806693175001126) (lf 3383707) (lf 3383707))) (node (node (lf 12282175635) (lf 954846689523875864) (lf 12282175635) (lf 12282175635)) (node (lf 13624713411) (lf 119852807749690) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 1130511270018580522) (lf 15369789635) (lf 15369789635)) (lf 3440961)) (node (node (lf 123156108083344) (lf 1116992771199516712) (lf 123156108083344) (lf 123156108083344)) (node (lf 114912455598217) (lf 8634031099575349706824) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030211084363) (lf 1130534361910591562) (lf 61030211084363) (lf 61030211084363)) (lf 3375481))) (node (node (node (lf 872488965) (lf 1026920779927552054) (lf 872488965) (lf 872488965)) (node (lf 103915728511147) (lf 9150539918246993887276) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698586323) (lf 1130493675819008012) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 999887088139354132) (lf 2023655) (lf 2023655))) (node (node (lf 1695903) (lf 1053967664244621323) (lf 1695903) (lf 1695903)) (node (lf 12416639155) (lf 1117018059967332404) (lf 12416639155) (lf 12416639155)) (node (lf 761941) (lf 138001998151750) (lf 761941) (lf 761941)) (node (lf 3326223) (lf 104465953390654) (lf 3326223) (lf 3326223))) (node (node (lf 10805780617) (lf 8412616101106624823320) (lf 10805780617) (lf 10805780617)) (node (lf 14295834821) (lf 1035944469373550650) (lf 14295834821) (lf 14295834821)) (node (lf 107598678058756990325784612) (lf 1130525564072607792) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342667)) (node (node (lf 55528894275619) (lf 136347495432232) (lf 55528894275619) (lf 55528894275619)) (node (lf 15772278987) (lf 8634058127770183745620) (lf 15772278987) (lf 15772278987)) (node (lf 9224444022773874507946) (lf 5682263782215928414216) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 126450682773515) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 954863182198259764) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400518164) (lf 137998105378828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 208914994790492) (lf 87971265708058) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 14026940553) (lf 1035911484024356888) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 1008906378532094006) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321435) (lf 1103489671851704356) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 7674737355146901635140) (lf 3309863) (lf 3309863))) (node (node (lf 86871821664394) (lf 9150620972045170425880) (lf 86871821664394) (lf 86871821664394)) (node (lf 113812943986883) (lf 1117019159478976570) (lf 113812943986883) (lf 113812943986883)) (node (lf 65428391780391) (lf 138004682702958) (lf 65428391780391) (lf 65428391780391)) (lf 3211615)) (node (node (lf 88859811084653856798556166) (lf 1117012562409111592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 9150612001129799385178) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 7305793433487435923464) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 9328558120))) (node (node (node (lf 900803498022609028) (lf 136347495432203) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819226791) (lf 109955995140148) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 1130517865612050452) (lf 66526426865737) (lf 66526426865737)) (node (lf 210014640521278) (lf 107764488863812) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14161240211) (lf 981868287690702872) (lf 14161240211) (lf 14161240211)) (node (lf 105015575691422) (lf 8634031089679745056822) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345490593) (lf 138001058676774) (lf 141302345490593) (lf 141302345490593)) (lf 3473717)) (node (node (lf 1319071) (lf 109955995041832) (lf 1319071) (lf 1319071)) (node (lf 57730333745223) (lf 1026940568519524416) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720617126) (lf 134703328591940) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457383)) (node (node (lf 57727112241161) (lf 1116987273641361452) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 1130480481410842632) (lf 14966972619) (lf 14966972619)) (node (lf 13651122103079349665842) (lf 7231790286609372577804) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 819749699509993516)))) (node (node (node (node (lf 1138821) (lf 126450682724359) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 1008900880973955116) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843409) (lf 134699301928968) (lf 1843409) (lf 1843409)) (node (lf 2040053) (lf 101164465717260) (lf 2040053) (lf 2040053))) (node (node (lf 385055) (lf 1053962168901124186) (lf 385055) (lf 385055)) (node (lf 12282388627) (lf 1117009263874179124) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 1130525562596212762) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 101166210547750) (lf 3260681) (lf 3260681))) (node (node (lf 1499289) (lf 1035911484024504344) (lf 1499289) (lf 1499289)) (node (lf 8338874188302428700867) (lf 128649974513722) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 138000118513706) (lf 15504007331) (lf 15504007331)) (lf 3178821)) (node (node (lf 2886000675) (lf 119852807700520) (lf 2886000675) (lf 2886000675)) (node (lf 110514207752328) (lf 8486484168583169130568) (lf 110514207752328) (lf 110514207752328)) (node (lf 58830516477995) (lf 138002668781648) (lf 58830516477995) (lf 58830516477995)) (lf 3473785))) (node (node (node (lf 1409392645) (lf 1116992772475125814) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059277) (lf 8634058105779951190060) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728707) (lf 134702523580428) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164312) (lf 792714904183635988) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1140957193) (lf 1117019159478976523) (lf 1140957193) (lf 1140957193)) (node (lf 12819292339) (lf 100059853570102) (lf 12819292339) (lf 12819292339)) (node (lf 15101305045) (lf 16442982488) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 936857586492899398) (lf 3490073) (lf 3490073))) (node (node (lf 101715631349909) (lf 8043735262827291246616) (lf 101715631349909) (lf 101715631349909)) (node (lf 125907571875973) (lf 1026940568519524410) (lf 125907571875973) (lf 125907571875973)) (node (lf 134155788370116) (lf 134702926594110) (lf 134155788370116) (lf 134155788370116)) (lf 3342673)) (node (node (lf 55528894341157) (lf 1035937872303685672) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027415749) (lf 8634085149367948017748) (lf 14027415749) (lf 14027415749)) (node (lf 1639370194860933164) (lf 87970057748488) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3473791))) (node (node (node (lf 581639) (lf 136347495383047) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 1035927976698888244) (lf 4228243499) (lf 4228243499)) (node (lf 1098995421161226388) (lf 1130488178797658132) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105589) (lf 855785094605422618) (lf 2105589) (lf 2105589))) (node (node (lf 1204243) (lf 774702702684110872) (lf 1204243) (lf 1204243)) (node (lf 1414162721943142426) (lf 1116992771199598646) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070879) (lf 1103496268921569316) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 936857580050448454) (lf 3244331) (lf 3244331))) (node (node (lf 1812111373) (lf 94561892663336) (lf 1812111373) (lf 1812111373)) (node (lf 15503794375) (lf 1008916274136809536) (lf 15503794375) (lf 15503794375)) (node (lf 108203214755541699262988326) (lf 1130517868430622782) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408225)) (node (node (lf 127005875298467) (lf 1117015860944044072) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 8486529217773582450784) (lf 7449747535) (lf 7449747535)) (node (lf 17248690353) (lf 7674737322161552801800) (lf 17248690353) (lf 17248690353)) (lf 4295294987))) (node (node (node (lf 1138699) (lf 1035937874786959432) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 125351036977204) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 137998642249748) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105569) (lf 104464342777918) (lf 2105569) (lf 2105569))) (node (node (lf 5704458261) (lf 1053925882802372632) (lf 5704458261) (lf 5704458261)) (node (lf 105015575691422) (lf 8486484158687564480566) (lf 105015575691422) (lf 105015575691422)) (node (lf 1013431976714698912) (lf 1130512369261789222) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408183)) (node (node (lf 12819095707) (lf 125351036878888) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874309) (lf 1026943867054456896) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498665) (lf 1103496271203270726) (lf 57731273498665) (lf 57731273498665)) (lf 3457387)) (node (node (lf 57727649128457) (lf 7822239236948668891180) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 137999447818248) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 666609716570521612) (lf 2007251) (lf 2007251)) (lf 954857684640038919)))) (node (node (node (node (lf 1204363) (lf 136347495333899) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 7822320301741961707564) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399313) (lf 137997836943368) (lf 14027399313) (lf 14027399313)) (node (lf 8121147495) (lf 7010456383720266088468) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 1035951066443415563) (lf 1187979) (lf 1187979)) (node (lf 11363716796102272647188) (lf 1053962166686400564) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224362949183415074970) (lf 137999716450340) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 855775195645329446) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 954846689523925016) (lf 1253401) (lf 1253401)) (node (lf 11953868501719538221060) (lf 1008916274136809530) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 59930162520133) (lf 138001058758704) (lf 59930162520133) (lf 59930162520133)) (lf 3227975)) (node (node (lf 15235063971) (lf 128649974464552) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 8634085142770878251080) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164155175485482) (lf 16845176920) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 116553870163975) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 9150593961442522431532) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1130512367516958732) (lf 1744981) (lf 1744981)) (node (lf 140754200477940) (lf 7453340371076686266388) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5435957257) (lf 83566373699608) (lf 5435957257) (lf 5435957257)) (node (lf 136901614297241) (lf 1008906378532044854) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690034767) (lf 16845635688) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391773) (lf 111063023288394) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 8634031073187070640152) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 1026943867054456890) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 138001998348358) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 125905692565637) (lf 1008922871206674472) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832722061) (lf 9150611997831264501844) (lf 14832722061) (lf 14832722061)) (node (lf 13503516619794991923246) (lf 828759097586614280) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9328656391))) (node (node (node (lf 40134926082057) (lf 116553870213131) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600047) (lf 109955995090996) (lf 7449600047) (lf 7449600047)) (node (lf 1728711) (lf 1130496974890811412) (lf 1728711) (lf 1728711)) (node (lf 2007229) (lf 7453340374375221149722) (lf 2007229) (lf 2007229))) (node (node (lf 1220755) (lf 8264916047727113371672) (lf 1220755) (lf 1220755)) (node (lf 4362592315) (lf 8412616117599299239990) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018385) (lf 1130525563267301412) (lf 53332690018385) (lf 53332690018385)) (lf 3522861)) (node (node (lf 156136825372684) (lf 1008900880973791272) (lf 156136825372684) (lf 156136825372684)) (node (lf 1646665) (lf 1117002666804314176) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 1130534361105285182) (lf 135805726941383) (lf 135805726941383)) (lf 3539297)) (node (node (lf 126456052375714) (lf 819749693805723692) (lf 126456052375714) (lf 126456052375714)) (node (lf 6375989319) (lf 9150639026026098540640) (lf 6375989319) (lf 6375989319)) (node (lf 140753461969072) (lf 5682263784414951669772) (lf 140753461969072) (lf 140753461969072)) (lf 109960491499560))) (node (node (node (lf 614411) (lf 981901276328181844) (lf 614411) (lf 614411)) (node (lf 11215841098488869093392) (lf 954873077803057204) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794139) (lf 1130493676758532122) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907))) (node (node (lf 83418980840614172431630340) (lf 7379517368183718068248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 175926223028272) (lf 8634085132875273601078) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214430625952) (lf 1130525563401519142) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3391803)) (node (node (lf 14966841503) (lf 100059853537320) (lf 14966841503) (lf 14966841503)) (node (lf 57729259970569) (lf 1053967664244621376) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 134703462809670) (lf 66527500738633) (lf 66527500738633)) (lf 3309935)) (node (node (lf 90068884478223274941366282) (lf 8633895976193365557292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750363153) (lf 1130496974085505032) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023603) (lf 7010456379322219577356) (lf 2023603) (lf 2023603)) (lf 100064886702132))))) (node (node (node (node (node (lf 548869) (lf 109960491499572) (lf 548869) (lf 548869)) (node (lf 129204361715875) (lf 981879282807029804) (lf 129204361715875) (lf 129204361715875)) (node (lf 1513262256791027728) (lf 1130507969201946632) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1859763) (lf 87970326183948) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 1053958870366240852) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1053952271081603124) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 138001058578458) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 828759099599880230) (lf 3449251) (lf 3449251))) (node (node (lf 954846693886673028) (lf 8633895965198249279512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5033746499) (lf 9150639002936354357302) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1130500274902138922) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 123156108132504) (lf 1026920777309929512) (lf 123156108132504) (lf 123156108132504)) (node (lf 114912455614661) (lf 8265096218100487585864) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757367775272) (lf 138002265997386) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3424627))) (node (node (node (lf 1597603) (lf 100064886784054) (lf 1597603) (lf 1597603)) (node (lf 11068532857727317475340) (lf 8412670155297269645356) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107586627) (lf 134700912967692) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 855771900063236116) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 1117015862219309152) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 1117015860944044084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761947) (lf 16845832352) (lf 761947) (lf 761947)) (node (lf 3244303) (lf 101166881767472) (lf 3244303) (lf 3244303))) (node (node (lf 10805780629) (lf 1116976278525181976) (lf 10805780629) (lf 10805780629)) (node (lf 14295802051) (lf 981901273039798330) (lf 14295802051) (lf 14295802051)) (node (lf 59930162274341) (lf 1130517867491098672) (lf 59930162274341) (lf 59930162274341)) (lf 3195211)) (node (node (lf 15235113123) (lf 123151745286184) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 9150639012831959007304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126030764498763946) (lf 138004682096744) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3473789))) (node (node (node (lf 11074117765) (lf 123154631229498) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 100059450884148) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 102762974726248130400632900) (lf 1103503963892465676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056411) (lf 101165808435226) (lf 2056411) (lf 2056411))) (node (node (lf 14026940557) (lf 981868287690604568) (lf 14026940557) (lf 14026940557)) (node (lf 136351858475160) (lf 900819985864589366) (lf 136351858475160) (lf 136351858475160)) (node (lf 6376087631) (lf 134702523777060) (lf 6376087631) (lf 6376087631)) (node (lf 3162407) (lf 130854232637544) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 9150593950447406153752) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027736542807803314182) (lf 1053967664244621370) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273252903) (lf 138003608961118) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)) (node (node (lf 1368103) (lf 1008926169741606952) (lf 1368103) (lf 1368103)) (node (lf 120960239353996) (lf 8634085152666482901082) (lf 120960239353996) (lf 120960239353996)) (node (lf 16040911023) (lf 101164197412872) (lf 16040911023) (lf 16040911023)) (lf 1053925885017407512))) (node (node (node (lf 79791760605869320014209030) (lf 125353654517824) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745452199) (lf 126450682773556) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 1103489670777962516) (lf 53332287332425) (lf 53332287332425)) (node (lf 7449862207) (lf 93469226500138) (lf 7449862207) (lf 7449862207))) (node (node (lf 1466515) (lf 83567179104280) (lf 1466515) (lf 1466515)) (node (lf 4228341807) (lf 8265096208204882935862) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401323098192) (lf 1130496976098770982) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375413)) (node (node (lf 6375596059) (lf 100059182432296) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 1053958868151468096) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720846502) (lf 1130517868833275972) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539301)) (node (node (lf 57727112241189) (lf 981879282806980652) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966989007) (lf 138003608412254) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 6493920523659648335884) (lf 811091) (lf 811091)) (lf 126453166161960)))) (node (node (node (node (lf 548883) (lf 123154631229492) (lf 548883) (lf 548883)) (node (lf 1053936882281627786) (lf 900814488306450476) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101206735) (lf 1130514566271811592) (lf 15101206735) (lf 15101206735)) (node (lf 958565) (lf 855785093665898508) (lf 958565) (lf 958565))) (node (node (lf 774698310208405636) (lf 1026940571136852058) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187603) (lf 1026937269984591924) (lf 3557187603) (lf 3557187603)) (node (lf 12765570287955625000986) (lf 1130514567479771162) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178761) (lf 891813892429758502) (lf 3178761) (lf 3178761))) (node (node (lf 1253523) (lf 981868287690752024) (lf 1253523) (lf 1253523)) (node (lf 14161584323) (lf 123151745286202) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1130512369530224682) (lf 15369789603) (lf 15369789603)) (lf 3506497)) (node (node (lf 1335331) (lf 4295442472) (lf 1335331) (lf 1335331)) (node (lf 114362699792580) (lf 9150539933640156676168) (lf 114362699792580) (lf 114362699792580)) (node (lf 61030211084331) (lf 134704133767248) (lf 61030211084331) (lf 61030211084331)) (lf 3408249))) (node (node (node (lf 1409359877) (lf 1053942375476805639) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 8265123224305089069100) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1130494775330652172) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 1071944682177413140) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695919) (lf 1053967666459263076) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 1053968763756265524) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 138002266587210) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 104465953521726) (lf 3195157) (lf 3195157))) (node (node (lf 12416458905) (lf 8486403077401597247512) (lf 12416458905) (lf 12416458905)) (node (lf 15369576645) (lf 1053958868151468090) (lf 15369576645) (lf 15369576645)) (node (lf 107598678076771388835266596) (lf 134701986414640) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178833)) (node (node (lf 29140078370853) (lf 954873077803057192) (lf 29140078370853) (lf 29140078370853)) (node (lf 15772246211) (lf 9150566961834990714964) (lf 15772246211) (lf 15772246211)) (node (lf 7315742821) (lf 666607517547266056) (lf 7315742821) (lf 7315742821)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 126453166161978) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 981884780365135924) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 1103512759985618956) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105595) (lf 999887088542007322) (lf 2105595) (lf 2105595))) (node (node (lf 11879587985) (lf 1053925882802274328) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814629418) (lf 1026920777310011446) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321423) (lf 1103490771363348516) (lf 15101321423) (lf 15101321423)) (node (lf 3326247) (lf 891820484265033796) (lf 3326247) (lf 3326247))) (node (node (lf 119857371897994) (lf 9150638986443679940632) (lf 119857371897994) (lf 119857371897994)) (node (lf 13490512067) (lf 1117021358502264890) (lf 13490512067) (lf 13490512067)) (node (lf 61029808136231) (lf 1130511271360757822) (lf 61029808136231) (lf 61029808136231)) (lf 3277151)) (node (node (lf 88859811120682653817520134) (lf 1026943867054456872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465227) (lf 8634112174264247173210) (lf 5436465227) (lf 5436465227)) (node (lf 17248936145) (lf 7674728314962298044424) (lf 17248936145) (lf 17248936145)) (lf 100059182333963))) (node (node (node (lf 109960827576452) (lf 981894679258415176) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 116553870213172) (lf 16040452263) (lf 16040452263)) (node (lf 48933972287513) (lf 134700107235348) (lf 48933972287513) (lf 48933972287513)) (node (lf 210014103650366) (lf 108864000491590) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1220629) (lf 1008889885857579032) (lf 1220629) (lf 1220629)) (node (lf 12819284142) (lf 9150539923744552026166) (lf 12819284142) (lf 12819284142)) (node (lf 123709890896033) (lf 1130507971215212582) (lf 123709890896033) (lf 123709890896033)) (lf 3506485)) (node (node (lf 12819112095) (lf 116553870114856) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964745) (lf 1035947767908483136) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870067985174806694) (lf 138001863475268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342697)) (node (node (lf 26940786647049) (lf 819749694074175532) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 1103463281693196296) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 7305577262904345001996) (lf 2023669) (lf 2023669)) (lf 94561892663303)))) (node (node (node (node (lf 1204357) (lf 126450682724363) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 1026915279751872556) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712273) (lf 137997836812296) (lf 1712273) (lf 1712273)) (node (lf 2007269) (lf 101164465848332) (lf 2007269) (lf 2007269))) (node (node (lf 647199) (lf 1117012562409111563) (lf 647199) (lf 647199)) (node (lf 100067571941522) (lf 1008926169741606964) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956933029675210) (lf 137999044902938) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293449) (lf 999900283486847014) (lf 3293449) (lf 3293449))) (node (node (lf 1499283) (lf 1053925882802421784) (lf 1499283) (lf 1499283)) (node (lf 1613893) (lf 136347495432250) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 1130525563669954602) (lf 15772442819) (lf 15772442819)) (lf 3195205)) (node (node (lf 11208532131) (lf 123151745237032) (lf 11208532131) (lf 11208532131)) (node (lf 114362699792520) (lf 9150566955237920948296) (lf 114362699792520) (lf 114362699792520)) (node (lf 13355938164705535475786) (lf 1130534362313244752) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506553))) (node (node (node (lf 2483134469) (lf 4295442443) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 9150566939844758159404) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728659) (lf 1103486371706159116) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583272) (lf 855785094202769428) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473613) (lf 1117021358502264843) (lf 3288473613) (lf 3288473613)) (node (lf 12282388647) (lf 900819985864540214) (lf 12282388647) (lf 12282388647)) (node (lf 1843421) (lf 134705073881182) (lf 1843421) (lf 1843421)) (node (lf 3195163) (lf 108864000032838) (lf 3195163) (lf 3195163))) (node (node (lf 101715094446217) (lf 8265096191712208519192) (lf 101715094446217) (lf 101715094446217)) (node (lf 15369674949) (lf 1035947767908483130) (lf 15369674949) (lf 15369674949)) (node (lf 134155788370084) (lf 138001461477438) (lf 134155788370084) (lf 134155788370084)) (lf 3375445)) (node (node (lf 55528894275589) (lf 1053952271081603112) (lf 55528894275589) (lf 55528894275589)) (node (lf 14832771275) (lf 9150593983432754987092) (lf 14832771275) (lf 14832771275)) (node (lf 1957999) (lf 828752500516749320) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 1122313) (lf 136347495383051) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 1053942375476805684) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 134700913033236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105565) (lf 101165405241370) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 774702703086764056) (lf 1812111379) (lf 1812111379)) (node (lf 1548460) (lf 7822320307239519846454) (lf 1548460) (lf 1548460)) (node (lf 1008928926708908190) (lf 1130517866685792292) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 936857581124190278) (lf 3309867) (lf 3309867))) (node (node (lf 6241345549) (lf 94562295316520) (lf 6241345549) (lf 6241345549)) (node (lf 15503777987) (lf 1026930672914726976) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526599) (lf 138001460691006) (lf 131407143526599) (lf 131407143526599)) (lf 3440993)) (node (node (lf 127005875364007) (lf 1035953265466703912) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 8634103170363527299168) (lf 5302214727) (lf 5302214727)) (node (lf 17181819088) (lf 891787498916200456) (lf 17181819088) (lf 17181819088)) (lf 9328656424))) (node (node (node (lf 106507) (lf 1053952273296474184) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 126450682822708) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769369) (lf 1103512760522489876) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 107762877661252) (lf 3162371) (lf 3162371))) (node (node (lf 46732801155093) (lf 1116976278525083672) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015575691422) (lf 9150566945342316298294) (lf 105015575691422) (lf 105015575691422)) (node (lf 1153045214564941984) (lf 1130514568285077542) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424567)) (node (node (lf 14966579355) (lf 126450682724392) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 1053965465221333056) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 1130517868967493702) (lf 66527500755017) (lf 66527500755017)) (lf 3539307)) (node (node (lf 1400875) (lf 8043600165833586163756) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 1103472077786349576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 8191020978444014092300) (lf 2007219) (lf 2007219)) (lf 1026915282369413164)))) (node (node (node (node (lf 1335435) (lf 136348770959412) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 8265042159511796252716) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206673) (lf 1130534357481406472) (lf 15101206673) (lf 15101206673)) (node (lf 8121147447) (lf 7453178241490100633620) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 1035951068926492768) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 1117012562409111604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956382669815962) (lf 137999850668070) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 101166479114282) (lf 3244301) (lf 3244301))) (node (node (lf 48929945329673) (lf 981868287690801176) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953940559313576148996) (lf 1026930672914726970) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930162520101) (lf 1130507971886301232) (lf 59930162520101) (lf 59930162520101)) (lf 3260743)) (node (node (lf 11476983971) (lf 136347495383080) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 9150593976835685220424) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962059) (lf 138004682096728) (lf 131407411962059) (lf 131407411962059)) (lf 3375485))) (node (node (node (lf 10000343173) (lf 116553870163979) (lf 10000343173) (lf 10000343173)) (node (lf 846773498580123812) (lf 8486529189186280128556) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48933972369429) (lf 1130514566540247052) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315284664) (lf 855765298966937620) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5436219409) (lf 83566776352792) (lf 5436219409) (lf 5436219409)) (node (lf 12416630936) (lf 1026920777309962294) (lf 12416630936) (lf 12416630936)) (node (lf 6510338139) (lf 138004682506350) (lf 6510338139) (lf 6510338139)) (node (lf 3440925) (lf 114361558171728) (lf 3440925) (lf 3440925))) (node (node (lf 3959676955) (lf 9150539907251877609496) (lf 3959676955) (lf 3959676955)) (node (lf 8412670170696942895236) (lf 1035951066443415610) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273482279) (lf 138002266783818) (lf 57731273482279) (lf 57731273482279)) (lf 3539285)) (node (node (lf 94569074278532) (lf 1026937269984591912) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832771269) (lf 9150621005030519259220) (lf 14832771269) (lf 14832771269)) (node (lf 16040943847) (lf 855785093397463048) (lf 16040943847) (lf 16040943847)) (lf 83572212269080))) (node (node (node (lf 79790579942186610048679940) (lf 116557561364544) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702699) (lf 116553870164020) (lf 11879702699) (lf 11879702699)) (node (lf 1827015) (lf 1130500273425743892) (lf 1827015) (lf 1827015)) (node (lf 1810621) (lf 855768597501820954) (lf 1810621) (lf 1810621))) (node (node (lf 10403094675) (lf 8412490000317058220056) (lf 10403094675) (lf 10403094675)) (node (lf 4362592311) (lf 8486403093894271664182) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 134701181108260) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178801)) (node (node (lf 1279072873453092876) (lf 1026915279751708712) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 44535120453701) (lf 981901273039798336) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 1103490773510832196) (lf 135805726941351) (lf 135805726941351)) (lf 3375461)) (node (node (lf 126456052433063) (lf 94561892728876) (lf 126456052433063) (lf 126456052433063)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 17181573296) (lf 720657313635139596) (lf 17181573296) (lf 17181573296)) (lf 116557561364520))) (node (node (node (lf 1155211) (lf 1008922874092453972) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681310224) (lf 981894675969933364) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52233044189259) (lf 1130494776270176282) (lf 52233044189259) (lf 52233044189259)) (node (lf 3252619) (lf 828759099465662500) (lf 3252619) (lf 3252619))) (node (node (lf 117108257235091) (lf 7822239225953552613400) (lf 117108257235091) (lf 117108257235091)) (node (lf 21475369008) (lf 9150593966940080570422) (lf 21475369008) (lf 21475369008)) (node (lf 1859683) (lf 134701315325990) (lf 1859683) (lf 1859683)) (lf 3440955)) (node (node (lf 123705863954585) (lf 900819985864507432) (lf 123705863954585) (lf 123705863954585)) (node (lf 57730333810761) (lf 1117018059967332416) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738601) (lf 138001997692998) (lf 66527500738601) (lf 66527500738601)) (lf 3342703)) (node (node (lf 90068884532267570048622602) (lf 9150404810258172526636) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644407632502259728) (lf 1103478674856214536) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056419) (lf 765699906978791436) (lf 2056419) (lf 2056419)) (lf 3892740107))))))
set_option maxRecDepth 524288 in
private def p34799 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fa83dc28b053141e66a983db1ab941de0408645041e083401180ab1f0941d61be803300c541ce2b88eeea0e305cc7d0506f85220b941684f9781863e5a3d6c7af0f5a3de2836c60d05160b4437d87af0f1a18da835cc810b26323a834c0c9025a01aa782cf0517e1419e0a384c919294196323864f1dfa177a831c3e9016141861fa84d6a08f0f741ec9046a0bf05e415882f6a087065c0df50378c26410a7f3d03704e23f9a82ec3e30bb9410e1459042a04315bc79c9020a073026c7dd86d2a06f09d481c4cc3998640dc618505b8c9e3dd282cc0c100d53f5632386451a223ce4687467f80a6094404d86a70cfe1b2c7ea4fd7810609a43228211031e3f5a82bc1950a9e074a82ac0531f3e07442a78d0ea0a71e2c365505183c607a45fc4cc3843a085c6614c59985231640aa8c7aa09f04c4035504d8f161a4a825c59319ed4126323864507b60f7c823ccf71e7233d2822c0bf0135410e14c8f5f05a141063d786faa07f150c2a78d7ea07b191c3228f39187a0ee46bb503b8822062a7fdc6d31ff609f281cc64f0bb140de10a8c2ca06b33dc2a78d72a0673ff4044469d8f3a1a727cdcf9b04f940c61508f9ea05f191c3228c7f191e153c79c8c8c9de717b43268ef30f0540b6346866ca05735dc22f8d909f5314ac2f68fa90ebd40a60638fb2a04b01f4812805308be345c0b3809b0d4e19fc17786cb05420742812c0b3017e02ec05b8ca11a262ff48128c30a04f1e743695025825a00f41c5806c9feb3fd4365502380a6403a810ccf7181e403c05d8f32a03f1a8c3cd869a9fe302dc10e827c9fcb01fc7f2468587b60f7c6b946838e46026c34286ac8cf31b1c36686790d061a3c3908ff0a03b1a9c04d501b81361a8c35386790cfe1a3c38e8ff19fe2018a80cc09b068a1a9c80bc78b0e394056029805519e9404e0c78210a0233e8c6a3500f832a0732806c54f20170c1c1a5500980460842803c6470c8a0f6c1ef90059a4a3ce469150039e7235ea7e9cfdb1fa540066468f39191d3ffe15c82f69ffb1a747fdc79d0dc13fe604283e301613f4e7e98ff782de329a7fac78b0d4d1b9634186e49fe73bf42ee4ff1800e0d127f7c07900f632027f6c0bf0176304a7f5c047037d3fa61368fe782f20bca7cbc07f1f2d3f9601e808e9fc7017c7ccc09b1f321a3a7f0c26d055e076235cc77b0d713f7e2448cb89fbb07e42dc899a9fb70abc1774fd984d20bca7ebc24d00a6026c353867f05de1b2c15081ca9fab3e7c15082ee9fa709b41794fad9f5a1b1a7e8c79b0d8d3f3e3ce86b69f9b194c3228243048e020c1348fc89f97091c7e4c19904213f1e3cd87189f8b0f4402a81671f87026c3538fc18cfe3efe38e83429f7b026c35b8fbb8f3a1a927dcc16f1f6f098c1794fb582de0bca7d9c047011d3ec606e811a9f5f04dc0354fad8f361a3a357c79d0d5d3eae1c584649f531ebc3c14f27810a3c9a7d3c6830d993e963d18770838b1b3404d86830d5507060e0801903893e8e15882ee9f43191c0a7c081029d3e7e0ca81ca9f3b09ec7cdc09b0dbe3e663cd86a29f2f01140474f958c8e19141ee83d91f27360c79c8d8c9f033e041774f919f1a33927c7c09f01420bda7c6c19703b13e2e0cb81da9f13006c01381be9f0f010c77f468d8f5a1a343cfc79f0c993e163238f838102054a773c61b1dcd3e061588d4c85e310442eb42ef85e202ac1774f7f8c8a09c42e680ad05e51be630c832d09721142345c68b0df13d7e7af86fa8347186431f41a18342068c305463988921cf431c86898d121e5a7bec4ab09c13dee0a2815a9ef3186c3364f519ea21bea7bbc78f0dd31e8c37446878f221a1c38682f89eeb0fe42ee4f638c9a138c7b187a09ee718c47b8c6150ce218f27b7c19d00513db617d87090d1a1eb47b5c6230cd93da6346870905f53d9e17d82a91ecb1c24379c7af0de53d8e3d187548dd71bac17d86870e193d863d68f5f8f5e1b9a7aec29b1e53193479486ea9eb7183431c47878f0e17b27acc6bf0e771e4c39d47438e861ebc35d46b58d121ad27abc7490eb61c027aac7371ea71ebc3a14f518f5e1e327a7c0cf05093d3634386f705513d2e35f8f498f261baa7a3c4b9066e0f0a7a2c4b307620f0a7a1c4df1e831e443c987569e7f185c29a4f3d8c460b7c1534231833208c41044f3b819601aa79cc08507d60c4c1d94f37824e3cd606e81028c8719cc3214f3384fa1b1c3cd86de9e6318a43204f2f814602b40c24f2d8c1e14c4795c64d0ec63ca63c987a4833b066c0ce860a9e4f0fb41d94f258c5218f2791c0c902da3c8609681829e3f175c2ef82651e3b0fd40584f1b896e0f1a78cc6270c81100e1e784029e2f12fc2714f15819205b409681849e27032409c806a9e2311f477e8f04831b12dc1e54187831a027c0c34f0f8c2a190a786c0ab03113c2e065806e9e131c64783c79b0e5d3c16607848918313c0e1f283871e030c2c1ad4eff819a0e340374efd82e213ac77dc3e709ad3be6066838d00d93bde32682f90f421e8c3854ef5891a19343a18ef38f5e1e7a778c19f04113bbe30686370a563bb63c787618f461d82775c4b70cc13ba6251848e8817102c20d80b09dcf18dc772c66b1dc71e34770c7af0f593b7e306858308e618ea76ec60d0c3e18e276dc42f086200a276cc29105b60b3a31ac60d0c69) (ReplayFast.packedGroup 6 0x1b4c3938d311a463ce4692839f1f2a34cc80dc59307453e5632290f2873f0954166800f002205241cf82009a6341c488590c11fde0bac683825502c6014404d86a70f161c7405680a50c8e191469883711f2a0d14180830721a13e5605680ab0c8a14f42a090f885d705b4175468383ea0dc47c842eb8d06093c32780ad0c8a02ac175910b0bbe17342b0853d20e243047f781630ca631ec6508cbd195a0b340fa83711f220f5c65783b90826090c614821714053e46028901a8d070bac88580ad015619142e685610a7a41c48608fef02c601448888f91194232f46568cb904961a0a7c8d11105d6442c05680ab0c8a17342b0853d20e243047f7816300a205bc8898d5b1aa23564341c37107ba18f6341834885d7442c7e9912f0c7a442c8608fd3222641c47f7816300a219147c8870501360bac3538c7b19421e2c1668b150e3a164c874470587b644da175c17122163f4c86091130c7a3e448388fef02c6014404d86a30d521e6c3bd86df0e0a199c8848d17059a0bac15090ed226233727c8d071221643047f7816300a232fc68d90d302e2368c7ca809b0d461aa43cd877b0dbe1c141758f91226307bc10a827a8c7b18f40b68cbe8c7b0144838910b1fa64304889912f1fde058c31e91310b2644dc04d86a70f161c74874509d86020c3484e8342a1d344dc05680a500a2191c32286670b7243a40b88caf1e720ecc6568301061a0d141b28caaa1d302b405280510c8e19146c48f39076635ec180830d21d144de3238645222e0f8489b5131994205c43338d168c7b3fbc31e9131226705b4650513182c6191c32282cd0cce44c489986d30f3a1a9404d9117226f0f7c0b89002a26b3ce46c451338c8a07fc13b899ca2630f6c04d86a50f3a1b4c393820100220e8a897c16d195144b610c8ef28d0b1a146c183d71b19448e351809aa22743dc1278d0aa21705b464f816d02f632e40b69071221631ea887cfef190206540e250018c8e19141ec83dd2001442e8859123015a02ac322910f0b9a14f40b6816300a2191c03c9113225607141ec83dd21c144ae05d80bd1946174c659511381560294322818f032a444a885c16d221544a61b58404a24f191c32283d907ba354c892cf391aa1448e0b6817922460964654512382da327a887c179221e446e88d825b04ba33ba88dcd0504b23572887c16d197e446c0bc817b20e2191c322912319fa356464a910f1a2e0b3489283db07be400e8018d88a24b443c68b819520e2325403c8163015a029402886470c8a026c35286a70f3a1e2c369871d0402164c6c48f39076635ec180830d0a9e43a68748d6aa21f41c464a807902c602b405580a500a2191c3228211004e063c0cc83b319ba36240f2803107b6071404d853d0a9e1a8c6bd879b0d1e443a891c16d02f2199c65451218cce342a88fc2a505463bca88cc6470c8a4464654511d8b262ce288dc16d02f205ec83880ab0c8e191405d80b5017a31ec6548cb9197e328c6148cb3045e0ee46509119995e0b342c98489167107160e281cca22f191c32283db07be438288ac5931a15444e1088ca0a22305c40be8ca8a21f0d6c1ae80628f0b1e8c3c285eca21b0b744bd510b83da32f2884cc9502e231ea871c2df21c5441e3238acb05ca2c32882c1e9220707b4698510180a20794018805ea1ff0e046ab50fd8a7a173287dcd1b217a339287cc5cd1a6543de12a824b1a3d43d605680ab0c8a0f5c1ed8d7b1b4643ce2b085cca1e3164c6c450478c8e191482350ef84ba346a875c64f21d61762876c0ab1f193e4615080ab1f2143ae2b08caca1d30d941a250e78a7a076a872c3e11f293fd67fa81d0a1c7191c16e8abaa1c332bc79c8caca1bf42f468c50dd994242f464e50db83da356a86cc21305093eee009809b1f7619ea86bc6ab03f61d4c36b4fc98c8a331468380831f91435613285cca1a7434c64c50bd833242f2869c2cd1a3543461d98d24a19f066412150cd8e0e1c8a117c07f0c8a08bc106501fa03e026a865c047046643260cc81bea18f1a9404d50c584ca175a861cd07059a347a860c083214142fe84082fea17b1914041822b041d3f860cb8fe0a17704d416450b982aa30e285bd04d0d3d42d616681faa16705d47db50b180f607ea848c60d212142be13b82fea15b0b7417c50ab8ca6191412382452153097c10850a18c8a4282853c7b10dfb1e8c37e4c55a0e218f2350c7070d4124f60628239050918f649e8c550be217e4327863d190e0b2409a8c7a927b24f4643812f18f53ece03f80c504723eca852cfb9190524f649e8c86a1031e44386493d927a42043228a6914f20b741588c88a1470b7481b493d81de19442f886450c02114c49e50a1833e099c108509f927a23d407a8a92927b03cc07d893ca13b0d9464546818ea61a0284dc637213319343c787a30f41424e2fc90858c021192840d0932102421231cc60d084611c425286388d131a2439e509784c23e3284acf4109c1424e1779088a123186c31b47458f461d12847c7a30dfa41ba846c61f0c6e0a9c0f582f8a11709d47b4c5b70bb11bee7b486fa8f231e4c3c85089a0e23222843c41909f91ce63d18738a107184c145829aa10319148419080a10b191458a908385ca191416e8ad2a1030b7c561507f882a1772370c2010daa1b4c3c5879d0d961b8483ecf9f05be)) (q (ReplayFast.packedGroup 6 0x1a3c3cd86c70da2403c0e581fb0a8a14fc151912ca29302ec1ee85470d053f1682f8271049202bc05384890c8e19148a491391aa635541d983011f89452682f826f04ca092405780a70902121c2448167028a01e402886470c8a45248a58f3907660c04186916919f2349c6bb8d6703d202ec1ee803306ca32ae655809aa2d3059c03c8051017a0f4c7e2809b1ac21a8c1bb915d8f361cbc200514b80a22f946c28d2519ee02f41e9819503d2026c0e286a30d4a1a9c3cd879d0f161b7c36986cb04fa08040e585b10a0e447a8a4d05f04d612240b39148a0bf1224175914b20be0fa48ab9166a0bf0bac32886470c9e191482f9169010a45728b5c4bf163945a68a5848905d6459e1798d52a2cb193c2ef505fa29612241f7905ea2c73ee4692516185d60fa42e9915322c202c4692865322c5452e244814505d6194c8a583e90ba6454c8ab8d111a4a4584058916380fe30fc12182170fe545860688caea2af02148ac51538ca61914041820d042202c40cc9156a2970bac32886470c9e19148a5825522a602141f7915d876602c418683cb018a177a8a9c48902ce01e402886451b0a02f41e9809b0d4e1e2c38e86cb22a6173429e915d1ae63e5467b8d8b22bf07b4807515d87a601441b58348a2a701e42448d85017a059c02883d301361a8c3cd872f07e635cc1b59152a2b7003c1a151539b0a0f4c25f83fea29712240b3807922a645548a4cfd52292452a8a9c6451b0a34441e98083214208448a3818f0332454a82fcd5304e2417a8acc4170161417e82f8d3ea2af031c1235155810619141358211004e191c1f783b2a2a701443228d731b0a33dc66983f3017a0f4c12c81e50b9a14f40e2514987ba122403c82eb0ca2191c3229147010a0fbc1d9802706020c341e5914901863f14058826b1a25451e02886451a22361404190a104d602f48a3514b8682452c8a78ca0a2a3093c885514f87d217fc2fc864501064284135914d8ad617328a5c48905d619443238645195e02141f783b3004e0c0418683cb010e45247e2911904d608427e2c079017a0dac7e251498c8a092412780b104220314683514784220dac67b819904b2334c87cc09b03ca00c4655c6a7209a018a175d07105d602ec05a80bd1956320c6128c910772174c87c51459f2a348c2e98d76995705b4655514198920ee46c8512b98a20ee46cb51199a2e30c4689848907723442885cd070ba6344a655d10b1fee0bac05a8c29017a32cc1dc910b218232846558cbf223205ec65c4caba2560bae8859071015a02ac323864519560bac6468f391f2a43e2175c16d05d544f66a9913b8b260e92898cd0b1a2e199c68d50f5859a0522175c17b05d543c61668ca885d744ec8858cab05d643047fb8ca1197e32a43238645059a32b459c8f390e0b199c87846ad8d5a026a175ccab05d641c488590c11fde058c05680ab00a2191c322870502de05c489c90e1226243d404d86a50f3a1adc3698727227a44fc79c91412036450e3338d88a283368c2448f92a27f360c3338d7aa27b41c488590c11fde02ac0568cab0e0a05bc870816300a20bac0b890f501361a8c3cd872f1f2a174c6bf8d770706100289bd0c11a1e3e5488850e1a1c2095412b8d511f2a3572870d0c11a16343c7ca90ec8e0b438489d8705197d44467ea83db1a354386870817d2216430489d911121d343b48745111a1c244ec6559071221643047f7816300a2191c322809b0d4a1e7435b86d30e4e44dc6568f39197e4444657901b873e406a870ccb91956191c322848921c143d605680ab0c8e191489e90e51af643d489a513d9f2a174c6bd83d31aed3e4e32386451f2544ee655910b015a02ac7ca8caca273191c3228d511ab23ce42448d52a2633f542448d16a1d3342c12b8d5ca1cf0ecc873830d1a9d32ae0b68cab22163fde7ed8ca6995732a48858ff720e243047f790e902c60144876809b226205b46555131a1d23fdc8859071015a02ac05286470c8a43e41d990e7061a322a655ccab20e2442c8608fef21d2058c0288ff721da026c352879d0da61adc89b82cd029200348985137a21644ce8608ca0995705ec0a2910b21823fdc87682d921d20bac8388fef02c602b404f80ab014a191c3228cbf194232e486c911919560c341d9513183f6084c1759109813e02ac14250d980a2026c353878b0e3a1a943ce86d306ca0c0c1a2853d03b6063c86c81faa1f3442c860907121e731548358c98a1df164c1d350ed84aa43ba873c6a70f161c74180802700a20d948738344a1d33fdc1ef83dd1b4605c465f4ff786820bac88590c120e202b405280570ca217c432385ff0c8a174c7fb83dd07ae0f446c88d13192236546c2817d06e20ecc6aa830d059a0e4c29a8d6707962c7c2928fb319ad3fde17580ad0c8a02ac2e985cd0a7a442c83890c11fde058c05280511fee43b46ca836b21d21002876cff7015a191405585cd0a7a41c488590c100a20dc41a48fef02c61c743c586a70136095489950e98c8e191439887350f161c1c38e86ad068a026c180830704aa0ecc6884ff7a25e442c7ed8ff6a1a33f6c6a34d31a09a1cc2175c2eb1a62347c0b78ca29a63442c17580ad015634c48038d331f2a348c1ee8d2d02e2328a698d10b21820bac683825520e2320c7f78163015a02ac02886470c8a026c352879d0d6e) (q (ReplayFast.packedGroup 6 0x454612e807902ca014404d86a70f161c746888ce722a245fe22f8d0ea2a3014480650fb843240446c690fb08be1a1287dcd1b0106428416c911b02ca01e4028809b0d4e1e2c38e90fb228f117c6c150fb860e43ec8a0c36f1b3d43ee0288342a0cf1a9c3c586cb0d461e6c3478d1b0106428468282d922360bac028864521f6097c0f28191220208440e5811d00460a8408d501182ca01e417580510c8e0fd426b84d920ce43041378f951a1e45048088d190e321c741b8879b0f161cbc353840522a2026a833c48321fa419c22f9141a23235cc68783cf229e35da88cc34107ae0f44688914f1b0943f6127825919d1419e24183f502ca01e4028864501361a9c3c5871d0d96404422f8d0f20ce09ac87e50d18c9e09ac8a985dea0cf01443228cf51a1e348c041826b042207a40c781cca0230fd402886451f8a0c1c1a583430a7a0dbc2e6826b1a293f161a08d11229e451a241c3f50bfe17e432282650b9a117c2b5421984323f1424190671ad640446ac4d6ba1a201e40b28d6aa1a302d405e91409ad7368c12b86450c8e3ce46bd83df00a2026c351879b0d3635ac696905b1b220ee48be8c489ad719143238f391ad6368c6bd83df04ae014404d86a30f361a9c3c5871d21a21cbc175826122da10046c850d19b4635ec1ef805119fa153c1a4506784323f146d186450c8e120c79c8d7b07be021403c8d17214233f412d854f21a2122c6ac816520cd43467e28d17090602ec88c825f1a59419e04290a119fa35ac32286471e7235ec8338f9103d234b26b5c6450c8e3ce46bd836506d635ac1da8d90a0cf19143238f391af60214175825f0a7e45b41b58d90890708647e28da305d617fc2fc86451b12120c05980bb016a02f465c8d2d189236447dc807f1ab208bc68b8593059a419c13080b107ca35ec2b28da10a822d2a833cda319fa419c2a18da0a0cf17fc2fc86450ace2d2a66eccfd1b4617fc2fc86451af62f9e2b7867f8a9e2d2a117c25f045d120e10c8fc51b4636241ed84831ab2122c68b85930cfe434467e467f84323f146d1848b1a2e01e409e86450a9234b40f4867f20ce26722a4c2eb1f6d122e1758fd8890708647e28da307b601e4028816504ba026c352879d0d6e1b4c39384832182406c68b448384323f146d183db00f20594028825d01361a943ce86d319fa120c68b8593059a065410044839f8a33f410c8da307b601e40b2805104ba026c241848b22fe34b40f485488a9b153c1a545498106097404d86a70f161b2c5f386451f36084c107818f033207140e58cdd0a9a1524151821f1de545fe04186a30f361a6c7e280790c8a097c117820d1892084c88f517d842e447a8bdccf50a8234028bccfa319d945de1798d50a2eb0bac8b9c2f319dd45c615082f6a2db02148b6516f861a03141e5516d87c6034c058508585e6446a6aecf811ab93f162fc86450c8e3f1479c9084a2d7193c2ee512d80a234146c18d331ae207a4019836500c5446604282eb016602ec05a80bd223202c41f18d27045e310a88fc02d01113f16244821921ca059c03c8d8d223e44b4688916b1aa609b413191631f8945ae244821920bd45a60978182a25b086488f84891b1a09a489651638176458c657512d8cce354a88fc21909120bac8b3905f8cce36327e2ccf71a4a07a433f46e19f7232ba240c64f0bad086603c82eb00a2191c3228145090208640428f3907de45541d98d7b1a2e0c041868d6b00660d943708d910772312405a8f09049209941378d2d19fa085c0ca81e903f6018c82686d49e130fbc8ab46e180f2014405e83d10dc20924132826f04e234b467e8d5903d2059465546e187a202f432285cd0a7a1004784914a843312040a2807900a2362410c8fc504920994137827104d634b467e8d591a2e02ec0ca81e902ca417c6bd911f073a1b8288fc05101360714351853d0f363c0c3478d6b20ea368282fc3d7038a151c6d04fc584320fa4240814505d6174c6968da103ea32e406887d30161165605d83d70d0508662408d890906122c5f3814500f201446c880bd079e3f14124826504de09c41358d2d19fa356468b81e9032a059404d86a50d4e1e743c586d30d963e6c1008f9f0432165488f4fc5890236246c883cf05d63f148968d1720be05941798d58a0bf19142e6853d090236241e780bd00f201448ae8d5920be44e46bd8f9519fa3684129819522bf07b40e25139879e01441839138a2bb19142e6853d079e02f403c805104aa026c35286a70f3a1e2c35b86d30e3a1b2c1cf914b1af63e5467e915f1b41452e028913986d60d12896c6450902364405e807905d6014404190a1041a084467e8213033202c466e828303ca34b412681411f353f162408d891b223f146ac90f985d60bca82fcd89079e02f403c80510e3a1e2c353809b049634b47dc8cb88287050c0094fc589020fcc6bd836b01520f3c05e807900a2059429f8d171adf09546b1c09b22ba1a8a29fc0510c8a42841088cfd0332096487c8cdc890301e40b3905f049209941378271090244e468f8cef2292356a240cfc520be1204243848902ce051403c86470c8a14fc79c83b5082a104c8b586d11ac20df46bf46d186e20d946b74545817602d4619453f84d609bc132824900a22f946888d2519ee02ec0ca81e90b8e362c8a48d731e06358c019837d00c6) (ReplayFast.packedGroup 6 0xc260a1821907da0f9c1848407045e342c7dc8ca0880f050c61c8fb918510c263288087078d050e10c8647028602f418484071acf3bf422f8cac880f12ec815439187ce0fc46bb43098432050c05a80bd1ace01fc05d8d6118da0b3405982eb00ae17fc2fc8341080e43b43b88309225615bc1dc8cf90776153c3688391164143b613080b0880f08641f684069acf191c6218efd18510c261a086470bfe17e432287710ade0c2477e8caf197e327c2c9867e861336146cb8593061135863238ca31dfa349a636c647185a3bf4650822f185130b6621822f1a252f9e68d822f18a11dc62ff85f90c8a4402203c143017a02d405d8093043201441f390331b0a349c6218307045e344c1668593080e1e7438d83430c8a016c4ce44078d6e1b4c393877086130d042ff85f90c8a2f9c67c414384320bac323864506123ce41f684d7028630b4203915f21f6193c349c3f90bbd101e04286470c8a08641f683b3061a3ce46b082eb09ae136467a8c6d20ca348c87681e9006601441bb80630d261e2c398840698db19143238f3907363e4c1ea84151aed30b60a1864704320bac18483ed09ae30b432783df07a2460c33b826f22be3c242ef4677810a191c32283ed07660c34180802505d6135c832841504aa01e4175805119f2349c6b3819503d200cc1b280630d1e1e6c33b86c700263e7c06b82a118da046c0958d42a307191c10c8d9722533bf465f41438c8e0864175830907da135c26c80850c8a0ecc18683011e7230b412a816500f2014404d86a30d4e1e6c3c5869b0e5e1c748948d610066050c8c7915f1a46460c81e82170111460e1bb83fea2bf0214323864507660c34130916d016203140c6414386120214323864504320fb41d9830d1e720c04616825500f20594028809b0d4e1e2c38e91291ac200cc352879d0cf606540a1512980a21b441a1430984320c24201912920353e561378f94a25308641848403079e441622f90fb8c8e43b66bb8efd195943ae20a85dea0cb17fc2fc864504ca17348c2856a8807191c1eb83d1232d0c26616825502ca086403c805101361a943ce86b70da61c9c18484030ee2406a201c3090432100c80dc45f1ae53bd632382eb09ae1364322826f0b9a3bd483290ea9deb098413a91451f2a35fe20283831afd100e323821905d6154426b84d9185a095403c816500a2026c351879b0e5e12ec201841520553676028853d220a07125f2c0510c8a17342e9853d22be36522a8c3f107ea360a184cc2d04aa01e40b2805101361a9c3c5871d0d4a1e7439386d30d6e0b3410c84bb0aa21dc45f28d8706120d0a6c3c36f1b0d0c26369807900220c2410084a70b1e3bd2678c0a3015e0a123b8c16500f2406a2a8cc2d059a193c87d85510ee2363413791610bbd1dc6616825500f20594028809b0d4e1e2c38e86a50f3a1b4c35b839f19e209bc8764551a1f630b412a807902ca014404d86a70f161b2c352879d0da60b3410c84bb1b3a33dc692819503d208040fd900f0b62141c2cb85510ee21e8c3d886689b3b30b412a807902ca014404d86a70f161c74352879d0da61adc1cf834306e20dbc6ce50fb985a095403c816500a2026c351879b0e5e0b3410c82eb0c8e43ec1308cf11b1a0fd48b084d71b0a13648944cf1985a095403c816500a2026c353878b0e3a1a943ce86d30d6e08641cf8cf1214143ee1a082190bfe17e432290fb1b1a0fd4880c265229943ee616825500f20594028809b0d4e1e2c38e86a50f3a1b4c35b8219073e33c4850826521db45041a150a180a21914819834306960dbc29e85cd1b3d40ce1f383f51b2d33c60289182985b059410c80790c8e1914616839b010a3ce41f683b3004e0c346788d0d21424554108820f04be084c8768f9319ea348c6b083d503d200cc81e9033231143b632286471e720f7c1e88d71225644b401990b701113436323839b1faa0f446898efd194133c632383ed010a19141d9830d0602009c79c82d900a2343485091550422446c12f809b0d461a9c3cd878b0d1e1c748968cf1220233d2678c05106860d2c1b2854f19e1343632382eb07da135c26c80850c8a0ecc1868301073601447ea8d0d23220d9438c871d0f361e2c39786a707fe026c68982491e1243b2616c2190c8e43ec61683d507b6465e6c291959dfa32ba616d0fb04ba059410c807900a2026c353878b0e3a30b48608d1122fe464e8608307232301441a1918d86de34528c1c36b068530b687d825d02ca08648a88c2d230608640b28079231a463e22f8cf4a31b0974028809b08be440604186a70f161b2c351879b0dbe1a3c12e82eb00a2191469181e92312084c1078023031e06640e58cd1054244048c5c11d0235462612e827ca307097403c816500a2026c353878b0d961c741a0918319ee40d469281e9039a00441a5518380f2014404d86a70f161c74183854d23060d0a8c3c0830d461e6c34780510c8a08440cc8cc1006207bc031918386de33ea2a6c30700a2026c353878b0e3a1532616c08300f2014404d821905d6191412f90bd045e08341088213031e30b48c191858ca2191c32783f109ae02c406980cf09f9460e351879b0d3601e488f8c3c985b01e4028809b0d4a1e7433d8c2d0062460467b830702854606028854f03ca0712616c6a50f3a19ec03c805119a630b4183802d0285)))) (q (q (ReplayFast.packedGroup 6 0xfc405780a90286191431e836b0aa235cc1d283a10b26001c8cb463d80f20594028809b0d4a1e7439386d30d6e1a8c3cd868f07ea0fc41f681430c7a35cc66883a08c7b01e40b2805101361a9c3c5871d0d4a1e7435b81430c7a0b34669d15b029118f603c816500a2026c353878b0e3a419c8a8854f217a3e4489c81e519a514fe0a1807900a2191c322863d0a7e36646708d5919de35440b38f391aa6466488d809b0d461a943cd879d0d1e1c9c1d090ff233946661758265233e356c685838304a646826ccc6470c8a0f4c1e7900299c314fc31e8ce1223644fc6cc919aa1bb033c0584d998c8a191c79c807902ca014404d86a50f3a1c9c0a190dd070236648cc91a71b3d366603c816500a2026c352879d0d6e050c0078149059a366483350dd8c8a191c79c86a50f3a1c9c35b86a30f361a3c0b2814300f2014486e91a3059a05240018061023a46948d3d0ef228546961758d8b197d468e32286471e724666352879d0e4e050c03c919920cd4376352879d0d6e1a8c3cd868f02ca050c03c82eb00a2001c007806100c6052408e81e5059a43746c5c0cf0305340612f919e99c3050c17586470c8a1dc413285cd1e7214f48cf8ce11b1634046738383059a0d5458d4d8b82ca050c03c805104b2026c352879d0e4e46841c183a11b1546860288d62a1bf014404d86a30f361a3c0318005038933860b2807900a2001c6708d010706339c86f82550135467e3228083041a462614180b0a1bf0bac02886a30f361a3c3978061080a047426c8c9f019e0612670c01102ca01e402882590136071435281ed03ca1e746c58ce10d6e1b4c1cf90de8a7f18f40a1807900a2191c32280a9015e0f3429f8d591aa2059c79c83f31aa6446c6ae809b0d461a943cd879d0d361c9c1d08007231244ee89d8d0aa3131914117820d231230e28cec051000e436c03151998cce0e846c4453f8c7a01440a19199079a01e40b2911b0136467489f919b0a7e0e046ccc6671b314676352879d0da61adc0b280791f26419c1cf919ca33733f43338d048a7f466c29f519d8d4a1e7439383cd028601e41d08f928a7f19143238f390d4a1e7439381430a7e419c1668351163514fe0b283cd015e02a40a180790cce14fc6c490ef1a2d466e352879d0d6e1a8c3cd868f02ca028c0a1807905d60144003800f00c2018c0a4811d03ca0b340c190dca33305941e680af015201e432283ef07e635cc67a825901361a8c352879b0f3a1a6c35b86d30e4e0e84003839f232f343c117820d187a4626109808899a3059403c8051000e0e7c0318d0f03ca42f4668463d80f201441a083d106d618f43b8911b232e35640b39188a32f0d0431e877122360dac1e8807900a205948c4c09b0d4e1e2c38e86a0a06b339c1178c2e8d430d041a1834906020c1c8ba90351b1918f61b583d100f201443508d5919de059c8c48d5d2236153c31e518987a2050c03c83ef1aa60c1c7e291390a8e356a7e2c71b1a7b1e7439383a08e4730e41178d0a8d430f4403c805102ca1a8488d809b0d4e1e2c38e86a50f3a1adc351879b0e5e1a3c0b280a306d60f440a1807905d601441a18349000e003c0308149023a0b341ff906709b2153c0c28c9e8d430fbc0b280af01520dac1e8807900a21914184809b04aa09647e28ce7060e08bc1068343185e084c39186a1223d0c2602886a50d4e1e743c586b70e3a0d0c10cc165028601e4007830702920b347e2414385d608640a18309017602f48b38fb71ac10c2618482192312117c7d18d3ca323357487cc27121f1462618482190286440622f8d50a0b70fe432382eb0ca219143b882651e724614370c07f078d0c2610c814320b60c247e991668613416c37083410612050c10c807900a2191c2ff85f9220235742b783df19f6101c38e878b0d4e026c0a38d6122d63bf464f854f03d2266a8b3c64722cd45362ff85f90c8a09248a6518386020c1c8ba8d84a203416c1a0830902860864323910104e2459e6aa8efd195144062ff85f90c8a4532842c26f22cd416e370864704320bac18484d709b2050c82d836b07a201448b382711fb60d0c180830722ea354a370c21905d6050c84282610dc245dc7ffcfff19511b8684282eb0c8e086418484d722be050c88086e11aa5440602883090432191c17584d709b20dac1e89100a2cf0f4432285cd0a7a459a8bbc6471dfa3ee46aa508582860d0418487711aba0f7c03c82eb210a014467d871d0f161a9c0a0809a99f70f7c1a0805119f60c041839175206a361c1a451758c8e19148b9c08507654216124908499f70f7c028834306960dbc2a78cfaa2cf3f6c1a45101860e40ae1a18fdb8e321e6c397840486130bac057814304320fc48bb82eb015e050c10c83e706120bcc6aa4fc186d601448804309828608641f6902b0612354c7ed8d3e86130514815814304320fd46ae830904ae0dac1f883cd015e01e402883070b26459c0ed818f04023f0436a51678bfe17e42b2512b81361a9c3c5871d06d644061838342a057050c10c830907da02bc175902b22ce08641fa85f907e217fc2b781431aba02bc17586450b262d2c2a79172a057050c10c83f51aba0c2412b83ed079a02bc03c82eb00a2051c04d86a70f161c743659175032a153c89c81d322e2354a184c21907ea0f9c32783090bb9101e128825b19d1) (ReplayFast.packedGroup 6 0x43a404d86a50d4e1e743c587270e3a34f43828ef31ad6135c8af88931b0e0c1c5f490a08e0b01e402880d92182098409f830916de43a404d814305d6191c3828cf5859a211433380b101a6365a5b7c27500a219142e685d3221614f46aa91831b2a09541b89018861304fc06c90c100f201441848cf521d2026c5b78d5507ce35625b7c6a50f3a1c9c09f8cf501b243040a1807916de35ac1f383ed20662fa46c24cf587ea0fa46c84309827e036413090c1028601e41758051061243a404d86a50f3a1c9c67a8d3d9a1635546ae916d17d2354a67ac07900a2026c352879d0e4e1adc051813f01b209840a18705059a43640a486671ae2003c6cb83b50742417a184c07907de0fa46c28d551a260c1c12a809b043334f4352413f81b209840a182eb0c8e0c2410c81651ffe033c058813f1089086610c8cd181b20bac13082f284330c2406c8261028601e417580510c8e191410c90e101361a8c3cd872f19a233d477a8d5d1ab2354479c91850a97152c6a94ef584c243040a182eb0c8e19146bd84d7228e457c8bf82cd167221142c991851ae535ee32386451af6345c6d18f39059a44746c44cf59f2a3bd46bd4cd180f2014418480d904c20864870809b0d4a1e7439390c10286191c3228cd119ea342c7e0cd5d1aa23ce489e4cd18612036413090c102860bac3238f951aa2343c1668cad108a437210cc30901b243040a1807905d60144323836b04323344874809b0d4a1e743938ef31a1635746ac8be909ae457c6a94ef38d4e1e2c38e86a50f3a1c9c35b80d92182050c03c82eb00a2191c6b584d722be0d0c449800f21e935ae0a180791b46345c6b58be91b1133461b5834101b209848608d7f19a235626bfc36b05d6014432384d709b24212668c3f90286015c32386451a2e45741668cd11b11086618480d904c243040a1807900a2191c322821921d2026c352879d0e4e33d46858d5d17d2354c04290e699eb0c2406c82612182050c09e82eb0c8e199406780b1108a199c86946658cce32fa10cc30907f2036413082eb0ca2086465480cf01620b9e03f8085078d086606c8261061219142e6853d2182050c03c82eb00a2191c33280cf01620214422821905ce026a332c36b06820fe40a1807900a2015c32386450cca328404d82cd043233464228b1b07660c8c1c9430981b20c247dc8ff697d30c1c877430986122f961fc848096df430468b83ed11271a9c3c5871d2182464c68847058cce419a184c0d92182050c03c805107ea0fbc1f986a1061235446878d7304aa026c352879d0d6e1b4c393839e8d4305940b38d58861301e4028830901361a8438282551a6d1c1606c90c10d423422184c6a107de0dac1848d368d43036413085c50566077a332cca904aa328210cc6a70f161c74352879d0d6e44e48a582191aa503661758fb701b10e967fa809a81b7094c7cf40d982860bac3238645074a03646aa80d301b60f342e9907903a6449206dc3a501b2036c31ed1671ab1036e1d280d91aaa034c0a1807905d60144323864502ce036c2e9911b1aba026c352879d0e4e074c6a88f391aa6152c058825f2275152e32386450106445444a41d39aba33bc32385ff0bf219141a0854f0ade224c5e78b370162097c685828103f228ca06dc3a501b23554677807900a20f8c1f283e91aa6354488d8d5d060e153c04d86a70f161c741a283711ab503661d280d901b6120c8828647079a0bac26b8143027a0d041ef86851b2e45b41da841104be1b448698b1a81b7191c32280db21ca368c1ef83db226a44fa06dc3cd0c8e19143b88f390ba636441ec8d8481b303641d280db02ca01e402884832236026c353878b0e3a074c67d910483a701448a391410d41036e0a186470bfe17e41f383f107ea40cc1c88cf90ade153c59b82dd16dd03660b283a500f2074c31e919b02ca01e402883a503a618f488d809b0286191c32280d906823ce406d854b059a1c1459c454b85d6055e3338d911a2e034c67040db82ca01e4028809b0d4a1e7439386d30d6e050c833839f1f25036688d814305d6191c2ff85f90ade44fc06c854f166e0b343338d011a2d0366352879d0da61adc0b2814300f2191c3228da317d2419c1668195167205240fd8b370cca32fc06b80db01b2084c2d8854b1de631e40ab8f9718a118f617582650ba6467c67c8d1304b206545f241d3874a18f488d81d3227e0f946c886671b2d074e2ff85f9068215bc8cd816500f2014404d86a70f161b2c05780a90286191c3228cd10a9e2cdc16682e50cce345c80981d299a3059403c805101361a943ce87270da61adc0a18da31b2e419c1f1905f073f0e7c1d0463d82ca0e9403c805107de0fa41f98d8519f235dc183825901361a9c3c5871d069614fe2a38d94874b14fc1d283cd07a20f541e7905b1f250e961d28cef0a7e0bac3238cd109ae416c26c910106d63f6c31e4cd1828601e41f883f507da35446ae8d530a9e0c1c7e29138874b14fc1d283d107aa0f3c2418f92874b14fc1d284832236117c6684ce18106097c0584cd18c8e0bac241807902ca014404d86a70f161c7431e86a30f361cbc26b84d91afd18f6028836b0d4115461668844874b059429f807900a20fc41fa83ed2236026c353878b0e3a0e9467a8fc119ed0e9603c816500a2026c352879d0e4e1a8c3cd869b07da)) (q (ReplayFast.packedGroup 6 0x1e40288cd301b2000c860911301361a9c3c5871d0d4a1e7436986b70286191c32282cd167221140a4800f001a035c0fd8213042e08548b587050b720d2a382cc7918a233940258cfa8dbf000c8608d090006430468581430d070acc13dd0e3220d04fe7798cc100f2014466980d900064304889809b0d4a1e7436986b70c8a09bc09f827b1aaa0fa42e68f950a7a35443418d5a84f709bc06c814300f20bac3238645059a21140a4800d03f6085c8b283e91e12173405891610a7a031c6268f950b2a30f209fc26f2182191468983e90b9a3e5429e8d0f0d063462001cef31982334c0a1807900a2191c322813f2236026c35186a50d4e1e6c3ce878b0d1e1adc36987270d961c1413d80031aaa35446778d5d1e7207a46a9900f21de14f41828f031a9d000e0a18ef32236330403c86470c8a0b3459c8149001a07ec10b903d0006412c68240039de6330403c8143059a052400180d505d601440f48f9f00be0e96150918a84f71c147798cc100f2014409f911b01361a8c3cd868f19a609ec6aa8d5119de342c0f48ef50106191429e8c2e84f71c1409f827b1a0a463c67c427b8e0a3bcc660807900a204fc88d809b0d461e6c36f8cd301b2050c0f4916b074a09ec29e8d3d0c8e19142dc8b3905ba09fa69eccd303d201e4028809b0d461e6c3478f931b063fdc78180631ae20dec6cf43a58e0a04fc0a18d1b1faa0e6c8a88d3c84f7020c04d86a30f361b7c32283a5038a0a840c790e3041e084c13d47059de6330403c8051027e446c04d86a70f161b2c352879d0da61adc351879b0d1e334c06c834122d61c146ce82cd19de35740f4854f201d36762fc85ff0ade03640a180790c8e191459c884502922cdc00680d70b7207ec63c912d0426085c0268c5119f7031c0474705827e446c7798cc119a601e402886450e0a33bc6858d5d03d2020c2a78c2f838a063c10782131f351c16779813f198201e4028911b01361a9c3c5871d19a61c146828ce7185e33ea67cc66719f930be05791868e0b050c779813f0bf217fc1a0856f198201e4028911b01361a9c3c586cb0d461e6c36f8cd30c8a07a438280831f3609fc10990e3041e0a840c781ca8e0b0d043238d1b20aa153c1728b36827f3bcc6608cd301b201e4028813f0e0a43dc04d86a30f361a3c67c8c2f1aa233bc0f481951b3a3bd67818d4f20ea356a617c07900a2026c352879d0da61adc66981430c8e0b344228149001a07ec1098217042a30bc6c3c05101361a9c3c586cb0d461e6c36f81e920f933e67798cc100f2014406c870521ee026c353878b0d961a8c3cd86df19a6050c67c8d5503d23e7c15090e304fd1c167798cc1027e1c1406c82eb1b0e43446854d879de6330409f870519a603641278ff51b0e34641c28d14998305948b386a0827f3bd409f80d921ee334c0a1807900a2191c04d86a50f3a1adc3698f9d19de0b344228149001a07ec1098217042a30be617902919813e76353878b0d961a8c3cd86df00a207a47cf900f0542151c13f90e31ab504fe6698ef30286191c67c813f1aa93bd61a08cd31dea0fa48a7914d1a1605948c68d869deb334c779864519f2344c6aa8259010609ac108820d02ca063c1098f9c99a73bcc06c814305d6191c3228d2719a63bd46998fd319d228cc691900520270f947e48d070b26440c4e54fc984d2454a519cfd319d234cc32986470bfe17e432283410a9e15bc5e78b37139207947e481f70b2607e46928a330772090a7e4cd0704d23f2277ad0f919a703648098cd31a46347c699845f1de9334e06c8d1f02ca01e402890131a66097404d86a70f161c7477990192182334a80ccd331a4e3f141f38cfaa027036468f81651de6349c1f49013218209bc6699144a0273bcc06c8d2707d2347c0b2814300f20bac02890fd01361a943ce86b70da61c9c809900521a20e7c683501381b2347c0b28ef31a4e0d048a78cd39a0e334c1b78d2a827f07a409f50058c8e19148024fff83d245e27fbc07900a2026c352879d0e4e050c00383a09f3b01e4028809b0d4e1e2c365814303d23e740e582a121c53fd617590d09f8b347c6998ef58cce34b2779c3f91b2b03648b24cd380f2014406c90f701361a9c3c5871d0d4a1e7435b81f70286430c6694d8780f2014404d86a70f161b2c352879d0d6e1a8c3cd86df0d1e050c6738d0b03d2018c00180050292072c16d827e880f446c2038f808613018c347879b0e320d0a09fc2cd132903660a182eb0c8e191413a80d92182098409f83cd0612361c89b914521ca36546ae83db19ea034c05885bb11293656872814305d6191c6bd82cd21f621148c24d8786120f34130834107ae0f7467a916d0ba61a1267ac6471b2236148af84d686130f3432383d107aa0f3c6cc8f9309ae3e548af8d72827f036413082eb027e0c240b28fff1f7245dc3504309827e036413090c104ea050c17586470c8a0c2467a8fb91b0e45147c08ca11966034c8b680b1112a164c6574d8799660f946564cf5861204fc06c8261218209d40a182eb072245142a58ef519ea35aa2a5cd551aba034c8b6854b016133d63238cf49ad7448468d439187221c145b78cd11a7b199c6bd4cd19aaa0f946a84b6f8e0a365c1f28d829127344c1f28d0e8e0b0fa41f98d768613334409f80d904c243040a1807905d60144323830916de) (q (ReplayFast.packedGroup 6 0x3c88d8fa10d351b7e1758fa08d370d04342800300a2326463f8c8f0cee153c18390bd069631f4390819103ca1d4c36681cc8cef000c879418f8006315417586470c8a02bc33b818f21821a6c5b788930b261b7c6b983e51b091a6e057800f2182101c32380a905d6054c01181db0bfe17e41a08564880f000c62a82eb192232648b6906a831f000c33b8407031e41c434d46df9e7245b46bb469b99220f946464407815e02a40018c5505d6191c32283e720660fb46488d8502a6164c01182111a25063e33b80af00060bac0c7916d080d063e001805b001e446c1758fa1079a02bc054800318aa191464c8c7f191e41ac03e90bd045e084463e8c25031e02d48c04677801e2f9231ecd1b0a9e339a2ddc003193215163338c948807096467340d98a8e325a007c00305d6003c7d08c88801f174c00182eb0806174c29f800f00060bac2a280d90a973e547d08c8c81b319142e9853f001e194432387711e721b842e9853f001e151413280d904aa01ec00182eb00a24194058805b1b32033c04d86a30f361cbc2e9853f08020e0c65e45458ba614fc00780d904aa01ec001805106820f441b587711afe016c6b1453f80060bac05e84039f423242007c00307ea016c1f983ef079a036412a85d30806003c203d0711921100e0018157a0e23232007c003001e41c464740d98ba6000c17580d921823e8464041439f8e1a3a06cc40704ca000c17580d90ee20d048cf8fd51a2632046738d1900fa0f3c04082590706461402d91a081b3101c132800301520fbc1fa83f302ae03640a1805b04b2100a203c0b5017a30b2201c07d079a014404d86a70f161c74007853f2015036600182eb0c8e191464680d91a1d055e00182eb0c8e191463f80d919cd050e00182eb0c8e19146478d1101b340240a9405b82d241c464a400f80fa0dac8d0400385d6191c3228143000602ec05e800f00b615146518d270772458c06c8f811fa628cc67490131a4503661388fb480b71524007c003017a02ec007840302ae0bac0a18003017602d405e800f01b2191c322840704c245b42dd8d5d1aa6164c4e580790286000c0498157001e16ec6ae80bd05d6101c130854b19a202ec05a80d922da354c5f487290f161c74183805100b60d0a2ddc157059a0bac0a18003017602d405e800f01b202cc2038647108a43b41f283e72125101e0ab82eb0286000c05d80b5017a003c06c86470c8a101c61c8d5d19de0ee46a9859321b6272a245ccef1aba191c2ff85f90c8a15bc6a8854f179d101e0ab81f705d6050c00180bb016a02f400780d90c8e19141668b39080e0d0479c848b0cce164c8ca8d7a8917191c0a18157059a003c6828995001e07b46d344078c8e050c0ab82cd001e17fc2fc856f166e265400786470286191459c85b9000632fc02c890f025e35320abc003017602f40078157080735847e24157800602d405e800f18da1c8c0ab90c12261055e00180b5206a02f4636800f17ce0bac0ab82eb0286000c05d80b5017a003c06c85ff0bf20f942b7913f0a9e100c33383711b41100e323840d1729036632385ff0bf219146938d551b2e30b41668667167236442c985b91b0a2cdc79c83ed19ea15ba007c003017a02ec059814305d6191c06c83e90ba6003c2a28d1f00fe0b34058826f19d2265400180bb2205036600180bd016a02ec05982eb1a4e310c132807f016202661fa83f32125000e0a182eb01b2000c1e680990806101c7c08fd30d361b7c1ef90491f9244440f4848a880f43e4201c0030286191c32284070806439436f863d059a2ce42dd87048c7b000c20190e51de6191c32290791aba356479c83df21f5100e2038003079a0bac6ca84031f2a09bc784863d1aa20f5c6a9463d879a0bac0a18647059a21148ac440380063bcc20191270c79100e2018d950c8e359c33b86470286101c16689c919fa07a44ca46778006272482381e9080e0b340a186471329100e6ca89c9080e000c77983dd0c7a000c1ee83d71de603640a182cd187a19dc2014c3d83ee194c3238d890772090c6248c2f842e281a4e4c003079a3bcc06c82eb1a4e272413791451e120f5c69249c981b2347c20380031392348c80283d908be34b24e4c0031de603641eb83dd1a4a19dc69644078006191c20390e50dbe27241ef83db185e3bf488b4c2f8c8e191480149c98c8e1c168948da28dbf000c8728ef30c8e19146cb8d9107be0f6c87d8f391b091a6e8038d32880f000c06c82eb027e342c2038fd507360f648088d16880f0f7488c8d0d1a2d04fe1e690d0801f349c683826b22a5000e06c814319a6000c0078f811fa6101c09f8fff0917014402b86470bfe17e43228995139616e40fc85932042272209fc0d90006003c7e984071f02334c779814305d6191c2ff85f90c8a04fc2458fc919ce07a44e585b9139215bc1a090251fa9122e1758003015e0bca09fc48b1a25003e87c8002801b09c4179400399a63bcc06c814300f2014432386451982000c860911301361a943ce86b70da61c9c09f86df001e3f048898cc100f2191c32282cd167221140a4916b001a035c0fd8213042e085481e87050cce164c80d8d7a801f1b7c09f8ef3198201e40288cd301b2000c860911301361a943ce87270d461e6c34d8143001e35546ae8be91aa60ee48be8c38801f1b7c09f8ef31982) (ReplayFast.packedGroup 6 0x16a0abc4830d41025601f803d18b1003e04a800f21e6055c7918095001e43cc15181d3195243cc65f8caf059a117c32386450b263f7c59c41d382ae3c8c2fc85ff0ade055c065864505d6354c6778d511aba074c2a7859307210bae2fc85ff0ade032c32886470c9e0b341758cf71ae636342a786671b12135c58984fd05be1064560811500e50bae16685f90bfe15bc32886470c9e191415284d709fa0bac2c98b4b207e45ea175c5f90bfe15bc6828d831b3e369c1b6854708222c82152c2cd054a164c3338cdc854b17e42ff856f1b06368c24482a48547003c04a86510c9e055c18082eb07e20f9415142eb82ae0bac2678f14860332bc2fc800f0bfe0254180845f0ade19141848cef1aa235742a7859309160e460a28b4a86130b342fc85ff0ade191465f85931696327c2a78cac860332e43328ca885d70fdc1fc82eb1aa60bde82f8d8885d70bac6ac8da3059a164c66e42eb8bf217fc2b7848907220a9424585931ab90a9632382cd0cce2cdc68285471b4d055e00186470bfe17e43228bfb180e303c60f82cd0b262ce4782845f0ade19fc606400f812a000c3228265054a033c00787710b9a02c422f801502ae0bac5f84157819e04b40ab42eb8006191c7828551180d003e1528003001e3c8c5f8418f85ee046a007c3f5054a000c0c7800f1e4630620c7c0031e46303a007c3f3202a0f341528095001e3fbc24482eb0f3a1a9438d874d0136063c26584d91e290bde00b9068831f12241f99015079a174c0018c13181a0c1c0c784ca85d712241f983cd0e4e0bac6a8830707410bae1e687270da61adc244839e855f1c9c36986b70912000c1cf8c06854b31ec1328095000602643b8845f054a306406580b1002a000c60c904f1a8d0a961528489195d0a962e9864f0ca2117c27c90f10ba609940018647108a2ccc05880cb182e1374609418f87fa0d0a0a9c00317e902560078fef0006191c5fe8d1119ce014c04a8d1b07b63284096818f0136054c89842a389e63c520c7cd111a360f6c67380530d4e1e2c38e8d6b031e345a0a9cefd02a6344a10cc12900d5063e22f8d0f060e18f41a5409580062ff4065864504ca328409680950ee21734058801502af0d5403640959a22174c68983cf19ce014c0018bfd001e3fbc1fa83f3012a026c0a9c0b91862036601e9058812b344468783071902345c24483cf1fde0862007c00f04aa094c677400f8806342a006c4891a8d000e36f800f054a1b7c007800305d600347ec8c80801b054c0018c8318fe07a43228647001a3ce4646839b01b2025c0488095001e315402885ff0bf2055c7c0856f205e3f744b0900f1f9a19e41dc836b1921055e87c800e801b1b7c00782eb1fb2003c175800d0ced03661758fa105d6003c0c782a30dbe055c0a986450c8e3ce4007800300a217fc2fc8c7f191a320c0f4824d01b23e042b783df0a9e443c3f28fd682af0bac7d0800f02ae0a9617582a384da0bdc1578003190d055e0ab818f8dbe02ec0078003214a31ea0abc157001e0bac12482f282af1b7c0a9800f05b2000c6418c8f18fe055c1ed919082af07a40018c8f00fa003c175805101363f5c353867719021e2c13886cb20620bda0a9c549001f000c00786df1911003e007800305d60144323864502a63ce415190c1031e0a940ab8091012e016c1f684d722ea0c041869071191a31ec36884eb0686324438c8f07080d055e32286471e72000c1848156880f0dac2004309800601448388c831fde326405d83df01361a9c3c5871d061242748ba43098c9e4172152c3ef04de455c8b242a38c8a191c0a98f39001e000c02882a30122025c02d83ed22ea0c0418690711916320c6468c7f0da200cc0f483088547191432381531e72000c0ab800f02a641c487e80d90736000c0288c99190631fc81783df017607a41519175061a322c1b290df0cf2002c0e642a387da16ea06cc6450c8e3ce400182eb00a20fbc8aa9175004a0c347c28c8b1906323463f8c8100660d9405d81e900c61a3c3cd86c701b2403a0a9c15305461b7c0018c99191a000c22f85448547054c15190c10dbe19da151c00f02a6446c36f83410d0a000c323864f1932323c63f82a300b63fcc63d42a380fa000c64180bb0a99054e00182eb02a60a8c2a582a302a6003c1758fa105490ece4ab82dd12a90a9687e8003191e323463f845f00060bac8688c8100fa320c05d805b192a40046c342a385d63e840a9800f0006191c3228c83191e093c03e82a322ca09bc2e6853d192e1654152805a85470c1c1eb800f0006320c05d82a31926191c17584d709b2000c028836f06863f6c64882a59dfa31ea151c00318fe01f4127805b192a452464b418fa1ee444c6834153801e41c400183f500b60fa429f83f3079a01446418c8f19223234127807d2255003e0019089001e0bac32886470c8a063c0a990c104c23e84203867707f202141d9916f21d9054e0c7800305d6191c32282a3054a021479c83b3191a00940a942a5801e063c1758fa105d6340433b42a3801e446c0c7800305d6014432386450d360e6c04283b3004e0094180830d1f0a322c64c8c7f205e00cc1b283df06961c6438d87210f361e743a987150cf61b3418f831d2152000c62a85af0a062f8c0288fef190206548079057002607b40f282a5054610947d4469b85d6))))) (q (q (q (ReplayFast.packedGroup 6 0xe441518c7d190208fc0f18215076507ee63d800d801e191c327800d1aa607ec1848ff304f50c266778d1f04f605c48b38d570c8e0fd426b84d9017e0f3c029845f1aa20c1c1b3902a84f733bc6ac848904f634da17bc0431df109ee68f8003180e0e4466581e30546347c66586530c8e342c11f821512b507ee0068ca8827f0104037400d801a003c3278647027e3fcc00682f7027e0034007800304f607ec3338c191a8e0a8e06480830c8a04e41c8840700d507ee007800d027e07ec13d81d3054633f468b8309073a05b41fb42a3801e003409f866704f5074e00181d283f734b40fd848905460d4213dd0fd02ca000c60f8d331a0a368c064805321ca12241a8827b02720e441508ce502da06440f1818b0396136436687530ea2132a151c0830006191460080c902720e441518407803200f4855820e8547000c0358c00843708fc7f241fb800630046748d0704360c2209fccaf027e05ec0fd8544827f32bc007800d027e328c0fd82a3194e000c5fa8403807a120a151d0fd02ca01e464f8cbf222e30a402980b701361a9c3c5845f0e3a403465641fb801e07ec29f815283f7051c0508153197212241a88c5902af00fc7d741478106194c3228fcb041904fe327800f001a09cc2a28153027e01fc06080b107ce177209fcc9f001e43f40ab400d801e000c3298645028e020c135820d042200640cc824703f604fc0068c0f080634fa09fc16d03f50036329800f0c8a051c041826b041a08440cc824703f6030c00c90fd02ca01e409f80b107d20fd41f990150546101c201800d06a1101e1358645010608440cc820d0426000c5fd8fed20a23e6a151c0031802101c69641fb995e193c0078645028e020c1358211003217fc2fc81fb013e02b42e6854b02a507ee3298645010609ac10682110332091c00c81fb07ea02c4060815283f7054c65c84890915051e0a382a3028e05b40fd454b8bbe15ac1c5806e83f7051c0bd8544828f003c87e816500f2000c0a38c0f19ee34440298195059a32bc0fd803d1e2634fa157c1391a7d07ee6888d250ca619443238243187e085c05b8a0703f61b4c3ce86a50136131c6c48efd078d051e0078647028e152c77e854d04360e7415783f7807a0344096903b00d90abe16686471dfa003c87e816500f2000c5fd8f051832014c1ec82af0f3a1a94364809b04f62c3415082791f3d0e76166800f21fa059403c86530c8e1914121855107ee085c05b8a070fde282c244839d19fa026c0ca90d68aa3000c3238f05185e2fb210dc2cd01a2191c77e80030ca618046008d2d09120d4409c8391047e3314503821b186600f47cb806d1df21be462f8d211a561114593454d8c8e3bf487e816500062ff46838ce71a2e014c1ec848906a2153401e8f128a9b000c5fe81390c8e3bf468b80d100f230c405b809b0d521dec3a7818509b2132a2a5c14707d2191c2a2841509ad055e029816500f2194c322824319420b340ca8ca302ae30a410b80b7141607ec1ce90388a931aa404d4545801e054c212853f9fbe00f4245c351090704c482c44258ca6090c65082cd19463f7c0abc647140e085c6144147801e051c0ab8425045e00f47898cec884b327c0abc00f028e43f40b2807900a6055c184822f007a109416681950916084c24181fb1e261b5c3a986ab1a860f3c822448b81923f92241cf131a39109687e816500f2341c6898d15017e0f3c04d845f0d4e343c3c5830706ce3efa184c05321fa05941178425059a06542418d91079e0c22241c22f007a122478983508613032403c8d2d017e0c2404d4425807a345c203c48906a2100e09c905887ef194c1218647186631242448a0719860d441c8c0411e250d4630185f9057609ea0abc00f028e43f411780c100a6059403c8ca1059a06540ab83098d4a1e7436981fb04263f920abccb3079e026c05f8ca2828f43f40b2807900062fec6098bfd1802014c05f83cf059a065404d86a50f3a1b4c0fd8213042e08545f68bf900fe011c0a980c3011d003e007814702da31ea0a3c147225e003a0a3c1470546003a0a3c157028e0d0400780ab014a19140b6817b0612054c1c58391003208441a84391813e01ba1a8cfdf0cca35ea184c15709010a96886897c854705b4657422f8ca20f1a0abc00f028e05b405686450156173404f815302260d540394147801e44bc0078147015a1dc46c6817b2285051e00780ad0ee202ac05286030bf219140b6817b05460a94898821102ae0aec04ccfdf04f5003e007808304be000c0a38bf1019602c404c8c99191208bc32883c70cce0f9c64a4147828e17e40018c07001e1914041825f0422008c11786030611051e03c8099001e1914041825f041a084c11790bd02ca0e441cf83510006051c607439f81a60f940584351801e020c322825f04220e4400c80cb01620d4403741478006307c1ed8bfb00a6051a0abc0cb02ad0e4603c81650bf202643429015001e1914041825f0422008c1068213045e42f430190930602051c184c0cb02ae0aec08d8129025a3162180c0d305d70f9c05842a38006307c0e9c6671831026600780991a01055e00c904e828f000c5fd8c1317f22fb412c80370172016e80f8088801f17fc2fc8645001e016c87981650d42354c6778d0b1aba117c2c9856f1aa2122c2a781471695016e0ab8c890906) (ReplayFast.packedGroup 6 0xd0a1c8c5c1016105e60bc839083a30a840e84751849a150c2de474f84e23c723a6c50b0a751d2614582ce8e8315447af82ce8e7b12e4229473585321ba438582f88e5f08f4330472d8cb2177a395c24d0a863ccc0e64729839a1b3c86683468e4f3eb406d472587e63c0237bc0bb07021bda391c04100d51c7620c85de8e3309c438bc3f301611c4e20985de87170e2c09f471186160cfa383c24b03263fec0fe47058be21c0e35382fa861f0c44187860a8def0f5420046f18de61b9a370c0c902661b7e01f806a8dbb04ac08146db8c620aea02dc07700b5071602981c48daf187c836459580fa165233cc0550cf11b4e30a8f308da301dc88f406380a2018a02fc05100bd0196028806480c30144030406780a2019a296c60f0a5914be307852e8397014c0e5408980ee02220fec07b03f9052603c8148868f01541a3434580aa0d121d1c07d07450d0e02a8342869701541a5434980aa0d220e7c053039d073602981cc83a3014c0e843a180fa0e8214ec61305390a6e309829a853f184c14f444d8c221132225c6110895112630884488533184c14c420180f608021d3c07d074d18de30686368c77183431d44478c22111a298c60f0a6114a630785288a57183c29546cd8c2a3c9204cc12f01311b2e3c987868d8f1e4c3b546c58f261bda359c7930d651b0e3c987628b771e8c2dd46c18f461b6a35ec7a30d79004e3c580128d6f1e2c36246ab8f36448a354c79b0e491a9e38987108d4b1c4c38146a38e261bc2350c7130db91a6e38986c28d0b1d6c3ac46838eb61d22340c75b0e7919fe3ad86c08cfb1e043ba467b8f021db233bc7810ec916a63d785a88ccb1ebc3b4464d8e0e1dfa321c7070edd190638387348c7f1d4c3be463d8ef61d3a313c77b0e8116963ce85a48c071e7438b45f18f5619322f6c7a90c9916ee3d0864c8b6b1e9c32645ad8f4a19322d5c7890bd916a63c185ec8b4f1de42da40138cfa004a2d2c67b0025036e02980da8aa3184c83d41a38c52068a2a6c6150c85152e30a8f188463020c11845378c2e14da2a2c6450b4d084604182108413020c104420b8106082a106c083041914fe0418ef0841f020c10744538c32114a24cc647093114ee32285aa8937191c24d449d8c8e127224bc647092d023e03f808e8a73185c29d45358c2e14e222cc61908b1115630c845488a3186422844578c32115a24fc6450b51122e32285ac890719142d244818c2a1902212c6150c7d0536040814c82a302040a844078c8e127a04ac39b01290fde3138f708767010478540038006303a1cec00318010e461389062869b055470c432382da04bc08d431582da049c7d843098a2e00a2157c16d030507ee0b6812d0235074e70281551c51063e0b6812d031d06a626b84330939025600690b3001a0bbc0e980cb0352020c04a8019022a01aa0d4c1d3001a06a47dc80cb03f506a60658fe5001a05e413180cb00fe02c401e86030bfe180411c905900de06a40868029069a0c8c18a42198e0e1cb20fdc1fb18b107fe0208f3a83f700fc10c41d3801e3e8c006415388260f0a04dc0130d021b3204ac6452151003e0018c04801b41c4006800f18f6321c0018bf1019204e403580170131003e0078d37001e02540018c07019204e4035803f007a42e4632400f812a3c8c007409982da0acc08d400f81320b340078095001a430400186530c8e30040a981d3132a2c3413b8a07180a08fc0cb809a83a7000c788916482a7000c323864f183e3fcc0e9409b84de0acc0ec4099812a00348608d0900062ff40648139013601aa007c095001a4304329800f21d202640a981fb03fe08bc12241ff819e09841424153859a09848608fef000619146078c1f03a6164c0b88853230a30341838003183e164c1ed80cf04c20a1410981ff0dae1d4c39583a2801f02540678003001e303c0a9803d055e01aa007c00d012a02640078153045f00f4834421b82da02c20fdc04120d1003e00785d30612000c6068153060e003c0018c0d0ba6304c60e836900aa0b3412a80cf04c243047f785f10c8e17fc3228285127a084c5fc8537032642d436a878b0e3a0d1429e85cd07ea3c144ca85751669054e2e9822e8133003404a90c100062ff404c809b807e00f462e81551861026600190c117fa033c03581391a1102566548caf001a026c0a98099012a07ec0a98095019a430432985f10bfe3bfc29a821b06a3065c0e141fba18210941f383508133026c8b5800d0136054c0fd83e9013202541a8c0cd0c8e01bc03584190226135a04cc26f07d20334860842500fe00f40588099022201aa0fdd1650137026c0fd800d04c217fc2fc815309020d442b281db003e05ec1804351819619441c5806f007a010c1e4409b995232bc00682610c8a07ec1fa85cd0a7a003c2e990c11fde054c0658309050a084c8998255059a0d4404d8cb3195a32f405c830706d230a41a2893d0e3632743ce81930da642d204dc25504260c240b2809b0d461a943cd879d0e5e1b4c85a80050326016c1c88401195a0da465e439199ae08e4621435187ea1eec0bd90ec86130f5c1e78d7683f707ec65442a381361aa43bd874f099507ee657800d03f632e415184890d050a8e6a386671a9909ee81c820083f70034849800f87e63e52006c1fb001a003c6448c7f190e320c0018bf10ca6)) (q (ReplayFast.packedGroup 6 0x70a155cbcf0b3100d601a87f30556209c250860d0e0a197c03f8083105a1fb4121824504ea06ac17c870b0dd215443fe42ab814a029c17687f3003a046c04e808510c20aac3c98189069a04ac735434d80fe02041a68e4890c3187c1488cb8906702040a28e48806b335c01a82aa8f7b38fc0aa8e1a869b389c0aa8e0285571fcc4158cc510c100d6052801d10661f143f980a701020bb401a8827028a0b7472483231ca900d600e80a50236047466082e5028a129c30f8291010a01fc03a808301020d341688e1d1ca637f437f8701006a1b143418cc51c920aac42f87bd1e46094c211846d1b62123c05a806107b213247cc4cc1803a051466883231981339e34582a8997f1a8c65f4cd181023932345c68b0f3132e60a282d11e9a1bfa419c0a5014e0bb466b8cb90fe6051400e80a502360c540958cd0905b021404185b10b6620b44194ce585163d7265cc315003a029408d812b1971337625f848e99af02140408cd38866127265cc82b19722182668c0811c8d332e0168061216e1b42416c74d1059331630f829105b63d9a365c6cb0f65330e4488446998301fc0408cb28fe71fcc41c4cbf8f3218da65ec1551c0d1fce41287d310020b7c144807f0106188c15486f50d8a1ba4386829905f206ac0d7827504821fca65cc2df1cd532ce71c8e5702aa3852657c267033e076a656c37d03e614944d94ca984c23e2a111c6130dd216ec111829e994f16c40fc879f20820b3a0d2c1a5034e182a651c7450eaa1382650c54f0691327e8b98c9d89662fa264bc1f51d31325612c8169203905d60ba814c992718843354c91819e05bc0584c8b819e32260b880b0990f097c115819904111c8e064872299071eb43c64c7d9dda18da63dc5030a5d31e6163862902de062c33982bf084931b606880c31be531962c9870698bf12241d04c5d8096041a62ccd310801315634285ec98a3020c13480b0989b111423d45a5860a16943484c498e160bea621c04f005130fe1ef8541068925861f58960987b3d243864c3985ca3b74771866c985f14042954b95896a19824e5c4b508a1042e06f814c820b042c00b8104916b0cbc79f48a9885a1be2118c26b046105660ac88b50ce222a24b0c31306b5256e33886609153056436688b4913b0a24351829891231a042f6484d897e128c27047e5896210b42294159909a1e3c84881590fca22a2441c5af1395213637e884c869f18342dd415982b20d3c3c7874512b6227444186bd12c1220e5ca84a7095a22446178882986710b422b4c0185ba0b4a4adc34f0f1e1d140ac8c0111061af4254807900ee256c0af48b38966186c28583b1092e22cc2414c318b6e19a2600c07900fa30c46008c05112212c44394c318942128c4488c2f885a21ce19b8456869f30bc439861b069e22742398f5a985f0d3c44e81590c363d6c2348883185b0ccc614c42b08a9309606784f302e23c7a60fc675210d22ce2db84bb0cd119f614482df0551166e2da867d0b35205e25a87c58856114a1a7c159096e2fd41a7887308da220c19b8458869f2fd425b815900ea10441978459110611c43e28399071e3cfc29c8041069e143c087802882b3205c0ac84ad11051f962bf87e482b322cc448842d102e128430d81590c6e114437c833710e615f4454415981de01e403b878f0d7a0562603c3370a692fe61d887929167129c40bc0ef00f201dc0af88b3112203bc03c807d0d7e1aec7a98f49092617ac40b48b3916603bc30685ed0cfe301a459c43317f222742578647099a126424b88b31152185c33a86610f16307a459c5af1165307e2578659183b105427c4c198a16120a459c3b11165305e25983b1092d303633f85ec97f32fe44418c0d08e61d4c4394c1386663cfa607c50f0051303630d8f5b0f1e1af40778c0780f201dc0af4c05897e1242600c07900fa1084216849311212ff634087971eb52fee3a3873b08912fe6077807900ee2fe43c786bd02bd2fe62348bf58c363d6a3abc7550eae1ce43c884490bc63d6a5f6cbed0535205e14d881697e3143c286802897db17947ad4be988661262426c07900f621325f3c2812311214e252885297cb420417d4be381f6057a5e7c67d0b692e5603c807d094212bc25a889110a6220a5b7d0410d752d2e3cf828b20820b52426c84d102e2c8614582d49467066410549cb80fa01ec44949c9a1323d6a4cac4ab12c301e403b815c92b703ec40b49558dfe1e447ad48938a06166a429c42309250f6e03e83db0d55211603f80c301611eee00b81be8f5f12cc24e47aba2e60c340c6475b81a21d6a3d4c30706e21e9e1a2814300c50bae0b880d105d51e9630b81c28f4700cc05d81f506fa018a3d0c51109050d3672e834d1c7907ee07281fa8f3b134c219849689f705cc072814c89eb13ec32b84f48f3715340c44793886612bc26684968f17037c0b5814c81db05340a780ed092d1c1e10a87068ee3033c3b843098a320c222aec5570aba182a3c4c0ab03051e1e866834284f701ec12a82cd04f51e0e25b83c28f033eb40e6477f87ca0d6a3bec42b08a11dee13182848ef30e043bac0610d321904202477182da45a23b7c17b02351db67b282f88ed7142c79f4769894616b23b2c13103fd1d8e13282848bab1754330475b89d606223acc4b90cc11d3e0be874e8ea710ac37c45c18606) (q (ReplayFast.packedGroup 6 0x19b27a0c4e11e8218d2810c60d0c1e2ab280fc78b09ed406e16d8f9ea0330cdc228501585be3e7a809c1451641381670282fea02303bc841500f81de0a6a806c27505fd402e85f8f5aa01311943028e28912716bc44950078592331a802c62305be19aa2b7c62d0add400e07d8f769ebf3d7c3a44ce58c263392800c4b70cea10542794f5185ba42447a887489eef420c7bb90909ff70fbc1358ffa9fff0fbc2eb4ffb8422009c8b94f979f2e1eca7fbc46908da2e727fac6050bf611927f9cce91ec219aa7f7c32f1a2d3fb616f8a569fcb3d6c78bc78f0dd21ce478b4fdf8d0a139a7eecd710c753f6e3758ce89fb31e3c31b4d918b7616b43c78f491b2218da7ebc89108953f562b6878e9fa7108c6894fcd886e182a7e5c4bf1b2d3f2602781c29f833f045ee4fc58afa365a7e0c4bf17a53efe05f8d629f630bfc840863692b718544ad463981ea18e27d7c01b03853eb65908f5f0aa1320e6418f5a9f53141c2dc859c9f4710442794fa18d460a6a6c6cd8d1db9367e14480fb1b3e3b727cfcbe51db93e7619d8f99837a14d27cbc79121213e567a4829a9f2731c4631866718ed3e16306861115293e062dd878f21213dee07d829a9ecf119c2348ba29e9b186c7774f3381f60a7a798c0fb1e4b11341a6829e9e3b067c13382109e33429c3354cb7996a137465b459b8c1e16bc2cd4f1788923c462f5829a8b37140c2cd4f0b8c362722784d0990c753c1e0b581889dff0b046a24ee788ce11a45444e1b88d211ac47b4c398c4630e213dc16504f503f601d80fc8e8715c43a14c9580a63252395c1eb0e55380e1fc8e029b6300dc6d84d3182ce34c268fc5af1a3d34662598d189a4b18646924ca187be3282648c263192132662518c048e3b19d438e4c8f8c1a3b9a646c4a31e2d32060bb8e1a98f716bc63d4c7f85be3daa3adc1710eb51b4605a86d08bf301e4322864700fa323c79c8c8d00f632048608c7f22aa32642ff85f91dfd16f601e85bc8a7f099c29f4f058a9e19e2780c07900f62c8277fc54f0ade056277ec1b5044d3be6077829e83bf09840ef40fd888a03f23d3c19703b9073e3d381ce9deb181c2b54ef38a1614da33cc7a70cf13bc675e8ec70b263a7a3dec7bd1cbd32f665e8e4c89eb034c06784f49c070dac7014ed78c5e14242b24ed1950603ec5c44e7f832209640e54e5d885a1262085c1770215394e2538f7a9c93182c1878e458a2a00a271ec517075e120a71cc01b020538a631685649a7f0124047403986e600e405c83d1060634fc38d90170c061cc418e846b07fd1d0e30e85010e8618da699c5010ae218dc3c2878e8d6f153c69941b98d3e1adc0dc4e27894a108c2234e238cd23b8c7ad4e1d81de205a70dc4951f05386625584e69c0b1a143874e039c060ddc1be8ed69c073b341c18ed09bff181422b4db1843a02226d3c7950c751a26344863a9b471a8c14f4da18c6e367e7bb829a838b06540e2453199ea14c26cec253204536660fb8ed89b2f320c84849cb843a3e6a04ac42b1395000e04a8002901712944054cfb99f6420a6cac4b90ef936462f2829a9b1b1e3c3748ce89b13140c2d7852a9b0f142429b456d8dd20a7a2b4c56d0bf615a26c2c4b90f89360e30b86609aff10ac439c4b910e535ee30d86689aef0ec42414d7385ba3de26b8c78f1ad71ba414c4d6783661542680cd010c75358637590829abb12a427047a7802200143d34d5b894640b26acc68f1f8e0d0a39ac2890e69355e67a82988c5318a47b84d5585be3dac6a9c2f91a9f1a9c3dc4d4d8dd20a6a6a3c1e903ca39fa5e7c65d179d350e12681c48cf319e40e64d3f86060d841a14d3d832234ce12d81cc818300f4060806c86b70fcc1ad41a183420762698c48902911b66061808e875712cc1d5879c8b7b030403741fd83fa1b6432685bc9a5b0cf402585349a572f9431d4d279a4e03cc07d89389a4f23c407a8a8e8e871e3c3b0852882bb1d0c0ae4d258856348e318860a9a4300fc0384d1f8636347628185288fe7178c2f287f29a3705bc62842318a161d3411884829a330ec41e44d178a123cfa68ac63108c9344e25184bf091934461928335005108a62d981b104ee08a2687c2df05f534363098cb89a173a1474885931d35342628483550ad51e063c080629a0f183423984ab1391329e254861105220b946534d05803e076262acc5509c120b625b882c8b5716ac34084469a031e3c374908299fb0a6c67dc6a30f323d6a67cc07f002a020c00f81c3048933de2958cf58cee1bb2677c28901e60a6a674c2890535335e30682e51dcd334666087e30ae21f9a660c5790afe22aa65ccf290aa120ce3c786e90aa120b6042807f082a0f1a415c5030a55209e041882d104e0554711482780fe020c6ff480b88461122176c085010212c417647c390161efc07d87c2901703d4079880a8fe71124369c29b069b1a8c39f42ed885a127201ac827006a1fcc00e80a50236029c176882b069a1b4c1488085010220cc35282d1028a226421987ae906702043dc88331132051472a4833810a0204219840709763daa415c01d014a046c04e8835069a3c3c32b867319ae0624419882a869b04bc095834c979f1e9412248618b6a19dc294482d810602047224035806a209e3f982e505ba209a3d4c3d70f511ff6284860a8fdb09142ccc015003e) (ReplayFast.packedGroup 6 0x9bc0ed4f7f9efe0032495c92b125211dc5c3492b88e211a44954ee58c363b928afc6690cde18845a682dd1701388e30d8e22a2932c5c1728ad4928f45244a3915f176d47060f781e31b7146fe6e38ea703d23a628decd11237718c421b82950c1546ce33591b30cd1260e4c184bf130946e62bb896ca36f12ec3d551b582f6135a8d9d00505ba2af425f8aba97b719bc6498bd1097e2f6a78cc2dd1e320b4a5a5c6131695451e8a38aeea28345045ae8b6908ce2de28a0d14108da11a45aa4b058c422c128d5d005235619aa8d8c2dd059d36f67438d471b790a5e14b830ea35f2c2c1728ac8a35b0b7c8d5c2dd158946a65b984bf16f11b1636287b281c30384071860a9f2f3e5c74381ed1b793d7e2a882dd1ebd469e1458289157946964199090a05b40b480251a383923cf213dc19504f51cd616d87349f2f07ac0fa8db88f573e5c6bd44418c36183c63e84411f010ea678d87ab07523c9a8d0c8eb08f229f246cd1a108da11c446c51a1943a11e446d519f8c5a159a298c53105311dbe3b78464a33b0e5c82a806aa33706d489445978a06165a8ccc26305e9465e3178566a32b0b7c17c5193862e1d0a4acc1b512b146466a7866aa31f11dc49c518d8512114c0778f5ca24f449c2954eed8c5a182c722c5131c89054e19681528d8716bc30781b50b5a3d243618eeca31711c44645189864e115a8c3c5eb091d14be2d9852e9393183c4e450dd8a0616bc86e4da78ea629b2641c61b1905355e6d3852a98f7355c63d452f8c1e06d42d686c31e920a7c14c80ef0bd214bc22b482b8b5e20aa86ec57f21b946162d985af1489460e05f8400939306d44e44da78cee369a8c0c57f130127462b8857f13a13bb663d8445053d20ae31a8eed105545fe7d2839b112545f613b89bc844b09dc112517b8bc63ba2297c3170a5d45e663f902d9ec24222212c613205a17947ae42bd857a10928bbc1b1117945be6ab882aa2db0bec8b5cc3d053545a614f86e90d61459e0e48552985f15cc6175163862e1df281fc60f207d458602281069dcb3b947ad515f88ea2e3a785c60d1e15457621a860aa2b7344479f4481857a12028acc5bb0f6219ba8abc50922a942c613781d88dab0d541cb40138326004c36a90b0a27b066489e50db88e2436a8aac3551c513d0e7a18f5aa2a7108c77447fd8c2e1ff24e4c5f10d460a642f289c8a2a3108c66e514da29a15dc2bc89aea29345244a3514f88d211b4238892aa29b2e2c2c189c0a297187c30e8aeaa29311ac2378b9ea28f2bfc2338ae2a28b0a2430f82a6a28345045b0514384ee0be2773cee715122a9c2338a949dcf450c773847314f9450e540846d151945062398b50a27f2b9c2368ada928f251c4998467127d3c263068f089ebb184c7ae5025a04a0f2289ec25f041544ee7b0829a9e233c44247500f884217ac8074d539aa619aa89bc1af053144d6137856aa01f403c22b5133833a06fa898c1af2111415e30f9056a25f16ec896c70b05fd44ae10e829ea2534244777878f0bd235aa893c5e51aad44967ea863aa24703bc3e251218c26303288fccf5185d4476255815a913b16cc44e495d836a06cc4ae511b81e63f6a44ec1b51139434630990d0a23312e42285117836a06cc4b251158956129c5e4511380ba0492888c4ab094e2a5a7cac60d1f29443e1448cfca21b18344e4510b8afa2682518c5b11461425684a8f5aa1ff3d24361829d21fe14ba7cad0570b5a17947ca5107866e441621684b108a1440e28781bb0a6d44060d789cea1af16bc86b50ff862e03bc22b50fd89562a9a7b6c3ef0bb5136e16f901509b63db287dc0ef0fc939263178e48913b184c44e50f9894e12ac5d446878d0e18da87bc5b704ea177287acf430c7543ce16f8734a01318b48044c7d8b5e31f468e50f18b6616ea4abc1b50366255a795cf2b1a3943be07b8448a1d3119c18d8446a1cf013c19f50e58af2271a871c5b90c4219a2870c423198543760d88eeea1b703dc7f250d988d22be286bc5b1142d435633a85d6a0a342e482850d38f1e03cc2b646d38da61132868c5ed0cfe0582332c6650f193c960d583171e4941ce280861d20e543162d785b113d5430e2348aa2a1832e1c2c189bc981f14e429b833b181d42fe2558bb29a0f16c430d8d0692b306cc4ac50bd89562d8285cd0c50bbd42d686a85dea1670fdc5514d1592c234523fec6310ff9330e3088cc29ae335c476e50ab81f60a7c25690a98c223ca2853c62d06aa119268fc57d1a3d403680685d8a14b104c2eb50a1882a175a82ec61d20b942762db909984ea176a849c1b521130a2414c4da39b4617c2842c5070b72165a7bac2751ee9227644e85f0a0fb11a482c50658512419283dc2750bb141e616f8704a0eb06cc4d6506d84ea08fa7edc2df1fb541ae2348fe4a0cf03ec3f99028a0cb06ac14c505f810e091a82ec5710c6d416e788844aa0b303ec7f250578c262722448c89108993f963f98fe4a0ab0e3c0218396a0a30fbc2e6504f9ef2412e38187b8a0933ecc29c50478b5e16ea822c2df15c940fe28185af207b3cac2954d71851235c281dc2710bb940e628490358c5a182a819cfff22e540c625c83b507c61144217842d22e540be841829b05122afa4ebc5830aee275a815c289158540a67ea8f5aa03312e480c5025a2e610241e550238bc6)))) (q (q (ReplayFast.packedGroup 6 0x41a476892b308e215e430b86550c2a18641aa8d3d1292330495b841b09a23c7a834c65b0c2e195430a861920d20d5469e92b709e541a630b86191da122ae30b86191da217d42f7846502f617cc834841d07ce22ac89a92b78c2e185430c84191a7922ae30b85f30bde1f0c058856b11551f0e30c80b11a0a04543e1506982f6196c30b8655072e415483484fd1286226c0348f1ea567185c2f985ef0caa185430c85f525764ae44408bbd0af2160c5dc8b8925664ada95cc5f30bde195430a86190bea15d42bf8581177e222c95c8b8ea577185c2f985ef0caa185430c85f5137e1f7c4e2857d0ae226bc4e092b986aa4ade2b2846502f60fd42e380b1256b10742ef80cb072d4ace30b861917120d545dc441b8cb6195420d818109f9498e01d9262a56314442a252af836646928b3c62522cd4ab616d8ed905f24aae0fb906ca55312b47ae474185161d02953c7af0216125a89ad1350ac94a6694c87c4a54b06cc8935235a46a00a291fc3f5247d1a2e172861f0af249343459090a49b0724926428d851a0a6a951c0510176092c2a4519b8c3616cc8cd52a1897e35ea94fd1e5061a003236ec42b0f8a1b74228529d8c3631f294dc817096a4a660268450a42b0b9414882ce9c8f144490a4e019c8e3802071c0df01c612623c1c4150f053aa62df87a096273aa42a38e8a95a32c4c1728ad09e0b0f7c7825297816a018a924c26b042145ee31281c9249119a625f8ee11ea645ec3344d4f9a9e343a94ac4f301a213da949c611095a16ea723c1551c8d4a464ec8979036a2592947c1af03622ab2946d28d14a606bc4fd528d836606c44ee5133808244ca0dcc037043a06e46d84d059a0a02c202fc03100bd4a2e0fa8066a51300c403042078b96081c2a246dd81ba013436e41a5834a082202fc1ef00bd4a1e18383d706894a160168060a5070a44168528182ee053214bc027004a0a5a93fc0411e7e070a93ec16d03153bee0bd8efaa4f7067c13381d89f1b3e3402080a100d549e601f81069a7b2f545dc846917bd16162a18d3d0d9e190c2c245558ae2155293bc3b10f5d44a60778f76a24f44a42f09126a4e703ec2568fe4a0870f3c200433586aa18b42848d171b0e0cd4821856a8ce719cc36646cb8d9619b246ed27311ba11a446d5275945a28f423588e0a4e711dc2388a24a4e314442b347b58cf61ed2937c4a70b7549b602791f0a4d73d5c247467d8c4619f2934c54f0a863ada933c2eb07ca1192655c05119554996041807f04821f2a106c3d7060e0d0a0d3c20d0412069c2414c8181ca3202931c30306c2111418e52618a16151292ad2550e1539762588e5ca4bf02ec031525d895241aa7b0cf612105496e63f8d4f23c149663cb86851ef9495e1cd8482a4ab1bf4928525381f633a2928c28b05a1493e23b8f58a49b0a441535095895211a484a524b895a1132924c29105b60a9a73fc3331a2d026e0c8809b1cfd165e2d7859682a712e40a950f9895a43e27fdc5a31ff534762d78d1c9b6302dc6d84fe7895e3f9a810c613204144b6315867305794236306908c9a67183c699512b86ee00cc0304223a25608861108223225944ae2dd85ad0e163d2489582fea1e3183c87848918c222242923c03f00d9491607d9082a487394c7a5cf4b21052f965f28636a4830a2c7acc0f319f91126253842301ea11247ac8e52a47f0994645516ba2d6478285ad0b50bad3fde7fb8b8d08e62ed291ec4bf1ed548ee0218070879301fc04283c8a4730204042849ca46f25843bf83c2a46b47148e6523385160b74375523186b248be2e28e28a45b0cdc79f522b8a1a0cac79f50e1894a43827dccfb9001948a62af860a91f30b7447c417d82fa0bca8a3c62f0ad544fe89f91469e3b3c742b385bf0b8e0842913c16b1f05489616f8a46a2bb18c48ae51c1a3821772911ca8d1c4e2a5a910c245048e0a04108521f8b8647ec2ee4fe7899a2fa21cecfe7073948761459202a437387484152199c4e284a8efc1af23bd485e195842f08ad48562df8544a42717943365211842a1d22907c1f70e913f363168fcca41b0b748ef520b85ba450a904d1c10bb547c604291f0a40f19642ec4f6d88123db28fec64723f9481616f82dd13dd480e16e82d0850b02740538284a4030aec8ffc115059147f68e28d238866348a0d4c1a9093547ee12f82650a8947e62858d870b7e321c2a251f784be08228edc50b23b614da8fac04f1e7d47ce2bc89b08ec747043b1417382e6039408d47bb80461eea8f8c30d0051475e8eb8b1d08da2ca28ebc46923ad47be25d8d96a3db26f40e48bb2a3d711a448651e984d208428f3c4bf0f5547468e889eca3cb45d4006513fa27e11cc8ec46eb8dd60a62582c66d1ed62c12243c6fd0f0a121c1684f858c263e128f1c2710b99478616e82faa3bf450c61e8550a3bb142c8edcc190a7606648e546f18efe0d6c2ed467da1121bc433e51d995ae2b6c2348ae299cf186c6738bf4a35b07e47af51498c5e47143054dbda35a45224c7c2dd156d0a964c782a49a8f36f46db8d471cf9475e2398b18a3ab06bc2a851d396d20b7459851d194d607e455951cf86d20e0c6e051cd8c623f328e5c53b0b8608228e4ca1f08d228728e2c2932389471e5118a3d08ce28b28e0c0a1014617326ded1c11b79471614a8028931f0b7c172898ea387) (ReplayFast.packedGroup 6 0x213e2d185f30bde0c2c682835b00323c72425cd6d06fe35a2413c65b0c2e186402783c7061a0cfa406c11d0306201e1648ca48ff716fc93841e58ff63a0474c81e51b8d1fee3fd81ed03ce36da3fdce7d03e636e23fccb8b01f62a123fbc17f09ed1fa67cb91be8fcf23e447d47e388462fec24647e18b660c6c90c47dd85ba0b7c55e47d78c4246423e9c4d7035202c23e6c0cd248d1f2e16f898e8f9325ac4ab89a8857b18ac15e44079c0a1382176c36b06be374a083c0cb014b010c037401f803e1f2405281070fce1f5c6c381ab0f9a1f2c3e94107820e007c3e48583080e041c2c187c9003e029417687df0fba382440347df9c1221d23eec28b1b0e06ac2a886e72082051490147cb828a428a3e4c1070af2007c2bb8e090fb91a36215903483a70b7441d401f820e1a342bf87cd020e1a342bf80831116391c3f4801f0f9615f443880a50f9215c40e9808513921b0c0a987de8f9311f444f41d3810616bc2d987fb1c8e1fe200fc7c9020e084c346857f014a11f430680150106007c0e1888b24ca391c13a889f0fd21f4c2d781d28d1b219c42588130fc6005400f81c3014a01fc04182dd23be1fdc1208275028a495417c440790763fbc42742ed90d23fbc42d41d385ba3bda052c01d002a029408482ed080d0296052809d03a61a3497281888d1b041c346888f1c1221bc2c187e08d1b1a340834407820e02144538153111e15f443741d383a6041c203888f0d1b15fc3f0440783a6203408384070d1a205c616888d08e621ba346c07f010232f2203c1070c1a4b1444a889f110a21f20e9c10705da228c20392c510ee206441381d30b22164c402860d0d1a2202442c0fb1a9d21de43b810701020bb4451860d110a03ec83e8d4f1fce226a442c1070fbe15e44424877820e4b14176860d1b0e06ac43b88a3104e074c6a7859101f632e44204877820e0bb4451888720fa419c44d846d095e307c43b48818c3619ac16e8800880f22bc0e9882705da041c2c88593080e22042bf87de880f021404092930f6210cc20384bb1af5387e07d92a8915f041c041888b1c8e22bc2bf87e88f931f240834e0988264ba265eccbd1c55228e25684ab105a21fa44fc4ab094e20b4446489b820e020c45192c51c8e226c2b8889e83a7021403f808103a6392a6a7cd4f104e4b1405480a70b26164471785ad1e920a7c0d58d870b99353e042807f0102074c70f4cd19a2e3c946c348a789720cdc1e448998c1a44ba438c10710e215fc3ee488b99a2041a3e4c8670afe1f5a0c2cd4f18fd041e052809d105a18a445392e71c1222640c287c905da222c2358e2d05da007400a81069c5b03d47154e0988fa18a4973882d114e02a4052809d00fe007400a8081030a135c25f8e091c9e05540818e2ca5d70ccc3be4c318c4230c2974c08500fe0cbc1e252e7822a00d20d4c64701520294042808103514b960408fe6a5c707642b352e1805a162494b86430d314b7e2558704a2d70a2c8b552dd8cb21b3296dc5510dd21c2c7af90a3059a0be296cd01704193bd62fe8ef4a5af37842928deca5ab0214041853aa5a7195c36647138826197c32c832f079614e47d987129fab15fc0d98fa19faa42423bfc9610efe0f1a6ffc4b9066e37fc60347679a3a31f43b385e51f414b4625584ad16514b3e3d79281092d4b3632592a58afe4a92965c4a7095a2c9a964c4a709562cca963c4ab094e2daa962c083010a1d327ccc33d1f314b0e28781bb180d464616e828fa3224782078c28f01e20a6a960c4ab0b754afe16e92bda4aa478295dcc1b2576364a95ac37d07060dc46b292b51ae94aee1b58d7ca5731d846b585e90a594ade16e8992a4cf187c65f90888ad70b046a442cb8ad60b2c097841b1a9144064b98aa1036227a24aec95d220228e2699c5e9053132ee8cd8a248ad7106c65d42cb883632ec16580c9055d0b2e20d82cb023e306a165c2cb0c2a1864221c93f01f623da165c41b0c2e185430c92b711d6386c47888ef088a10fc221846d11d2499c30d84bb099a23b42b588f32122365c699878f0e8a2394165848ea56f106c95b80fb0c322314957890ca56f185c30c8d26a4cf196c2f786550bea119493384f28287050c10652b5809e3412959c0fb170d499e1c38d6ca25702f4895518f85be2f9289ac17f09a213da660c6150c3233045c74f2b8b5e3caa5f2c61f17c93d9e07d8bb697b305b42f785f524ce02c25ccc6150c323b9c30b91c7036a2ef47b38bd897132e647b38b88a0d342e427e85df099e322a682c6170c321c42612c617184a1f0c2388469128a15c44a14c258c2e18643e1893b0ae2463c5d8493b976611dc49d494588d211c44a247c38cb619543e1494da47e175a3e1c4190e3a309460f441ba566106c3e1846d2566185c45580fb12ea15ac2b88976915703ec4b647c388364acc30a80fb12f1106e959841b0aea15fc2c08d05115625342b5c5ef0be60d542b285f508ca0fd40bd856b0caa171c95a87c2929b18544a680f7156122ae95985750afe16046828615226a41a432a85d70daa171403488aaa26b4acc2bf858108263412834c0fb156122ae2f985ef06aa15942b58115022622aa682c615198303ec54448ab8b8e341220dd2b30c2e185420d846d1155106e95986170c2a106c455c0fb1559106e95986170c3211a42bc84711156)) (q (ReplayFast.packedGroup 6 0x7f612b81fc838b01ec0e2434583d637e2175c54f07be405c829834500221ada134c0bf04b607a41b58f0482c7007c6fc40978122150c0f58d9d0d9e19340b18593012e37c20b1c2d9003e1d441ea83e11be637dc0b181951bca09a41758dde82c7150c0f5824d039a1b3c32185871ef21ee435390530dc60bec13f40018a860004443409782c6025c1fc8175071731b46ef417587d6150c0f58c511bca06546ce872b1fa208543478de1076a37b43d1838b1b51025e04b8df311f637bc31f849502ea37aa24ac16902ca37dc24a8ddc8c7f0c4c1f591730b1610043a8863f0e6505d66f988fb1bde05d46ee816708be37da0bac0e502e9002e2628404800300040058780927b01f41e790de92570c8c6f448fb8a820da41e88349202e1cc48c148f99bea0db46fc48dd9bd204c4457cda911570dbc6fa43239bbe0c8c09780e51bba05946f58f8f18f11d966fc81e71bc21d946f4489588be222e3338df6910304c46f4434b8a9e0c0c1ef834a90fb450c61e913690ef21dc6e8836b1da521de1af83651bb521c64a3892b229e11e4239893690df19ac30d8bda90d311c423b8bb08aab417433285549097209c56782e51621209e16f82dd157d203656882df05ba2b023fcd20513e20b9450047ed959a0b9458745558a0215523bcc3d30ef11f0e01f91088ee311a407d8a728eb72da407d8a7a8ad7284450a84691435106e46e927486c7118c30541579c02389201fc03f02ae212c5f987c3007e300c0abc1570c2a0d8c164813918ae0e4e1658cb486c73514438815790fa1864141815724f204cc652435190e23512157c353245d05ae30b83508223212c08a856a814b33641658c5a807f185401f91ff058100fe1418ca5055e0474652803f00fe0e4c01882830502086c0b68d45079a22040c4403f807e30d40528c2105963112052c6152176309a01fc0a5017a00fc44a82830c2a0474164880d02da3292052c6150c32029408e82c9020a21a2052c03f0cba0e4c0d582450106185430c828302220b24052810510ed044601f839310fa186410981110212013444d86170c2a18646208c3b189607cc2928cad137e27644ba8419095a41f44e74111807e014443e8281022231ac61085d300ee02d49428c770d1e315c3ad8c7107c205ac62981670d5609747da8c6282d71d6c0ba8f92822300fc32e83930356091404186150506106c05282c10222174c01f865d072606ac12280830be617bc1418281073e1594437816b081a33820b5c5f30bde159430c88270ff236946be854f19fd029661a8d4902aa02946528c8502d60d8a20dccb10ee235021c9c7ed07f219542eb83930836185c3f683f90cb60f1c2cc888b05060a041f7821a8fdb00fc3f648958426332a3f6c3930836222c44a8c410ba617cc62586170b3217bc14088ab073e15946548827081a1fb2455cc4f02de05c461b8667188d225643e841b112a084c44dc0b51995225630a8619023a0b2462e886990ee047c6a2441b8726084c61580b5007e106c08e8cca8837185480343938472226c1c9841b06ba0ddc4348ccc8837023411c8cdf11360fe4455823900fe222c43e86550836175c1e9923f19b50e4e44d83f9115608e402b887d0c32333c1b58cdf115e0e4c44a80a58c2e18646608ed10afe0292457c36b07a208e4024841b8c321004084873118b64134017841a913708e403f888b0502226a455c23900fe222c14080bd113733542e98ce305d6336c3338fb51991222e140888b016a326c49e8c26911700fc44d86150426309c4458cca913f0134084489b8472326a44acc5b111f0114084488b823a201a413c6170c2a209c5d289b50afe2e82443c25b03da437a3f6c6170cba0a0c5f38ce100fe1fb2442c9af08d226c2440c4d9081e1de46a0487d81ba185444082c910fa3512440c87d021a185477f487d8596043c43bc6150592318243ac8bd01f623123bcc0bd0ef121c61658c60909f06cc4ea4827904e150c2a38d80904f340c2a08cf28f8704d460a82cb17dd15ae30a82c11805106e30a806100c604740f9900686c71f0c0c440a5915626ba01fc28306ba209c1b1803f0836364c6b28d7506e20294608441b86c600fc20d8d6d1abe0db46b4441b807e209c1b1856b06ba18541418f8708120f0442782c908360444670441b8c2e197430c82450836439a437ccaf19520912427cd3b1a920dc4601456b8c2a0b042b58d3b1a7235041b88f87180500fe1b1835d0be617bc30a8281007e174c43882c11a723414781801925c500fe437803f06c6209c1ae865b0cba19542eb8c111aca4ad44348245109e0f1a438c28110de007c08c839e90df0d8c413835d0be619741408d6d1b26341443485d3076a00640278483042209121b1c36306f60de61be8d9a86c70d8c60d803f1afa0d846cd43638c2a0d8c1bc82c11a7600fc601437986f20d8c6bc801f104e0a0401f8c11073e0444425c6150592300a2b5c6150ad5106e013801b179d00fe1ae828300de00fc021884b10de319c20d8d6890df0a041ae8827050601bc01f884b06f2363c0378015073e05b465a484b98e60b2c6cd4827904e0dd41b98d9a904f0d7441385bd109621a46b68383181121a60248d0490970fe495d83690706302a413c65507f2175c1ae865b0c2e197430c82811096209c1e382450b460c3419f80190421) (q (ReplayFast.packedGroup 6 0x159449741499b521c646f3826504c2097c6fd8de31bca150c0f68d9d0d9e43340a48def06e232820a4c7191bce099412e8dfa81d305d405987291be6007c38c8de70ea237ec1cf80b11bde0f8c07483071be103a61b88c3e81cb05d434b86e50d1e014400f80b121da09bc1368de71bf637ac38c81f507b60b8c13f40d381a61d42048c11d1b16377a002c1e9110200140e5405984aa03540128c231842039407380e91bba01e4108809100b237ec132827104d609bc6f38deb1bca378c38c82cd00a605246f7845f1bee0c8c6f88d3107b23ef20a4c21100b237ec1378de3029209ac6f2819504aa005c05082651bce063c1a481cc831f07a41f88da88293084402c8dfb04de378c02980e51bba09c46f5826b1bca0b340ca82651bce1c6404880af00f2095406a80250d92414c8138fcf203a08040a483d70b16086202cc211031e379c12f82611bca378c12c86c900b214f46ce87650e6636a202cc2590d9208440c78de704c2378c02980e51bba098c6f5825f1bca0b340ca809100f2095449e90c704f637bc2a786b70eca37a46d480591bbe04bc48a427b8422063c6f3825d84c622546f5425981ca3774108818f1bce098c6f5825f1bca0b341308de3032a0244057825501aa00948138fcf040205242c58593043311f48b98df0831f03a40738023184630840c78de3043237bc12e811703b908660c78de30e3208646d4827b1bd203946ee80e701d2095401182b304b2077213dc1f51bf1086610880a1002e0fc20c7c3450e32063c6fb83e10c9a024410c8df9070a37d210cc7231bf1063e49e87190c9a024402980e51bba01e412a901d08be37bc45582ea8123084405780a101ca377412a801d0122059c0b28df71bbe37ac3a7818f192209b46fd8da91bce378c0f4845f1bde22ac782421182ea08446f5811705e908462b18de300a603946ee807904aa035401181650696222c2a486b904220f341f983f507de1ab46f78df71be208642448d31060e0b3445783a68423152435c834b111603946ee85631bc603a4073801d0046308c610827b0a7a15746f78df906c60e2c1088de48717059412a80d5004a065416681c51b3a05241eb86c908fa37c481391730b1608021b1c17503d607b46f3898f1b51084610885a1206909ee012834b0716222c0728ddd0ac6378c07380e9003a05d405883630b9a014c6118c210b16118430585a104f50e2e1a5888b01ca377403c825502ca158c6f18053004a039c074801d02ea02c41b186ad0432152435c80d50046308c6108df7071637c42448d31059a379410885a10b16182c1d3830708c637ba1c5cddd071645cc495c4b309310e2e029858b0b4609ee13d8de486c7308c610838b1bee0f741ec8def1be20c8e19183628717117c6f783d1071515261a5888b01ca37740b285631bc6014c03c8255003a05d42a483cd01622b446fb8bcf07a224aa5e7c34b01ca37740b2807904aa158c6f180531116152400e8175079a0e2c0584ad187a60e2a445c01d02ea02cc39480b107d237ca1a5c01d02ea37ec1a580b30e5202c46f983e7111522be2c582111bc90d2e6fd80e51bba05942b18de300a601e412a893d203a405c08788951bde0d2c6508ded06ba48ec457493d87c20f7c6fb892b88be37ba2b1c49515a109762ad85630c1509666108c230b3e37ec1ef853d00f237e41b8892b1f21095612c8bcf13e20a5449e8c231842097412a8dfb1bca16848e64bcf84b20924568c02303b124f612c8249004608446f282551fd237aa2cfc559245109666f182591bd609240ba82f286470fbc2cf8c9e856305a419182b11bd51de626e87788017150c12d81ed039a1b3c320800a910307a492f4781823a062a3a8c26520c5026604c8de88e6707b46fc4729817a19322e0c35f0b811c8e0f6825b00011c6605d864c84ff094413f405f8176017a326c3411b5116161c28df887e32204035417582da377a04bc01f01623144124826d04c637946f18de700f6065438c81cd0176350c36780970c9a0e0c3a88df30b2605d46f8400b84b607b41e683f107ca0fac6fb8df31be20e0c05e800b12790e8e05e8caa839f0dc40f68547039d0d060c78dde8607033c10d41e7879e0c141d1418f83ce12540c741e79bc637e406483411bf60c0c6f3873303fe01cc0358de106ba010c0f3858486071ccc1818def1bf207ac06480730e460d741c48de10b0b4b5c2c243419bc637e40648bcf1bce0c0c6f78ad10e6601cc391838925ae14e43c043038e6637e40f58df5068237cc7c38ded06060db42a3824d0e4637840c88728979f37e400f82650192174c6f983411bde0fcc10d4ad187e60324041826b04351c6600f85470a8637bc38c8dfa93e30ae46f549c98496085413e4269819e377a0fdc1671bba377c0fd82691b51263e06580b092eb01ec12a901c928f04bc6f44887861e310a1a4c5471bf109a62c38de7017e07bc01880630d1e3f1c1a48de304d2251a1a4c5871bce02fc0f7803100c61a5c372868f1f8e0d2429e8887128f37ec1f7820d1be1221e6f381ef017e0944657827d042a37921a4d1391be20fbc1a48dfa8f0337946f08de7048208540f8895e82df05bc6c5472b817a018a1a0c0c906820fe4395838f00e61cce09c8de88e57010c7898de88c7f02fc202458786ce37d224ac2b31bd10d261b583df0691) (ReplayFast.packedGroup 6 0x48a1c5c65f08a603bc8b5436388ee2fd21a5c6a723c10d2609e92be868f20cc5fa434588e62fd21a1c1c1219e070a1a0c3090a750c8e36682c08627174433043118c0e0a54149915a861b0a2c2984303885a0ec49538456860311cc1fd84c321e9018e2858097031e34640cc80470466018a175c32f0a710b367bc87b10dfa1d148c382d083e70fb40f942b381421e22158c4ad1e610ab61e584b322e60f1213fc50b0a6e3cfc02790c881271c6c34883430126018213ec3d918bd09ee6068e5281bf037c913425b8cea096a138c1871ce109be8f2860a84db128c25f8ca3091d09a629d83bb0489099e0138209041e09ac71e42118366084414f4071808201c2132c6751dd5097e33a8b9484bb184c77b425b8c8a198212cc5c30721095619c84548433195c1e5421199ea14b2105c6590cbe44d2100c51306ae15920fdc241048e197c7fd83c683e70c348b941e1804a38e20e8c0f501e62a2a0e7c9451275073604283ed19110716208818c833f470c2a2419590ee0ddc6eb419185123d620bac42b2031058e1968c28829316dc93040e981de33ea072cf29226102668328d86812f0ec429d4063811e02840638f450415016625684ab176d015e1e981690d5500ce3f382df05ca2422005c3c51e7212cc1e54007875a1e82002c0a103b1000600082691bea0d046d48585000a37bc22f8df71bea0d046d48de700ae378c00080b304221cc40038df307a613742024007800203446ef40059bce015c6f1824d068236a40f480050d1e3f1c7e888f9069207340088346800b0d046d48de700ae378c0f48001016601640ba80050236047446e8066800b0d046d48de700ae378c0f480010166027402c8c2318420a8431880051bee116c6fa836f0432018c0338de1006605240ce88871bd9001612683411b5207a400083dd1bbe31b42c38091000a001c3c386ce800300046f980e901ca37bc04c8de300160d046d4845f1bea37dc1c084dd04221cc4100400181d203946f7800b0132378c12683411b5207a438c805102ea0f940008df9003e02c41358de500f6025c80e81c5209a14f43d18f031bd9025e00080e51bde0f940ba8df9003e02c41388deb08be05a46fb4001813203946f7800b1bf6025c6f580e91bc609341a08da903d21c6422f8df51bee05a46fc83850001052602c8175023a046c1568de8812f03946f783e501d20d046d4800b0132378c0f48175012e37e2074c0e51bde0d046d4800b0132378c0f4805902ea308c61080e902360a8422e845f1bea37dc1e983e107b237cc6fd8df11bf2058c1898ff9070a09ac6f280db1fa21a3c44087a3005637b48e28e491e0503a66f4812f1bbd039607283411b52002c38c80991bc609340f4834901d237e2072c3d71be203946f983411b5205d47fc88ab001602646f1824d068236a40f487191e0a37ec6fc826b0a8e37946ce86cf1fa243343478347000e2202072c00b0132378c12683411b5207a438c836b07a20d2433c4099813209bc0059099082602641338de504de37ec0058719068236a46fc81f501ca378438389c90b261b8c6f8904d076a1e8c6f640e5801602641378dfb1bf20d046d481f504ce3794124871900b2065c072926d1bda0df43d181910d2e0524372827d03f226420c8ce4712c226d42a08dee82930d046d481f5076a37b41be89b681cb065c00583411b5207d404c82671bca09bc6fd8249015e029c02c8df10b2603943d18ded009e00a418583111bde122c1b889b6813305d404c8df31ff237c40c881491bdd064604c8df302ea0f940c84149813237cc0ba81491bee0f9c0c8c1630161052604c8df31bf2002c1a08da902ea007c05883e91bf615041288595056237a204cc00b04ea05d46fc801f0162026412c8def11f6067c24a81e0813337e400583f904ea02646f785610bb5026629e83cd068236a41c1800b0e3205d447d8dfb07de37c489c9017219a1cc434c863f251613643c08dde8017379c0058df881230dac395400b8122002c00f81750a86151c6fd8def04ca1c5a005c3411b52002c0f681f31bc637846f482b3212d002e00580919bc6015e02c80991bbd002e0488dfb003e0d046d4817504b6002c058814904c637ac44a8def07be03a2005c25b068236a405783cd00ae03a46f7800b032a379464381911bc103a61b8867880af0d046d4805902ea03a402b8721023a3e9c0e8811a8123007c1a08da902ea034c1328df301621ca41e683f307de0fd46f78df11bee44e403e8721202e3e9c04881fb0f5200c46f08ca9039e378a0fdc3411b5207b40f98de319523782048c175003e034c6f983411b520fbc6f883f31bde44e486686990e423e9c80b807d07ea37dc1e683830e5209940e78de30abe07ec048806083f70d046d480591846308401980311bda378484b8197056e221a0e7c3411b5205d464a81cf22e237aa0cfc2751bf60fbc6f883f51bee161c183807d00aa1ca41e68197033e37846f2824b1f8609540fd42599bce1c641f983eb1bf637c40ed8197033e37846f281f118c909560b489f0843300c405980631bbe07bc0678de6842307a4126871900b205d4826905300ce0e9400242018e3210120c7c50b0a69015e6ef8947003e1c646f387291be605d402b8149073e37bc1b880b30ea237ec2a083011bbe0c0c02c811b1e5e18c4232840b0c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29cc587828b0cbe13ec01987ad1c3e2d823d6cb0f0866126425d87e501de1eb43a98b55022a11e449047ad94e60a2c566829b05ca1eb437347cd93a612ac32f843309f6126425d87cd13a6197c21984fb093212ec9688753163a27243ee8fc520322cf24e4c65f086613ec24c84bb13a64b443a98b1d09aa134c91c8115122211e44e48e2293a7183432f843309f6126426a84d3097600cc91c89cb8b761ec46bd89c98b6e24ea4c7c2dd2426480a4a6c75b210629ea2aac61d0aa9251e2558b42928b0b6c941493b8cb224ea49ec9a303662d8a40cc1a305ba4b4238cc28b03661c620d1c4ad217900ce019881909aa134c219865f247219642098be70bbd00ce0d18115006620642668659127a18a4164493d830e3c3c4388e7092772f9c2ec48fb96ca16e45b348f98db626fa46ecbf50eb522ae2b18bf490673d2c2a4466f81f624721a4c0fb01e624320d1c033069219bc41988ab0cbe1c6c314871311ba0a2447c81a31ef523e659891d720292376773901514d522ae32f864b1616296c38d80fb0c521c4c58b91411fc920ce33783490cbe0bbc019883305ca1c6c31487130582450475648338cde197c3f384bb24b519be1a48033106613643378a49148e478438687910c521c4c52c913f17e919be0198349106619bc55c86db0c522b12337c033069220cc26c864b0cde2b2407d86290e262b5489f8fe48cdf00cc16e828b0866197c8b580fb257e0bec09e870b0e12126493b86fd1dc212ec57682cf0b1e19ba419c65f0e3629443148ae701f6192c57f8fe50e2644fa38dc4cd0fcd0d260198433106623e424588fb0b5e0d2457e8a510fba2af41d88c1724ee469c75484bb027a1c6c9014349806620cc47c865f11f616bc1d5843324720d2445585d08e374b7435287b90e350d2621988dd15da2ae41a4927691bb196436d88dd0d9a2b1247dcae914a6237455f48f9906623ec49d85af1116197c0198be9200223e431487a8927700cc219865f0ba20a240d1829b127623e44458498927703ec59748fb906610cc4458c16906720cc2198a751492296c2d788f924ee1742419c65f006610cc47d849924ee12ec49d8289106616bc5b38b1501f60b9449e48338512212c419893da2763daa49dcacf0b5e2b4a47dc3ab0cbe10cc91c88fb159e16bc4558ad291f70eac32f8433247223e458885af162a22ae60b84d517ce22aa47cc13d0cbe0b9483786a50f723dac25d87e691eb0a2416d916c91bb03ec8b5488b897606120d1c2df0c46196437386e91dc21c2c335908b05f100ce32f86590346222c01948ab8cb2177c2ec841704b122565a2836316f500ce16082ef220e1d4c32f88ab076200cc08e889511ba1f9244ac84b0b5e174447a8dbd08f2186c07988fa8067197c883865911560ec417787530866084c01987c508a21f8c81880ef0776225442585af0ba223d447c8dbd0c3611cc47dccfd19f640aa47cc9d31faa2f7247ac7cb16b522567568eab1c1e39ac0998dbf0702226a019c2ef0066225446ece6b030e1e2c7f348af811a040a44ac817030e2252455c433254e361244ac2ef006639aa0d1c6dd0345222e3f28115110f037435648819ec235ca1a6c34d053921de16e8c82906703ec5b148198cbe1f9e27d8be88fc73f9c266901e8f9b0b7482747a994ca2cac59e86db16911e8e1728ff28f1303fc08080288b0f12d42c3452b8c4214aa3c3c4a921d10da625287e285db0da4176468d8c321a323c0c57f255d1dbe03d92a28ecb12b45f1475183d2325a2e0c3d10b81080631682008e9f12e48c442078a2a081a399c0b525091cae01692968e5310ac94d47239aa2191c00686451e7111062d784408e4335ec8af45ab8c2216aa38dcf7916091c662d7916e8e2f0fd48da47078b663bf2382c6471a451b9625b90868dc712948a846db895a41f2364c57d13ad062605681888d7318343098a9e8d6f012c7b746ad8206041402691048d5704dc3e64361816e272a135c26b0b4628ca0cac19510ee0dbc1b383611b9d06560ca86ab06f60dcc6ea46ab9d9a0e046e64195832a3b3a326c4b708220cbc1e145d18abe2a9453c86291566174480a8a5714d20d8c08a88f486c7478484083628ba3157c55285d1097e2a74219862915661934355847308d22a1c54990a709622abc975857115551aae53c86ab05ba29a2355ca790c522acc6958629156629e42af8aa508ee23d408a8a571fda2f9234bc625249919e625585ac8c9b12ec2e8c55f154a18a455985d108e611a45438753152518fe2db87aa8ba3157c552925917e9139623b8bf51c461e5c2db86850bb60fe427245b588d635722d0c509180d16563068f808b0f04542c2c481102d157e2af900084bf186412f4563a10247822b0c675096e30722afc415096e19d440c90688abb0cdc68b4195832a3b522a7c0fb2495152607d84ad02b5150619f80491e35046e36d811a8a6316bc2d98a188a57141c2dc85528a2749241204495929a177a245c4fb1fcd120618a84f688c703743b7440b8b6e154a200c28b05390fee315848087e30f547df43eb85de39aa1f3cf65054d0f8e30f83e18c1a426a1efc2e514190e7e0d9839e87bb0a443c243db8866305a1e6c6130e090e9e1e88400873f184c2da85f10cee1a8c1cf43a58b6606d43b086e9073f34cc2954391812e181493b412380a2) (ReplayFast.packedGroup 6 0x129c01b889905fe1c2c38686e90f220a7c84881ab0a46209c29c8d870a6e3c0c7fa4037958a00dc3cc909108321f2c2c1897a806f291c55d84a70d361a8c0b0829f104200dc1708213016e016a2c6c4a70abe16346bd455f8f72157c381458d89e616dc2c6870b201916362db8613094e1af437487450b76058414d80870bd612341cd858d15861e8424184111c7a1dfc7fa488181aa04bc01980350ce609ec5238ac51576129c32f84bb09a2133c827855f1af616dc412893a8abf184c3d887b30dd21ce42dd879105360a7c84885eb0356148c41385391b0e0c5c560844b0aee2ae49758ab684f70b7413d84bb0abe272c4408af7094e051449a921c93970b742af80ef102e272a2afca4f059a296213dc27b01de205c2af89cb81f62b944a6c145257d157e07788170cbe19642798a59149a11b420c8a4a84f70b748b58a4f14b2129c0a28e530c1a186c35d827b1dc23d4c820866b05a230042db858f0bd607dc2af84930736127a49ac7010d4a1a0c3dc9023091d1c6e0eb85c7233d04be32c812f083e197c08a81190e3624d427e412f822a196432f8119030604ba49ac09d0929090603f8240923f0bcc131903a910f05145d780fb153d20e617d90812121132e2658f3e9067394c54f47bd8406127a3b7ca5f08da2972372cbf10c79109659d8a6b16922d3c25385af08491b763a98b088c7b46ec08a8102862b0c5411e45bd96a62d5c0a2905d0b5e2c845ac8b5b0b0f07dc72343158afe160c5ab423da21626a206ac0d5102e1ca432f86591e6e04be20a84fc81ab19cc18a8b0b00662d7c0a28035047a197c32c84f709e62da420c8b5108f22474105814f022a04bc06a91af1ca90c563398033006a08f418a85870b7a2c5c53d875b1ca61afc7a492448b7b11b45848a6d0b4b051407d88328b0f08f432f86591f45132e5f881bd0a711126881915a862b197c32c84f30ce60c545b9423d806a00cc25d823d0892247c5af84710ce62dca224c449161629bc48e814501e61eb2224c449121211c43398b168893108c2528145091e1d1c7a48673129a11c492288e6862b11b420c8b52847b105411e42a3895a05142118448847b196426882a30cbe13f40c08033047a0c54097854c889349ac9414315962e29ec5b98b6915aa05142a48b6f20dd0af655a82b3a4a6296a11ec23d0cb23c7a151c659006612ec15e82a305650b360a284a705990ace58b8a7b16e61d6c0a287ac8547197c32c84fd09a2133c0c0823d0162196485c423d803e201441c900310bd00d615981150069017e53580fb166100d61598035006619cc02f4193830a04d652380fb1571017e32c820b05de197c27e84f30976053c02f8193156a296c58b82890c3e04d46414193830a2b1430d8e2321ee402a02fc05f24b6017c43b82dd15ee051472f405f80be2b54524861b19060a2c09accfd01de03ec40b91ae80bf017c09a881705ca30e43ad8e3e80bf0b9475640358566045415980330416053c01a8e570cb20c8a01ac2b30cbe196401a84f700be04bc75286590566197c01a84f7025e045418a813d047632ca02fc2b300be035608a82ee80bf0acc32f8659006a13dc26c805f077208d406a812f025a3aec12781651b8a014405d8ec1027701e424483d9054503567658ec91d42059c24483d9099618f43b78f231b95017e15981150cb2017c32f803509ee04f418a8cb280bf0acc32c865f006a04bc27b40358b0e00d470a82b3089213ac01a86590b7a04ec087888e806b161c27584cf09a201e422482b3023a1b7402880351c0e38ac1dc8235047a08ec44783c11cf6399c7318e6901aa39dc0c980310b4a017a01ac0d7005e045422f803505de01e473c8e7502ca381c02883b9046a08f411d83c1018e02c41248e7b1cce398c7348e77060a0f5c0c980bb1f751b7615984eb026236d22dec6e50b79161e27582b31ce2021c275813d025632f2224c2b30cbe19642c384eb0dba39c2159c2b30e523cd440b42b38066041444384d1099e117c2248e411c5601540a78e2104260acc27581831e4621141798e430166033c6d787bd00020f4471a802d02ca093c02d4449829e041449a82b3108a112417987bc926b1f8c0e88145029e39320e8c1d1126a03ec47644498fc60b74224866f81e619ba224ca7111ce112453747e38fc624861a488e4910f197c32c84f702da1c6a3f1c0f301ea297a3e6c3cf00b51eb6253815b0d7e1aec7a48f531e211c6e94a818309ed16d639c880a80bb049402e89cc89330bec385870d0dd21e445f64443888603d40798a948067197c38d803287171f8c40b40e994b641bc52440338cbe10cc27d84990c5200cc07485b50f5a1f3408a888b14b20e2c56247cd910e1f923d6cb79162e29ec30984ab0b5a3d2480887e48b6b197c21984990c5200cc7c280590b5a3d242da894d162d16d6019862909763e1402c86590f5a16d48e987cc8b6b00cc31484bb0f5a3e1402c85bb0f6231fc3aa86590b6a248456289c9822a2462490cf8500b20b743e6d1590b6e01647c28f631eea3bda3d6cf8500b216b47a48bb7154e49145a1444d9e922532074c0e90c1a197c21984fb0932135426984bb006648e425589ca81d31f3430d865f00662c3c53987ad089a03a43e2444d8c1a068c5b085ad1e1203ec7a4873b089a100418b8525035614e45ba47ad8f9a)) (q (ReplayFast.packedGroup 6 0x7ee32f842b022a1f1422881b9809a064e08b810282bf11cc36e415b806600d49648151006e057c004c00905fe402c38585e51a99002632c82750326002414f86ef0d0a1a4c27340099f2a1264127852303e207ec7ad85e505361bbc33f868502b605844ca8f7d09ce05941e98361001206e20fdc78f0d7a1ba40b0828d0371064e13a86590c7644943c7879703561af4342816109ce021c1fc81fb0bb9057e23981930cbe1f1423b847304f603fc2158451009a054401b860d0cba194c0af82fb0e161c34374879119d20a6c14f85e525be18dc29182a3156e1b9458f42a3a5d60454817427b8ea6242a0c9c7531075057e08a87530f95054601b8035006644440c9815114c6296c530815f14be09ec239875314b909ee13d8f9f022a291a13dc1152449057e2348757109905460c980350066444431980370cbe084c13d8a97028a103c546815105461aec39b815f1016021c77384bd88260f2a151c033006a064c13d8a73152e051482089450545054654b8a8d0846051408e91110c660c5c22587370e7e3d4c34d885302be0e6c04383c7097a043c0a88e211dce11b444d838d1b5912f606e889e881f00d4019827b152e051453981930cbe197432987c501fe040420784bd0dea1c2c3c784c10c7a2944148908d12e513064078bf11c8a2a8482e8aa2897b1bf494182a2881f0b6c151c11514a109ee0c9803304f629c408a8cc5149d09ee01a8033222200dc72986bf0d3619fc39d875d0e1e09ec8f08a6f097e13842398da6832700d401980370326239447688ef11ce0514207911c832700d41518a6308ee064c52d42a3806a00cc01b82a314e62a5c729840f8cfe1c3c8f042a3806a00cc888803702460d8c538412388ee051472986bf0d761a6c3c886b31ea641043ae8f5b0c76048c0928f7d09ce178c2f28383017a130425e849305a20b5403e8d6e84f711a4405426d819204fa0a7c40f150a160c4bb403780b600cc01b814f054607420a7c03504f6016c01b826d029e29bc1b188ea854700d413d805b006e09b40a786331c3603d415188e684db2a3407a88ee806f045402d8035006609ec0a7803714a229345278469084605141364485a38a00a428c8d2484f703bc32f87c50abe00d4019827b258e053c14580370c66183407d8b6116be217c5648145090a450420389a316ca15e430e86370f1e1bf43a2926f0b1b0b5437d8c04890b053c13d803500664b1c2af80fb16c22d7c2c68485028a12fc6518490890b178c0a2828b0c1a0e6c242868916ce255416a859118a91a261188ef28b1b09ec07d814f00662d7c0a2803516c24b1c2c6878f0d111bee1cd81f70b221d345b346898c6623722c6c74519b9157e07d805b04f6053c5b184e58f02268a13dc03301de053c32f87c501f609ec4dd8145256e4af213dc03301de053c32f87c501f609ec4a68781175513260d59232898f18742bc863684f71c4c13d448185ba20e2203c65d0ca6440c68b850923790a8e25f887684f709ec455814e84f7197c07787c5029e00d4019827b256611b45d481450546494437f8791137a160c84842a385ba053a13dc65f01de1f14019814f08d211cc4a68b84829f03bc32f87c5029d064e01980352592298c53088e5097e101c13a84e4829f053c0198035259209ec5318a6114be108c0c98317088e1ce43aa884c832709ec01a8a63006629840a792c90c66064c3d48d1712d2299c30e8579097e3d020c9c27b14be00cc5308423006a298c0a7819314ba1e1c2be8688832700cc01a865f04f6298c5308659082625a41e5857f0476064a13dc0fb04f5064e0c985dc84f7264c0a78033164e00d4594827b16321c4c595857f041618ea13dcedf04171e5c342884c829f00d410580ef0cbe1f148eb899300662c9c5948659029e2cac2bf90a5032716dc8f3414f81de197c3e280350e26475a01bc035006e064c0a7820b88d203ec531414f8cbe00dc80a814e8327197c01b80ef006a00cc3e28b29164e12fc32f8037029e0a840c9414f81de296c07d87c516150356197818e806f00d40198cc5054203bc32f80370f8a1dc45b08b5f235e04ba01bc033198a00dc07d8a71028a0352097c4bf0599035630f8f5b211e1e3a01bc0350066331432f803680b7197c891403781de187c7ad87970d0a1f145b0884d16bd00d60198213006a03540978673006e09ec2408cc500b503e632f8659111613ca05bc6fb2505016e077881705b6196432f82ef0886082c0a78513153e206c54a862301f20514151844520de12ec26484c71cb61a9437e84f307821ee43858dfd23560bf405b825100b5144e44392be890300dc06a827b0ce600cc240916b153e051483787010cfe20ca240c0d5006e331413d440f8af246e21a4c3c10a2509ee32c865f025e09ec1a484bb09010d2606a8185006d09ee06a803705be19cc13d812f05de0b0471b427b81aa00d4339803701de205c16f862300be09ec825866a84f719642db827b097641ec6aa427b905a197c32c84f30b6e1064207893b0ede1fdc1a440378ce604bc06a8035006609ec01b80ef102e04d201bc0d5025e00cc01a867304f6291c56286590cbe186c55d84a7104a2204279855f006e20e433585b70832103c49d8ab70fee160c23c88be806f00cc097803501aa19cc13d8abb0cb2197c5238ac51102163426484c709e6) (q (ReplayFast.packedGroup 6 0xf1c062815a82bf132c8818d1082b70f1c69f83c282a3461452085b117c105060d98d670aea447a04dc6591b0e08dc2ef405b87621e8201ad0190c0a301a019c035001200cc314809b053a016c5a1865f0282056c077815082832f240a2815f2489016e00480330c52026c14e805b01f60504207d16b1675050602d84230282051414e80fb006a00240198629222a197c20786ef0cfe1a040b0880b0896021c2338317097a2c92207c29d028205140048629133e016c07d843d006a00cc88a8ce9053e2b140d581b30f52103c39c8755109a11ac4e4440f8846112c18b853882830a7402d8009006618a42a486bf0d763d247a986e3248a2cea05cc621097e19b202dc035001218a414e865f081e016c4cf80b9030e246416480f31c4a109414d86ef0d6a00dc0a0442585122b1408b8103009a1df205cc65f0f8a03bc314800901360a7408a80b880b7016c314809b001200cc14e828b084a2f444e684271282045457b862503920b6c1f3442781e645aa212c29d129a026a207c09b001200cc314829d175e253459843e787ce0bea04dc009006a196404d86cd16f1026e04d80330cb200243668b728137002496e840f16d2026c19b800925ba103c5b4865f0ef9026e96e8009081e2da4215865f08a2002496e8b7f00b62e042078b69084a1d4c5ae85730b5e2e0c58b8145053a0c5c04d86590bb2175c11683b5093d026e5c085010b6e026c0d986690ebe14b204dcb810a020a2c435886d0c2616dc31084bf0e4219a43d887b30ebe1bf43c2823d0d8e14b48378429084e154c0db809a884b002496e840f16d2016c0048b810a0210ac14e8b17051600d401992c70c26197c2d6907521fd103e32c86cd087a002401a8033162e05148d49153089a1d1a203c2db0eda45ea200ca71028a296a14ec62905390bf63078f2a853b016c0048659006600d48888a7b14d62a7c0a2829d153e2a9c16e823d0e161d543d882fd09c609d41fc85dd0b6e21ba14ec035001200cc54f84bf154d017e0ba8ee680b7002401a803325ba016c5538a9f097e002496e805b14d600cc54f814514f600d4553805f189208f637e874505a217ac774405f94d60b7453d405b806a002401992dd222a184c02d8b1716e62de40a2805f0eb62da421191a922a61d1c3418f490e76100422581ab1b0e17b42938b7e80bf002496e805b162e00cc5b98145006a2de488a823d00be2e0c2df92b10f4207dc1cd8b211eae326211ecb170c262d2c2f6879f03ee1a0c3348c990b6e164c9588b8280bf16bc2ae8b7e80b7002496e805b047a017c05ccfdb1589017e01992dd001208f459d80351686017c02d91150ca6084c08a891901721bbc342884d08ea05063a98b2481732cec25f87ad028221542158613053e0a6c2f582870d1a1ff42888b49169e10940db85af05c217b48908f630d06058405c87cd1a2508f602d916a82b7490c5e4405f80b600d4004803325ba44548b58b4316762cc402f870b0eaa0bfc13a8b3b0cb21a4c646405f8846184c37487390b760a7c22583170a4e345c5a4405b801200cc96e805b0a26017a0a8c7c5176d048e1cd8ea8816f0b6c05b403788ea444a004c03302b6048c0a88009006e101c2398d0106ba0a2c2bb8583135626940a28659047a361c0d58237053a176437385b70cd1101e0ad81230012054401b80351eee160c4d342a38c3e3682146c5b50f1d056e01b815122d60022091c151006e00248b5815b02a200241458037006a00cc963812321063d7483586e70d4641043cc828d0ea62d7c5b181450b5e41745908b670b0e2d92146d0830d461e6437390410b79048e01a8033258e056c0a88009051600dc32f865d0ca6420c3739041051a4bac42d8b53028a048c168891b0f8a03fc0808bf10c7a0b94563428da0d6420c37390411ea60a2c7ae8b5f028a16320adc151001200d4019865f02b60a345aa8b6b25d616945b0428d82b600d40a88009006e00cc84186a30f320a340a28b91111a23d45788407178a131c4e3428d82a200dc146800882b705440048037006a00cc0ad8b7517860514146d08302bf1b9c820921c82b7054401b803502b63f544d3415b82a2002401b80350066420c37786a30cfe1e6482e815b1ca62f120adc151006e002484186e72082056c2d780350066196490e814517222f1c2df90a482b70544004828b006e00d40198f5d21f21d4c2538b908013054401b860d006a00cc964800902be056c2d6827b1e920a7c0d5828d0ea62c72146c5770afa2cfc6c38b3c82b7002401a815b163a0a342c1899682b7057c0048151006e00d432f92eb02b62cf2146c03500120a3459e85af05462d02205c161049e0d866d88ffd1fe10a8e0af842b006a00244238151006e197c3298451062e0ce419382a3234e045c24242a39b4217841088996851b05d40af427b8c1a36420fdc32f0ed5057e01a803702a2002401992c916523f948eb815b0e262cf20adcfd5132d002601980352592054401b815b02be002423481fb1fb62ae20fdc15f02b600cc01b8151006a4b2400484690cb207ec596861d1326131c2bc878f0f2a36847d886e90cf617a413a829f03c6102c2ec41fb82b600cc01b8151006a4b240af800908d221048eb8633080e264c7ea87a882bf056c01980352592054401b906b1615056e0a8803702b6057c0fd8d8d1569) (ReplayFast.packedGroup 6 0x186c30087130af22dec8c88b448e27180430d83630b6e26648c889a88c03186c1b185b702fa15c42bf899b232226aa1b1c20102fa045438986010ab60d8c2bc889486c726641b189a88e2715c42bf89d1133623341b189aa8c7b11a431e8d3c8dab15c42bf89d108d22702364cb7b0af226a231ec579137d156e2ad89ce8c03232c2bc89488b3f27ac51386db1471156e2bc8bd48ab31b2431e86c90e2626ca0d3c1a7093d155e2ab899089eb10b425892a686b317141ac8564873b16bc4b143538b7e175a001c00307390aee94c802882fb04540be42b782620aea0ead20708e905f60be862f03aa10342e283530f4615642b241d58ab60adc0be83550ab6075431784f50c0215940eb801f0232116c058859f01961b52300c55b09ea15640be44f582fa156c0eb801f083a13d22adc1d502fa007c1aa8569228e171c38b80b1083a0d5400f811720aa39122acc55b0ab20e5c82a8f3b0bb507560be835503aa3fd415741d5904e0adc41381d502fa20a42ac81d70c01167e8b2859f104b19542ef460186aa007c85385f50c0204642658825016120a60be83552011209e0be83551fea451a412c41d20a9107e20c841f23391e264b5857f14e9116625c833908a611441938788867312e42178edb0f120ce422c4475847e11d412145578afa26620bec1150fce05f42a0c63306af0b2413842f3a18a1742137c4150a821e0a100c675214105f631987e7103609bc10085c7022a186417982c902f90bce2ac8119056e1c14830417d82fa2092100c2f303aa0804215801f022e00a494c865709623bec2eb42f388be15a2137c7e7103610ac30c862f003e0464232811706b20d5c13788290b8e155c17991e5104e4522137c62f056e0ae42ad826e905310ac00f919f1c8a209e25c9298903718cc40d8b890afe2212412c62f0576117c77a44f5823202c220fc67509ea107c2ef481b8b0615f423689be8fcf19d400f87e6901f3d3c27e47f788e211b447447e7882a1c2638490008f9b186c25184bf1e851c5e26884d50e2d1ea625690da8f4717141a98568890b1914242479f97721b6c554475d89562a0221ac4351dd916f60d5902c847b0b9491e84bf028a08f43d840f985522c945718ba316ba03e45cf860f05ca4b7c0c280b70b5e12fc09e8ba7172e10cc93b40f985522c945ae8ae31746183c54485bd0c3212d43ae85af174e105407c825a8b7b16f47ed4787882a03e23aecae30eba1e1c5cb475f897e0a2430f860d247a1e7c6cb87b10a4635aa384c4950f59161618b809487bb12d42c2438b895a12ac5c342cd88460f72154c7470ebe1c2430f82cd07161ea41488cc510b62d5c5aa84ab08ee10ac154891b0b5e16cc5ad8a0f1b0a446419380ef0f1229b423585b70f451ea65848b1d030a12fc25d8b1b09621f9a1c5cbf50f521e3c3c687990dfa1dfc3539283028a47845a942cd8e121d1c33a84b50f9a331480084bb059a0e2c5a947098e8e183456e8829156e2b1c30d870915b64b7c1b185af0b66464447e8ae113e616dc6c28e3d08d61e22384d1e10e123b843e58d728f4312d427b475f8f421d7c3fb91d7198a45023fbc7470f9a3314800848b09760b345a942a98c1a0aa23d6c6750f591f3658487cb03091d7e3d08747156e47643af8ad9059a1f2e25d90008f431d1c3d087a90522339a3d6c415096e13f23d4d01516111e8655b88ab158d1e1e571878716b91dfe1728ee120823dac25d877f25051e7e25f8d5a8f0f061405b84bb0eff04f472e477185ca05143ae8523206d1d760a284a70eb91dbe93d919e8edb03ec6d0475f891644fa3aec79f208241ba3accad708e223f2154c6230b761bd415447578b92172c05847478f962b1c3e582e516111cee25583e08e2715e45d04703862e03bc22c46ad8fca2e4a071c0e30d591bee2558ada8dcb028478646dda0e62a1207ac0fb01ea23a236cc0f31ac103b6076849a8a43149c2908fdc8d67056c359808e8d8f12dc20a900109fa0ea406186d902b61ace00d8f268d2716cc2d78a208a3b174482c8ba687bb0f7428e8e268d131e3c82e463d8afe15c44da4625867a34b422b45ed8a823d12184c3090c1516f607d8b8e8b6b12cc3304593864e4462178c67505e116460ea91968b1b03cc6d04587895e096a270c4b118650a8e14482a2898335dc3028c16897b12f42608bdf0b022e92260c57b0aea2e8a25ec9b913b215cc4ed42ed9c060bb46ec444fa1520a6c2f58fd681c31864070844f0d6d05ae28781970a6d04364ae910080e319542eb40058082065c25e806f000a01c404e80a11f1605ac270830b021a00a21a6c54f01f60d320b5c041032e05ac25e800500de02740508f8b098215641d980cd22ca070c27083292469130602084bd00de02847c58197098200122afc4b508b1152676d84568997457491a44bd897a065c26584e1032e01043d381db021a070c0538bf124fd144e21d84390051138602081c30a1249fa265c04100d602847c584bd032e132c2ac927e8997132c7c6804100d602842608f8a8997010403580a11f1612f40cb855b24fd13060cb8ed7038512f60208197065e070a24cc4fd02e213ca23ac047038511ae28c82050a89113628b85190f1110a630c8758884f3b747719004884b11b42348a1e800b001403743c3930a26342348980853b19d425b84150bbe)))) (q (q (ReplayFast.packedGroup 6 0x156c2e3c4190cea42d22adc6c9001618f47ad878d1dc21bcc2ad85790ae21c4c4c3455b8ab618f43cf857f12ee49cc4e0456986aa044c058c01f17ce02c42e38e290ad2145493d84748a3b240c2388ae68803002c3a34135826a1c5c28e40e9880203a23a3cafb0ae22be228ec51d06db0db407046c98d921c8e2b8857f13551c4e16f90050b72150c8a285d08dab430c548455795f611a4575451d826a038428e85570c79147609a80e10a3a155e36a82b704720baa28ec00b0c361b542ab851c8dab104c0704239808e08e2361c8690e2518f636a86330c7a156e4e8855a8cfb18b41aa842b08c61f1228ed10d0a3a13422b5c4ad09562b9a2abc1a30a6212b418a451d8a62147478545319dba1e643538427213a465228ec51d13f616bc4fe451d8b6216cc58144d18a62435c5be441f80160a942bf884a873b0d54268841e866b002c19a857f15e62be46bd8fd309121b8a19ac9831af504d6070833502690e2e3168d08826b04d4070838b0afe0db43f3838f895612b45d8438b81c21f9c1b6834d895a12ac4de4135826a0bcc1a6838b0afe03843f3836d147241f4513438b873a257a1a6c0e10b6216cc3f3836d17ae41f45dd4135826a0d3430f80e10c66183488687e706da41e42b5434d801627ec2bf8952826b038430685bb0b5a1c2c7a48f0b06da04d41a6857f226242bc53a434d869a22741448f5d01f626fa1a6c60d20f21e2209ac135069a0c521b6c413065a054c454838e869b002c1a6857f251a42ac529434d92ce1b0c4c3431580164604574413580162c0c2bf898a81c304d407081750ab1053e33a8415066e43ac824818c826b1f9c0a780e10269053e070814f01c24534070800b0b0615dc2368d9f131104d60a7914d071641f48f9883281c304d42ae800b01c20aa631982a8855713d43f240e1826a002c1a680e1026a0aac18a834c86b313441ee43158afa002c42582ef0b0621542ab831520360db4391800904bd0d36155834d0016440c09a85091f32007c91580291db60bbc68b85090c3218b41ac929f01ce182a1e2d1cf1b860dc475a434d8afa160c42a8315078a273a070cd172456361c00f85090c5a205c1ac80e105de4a7a155c2ab0aba04d2155c7e70afa002c155834d142e28e41e2c2df08e63e7a1a6c1350972002c2be82ab069a11cc5508bd708561f1414485b1231a03bc253829b17861b9c3bf8b3c869b002c2be82ab026a0d3480a8a74869b187c891910e855727ec5818d0715f104d640d800b1b0e06ac09a834d055614745a88ad714fa26bc4368289078a43ca28ec58308e6026c4de42ab80160aac5fa85830f1e1ba4436434d903604d46c381ab069a11b4234809b001618cc89f91411dce26c414490f321120f160f586e70de63cf21a6c81b026a361c0d58d17062e026c005834d0b060e2c30d8bf5078a1e3c2f586e9053229b480a8a4a869b002c256861b17ea0f143c785eb0dd20a644b5901512cd04d609a881b1b0e06ac005834d16a22b5c33e8a7c869b0d3409a858308e61f9c4de434d9036361c09a8d17009e14240d5800b037e065c8cf85b70556160c5a8842715ad0aae4b78d71130104d609a86750016206c1778d87035618cc16082ab0e8e0d3475642ab8016160c236886b131625f44a9897b235a259a09ac81b001621bc3a3863305ae0bbc6c381ab1a2e013c18b85090c2e18340df82c1032e34dc132919f1b060e2c1a685b709661474155813490df206c005858308da361c68b804f0a1206fc0cb919f0b6e0a94772486d95ae422453e434d8c663b9c2128ff70716475c2d88d0c85570aac2d88d7113d2279c11e89de855718341a682ab20ae43844f3434da0ae43845304135869a16c409a434d869a27ba09ac13505560d364ee828b06990aae0fc8cc30bce0aaa09ac135112121ae6b885d112a225a46538972908f19d4875481b9036211c18a901510ab002c4c3858315b9211e005857d0afe25b44bf89af136e0a242d78e1e90371f9c40d41db995e076a41dc08b078d194625684ab15190ade45a832f0a1a0ada326c32f082219343b5838f9e720e3a279c02709e5150629984ca89e7009400d854083b7076c130823e87eb12d41fa84f28693440c29c8ef30691026e33a8617040243ac25b8415013617141f790b51de608dc12d45c5882a3c6c7bf823b04c9026e20a82010c2e345c6c385c501360ca4132865123c9002e3f3800a8bf7185c322850b2375067e657819e8a83007c1abcd1117e23cfa0e7c54102fb073c2bc817d0bf611dc462417d88d2462a005c17d00160d5a2fdcbb30af226f21e2cbfd088d0ade1e282ad19e23db211cc08f1f664822005c239065e1dac2098399071e03640054239916a17ec2ff8605065e1dac20982eb1fde007c188861707320e3c00282b72266002c11c85db07e6478a419cb9b171641f45424829a38a34921abc11506ad209e1948f3e86af18cc0be817510e20d5a20bc2ad1ffe0f12204c417081202c20c4c0a303111946327865122ea247c2ef83c7047244223b1cbf50f321a9c3c786fd05ba0d1c90890ac8e2f19d4100841520a20a721b1c4771eb61e6435387970d0a0d8a389c94308d224e2375c5230dd5180613a871c898b12bc3304071803e01c44128259007e1d8a1b1c4ab1efa139c80582fb098a130c05f82e11ac505f61b185b702fa) (ReplayFast.packedGroup 6 0x109c10f80091f61109e51d86db1bfe28aa19ccb770db637fc5b342db902e28aa166c6370f22109a15bc7390599038630f809900120adc31b87990d4e17441448da101c2112c19c80fb05f60b6c59742b781c202642e8844b06720a2430f8009056d112e04c85d10512187c00486371b421e3c374844b01f61d3a225c61f001217441448da1057b03bc6c242b78eda2d9a159c5e708950abe6ff8337258606f42a44245810601fc1224099855e002404c82b302ea0adc15e84418cea122c36342bd8c6645040d1861f0c6a1e3c374847f0b623c22159c09901c2002415984b70f5a1054245900103021acc1d442b38882114204cc0990f5a19d44168415092a400204cc4530012187c0ba81a30c6e0f843c7878d0dd21bf477080990cd6335c15e91ae8133163c04c921505650266537809911f5114e01980e1001233e422987ad0cea1054800817f0976133c5f3863f0bb9114e229800908a3068c30f863707c21e3c2d786e908a1114e0048441897210ac22980ef0881163628385b922cd156e177800c8a1f18cc16086c884af19d436340139106165c449825700250ade45a841305d6143c7f582b68673229c9618339203111fe4f092531421114653a925316c5110630f86370f1e1ba4306858d19d216bc63e85bb062e129c8828a70862b0cdc27041d98c1a411a070c6f901c20764483847908e22b843a98aec83b303840ec8925055f187c004877e83b3038430f80090ab618da070c6f901c20abc18a8441120a23fc23688fd08a20762220c2af01c21be418a88ff0012110218ac17501c20abc00489050c3616bc63e83e1062e129c2da42af81c21be4004847908e20abc56481d90eb20c542d78ae908a3122c32643158b2a0e742668433214e114457542af82ea1be423b847901c200241578095062e1d4c94e8adc855f2be456d82af0b5e128417e83e1062e187418a8afa88a342443c68ee10f1e3e942dc908521c6323c1cd847f0f264112161c7e5220a03bc18b8766855f2be456d85af0cfa1df48c98afa81c30024306861f01c20abc16184510c6e1e3c3c68ee10b8a16c41f084ad0b624b0449b87cb18fd171630f80090c6e1e3c37488db24a6234a228c2c3055e247425680e111ae16c41f1c00907c50b0e004918f0df211c415780e10c3e002450886370f1e1ba438b8a6e855f05d4157861f001218dc3c787610dd210ac6c2911901de0c5c6748788855f05d430f8009058618dc3c68ee10f1e1ba43b086f908f2114404a8817062e03bc68e8ce915060abc80285b91551114637c800908a10b0e37c847701c2187c00486370f1e0b0c30f86370f1e1ba43b08095102e0c5c0778d1d0b1b33a453a42c38dd217145ba40e18c3e002407082c30b1a1e7431b878f0f461c4c2d7809b11e11e8e30f86370f321a9c3c786fd0dd2499c0d5925300664ab4486479d8c3e239c48e82890ed9163630f80090c6e1e3c3b0858d012a05d43ce458d8c3e00241448e1d1b410b0e31982c3030e002473940e18df20024070918f0b191dfe31b87990d4e343a2c6c4710c3e163453740e18efe1be423c81750c3e002431b878f0dd21d8404a8817062e03bc68e8ce901c22a0a3bfc6f908ee11c430f80090efe1634546477f8df2187c00486370f1e1ba422884b90efd114625c84508b1b0a242c6479f91d611a4477479d862e1e2668e88f08eff11dc23c92eb1502448c674445188ee187c31b878f0dd21d8421587c508a203bc18b8ce91a3a2a822adc78f0dd2156a3a7cbbb13861d1e0d990888cf303cc14f81ef0249164631d87910c1a1644784817d0e8e19e44c247478a0616bc0d98d568e2f44c44d14713a52623aa2c2c78f0ec2161468e46f98c660b1c364c0091d8519e62558f088b8f255c3e481b113c10db604a83171a3a122c1b645c594e6424c50a45b5a20a24022c8c67914a115a62d892c08ab733bc2e845598c8e16d225ec559097914762318c0e86b304641ac45158a2a1642282c4150319118e2868826886310bc3a742238c26088a213c60f0b590fc60288fe284a309441f841918c3e0642181c4b30605109600f8c24883f03445ec441d883a471a18cc3190a0a14a220ed1c9084a11cc512440d80360234026902487df212c2d987f887d712ac5da439d895a129c572436d894e2bca19acae909522be2199d29315d10c561aa862d0856118c61442af896a19f2152c38b2162455a138c97308d225ba0ecc51d08d211dc47f41cf94a211a45264189895a42fa0bec4ab15f1057e57c8ae920fa294a09acbbb0db62f5a070c32d09721be40b188a9085e10c4457902480130db400440b1866614e2038c5711019002609a80e100121074141872d0bb6022c123824303324922004c13501c2007c0ec80090fce073c058863c8013002c00480af03b204d405682f500e2026c0c4817c80e30024056813501c210340ec80710c36057c2ad82f107de17120ecc00b001202bc07087a303b21454157417d8c66002c16082a482bf103430d8f5b0f1a3b843c787450d921c742ef85db0cae16dc1f78427062a1e7419a400981c200247f785c702be002c31982c51fde05f413842a59cd6002c40685790549057e0708135003e0024058c10f02bd002609a80e10ad21c4c005800906aa02c41ce8187001618cc162841f07d515a609a800901c2002c2b487138c36)) (q (ReplayFast.packedGroup 6 0x1bf4074878d1dc246cc3cb86850be610a43078a97151a294415b8a62885320e43338f7c87df42443cc86a70f1e1ce437491a7053214840d5879d0c690eae381809901da0fbc0bbc3b1096606a421983ab19a6305c0bb8429078e022c3e982590f7910a62e787bd08110fbe381809901da12cc0d480330a510e460198428845b105433a86450b7e391c2ee803f045a09921a0c645065b00cc132803f108d08d65af92531595052e41684150cea12dc1d885291e8a0f1c024808b047608d42ee83910682052c12c40ed81da12e430d87030c6e1e64353878f0e8a1ba43c680990c1e10e427f88270b2a0fbc3d7832d02a6403c1cd87e124ce0a2428f85a88fc327e468989f68f5f18dc3cc86a707de209c2ca87970d0a1e3430787e10546499c14480ef0a3e1eba3f0c9f913e627dc389c47310990fbe1f789dc89ff02642168c1709761fe46cb44398ec216cc8cd90f109fe4442076c4390c361c0c31b87990d4e1e5c342878f0dd2146c41788290b2a03b440d83ef24a61f821f7cd0f13c103b6209809909660ec40ad809f07de47bc07644398c361c0c31b87990d4e1e5c342878f0e7220bc41485950872206c38987e19a1e2842389c7130fc249cc4f147e1901a0b7c3f0480d90721f8221cc0990a3612cc1d8880d1e8a0f1c024833f0a2e10e43f9480d8e0620a42ca851b01320b5c1f7880d1b2e173c260c4bb098120a63258828905f16cc8cd85f28f5f16a439ec4210e791c0e10085b70f961eaa2f9c6510b29156625c87028a5312cc1d885590bea17cc24b87af1aee05dc2e18259081220ea27fc4b9085a0ec418192cf062e008c27f8528905342443c7860f252616ec2558cbb0ca10cf6950833d1a25209e25384ab145d206e4fc89f513ee11a4426480d8ab217d42f987f28fef10b43f9cd77182e16dc8db46c786361b1a3f6c7b920091f76005848081c7045426680e28f474784532479d9ea24aac8564789847a2db23bfc03305ad004e1cd8012851b0a3431d476f88e609423b6d1231eed1c0e166870304f51d9e87d8f768a4f03ec14f852720b51d6600585948e9f1e5c2398fde8e9b0264525859114a90b3630682cd0bc221822c9c7f7234112c607d827a866720b4199442f885e164a0d2d077034904ee0b3813a8443192c11040e38962038c3f247298366499a38bc46d0301133e26783e087d714441f547138c663b9c8cd841c867b16dc92b4339822a1c4a195c33d06560ce2389c8170e52064a384c9af0db626c231acb331c4e2ca20c0c0fb0fe63c5c31a417f82fe060412c46f987d2056a262c67509891b2695b89a28d8f11b471346b39de60022184c64506110d6e4b0835b093d19f623b91ea8ccb11c4488431583ee0e6c3a640c7862a031a0b5c16b03b9193625384ad137518fe3b580088bcf12ac5ee45c5867614d2048c27520bd00c60188090899f178426744ff89fe11fa2c7c9450b1e3b622dac3170605165e3ee87ec8b2316fc28891548b1f07dc09e83908aaf47848c8870b0b6e1bf46cc926089072584392848288a7009c2ab406d808601b21b2cdb306ca39b2133c51704ce114a2abc51708fd152625684a7175d143e8d782dd05be2ae2038c84b00e236f2262c64709890d961b28e6e899f183c81e447fa396120a229c3af0a7510d67e68435005111464b0835b1831112e32285110d19109e46c8a2d08de23821f5c5bf0ede391a1b5c36b1b710e8e1d18cab016a384a1b5ce8f06d63a4a1e2c04d067d0e7e115913c873b0f146e38ebf06d63ada1b6ceb91d36151c763433997e220a219ac6650c6d031e6ff88a7066e12e490b9025008e1524961808f0146031c8b98f468667104433a870882bf12b42538a8a813302640af833315a6002484887990d4e19d420a900109760bfc87b87aa866702640af8afd15a6174436d8aed09720ccc239875315c10cce36d8aed095620bc41880090c7634ac3cb87990d0a1a9c2738f7d05fe0f4c05f8169049e431c34e9123067105f6255859482bf057c220817d0136057a16dc46d24e505f60be864b02be026400482db21221e3c3b0836d06650b6e004809902be05f416d848b07390b6e04a831725390b0e7bb8abe82fb00242ca85af01322b3c004884b1071057e0be815f013215ac19b84ab220a129c5784101914e37fc60380ff02022fc20bec15f0c960264004863305b605f419a81cf254a0f0a0bec4ab02fa294425382c315e10b6e325859082bf057c1f5809905b62944573863324e644fc7f785570786131c3c786e905d606ac79942db87d6057c04c80090c66143c89f81cf08d23fbc8a586370f1e1ba417581ab0aa22ae20afc3eb01320024319815f05b6073c2d7839f0785057e1f580990012183431d878f0b7616bc0af43eb82ea026400483eb084e2be417e83171b29109e23985950b5e1d4c56e43eb8132002431d878f0dd23c242d78a531b0a03bc81743398c761e3c35e91251b62058216dd0d915d103860048594813302642e8800924ce03840d7861f0512368416d80fb13850b6e04c85d10512002430f8da101de205c19c40e18132174414480090c3e03846d080ef067203ec16d43e3895a0faa19cc0990ba2187c00486370f1e1ba484481ab05123684077844b067237fc92983ea86730264070844b0ba2187c004863705123684077878f0dd242240d5833907c6) (q (ReplayFast.packedGroup 6 0x3a3c18787330d1e3f1c1068e910dd600c2187c11f0f1638ca0f3cdb9005a3a1c03b834901661d44655403986fa3a541a680d11d260c3c74681e70072073a0f3c30f1d1a0274051834d014239946458e87071e36e474a834901a23a4c399889b0d1e1a64109821d042e1aa43208e7d1d0a1bdc5198e9b0b16168c0f38e90861f0274051834d014239946458e87071e36e474a834901a23a4c187873311361a64109821d042e190473e8e850dee28cc74d85a306fe101e1e78e90861f0274051834d01423994645838f1b723a540688e9319d633b408f8e3301ba118422f845b061e1adc0188e8e86bf034474980b306be1cc480b85c080633a1c73e8031216e36c21bfc34901a23a4c0598c5906fd0d361a680d11d260f8e74b84dd1d2900c66dc8d47006239f21a6ce9701a23a4c1e9834d0e6241341f18e87019e39921f1c3490186382c1bf8db9071f0324732437f8ea21caa1bece0b0187030c732434d8692034474980b308090d260688e931d2a0dfc74c426b86fa3a620e7c45f1d1d062644d8db10426085c73e826b1d0903460688e64828f31d46398660820f06bc90640f5820e1e6202cc4a121f2191c0a38189071e01c402c80f512b5068e0d586b28313051c2b590f90346062402c80990a16073c9684189828e15ac0d182df0ca20a241f1834d10fa136c968818904ea1cb490385b70b7a0d221f1c4a121f2191c4ad4189828e15ac39a84070356361c0c44147a1f2191c25080f512b6016400590910f321a9c0a384db25a2068c905834c828f43e41f1838f0c8e128407a895b00b2051c32843e3a1f2191c25080f512b6016400588a30c2e42443c68ee1012e0f8c26181891a2e142423191030676144c8a4409780c6142c04b820511660cec28944c3a1f2191c25080f512b601642dc88190bd9051e966834c820f1a9c85740f581ea00cc26d40f584260b5a006c0f5125203cc53e40038bfe3e7423185371e7e0cbc0018fb30782177a001c653000601bc08380a1028e090a001c6470c8a000c1da9032800700340018fe1001d0c5692286e71ea64104429831516410246353869b05fe02440b04215969a085455842f9885a15620fec4c303f9085610a85510dd20be210acb8105ba08543a486fd05f31c2c3af421583560be40fb821514861a0432f906d05f32e0416e82f90e161ba484186810972148a3afd1e117011a065c08ab122d603bc3e28522889f184422742b38d020aca3abcd2700e2110a3a6c00b00e113fe27f89ec8d8b4a44362928f222e27b2362c9d9251e2902153c623054e1b147b547238dd21ce4391473d8e721ba49498527895a149a391c29b0bd643ba13fc27f24c11c0e2b884808df3002c8cd462b80123d320ddc1bd037600a215fc2bf0c560b221efc3df13fd1bae305819d01d649b2371c9ad05ba267a36bcba50b722e9a198c3310f9229d40d78a168dab013c02492208cfb184c6d145d58066175412346658cca11dc23889bc8ccb231423488c8874f1e3c3c687451dc20cf21afc35f074d0ede1db86608c6b12b446244559db61152028c05100aa37022f9ccbf053d17b60058c8e8b8f007c04280831de222e22d4c1171a21165e0c792208a1b14342cb451da20600a40de851c8b2f045c014458f8762476a27ec4b509f9156625983b1259d14fe07d81531eaa202a265cf3f0a6e013c265452986520cec8e2452381f62efa290c4ab13a9147e07d89c489ff03ec51644e38c5e391c29f87fa89b712ac2568a2487930f2445d81b311a50eb60a28a9e834f028c1d686f9034d10fe0f0843082ef00cc0bb85288873129c46343c9836a45da198c51b0b8d071606683ca8043023419881c4802b0054010833f079102b605580ad0b9910a630484ca8483020c120440187d612f21f7c5110eae45521f3c3b10bd90ebe1d78028879b10cc3f943ab804e1ada15bc79f08e211dc5464027804e3eba155c67d0cca2ca2154d19b140908d61d882aa82a70514371412f862e14b2076c145193103a614482df07cd01c6074857d0a360aa404c859101d215f428d82a9013203b409785710c6601c439181530fce08d414485710c1e1dc45e284db0dd60f3211acb370ebe2cfa0a9c5710c1e0ec40a98bf9031208d42c786ff0d4a3d242f885230aa108d659686db167d04be09780e8839f163c0e78d76825f15c42be851b0552026411a83b10fce1644319807115822bd40978400846b15fc2b880991d522622076c0e90afa15c43a680990afa146c15480ed0ae21f9c2c8863300e22a6c533812f154503b62b880ec839f1a942db87ec81db0ec42098ea902a629dc298848b0da903a638183ab01d203b430d90910f1e1e343cb87990d7a3b8434286a7039e08d48d984ab23c220e44ca8fb105be0b8c33384e310421dbc7be4235a1221e3c30d84b90c1e4b1c2ac82350546499c14480ef0a3e1cf43c242358eda2ad20e7d0910f321a9c2cb82fb161e2b345b581450dad03a630d86370f321a9c3c786fd01d24784912883881db1c0c1d580ed039e00cc87c90910b2a1e643538235056e0bec36d850e856f42443cc86a70f1e1ba430d860f234e0fbc6d082990356147c3ce8785087e2ca211ad0910f1e1ba411a82b70db6494c56642b78a1e2d843af8ac8839f0eac381861b0c6e1e3c37e80e90f321a9c15b8d0f039d0ade30d86370f1e) (ReplayFast.packedGroup 6 0x1b3c321858880cf0044005851b06ba4b82023c63108ba0672008c02d00a200bc150800506ba371c03580111c2e019c74f402d800a003c175803b022e18c430b804717e211240df819d08ba0e5c1e08394802301ac0028dc700a20bac01d802f0542146c1ae8199219616a470b876b1d6600b4395839f0d1e1a447538fd10c0609340e58011063d01ae08c811500a200143f4803b022e0c4408d816f1ce5019e393872a807704541ae800500a20e2c3ef802f0106007c74f82531b8e01fc70b80b5010239640428ebd258a014c31480670076171c778845f0f8e3b0c76284770275019e96280a9014e01441c585cc80a30bac002835d032e019c29e8355054a01440358081010601fc042801f1c2e371c74f8ebd1d6e396405a928707ae405c15c8eaf02ca25d2035c61700ce14241758197054a001400791bb1a22345a033c2eb0f4e3e2c05381970b523cfc17587a71f16029c0cb8ca90a1a045408b8047009602ac050871d031605340ab406181f6113a012d1490341001617580050716018401280a701524b142e64025804a01045f888b480c30094002838b008218a47048bf108920d5c79f8199071a0e242a285db019607fc3bd811501320b0401ec2151b7a00e201dd26906d90096197802480732c4c7574025821e1dac012804101b201ac05180cd055900c6490829e805f02740688db900620d7401c8e33005e019c01e8e8d070e3a4c05e80610d32190401d90431d2100f6018835d007238cc0688db9005e00f434880de807b00e47198e95088a03446dc803b1d220c14018802f06ba030a018c0d11b7200c4746826b013a00e40188c291c663a3474a844512520344087811300763a4401e8e9707b20c146dc802f063a1c5435483a104fa11f47c18e50807b117c033403180de3a4c0338f0307ca3a6400f80391c6603446dc802f1cca00ec748807d013a00c40b6845f007a086c74b824907b2024c74581690166034c74387e901760fc2059ce8b1d2e199c74d409380ce0f9474c801f01a2399401d803102f2346c648919f1a161fa428889b680df3a6401c8e3301a236e4017806700763a4404e83cf017a0e0c03086990c82117c1f1840480cf3a3c732803b1d2200e4719809d01263a4c0378f151b720dac01780bd00cd01be732816d0062136479080931d2600ec7488e8f07ae36e41b5806e81273a3c732803b1d2200e4719809d0126136427584ef1d2a3a5c06b80eb025a36e4059836f1c1608341e0871f1d1a189c62640eb80763a4401c8e3302e61f143c98e510912074206bce65006205b4067c1150305024e732803b1d223a3c18380391c66027478a8db9005e3a54059836f1c16024c1e0860324c63a32037c0391c66027401780bd0ee900f61c28e948077033c705803d00763a5c1cd806e807b08bc732403b819e382c1dd83b909f6394401d8e6502e200e47198e651cfa3a547468445185200c474c85390f3614945de8b2b001205147a28baa8077033c705803b077a00c46758ced0e5e39940e684ed0dc900ee01c8e33019e382c1dd8e8d07723a4c61484fb1ca2035c018808f007238cc74a844500760dcc04e803d008e36e473e912b0d22180c357832112b203f2068cf231cc9033e732839b1e4601bc74b80cf19023942067c03902aa38ca061c603063901be74a8e91007238cc6dc802f013a01bc3bc8e9280df105401c8e3300620ee4705815501a23992033c14300c100e6075806700720252033c067024e382a033c0eb0072021c282403980ce3a4c01c8e8f1d2a3e1c6dc836f00ce3a4c7c38db90782382c026809d0e661a54313806f087a0374084406f9d2a03ac26c809d08f5019e01c8e8f1d2a0274018836700de1cc482680671d220eec7058733018636e2037c0391d1e3a541b383d101d61364067806f1b71030e06186de80df02f41ff40679d2a0d9c96c4039807201bc6dc403981d600e420a8e928073019c705809d1d2a0e0439986990c821a4434e80b501d613641ff83d5079e3a6c748808503123a1c01c8e6480cf3a5404e83c11d2601bc6dc80bd070204cc398904d2512019c73e8fb30fd101be0268031071201ba099c3c11d263a5407584d9017a0e041dd840707fd049e06e888e81bf36e404e80650e66037a075ce650062049c93e40df9c161fa47d981e481a33c1c72840cf8dc23992061c1331cc902ce1b7830707ae3564399409d9cca05b408e8031030502262cc83aa80730f541e98e9b247e3a5a018ce650146027c0508845019e382c74380311c6600e404e81551ca100e601c869f013e028405188451c1603246dc802d0166022201cc0311c66027c05080a3108a382c0648db906924134399811f1d2900c606480cf018600c474b80df1ca2059c3f4803901d6066c04f80a1014621147058077019236e401680cf1d0e034474980311d2e0f4c1a4872b07461a44125869d1d0a082410986d081d7027c05080a3108a382c0648db9005a033c74383490166351c73e872b043a1a4434e8088818700c401c8609125600e4075809f0299027601c85fd0c1202846758213042e0272018c0311d1a117c1af8e8e80630344749803107a2073a04ec1a51d0900c60188039056a3e3a018c0390c0e17f4304834901a23a4c05180a1013a33ac6768e8b0186382c73280c9191636e4743824f1d2a079c0b28e5108be))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec0ba861b01d601c44d889a10fb21f6c1b18115118504ee38489b88007193c001413383560242093c56316a1046e3598686821f1b6c58c410981d618a4563897f15c60b0430d80991de60fac56f87a70af200bc7d88e7303d209b46e340fd8f0e0992075cb1f150603ac5ab82dd0db224b41fd8add16ae02dc7ed814501de1ab476840eb974603e40058f7701de361476840e580b21c5c01540d181a22a8c07283f7154e002c07540e581a22a8c1f580fd154e00240728a7281fb42cc068c0eb01a215e44b940eb94e618a455380e5a122037e3cc86a723c2019a04dc09b01a318a4553409b81be2a8c30e89e901a22a842b885b30e860f8418b805922220c0c04d40d181a21dac04d40df81be2a8403880df021a25cc00589e9154216cc30d909121ba1e3c2e886c11c8e07dc1128a7281bf034468b409b801227a42e8806703f2026c30d80592222037c55087e50c6e13d48bf878e81bf27a404d8059220e4442068c9e90c6603442e880090b620cbc19b80591dce3c2204dc09b0ba1034618b861b0c660cbc19b8ee70b1e2ff491140cd8c660bac01a8ee68183013429c409788c61472035c0c100e648ec0e2406780d6265c3148b4300ce034459e406780ce2af4531857f0e5101ae4cb806714c62cfc314809680cf01ac066802b14c6019c59e80d781b61cf43c7406780ce03467f780ca80cf2cfc30e8a63019603440d582eb00ce2cf2068c00b0c6e1e3c37480cd00563ccc53140cd94c63dcc5a180cd01ae2cf406880db8016424206bc0cb1ee62d0c0058a631cfe02c459f81ab0c3a17ca066c0ef02c6032e3148b43019a475c58e80cb167e15dc02c80d70055032e06686291686475c06d802b0196345c18b82b114c5036e0d5806b019a016401580cb23ae1acc06bc18114c5034e25c82ae819b05d4065cb3d01962d0c03880cd022a2442068c78f00ce15b2066cb1d167a298c0658b4308f215f4587863b0f1e1e6435387970d6a1ba417f8679132d032e1fb8b1d167a298c4cb8b3f019612e48b185730a02448c10840cb8ae61404015831b01f6084204bcb430af22af40e4853d0582499c01781b302d62cf2035c6291685019e0d9899680cb2f340d989cc804b142c60940018c52000447b861b00ca3d6a000c00111d2025c012847311e2006c47740018c5223dc01288f1003600040ba82b6800300043a988ea800318a447b802511e2006c47784a90c2e1efc5fa878f0f1a1ce437988e70002019c285876b013a23cc0538317064a23b422391fd0bd6238c8d188bc800323dc01288f101320b24000404f9ee20afc2a640258c660094473806b019620e2012c8f7009e0094479404f8ba223dc03888e70b72013a065c57100ce23ca032c7990d4e019447340c5869617c205ec5b90b1a1ed480240b39252060447440ab92822ebc2378b96814f47d429b409b8b620382047c5b90ba1006e0538561082a12dc04d86170cea03146c3801b098a19842ff80030a6a07cc059401b8136029c2b080c51b0e105433a84b7006602cc06580ab07da023c00d80bd22e5032e0538675082a158404d80bd0751031625b86750196211c06282d68197029c2b084150136185c33a84c507523ecc2ef40c5846e000c6c140a7814e185c33a900109d613a424a85df0bae02147dc8313046e0a12054c6d716ba1f5c59240a7a00210546c3809b0cea080424a80a70152173204dc84701361eb42858675082a487c7a740c3828a0c5205ec4af099a13e205dc617207102d6946896712a606d44c3401187920042059c3c702b602ae06291c0814710bc15d40a1895a060204ec423074d025e31488f681270724017406b85ba2392012c0670132002431988e7059200946c38e8111e20f2484887990d4e013c2db851511ca0b748568eaf04ea47a40ea402580ce17440d5802511e216bc281862a804b18cc0338009059235246a5809911ce1efc01285b7009f00ec47240259a2e013c284871b0c5e14542b28567037e0c2c01284370375019e2df8ea91c8e019c0cc806b1a2e013c0df8081845601be1da85da80d722f447388f10afe12044724067917a186c4738d8711e215fc31b87990d4e01968f088e480a318142998456808f187419a8552805700ac33886cd005700ac0238bb080572edc0168ae70056289430f887f00a218dc3c7878d0dfa3b84032809716522ea40a2906e80cb2edc016809880a300243b5832f2181011e5db802d00e100ee16e85ec805b2edc5b0800b09022ca2015cb61008e00ac01d89bd04ee00b457382130b622ed41f5816b0a1647b474491fb22120b7c17a8e9c805726f4016803b0b6200ac5da8b8707d615ec5d9403b937a00b457380590075011e5d885b30c1e01642f889bd036200b457386a321122a3201dca8d0c260392016c629176e002c84887990d4e45f417f402b8b6616c45d881fb1769004646f88f1035e232a002d2df13a90006028838b05d60014314861706ba0a8408b800f005e00ec0168011001613cc10a854700d601bc4bc80671c1a36ac70880db008e3f44014868f0056012c0328c2d000203dc4e2406f8022014401786290716002c10a85470a8600ec002800f05d6185c3f481ed1b82372402385a90ba60e62035c11705d600ec00884f3037606642d4876b041d019e02880050022002c01782a10a360d740338dbb01b6) (ReplayFast.packedGroup 6 0x2640e586fd023101d6067809900ea036c3c786bd115a006c4ca88a080eb033c04c807502b31dcc3c880da80eb033c04c81c502b201e403d80750bc217a40be878f0dd21bf40c98d8703560b5414c87fe832702c403d91b1109101d60678099038a056403e807b0b3a16dc03a819303971e3c06d4193816201e403d86fd1802212203ac0cf013201d42848d871a2e064c05385150349071603e807b1f51070e067861b01b6070a080c1ab0201070e0678637098e00241f58158837f3c0440441898d7a01e40c441b190223c04424415d83563bca0a1c7f10e8a1ba4360807900fa01dc03d81ab044e0a6432585b10bd6214424991dd0762210a069c0d3107d04662e88f0110a102c603c807b100602c47d688368163200c058886300360462058c1ab100602c408cc86503661f52058c803019e1b6c42e84b909b218cc08085a101620cdc6ff8187087e216491b8d2105920d92067c0cf0ce21b34067c0cf114a265435d90410285033e00d88b1019e22dc44187770d4a050a067c1191112186406788970b0e0b5c067814b112d046608c881c819f19d403c8077094e0574253807900fa214c2488889097612d43d0835907ba4a540674193a0e217e20c4c0770ec9050e42b8f011039046603c80770eca1aec8208f0110ad040e038800b0b66466c08c81b102060b3418b800b020636541388f08823301c4005919b0b66133c081c4ab01a103060c480d08147025401984b50c32122c800825b03e60124019855b04bd024e16381871ce502261d68a6a8107433c123407f809201c2025c7eb012620d2024c1151b0a06e40229105032612e42064029897200a42158003022e3494019804908ae0144122832a8093045c08a810300960302014cd9500920a4c14a808300fe0c9c0144083808a0a4c14a8033085612e405188a70b324882024c293008a00cc36a40458092181c0228293052a0224042853b010600a422c81e0810b02141d740458112191430c804d0096011425c85d507950226215825500920a4c14a80330112091421880288113012430392d500920a4c14a864501120cac0e1408980920a4c22a40498112191469285170a1614642258631006630a408b81191f9209140148049048e076c7db81432401022631886451a4a045c28580330856186404482450612013488c4005800a26b200ec017003a008c0d280030f75069630b85290a81060e0c180d08347061c2218e24834349ec0ef823e833b0cfc024824682df0c6c0b7419ba20a01620ccc0fb14a502a605482148317192c8934189a106019a0c1c55100cd06062e880091b11053e19b876b0131038e3398030813b18a4018c0e31226246404e89170062006c033409d81c6244c48c850b013a22d4059858302d1027607189130a16053c486891921220604033809d079a243a0c0c0e30036244a0a7c0e31226246419b814f085612e43a9863f02ca019c31d80310f1a1e5c48b8ee10d0a22cc0c7890f094612fc95084df0b6e0fe493090cb0795038e48c818121221e5c342878f0f8200048cd88d500e21cf448687530166038c2d789170672019c0bb8473109a243a071c9190c36060c39d80e300cd060e000890f094e09ec0778d850fc5060600485710afa24542c880b282fb002c31b41738c3e3d243c89089034618da023c5010e8e06cc2ba8cf6806305f42d7858b001242443cc86a70062244c8f089228063162c00481730dd2000430d816900620604063855d121224540778fb10a0e16e402381e3053d00c62c5800902e61ba431984d9059200c40d582eb10e23b0a018c001234a00c20bec58b001205f20c0c001001244a46bf41738c36162c0048fd882df03ec0d9829f04220acc37740b382de24c40c18933123605a405988fd05be2f942bc83eb125d02ce00081831266002c0b7893102e603ac285801b0302301c02c8871016506060c18933001606ac0c04183923605bc498817301d63bcc0d5818882e7246c0b9818312660626338890b000205bc49882dd25b615447af82750dce07dc7708e47125e3da464941838312060c0b9c173000106262bf8168830700040c0d1a5121505e6309825d1a1a17c413a81ab0d4a483c11f416f8c5205ba0b9c1b302d105c62d780e082df24cc48d858b001242442b1890a82d318a4468816f0c9605a44658171119a1d0c18b81730c6a05ba0b8c8d102de05a44658171119e002430d8c7d062e18d40b9c16f220a10e20b8c8d102d2232c3a6816f11a205c446285110fee10e20b8c16f087a129402c8bf9118d05be31488d102d2232c038800b000205bc32b81710eda22fa0b8c16f0cb21954327862911a205a446580710016000446280a104ca19920b7c8bf0c5223440b488cb00e2002c000828b02de0b347ae831701de30a443a416f918205a4465800100e2002c8cd88bb0b5e233c322816f11921b6c1c888c482df05a446585af119e0004038800b233622ec1168703119905a600d862902ea05a20b6c1ab01de37fa0b5c0ef1afd05a646888c511921b6c00040d3914e034a003c5c9000d059e311855682cb1df4438416386ba109a0adc3e907e90246048873e82af12ac10e821f21a10556314813a82874b4c3e2413b827626c44dc8143001601c40a6c01b01d5050e4dc90911342158c4c8411b8c3e43cc16f81ab023504ee26c896d1372)) (q (ReplayFast.packedGroup 6 0xfc7a781150c2a201a059c6c518b502a630884bf08461b2a03ac621039203a2006c6290152003403a80b3029a183403880db0f1e1e642dd85af16b60d2c59140b38152003403a80090c9602cc075807101b61e3c05d85d1019a4a4c53e40cd8b0a036a05dc0a9016604ec07540b3803601d6059875d01520034004807501d602cc02c80ed0176012437d40bb801a01d407580b300b202a406680db0f1e1ba4084817d018e03bc05d829e82131d7405940eda4ce05b415140b381520034059807501d6183406680db0f1e1ba42dd80ed0b62287c4f186db02ea2872076c0eb173a174451086db02aa2e340d78ef9018d0336054800d013102ce03a80eb001a00bc0ba80a901b61e64353815d0152036c3c786e901da49140934075801a02a4306807101b61e3c3c880750b5a1a4c2d785d10e7a01245c64075834602a2006c0cd01d602a403880cd0152042406d810f0f3210540068a0f069601d2006c0a901d6003405980db0f1e046c11686750bae02a406d878d1dc2002c2db8721191e12ec0e9817f0ac1046e33a80eb10b629b439e820102360072087c0eb0152036c3cc86a7025a02a406d87990d4e043c8f08a5d009203b2087c0a914da043c58441ad81b61e34770878f0dd2002c2a88d731ea200ec38181ad03f9068e3ae813ba59a04ea0bec4ab143d046e0bf84fc821f1e0409d410981b61e3c00580eb0c1a16cc1d2929324de29f411a8a7e819b02a4084811b019a084c05480db0f1e1ba40aa91d5021e1eec00d817d05f203b20bec0a901b61e3c3748155226e17ac8ea850b01960e9c58d410f8036142c0548c0701db043c06540cd8036084c06d878d1dc21e3c3a287390a161d74076818f180e033418b8a7d088e389c21088b314fd03b600d80d123ba29741cd83b101da29fa08dc0a90212036c3cc86a70236057653691e114b9046e00d80a90212002c285811b143e1b6c50e8c07035605f208dc0a90212036c3c786e90a164b1430b8645220614dc0d58299050e132a084c50b245a146c084811b02ba006c0548a6d228235c208dc51b021202a400d850b034605cc3d9811b200a09d42db85db18320ed479f41a381523b9c80a40f98a1648b205dc1af02750186256806081532c9407c80bb144602a45448b25172e16940248b8e81772d7405d8a8881f302a45cb8ae301f2006c11e8b9e81532a245ae80a9144602ee0aa81af04ee4b6c59240a9815203e454481a3174e03ac2d78049171e2c941458e1e815321e40d18647012e10ec05480bb052a00ba0d1c87902ef2fe40bb4135826a17420d0c02b248a019a072c0e501a10626236818882bf057c2dd419d896e005420882e682f311b4050406980d20b12073c10d030502b6873819c80971ba4922403d85ba00cc0bc402fa206039c17782c103ba00bc04c8215009600cc6de803d1d5e02b42a18eb124920fcc5f3823f1d4606ac0f581a081cf0b0404c91030c2e142468b8d870c5a48c405382ef1b7a4a7c7578297003e06ec0738434815b02b410a85431d6106864c68979205a26b2047c62114f629ac047919083270edc2ee40c9939a03244b8401d8c522da40c98a11003a2d9458589a3098e1e3c37491d514dd064e037802b032612fc5af84bb09f632720c9c62916d200745b289a30af2131c3d58d970f1e16dc47d86e908d62c2c28781a10356068c0c98b628347063c60c85fb067647c20d0c55114dd01be03789a2832706cc537406f8ce62da400d8b6300de29ba00ec3f714de2da400e801b16c6268c037c781161500761fb8b0b003a2d9c75485bf14de2da42728b631a2e47e4037401d94de01642c58b0b003a2da400480e1234a16bc0d58192803b29bc02c854b0ce2217c58581a11422068c68685af16c6025c68b8d87003a0c8a0d1ca6f0356361c49e41a18b6234340d581b50327361c5b1418988e600aa03ac075140506061548a5e80eb2c9407586f914b9015e03a805682b301d4128414380ea3e6a006c00d01b61e64353884704ea0bfc536400d801a06cc0aa400d80160624006800b01b61e3c0a1818121e2056475483b1094e29fa006c11d0a36002c0c98a7d0b26186c41585d1082a00341468a7f02960ec422983e68327047406d878f001a15b20c4d0d32121060602489e282fb278c8d28a0282b3466c2d986dc82871d8437481811b121544591412d941e4784501411981a21d0403340d38f4e0682067cbc70db62eb2064c6db137502c607d8fa0813b03dc391407380e601f60648e7280e701cc0968e7280f7110c005875680ef147c4bc4001924e027403b8941129a000203cc2c900f101de01888d100020b74145887d11c20b2403b8001127e01e470f814b0036253c2d7894a80f304140d140778092028c17782c7030e39aa03ac0cf00ea1e3c06d80770f9e02c416f8075189202c203bc0750f1e070a03ac11902b21bf4360807500ee01ec78080790fe21c1c0d8850b0286301a03cc1590dfa01d403c81ab00fa06c419b818e80fb056403c86fd1e0205f203cc6fd1e02033c21e87450dd21d8403a807900fa0a7c14c908901de17a42f585e51046034c00581b10a5a3bbc18b864b0606124c421417d83661f420acc6fd02b206fc41f41198dfa02c403c807b0231056603c86fd016201ec60081890ffd046660087fe80eb01d40678099023205644414119819e) (q (ReplayFast.packedGroup 6 0x360a012c0250036017402386291799011e01280a5009e01740238a9f12e244b452783f7153615d405e85d10c8a005407e404780ba011c31489cc808f009402383330019011e0d9804700ba0294012858100ca01ac38591e1167501962c0805d0a9205bc5d74047836602940278025225a0fdc0238af50f9645e2023c025009e44b4032804702822aea032c09d0c5201740128a370b660192052c05d0c522dca04ec01500ba009431480ab179a16bc5e9864500660992027c05d009e0094339800080d30c6c006405d80ba027403480b101b6158c0558b3501b602943c740b181b61e3c374806900ba00749228b0c813b009400d80b280d71ba43b0856d053203bc2f4812f0abd0176035805d00e2002c06d878f00d20e9401280a3140d01ae012806900ba01c406d878f0dd2486a034c05d00e2002c538848114c10176012801b0166036c3cc8b6d06962cd2027c05d001a1d4c04e806b004a01a4027409d80d6009400d8a9880d701ac027807101b61e64353809d23c2298204ec04f00ba00343d480f31faa1d4c4dd406b809e29c407980ab16da3f544d2404f804a01ac08e804e80d72dcc54f80f3081d019600d8bcc80bb009402e80a300ca01ac0558bcd013a03cc02e811d004a28dc2d981b5053e1bb433b8c2f042a10fc20a867504020a741a9815b22e502ae00d802480d70274079806a813b017404e80ef102e009204ec06501390176032811d03a2017404eca9f00d7186c23c8f5b0f2e1ad40904069803601aa02ec11d03a201941ae8069015615245d7809d0d620172034c61b08f22fd4920878f00d2029639e8b2680d311e40c8806880d71ea45d54069804a01a400580a100362eaa032c673004900a607981b322d200da012c6290d7200a45388b6b16e61b6c00e806b004a2db4059810300c9009653886db003a142c0128c07001a06ac2398347161901ae53886db003a02645b880db0f1e15a4032c049142500a60148bc900ca01ac04c408383560baa032c0291792034403280f9016601ae06f80da80cb00ac939846d001a16445e2806517861cf434440659de606ac87280b08053019459d8065016a00a40598b350db6040c5938049140d00a6014861b0a1602d40358025180e00340d5847302d640a2035c029016a0164285851b0b1622d40068473068a3c2c3cb87990d0a1a9c36d82fb1efa139c43d82e107fa015c2d390af019100a605a806500d6026406d878f0d722ce436d8569164e00a4503406b8956026406d878f016a1ae42dd80a500d6020a052c099017616bc05240bb81321b6c0248baa816b2984032c065153e02ec05a848102ce002c52740bb80121202032c4c9246602ec0328d87042a0d2c16e86210f721b64335866d000216e47e0811502ce2bda05dc0b50d66120205ac7dd0167010c0388af2815b01c43a780da814b01240674083946a1be45e5407ba58a17ec285842b09721894242406b8c9605c45184069a4e62b92026c2eb082622d47f7832f08c6142c11c8219082d010e00a803f054201c453a82890132191430f877f162209945ba86db00860074011842b0ab21e22021c8670db6493c00e8459124500fe15080990086463c15080710c66013401f84bc809b0a841f5404385be010c03482750cea01347b48c8e80d3010c16f861f0d0e013629e8633097a0bc42db8577001a0b7c30f86011aa5010e29e918f0aee003402184130a61010e3a9863c807f0b7c31987e71f3e1d4c69e401f817e139a00ac04d002a1974052801f0c2e070402087a5007e100c041401f80860b2c6cd8043003e029400a803f0c2a18640348d2919b207c44e2897901ee000409c8cb480d30b2c021c619015a041401f865d0086091c00f86170c2a02ca021c0ad01b2005200fc0a5002a007c09c86150591007e1c980a5002a196c32e8655003e0034021813718de11b40a386170c3200242be85770b7e2ee2021c0150cb601aa00fc043014a196c32e865500f631bc056814702f6005430a801f0012002c212806907dd02b605281310029010e00a85ef0bea010c7d580ea80f7005430c81370209010e0568619002a185c2f785f5001a062403d80b51ad2010c3888464816b18640c48d8f196e0dd4072407b8c3200340c480a5002a1aac09886170c2a18646cd807b18dd02b632d865509ed0296052801502520d42052c0150c320d4406e9278802b03ac2098014809b00fc32a85d8802b013400a80a5001a02b41b78381082a35d2026c0a5001a02b402680ea802b029400a800d015a0dbc05a404d870a013205ac2cb0c321854438845f18d204ac69d40ad814a03ac07682cb17de04ac60140a5982a005422f8d79001a0dc46cd40158bde17d423280eb082a0444084800d002a02ec05a40158236042408880eb007e196c30b865d0c320f041858015078a439c056810f014a033462283610492107c65a411b82120034088803f1a520e14697410f83ea07bc66f4109882603aa076c03f17fe197430a861905962fbc06e916118ba2fac1238bf7043a106c0b18419001903ae01f882481d3066457440cd801a18640c48b98809b196c32e8655001a02ec066804d0596051a066c6170c320e1c38840bb870a0dec6b640b586f235a201fc0bb007e1f0c30a82c10c2e07046638331016a466416f8d34817717bc2fb86150176098c13092008177) (ReplayFast.packedGroup 6 0x16ec353855105fe087c024895e805b01c4041802d009e036c3c786e9006a06ac14f80ef053217ac00f84b9066e031c02884e101170e9c0124035806a00b203fc551035600d2016c07f00e2022c00f8bf50f321b6c016408380fe01c43a9808b01061acc0d58346810718ec3c786e901061542045c071003e1b6c4c9407f803e11cc0068753003e11a403884d90c66264c03f800b078605cc172870d05f6007203fc01f08e6003404191a480e301fc3a9804f01b61e64353807112d101fe4b4801f12de11a45fa87990d4e01c68f0896a80a712ec01fc3db0049007e01f801f01b61e3c374805300e20344060806701e61544080816880e3006c01f4053807e007c06d878f0dd2006c020c1a101a100fe007801f01b61e644d4834b1331009e026804e803f026400f80218a1622d4027401f801e26a401f89868027071c597852b1659003e038801f0092009c010807101b61e3c7d280410c96007c029800b224e1d8468e8317001e003468f81b706321ba41098059107a03c40094027804201c406d878f00a6002c3b08d1d062e003c0068d1f004e1ba484180ef09c201562b1801c80830154010c02100a601c406d878f0f32007c024873d0081015603880db03b21e3a020cb2f005b0d2c00e402780aa01c406d878f00a6009c374802d0aa206cc010817101ad00b6029807101b61e3c37480270aa206cc02a864c804f007c038804900e2036c3c78739001e003401286c700422cbc2d792cb01c1008600f8033003e191405e809d0c8a02f400f851b005a009403f823304560d0c02080710a36014c016801f01b61e3c00581ab2572003c37485510196009c006831b0e8a18cc04586f11d5201141cd80208117003c00680710016014c0c580db0f1e4ae418b808a80ff003c006801f00e2146c029802d01b61e3c00581ab25720c5c37485510c8a02f4065818b004e391c1ad807f013e04fc045c2ed015901fe723802706b6166403f8475048611ac045825880ff00341d9828108120652016c01f00e20124016405580fe007a016c01f0a3600b41418055096e067420a86750402126412c4055801e003413a807101b61e64353878f0e72007c04e80250d8e0152016c01f0482211c0bb800f001a0624319807101b61e3c39c800b004a1b1c0168e8300e2036c3c78739001e003401286c700a606cc36480b081af1cf44e1400f801e146c0754021805a0a642f58d12801f1d4c007802100a601c431980d70cde037c05882dd0fc5037e07d802c81af014c03880db0f1e15b40d980db0f1e1ba4841805900ce0aac92e80fd00390086072800f8ea6014c03880db0f1e1d84005801f0c66035c01082c901be347442383171e7603dc00780bc81bf1ba484f856d210606cc4ce40d78ea618cc02c807100160b242ca8187020a16bc84f8e248077036c3cc86a7215a43dc01d409d896606a40bb405381be007c06b817701f2037c03880db003e009402281030b2201c406d80f9004a007c06f804502060d74068805301b61e64353878d1dc2186c05892a1097e043c08487cd08d20272087c2e305d2296a084c159212a015617f801c80a7014c02a85551029040e06887970d0a18cc773884c81f3037c072c645065a007a06fc0e500e2036c3c787610ba216bc0058d1d062e037c0cd834e81bf036c3c880df0049039607c80710ba216bc00f80c901c903e6019801e81ef141411d884681cb036c3c7860d0092057a06fc60d0ed2034206bc01f0a3603da058c0db0f1a3b8400585ed1ef23f2c2db80e48053125c012401f80e2036c3cc86a701621364081801f017601c406d878f0dd2007c2a889570fba01c200fc07101b61e6435380b109b2040c4ef8a0105f60bfc12784ab0fde035c3cb8685001618cc1718753001a045423983010062007c014814281af01c406d878f0e721ba405884d90206002c30680590b7616bc06f80d701f2277a06bc0710162136408180db0f1e183402c85bb0b5e037c3cc86a701ae02ee8f089e08027004c3c140b180e2036c3cc80b105ae12dc08485af0b66146c05d84d10696282a084c2d700e2036c3c780c90c1a49bc01240b18a3601c405880da81fb036c3cc86a70f1e1af40058d2b08160bfa06bc0d700e103e629384ad096103de0198cf881db0344016810d1e6503ae08a807100862b3c04c806b130e03ac2c88b0081d7131c2b18abe81cb130401240df803a002c4f281ad0301037608c884f01a1036606c8b7e819f033c11190d081b32d24556916b01f60af45de40cf8c9608840b086bf0cfe3d24387829f02ae0bfa048c1ab0121006600c833b011a165a066c0db009d005600a81928193005426240bf802a1ada05ec01504c902ee00a825a816b005438240b3802a182a058c78f0dd2039a057c5d1155a474487e859a815700543028428813b00748f08a5e80e712cc012404f8132011e006806b003602740c4863307d60b040278073008d02961f58098813b053c035c07100cb01940218ace80cb010c0358065001a27ec00a8a5301322afc3b1847315f212d43bf825a80d701940068043157e158c1a280a315f10196006804314a60b6c574405d815e069a027cef30356003402785770af625e44d69233133d013e77981ab001a08540058583131235c44bb40478a1622d4006876b1de61914241839d077e0ed460c82310b9e)))) (q (q (ReplayFast.packedGroup 6 0x194031866d097e02f406840638c96178c331806280cb0b743258f191926178c05a81230925018e247874b0d061a943db898e804312ec010405b8a5e032202cc0590916129c012405980b6022c02c833700c600ec216887301de192c2ae80a509ea02d41cd90850ee63d2484180aa80b7032402c808b0c96029405680ab0ea600342c081b30e320c342da803a80870bf401dc03b00d6028c037804900c900ee021806b00e212e42e8803b00b6029c89180ce80771744038801b019206d4919803a80df01c40c280b7011901ae01d806b00e2478438586e900dd02de03881850976327401d813d016d001e0038f668197001c06e40c9800e0362057c007015d01e60038078811f001c0474077800e01da000c0070001001600380048113001c04440c7800e13fa05dc00707bd02d600382148167001c36240b1800e1b8a056c0070a4102ae00390fc814f001c2f340a5800e251a050c00702a1027e0038dbc8137001c3ad4099800e474a046c0071f81022e0039114810b001c40f4083800e2c5a040c00714f501fe0038a6a80f7001c54a4071800e2e0a035c007178101960038b0680b7001c5ee4057800e2bba02ac00713a9013e0038a2c808f001c51e4045800e286a021c007148901060038afe8077001c5a74037800e283201ac007158900c60038b30805b001c4ff4027800e267a00fc00713d9005e00389648023001c4bc400f800e26b2005c007131900264e280078012001c0fd8009000e1dac779800b2206142c7ce92c50c8a069402740078022001c00f800f002e009c0218b010af20b0a013c00f002e01943a9804301d1005e004800b008a00cc67c800f022a349c06d87970d0a1e3c39c8045006619140078177017a0094361880b013d004600580090022005c00788130c8a01140198177151e02f401a8024804312fc01f40178012002c0088ef30ed6440c2858f9d258a19140d24011800e007c00780111552294c3458a6480230084004400b801e004400580170086294a00bc00b0022003c4f5801f01b61e3c3cc86e90d4e2994905807080170024008801701aa011c962818f0652142c2e291c50036002c848809b0a1619142c78631004a02cc21083a6802f002c008801b21221e34770809b001247741d88025254216dc13f400b8022001c00f800f001615e40138aa88023007c00b81c1002200b40d78031001e18cc0828d27053e38c435182c50f32036a018c01701d500b60088017000e007c0078a3f144e15e4050847101d6237a008c017001e1d4c03580cd0f1e1ba40168a09210615440798115002100b600b81c10ea601ac3198007097a007c0d791ff1d01005e00f8017035e0024285801b004e036c3c786e90532060c2f5858f0115005e00d802d0012142c45a8027002e301c7c4807a802f001c84887990d4e1e5c34280090b16007c007863300b210749398a2914221fd4015861d1efa0bec7d8859509ce0b8413c80570b4d001e052800700620a4c0048015845a391c2df867523ee41fa003c01701b61e3c37486fd0062002472381f70b7e016c012803b006e0a541498ea9010a001c28892d5050e18243c68ee1001e00545f38041053629d453284bf1ae5010600780ef04aa044c693403781a2404c033401580620a5400482931d52021401d808d0b7e0a1c06d87990d4e1e3c37480170c8a00dc0198014806f196401b82468077138c0044037801e06ac14c87a314e900c600480310a2202d401286450d1a18bc059842101b61e34770878f0e8a1ba419e80408063002411680090a22005c322868d016a18bc0598421006e00ec02a85110c5e1914059845d006101560048051896e16fc33a8415101e41fa01dc0db0f1e1ba431980ec806f00242888025074e036a018c5110b96075c2b74017801214446c38e47014e4324009cd171d52361c72385bf0101002601d809901b61e6435380830012004c0188801002d00c601d80990106036c3cc86a70012004c8f08805002f045c04b40138ba216c405d89de801300ec0ba803700a2019c01d8083003e00c400191030132036c3cc86a70f2a19ec00486330db6007442082fb012e0b6400b8295015618c490087fd002500de04c805501b500c604c80db009a0034018803700ab1e3c374924500a900de0048179140a16c45974031801a026406d87970d6a1e3c3748633018e01fc0778067006e04540184035806a034204fc84d0055020e04c87590076014404c80db0f1e1ba402c80c701de12ac0604051803600ee04f80830012165425c8051015a448c01d82f3001242443c786e9053e095c08640ad804a1d4c006800921221e5c342871280a300ec004809f0b2a020c179800f0ece014204fc4ab094e009400490910f1e1ba401d848b01cd020e004809f003e00ec04184ad0b29020e00480832121027e01d8441001e167c2d881348107003c51380f5003901be92285d0807702640198083001242443c786e900de003404f80490075027e0078a6505b60124595406f8192009430d800f0ea600ec595863901d6038a01dc4150cea003c01d806f248a29d2041c099010600243198115059239ca041c0eb030d01c60078a1723aa29d2028cb470b62282201ac46904162fd2016c00b004d007e00f800f00e200b447c801f005a003c2558071133218344d48043130e036c3c787990dd2) (ReplayFast.packedGroup 5 0x16c40278037018e107402587b10052334405a40298b7214f403790e3192612ec05d8d150051003e026805f0036003c0188067013a00dc25f808b06d2202c2d8839b0e6e00ec7548c191dc230c405a400f809a017c00d802b0b62003c01d402b809e011c20e853e801f006c061802b00f605140078fad0dce07dc0a48668804702740838076804300dc02280c722d50036285800c801f154404e829e801b01bc011400b800e0302002c62902ea03243a9800b012e003420087e70009002e314800b00420034049400b8c52003c02c8033001606ac0ba80c90ea600342158d851b2a0c9c07f903f0076191467c8459017e0b040cb846b0c5a1c9404f82ef007202d2010c0a3001f05d40e0800b8856002c18b91188017002c6c280ef0c5205d4064800d004216cc007802c801718a400581750192016401982451b0a365422c83170085003e2d9805f1fb60112005c629001a0b1c00781871cc218a40ba800d00160002007c629001a0b1c3a9806d0129002e03e80630016446c007404380860914102844d04d10086314805902ea03240598f2c801b05d425c87c5001a1df41fd81b8801b04543e281b9012a1d4c0b2800100b2012406480ef0856016c878852f00421ac43aa80d11c320034092405b80b203bc00f803724863394050805d01120214085807100c9008602c80c90b664084052805b21e231543aa884d09760084014839b015d029606485b301a2019c0da828b061a31ec25e84e30075027607d8030811b01c403f87d28113021404e407b80f6013c0d7800880fb03240d98062800b032401d85af0c1e02c4002406d8a9a000403682f71b8e3b0c739811f09d613c471d81b907b901b675f806d1b8e0234761406d80fa01b2011c08500e611fc044802900464a0204ec06f005100960398085004901ae960870b00d500361bb800c812f1604006408f88de0032046c3810019022e233800c804b126c0124089893a0092042c3b1004901fe269802480e31354012406f8866009200cc1bd003100be314802e80cb334c26b406380fe0164040805f00c64084062406380b2017c0ba80811f0a031403f405f80ca0204031801f0b66032400d81fb01a2008402f8f7d0d0a1c3c035d0af0021018e032806b0296018a035c065013a018a032c085007616c42d7801f0192000c0178063012e023c21d82950ffa02d2031c025011201fc040806306961d2a031c07f0efe018c01d85b10b5e007c0648003017a05d4068815300f5018e03f808105ba1dfc03181f71c8e02d431080650b6e0a3a032d261093e03241cd85b310a6326400f807b01460342031c64500fe0b7416986a50f72)) (q (ReplayFast.packedGroup 4 0x1ba4353908323c2026a009c13d09760514012400b8c42003c02f828b0002000c06485af00760b4437f86a51e921ee400580b900a619b2000c00f001a000c06485af007616cc0ce84150026013c133826f010a005404787ad000205fc86a40158846032403485af0076192c00a80b50a02188400c85aa802b005410380508027000c06485af068200ea007c003019216bc01d8645001e02f40198003019216cc01b400f800603242d98037001a000c064864b010600c403380690116017c04e82b10a9e00cc048400d800603242d7803b0c8a004c01980bd001a0bbc04f8591016a188420980d3001e01cc01f807105ce005c03f8be70b86080c139400f816a003c0418027006a01d402f400f816a003c00cc28b00bd003e00180c90a0216bc01d8019001e01040548056803301540548008802f021401f883b0119004e0068003019216bc01d8591016a188428085b3006e02ec0168017001f0a4432481c90d2e0a9c37a84bb090e00fa006c003019216cc006802100bd003600180c90b5e00ec3228033017a003a001c01b001a000c0fd8079022a00ba001c00d2206118c0198019000600a401d92c50a16004c3b58ef3033e02d422881a5013e0bbc1608038805300342c5802f0036003e08a8078801b017c00d864b009a003c039800d0076) (q (ReplayFast.packedGroup 3 0x3e14000805900060024003800b0042008c067400b80d6007a004c0090006016418b8f850002006c06480690832002c00f8011031a17c404386a10451002e00d80b300b203ec000867c800f034402c8001000e33940334009800601647c2804f000216ec38590af0011000e7c2806300b200042d685f11e92000c04e829f006604ca001c06300b200f4000c00f00be0a2c0008003019216bc01d864b001a002c05a8e471d5207dc1cd808501960b3c25f87010d4a1a0c3dc902309190036007800d00be0a2c00080030192192c04c82dd00d2450404d86d28017188402f800f000603242d7803b0016004c33687b10f72) (ReplayFast.packedGroup 1 0x3148005000e3e14000800300620164062400380c6000c00080608007000c003c081003a3e1400080590be21a8c92280828007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34799 : (runProg 6 (evenMask 217) (s34799,get4 s34799 0) p34799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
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
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h75 h78 h84 h90 h93 h96 h102 h107 h108 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34799 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4260 u90 90) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1049,(R (R Z5222 u93 93) u96 96),Z1049,Z1049⟩,⟨(R (R Z2053 u38 38) u56 56),Z5988,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2959 121),(R (R Z6936 u16 16) u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4568,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1212 120),(R Z5356 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2299,Z6248,Z2299,Z2299⟩,⟨Z3325,(R (R Z7529 u28 28) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z481,Z4805,Z481,Z481⟩,⟨Z1659,Z5494,Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z6444 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3595⟩,⟨⟨Z802,(R Z5092 u84 84),Z802,Z802⟩,⟨Z1836,(R Z5645 u96 96),Z1836,Z1836⟩,⟨Z2682,Z6650,Z2682,Z2682⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4313 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1092,Z5254,Z1092,Z1092⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7064 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4659,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R Z5397 u90 90),Z1341,Z1341⟩,⟨Z2348,(R Z6304 u16 16),Z2348,Z2348⟩,⟨Z3380,(R Z7656 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z569 u11 11) u16 16) u28 28),(R Z4831 u96 96),(R (R (R Z569 u11 11) u16 16) u28 28),(R (R (R Z569 u11 11) u16 16) u28 28)⟩,⟨(R Z1738 u38 38),(R Z5527 u93 93),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2572,Z6504,Z2572,Z2572⟩,Z3649⟩,⟨⟨(R u65 Z851 65),(R (R Z5115 u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1893 u38 38),Z5693,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2758,(R Z6704 u116 116),Z2758,Z2758⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4384 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1125 u118 118),Z5301,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2147,Z6082,Z2147,Z2147⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7154 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4755 u84 84) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5426 u93 93),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2405,Z6352,Z2405,Z2405⟩,⟨Z3456,(R (R Z7763 u28 28) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z603 14),Z4881,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1765,(R Z5568 u93 93),Z1765,Z1765⟩,⟨Z2619,(R Z6550 u28 28),Z2619,Z2619⟩,Z3729⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5152 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1963 102),Z5784,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u120 Z2854 120),(R Z6841 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨Z163,(R Z4440 u96 96),Z163,Z163⟩,⟨(R u71 Z1161 71),(R (R Z5332 u90 90) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R u75 Z2234 75) 107),(R Z6130 u28 28),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7401 u16 16) u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4782,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u63 Z1562 63),Z5450,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6396 u116 116),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3546⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z5068 u84 84),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1820,(R Z5610 u96 96),Z1820,Z1820⟩,⟨Z2658,Z6604,Z2658,Z2658⟩,Z3776⟩,⟨⟨(R Z969 u67 67),(R (R Z5195 u90 90) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1997 7),Z5858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z6887,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4275 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1070 u93 93),(R Z5229 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u120 (R u102 Z2059 102) 120),Z5998,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u121 Z2963 121),(R Z6943 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4583,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u57 Z1239 57),(R Z5361 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z6260,Z2310,Z2310⟩,⟨Z3337,(R Z7586 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4813 u93 93) u96 96),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u1 Z1674 1),(R (R Z5509 u93 93) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),(R Z6456 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3614⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5097 u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1848,Z5666,Z1848,Z1848⟩,⟨(R Z2692 u56 56),Z6664,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3840⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4324,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1102 u30 30),Z5272,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2102 57),(R Z6044 u16 16),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7076 u16 16),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4675,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5403 u90 90),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u62 Z2360 62),(R Z6316 u16 16),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,(R Z7734 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u75 Z574 75),Z4839,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u102 Z1744 102),(R Z5544 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2581,(R Z6518 u108 108),Z2581,Z2581⟩,Z3665⟩,⟨⟨Z859,(R (R Z5121 u84 84) u96 96),Z859,Z859⟩,⟨(R u102 Z1898 102),Z5761,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2769 u118 118),Z6713,(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4399 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R (R Z5314 u90 90) u96 96),Z1129,Z1129⟩,⟨Z2159,Z6092,Z2159,Z2159⟩,⟨(R u62 Z3188 62),(R Z7298 u16 16),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4761 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5433 u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u63 Z2417 63),Z6366,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3500,(R Z7783 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z625,Z4889,Z625,Z625⟩,⟨(R Z1790 u43 43),(R Z5575 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2626,(R (R Z6562 u28 28) u116 116),Z2626,Z2626⟩,Z3739⟩,⟨⟨Z926,(R Z5167 u84 84),Z926,Z926⟩,⟨(R (R u102 Z1975 102) u118 118),Z5821,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2863,(R Z6847 u28 28),Z2863,Z2863⟩,Z4044⟩⟩,⟨⟨⟨Z185,(R Z4452 u96 96),Z185,Z185⟩,⟨(R u71 Z1169 71),(R (R Z5336 u90 90) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z6142,Z2254,Z2254⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7440 u16 16) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4787 u90 90),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u63 Z1569 63),Z5467,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2484,Z6408,Z2484,Z2484⟩,Z3564⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,(R Z5615 u96 96),Z1824,Z1824⟩,⟨(R Z2662 u116 116),(R Z6614 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3784⟩,⟨⟨Z976,(R Z5201 u90 90),Z976,Z976⟩,⟨(R u71 Z2013 71),Z5950,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),(R Z6891 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4291 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1075 u93 93),(R Z5237 u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z2067 102),Z6010,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6994 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4631,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R Z5377 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2319 u61 61),Z6276,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3352,(R Z7591 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u75 Z525 75),(R Z4819 u93 93),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u65 Z1695 65),(R (R Z5515 u93 93) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z6472,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3619⟩,⟨⟨(R u1 Z814 1),(R (R Z5103 u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1866 u108 108),Z5680,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2729,Z6680,Z2729,Z2729⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4355,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,Z5286,Z1107,Z1107⟩,⟨(R u121 Z2119 121),Z6056,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7085 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4687,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u75 Z1373 75),(R Z5410 u90 90),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u126 Z2380 126),(R Z6330 u16 16),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3433,(R Z7740 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u75 Z580 75),Z4845,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R u102 Z1751 102),(R Z5549 u93 93),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2586,(R Z6528 u116 116),Z2586,Z2586⟩,Z3691⟩,⟨⟨Z877,(R Z5131 u84 84),Z877,Z877⟩,⟨(R u102 Z1905 102),Z5768,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u62 Z2781 62),Z6770,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4407 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5320 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u108 108),Z6100,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3198 126),(R Z7322 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4766 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5438 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2434 107),Z6376,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,(R Z7801 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5057 u84 84) u90 90),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u107 Z1796 107),(R Z5588 u96 96),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2633,Z6576,Z2633,Z2633⟩,Z3755⟩,⟨⟨Z942,(R Z5173 u84 84),Z942,Z942⟩,⟨(R u7 Z1984 7),Z5830,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2913 120),(R Z6859 u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4492,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z5344 u90 90) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,Z6158,Z2258,Z2258⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R (R Z7449 u16 16) u28 28) u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4793 u90 90),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5481,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2500,Z6420,Z2500,Z2500⟩,Z3570⟩,⟨⟨(R u71 Z740 71),(R (R Z5080 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1828,(R Z5628 u96 96),Z1828,Z1828⟩,⟨Z2668,Z6628,Z2668,Z2668⟩,Z3803⟩,⟨⟨Z983,(R Z5209 u96 96),Z983,Z983⟩,⟨(R u71 Z2021 71),Z5968,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2950 121),Z6895,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4300 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1080,(R Z5243 u96 96),Z1080,Z1080⟩,⟨(R u120 Z2073 120),Z6020,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7003,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4644,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2344,Z6292,Z2344,Z2344⟩,⟨Z3359,(R (R Z7595 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z4824 u93 93),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1715,(R Z5522 u93 93),Z1715,Z1715⟩,⟨(R u121 Z2551 121),(R Z6488 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩,⟨⟨(R u65 Z843 65),(R (R Z5109 u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5687,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2741 u61 61),(R Z6692 u108 108),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4372 u93 93) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z5292,Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z6068,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7133 u28 28) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4716,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u75 Z1384 75),(R Z5421 u93 93),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6340 u16 16),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3446,(R Z7753 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z589,Z4862,Z589,Z589⟩,⟨(R u102 Z1756 102),(R Z5562 u93 93),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2611 u118 118),(R Z6538 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3708⟩,⟨⟨Z887,(R Z5136 u84 84),Z887,Z887⟩,⟨(R u102 Z1954 102),Z5774,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2836 63),(R Z6808 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3886⟩⟩,⟨⟨⟨Z158,(R Z4423 u96 96),Z158,Z158⟩,⟨(R u7 Z1146 7),(R Z5325 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2188 u108 108),(R Z6112 u16 16),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3203 126),(R (R Z7360 u28 28) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4772,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1553,Z5446,Z1553,Z1553⟩,⟨Z2454,(R Z6386 u108 108),Z2454,Z2454⟩,Z3525⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z5063 u84 84),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u107 Z1808 107),(R Z5593 u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2652,Z6592,Z2652,Z2652⟩,Z3762⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5181 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6867 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R Z4141 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4508,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1199,(R (R Z5348 u90 90) u96 96),Z1199,Z1199⟩,⟨Z2262,Z6168,Z2262,Z2262⟩,⟨Z3318,(R (R Z7470 u16 16) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u14 Z458 14),(R Z4799 u93 93),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5488,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2504,Z6432,Z2504,Z2504⟩,Z3579⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5086 u84 84) u90 90),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1832,(R Z5636 u96 96),Z1832,Z1832⟩,⟨Z2675,(R Z6638 u108 108),Z2675,Z2675⟩,Z3810⟩,⟨⟨Z1032,Z5215,Z1032,Z1032⟩,⟨Z2030,Z5976,Z2030,Z2030⟩,⟨(R u121 Z2954 121),(R Z6899 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4263 u90 90) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1053,(R Z5223 u93 93),Z1053,Z1053⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5990 u28 28),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2960 121),(R Z6937 u16 16),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4571,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5357 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2304,Z6252,Z2304,Z2304⟩,⟨Z3326,(R (R Z7562 u108 108) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4806,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u1 Z1663 1),Z5495,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6446,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3596⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5094 u84 84),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1837,(R Z5648 u96 96),Z1837,Z1837⟩,⟨Z2686,Z6652,Z2686,Z2686⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4315 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5256,Z1095,Z1095⟩,⟨(R u57 Z2089 57),Z6032,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7070 u16 16),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4660,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1352,(R Z5398 u90 90),Z1352,Z1352⟩,⟨(R u62 Z2351 62),(R Z6308 u16 16),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,(R Z7688 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z571 u11 11) u16 16) u28 28),(R Z4832 u96 96),(R (R (R Z571 u11 11) u16 16) u28 28),(R (R (R Z571 u11 11) u16 16) u28 28)⟩,⟨(R u102 Z1739 102),(R Z5528 u93 93),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2573,Z6508,Z2573,Z2573⟩,Z3651⟩,⟨⟨(R u65 Z853 65),(R (R Z5117 u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1894 u38 38),Z5696,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2761,Z6708,Z2761,Z2761⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4391 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1126 u118 118),Z5305,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2149,Z6084,Z2149,Z2149⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7163 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4756 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5427 u93 93),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u63 Z2409 63),Z6356,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3458,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z606 14),Z4883,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R Z1787 u43 43),(R Z5570 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2620,(R Z6552 u28 28),Z2620,Z2620⟩,Z3733⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5153 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5817,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u120 Z2855 120),(R Z6843 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4012⟩⟩,⟨⟨⟨Z164,(R Z4443 u96 96),Z164,Z164⟩,⟨(R u71 Z1163 71),(R (R Z5333 u90 90) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6134,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨(R u63 Z3228 63),(R (R Z7407 u16 16) u108 108),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4784 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1563 63),Z5452,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6398,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3547⟩,⟨⟨Z705,(R Z5069 u84 84),Z705,Z705⟩,⟨Z1821,(R Z5611 u96 96),Z1821,Z1821⟩,⟨Z2659,Z6608,Z2659,Z2659⟩,Z3778⟩,⟨⟨Z971,(R Z5196 u90 90),Z971,Z971⟩,⟨(R u71 Z2007 71),Z5890,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),Z6888,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4276 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1072,(R Z5231 u93 93),Z1072,Z1072⟩,⟨Z2061,Z6002,Z2061,Z2061⟩,⟨(R u121 Z2964 121),(R Z6961 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u102 Z289 102),Z4584,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u57 Z1242 57),(R Z5374 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,Z6264,Z2313,Z2313⟩,⟨Z3339,(R Z7588 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4814 u93 93),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1689 65),(R (R Z5511 u93 93) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),Z6460,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3615⟩,⟨⟨(R Z809 u96 96),(R Z5098 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1851,Z5667,Z1851,Z1851⟩,⟨Z2719,(R Z6668 u116 116),Z2719,Z2719⟩,Z3854⟩⟩,⟨⟨⟨Z35,Z4340,Z35,Z35⟩,⟨Z1103,Z5273,Z1103,Z1103⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6046,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3048 121),(R (R Z7078 u16 16) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4676,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1367 u11 11),(R Z5404 u90 90),(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6320 u16 16),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3388,(R Z7736 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u75 Z575 75),Z4842,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1746,(R Z5545 u93 93),Z1746,Z1746⟩,⟨Z2582,(R Z6520 u108 108),Z2582,Z2582⟩,Z3668⟩,⟨⟨Z864,(R (R Z5122 u84 84) u96 96),Z864,Z864⟩,⟨(R u102 Z1899 102),Z5762,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2770 u118 118),(R Z6721 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4400 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5315 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2161,(R Z6094 u116 116),Z2161,Z2161⟩,⟨(R u62 Z3191 62),(R Z7301 u16 16),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4762 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1459,(R Z5435 u96 96),Z1459,Z1459⟩,⟨(R Z2423 u43 43),Z6368,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3501,(R Z7791 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z638,Z4892,Z638,Z638⟩,⟨(R Z1791 u43 43),(R Z5577 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2629,(R (R Z6564 u28 28) u116 116),Z2629,Z2629⟩,Z3741⟩,⟨⟨Z938,(R Z5168 u84 84),Z938,Z938⟩,⟨(R (R u102 Z1976 102) u118 118),Z5824,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2864,(R Z6852 u108 108),Z2864,Z2864⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4461 u96 96),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5338 u90 90) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2255,Z6150,Z2255,Z2255⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7444 u16 16) u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4789 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1574,Z5468,Z1574,Z1574⟩,⟨Z2489,(R Z6410 u28 28),Z2489,Z2489⟩,Z3566⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,(R Z5625 u96 96),Z1825,Z1825⟩,⟨(R Z2663 u116 116),Z6620,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3787⟩,⟨⟨Z977,(R Z5202 u90 90),Z977,Z977⟩,⟨(R u71 Z2016 71),Z5954,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z6892,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4292 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R Z5239 u96 96),Z1076,Z1076⟩,⟨(R u120 (R u102 Z2068 102) 120),Z6012,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4632,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),(R Z5378 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2320 u61 61),(R Z6280 u108 108),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3353,(R Z7592 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z4820 u93 93),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u65 Z1698 65),(R (R Z5516 u93 93) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6476,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3620⟩,⟨⟨(R u1 Z817 1),(R (R Z5105 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1867 u116 116),Z5681,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2735,(R Z6682 u116 116),Z2735,Z2735⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4356,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5287,Z1108,Z1108⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6060,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3071,(R Z7097 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z334,Z4695,Z334,Z334⟩,⟨(R u75 Z1375 75),(R Z5413 u90 90),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6332 u16 16),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3434,(R (R Z7746 u28 28) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z583,Z4847,Z583,Z583⟩,⟨Z1752,(R Z5559 u93 93),Z1752,Z1752⟩,⟨Z2596,Z6532,Z2596,Z2596⟩,Z3694⟩,⟨⟨Z879,(R Z5132 u84 84),Z879,Z879⟩,⟨Z1923,Z5769,Z1923,Z1923⟩,⟨(R u62 Z2790 62),(R (R Z6783 u16 16) u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4408 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5321 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u108 108),Z6106,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3199 126),Z7334,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4768 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5439 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2438 107),Z6380,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3519,(R Z7808 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z651 u93 93),(R Z5058 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1797,(R Z5590 u96 96),Z1797,Z1797⟩,⟨Z2635,Z6580,Z2635,Z2635⟩,Z3756⟩,⟨⟨Z943,(R Z5174 u84 84),Z943,Z943⟩,⟨(R u7 Z1986 7),Z5833,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2914 120),(R Z6861 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4495,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1177,(R (R Z5345 u90 90) u96 96),Z1177,Z1177⟩,⟨Z2259,(R Z6162 u116 116),Z2259,Z2259⟩,⟨(R u126 Z3302 126),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4794 u90 90),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5482,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R Z2501 u108 108),Z6422,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3572⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5081 u84 84) u90 90),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1829,(R Z5630 u96 96),Z1829,Z1829⟩,⟨Z2669,Z6632,Z2669,Z2669⟩,Z3805⟩,⟨⟨Z986,Z5210,Z986,Z986⟩,⟨(R u71 Z2022 71),(R Z5970 u16 16),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6896,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4305 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5245 u96 96),Z1082,Z1082⟩,⟨Z2074,(R Z6022 u116 116),Z2074,Z2074⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7005 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4652,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5392 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2345,(R Z6294 u16 16),Z2345,Z2345⟩,⟨Z3372,(R Z7596 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z4826 u96 96),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1726,(R Z5524 u93 93),Z1726,Z1726⟩,⟨Z2560,Z6492,Z2560,Z2560⟩,Z3644⟩,⟨⟨(R u65 Z845 65),(R (R Z5110 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5688,Z1871,Z1871⟩,⟨(R Z2744 u61 61),(R (R Z6694 u108 108) u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4376 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1116,Z5294,Z1116,Z1116⟩,⟨(R u121 Z2128 121),Z6070,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7135 u28 28) u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4751 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,(R Z5423 u93 93),Z1389,Z1389⟩,⟨Z2401,(R (R Z6342 u16 16) u116 116),Z2401,Z2401⟩,⟨Z3451,(R (R Z7755 u28 28) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z598 u108 108),Z4863,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u102 Z1757 102),(R Z5564 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6542 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3710⟩,⟨⟨Z897,(R Z5149 u84 84),Z897,Z897⟩,⟨(R u102 Z1957 102),Z5775,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2839 63),(R Z6819 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z3918 u93 93)⟩⟩,⟨⟨⟨Z160,(R Z4424 u96 96),Z160,Z160⟩,⟨(R u7 Z1148 7),(R (R (R Z5327 u90 90) u93 93) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6114,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 Z3205 126),Z7362,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4774,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1554,Z5447,Z1554,Z1554⟩,⟨Z2455,Z6390,Z2455,Z2455⟩,Z3528⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5065 u84 84),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R Z1814 u67 67),(R Z5594 u96 96),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2655,(R Z6596 u116 116),Z2655,Z2655⟩,Z3763⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5185 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),Z5845,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6874 u108 108),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,(R Z4143 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4557,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R (R Z5350 u90 90) u96 96),Z1203,Z1203⟩,⟨(R Z2264 u43 43),(R Z6236 u16 16),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3319,(R (R Z7475 u16 16) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z459 14),(R Z4800 u96 96),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5489,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u108 108),(R Z6436 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3589⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5088 u84 84) u93 93),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1833,(R Z5638 u96 96),Z1833,Z1833⟩,⟨Z2676,Z6644,Z2676,Z2676⟩,Z3823⟩,⟨⟨Z1044,Z5216,Z1044,Z1044⟩,⟨Z2035,Z5980,Z2035,Z2035⟩,⟨(R u121 Z2955 121),Z6900,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4264 u90 90) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1056,(R Z5225 u93 93),Z1056,Z1056⟩,⟨(R Z2055 u56 56),(R Z5992 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),(R Z6940 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4572,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5358 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2306,(R Z6254 u28 28),Z2306,Z2306⟩,⟨Z3328,(R Z7568 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4807,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u1 Z1666 1),Z5501,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),Z6448,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3610⟩,⟨⟨(R Z806 u78 78),(R Z5095 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1838,Z5664,Z1838,Z1838⟩,⟨(R Z2689 u56 56),Z6656,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4316 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1098 u30 30),Z5270,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2093 57),Z6040,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),(R (R Z7072 u16 16) u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4667,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1359,(R Z5399 u90 90),Z1359,Z1359⟩,⟨(R u62 Z2354 62),(R (R Z6310 u16 16) u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3384,(R (R Z7693 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4834 u96 96),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1741,(R Z5530 u93 93),Z1741,Z1741⟩,⟨Z2576,Z6512,Z2576,Z2576⟩,Z3661⟩,⟨⟨(R u65 Z854 65),(R (R Z5119 u84 84) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1895 u38 38),Z5700,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2766 u118 118),(R Z6710 u116 116),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4392 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u118 118),Z5308,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2151,(R Z6086 u108 108),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7295 u16 16),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4758 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5429 u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u63 Z2411 63),Z6360,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3491,(R (R Z7766 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u14 Z609 14),Z4884,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1788,(R Z5572 u93 93),Z1788,Z1788⟩,⟨Z2622,(R (R Z6554 u28 28) u108 108),Z2622,Z2622⟩,Z3735⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5155 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5818,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u120 Z2857 120),(R (R Z6844 u28 28) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4031⟩⟩,⟨⟨⟨Z165,(R Z4447 u96 96),Z165,Z165⟩,⟨(R u71 Z1165 71),(R (R Z5334 u90 90) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6136,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u63 Z3230 63),(R (R Z7413 u16 16) u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z4785 u90 90) u93 93),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u63 Z1566 63),Z5465,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6400,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3550⟩,⟨⟨(R u7 Z719 7),(R Z5071 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R Z5612 u96 96),Z1822,Z1822⟩,⟨(R Z2660 u116 116),Z6610,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3780⟩,⟨⟨Z973,(R Z5198 u90 90),Z973,Z973⟩,⟨(R u71 Z2010 71),Z5930,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),Z6889,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4284 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1073 u93 93),(R Z5233 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u120 Z2062 120),Z6004,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u102 Z292 102),Z4624,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u57 Z1244 57),(R Z5375 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2316 u61 61),Z6268,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3341,(R Z7589 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u75 Z522 75),(R Z4816 u93 93),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u65 Z1692 65),(R (R Z5513 u93 93) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6464,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3616⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5100 u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1857,Z5668,Z1857,Z1857⟩,⟨Z2722,Z6672,Z2722,Z2722⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4348,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1104,Z5275,Z1104,Z1104⟩,⟨(R u121 Z2115 121),Z6048,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7079 u16 16),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4679,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u75 Z1370 75),(R Z5406 u90 90),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6324 u16 16),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3390,(R (R Z7737 u28 28) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u75 Z577 75),Z4843,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u102 Z1749 102),(R Z5546 u93 93),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2584,Z6524,Z2584,Z2584⟩,Z3670⟩,⟨⟨Z873,(R (R Z5125 u84 84) u96 96),Z873,Z873⟩,⟨(R u102 Z1900 102),Z5764,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2771,Z6732,Z2771,Z2771⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4403 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5317 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2162,(R Z6096 u116 116),Z2162,Z2162⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z7303 u16 16) u108 108),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4763 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,(R Z5436 u96 96),Z1461,Z1461⟩,⟨(R u107 Z2428 107),Z6370,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3505,Z7798,Z3505,Z3505⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4896,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1792,(R Z5579 u93 93),Z1792,Z1792⟩,⟨Z2631,(R Z6568 u28 28),Z2631,Z2631⟩,Z3752⟩,⟨⟨Z940,(R Z5170 u84 84),Z940,Z940⟩,⟨Z1977,Z5826,Z1977,Z1977⟩,⟨(R Z2877 u127 127),Z6856,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4463 u96 96),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u71 Z1172 71),(R (R Z5340 u90 90) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z6152,Z2256,Z2256⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7445 u16 16) u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4791 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5469,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2490,(R Z6412 u28 28),Z2490,Z2490⟩,Z3568⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5076 u84 84) u90 90),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1826,(R Z5626 u96 96),Z1826,Z1826⟩,⟨(R Z2664 u116 116),(R Z6622 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3789⟩,⟨⟨Z980,(R Z5206 u90 90),Z980,Z980⟩,⟨(R u71 Z2018 71),Z5956,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6893,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4293 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R Z5240 u96 96),Z1077,Z1077⟩,⟨(R u120 (R u102 Z2070 102) 120),(R Z6014 u108 108),(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6997 u28 28) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4636,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),(R Z5380 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z6284,Z2336,Z2336⟩,⟨Z3355,(R (R Z7593 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z4821 u93 93),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1706,(R (R Z5517 u93 93) u96 96),Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R Z6480 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3632⟩,⟨⟨(R u1 Z823 1),(R (R Z5107 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5682,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2738,(R Z6684 u116 116),Z2738,Z2738⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4364,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1110,Z5288,Z1110,Z1110⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6062 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3092 u64 64),(R Z7124 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4703,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u75 Z1379 75),(R (R Z5418 u93 93) u96 96),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u126 Z2386 126),(R (R Z6334 u16 16) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,(R Z7749 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z584,Z4860,Z584,Z584⟩,⟨Z1754,(R Z5560 u93 93),Z1754,Z1754⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6534 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3696⟩,⟨⟨Z882,(R Z5133 u84 84),Z882,Z882⟩,⟨(R u102 Z1951 102),Z5770,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2795 u38 38) u56 56),(R (R Z6789 u16 16) u108 108),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4413 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5322 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2186 u108 108),Z6108,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3200 126),(R Z7353 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z387,(R Z4770 u93 93),Z387,Z387⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5441 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2440 107),Z6382,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3521,(R Z7823 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5059 u84 84) u93 93),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u107 Z1799 107),(R Z5591 u96 96),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2637,Z6584,Z2637,Z2637⟩,Z3759⟩,⟨⟨Z958,(R Z5176 u84 84),Z958,Z958⟩,⟨(R u7 Z1987 7),Z5838,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2924 120),Z6864,(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨⟨Z194,Z4496,Z194,Z194⟩,⟨Z1182,(R (R Z5346 u90 90) u96 96),Z1182,Z1182⟩,⟨Z2260,(R Z6164 u116 116),Z2260,Z2260⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7457 u16 16) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4795 u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5483,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2502 u108 108),Z6424,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3574⟩,⟨⟨(R u71 Z745 71),(R (R Z5082 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1830,(R Z5632 u96 96),Z1830,Z1830⟩,⟨Z2670,Z6634,Z2670,Z2670⟩,Z3806⟩,⟨⟨Z989,Z5212,Z989,Z989⟩,⟨(R u71 Z2023 71),(R Z5972 u16 16),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),(R Z6897 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4307 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z5248,Z1088,Z1088⟩,⟨(R u120 Z2075 120),(R Z6024 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3020 57),Z7059,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4655,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1312 u28 28),(R Z5393 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2346,(R Z6296 u16 16),Z2346,Z2346⟩,⟨Z3373,(R Z7603 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z546,(R Z4828 u96 96),Z546,Z546⟩,⟨(R Z1734 u38 38),(R Z5525 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2566,(R Z6496 u28 28),Z2566,Z2566⟩,Z3645⟩,⟨⟨(R u65 Z847 65),(R (R Z5111 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z5689,Z1885,Z1885⟩,⟨(R Z2745 u61 61),(R (R Z6696 u108 108) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4381 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,Z5296,Z1119,Z1119⟩,⟨Z2136,Z6076,Z2136,Z2136⟩,⟨(R (R Z3118 u108 108) u116 116),Z7139,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4752 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1430,(R Z5424 u93 93),Z1430,Z1430⟩,⟨Z2403,(R (R Z6344 u16 16) u116 116),Z2403,Z2403⟩,⟨Z3452,(R (R Z7757 u28 28) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z599,Z4864,Z599,Z599⟩,⟨Z1758,(R Z5566 u93 93),Z1758,Z1758⟩,⟨Z2613,(R Z6544 u28 28),Z2613,Z2613⟩,Z3713⟩,⟨⟨Z909,(R Z5150 u84 84),Z909,Z909⟩,⟨(R u102 Z1959 102),Z5777,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2848 u56 56),(R Z6829 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z3922 u96 96)⟩⟩,⟨⟨⟨Z161,(R Z4431 u96 96),Z161,Z161⟩,⟨(R u7 Z1149 7),(R (R Z5328 u90 90) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6124,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 Z3206 126),Z7364,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4777,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u63 Z1557 63),Z5448,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2459,Z6392,Z2459,Z2459⟩,Z3534⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z5066 u84 84),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1818,(R Z5596 u96 96),Z1818,Z1818⟩,⟨Z2656,Z6600,Z2656,Z2656⟩,Z3764⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5193 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1995 7),Z5848,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6885,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4560,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u56 56),(R Z5353 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2295,Z6240,Z2295,Z2295⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z464,Z4801,Z464,Z464⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5490,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2506 u108 108),Z6440,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3591⟩,⟨⟨(R u71 Z751 71),(R (R Z5089 u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1834,(R Z5639 u96 96),Z1834,Z1834⟩,⟨Z2680,(R Z6646 u116 116),Z2680,Z2680⟩,Z3824⟩,⟨⟨Z1046,Z5218,Z1046,Z1046⟩,⟨Z2048,Z5984,Z2048,Z2048⟩,⟨(R u121 Z2957 121),Z6923,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4256 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4268 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1062,(R Z5227 u93 93),Z1062,Z1062⟩,⟨(R (R Z2056 u38 38) u56 56),Z5996,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z2962 121),(R (R Z6942 u16 16) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,Z4576,Z247,Z247⟩,⟨Z1235,(R Z5359 u90 90),Z1235,Z1235⟩,⟨Z2308,(R Z6256 u28 28),Z2308,Z2308⟩,⟨Z3333,(R Z7578 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z490 u90 90),Z4809,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u1 Z1672 1),Z5504,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6452,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5096 u84 84),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1845,Z5665,Z1845,Z1845⟩,⟨(R Z2691 u56 56),(R Z6660 u108 108),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4320 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),Z5271,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2100 57),(R Z6042 u16 16),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3046 121),(R Z7073 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4668,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R Z5401 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z6312 u16 16) u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3385,(R (R Z7695 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u75 Z573 75),(R Z4836 u96 96),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u102 Z1743 102),(R Z5543 u93 93),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2579,Z6516,Z2579,Z2579⟩,Z3663⟩,⟨⟨(R u65 Z856 65),(R (R Z5120 u84 84) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5703,Z1897,Z1897⟩,⟨(R Z2767 u118 118),(R Z6712 u116 116),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4396 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1128 u118 118),(R (R Z5313 u90 90) u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2157,Z6090,Z2157,Z2157⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7297 u16 16) u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4760 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5431 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u63 Z2415 63),(R Z6362 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3498,(R (R Z7768 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z615,Z4887,Z615,Z615⟩,⟨(R Z1789 u43 43),(R Z5573 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2623,(R Z6560 u28 28),Z2623,Z2623⟩,Z3737⟩,⟨⟨Z917,(R Z5165 u84 84),Z917,Z917⟩,⟨(R (R u102 Z1974 102) u118 118),Z5819,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u120 Z2858 120),(R (R Z6846 u28 28) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4036⟩⟩,⟨⟨⟨Z166,(R Z4448 u96 96),Z166,Z166⟩,⟨(R u71 Z1167 71),(R (R Z5335 u90 90) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,Z6138,Z2253,Z2253⟩,⟨(R u63 Z3231 63),(R (R Z7430 u16 16) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z4786 u90 90) u96 96),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u63 Z1568 63),Z5466,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6404,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3563⟩,⟨⟨(R u7 Z720 7),(R (R Z5073 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,(R Z5613 u96 96),Z1823,Z1823⟩,⟨(R Z2661 u116 116),Z6612,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3783⟩,⟨⟨Z974,(R Z5200 u90 90),Z974,Z974⟩,⟨(R u71 Z2012 71),Z5942,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z6890,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4288 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1074 u93 93),(R Z5235 u96 96),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u120 Z2064 120),Z6008,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6992 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z294 u78 78),Z4628,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1245 57),(R Z5376 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2318 u61 61),Z6272,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3351,(R Z7590 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z4818 u93 93),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R u65 Z1694 65),(R (R Z5514 u93 93) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6468,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3618⟩,⟨⟨Z811,(R (R (R Z5102 u84 84) u93 93) u96 96),Z811,Z811⟩,⟨(R (R Z1865 u108 108) u116 116),Z5670,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2723,(R Z6674 u108 108),Z2723,Z2723⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4353,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5285,Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6052,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R Z7081 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4680,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,(R Z5408 u90 90),Z1372,Z1372⟩,⟨(R u126 Z2377 126),(R Z6328 u16 16),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R (R Z7739 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u75 Z578 75),Z4844,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R u102 Z1750 102),(R Z5547 u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2585,(R Z6526 u116 116),Z2585,Z2585⟩,Z3689⟩,⟨⟨Z875,(R Z5128 u84 84),Z875,Z875⟩,⟨(R u102 Z1903 102),Z5766,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u62 Z2777 62),(R Z6744 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4404 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R Z5319 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,Z6098,Z2171,Z2171⟩,⟨(R u126 Z3195 126),(R Z7304 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4764 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5437 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2432 107),Z6374,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3506,(R Z7799 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4899,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u107 Z1793 107),(R Z5582 u93 93),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2632,Z6572,Z2632,Z2632⟩,Z3754⟩,⟨⟨Z941,(R Z5172 u84 84),Z941,Z941⟩,⟨(R u7 Z1981 7),Z5828,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2912 120),Z6858,(R u120 Z2912 120),(R u120 Z2912 120)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4484,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z5342 u90 90) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2257,(R Z6154 u108 108),Z2257,Z2257⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7446 u16 16) u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,(R Z4792 u90 90),Z440,Z440⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5471,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2495,Z6416,Z2495,Z2495⟩,Z3569⟩,⟨⟨(R u71 Z739 71),(R (R Z5078 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1827,(R Z5627 u96 96),Z1827,Z1827⟩,⟨Z2665,(R Z6624 u116 116),Z2665,Z2665⟩,Z3800⟩,⟨⟨Z982,(R Z5208 u93 93),Z982,Z982⟩,⟨(R u71 Z2019 71),Z5958,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z6894,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4197 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4295 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R Z5241 u96 96),Z1079,Z1079⟩,⟨(R u120 (R u102 Z2072 102) 120),(R Z6016 u108 108),(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6999 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4643,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5390 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2342,(R Z6288 u116 116),Z2342,Z2342⟩,⟨Z3357,(R Z7594 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z4822 u93 93),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1712,(R (R Z5519 u93 93) u96 96),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6484,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3633⟩,⟨⟨(R u65 Z840 65),(R (R Z5108 u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5685,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2740 u61 61),Z6688,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4371 u93 93) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,Z5290,Z1113,Z1113⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6066,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7128 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4715,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u75 Z1381 75),(R Z5419 u93 93),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6338 u16 16),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3443,(R (R Z7752 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z586,Z4861,Z586,Z586⟩,⟨(R u102 Z1755 102),(R Z5561 u93 93),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6536 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3707⟩,⟨⟨Z884,(R Z5134 u84 84),Z884,Z884⟩,⟨(R u102 Z1952 102),Z5772,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2825,(R Z6796 u28 28),Z2825,Z2825⟩,Z3885⟩⟩,⟨⟨⟨Z141,(R Z4415 u93 93),Z141,Z141⟩,⟨(R u7 Z1145 7),(R Z5323 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,(R Z6110 u16 16),Z2187,Z2187⟩,⟨(R u126 Z3202 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4771 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),Z5444,(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨(R Z2451 u127 127),Z6384,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3524,(R Z7825 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z5060 u84 84) u96 96),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u107 Z1805 107),(R Z5592 u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2651,(R Z6588 u108 108),Z2651,Z2651⟩,Z3760⟩,⟨⟨Z961,(R Z5178 u84 84),Z961,Z961⟩,⟨(R u7 Z1990 7),Z5839,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6865 u108 108),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4500,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R (R Z5347 u90 90) u96 96),Z1193,Z1193⟩,⟨Z2261,Z6166,Z2261,Z2261⟩,⟨Z3317,(R (R Z7464 u16 16) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z456,(R Z4797 u90 90),Z456,Z456⟩,⟨(R (R Z1605 u93 93) u127 127),Z5486,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2503 u108 108),Z6428,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3575⟩,⟨⟨(R u71 Z746 71),(R (R Z5083 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,(R Z5634 u96 96),Z1831,Z1831⟩,⟨Z2674,Z6636,Z2674,Z2674⟩,Z3809⟩,⟨⟨Z1023,Z5214,Z1023,Z1023⟩,⟨Z2024,Z5974,Z2024,Z2024⟩,⟨(R u121 Z2953 121),Z6898,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4308 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1089,Z5251,Z1089,Z1089⟩,⟨(R u120 Z2076 120),Z6028,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3022 57),Z7062,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4656,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2347,(R Z6300 u16 16),Z2347,Z2347⟩,⟨Z3375,(R (R Z7650 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z561,(R Z4830 u96 96),Z561,Z561⟩,⟨(R Z1735 u38 38),(R Z5526 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2567,Z6500,Z2567,Z2567⟩,Z3647⟩,⟨⟨(R u65 Z849 65),(R (R Z5113 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z5691,Z1888,Z1888⟩,⟨Z2757,(R Z6700 u108 108),Z2757,Z2757⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4383 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u118 118),Z5298,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2140,Z6080,Z2140,Z2140⟩,⟨(R Z3120 u108 108),(R Z7141 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4754 u84 84) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5425 u93 93),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u63 Z2404 63),(R Z6348 u16 16),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3454,(R (R Z7761 u28 28) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u14 Z602 14),Z4866,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1762,(R Z5567 u93 93),Z1762,Z1762⟩,⟨Z2617,(R Z6548 u28 28),Z2617,Z2617⟩,Z3715⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5151 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1961 102),Z5781,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u120 Z2852 120),(R Z6839 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4432 u96 96),Z162,Z162⟩,⟨(R u71 Z1158 71),(R (R Z5330 u90 90) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6128,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u126 Z3209 126),(R Z7366 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4778,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 Z1560 63),Z5449,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2475 u64 64),(R Z6394 u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3545⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5067 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1819,(R Z5609 u96 96),Z1819,Z1819⟩,⟨Z2657,Z6602,Z2657,Z2657⟩,Z3775⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5194 u90 90) u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z6886 u16 16),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4564,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5355 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2297,Z6244,Z2297,Z2297⟩,⟨Z3322,(R Z7512 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z470,Z4803,Z470,Z470⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5492,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6442 u116 116),Z2507,Z2507⟩,Z3593⟩,⟨⟨Z791,(R Z5090 u84 84),Z791,Z791⟩,⟨Z1835,(R Z5641 u96 96),Z1835,Z1835⟩,⟨Z2681,(R Z6648 u116 116),Z2681,Z2681⟩,Z3825⟩,⟨⟨Z1047,Z5220,Z1047,Z1047⟩,⟨(R Z2052 u38 38),Z5986,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2958 121),(R Z6934 u16 16),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34799 ok34799)
