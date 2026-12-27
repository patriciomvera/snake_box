import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s40237 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260747) (lf 855785095276511268) (lf 155653)) (node (lf 14966841503) (lf 8264961083723387158552) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 1026930673317609544) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101305049) (lf 16845717546) (lf 15101305049) (lf 15101305049))) (node (node (lf 684626317392527492) (lf 3441021) (lf 118760007204926) (lf 684626317392527492)) (node (lf 3288653861) (lf 900814491930394668) (lf 3288653861) (lf 3288653861)) (node (lf 59928551710733) (lf 137999850315814) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438324327) (lf 16846274670) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1204243) (lf 14630469643) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 13422805064) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974708232082422267924) (lf 1103469879568367636) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 206716307144792) (lf 7305766411889671651336) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 101715631349909) (lf 112158642372619) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362592311) (lf 8486457137089800208438) (lf 4362592311) (lf 4362592311)) (node (lf 1794139) (lf 1103478676466827296) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 122055723565076) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3490139) (lf 108862791794726) (lf 1597575)) (node (lf 106113677910169) (lf 9150503878454858579992) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 134702926594110) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887797105876965343236) (lf 10201686040) (lf 130855440597066) (lf 9887797105876965343236)) (node (lf 95668988559498) (lf 8265123224305089069100) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989319) (lf 1103475376321282056) (lf 6375989319) (lf 6375989319)) (node (lf 974965) (lf 8191020976244990836744) (lf 974965) (lf 974965))) (node (node (lf 14295408787) (lf 1032199) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 123159932829786) (lf 12282388627) (lf 12282388627)) (node (lf 14967054535) (lf 16442884116) (lf 14967054535) (lf 14967054535)) (node (lf 2105533) (lf 7453160222693544607756) (lf 2105533) (lf 2105533))) (node (node (lf 6107160603) (lf 119853881704459) (lf 6107160603) (lf 6107160603)) (node (lf 105015575691422) (lf 7822320312737077985344) (lf 105015575691422) (lf 105015575691422)) (node (lf 9224362949183415074970) (lf 1103475378200330276) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 972878684648833046) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 118758665027626) (lf 2483200005)) (node (lf 12013838499) (lf 100067101294636) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 981901275455766612) (lf 48933166948361) (lf 48933166948361)) (node (lf 65427854647335) (lf 1130514569895690302) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187979) (lf 83571339624459) (lf 1187979) (lf 1187979)) (node (lf 846773498580123812) (lf 1116987273641803820) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695945) (lf 16845438984) (lf 1695945) (lf 1695945)) (node (lf 2023635) (lf 6051252706886319079432) (lf 2023635) (lf 2023635))) (node (node (lf 10268893331) (lf 100064618856502) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669479) (lf 136354877866086) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 1130511268676403222) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105537) (lf 972878683977744396) (lf 2105537) (lf 2105537))) (node (node (lf 12684894357) (lf 126453166194790) (lf 12684894357) (lf 12684894357)) (node (lf 141300197695649) (lf 9150539929242110165056) (lf 141300197695649) (lf 141300197695649)) (node (lf 1810645) (lf 16443015204) (lf 1810645) (lf 1810645)) (node (lf 3211569) (lf 8191210137324945391642) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3359091) (lf 972886383511928902) (lf 319495)) (node (lf 1026915284114751620) (lf 8486322023603420708908) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 119855224012890) (lf 58829979639883) (lf 58829979639883)) (node (lf 59930564976683) (lf 16443293766) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1140957193) (lf 1116987274648551468) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 116561118134336) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 134702523580428) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 7305658325498614562824) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233365) (lf 954873081225707592) (lf 48930482233365) (lf 48930482233365)) (node (lf 136352328261814) (lf 7822320307239519846454) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711950553) (lf 1130500273828397082) (lf 16711950553) (lf 16711950553)) (node (lf 3178761) (lf 828750302298767380) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 774702707247513624) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 1116998268758081600) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 1130525563401519142) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 108862389141536) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 108862657576996) (lf 286731)) (node (lf 53330676293663) (lf 8043645190834743672856) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111478853765) (lf 1117002667207360584) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101272225) (lf 1130507971886301232) (lf 15101272225) (lf 15101272225))) (node (node (lf 900803498022609030) (lf 3359103) (lf 111063828348996) (lf 900803498022609030)) (node (lf 162730942447652) (lf 8412634126500250615852) (lf 162730942447652) (lf 162730942447652)) (node (lf 13758980293) (lf 1130480481410842632) (lf 13758980293) (lf 13758980293)) (node (lf 69826438291535) (lf 6493884492663606050824) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10134659219) (lf 15301640203) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 125358016593996) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 1103473178103300116) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153058410315284664) (lf 7969876220142187741192) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 119309428007061) (lf 1008922874092453972) (lf 119309428007061) (lf 119309428007061)) (node (lf 69823350956087) (lf 981884781439172662) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909840411) (lf 1103486373048336416) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 828750302432985110) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3277151) (lf 130853024677926) (lf 1335443)) (node (lf 15100813465) (lf 9150539907251877609496) (lf 15100813465) (lf 15100813465)) (node (lf 12027736546106405347334) (lf 1026932872340865100) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 59930162520133) (lf 134703463465030) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 13758505101) (lf 900803497418096664) (lf 13758505101) (lf 13758505101)) (node (lf 24741897609229) (lf 9150566939844758159404) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695943) (lf 138001058430984) (lf 1695943) (lf 1695943)) (node (lf 974899) (lf 6124994647185017716744) (lf 974899) (lf 974899))) (node (node (lf 14295408773) (lf 864791193073483830) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680279) (lf 136354072559706) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564253847) (lf 1130488178931875862) (lf 14564253847) (lf 14564253847)) (node (lf 1153058959936684220) (lf 7010456379322219577356) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 14698143899) (lf 119855828156506) (lf 14698143899) (lf 14698143899)) (node (lf 175926223028256) (lf 900825487046672448) (lf 175926223028256) (lf 175926223028256)) (node (lf 6241869901) (lf 134702523777060) (lf 6241869901) (lf 6241869901)) (node (lf 3260711) (lf 104463671476246) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3424615) (lf 104465416306736) (lf 10000343173)) (node (lf 15235080355) (lf 116559775957036) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 1026937270387376212) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008828350631) (lf 16443228222) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 819749699509993516) (lf 1695889) (lf 1695889)) (node (lf 846773498580074636) (lf 109963377180726) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101173905) (lf 1103464381473275916) (lf 15101173905) (lf 15101173905)) (node (lf 2056371) (lf 7305631303900850290696) (lf 2056371) (lf 2056371))) (node (node (lf 10671546515) (lf 918839886160166976) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322647) (lf 16644030584) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972287513) (lf 1130522263792844822) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 107761535320076) (lf 3219847) (lf 3219847))) (node (node (lf 12684796045) (lf 126453166358630) (lf 12684796045) (lf 12684796045)) (node (lf 9445602264933595480224) (lf 981890278997311552) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69825498701915) (lf 1130496976098770982) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424567) (lf 90170691190816) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3375481) (lf 999910180299456586) (lf 1368199)) (node (lf 3691307043) (lf 7527136367765052981292) (lf 3691307043) (lf 3691307043)) (node (lf 99740291233317385788735498) (lf 1035951068054077536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164705535475786) (lf 1130522267282505802) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 3288473609) (lf 12214919222) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 1103489670241091596) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 6494019600652427411464) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573015638421438472) (lf 109958276907019) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 136352328261784) (lf 9150485880549023481910) (lf 136352328261784) (lf 136352328261784)) (node (lf 16711884953) (lf 1130511268944838682) (lf 16711884953) (lf 16711884953)) (node (lf 3178765) (lf 87970862596116) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 112160387203096) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 918844282260521032) (lf 1613893) (lf 1613893)) (node (lf 53332555800609) (lf 1103478677137915946) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178821) (lf 6272640672762163413028) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 7305703377987562766374) (lf 1106053)) (node (lf 53330676293649) (lf 864774698452910104) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840311429) (lf 8486457149184428113996) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859683) (lf 1130512369932877872) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3473791) (lf 122058944790596) (lf 352267)) (node (lf 7181017131) (lf 918828890439909420) (lf 7181017131) (lf 7181017131)) (node (lf 14832738501) (lf 1130485978969063432) (lf 14832738501) (lf 14832738501)) (node (lf 16040911055) (lf 8190984947447971807240) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 15436177510) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 13691240524) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 1130500273425743892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056411) (lf 7969885227341442498568) (lf 2056411) (lf 2056411))) (node (node (lf 119309428007049) (lf 1117009264881107028) (lf 119309428007049) (lf 119309428007049)) (node (lf 96114251527134608588390430) (lf 8486511180285328752694) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12765570287955624935450) (lf 1130514567882424352) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3424537) (lf 6272631657866327261206) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3408225) (lf 855785095679164458) (lf 1089541)) (node (lf 123708011454617) (lf 8412724187497681911832) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503794375) (lf 1035940072937799756) (lf 15503794375) (lf 15503794375)) (node (lf 13134604257418382180388) (lf 134704671424600) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 13758734477) (lf 981868290710913048) (lf 13758734477) (lf 13758734477)) (node (lf 97318390292645) (lf 1008900881645305900) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 1103490769484300296) (lf 14966972619) (lf 14966972619)) (node (lf 13651122103079349665842) (lf 7305586267904576503816) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 84022336846697872777953286) (lf 954863185889493046) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 15033253984) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14966907031) (lf 1103473178237517846) (lf 14966907031) (lf 14966907031)) (node (lf 1720444884563640414) (lf 90169349013516) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805797005) (lf 123154362876000) (lf 10805797005) (lf 10805797005)) (node (lf 106115691389089) (lf 8412634137495366893632) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305051) (lf 1103489671851704356) (lf 15101305051) (lf 15101305051)) (node (lf 3457321) (lf 118757322850326) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 118759067680816) (lf 11074117765)) (node (lf 1351717) (lf 126455380754476) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 116556689129556) (lf 14564270277) (lf 14564270277)) (node (lf 1108016365720846534) (lf 1103500669115629636) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302663) (lf 981879286095626284) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (node (lf 1646737) (lf 1130491476795719692) (lf 1646737) (lf 1646737)) (node (lf 9224480056518695862450) (lf 87970057289736) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 981890277923356683) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 8043645207327418089526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769369) (lf 1130534358420930582) (lf 66526963769369) (lf 66526963769369)) (node (lf 3285391) (lf 118756651761676) (lf 3285391) (lf 3285391))) (node (node (lf 990895282853200020) (lf 136348771008632) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 5033730115) (lf 8486511185782886891584) (lf 5033730115) (lf 5033730115)) (node (lf 12913288357382577569822) (lf 138001058676774) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440955) (lf 855785095008075808) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1677860873) (lf 3473785) (lf 1071975470918910040) (lf 1677860873)) (node (lf 88859811120685952352403462) (lf 8412580083304722071596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 125352782151780) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355938164155175485482) (lf 1130534361910591562) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 11879456909) (lf 13422878792) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 112163608428616) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 1130514566540247052) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 7231916385199915925512) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307280507029) (lf 954875280517398604) (lf 119307280507029) (lf 119307280507029)) (node (lf 172627486720042) (lf 8265060179407863906358) (lf 172627486720042) (lf 172627486720042)) (node (lf 136903762026697) (lf 1130525562596212762) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293453) (lf 96766955749396) (lf 3293453) (lf 3293453))) (node (node (lf 10805829783) (lf 125354526933016) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 8265096218100487585864) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315872) (lf 1130507971483648042) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260743) (lf 91270471270436) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 999900283486847014) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 900803495471939608) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412634141899923931268) (lf 8265123241897275113548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024035) (lf 1130525564072607792) (lf 6913024035) (lf 6913024035))) (node (node (lf 1400971) (lf 112159246352395) (lf 118760544075846) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 8486457131592242069548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1103472077786349576) (lf 1695823) (lf 1695823)) (node (lf 17248936113) (lf 6124985639985762959368) (lf 17248936113) (lf 17248936113))) (node (node (lf 1220629) (lf 1138794) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 126458065109076) (lf 3691405347) (lf 3691405347)) (node (lf 9003002018649834291348) (lf 1130507970007253012) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056413) (lf 118756383326216) (lf 2056413) (lf 2056413))) (node (node (lf 7969822186296669536392) (lf 1008926172358901850) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565935550638) (lf 1035927976967716918) (lf 105565935550638) (lf 105565935550638)) (node (lf 120410684874907) (lf 16442982432) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 7231916392896497319958) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 12349423658) (lf 4630585349)) (node (lf 2885984291) (lf 1026904286380720152) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 8265123246295321624660) (lf 1646665) (lf 1646665)) (node (lf 1099004218327990436) (lf 2007224) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 253963) (lf 83572212711448) (lf 253963) (lf 253963)) (node (lf 103915728511141) (lf 9150611975841031946284) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 1103500665089097736) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 82472499068936) (lf 2007251) (lf 2007251))) (node (node (lf 10256632915856673923078) (lf 1008906381418037302) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101717107957911) (lf 15301689444) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108004269683425430) (lf 134702523662358) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2105593) (lf 7453250294686092181516) (lf 2105593) (lf 2105593))) (node (node (lf 12684845205) (lf 1117015862219309152) (lf 12684845205) (lf 12684845205)) (node (lf 106115557171377) (lf 8043735284817523802176) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305045) (lf 1103492970386636836) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 6493992588950267789338) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 999903583229689918) (lf 13221798021)) (node (lf 94569074278532) (lf 7084369473998944649260) (lf 94569074278532) (lf 94569074278532)) (node (lf 972888033719779464) (lf 1008926171754922074) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1108016365720617126) (lf 1130514570432561222) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695903) (lf 1026915279751708679) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 136351656640566) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1103475376589717516) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 90169080578056) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768329) (lf 1116998269764829248) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184567) (lf 864791191127326774) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368585) (lf 1103473178505953306) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 828744804740546580) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 7822194189957278826520) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 1026926275271098432) (lf 14161584323) (lf 14161584323)) (node (lf 15101321375) (lf 1130512369261789222) (lf 15101321375) (lf 15101321375)) (node (lf 3277119) (lf 104464342564896) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 7969876249829001691198) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 7822320301741961707564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 136347898544234) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693645) (lf 16443490398) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187977) (lf 14227767307) (lf 1187977) (lf 1187977)) (node (lf 35737416622125) (lf 125357748158536) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133264076821) (lf 16845471756) (lf 51133264076821) (lf 51133264076821)) (node (lf 2039929) (lf 855785093397463048) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462601) (lf 1008918476045942860) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 918834387998048310) (lf 12953559213) (lf 12953559213)) (node (lf 123709622395033) (lf 1130493677161185312) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260687) (lf 107762072190996) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 10201579544) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 954873080621727816) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025179297) (lf 1103500667370799146) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457353) (lf 7010555471708161441828) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 891813892295540772) (lf 548869)) (node (lf 8191210140627843104918) (lf 819738703521300504) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 9150611991234194735176) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890961569) (lf 1130534359763107882) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 7379382255801213173892) (lf 3473789) (lf 122058542137406) (lf 7379382255801213173892)) (node (lf 2617548809) (lf 7822338316140471222316) (lf 2617548809) (lf 2617548809)) (node (lf 12249124504285601153092) (lf 138000118751274) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 61030076833871) (lf 5534653800828964536328) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1543675923) (lf 14630871130) (lf 1543675923) (lf 1543675923)) (node (lf 4362477585) (lf 116561923440716) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400518164) (lf 1130491477332590612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775325369) (lf 104462731952136) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 119307817394325) (lf 981901273039798283) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362592303) (lf 9150539923744552026166) (lf 4362592303) (lf 4362592303)) (node (lf 52233044189259) (lf 1130500274231050272) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227925) (lf 130851816718356) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3539291) (lf 111061815083046) (lf 1204363)) (node (lf 123705863954585) (lf 8265096191712208519192) (lf 123705863954585) (lf 123705863954585)) (node (lf 56630151028807) (lf 1008918473831350348) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 138001461477438) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 819738704125280280) (lf 122060286967896) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 8412697176895033917484) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1130496974085505032) (lf 7449731143) (lf 7449731143)) (node (lf 958547) (lf 81372987424776) (lf 958547) (lf 958547))) (node (node (lf 10268876933) (lf 1106046) (lf 10268876933) (lf 10268876933)) (node (lf 100067571941522) (lf 125358956118106) (lf 100067571941522) (lf 100067571941522)) (node (lf 16577716441) (lf 16845537300) (lf 16577716441) (lf 16577716441)) (node (lf 2007261) (lf 82472767504396) (lf 2007261) (lf 2007261))) (node (node (lf 6107127827) (lf 119856096428122) (lf 6107127827) (lf 6107127827)) (node (lf 1581121) (lf 8043681241621995257920) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 1130496975964553252) (lf 1810525) (lf 1810525)) (node (lf 3277089) (lf 999900282413105174) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 972878686393663536) (lf 4630683653)) (node (lf 15235063971) (lf 105564659515436) (lf 15235063971) (lf 15235063971)) (node (lf 1477229061188648968) (lf 8412724220483030745172) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 13208400242012121219110) (lf 1103500668712976446) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187975) (lf 83572212875288) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 94566456573996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101173961) (lf 1103512759717183496) (lf 15101173961) (lf 15101173961)) (node (lf 2023603) (lf 6125039683181291503624) (lf 2023603) (lf 2023603))) (node (node (lf 100615985504407) (lf 100064014286859) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841239) (lf 15436071014) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 1130512368188047382) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 999900281742016524) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832378005) (lf 1117019160485757030) (lf 14832378005) (lf 14832378005)) (node (lf 141300197630113) (lf 954868682575216704) (lf 141300197630113) (lf 141300197630113)) (node (lf 1810637) (lf 16845668388) (lf 1810637) (lf 1810637)) (node (lf 3309873) (lf 118757591285786) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3391859) (lf 999907981276201030) (lf 581639)) (node (lf 125355869642884) (lf 819749697295401004) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 1117012562812010586) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 16845946950) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 119859653066816) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 138001058463756) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 7453232278088559411208) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945329673) (lf 1008916276754251848) (lf 48929945329673) (lf 48929945329673)) (node (lf 1116998273120780440) (lf 8043681236124437119030) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101272217) (lf 134702523695130) (lf 15101272217) (lf 15101272217)) (node (lf 3211529) (lf 7231844334202947633172) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 100065759117336) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 105561572851776) (lf 14161633475) (lf 14161633475)) (node (lf 53332690051161) (lf 16443031590) (lf 53332690051161) (lf 53332690051161)) (node (lf 3506497) (lf 118757993938976) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 118758262374436) (lf 286739)) (node (lf 35736342700049) (lf 8265006119719660945432) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907571875973) (lf 8043735291414593568844) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345441441) (lf 1103489672657010736) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1138699) (lf 3383707) (lf 8191327254005001420868) (lf 1138699)) (node (lf 162730942431240) (lf 8486421102795223040044) (lf 162730942431240) (lf 162730942431240)) (node (lf 14832738507) (lf 1103463281693196296) (lf 14832738507) (lf 14832738507)) (node (lf 13503516619794991923246) (lf 7231754255613330292744) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403094675) (lf 15301959780) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 126457528238156) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237781) (lf 1130494775867523092) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445854497302812229816) (lf 8191237149027105013768) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715631349897) (lf 1035944471588290644) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956063) (lf 9150566945342316298294) (lf 69823350956063) (lf 69823350956063)) (node (lf 50033349713947) (lf 1130507970812559392) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 7969714098252183502870) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3318163) (lf 7010555475006696325162) (lf 1597587)) (node (lf 12953329809) (lf 954846692342661144) (lf 12953329809) (lf 12953329809)) (node (lf 12027736546106338197510) (lf 9150611993433217990732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134604257418382426180) (lf 138001998348358) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 11610988677) (lf 918817895927611416) (lf 11610988677) (lf 11610988677)) (node (lf 26941055082509) (lf 981879285223211052) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827023) (lf 1130507969201946632) (lf 1827023) (lf 1827023)) (node (lf 811091) (lf 6272568599774962565128) (lf 811091) (lf 811091))) (node (node (lf 954846693886673028) (lf 900819990092513334) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307581975) (lf 14630764634) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577667223) (lf 1130491477466808342) (lf 16577667223) (lf 16577667223)) (node (lf 69826975227967) (lf 7453178237092054122508) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14698111123) (lf 119855223881739) (lf 14698111123) (lf 14698111123)) (node (lf 175926222913568) (lf 7822338327135587500096) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510321749) (lf 138001058660388) (lf 6510321749) (lf 6510321749)) (node (lf 3309863) (lf 8191237156723686408214) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 7453367408067613327408) (lf 11074084997)) (node (lf 12013887651) (lf 119858310889516) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 9150611997831264501844) (lf 14564270279) (lf 14564270279)) (node (lf 135805726941383) (lf 16845881406) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 900814492534374444) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 1679505) (lf 1130485979237498892) (lf 1679505) (lf 1679505)) (node (lf 1859795) (lf 7453205256490795139080) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 954868683179196480) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 7379562420672666271798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 1130525562327777302) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 108861046964236) (lf 3227907) (lf 3227907))) (node (node (lf 14832279693) (lf 136348770959466) (lf 14832279693) (lf 14832279693)) (node (lf 9445602263833815416992) (lf 9150566950839874437184) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69825498701903) (lf 1103478676869480486) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522871) (lf 6494001599448057430048) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3408249) (lf 13557497930) (lf 1630343)) (node (lf 3691372583) (lf 7822284272944942678060) (lf 3691372583) (lf 3691372583)) (node (lf 120410416455883) (lf 1117015861346893920) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355938164705535475754) (lf 1130525565817438282) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 3288604689) (lf 12214255627) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 12885770304) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 1130511268005314572) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7305676339897124077576) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520954929301) (lf 1117002667811340360) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228276267) (lf 900819989488533558) (lf 4228276267) (lf 4228276267)) (node (lf 123709622493385) (lf 1130512368456482842) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195149) (lf 7969741118750436147220) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 116558433779736) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 9150503904843137646664) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457348696) (lf 1130500274902138922) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162439) (lf 828753601907441700) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 96768163708966) (lf 1138821)) (node (lf 10625612834976808763408) (lf 864774699795087384) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125908377182341) (lf 954875278302806092) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 1130514568956166192) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3506559) (lf 130855037943876) (lf 614411)) (node (lf 3154468899) (lf 8043735273822407524396) (lf 3154468899) (lf 3154468899)) (node (lf 13758931085) (lf 1130488177992351752) (lf 13758931085) (lf 13758931085)) (node (lf 16040911023) (lf 76974940848136) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 868359) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 119860995244116) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406036) (lf 134702523645972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 893021) (lf 8191246156226359771144) (lf 893021) (lf 893021))) (node (node (lf 6789122479188201341064) (lf 1117009265149542484) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691372719) (lf 9150593966940080570422) (lf 106115691372719) (lf 106115691372719)) (node (lf 12765561280206010400794) (lf 1103500666699710496) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3490073) (lf 90170020102166) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3440993) (lf 909828291207708714) (lf 872488965)) (node (lf 8265006124671624741008) (lf 9150593950447406153752) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503777987) (lf 1117004865827848268) (lf 15503777987) (lf 15503777987)) (node (lf 125909316706469) (lf 138003206307928) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046280383705464964) (lf 1008889888475185176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 9150593961442522431532) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1130512367248523272) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 7453160220494521352200) (lf 2023669) (lf 2023669))) (node (node (lf 10256524826167014998022) (lf 981884783385329718) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11437512784544503578646) (lf 136354475212896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568621060294) (lf 1130494776001740822) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1720444884563640382) (lf 7305658327697637818380) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12684894363) (lf 123152416636939) (lf 12684894363) (lf 12684894363)) (node (lf 141300197744825) (lf 918839884214009920) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832853205) (lf 1130511269615927332) (lf 14832853205) (lf 14832853205)) (node (lf 3522857) (lf 122055857782806) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 122057602613296) (lf 13221601413)) (node (lf 6778363941) (lf 11543593004) (lf 6778363941) (lf 6778363941)) (node (lf 13490495625) (lf 1117009264277127252) (lf 13490495625) (lf 13490495625)) (node (lf 1108016365720846502) (lf 1130525565414785092) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433735) (lf 1008900880973791239) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 125356540198966) (lf 7449485359) (lf 7449485359)) (node (lf 1843345) (lf 1103472078054785036) (lf 1843345) (lf 1843345)) (node (lf 991349) (lf 828752500516749320) (lf 991349) (lf 991349))) (node (node (lf 18143619768341) (lf 1008911876090232843) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 8265006136212335362102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426767385) (lf 1103469879971020826) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 130851279847436) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853200012) (lf 94568200896536) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 5033746499) (lf 1008911876761583680) (lf 5033746499) (lf 5033746499)) (node (lf 15101321435) (lf 1130507971215212582) (lf 15101321435) (lf 15101321435)) (node (lf 3473723) (lf 972878685319921696) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 14899675230) (lf 40133852274697)) (node (lf 127005875298467) (lf 8486367059599694495788) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 1117018060370149476) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742821) (lf 16443441240) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187981) (lf 13691347020) (lf 1187981) (lf 1187981)) (node (lf 16040583343) (lf 116561655005256) (lf 16040583343) (lf 16040583343)) (node (lf 51132995625029) (lf 1103500665357533196) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023655) (lf 7305703361494888349704) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929289) (lf 981896874993221643) (lf 88520954929289) (lf 88520954929289)) (node (lf 172627486720026) (lf 8412634131997808754742) (lf 172627486720026) (lf 172627486720026)) (node (lf 119311307448473) (lf 16845586458) (lf 119311307448473) (lf 119311307448473)) (node (lf 3162383) (lf 855785094202769428) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 126454038577176) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 8412670170690432434248) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401323098144) (lf 1130511270018580522) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293511) (lf 7010528450110397169700) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 12349390886) (lf 1138823)) (node (lf 10805829785) (lf 9150485864056349065240) (lf 10805829785) (lf 10805829785)) (node (lf 8412670170696942895236) (lf 981896876067078220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023779) (lf 16443113520) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 116557292929035) (lf 122059079008326) (lf 1663115)) (node (lf 783720904639398026) (lf 954857686116761644) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 1130493675550572552) (lf 5302214727) (lf 5302214727)) (node (lf 1958065) (lf 828743704423596040) (lf 1958065) (lf 1958065))) (node (node (lf 10182981044251920580612) (lf 16644104312) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 417827) (lf 14227947604) (lf 417827) (lf 417827)) (node (lf 14967054547) (lf 1130514567077117972) (lf 14967054547) (lf 14967054547)) (node (lf 2056381) (lf 122054918258696) (lf 2056381) (lf 2056381))) (node (node (lf 7969822190145161576584) (lf 1008926169741606923) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105565935550622) (lf 1035927978309894198) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224371956933029675210) (lf 16845635616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326235) (lf 96767089967126) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 104465013653546) (lf 1409392645)) (node (lf 2886000675) (lf 1035911485635477528) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 8486484175180238897236) (lf 48933166964805) (lf 48933166964805)) (node (lf 134155788124324) (lf 2056376) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 385035) (lf 1116976279532273688) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 1026915281496997932) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101190349) (lf 1130522262853320712) (lf 15101190349) (lf 15101190349)) (node (lf 2007219) (lf 7305604282303086018568) (lf 2007219) (lf 2007219))) (node (node (lf 10256632915856606773254) (lf 100064887128118) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 136354743648356) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568620961942) (lf 138001058545686) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17249018081) (lf 7231916387398939181068) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684845197) (lf 123154363039840) (lf 12684845197) (lf 12684845197)) (node (lf 106115557171361) (lf 8265096213702441074752) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101305037) (lf 1130514568150859812) (lf 15101305037) (lf 15101305037)) (node (lf 3391789) (lf 972878684917268506) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3309935) (lf 12752191550) (lf 1105927)) (node (lf 125355869642914) (lf 7379517379178834346028) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 9150612001129799385178) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 1103500669249847366) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 1035922481624170540) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 12214845494) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 1130496974353940492) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 6494001586253917896712) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233367) (lf 1116998270033264704) (lf 48930482233367) (lf 48930482233367)) (node (lf 136901614297241) (lf 9150449851752004452406) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711885013) (lf 1130494776270176282) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 7231799298206673846292) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 8264916047727113371672) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 1026926276613275712) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 1130514568285077542) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 8781505950983259668512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499205) (lf 3375485) (lf 107764890763326) (lf 110510650499205)) (node (lf 1035927981061849222) (lf 8412616112101741101100) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 137997837049864) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 16846143582) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 14228217940) (lf 11879587985) (lf 11879587985)) (node (lf 4362477615) (lf 126457259802696) (lf 4362477615) (lf 4362477615)) (node (lf 48933972254741) (lf 1130534357749841932) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583256) (lf 891813890416492552) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 119307280507017) (lf 112157300195339) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581245) (lf 8043735279319965663286) (lf 1581245) (lf 1581245)) (node (lf 136904298930329) (lf 1103473178908606496) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293455) (lf 108861583835156) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 7084369463003828371480) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 981894678385999944) (lf 125907571876035) (lf 125907571876035)) (node (lf 17248821471) (lf 1130522265135022122) (lf 17248821471) (lf 17248821471)) (node (lf 3490121) (lf 7231916400593078714404) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 548871) (lf 3391821) (lf 12349374500) (lf 548871)) (node (lf 1318945) (lf 7379562404179991855128) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1035937873914544200) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101304993) (lf 138001058758704) (lf 15101304993) (lf 15101304993))) (node (node (lf 900799099506311300) (lf 3506557) (lf 8191246189211708604484) (lf 900799099506311300)) (node (lf 3288653833) (lf 8043699245025388494892) (lf 3288653833) (lf 3288653833)) (node (lf 100344827939107644646129676) (lf 138000521404464) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438324303) (lf 6124949611188743929864) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 119860458373196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530389) (lf 1103472078591655956) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303956054201) (lf 7305793433487435923464) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 101715094446217) (lf 981901276328181844) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592287) (lf 954863185017077814) (lf 4362592287) (lf 4362592287)) (node (lf 51133398212635) (lf 134702523744288) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162391) (lf 7010456384819777716246) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3211615) (lf 118758396592166) (lf 1335435)) (node (lf 10805780625) (lf 8412670144302153367576) (lf 10805780625) (lf 10805780625)) (node (lf 12027628456416746422278) (lf 9150593979034708475980) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1035953273856082082) (lf 134703329247300) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 9887797121270329483274) (lf 819738704393715736) (lf 130856380121176) (lf 9887797121270329483274)) (node (lf 26941055131685) (lf 8486484153190006341676) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1130500272620437512) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 5682272789415183171592) (lf 974947) (lf 974947))) (node (node (lf 14295441557) (lf 1032203) (lf 14295441557) (lf 14295441557)) (node (lf 1499191) (lf 126458467762266) (lf 1499191) (lf 1499191)) (node (lf 14967054487) (lf 1130534358286712852) (lf 14967054487) (lf 14967054487)) (node (lf 2007229) (lf 6051225687487578062860) (lf 2007229) (lf 2007229))) (node (node (lf 10404368998033136959498) (lf 1117012563684425818) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356162593) (lf 8265042170506912530496) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321755) (lf 1103478676735262756) (lf 6510321755) (lf 6510321755)) (node (lf 3293473) (lf 12349259798) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 999900284157935664) (lf 4630814725)) (node (lf 11476983971) (lf 109962706092076) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 9150593983432754987092) (lf 13490512069) (lf 13490512069)) (node (lf 131407143526599) (lf 1130522266477199422) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 11543085067) (lf 1302673) (lf 1302673)) (node (lf 846773498580123788) (lf 1116987274044571692) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1679561) (lf 1130534357481406472) (lf 1679561) (lf 1679561)) (node (lf 2056419) (lf 6493974564656153624584) (lf 2056419) (lf 2056419))) (node (node (lf 10671562903) (lf 900825487650652224) (lf 10671562903) (lf 10671562903)) (node (lf 100617327796375) (lf 16643981418) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332377) (lf 1130514567211335702) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 12349177868) (lf 3187075) (lf 3187075))) (node (node (lf 12684894349) (lf 126452897923174) (lf 12684894349) (lf 12684894349)) (node (lf 9445602264933595545776) (lf 8265123235300205346880) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1826911) (lf 1103512761596231716) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 6125057710773940551712) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3424627) (lf 13289062470) (lf 1122439)) (node (lf 1368103) (lf 819749698637578284) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1026943867457142880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 1130534361642156102) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 94566456066059) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 123158187999296) (lf 12819243183) (lf 12819243183)) (node (lf 1794259) (lf 1103486371706159116) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 7969741112153366380552) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233353) (lf 1035937874518523976) (lf 48930482233353) (lf 48930482233353)) (node (lf 136351858475160) (lf 8265042165009354391606) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711885001) (lf 138001058578458) (lf 16711885001) (lf 16711885001)) (node (lf 3227913) (lf 7969714097152671875092) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 105563317338136) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1116998269160849472) (lf 15235375299) (lf 15235375299)) (node (lf 53332690051105) (lf 16845684774) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522881) (lf 122056528871456) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 130852890460196) (lf 548883)) (node (lf 53328528744465) (lf 8412580072309605793816) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377247941) (lf 8265096220299510841420) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821409) (lf 1130511270421233712) (lf 17248821409) (lf 17248821409))) (node (node (lf 106507) (lf 3408255) (lf 118760409858116) (lf 106507)) (node (lf 1400875) (lf 918828889097732140) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 1130484879457419272) (lf 13758980237) (lf 13758980237)) (node (lf 13503584176538449985582) (lf 7305541231908302716936) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12013707411) (lf 15436144742) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 13691076684) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 1103475377126588436) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521802424) (lf 107761266884616) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 119307817394313) (lf 116555346771979) (lf 119307817394313) (lf 119307817394313)) (node (lf 8523341879) (lf 981884782781349942) (lf 8523341879) (lf 8523341879)) (node (lf 12765570287955625001034) (lf 1130511269347491872) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293463) (lf 87970996813846) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3342687) (lf 7453277332776530870314) (lf 1597603)) (node (lf 15100813457) (lf 9150566928849641881624) (lf 15100813457) (lf 15100813457)) (node (lf 127007083520195) (lf 1026932873683042380) (lf 127007083520195) (lf 127007083520195)) (node (lf 13134604257418382426148) (lf 134703731900490) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 13758472325) (lf 954846692946640920) (lf 13758472325) (lf 13758472325)) (node (lf 11068532859376786292772) (lf 8412724198492798189612) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1958095) (lf 1103489669972656136) (lf 1958095) (lf 1958095)) (node (lf 811059) (lf 828744803935240200) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 900819990360948790) (lf 1237015) (lf 1237015)) (node (lf 65425170161703) (lf 125359358771296) (lf 65425170161703) (lf 65425170161703)) (node (lf 14967005383) (lf 1103472078725873686) (lf 14967005383) (lf 14967005383)) (node (lf 69826975096895) (lf 8191048000041778364428) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 981871590588432522) (lf 119856096591962) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421881) (lf 8043699256020504772672) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510321741) (lf 1103486373316771876) (lf 6510321741) (lf 6510321741)) (node (lf 3408169) (lf 107762206408726) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221568645) (lf 3359083) (lf 107763951239216) (lf 13221568645)) (node (lf 15235113123) (lf 123156845821996) (lf 15235113123) (lf 15235113123)) (node (lf 13490512009) (lf 1026937271729553492) (lf 13490512009) (lf 13490512009)) (node (lf 135805726941351) (lf 1130534361105285182) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 918828891312324652) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 116560447045686) (lf 3288719403) (lf 3288719403)) (node (lf 1843401) (lf 1130488178260787212) (lf 1843401) (lf 1843401)) (node (lf 1859763) (lf 7969714090555602108424) (lf 1859763) (lf 1859763))) (node (node (lf 12282224791) (lf 954868683447631936) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 7527136373262611120182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 16442900502) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 8191264172823892541452) (lf 3252619) (lf 3252619))) (node (node (lf 846764701211852940) (lf 8456585227) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1597507) (lf 981890280339488832) (lf 1597507) (lf 1597507)) (node (lf 12913153249393756454942) (lf 1130500274633703462) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359035) (lf 91270202834976) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3424633) (lf 999917876880851032) (lf 1122313)) (node (lf 6912663591) (lf 8043645201829859950636) (lf 6912663591) (lf 6912663591)) (node (lf 120410282221763) (lf 1035953267077333092) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164705535279146) (lf 16443326538) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 9731940489) (lf 12214951990) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 136352327729216) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1130512367516958732) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 7453250292487068925960) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 109960223506504) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228276251) (lf 7822338321638029361206) (lf 4228276251) (lf 4228276251)) (node (lf 136904298930389) (lf 1130514567479771162) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244301) (lf 91269397528596) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 119856968712216) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 918844283602698312) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517664) (lf 134702523826218) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211591) (lf 7010510435711887654948) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 855785095410728998) (lf 1204357)) (node (lf 10625756950164884619280) (lf 7822320290746845429784) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670172896167502018) (lf 9150539935839179931724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181475939) (lf 1103500667773452336) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 3539327) (lf 111063962566726) (lf 1155211)) (node (lf 58827026554915) (lf 8265096202707324796972) (lf 58827026554915) (lf 58827026554915)) (node (lf 14832738445) (lf 1103469878763061256) (lf 14832738445) (lf 14832738445)) (node (lf 131407076245678) (lf 5534689829625983565832) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161240211) (lf 1106026) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 123159530176596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 138001058529300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 208914994790492) (lf 108860778528776) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 7969714099905612644488) (lf 116557293273172) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691372703) (lf 1008906380545622070) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066907) (lf 1130522264463933472) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 7305658333195195957270) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 972878685991010346) (lf 1409359877)) (node (lf 1335331) (lf 1008889887871205400) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 112158642618444) (lf 15503843527) (lf 15503843527)) (node (lf 134155788370116) (lf 134705074077790) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 139275) (lf 1026904286984699928) (lf 139275) (lf 139275)) (node (lf 95119232770189) (lf 1008900882987483180) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1103492968507588616) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 7969669054559328321544) (lf 2056437) (lf 2056437))) (node (node (lf 10256632915856673923090) (lf 981884783653765174) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 105015777091763) (lf 15033417824) (lf 105015777091763) (lf 105015777091763)) (node (lf 999917878626533526) (lf 1130496975025029142) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1720444884563509310) (lf 7453232280287582666764) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14832378011) (lf 123154631311456) (lf 14832378011) (lf 14832378011)) (node (lf 106115691323553) (lf 9150503900445091135552) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853197) (lf 1103490771363348516) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 130851950936086) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3506539) (lf 909831590682116158) (lf 11074183301)) (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502109321) (lf 1008926170412744794) (lf 119310502109321) (lf 119310502109321)) (node (lf 1071983720075411622) (lf 13154295876) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695879) (lf 1008900880973791243) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (node (lf 1008919579920498832) (lf 1130493675819008012) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 958565) (lf 7010501413119470108680) (lf 958565) (lf 958565))) (node (node (lf 13745439023113) (lf 1008911878976176192) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 8412580088802280210486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210304249880) (lf 1130491477735243802) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3350935) (lf 5903633724897170210836) (lf 3350935) (lf 3350935))) (node (node (lf 990895282450497676) (lf 7084324427007554584600) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 13356277955) (lf 9150593972437638709312) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 1103489671985922086) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506491) (lf 999900283084193824) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899086345) (lf 3539321) (lf 1071978769453793374) (lf 4899086345)) (node (lf 127005875364007) (lf 864785693569187884) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982156300426) (lf 1117019159479009382) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742797) (lf 1103512765085892696) (lf 7315742797) (lf 7315742797))) (node (node (lf 10805715081) (lf 14227767303) (lf 10805715081) (lf 10805715081)) (node (lf 8781505959783715651750) (lf 119860189937736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 1130525561656688652) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 7453277314084833198088) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349911) (lf 981896878281670732) (lf 101715631349911) (lf 101715631349911)) (node (lf 172627486654490) (lf 918834386655871030) (lf 172627486654490) (lf 172627486654490)) (node (lf 136903762026649) (lf 1130534358689366042) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211535) (lf 972878684514615316) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 10201415704) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 954873079279550536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321437) (lf 1130512369530224682) (lf 15101321437) (lf 15101321437)) (node (lf 3342663) (lf 93469494558756) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 104464745218086) (lf 1204359)) (node (lf 12953329823) (lf 900803496814116888) (lf 12953329823) (lf 12953329823)) (node (lf 8412670172895966150788) (lf 9150566957436944203852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 16845766704) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 126452897726475) (lf 130855172161606) (lf 1155085)) (node (lf 95669055742090) (lf 9150539918246993887276) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989323) (lf 1103473177297993736) (lf 6375989323) (lf 6375989323)) (node (lf 2105521) (lf 7305577260705321746440) (lf 2105521) (lf 2105521))) (node (node (lf 10268876947) (lf 16643981323) (lf 10268876947) (lf 10268876947)) (node (lf 417811) (lf 136353669906516) (lf 417811) (lf 417811)) (node (lf 14564352199) (lf 1103500665894404116) (lf 14564352199) (lf 14564352199)) (node (lf 2105589) (lf 130851011411976) (lf 2105589) (lf 2105589))) (node (node (lf 7969822190145161560200) (lf 1008926172627337306) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105565935485086) (lf 100064014712886) (lf 105565935485086) (lf 105565935485086)) (node (lf 9224371956933029675162) (lf 1130534359092019232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 855785094336987158) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 107763548586026) (lf 2483134469)) (node (lf 11208532131) (lf 1116976278525526040) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 981901274113589332) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1130511271360757822) (lf 1892455) (lf 1892455))) (node (node (lf 647179) (lf 1116976279800709144) (lf 647179) (lf 647179)) (node (lf 103915728511117) (lf 1035922479409578028) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695949) (lf 1130525561388253192) (lf 1695949) (lf 1695949)) (node (lf 2056439) (lf 7453178234893030866952) (lf 2056439) (lf 2056439))) (node (node (lf 87421443301523) (lf 1116992772206690358) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091735) (lf 15301853284) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568218308758) (lf 1130507970141470742) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249018049) (lf 96766418878476) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832328845) (lf 1035953267681312868) (lf 14832328845) (lf 14832328845)) (node (lf 106115288670369) (lf 8412670166292385923136) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843421) (lf 1103500666968145956) (lf 1843421) (lf 1843421)) (node (lf 3457325) (lf 999900282681540634) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3342703) (lf 999906881764573252) (lf 73735)) (node (lf 1026915284114751620) (lf 7527091331768779194412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829174317131) (lf 1035947768177016922) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030211084363) (lf 1130522267014070342) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 7600842271574581133446) (lf 94565113888779) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (node (lf 1745107) (lf 1103478675124649996) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 828753600028393480) (lf 2007253) (lf 2007253))) (node (node (lf 48929945346057) (lf 105562176995392) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184537) (lf 864791192469504054) (lf 136902151184537) (lf 136902151184537)) (node (lf 14564368537) (lf 1130496975293464602) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 7969669061156398088212) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 8412490000317058220056) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 9150620994035402981440) (lf 13624729795) (lf 13624729795)) (node (lf 14967070879) (lf 1103500667102363686) (lf 14967070879) (lf 14967070879)) (node (lf 3375425) (lf 8191237162221244547104) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110511187370117) (lf 3391869) (lf 108864402407486) (lf 110511187370117)) (node (lf 1035927981531652230) (lf 900814490588217388) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132458688581) (lf 137999045009434) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315497005) (lf 1130534363252768862) (lf 7315497005) (lf 7315497005))) (node (node (lf 1319057) (lf 14630469639) (lf 1319057) (lf 1319057)) (node (lf 4362477613) (lf 13422641224) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632900) (lf 1130485979774369812) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 206716307161204) (lf 972878683709308936) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 119309428007063) (lf 112159515033676) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548461) (lf 8265096208204882935862) (lf 1548461) (lf 1548461)) (node (lf 136903761928345) (lf 1130494776672829472) (lf 136903761928345) (lf 136903761928345)) (node (lf 3326223) (lf 111060607123476) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 7379517368183718068248) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 9150593976835685220424) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321377) (lf 1130525563669954602) (lf 15101321377) (lf 15101321377)) (node (lf 3162443) (lf 7305703376888051138596) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155659) (lf 3440973) (lf 107763145932836) (lf 155659)) (node (lf 35736342749209) (lf 7822284261949826400280) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377215173) (lf 109959619362888) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821465) (lf 1103486374122078256) (lf 17248821465) (lf 17248821465))) (node (node (lf 900803497552822404) (lf 3539325) (lf 108864805060676) (lf 900803497552822404)) (node (lf 3288637449) (lf 8265060173910305767468) (lf 3288637449) (lf 3288637449)) (node (lf 12249124504285601103884) (lf 1103458883646619656) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826438324271) (lf 6272523563778688778248) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812127763) (lf 15033524320) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 123158993305676) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 1130493676355878932) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284696) (lf 7453367386077380771848) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119307280490633) (lf 1008922873824018516) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523358271) (lf 8486484158687564480566) (lf 8523358271) (lf 8523358271)) (node (lf 52232909905995) (lf 138001058627616) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211543) (lf 8191048005539336503318) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3244383) (lf 122056931524646) (lf 1597579)) (node (lf 12953329817) (lf 954846691000483864) (lf 12953329817) (lf 12953329817)) (node (lf 98531217785703672605851654) (lf 1008918475173527628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 138001864130628) (lf 1876069) (lf 1876069))) (node (node (lf 11611021453) (lf 864774700399067160) (lf 130856782774366) (lf 11611021453)) (node (lf 26941055131661) (lf 981879283881033772) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 134702523547656) (lf 1695947) (lf 1695947)) (node (lf 974931) (lf 5903633718300100444168) (lf 974931) (lf 974931))) (node (node (lf 117108257235077) (lf 1138814) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307680295) (lf 14630600794) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577667271) (lf 1103466581167652886) (lf 16577667271) (lf 16577667271)) (node (lf 1810621) (lf 6272586616372495335436) (lf 1810621) (lf 1810621))) (node (node (lf 10671579283) (lf 119855223881735) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 9150485886046581620800) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241869909) (lf 1130500274499485732) (lf 6241869909) (lf 6241869909)) (node (lf 3227943) (lf 8191210135125922136086) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 12349472816) (lf 9463472261)) (node (lf 12013854883) (lf 112161729380396) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125765) (lf 1008922873220038740) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143526567) (lf 1130525565012131902) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 11543863340) (lf 1433745) (lf 1433745)) (node (lf 846771849111306380) (lf 105565330604086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843405) (lf 1130484879725854732) (lf 1843405) (lf 1843405)) (node (lf 2056403) (lf 828750301493461000) (lf 2056403) (lf 2056403))) (node (node (lf 12282175639) (lf 900825487919087680) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 1032298) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 1103500666028621846) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 7453340366678639755276) (lf 3195139) (lf 3195139))) (node (node (lf 14832377997) (lf 126452293746699) (lf 14832377997) (lf 14832377997)) (node (lf 9445602264933595545760) (lf 8412697187890150195264) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690034767) (lf 1130534359360454692) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408183) (lf 6493992592248802672672) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3252619) (lf 972888582535184458) (lf 1237127)) (node (lf 3154436131) (lf 7379562415175108132908) (lf 3154436131) (lf 3154436131)) (node (lf 99740291233317385855918090) (lf 1026943868799320160) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 58830516477995) (lf 1103500669518282826) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731785) (lf 94567329153068) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 125357211287616) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 1130507969470382092) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 91268592222216) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573015638421454868) (lf 109960223342664) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1116998273120780440) (lf 8412616117599299239990) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14564270233) (lf 1130507970409906202) (lf 14564270233) (lf 14564270233)) (node (lf 3260681) (lf 8191075026037589147668) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 109961363914776) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 8043699260418551283784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 1130534359494672422) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 130852622024736) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 828759099599880230) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 8486367048604578218008) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289221) (lf 8412670172889455689804) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191840) (lf 1103490772168654896) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 221195) (lf 3441023) (lf 8781623064364780814404) (lf 221195)) (node (lf 58827026571307) (lf 9150503889449974857772) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 1103464381204840456) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538181550126) (lf 7453115184498247565320) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161191059) (lf 15435874315) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 136353133035596) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 1130496974890811412) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410180837560) (lf 7453376393276635529224) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 119309428072601) (lf 116557561544788) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823216672815) (lf 8412724203990356328502) (lf 69823216672815) (lf 69823216672815)) (node (lf 12765570287955625000986) (lf 1130512368859136032) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326231) (lf 6125057705276382412822) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 96768432144426) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 981868290106933272) (lf 15101075617) (lf 15101075617)) (node (lf 13893181639) (lf 1035940071595622476) (lf 13893181639) (lf 13893181639)) (node (lf 107598678076771388835266596) (lf 138002266783818) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552835717) (lf 954846693215076376) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532859376786243596) (lf 8486511174787770613804) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198023) (lf 1130511267736879112) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 7231799291609604079624) (lf 679987) (lf 679987))) (node (node (lf 30238247673875) (lf 954863185621057590) (lf 30238247673875) (lf 30238247673875)) (node (lf 65425170161687) (lf 126458870415456) (lf 65425170161687) (lf 65425170161687)) (node (lf 14161600663) (lf 1130493676490096662) (lf 14161600663) (lf 14161600663)) (node (lf 69826438225983) (lf 8781343810401557757964) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805797013) (lf 1035951068658057312) (lf 10805797013) (lf 10805797013)) (node (lf 106115691389105) (lf 8265060184905422045248) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820749) (lf 1130507971080994852) (lf 6241820749) (lf 6241820749)) (node (lf 3424553) (lf 108861718052886) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 108863462883376) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 125355869110316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125705) (lf 1035944470984310868) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143297191) (lf 1130514570298343492) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 954857688331354156) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (node (lf 15101141137) (lf 1103469879031496716) (lf 15101141137) (lf 15101141137)) (node (lf 1728691) (lf 8191075019440519381000) (lf 1728691) (lf 1728691))) (node (node (lf 6715326495144419672198) (lf 981890277923356679) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 7822284278442500816950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287234073) (lf 16845553686) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 8781559983183671934988) (lf 3260675) (lf 3260675))) (node (node (lf 990879889287708812) (lf 136348502573176) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4765294659) (lf 8412724209487914467392) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424664121374) (lf 134702523793446) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391803) (lf 96767761055776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4899020805) (lf 3449251) (lf 14497022040) (lf 4899020805)) (node (lf 30239724199971) (lf 8265006130714777223212) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410416439491) (lf 1117018059967381604) (lf 120410416439491) (lf 120410416439491)) (node (lf 13355929156955920744490) (lf 16845979722) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 10805715085) (lf 12885426187) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 12885934144) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 909804098395127820) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 828759097586614280) (lf 2040055) (lf 2040055))) (node (node (lf 101715094462613) (lf 109959619084299) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228210715) (lf 8043699250522946633782) (lf 4228210715) (lf 4228210715)) (node (lf 123709622493337) (lf 1103500666297057306) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260685) (lf 93468420816916) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 123155503644696) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 8043735289215570313288) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348640) (lf 138001058709546) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227975) (lf 7305658340891777351716) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 972878685722574886) (lf 1335429)) (node (lf 10625756967207516225552) (lf 8265042148516679974936) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7822338331541218279556) (lf 954875279644983372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 1130522265537675312) (lf 7181492323) (lf 7181492323))) (node (node (lf 1269899) (lf 83571943604235) (lf 8191327255104513048646) (lf 1269899)) (node (lf 7181033515) (lf 8412670155297269645356) (lf 7181033515) (lf 7181033515)) (node (lf 990904631520952460) (lf 1130491476527284232) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105583) (lf 5903624711100845686792) (lf 2105583) (lf 2105583))) (node (node (lf 7748434236364146507923) (lf 868363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 450611) (lf 125358553464916) (lf 450611) (lf 450611)) (node (lf 9003002017000365523092) (lf 1103486372243030036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105595) (lf 111059801817096) (lf 2105595) (lf 2105595))) (node (node (lf 7969822190145161576596) (lf 116556688949259) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 864796144030826654) (lf 1026920779055136822) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245001371) (lf 1130525562998865952) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 91269531746326) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 999900283755282474) (lf 2483101701)) (node (lf 2617548835) (lf 9150611964845915668504) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1117004866230616140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134155788370084) (lf 138003608961118) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 647185) (lf 1035911486239457304) (lf 647185) (lf 647185)) (node (lf 103915460059277) (lf 1026915280154820652) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 1130514566271811592) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 8191029983444245594120) (lf 2007267) (lf 2007267))) (node (node (lf 10256632912558071889926) (lf 1008906381149601846) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107957927) (lf 126459138850916) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568621060246) (lf 1130500273559961622) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1720444884026638398) (lf 91268860657676) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10403094669) (lf 1117015861950873696) (lf 10403094669) (lf 10403094669)) (node (lf 141300197744801) (lf 918839885556187200) (lf 141300197744801) (lf 141300197744801)) (node (lf 1810651) (lf 1130512369127571492) (lf 1810651) (lf 1810651)) (node (lf 3309867) (lf 6272631660065350516762) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3244399) (lf 972881985465417790) (lf 13221666949)) (node (lf 125905692565637) (lf 11543756844) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270217) (lf 9150593986731289870426) (lf 14564270217) (lf 14564270217)) (node (lf 1108012517094375590) (lf 16443277380) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433759) (lf 1008900883859898412) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 12214681654) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1130494775330652172) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 7453223270889304653832) (lf 958549) (lf 958549))) (node (node (lf 48929945346069) (lf 1026926277217255488) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 8486367065097252634678) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272277) (lf 1130493676758532122) (lf 15101272277) (lf 15101272277)) (node (lf 3416479) (lf 6124994653782087483412) (lf 3416479) (lf 3416479))) (node (node (lf 990895282853150860) (lf 7379472332187444281368) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 13624713411) (lf 1008911878103760960) (lf 13624713411) (lf 13624713411)) (node (lf 15101321423) (lf 1130511269750145062) (lf 15101321423) (lf 15101321423)) (node (lf 3522875) (lf 12349341728) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4899151881) (lf 3187075) (lf 15973417070) (lf 4899151881)) (node (lf 819750800901554310) (lf 864785694911365164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981896882577490058) (lf 126452293779558) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742765) (lf 1130534362850115672) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879456905) (lf 14228185172) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 16442818572) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023607) (lf 96766150443016) (lf 2023607) (lf 2023607))) (node (node (lf 119307817394327) (lf 1008918475777507404) (lf 119307817394327) (lf 119307817394327)) (node (lf 172626681348122) (lf 9150503894947532996662) (lf 172626681348122) (lf 172626681348122)) (node (lf 136904298930377) (lf 1103472079396962336) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 12349243412) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 136349643374616) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 9150539933640156676168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321433) (lf 1130514568553513002) (lf 15101321433) (lf 15101321433)) (node (lf 3408201) (lf 828759099465662500) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 107763280150566) (lf 1335431)) (node (lf 15100813471) (lf 918817893981454360) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167501956) (lf 981896877409255500) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789603) (lf 1130534360165761072) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887652990688889487364) (lf 10201653272) (lf 118760812511306) (lf 9887652990688889487364)) (node (lf 94569476931722) (lf 954857687458938924) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731147) (lf 1130494775062216712) (lf 7449731147) (lf 7449731147)) (node (lf 17181819056) (lf 7969660047360073564168) (lf 17181819056) (lf 17181819056))) (node (node (lf 117108257235091) (lf 16644137080) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388643) (lf 14228111444) (lf 12282388643) (lf 12282388643)) (node (lf 14564352151) (lf 1130525562193559572) (lf 14564352151) (lf 14564352151)) (node (lf 2105565) (lf 81373255860236) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 1035947770123173978) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 1116992771602710582) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029609626) (lf 1130494776941264932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 882806692101259286) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 111062083518506) (lf 4630618117)) (node (lf 11476967587) (lf 83571340296216) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 9150566961834990714964) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029808136231) (lf 1130512370872401982) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 83571944439832) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 1035922480751755308) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101190345) (lf 16442785800) (lf 15101190345) (lf 15101190345)) (node (lf 2023651) (lf 84671522357256) (lf 2023651) (lf 2023651))) (node (node (lf 100615582834835) (lf 1116992772475125814) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 15435907174) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1103489670912180246) (lf 1777753) (lf 1777753)) (node (lf 2105569) (lf 855785093665898508) (lf 2105569) (lf 2105569))) (node (node (lf 10805747853) (lf 125352782102539) (lf 10805747853) (lf 10805747853)) (node (lf 141300197695665) (lf 954868681233039424) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832804045) (lf 1130525563267301412) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 12349292570) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3482023) (lf 13154844740) (lf 188423)) (node (lf 125355399856260) (lf 8043600165833586163756) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 1035947769519194202) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084331) (lf 1130525565549002822) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1187857) (lf 94567328989228) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 112163071557696) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 1130500272888872972) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 7231871349203642138632) (lf 2023543) (lf 2023543))) (node (node (lf 18143619751945) (lf 105561572507659) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565532897432) (lf 7527172402059630149686) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272265) (lf 1103478676064174106) (lf 15101272265) (lf 15101272265)) (node (lf 3383707) (lf 82473304375316) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 8486276976612030644248) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 1035933475868033088) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708908190) (lf 1130522264866586662) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408193) (lf 107762877497376) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 111063425695806) (lf 110511187435657)) (node (lf 8486322024707295297670) (lf 9150485875051465343020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 137999716098084) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 16443621486) (lf 1957999) (lf 1957999))) (node (node (lf 1450129) (lf 14630838362) (lf 1450129) (lf 1450129)) (node (lf 3288702993) (lf 136352864600136) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632852) (lf 1103466581033435156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 12349145096) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88520954912905) (lf 1117004867103031372) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 8412670160794827784246) (lf 1564735) (lf 1564735)) (node (lf 9150593986187708924056) (lf 1130496975696117792) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3178773) (lf 118757188632596) (lf 3178773) (lf 3178773))) (node (node (lf 14966579351) (lf 7822239225953552613400) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 1008916276150272072) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490593) (lf 16443064362) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195211) (lf 96768029491236) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p40237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fc3bd83050ea71d4c3e15209a41235c40f58d28a413078c0f38d4aa40f023c0488d5c8e9308f4028825888cf119c3a452018d0229428ffc8770f091d2617783a10676481c023920488cf119c38d82ef012a47ec0348e810e321b1435e80c503b208040fe81f903e61d2404882d923fe09dc13c833b2406011c040808503a20474017842d0ca147fe0348da71a5e355c6bc8dbf01d612948e3815102a605646838c9b009e02028e3c05f238d47f669d8e3700be129405f51d585de01a48dbc33b04ed1d26177806904ee0cec6f744678e360bbc04a91fb05823a0438c8711002e00a401691bb240e031406c81d9040207cc059847903a211ec23381fd23fd119e01491bb046a005c38d82ef23f60b04034809105b2480402f91fd0e92358470c8e13020e12942c4866508ce47540d2479990b21e623a4c287054a1d2471791b7196d1d2616c80910e22127c3328aa705321ed43a48775017e03ac6aa85891b2d47f66d38d571af236fc6dd810701d647f2903c71b05de01a438b839d07420cec8c083cb044e0204902cdab240738141438ca8a4031c6c17791fb058248041d0833b068e34ea900c029237600b438880d9040207f423c8d371a5e34a46a28d4b054a19942c48aa6a3ff47fc69a51818e361c5c06280ef230136ce6d98c9b087a36da8ffcd7f1bd635746fe8df701d60b4c047810723fb12942c48004a3f7091415051f98c7a10aa8fbc3a3042547d61d791f386760e628f8c3a3064a0e628f7c1e3026147b61778350a3d70a1470f51e980ca02028f3c1f903a5479643c8794a3c716240d251e182a2084a8efc71b23bb0b14164809905d647628edc2c923b308fc15048018eee1d343f784248ea321e43ba4005834a1e543cc87490ea21dd440080bf000a118a8ebc1f305ca0ed41ce51d58f32216440051d38e8a47463ce8214a39f041c02f91c2a3071c6c38b9182a3370e7406e83a30932084c05f919b0f39473636486bd00ce01a41a89190a397031418a51c983e60ec41ce51c7820e471605f91c38eee47063a691bf8f1204ca8dec2851bcd46ee0fc916aa37304240a751b7830a02028dac78b10b21ea28d9c78510ee1d823c0c8790f0146c62268532a35f222c43042638132098a8d6c48d08e9441604d9104a3571d4c3d551a9a22614f28d3c18b234b011c04051a3911a213e43f884ea33b1c448ce426385d60a7212dc25b002e098a8d0c33d07620e628cfc097233b04440d6519b90ee1dca8ccc5df232f178410b51958e22128424e91939cca444c738519181a2034c1d0518f830a07428c6c0c5018e0e828c5c06905de462611e8276810f019404351878a1a04aa8c2c06905de08f413c5183818e03dc8c0c3cb073945fe370873322fb42e437d517b80d60f548b25179803245de0168258a2eb0134873517381da02128b8c6e722df1ccc3afc8890ebe21ee43d8714a2db03d4040516b8e2245a604b81aca2cf43a429c50bb8dc242ea8b2c6c70d7a10dc25a853687371b1c35e853887330e6c06b8398a2c70bcc34a916181b20e728afc6f706ae051c18f834e8f971b7420185bf0a211d763ae87caa2bb1b742ad870a848f091c12486d081530dec2e180a8a2b713fc40a86ff0eb71d6c4395159828e0d423abc7150eae21f28abc6e30df545563708734a2a716942f55129a2521f323acc86d0eb21f841d35151863e00ba8a7c6f10db21cf41ac870a8eaf1d5c8a6c8310bd5452e444875f105e17aa8a4c6f7228f1b6439c8706a28b090c01751438dd21cd28a0c20f075144fe3af87dd075144f61d483330fba1f1644587c4a27717ac407887f106144e6112812503a144de36e84dd0aba17040928512a26b1d643f051338b821ca2898c43307cd44be2da8728a25b1cf4893486590ca1ac2408c86f10211e4e3ad87928fab208441b87d4a257203440cc88b103144a64458868a24f1b6438351258eb21f24199512386260c2c06e40a9845602a40e950d18d8a1adc868512186f61ca288fc5eb223b21b44378832a2371b6c31a5119802a00ac20b511785d60a6a88ac06501ee020229dc3dd0a75444e04d84af07ba11e2888c3790e51443e03280f502fe020a886c8590f15442e0fa85dea213033c06a802ea20f1c5441f886f1101090e12082430da144162588478a2071bbc3835101831e15fa87fc06501fa063487ec457010543ee25c80dca1f31afc3658536a1ef03d403290f583160202879c0f500ca063422a80828e1f1b6438750f180ca03dc042453b813612bc23845358a761b0429a460d8c1a181439450ef8bf617d439450ed996e162465e50eb8a6e14d437990e8a1bf026c1eb90dea1d312a4035844507aa10da873c06501f2114c04250e583ea17f4871c4ab0bbd438603284a9089a10da86fc489094e11c286ec715074e21f443f87dea1b71b942a886fea1b31b1c35c90d78b8643561be8728a1a71b1c35c90d186f6433e2e18728a19b16a422f86752197163438a88192193222c43d50c785da0a72862c6d30dfa18b4861c86b107b21fc41e47bd855a1c543de885f110543062dd8728a17f16a422f8592a17b12fc26780dca1771bf439990b990d242de4458888a16b1b2c36086570ca20bc413b50b38da6153438050b18da61b9437f50af89c2138c01750ad862e0e041b850ab848a0ba413f50a984da0a2237dc6d30df5) (ReplayFast.packedGroup 6 0x4bce37e92f18e2a21ac43f887ca5df084c8e0d1c10f414bb642f87b105111f1e3e38ad7071a2d1a975c6bd0d8e14f40bb8532a5d3011c0eb52e790b21de26cacd951a5605946484d9582ba056c64b4d499a9236540ac8cbaa5cb1af4971c6c70a6d4b8638d871702fe06141e351fb818a03448fd52df8d3635d296ec69b1aa14b6e218853ca5b3089c1e3515b8da613642a585a722b51d6e3ad8814a5af0b8c8c4511da23a17b296ac2871aad4b2e38d871901ae03140f792cb06294b4e1d783988f8f1f1c56b52d18dc21bf2967d1d7237606c4014801523be0962966c0970e2206b438d871900520054085825925970aec0eb52c9911a206e43f881a8f8f2d1c9658b45259a4b243e352cd862e1ba4199812d258e450c964888ca58f1c4459386bd0d8e17142e492c716614b2e37486d30dfa21ac964c87f0f9e4a7a925c2f324954b1e2b08536a58b171429b52c385ee44fe33f869e8f9b44fc3e652c190de21b295fc77b017d4af66b3919d1a794aee2ad8368a573475c8ef52b7a502075a95acd3b256746746b2480f90fe203a958c2a11be14abe1d18b9ca55b2b0c1c38a74a5570ebc6b24b9d973a0e041c68be2973b2e741c38b58a553390424f8e4ca54b025c95252a783f20e82952c29f053a00a406b916aa5470a341de81b12492337c1548da6a33b07dc8ce52a1806600d467381b71a314a7e18b838d06e5331e0ac81551a0606c4663529d911622248aa529b9aba19946b651a1a34238ea8c1c0c501ea460a0b9c0f502e6020294cc17324d143b68768c92a52f1c44872528f895a037293fc2cd059e37228fec4b90bbd469e02f8dfd23fa07ac09d51a1a342469c19d8de4a34f468417b926124fe4a3c17991c92522493413192070e2246441cc83a10746080494b8d331b92469c6f0805f059a1f0c92bc4a1093a495a94bc277002e08f49348cc1252b0a1c6e152938c9e14f2948c1fd067a0e82947c2f724c20bcc0fc91bb074200a400a833b24d2327c12c928d850e367a945c10b237549fe17b91a124c20bcc8e4871b0e324a240fc81d1030a0bdc930927f050e330293fcde505e64a24068833b04ee08f46e151a18e361c6493582f3239249fc8d08185251207e40e851a1a4fe49ac17991c9234149a60329268a5130e841ab839ca50b019c0fe9284a50f36440ee8d44a50b0cf40a7516d831645b2926d24d1a52076c695528383b235fc0ed81dd1aba467469a47b5853202fc3a887b4a4d70bdc9255249a4d6492466d528181da02028b9c4a3093e12640328ced246233c4226804722e549fe1428cc0a4fb1c446fb91131be949ee388847519da11ec01980a0a4f308ec31f8270a4ef219c3d35275820e482a939cd351a1e328c938c155026149be07480e5191149b61408285193549ae15582a71b45468603291a124d303e404051a18e361c6400a80472376074a3a2c06703fa0cf48d08399231a0e841d182eb0e8a03ac072924f19a2011c933c17901011d168ce92070e89498e3d0876590ce1d923a2d19d00ce1c6c38c874524c6053a3a2c15102f2499c3a2879d04260a1464b526780c20b4c3b980bf093e128c14292658e2232dc8898cb2a4c704240e851a781be03ac0748d7d193e01948d3526188ce379292fc3252415497602f8132a4b7056410952598e22127c25192579bb6444c6ec520b80be482a8d3c0e901ca327c8d38cd6a4ab222c3e6525381fa1824119525181b20e82676c7110136444c23a848d19d9493e07580e9192d49360ee81e31aa9492e38b869ea4930a9466a510f8092443a923c6c90d7a07cc8e48351074149166ed863f1cb1490e43c876aa4831c446ad8d6d0c7e444c6b550c98d621c5486488608ebf1d7c39a51af8c5a1ac48d7883aa46f113491b523f90f21ed291ec22f079548ee0ed80bf014248e63b988770ed148de033871b0e3248d4041817302da074291ac71b0e3248ce023804903a946b625391aca463127c2518e588eab1fd405f87550ef91d363a6922f8eee02fa916c8670fdd48ae3d5882b0fe548a603080631bb1489e11a82a0a44b3844911c63f244146b604a8711235948861e9842aa43f00a4150521d85d60a8290dc1b11b05484e388849f0946483e70991131c2146de33283d30b1211a28cec0972339338e8898e5e88cf119c8ef8263236e338c6f752058e2212948728dfca3fb040408391bb1ab9338e7408467236e0bbc034871b0e2e02449078ce307960e641ce8325068e03140ec820103f234ec6c391fd242605440a9808100923452671d20f1d02119c8db91df05de07cc1ce83a1064a0d1c6718d3b00d248140f1810700be039415382d90122486c07e80dd0932482a90dc09b11be1994717520580d235948b580150052089c115808104b24812907c467236e38128fdc0490101479e25380dca36f0bbc38d8719067647248f383a088cf0bbc0348467047a46dc23382ef1d021c6c38b9181241e076410081fd03f207cc1e58399064a47ea90cd217017d484690880bea42b219c3c451fb812a47ec9038e05242a0144034808102a247f61698d3b1b0e359402f810701d604c48fe92178f12219c3bb5215a40e34ec909cca900be0b4c0748d871aca47f40ac810724231de48868130a41f0bbc8c08467047a025403480dd04f2483636286bd09521942905c0bf0eee1d343c4813a8f87)) (q (ReplayFast.packedGroup 6 0x40818e191a3e0c540db82a3013e33d29a7d31b03f637f404892f703de365c0ac80d901961c449a68e6b222611e472f83d70946394c73e8039087a46b467a869b241a0a9c70c534d81b2035c24d849f1cbe39f49a2c64f0d2947de8fb81fb1cf547de8fb8ccb9996379292bc033006a335c0db8d0aa3f31c4492b51f781b2035c8fc9195894a12848ca91f70d2947e60fc8e4b263647e4700533f85be380a8fcd1f90fde219c3bb819f051207bc0ec805d00da024416b80bf01ce493c6c1933f268319949a0533da63646246d151f9a67a4cfa13fc0d901ae034406587111c82444c23c8e3f005a0f348fc827ea67f0c9406c80d701a2032c3888277005a11e4737533da636067c144933d0cca38028c4c0d701a2462299ec32501ae034402e827d0c7a488474091f78c9e398a6e1c43d084d34be31e827899fb02c41634ccb833e0a240f781fb03f246740ec80d700ba370c6958d3d1a96039c16d933d23ee4cfc67e80bf19961dcc01988770ed20a0c69793151a6a0a4404f51f7a33a370c1428d369b8707bc0368dc323ee4ce6073924f1b0547de6e191f7033e0a240f781fb03b2036406b805d050a0a0c6c18da7267221649a2534b894a46529a0c69b1b39370e06b81ef05064d048fb819f051207ec0ec80d900ba370c99c885903de4d146cd53498e220e1c5c653479b22444c6c753458f16076402e81590271370e6e193151c014d0e6bf93151af14d060738d9aa4b7076492d52dda67221643d18212a3ef07e48fb832b1c9547de0fc919d23ee0a1496551f7a33a07ec6a5933d03f234f416d81ef1a56039c0cf828903b2036406b80cb00ba1c4499f80bf0ee621dc3b48cfd199600cc050809f08f60a8c23a92a51a8a34d433292dc99fb46740fd8d4b267a07e469e82db03de34ac07381d900ba035c99f80bf0ee621dc3ce81b719fa057c14191f6a67f02440468d35264e332a99ec711093a12846a291131a854b2e704832b1a6d47de0f7919d03b234bc69591f725954cee0ec80c501ae1c6c1638d7923ee0c5299cc2d5047602443bc87a9017e09c431e86830d2a465473e533785ca4a9a3a8c00f017e1d443a34da79b4e37ac8ecc09923b14cd69998d74a62b08fc98a533386de380a998c4791c254cbe12d825f265b08fc162532b85c23722994c10925091fd63ed87f4a64f0254159829ca47348e405f532580a20ad411f8258a64337ac1b78e08a6370264980531581320ac414f530d82aa4c32985c33b07914bb618782c4a3ab08f48ea4d499b2a3522968c10725470564988524b83020da2906c05d01c2483268ac1551a29483604f80790ecb1d943b64889820e04c237fc0fb0dfd21b603492d68f9f07e43d8c2e507391bfe0f7916b003a00a48ce80970d921af48eb920d06a90a2636486bd0f8e35cc8ce86ff06aa07e414446ff8f8e1f3c5a38d7310da1bfc95192d1263601b4985931506ae1ec413292ed1b3d1ec61428de51b360cec72583a515d50a266b986ff0f8e4a8c036886d25a24c2c98a919d0d921af4966828906aa492c944428990da1bfc3e38d730f9e2d1c95192d10e361c648b5810b03ae0ad4080806d26164c541ab931b1b3e2bac438885f0f620544192805d04ca0cec14480e905f622241c38d8a9113367c434888b11121b4c1d292bd1be242ec8aa81dd026202442529218a5a3467404b871b0d921af40f7916b0362007495c835526020b1407d920d85c6037463f82789b3f1b4c9684c7f8d22483237fc86d1ae6025c37f81ef22d606c4014931e8dff1f3c63f8d73233a21b45a380970f8e01b438d86c90d7a4c2c98d93150dc2367c1aa826526020b1c16081b705ee065429f86ff25db4bb44384d9f8e3607e494482eb05ca0b02436c7cf1ae61f1c036932110da4c2c98a8357264a0cec0fc92891b3e0b941428da6a64b467436486bd06aa36bc95693231b4e0bf457553238e361c641718315018a03c4683d16b0216075a436cd73233a1f3c9908d2f254a1f1c36486bd036206bc68381551b5627d4113822526460d546d792ad249221b46d35323a3ae0cec6d382851b3d4c866b987c7226a0964951d19d0d921af4014823d23760d52901c2fd075544d604b871b0e321c4400a805500a206b40f781d68f5f44d43d7486d85c60c523e7cb470f9e1b4c1438d730f8e01b4968886d10de1f84901930b262a0d5c98c8aeaa4071f3c36992d110da21bc3f0828704a235cc8ce80970f8e01b410281ef240645ac0d88029263e4a9499083ab15d64a8c1de8deaa64335cc04b825103de06c48b58029263e294a3e7c2871ae646743e3806d263608143e79202a63f1c6c16482c7258f0b8415047cf9ae646743e38b47168a4b1c1ac8aeb07560e1c3ef87e510fe1f9c3e78895263b0dcc3548734a4071b2435e834f23ae480a98dcd730f8e01b4985931506b62d1298cc387074d4c5e36286b50c6d4c568ce86c90d7a064c945834ea5274a4c34a531390fe1f3a988c05d01ce07741098131261f48543d04cc78e361c648b5810b03ae02748ce8cc719fa4c360af8d2aa61735cc4fa919d1b3605646a752c5889a14e23dbc6bd0d8e4b123b8c7b710561dc2984cd57260f03c415d8314a60b475c6b05303a5821f82980c24505d20a8297fcd5b050a358297ec05103a94bee21e8d68a5f3064429b52f7a33a353a97ac2e304ed) (q (ReplayFast.packedGroup 6 0x368c3bc885910521dcc43b8769000207f406b80cb26221cbc98685891bee0a7499382a324b633c2988c08f01ae032c6f8829d264e0a8c92d8ce6a61b07642e853098e5e16242e852f78e2237c46fb872f0b12317a6d1c0d901ae032c02e871108b611e401683cd07ae0a846f98dc925be49f2037c4a52562076402e808f017e1ddc43387ef0eea21e43ff87950ee621dc3b4800103e207f406c80cb0e22368c889847508f211ec1e683d7235a4bdc984806f24f54c260478dd719ae00e4050406f811e017431f842700de10f491d8ceaa5ef01746be8d8f1b1a4b7e31f8dc29b47023c25281d906de39042c486651b454b761b78d8aa56300040f881fd051e035c07380e901c235546c58d8319a24c9c6a7c36f1afd00060008d4e9b4711a400681a48f2f00040ff8d4e8b8f1c4424f84a3268d000600087970b8e368c09686c90d7a0dfc1aa92b0a5a30a8c14e52b1851e35cc14182852562360c1b79342a5630a0c142832b03ea39ec06b836f1b4e4ac41de91a916ba172410f8b52a56337bc98a8daaa52719946f851f983ea08046c545c78b8e368e000812d01ae392c9238d9a90c721fc43186b08b8f1e5c000812d0d921af41bf83550b8e368c73d5195847e0b226d1c1f51b35250e6b881f51aa9171e957832b26920b6c1d185c7070e250c2e2812d051e076402e87190e221af4363853d222635b424e845f16f2368c05f920b0eee002c43387a704e2465431e90e9092d368e3889113051e035c07480e11ac23334993929b25bd171e1bf812d051e1714101934903b21af4363808f020e0e1c10d821f14062e542e3920b0a6e14f4039844b16d51e5e000812d051e035c38886c90d7a1b1c6ad8d7d248e07d41aa8dd31bc2368c3cb91cf87024d226d1c0011afa07d46f091f901ae04b49238dd30d921af41aa828f1ab6023c0ec80d9019601743888da31b920a8414e802d054611e46ed858923520c3c6e680e905a21f0a8d4c71116a20e345e64da3800235f406b812d248e374c147836f1ab51e5e2c491a91bb500066d187971bca0804073828f03b20364065805d0e224a4c8e792b10f421e8c43388590e961e243bc8001050a09ac1348d611c32023c08380bf001e12741e69330800305640ec805d000204ca958c15901ce076410951cfa5260c9410092d31c6e473c1418daaa39f0a3c6b2808f02b2039c0ec80d90196017498a8def0426473c16a87a3017e216424e84a10ede49ec717529384020564073828f03b2036406b805d050a4b4414482831ac2355c98a92dd1ab9368e6d1879702b24a4c1478d72a5430c3c1e45293820e4c426d1c7971b46374c9498cd7051e356c06b80cb06de37241509327047e4a346e65293851e356c047879702b2039c0ec80d70196084c3d1836f10b237243b7829d0546496a6d1c28f02b2039c0ec805d0656359c08392ee8f2f0e8c3cb8da32525470606b80cb046a08ec9584da3851e0c941cc832b1ace041c0ac80e703b201746d191c10429368e38d8719040a0a3c0e9832507320cac6b38107025a080c0ac81d901b2031402e85e102661e1443b87611b4610e497b8e450a4238fc21e92a0a5ef10e42f080d9018a1104950c4d5092638f26d1c71b0e32081414781d3064a0e641958d67025a080c2e2815901ce017403c8037050a368c965529387461e5c19283990702374a92dc033013d36ce31e86949997380c98a8dc68f2f0e8c102828f0e361c640e98ccb232a023c38d8719040a0a3c0e9805d02b207648ca888905060a143c488670f2e041c06b8db3034a16246d18da71c320a3410093209b47035c99393071b7e368c100836f1b5d465614780d7050a0a0c92d4db382b2076402e8db310b21e2c09c4db3840a05640738767232a36ca92dd3091ac1465638d8719040a0a3c0e991ad006e035c6dd8285232936ce38d8719051e074c0e880d700ba01b403c8285050636cc6dd9195a60e384a6d9c04f01b2032c388911308ea11e42478db3016245da665c71b0e32081414781d302b2039c09681d900ba356c047810711121e2c3c4885910ce1de43cb81a5199646b46ed4ccb811e076436486bd0b12378410083551ba64abc1c18461017d0a3e1478cca9a3f027c66b428f83f6467406c80d72636347c8fb9195051d47de38886bd0d8e02440498d03a35237da147d31b03de07ec0fc919d03b201741478df11afe039c8fb8d03017d47de98d80d901ae1af436382df2526380a681d2f703de4c6c6bf815924b50a3e97b81ef03f246740ec805d26720a3c98681591b16340c16b8033017e1dcc43b8769013e0a8c15493511af10a3e99c91f725ee07e40ec805d051e0004950813105ae486299cc1ef00da039c92780e12676360a147c1ef00da0a3c99c81f9051e4d040ec805d24b602fa9a0c2d7059a3822147c1fb03f246740ec80d901ae017435e86c7051e4cec92d80bf05ae0b649498e4ca4b747dc97b81d900ba496c3bb4d0399a206dc681533b833e0a240f780e719a246b49a08d90851f4c6c0cf828903de076402e809d01c24d3c151828f055202fc3b988770f3a4cec9a8c23d226a09629a7c0e123ee4bdc0ec805d013e1db492dc8670f1204e268fd31b23ee4bdc0f781fb03f2076406280d700ba391c6cb8dfd01ce056404882d7269e02fc3b9877710ee219c3b4879d0f12496c09883a3074a) (ReplayFast.packedGroup 6 0x219c3c4877310ee1e741008001263637c499e8d7ea6a337d41b78e3ea69f49f424f8e02a3f336349ab48898e9209fc14780012636481c0ec805d19d646dc8fc8203269e3a0416c80bf0ee61ddc43b88670f3a1e249a88d4b1112365a9a8c00126361d24675828f23f24d3c74082d904fe46dc90381d90e2216249ac91131b224d446a253598e920a3c000931b240e07646c78d4326a305648e3534f84fe0004147820323ea1d2406c80d7268a38aa8fcc0010e924c6c67581fd06de398a8dbc7110d364d2c72f934d2661464e38891929cc71c4471f8e47222616247204ceba4fa16246fe4749851e000498d920703b201746cd8e630e9235d46ae934f05b202fa3a4cceb0e9135060838d3499d746dc9a84749a36e33ac7318d9b051e000498d920703b201746a08749017e4d6496a4749a36e33ac13f828f00024c6c90381d90eea21e43ca81a5020e1d2469e4d41a36e33ac7318d9b051e000498d920703b201740d18d41017e47e49acc20126af37c416c8e4ca3f3000498d81d901b2032c02e87111d020b646bf8d351bfa16246d38df70f1611e442c83cd07ae1fc4212843d1be5350667581d90eee219c3c48d410b8a08048fc91f19b4e368a6a0c77710ce1e243b988770f3a46dc13f8001051e076402e820323ea361c6a0888982b2084c8f888889a8346dc731800101b2035c06880cb0e22352c2c48d4508f234bc1eb8d40a36f33ac7318d9b051e000498d920703b2017409681fd1b4637c472682d9017e1dd443c87ff26ae46dc7205357851e000498d92071cc6076402e8ceb1b3639346f882d9017e036406b80d101961c4423c8d2f07ae38f29aacda71a754d4e39785d0a6a307d496a534f9cc6366c000828f01b2035c06880cb0e224d1c23c8d2f07ae35a29a4c47b08e94cee0aa81329b4f01740ac813299d70a3c000931b240e398c0ec805d1b36363405f877910b220a43bb88670f121dcc43b879d19d64d1c9a48e031bee4cec6bf933d1b4d4d266cd8ceb06de4d1e000931b051e4d0e144929b1ae94cfe3328468a67b0a3c000931b1aba076402e81ff1a6a0564444838104254cee0ec81f51b4f4c246fe4d8d85ae4cfa675ce631b360a3c000931b240e076406c80d701a2032c02e871108b611d423c8489235a11ec6758e031be60b7c69780be99d700b4731828f00024c6c90381d901ae034402e82d7017e369c6978d6919d600cc97d923b03e2363297dc5c525ab108493ac6bd0d8e14f2697c77710ce1fbc1e6802d00ba10f469784269b4f0a3c000931b240e398c0ec805d05ae02fc3bb88670fde035c068927503ea34bc6d35275851e478e38d871903a5462619282769cc7366c2518e809b371a6c13f4d0388f237da4a1d1f51c6d1d268fa8d3a84ff09fc70e432f88421af436381f103ea14f213fc28f00024c6c90381d901b2035c065805d0e2209fc34a863d0c9e0cbc168874903ea250c05f877710ce1fbc73192211cde10ac1e684789287398c2508e7a8e931d246cd432f8e92366c0f98e4a84ff1d2414780012636481c0ec805d08ce370c13f800126361d2414791e3065e250c6a78d54865f127c197494383ea1d24000931b23c60a3c681872f1b7e250a681c28f00024c6c90384671b86076402e80bf0ef221643ec8d0307220c948c4828726794626147800106de462496a51e3851e000498d93349a07000498d84671b861d24147805d23c64cd402e828f00021d24233931b1b86478c90381d901b2032c38892751a06199419780bf0eee219c3f7836f1ada444c23c8d6b240b0f341eb92fb0849369e06c80cb00ba1c44735911308f2397c1e683d71b4d0cbe38885c7094a4cea194c32f06524322681d20703b21c4435e86c71afe357490281f103ea02fc6fe877910b220a49848d02a4eb481c0ec8d73255e0c941b78d7f240a07c493a8d34a677128c0fa8ce2a663444c73551e3a636481c0ec827fa3f2362c6b38e4703e201bc69e80bf020e1dd443c879523c6076403780bf0eee219c3f7925f04fd1d2638b87490d3d4a560ac8888a46348c4732849b1ce1368e72381ff1a7933e63b980be8e93368c99882a70546000494a874919f14ce68d68e40a6630004986d31b1c01368e000931b1c02000438d931b261a0b148d680d901ae1a543278205051e481c0ec805d059a368c1008e4b26220e946b58d6d09361f0a988c36f1c954c36000931b051e46847258d7325630dbc7004dc3a6820b446f84da380020a3c94a8e3b23120cfc19d82028003379400082850d363872037c711093a128472091131c7d000600081fd00de1e5e3cb82dd05be374a3cbcde705b63932037c00103fa035c065806f1bce39343cb8e03054208fc1418dc68f2f0a3c1b78d7480df00040fe8797051e01bc6f08e471ae2368c6dfc36f1bf9338e6718e6a9b4f370c7294da381ae032c150823f050636fa037d2b1000207c40fe81d900ba1c6c3888717094a4c341e4806f2622023c05f877710ce1fbc6d18da71afa374c6ed8dcd0e5e4cc26d3c0d7050a0a0c6d35331874a16245e65311851e4bfa037d30d051e01bc97f530d894a4ac414781d901b2032c02e8711261a0a246ad9311240e357494d80bf0cca444c23c8777248235ac1e683d710ce35a43f78dc2a6230a3c6abd3150506355a986c4a52562076402e808f017e1ddc43387ef00de)))) (q (q (ReplayFast.packedGroup 6 0x3a0416c809b2696079c047805d0e2202fc3b988770ed2479c2338e091be6366a6ebc2a71bad479e6818d2f234f0004731c2e30e9937ce15384a71baf4d249ac4d2f814a340c697836f1bae03846cd82e523d5375e0378d03014a34bc1b78e8101361c4406d847907ae0f3416591132696079c047805d017e1ddc43387ef1cc60b946f98dd70c7e4982731c06f1d0201747318dd325be38f26f9cdd91a830a14708474d81361c443a64d2f9a060004197c4a7065d1d3625380ff04bb4b7423c40a58e22340c88980010d7a1b1c052825d263637c417783a1068e14f212ec0a504ba1d3417582e11ba60a14704474d84ba340c388809b26bd09760528d0300de4d2c0f3808f00ba380c6e48df105ba34bc8f3874d04b934be0528df105ca4d1a12ec78900020e8419291a71a6a4a446f740a59a06026c037934b03ce023c02e871b0e2234bc06d82cb08ea11e423d802d00320f341eb80a526360b8c6758df31bd600e421e80e91a8202fc04e8773058a21dc3b487e901460fdc924862704b90296681809b0e2234bc06d8479005a0b2c9aa82e1053e02948f5d1ad1c190296151806f1a064d2c0f391eb0e5e46b4047805d017e1dcc43b876901361c4423a847b014a49ec66b863f0d1d47ae8f58de6a6ab4d540708d409a5f340c04d806f2696079c047805d0e22479c9b08069263633ac6c680bf21be129c6f98d2f08f1479e04d800101be03846a082a1003e479a9b0c7111a06026c9aa935f854200b49aec4a708f14d6601980a2a6ab01bc9a5808f03ce0dfc3cb805d017e1dcc43b87690e22340c04d8d41094e00cc9a480a08d1f02fc3bd882b10b61a3a413c0e701d2209c6c84293813612cc3888292a6a30ebc71b4dd780ba12843a68dd69c1b03a40708cde9baf01743f78427087a375c1428e0ca68f37ac99ec2851b914ce67098889850a376a197c711065d209e8eb8e12865f026c149c47900420a4a0d1c0990542007c0d142938e22026c444847483471c6c04c829d0542037411f874880df068c149806f065e034c17988271c8d0cbe6a58001065e391c1d0839d064a0e8c9518d97239238da197c36f104e37f400f801b054101be0d0808f00ba0cbc99c82cb05ce0bcc1768d9b1be201bc70480e100660a9c91c809ea67312b400087111a06026c23a847909964b7601080dc9a0716247374ced854a4682197c5890e220dbc197801f0036008406980d50542340a149c0670526209c72382f3252238da413c0010e360dbc6fe809905da0a74150823f095a209a149c06700021c442c4832f0526398c8df91131cdd0a4e033832f0b12068c0d0808f000201743888421094233b425691bf1b3639040708033013611d423c847b079a02843b6876b10ce21e43a58775001e0a4c05f51bf895a1b1435e82f307421a541a3865699db019c0008711095a09fc6fb8df1013611d4179888989960372197c58900021c6c1b7832f19d60264176829d054208fc2e88e590952209e06e869b0e9303cc16445d181320bb4150802d0e2212cc23c432f86de16240d0808f00020174388842109420cbc07e84ad04fe37dc6a0809b08ea038401980dd08f602841659238865f12842108589011e017438884ad04fe37dc6bf8d41013611d4073803308f648ec147c2d1111109fe25686c50d7a026498082ed00e7195c34a4001851e09fc07480e10002358466691ad0d364d1a000c74903e64c4406b80d9000209fc074832f236e4c6c701874903e637c40fa8dfd0e5e07c469a81071bea33b405b81d900ba1c4435e86c70a6e1744225882717f6219c03991bea36f4d1434d8e1099db0cbc06c827f01c233b473787490b1207d473d432f865e1d22726d1ad19e9366e7238ce70b124ce26a0cdfd19b616248d68df691131a6c6f5474984fe03a407380011b061d248fa8d868e9309fc073800126364b746bf427f80020a3c06c80d70e221d2413f8d6b22264d149a3427f8e9209fc14780012636481c0ec80d901ae01744448d9b03e207cc0fa9357236e02fc3ba88790f2a06949aa8d409b3722243a4828f00024c6c90381d901b2035c02e87111b3608040ff93571c9a4d44889933d26aa1e5443c877526ba02fa9aac1a5020e0dbc69e533d81ae0364000874904024d5c147931b240e076402e934f267a02fa726c0d701b200046cd934526a1366e000931b1c9a366c06b80d90e924d5c74082d904fe47d46f74e4d9b36000413f8749236e2224147931b240e076402e80bf1c9a47d40fe8e81051e000498d920703b2017405f877510f21ffc444871126b24d7c8899355001a041c99f8d44a6ab361c14780012636481c0ec805d017e1ddc433878926a94d7e3a48e2aa6b3000498d8dee9c9b1dd443c87ff0f2a481c0ec80d9018a1c440d2800d23e20dbc71f8e4d22264cfc72051f18ef22164414877510f21ffc6f88df524fa35fc6fe8e0308c61cbc23d85cf0bc2179c6fd844b09a91df63be80be91131d24000931b111207cc0fa8e6306de33aa444c7490002036406b8711111208049ab91f126b24d44889934526bb0dbc954535b9aa2127c6a2535184021d24000931b26a14d6698d8df5268a4d3a9abd35705ae0b6471f93451c994d5e98d8df11bea4d146c651f1851e000498d920703b2017405f8889267a1ddc4338789040217140ec81a306de47c46c5533d8eee) (q (ReplayFast.packedGroup 6 0x49ee3f6925b90f21ffa8dfc09905c20372708c09b08e937663888e5f1cca1cbc4d4836f1bea36de1708099053a339e18880dc99ab37849a98de699a30dbc66548c39bb20dbc6fa9315050636da3a2cdc91a5e335a039c421084a10a41e683d326d64914738406f99ce34bc6f84003800201bc66a800301be039c07480e126ea4d7c66882e5073a02541d784ab26c9000e03780010e361c5c0018073237e0bbc1ce83a106764a5c1e54073800601bc000925b033e1c6c38c929701fe49ec9b0400380061c44037800124b6177c0cf88c30cfe01cc9bc936321ca17dc3a28531249a49847088285242538ae3ce82189c23023c02e80bf0eee219c3c4828526be34dc0838da68e8b1af43638dd91b1e384429c81db0e8a38aa9bcc07300de000492d819f0e361c6494b82e501fe0e741d791cd26ef037493dc09503a501ce461867f000633543888e3f00e6444c95448c380de496c66a8e810d3646fc45ece8105e61a5400083a1073a1c442ef806d0e361b1435e871721ca17dc26983cb229e195c948928900d6352406e88c3117a474e36990baa37f01bc66a925b0e2200042ef80030bc201b471f937726ea14c48728d9503b634f40838da71c8b474c3c240738f2e000c0378cd5011e017471f85310a4234f4722810703c605748e2400380de1c44000925b0bbe3354047805d24f601cc8df8e8108ce128c704937726ea0b4c21f81db02ca02fc3b9877710ee219c3b087ef00f2000c21251bf88421c4403780010bbe335435e86c70bee14e48df8e4a80e749ec92d806f011e017438880731d02128c8f593630fde219c3bb80bf03b64d7c87282851af94dd6388937080e7496c210807326ea126c037871119aa067c38d871926da0bcc6eb8e40a6db10849b640738d8a1af41658072a6eb108403787110002496c2ef8cd50d8a1af49ba843f26ee0bcc03953778bee39129bad27b0842496c047805d26ea02fc3bb88670fde10941e683d326d64ce29baccd500de1c440ed936d05e64dc68728d8aa6db1b1435e8072a4f71084388806f0002496c2ef8cd5011e017435e86c724f6398c17192970d363a04918936f05b24dcc05f937126da39029b9c19f03b649346c5834707414dc61e982e300d2000402e877710ce1fbc215863d04f2009407f9360a6df4c6c38885df0d7a1b1c6f8936d8bee0e841a38538a6cf0b943a6527b8842496c7268e810946023c000936700ba01bc8f587ef10ce1ddc0d080bea3d7128c21087110002177c02e91eb079a0f4c9b5924524f610a29b5c71126d3026c23c536785960b6416e8797073a37241d7809901fe4d968e680dca3d7128c38880010bbe0174212842b087e18fc8f5536385a60b746e64cd580de335407380e901c24d7c1b79354a6c301a417180dc99a31c448728cd0a6bf1c448728d82a6ab1c448728d7f1a5e33429a8ce031a5e33ea726c6c50d7a39329a4c2f1052533561b78cd4a68b0bc49a25327a1ca0f2296fc05d1cca4b7429081070266057473b52dd9cca14c46a84d0383ca023c681527b887e17dc734525b895601ba726c2e700e5385e21f8e7699ab01bc66a8dfb8e22067c38d87191baf46b487281d299ab01bc000828f1bae33542519231093e4d3c0358099260249641428e1305c2347a66acdd705be0794037808f00ba02fc3bb88670fde1e2466a931b1bee35046f9cdf50a6234d40838521026605746fd4d41a6360f4c255800100ba1c442ef8425087e37ca66acdd705be07940378e4d19aa496c03781e505be023c02e80bf0eee219c3c48d411bbf01746ec85311a66041c290813302ba377a6a0c2df00ba02fc3bb88670f120dfc6a085310a420a1402e92cb1c2e34dc0ae8138a4b70b7c0f29339011e017405f877710ce1fbc000871107a602946e691e701b6177c212843f23d717dc6ef51e781320a8411f928c814b0f4c02e80bf0eee219c3f780a499ab026417093151a5e0a741518cd49a3f12d407f80dc99ab023c02e80bf0ee621dc3b48cd5006e0a0c68f4cd58ee621dc3b4808f24b63352726c2df011e079402e80bf0eee219c3f78df71b92479c6fa85311c99479e02e92229baf01bc147837f0e221b2435e8e031ce202649808de71bae48c4230853106aa354487292af020e0cac9518d9c9baf380c04c93011bce0dfc3cb81e5011e017405f877710ce1fbc6eb8e650a62340c6a84dd780021c441e98dd7087e39dc25585f70bbd375e02e84249997380c04c93011bce0a0c665428f83ca023c02e84b923ce4c6c17893451bea469c6eb87ef10ce1ddc14780bea3cf000425c869b03464d1a8d3cd9b04fe37d26cdc4210936366a729c2d105b63732726cd031a69068e17681a29baf1c4400084b90bbe01746eb83d30856109431e843f0d2a0bb46f9c5f71bf5375e2108d9b84fe37da681c1070656482a4a1cd03128533d66cd808f03ca33d26cdc0e11c9933d673e82d90e22444c72f84a30136017405f877310ee1da46cd8e19235a129c6eb8cf49b371c448898d9b1cfa397c25182d900ba02fc3bb88670fde469c73e8e5f094601746f0863f0851366e38891131cbe10f486f8e5280df01bc73d4d2f85c24c9a4a1cde11286119a681cd0300020b949a8839c9a070a1470c40a58c7e10aa037c06f0002340c0528d2f06de37cc0708d9b05de1d342334df3814a01bc6818d2f06de) (ReplayFast.packedGroup 6 0x1b1435e84210ca137ee69a92a31afd1d360018289000235d43a6929a99f7000c25580db019e0a24000871119f62e246fd81ad00520a84700c9430cca1d342548e589bf712a46b54cfb81b600043a6800300e61a6c3cb80db019e0a2400087110d921af46ab919d035a0d54014810102160a846f980e701c2335467d86651b2206c46784cd58d7a1b14210865b1bfa33d466a4d5780060a246ba8d5b1aae4a6a6f9c49900060a2402e8df3012202fc3bb88670f1237ec3328ddb1a8a363c68d4dfb80ba35446928d8f1bcd37ce24c80db019e017403687851b9234d4049832b017e485c9394ddf83d235446a28dd98cca34d26c7c32b24e135068ce92d499f736740d88cfa99eb380c31f8dc899ab380c6e48d350e5e0cac5cd4c5fa33a14f262ec2db1b9126b604b81ad003a042c06e80f101f6075a461c00300021c446b38df10e8b025c3a24785800600043888d6d1bee1d1690f81ac80e707a40f68d4b233a35c2001c07301d2000c70e41a385e612b48e493648007000c03980e70f09000e0018e4a81bf374c74087110d8a1af432d8e3f0c7e3172001c36f03460004001807301c233d4073871126a24d5403780df00d24c6c1718d7f1bfa363c39784a925d601c451740df80e603843a280e726aa33d49a880010006037c38888c3133e37640358cd50e5e26b406e82e11c01267e38886c50d7a108431f865b133e489c62f48c3800633d438886c50d7a12a432d88c30c7e317c3978e7a99eb1a6c0d1c07301d23872039c0731a82068c67a8e8108ce0a3c6ebc28524b133d66f981a28527384c24e8e188347068c1b78d4105264d2c38892a91c8e444c6eb42938346350424c800119ea4d14178829306de38fc24d8e4099c7473c8d441a39a8201cc001871b0e221b2435e871703464d2c1478d950946127c9a780992602338c8728dd70792171c889853106aa39046cdc3a52351338e3888ce29b2b380c04c930123790a3e9098e1e834735040398001034637c46ca927d08b612741478dfc9b2b12846cd8dfb1bf9068e24c81a29a8301cc6ca8ddf1a82377c6f9c00105e60e846f9833b1c7537ce7318de49bbf377c988930c9bbf365472e8df31c56023c02e8cf50f2e02fc3bc885910521ddc43387890006398c6f38ddf1ced37ce6ca8df31b2a39740018cf51c56023c02e8797017e1de442c88290eee219c3f78d951cc6379c6e48e6523d639de9a98de09ccb036c8f34e63850a365267acd951be633d272ec2851ba533d62568d9500e633d499e4e2b83ca076c9ba87a69be70a141b78dd29b2b01cc70e4d438e22483a6a0c28524c133d600081a293471cbc31f8c5e8fff4d8c7404219a4fe0b546e640738006000438882f700e601a4171821909321ffc8db8e8101fe03744d6868513451ffe17184210e9a1a6c918421980e60b8c000821903ca4dcc8eb92970f4d086603982e3263601a40cf80010e361c643ff821923ae0e84192834719ea03fc9bb4cf5811e01744a18b8905b202fc3bb88670f1212a46a142198ffe01cc171931b00d20bdc001808f000201746a091b726ae02fc3bb88670f12086467a836f1b1d086674080ff0e9a086406e4d8f8e22380c6f8872f01fe26b406e4d4192860dbc2548e3e971312b42548e64928712a46fa47ff80e60b8c047800108421ffc1bf83a1064a0d1c5c4869b1d02350408392fb12864dbc16c920a97131ffc039800105c60e841a38b8925f612ac4a14ccb999602fa6a0c7ff00e6000417183a1068e4c6c001808f00ba34d43a682d91a8a02fc6ca8ccba4b61dd25c4c4210d7a1b1c6a047ff80e60b8c98d8003011e000402e869b23f202fc3ba88790ffe363c665808f00ba01cc98d869b23f22e226c7cdf11d021d346ca8e40843308647204cf5a63636fc1b7805d1be5332e3ba88790ffe01cc98d800119ea398c1b78cca99eb000c0478e7d1bfa33d46ca8e6a9a87350c94a8d8e9b2b0f4c99f4d41897214f2665c77710ce1fbc98d8d411bed2e2605f836f0ef22164414800326a6332a3d3c1e503ce391a3c2c00105ca0e741d791d71b0d01ce000807305ca0e741d78e3a84331c4404c9293134501ce725800300021c4436486bd03ca01cc24c82190bbe1a6c2f087a71bae444c298852106aa4d6c8e7878524b20cac5c6868517111e16036871125be39dc87287851b2a367443b8e2a9baf1c440cf871b0e32375c91847a78002067c21084a324621d34170933484331264388869b269639f4251849f26623762039c1e5011e01743d384ab0d361e5c05f877710ce1fbc3c4807323d6377c3d384ab03ca023c02e800100061a6c3cb80bf0eee219c3f7878900e647ac3b988770f3a1c442ef85e100da1b2435e8d0321ca17dc72e853106aa34ac6a491cf043139766c78e5d1c2f059410a40738e2200042ef805d25be17dc70b807299a30c3c14e47a78006000438887a70d3633446f08de70e5e03fc4d489ad01ba0dbc9954cd183ca023c02e87a70d361e5c05f877910b220a49af8cd106de01ac0008cd503ca000c9a9535f8006000438886c50d7a196c6ec8cd10c7e267c62f836f244f1cbc66acdb71bf91e9e25687970f4e12a446147a783ca023c02e80bf0ef2216441480030d8a1af4210865b19aa0794047805d017e1ddc43387a701b6033c001871119a218fc62f836f071a1cbc6fe922704e1))) (q (ReplayFast.packedGroup 6 0x4c146aa4219814a000438886c90d7a0fdc165839d07420e8c19284db012e46740d6924706a200a408083af054208646fd44db814a0004165839d0006356c16792ab1ac10fde05280010e220c9c04b81ad005248741fb829300060a2426d8e811bae1d3226dc3f709321c441938097000206b400e80a525160bcc5c443f780060a2414980a5064e0fd417582f30e9a3a049a3866511110fd63888097000206b40808029233a029402e839d0742491c15083a3064a331c6fd8091017e1dcc3bb887710ce1e743c48213026234aa193c4db0527029400180010d921af4172839d07420ebc9598350814b000c0008711014a359c04b81ad00560fdc00180a5257a359c3888097000206b40858d1902aa040400e8029064e1fcc144809318fa374c98d8df108ea199474082f105260fd40f581dd26e2391a1fac05d026602fa149c49909364d1471f413380ba1ddc4338789231204c2052c3270006000438880a522260fd498d8475269204cc0ef80730962177c461919d0bfa3552099c7112226026c00180010d7a1b1c09982931ad504ce38891130136000435e86c70f1604cc001805d0b8d1e2e001805d233a171e6b092071aea03a425180bf0eee219c3f784a7240a4daa1fac327014a1c44889809b00021af436384db05274674099c1ad005611e4258853c814b000c144813305264c6c67d919d1bbe04cc149931b19f61c4404b8001035a042c08083270fe6467400182890e9a3634052805d00da1c6c38b83f5232639646a28d1b1bee0554048878b017e4d2c3428e6b21ca0f242e38521074a0654509478b80ba470a1fac13305264c6c67d8711012e00040d6810b02020c9c3f9919d00060a243a68d8d00ba01b438d871701261fac1fa80bf2462127424f84611a4a39f40aa90e50a420f246ce8195074a28221fac00305124c6c3f5805d0eee219c3c483f50cca27121fac77710ce1e2402e8c5e85270c9c001871109b646741498327014a0fd44448d4287eb04cc3cb832709b60fd4146878b051e127c6ca478ba54a0a8c0498711012e00040d6810b02021fcc8ce805d017e1dcc3bb887710ce1da43c4878b050a495c04f8cd7056a4a323c5c05d1a6e34446c78dcc87eb0fd474040a582660c9c0018289014a4c6c67d919d0fe6377c6c68cfb0e22025c00081ad021604048ce84212462000c144805d0f16024c05f877710ce1e243f589c70cca317e99d8d24938f01744e2d33b1a1d1fae6ec8d508f1701746fb8d451a3602440aa91c48e9b384c6f586651c3d02962108133064e000c3cb80a5233a1d3403984ab11851d3619381330f2e02943888097000206b4085810100521af48ce87f308421b1c3a6878b138e177a3c5c133064e1e5c6a080a48e9b036c1508df2814b108491880030e2235d46b68d5b0e9a024c0018d6101d20292099c00300021c4425687eb026601a417893451ad6025c0d680dd02162712099c32700061c4426d919d02660a4e0f481df00e643946954133864e12b426d8097233a00043f98711035a00740858c5f05da0404729805d052631f46e48d331a16376c048815502661e2c42c8779199a02fa63ec28518f9355e195813a999b1b2435e8355064e000c144871b0e221c5c230932719c531f61938e1c8527379419384db012e467400087f30e2206b40808e53050a0c9c70992cb1a6e0a4c049920a98bf00045c4c0dd138b1c6c38c89c48b0f161c2c190c88fd712b4000871b0e321c443f48097035a007408587eb05e203744e2c0fd01e6075a3f5c4ad08421fa48ce88c3064e1fcc9b682ed0fd64ce2461c00300021c4435e86c703d2077c0398d2b0bbe17e429c47f381ce03a490d8e0c8fd70f4c24d80931ca61c4404b8001035a042c080919d00ba02fc3ba877710f2219c3a38789268e1fac699933b1a151fae3888097000206b4085810100ba08ec0078035050a34423f4c0031ae51d360ef807321ca355226dc00325fd11d69a08dc31bd50cb625b853c864f000c14480010e221a6c1938d671d02025c0d6802b065a19941fbd35d1c810cb619388c305c237c2193c69b00022e24193931b05c626b43a643279712000c0008711064e0cb404d911308f235ac01581ac865b0c9c34d87971712000c1448001065a26b41708e8107ee199473743f7a33a37dc69a81e907eb1c4404b8001035a042c080919d00060a2402e8093093e19946e48d0f1a6a055419581310f1621643bc80bf01ce03846bf81b119b50cb600180011ad633ec0358db6864f1a6c3cb8b890006000402e8711138a116c04d847508f211ec016802b079a0f5c8b58d691aea356c9208039087a128c21587eb0fda1fcc43b887910561fa43a387ab07ee0fd49638003051219cc30a8c7d00ba481c6ae823b24f2003c141832d064e136c8d749c597121c4400089c50bbe108434d86bd0d8e355c8ce89c78bee14e24e2c6bd0d361b14210865b0f2e2e24001800100ba1c4403989c508b6026c23c802b079a0f5c8b58d691aea35c4920843d09461cbc21389c70fde219c3bb80bf01c246b466649c58d7a1a6c2108b890d8e317c35e86c50842196c00180011aea356c6b88cfb01fe1cbc31f809905c2271406e49ad8e361c6438889ac99f7000c9a14b8980060a2400080db19f64c6c7158e01171138ae06d80d50d364c6c3a68711019e00040d6802904f2) (q (ReplayFast.packedGroup 6 0xcac2c3406f8006029406281f1246e000438d871906de1e146514003811e029406c92291c9a48c40018e411ba63a0471f91c107a618fc10c8d3d020e037c3328df100de4c546d7803d0fd1037e06c8e4d000232ac38d871901be16247238e2303ea07440c291fa843303647268e810e361c6409681f11b46162406f86650f0a37c2001c6bd014a036472686c50cb6035c06586c90006376c73892450fe61c6c38c81f106de1e146fb4003814a036472686bd0e361c64364800306aa08640fa878507ee1e5c6f247859a5e074a10cd27500071af405280d91c9a035c065871b0d921c5c0f881ff0f0a0dbc14482a104320d341e3800319c51fce1aa8d4506562e6c1b783871bee33445ab479786560dbc69a43f786de0fda149c00106de328a144c2931bf90296052809905c20a8400f87a7014a026417082a1003e00041448c9301ee037434d8d751ab6359c36486c50d7a196c6b5863f0f2e0d54694832b17361cbc2558d708f2f0a240008c93014a026417082a104323592144c0a501320b84150801f0f4e0294146828900de4c546d7803d1ba6018434d92a91d023904047809905c20a8411a8e3f07a618fc3cb8d3d020e1fa6007874710f21fb491047978d7a000465580a501320b841508029003e34bc38d87190d921e5a144c0a501320b84150801f05121e9e07f84a901b9086607b82188513029404c82e10542007c3ca86bd0d8e0a2429e472b86da1cac8644289814a026417082a1003e1e54144479781ee08641a6814f02da07523cac0ff0f1712ac06e42898d36029404c82e105421e1407b82888f0b1af4362865b00021c4464f8cc5196643b44d18cbc851300a400f86c90d7a1b1c10c834d029e05ec2994219803e005c93341a1a472028a052c0a5043235cc0f281e30f4e39046f88e811a7a14c433281a101bd08661448d6703d201cc10c8d28851307940f187a71a7a08662988218814b00046b980a505120dbc65580f70e9b0004655806b089a48d4042472d831648d404042898d7a0a2400086c70e5a32ac03280f71c4648d404081910a711cb6052836f1ae5029634d8d730d921af41448355014a00043888ca31be237dc6e48d351c06019407b832b093e0fdc21085871a0643942268d7f01c6336c2e3c0470109161e3888dfd19d611e63978b8c87ef380c64187110d8a1af46fa865b19ea2e1c5cd8b9906da162c2c2872b0cc61974864436b8e5a0dac2c34289851235cc14b806702e60a5c07b806707eb1c6c38c923507e90a5e000836f19550a2614480011946019c0b9d23502e504ce6fb8e03093e372403087770ef2219c42c87ef105204cc14b8dfc826737dc701849f02663572149ce030d8a1af46fa865b19ea4bda144cdf70d36380c24f8dc900c2000465180f71aba019c05292070e361c646bf8289052602fc0718cdb008e0fd60e8832782da0202149ce03093e3724030877710ce1fbc14982978a6237d41e98cf508550a4e3ba88790f2a380c24f8001194603dc6e48df11bfa16240d2899f001a47c2144ce030d8a1af44a184ab095233d46fe865b25ed04ce9848df0814b029416b82d51ba5029662e8df08007162471b400180020294099800305de0e741d083a3064a0d1c144829323ae493414b84b113590a4e1448003014a00041fb4289814a000c00082ef07420cec1ce931b0e361c5c3f48289079606c48ef829323424b3c924429380060294144846700021fa404b82ef00d20e7438b871b07420cec1e5822b01ba12e41a381331a6e07ac70c42898fd20294001800105de0e841a38325073a0e8c98d91d7135a171c14b84b91d01000e05280010e22000c04d8327233a06b4015847901b612c41ce83a1248e0e8c1928296800702940008711064e025c0d68029243a1c441938097000206b400a8029233a0a4c052800305120fd4740874d0b8e06c48ef91a104b249222e3c13300060a249418665250d0fd60528001233a0a4c1bf867f05e60e741d0924707460c9414b84b911790a5e3888097000206b4080919d02660a5c95181eb1b2d0a5e69581e11a95086625c8e4c82670294000821907ea0a5c09983f7a692119a099c0a504320fd414b800105de0e841a38325073a0e8c98d809b0e22475c1fb81ad026626b408084b31bf60b6474043f78002086405283f50b8e0a5a1fac0a500020fdc9b387f2852f086404d80010e220a4c19381ad005611e406d849909661ffc1fa4219814a000c14480010e22086498d82ef073a0e841d18325068e0a5c41383f7012e06b43f9810123ae1a6c6fd86651d010a5e052821900020bbc1d0834706760e7498d871b0e2e1e143c58097052e119c1e5822b03450a5e388878b012e00040d68101014a0e84192839d0746000c14491d7052e37ea3c5c00305120a5c6ae4785814a086400082ef07420cec1ce806900ba1c6c38887170f16025c0d6928b020204cc1e5822b01ba12643cb80bf0122024c3c24797814a000417783a106760c9402e877710ce1e243cb8d1502611e5e052800105de0e8419d8003256904ce3888097000206b40808029014a0bbc1d08347064a0e741d1931b00d201748eb89ad198e37ec06484990122466c05f81331a551e2e05282190002171e17783a10676000c6b24219814a1b2435e821907ee46743f984db8f9e4cdc1d7835087ef03a407380a50006) (ReplayFast.packedGroup 6 0x1cb22c2c1f101b90fde016841c8653000c034821901f248d43f4800323c6086491a80f900d21c6c38c86bd0d8e4a04042845703a205b429c428f827e045a144c4310a7108660008cc08407463c8d24173817e1de442c88290b9904d625b93448267026486340039ae6000c725410585da1a52052c06500960212001c711014a439400140df870e2de2001c0a50002000c65b8797020a38ba001c219014a04d40018001051e080c09980df197a38dc082c0f500ca02640c582930652020206fc49f1ca6079438886c90d7a162439780df19c626a41aa81f102ea05cc0478001051203bc11981bf0bc232342e78105105a06943ed879a85131c444d387f324de031c05f82330ef2178442c88290b9d04ce6df8003014a086436486bd0b120dbc06f8ce31b9204cc0f883548407386410185890512037a147c001198a387c6f38e7d0b12037c14987768433029400180010e361c5c1e28219196e376c70982930f55086638b80030e360f14052813500021c4410c83f70b0e327c6f080650b121cbc4d3828f0b09161e1fb828900c216143c2932524d9161624f82890132394c0f2808f0e361fcc06980c70b0a062c14982c9053e005c0404585800243b465e926f017e1de442c882926a50fde1448001198a0a4c3f742898132000465280f503160a4c1448329802e011c98f829e851300048f48ca484331c5c001871b078a0864099874c843308740524133826a029499a849f0d921af4099828906aa1e1410c428f808e0fda144c0a5093e04cc0778095026a000c17a806701ba0dbc25482888267018400180a5040604d472981e5011e209c1b78cdb01ca04cc05f420386de37aa052c1350006394c0f2808f0e361b2435e87170792029406580d70406376c7098e711b2201841d280eb0b8e39ac0ff83551a8a2e741958b5d06de1a146fb92d10f85080e05280d701961c5c38d8003079204d410185c503fe0a3c14e87f3056a0ca46be8d83050235e2194c2a30d921af41aa8ce30b0a162c72981e5011e1cac1d280eb173a11843f786630cba22246408d330652161a444c0610f851fbe6f387778502371a395c6c90d7a0d54671858b1b9a321470f92cb0b0e4abc866838701622de22c3cce30b0a162c3958b9c851f1b2435e83550e2e1c6c1e48e532642353c67180eb173a11843f593330cca340c6e442038e2e1c6c00183c9026a00042c38ca51b9a360c1478e1f1c32018410140a5800604d472981e5011e000438880a5196e376c7098e711b2201841d280eb0b8e39ac8f1809d0956177c8cb87a310b21de48b980be8b8f000465b80651b220794047871b0e324d2c05f877310ee1e7491a81d3042e084c07685e702a243f473440a5800604d400087111112161c8f185c7192e019402380ed1b0e12ac2ef87e90002325c0768047014a019435e86c708f214e2395c6630cba1cac5ae45c79ca607940478711074a03ac2e38de724b212ac2ef91970f4621643bc80bf00be48a42988d328b8f03ac1d281e5011e1c4403085c7093e02fc3b988770f3a12ac8cc45c780c203ac1d281e5011e1c4425585df232e1e843d1886710b21e243bc80bf09364b740838d568b0f1c5c38d8003079204d438891e3117a161c1d285c71bce49646f08589129e080a2c3c04700ca1c5c38d83c90d921af42c38d968b8f03b402387170e360f242e381e5011e03ac0308e53093e02fc3bb88670fde1c5c38d83c9040601943f4849f00c2488c72f45c7808e019436486bd1cfa16242e348bd80021c446628c9721da32f41d2872f1799222638b871b0792394c0008711194a37346c1828f1c3e019403082031c32222402380ed0956177c05287e90d7a1b1c29c8001194a011c03284791c09222603081e5011e337c07180bf0eee219c3f78d031a6e14c491247f381321c6c8ed829c8407394c0f2808f0e221b2435e85890e5e037c6718bcd06aa05e4517820f0416173c05f92e7105104d63f9871b00064ac404c82ed053a0a8411f82c9040603bc00b86bd0d8e03640f881f50d2a04d403788c28fe71c6c00192b101320bb414e82a1047e0b2410180ef003e4a3a101d2b105da0264150823f0006080c6ed8e130f570a046dd420380064ac404c82ed054208fc00f80170d8a1af444480c501b21a5410181ff026a1fcc46141358c7a08d400f80171ca6079400086c50d7a32946e68d372596018408382710cae1eac226882b01061e340a881348407031438b871b0792007c00b86c50d7a080c45e88c30cae11340a28082917b38642c4814d19c5222638d809905da0a74150823f0592007c45e8889118700049368c9e917b0004652888981da4a3a413c00306de1c6c16286c90d7a0d540008711194637ac6e48dfd1a6a162419580df14be0a4c92447f38cae1fa622680848f2f0dbc6fb40a580ca02923c2c04721ed1d361b78dc88b0f162406f858719c5171e6cd80df0b0f0d5423cc17925010fde0c592808527012c87b40df8e361b2435e8717069a0f1467140a58ac6157c0414003800635ca037d0ff0a6d000e03780a5000603143a6406f814a1c6c38c806f03ea1e14052806f03ea000c06280d1052611342e391e280df1b2435e806f06aa1a6c0018421014a035c06586c501be0a8401682190ca6438210cc0010e22327c6488cc521da32f4195847881bf0dbc7018dc91a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x464b44db8002324223cc001191911d60008c8888c30004649444f800232aa1fac2f3251d0dae03381f102ea053a193c2a304b105ae0f8806702d646e20e7c379058107360e787270399080e2b291028103011c033847880df177c27285a0807b000c36486bd007a467426d403d80de00f400192d305ca0e840fe8797008e08048c8918d010a115c972406f810201bc07b80030d7a1b241a891cd23ae0fd20d6c04b222902fe024832681031e5c037c00305ca0ebc1ce80c501a2475c38d87190432080c01ec00323ae478a001c36b1c5e000c1b58e228007000c35e919d007a020405f8711012e07bc0d680150d8e4394037408186d6388c001803d06d61e5c230879b00ca067c36486bd233a0d3c3e387170e360f1404b87190b0e4c6c227916b01ae03140fd8277010208f416080b303ae061c383444f8f3601948ce86c50d7a00a4085827704f618d40cb80c705e2113c042446180061e6c032836b233a11840628085010211d40db85ce88eb1c64873849688c3000c3cd806506d6467404b871b0e321c440d6810b03ae18d40cb80ed08ae02121b5c03d0006025c000871106d607bc0d6801d002a45b465b8cab017f024c0d781b1233a00043888ca5192249bc6448c8d05a2017c0f4803b08c2027c3b588790eea02fc24e90e51979118600082a3054e4a94651436b807a000c0cf800108c24c6c23a836b257a32ac7208d8b1c12017c0ee858b012603ac68c810302a6171c0fd86672389171e001819f257a362c01e8e0901d63904049800119561e6c0ee805f263611d403480970e361c640eb80ed010a439c22684390cc238f471f80bf07a220021b5c03d000600041b58cb71c2636442c580eb074a46746a28d1b0206000465b863502a2017c6c8928725dd0dae01e846126361c5c38d83c900060dac2c586350322171a383c6bd233a4b8a333c49d26991986034849901ba0bc422692308b8f000c01e87170e360f2498d836b00d2000c3cd871b0e32075c076877686d746740008ca5249e324464b81e9074a0dac646810302a600048ce8c9100be4bba1b5c0011946329463d871b0e2206dc0858c89058a45ac15392ad14da07ec53b86610cce0dac65e446180064674000846119561e6c2c5863503221c6436380011956019438d86bd03ae03b43a644618006467436486bd06aa1c5c38d803d0792000438c86b50d8e118465b8ddb1c2636446a2879b0b160cac1d286351a3606442898e69169e13ec8738e4e88c3000c01e919d0d921af41aa87170e360f24230858b0c6a064435a85c68dff1e7410946358f36019438d8719256d162e085818523f645aa230cce3033e1f1c23080931ca646741948001194a493c6488c9703d20e9405f877310ee1e748f0835e81bf040c0a98130807b00f40348003012e1c4406f81ef035a00a437f92f481bf00f400180df1c460004655879b00d203dc04082e3233a06441c887b71c8d037e01e931b00d2000c8ce819f0e361b2435e871701be0f1c1a793230f8e4b5c97a82c70b16005c0db80f1250202142e7c457032d037e01e8069000646740cf86bd0d8e037c3e392f5002e00a48b580c503f6162c97c80808b1700f498d870681bf00f417180df01ee000c3cd8069010206448ce86bd0d8e0e4429b40df864a00f4171931b00d2000c8ce8001196e325c6488ca30126077c02f82d70d36331424f8665072232f439780df26462f8c151868d10ae216c42e886710561f6c3c4877b0f7202fc14c820b001604c206fc665093e0b5c000919d1922017c64b81df01260d5c06f8a3f017e054c0718c8d036e32221c8c09703f61e5206fc77910b21f643ba88790e8e0b5c000919d1922017c64b81df01260c9404b871107460e443978cbd03f6347c0d692cd196604040858c9b07a6323411c8041001d00f600180970e2200f40f781ad00524b1c3888003012e00f40f781ad002a007407d919d0d921af41aa800101be162c65540df8e22025c0f781ad002a007401480fb0362067c3e3919d0e321ad436286bd0e561e5c0428081044e173c34d90e521ce113431a84970ca61cb412f80df263e36ec7388cf1248a0aa453045cf8b9e34ea3cbc00119511cae07d90f50e0f000465b8ca30cca1a6c662403d800600f4720800119561e6c07b80650e361c6404087071a5e075c0c28e228e0f067c8ce86c90d7a0d543e38df10cca1a6c74045878e0e338a01ec003233a1b2435e8355007a1e6c07b8065033e1f1c38d8719010a02042c38d2f03ae4b840c28ce3098a1caa2c3c003233a1b2435e83550d361c6c38b8587078e00f407b80650f3602140cf87c7233a13143cb479b80921e6a3cbc0df1c5d161e01e80f70b0e06140c887970f371c6c38c92e88f2f01943bbd19d0d7a1b1c3a6d2c501091cb666a8df481bf338c3f5845f01be0cac6e486651bcd1cae717870788be34ec06f85cf8656374206fc0df1699171e38383608b0f03dc032871b0e3202048d2804903ad0ca602f80611a6500f60cf87c7233a025c0008711193e32dc64b8c9100c20b6c04981df06561a6c662849f0cca328c95293151a5e0b8415082a31936322401480e3007a06848b5845f03f62e343978cbc800735cc2c38e230b0e000c1948001195603d4034872c8b1702040c58e22889f113c328458786de0ca4001931b00d237bc0008ca301ea) (q (ReplayFast.packedGroup 6 0x1ce43844dd9a2360fa427e4dd789be14426e6c6d91b99374e1ee84369ba320dc428441f81620b2220ac4150032107a6e6c7390e51372607980b29b8f014c2478dc387ae105a6dfc815100136ee102860e9b6f16cc26f85129a5319cc6944daf901e20f431586ab09f912162d783f30909369e26e85570a25368e1c383749b3b051c6cdc6f70a79365e37b834e9b2b101c28ac4dd0a2936463f788470cdd363e3658637223601641ec84169b1b13742894d8b881a18e26c3c73f0e51360e37b8147069d35fe2e2859c9afb08bc1e34d798dee051c2ae85369ae7101c88d4d718c3e00ba6b4c4dd1acf170428845918b9216426b2c81109fd358635783769aaf19dc3374d558dc21bea6a8c2eb0739353e43586fa9a971d043944d45906220cc40792c109fe1a9c37d4d438252145a6a0c61f0c3a00ba69ec54309fe04640eb82050be534ee272859c99cf0c246734d1b8b4e346a69bd303075108b62ab860e843f08b410f80dc9a6704942894d2f908e1fba695c37f075115c62b891469a53024c0488d1e9a4b4bc437d481d903a4b0437d4d1f8c2a19ba68dc4d90b25346617592a69a2b024c24f87fc9a23005412c40a98b8602a41bd9376800b076c08385890009343e2da85a09a17015412f4d039a16078c6814d0b9a163e140f58fc09a1707a40f281ed1f0d340e0f381e51f4d1e2e0fa80fd0f1533ee01d805f01c6027c06f91ff0ed133e636d825e99eb16f40eb4ceb8bb613942cd4c5f813e317c10a4ce382de053a130c6d1048600bc30e826099bf07a4195813099af13942d885d30b3533560e287288c97115c04446458c8a192c3684cd18c4a1b42666c7c70399331e1f083df0da133164448416998312a421b4cbd825617040e94cbb89ba144265bc2e501f60ed418a4cb38e820f1a657c5fd04650ee61dc8728995701e43b280a0995307fc0a74ca58d321ca2651c0f7110d327e0bc9285002a47a2443c049110d326e2d2874e992f0b9c18a458580ce1612649c3151923036c26a460d81f6183426a4c8d8b7e1ca2644c69d0e51321617282010f29320e1008c5c8f97156426e87ca99030f3c2124c7d86fa0b1a1fac1fd00ce0fd263dc2150142317e921879e869316bc38a434386920d0c3684c5d85e643ea3c1c7830ed91dc601980e10ee12e7622a8086973300b412f4b8d8952135215fc2bf0e510ece1d9836897130f5420b4b87805a10625aec5e7042a4c3c92e4b4d85e61a7a530c7fd23a1221e0c291e88d1b209c346477f910e1dfa52fc01f04b128fe02591e8945f07f4504c109029d271e3f28714938b00ec04f49ada20e18ba4d4c405134f434488d49a3a42a21624cfc0f3092602ca4a7c3d508351dc604f87710531250e3b688bda42a4972445c7150fca0ea2444c3db07b21b42443d1ff24b9221607a817f009247a2441c37d1099220607e84d490ff202c40047a98f52443409d47e982b21fa243ec6f706a90d4e37b834c86970d2c361835290f348ac2134877820e04ea437c1e7238d00160498004834302340d0486781c648ea432c5c523ed068e0f981a290c3018c93c485f811a483242ec06b22c9216e36c910281bf077406f47a780d61e9a42cc1dd1b4d215e046935890a70004876484d80aa0962425c0c7230101e602e80788c5f1b5431740a3811a028a14cc0910531069604781a4884f018c213409f811a027a232c09308c9109603184248857018c215442980c610a2138c06104e104ee02f813a826f017c09b413980be04e2098c05f0261118e04984628143023405045018dae1402281c6d70a0513fe36b84fe88d3024c23446fd8da61bf2380c6d30e0113f636b84fc8c631b54318462b8daa18aa316c6d50c59080e36c8202817f019c05f484990de219241fc86f10911f2643787c88f2321bc3c8483790de20fa3f9c87f0fe5201643f88048f7721fc3dd474b90ce1d2a3c1c8670f051ff643b8cf88fcf21dc3fe47e58fce1f923ebc7e70fad1efe3f387be8f671f9c3d94835906e20d2410c8371041205641b8814901720dc40547fb906e1fea423c85f10a5210642f884a9013217c40447f990be1fe2416c85f10811ac644586b09057222c42648299116211a3edc7db10b9209e415885a902f216440b47a390b21e8a3a3c8790e8d1c5644387149003221438a47f390fa1c523f7c8830e291d3e44087148d632184358400f8e9e003a3a5c74b001d1d1e3a3800e8fd70bac15047e9820e017c8f747d98b8244e23e3c0ed008e47a23dbd1a724611eae03492f48f371bbc8ae47898132445a238c09b08e102ce04a80b28c6f1b6c31b427780d209da239c09b08e511de04d847684f701a413d427980d209e213ec06904f90a8604c82a08537026414d429d81320a7214fc099053d144e36e85128b3b1c442ce459f8e22167a2d0c7110b41166e388859a886f01ac21b414f80ce053a041c0650105022603280888c771b6c31d46398db618e228cc6dd0a31145636e85148a231b7428845178dba145a042c06501091c2636c87088e1b1b64386470b8db21c2a01ec45b007901ce0f280728ef70004932477982de4ca23bbc6ed228d1dd602590f08ee70134879476b80d242aa3a6c00119891cb60008cbc8e57000465d4707800232da333c001196519860008cae8c6b000465245cf8002328a2e3c001193d162e0008c9a8b0f) (ReplayFast.packedGroup 6 0x1bdc368462f8cf218ba888c743222145760248086a27b0fc489cc6150c5518be1f7862a89eb1aac27a862ea24b074c0e8804f0165445e30d911a9017202c4214dc38c6e446c02c8dc2a2071fbc4048486a0671bdc2994ff38b4a17242c64d4586fa02c416249b987f6102c01749b584da406a4d2c61b132710c432b49359e7e006a467c6ed115f1cf438448a5a0723d1415390468037262400d88cf1aca026c04c893511c622947dc89a5115e25fc6a289ca915f16fc45748a5803624d44dc88a51326238c4e589d1130b16ac36b893f862e0e347c2493984a618c249ac8cf0e7a24c63778708925b026c04b88c98b6e167a452c01b119e24fc4c488a5126a16dc24048a58e7a1e6c45248c79c6e17b2452c8c912620dec49c873d019e0304855870f114a159446388d78b861352463c6d70b4a24b404a809703aa04646df90fc81531584387401b919e359446380a9003508c611883ca8037262446b801b1312026c04c89850b8616dc4bc899d136a3516148845f2065263e40a84fc930b0dec47dc0950046004c04b812b03a902a64638d650152235e2e088af86f6235a054c0a90b4616ac2d28481130902a62f0801b015222bc2a188fa915f22bc33b898e91f7081447d88f3906a17ca054c5e100360dec65e401b819e0334065801b012a025c1bd822703a6073405485a30b6e0464479497d8cfa25f247dc6d310e62004858892c91db159c29b48cf91da247c47d8f3f119d235e36e8d4a91a335142f648cf91921b941bd89891fe6235c46785ab0a861bec435880f21f6025404b81d3039a16dc08c84ff11a143fe33a88dea1b702540098099004a097c163502d812a02641624ff98ad6144279fc3791e7d3fce04a80970b820754092836493130dec04a809713113fb608c81d49fd31b9437e4f918de60a226d3c5b91b4d3c9641392be91f723b447d891e9dab1b4c1c690ba9c1318543164d65819a032c04d83a1000526262de822f03a522be36988af1262262497890da92fb19dc4be48fb86f6033c06680cb0036025404b8365044e251c0e681d30152046409285a30b6e23ce369890711e623ec481867d1ac923b60b880cd0182026c04a80130132009436c873d06ba47a413b837b197a0ef41d8800311da382412c88c71daa246414887290b8616dc479890308be3ce4155902c9dab026476a4e0987620ef41bd80991c113b567928f9106de3fb476a82851ff13e467f98f9106563fa287ec54509ff136427f466d852219b27dcc09b012e16cc87e4fb78b5a1d3a65ec0950046004c04b8cbd03993c9604a8099012e3c947db82a71f7143f626f85a0a1f7089c1b250f7812a026416350f599f20b1a3e9c8470fa543ce3f7882d0c5543b630d86d0a0ab0b1c818c013004a097a697cd2f0cd53cfe04a809925d924ee372893a92e34494447493b86661bec3aec75d10e924b633b893a8ecb17242c744818136025c1cbc4e50b410dae01980790eca215a0b8c0230196053c0968095012e05c4876836b072e120438f872112590e5e1b580230196053c89b80cf019a006c04a8097072e0dec11380a9128e07340e981190b4616dc36988fb11e6241c48184d90a8613fc40a89190cea20024aac9790a8625c24a6c98f0a8626d2240c48106f64b62496c1d302d60752240c09b00061b4c89b8095013243cc496837d058a251c17b90f5129a3cfc82a8e210e52168c2e190dd090223ca4a6c94d0a8625524a3c095012e16f411481d2925b43cc89b892d206225342a1854712aa13344a350318dca0c5c04a8099070240c479f83330f921f841d382a7118d24b689b89310a86151c49c84cd125943d687a8543129a0e0449850f592aa0e0449c50f38132025c878cfbb206a0dbc82b49c78dca0c5c1c0913c86d7008c065814f21da05c4066836b0e420df41bd8397138d43b604a809702ea05bc0e649c781321c3c49f895b11c60e04818829113950dae01180cb029e05c489b80cd0136025404b90ed040a089c0b5836b072e075438f85a30b861c3c4bf893f1326256c36b83811e7e41541d48481138d43b601180cb029e05c404a8097039a074c0b7871f0e1e247a0b8c095012e05c40bb81cca1cf212444750c986f20c3c1e54d658a8613646b2874ea18f36fc27e50b98e4e0f2a855c6ef0ad21cf4385501585d2091413c4fc185c63a027d3c05301653e1e33b868122e13e1633b829110f649541b8424b849609343684e81847a09e273ec37d1b9111a624d83d3085649ec2344e7b81f60ef418a4e77893e0f4c31f842a885318fc2144e7188e64da42da8d3a9cdf024c24e87fc9cd70b6c0f6922e9cd3057409c4e658dce1cca731c0fb1cbf07cc06e4a3f81ea28fa72ec04b0105396694e88689ca7430c37e4e4180ce3902727c6150c5d392e1b386ef03e608cc2b0873b1c8f0d7c3854e4180d614d271fc055025538f617283149c6f20d44004e2f81320bac06e4e2b85de09da66ac1c719a9387e02f91c49c3b188437a86d09ba712bc6e94e1983ba486409c4e138b5635142f54e0d8aae157c20b4e0985820b1414981c703620afc23082970b9d38161c690b121721cd2701c5c30162075a700c2e5074137ee64283ca9beb42dc3984df384da40526f8c6130c5937be2f68893906a224a6f5c811111d379e39e87289bcb16e43944de18b7214426efc6f11bb7))) (q (ReplayFast.packedGroup 6 0x740088151230e019c2fb86091f5605647ee46419d6e26dc320863f0df621a46fa89ba920b16fc65d44238846241284bc43901aa030c26a4f818cb2108c21c80d5018601a4419843d087e3dfc7bc8f6d1f0217dc26a847b09123df491389af0c7e3e0e9308f829317126c91d47558dde158439d9126884717842118755106524f63f8922d221a48bc003925c9067019475147559066178490f8eb7084610e403580650eaa32c477d8f11031215fc285921d06d120ce2f08eb708460354068806b00d2019c032853f0a9a150484b8991138614d48fb85df0dee36dc49e875504da3b823aaceb70eaa153448d475588464914933898b106618fc3aa498b88723adc03292210afe142c78e921f1d6e1b7434b86630e5120ce03480651dcd1d5616e84a30cfe499c75b8423106610e4035806900ce019402d8eb91e3219540ee923113162274786820d079e1d52933c42324cb019477f52458846019477f8189084648860328f18a3a31854339862c906701942f8883325821e440b491d124423bf40c18ec6a44306240c08ecca3a342cc45d50bb8c3618da70cc6cb0d7e14e268ad1d11dcd198e1bd83688cbb34543b044238cba491475b84231c32395433190978a9a15044c88fe38de647da72ac43901aa030c21e843f211a428c26a847b0912489c84f4e1980d201ac32a84391d6e48c470c843d203e1a6c142904c9c3301a4035865520421a6c4dec285209d198e03590970de6479a211c65d248a108c33146899d9e08cc2488d4a8cc710e475b86630a9a15042a78991024a22ea331c06b1cc2019c7d780692042487c75b805b213206242bf850b1c263f840738159116e22ec44b91570dc621a485b88bf22aa1cc43448e18884719749228439243e3adc06a80c300d2019c02d843d087e198c4de908d1cae407c72a818909aa15fc2df8e131fbe039c0ac898b1176225c31f84231c3242ec45f4e13a4563b3c6a549bd887e19749228439243e3adc06a80d1018648c473984d5092226f47f181811d9e352c11949bd887e3adc21c92450cba48c406a80c309aa124c7a880e10912427c24d8093092239cc03490252146019c21e8663243e016c0ac898b0c7e386485290810d2e1ca48f386f72441262e4e188b71c2604944c546639f6248c47d6465d88723adc06a80c300d2196421e843f1eda3e047bc84d5091211ec7be849b07a6489c9328f8305ba18fc40189c30cba198c7098701131621ac206883d0c5626f2932c0691eda498634d82851ee1489e1e9849b01aa034431e85df0b02489c215465980d63dea32ac6590d7e195292dc5bf1b1948ae06880c3245549660c78ecea4af41bc21f9064a493417c21e9064a48b490421e8439243e035406184d500d2004400f901b20be38e41418285092240148238c8905720962920c06b20c948ee046803301421db43b492150ffa09ac09852398db61ca291bc6e10e6148d615e83149c330cac16d8e188eab1d542155231831214342bf522b831e08ca665cccb08c5489e93d8462a44b0e1c8aa522381a200748b4438389b213f4406925504260e0c1b8522181a603441d6c3ad073d487e06a80d100ca1c442ef872ca43b1d04890521b81a2030c0a882331ecd1e0e0508783023548662d585eca42f1ce449849398cf624e27b3c06700ca3d9a3a8c5a50ebd0fae1f58750a4271bc41ac88aea41f16ac27e512d8dde44b2902c77712c940469028e409fdf01ac03480651dc23fbc1439010a41b01ac0338538a40b1bbc8f351f1a40a47dc8f85205916622a48fb85411159479e06a80d100d6019c8f385de9d6f3adc8fcc6ef228d3d5e37791f69d3301a403380651d323aa40b18f569d3301a4032815d02ae3a628fbc06b00ce137429c51f1a3e215242a28962a3e3261c2a78960a3df1cf410151eb926e09b44d751e789ca14e28f1cefd02b63ab27b3cf611ece3a6c0338065225f054c7564f6780ce3d840328ec69ec33d840ac815f1eb13d867b081551f113ade8f181510aca3adc7b38ecf0ab6019c89791e702be05547c651e7a3c6159475b855b1ece054476790a7225e3da403391cea25f054485380651d4605447678065225e3b423d4c7a904e144be033806502a63ae2853c01d002204aa7b3c0d501a2177c29186d91bb61c1438880d5018644bc26a4eb78ab63ada767c0d101860dec1194eb7a3ce478a750cea1214e05540ac8f669d43019c0328eb71d423b3a8f3c15100ca0074008812b1e36429c0aa8f80a14f019c7d94ea182a63a82813d027213618fc85351e38ad2227a8f0c0d301a201a4033834b0de222bc1ce51db874e22563f28894a3a30a0477b4e0386fa380a8e7c15902be3d7a8e6c5b70e513fde14282831fed4716495826d12c9470e03580692383186c32b500380d6019477d8283200543d639290f4a37b46cc09c51b98b6e075a8dbc04701da020a5cec04d173946be25b8436a3533f3c1428fcca34f03240638694a34b123c1eb84708b2b16548b4519b848e09da401c4650d16209c401487783c621da8ccc4e707ca1b428cbc2d504e11f6e2da846b19d51ee6076808485ff018c31f80930cca08ec17f82990f721f6c34542ff85fe3c96792868aa327083c8c8cd370e01463e2af8e41217946261be81d319ea042c8b451818fde211c3345173833e0dca8b8c86b107a18aa8b6c4dd22cb) (q (ReplayFast.packedGroup 6 0x32c477d8eb102060394788811b1d92054c0ee925d242a1e842ff86010f02038c74687ed1e851e062f0806500d6019c75881dd02a608522ffc06500d6019c758800d1df6046c76481dd0206054c92e87870872035406184d508f6490c032806b00ce3ac4764810300d23b8408c80d300b6007c701856d1d1a124c2468f051e1e010c1e885fb05363baa2fdc09104761d1a2b6c03b038b038c050411b80d601940728f111962199c21c80d50186063c08d81c3a4563b3c1e090cf09a9046e035806501ca182478840e58872046c2778021002201ac03284fb1e0a105c23d85470a82019c75881570206046406985c3038a3a3401d81c30ada3aec0ea81e306fa49743c39243014203942fd41c380ca01ac74681191d92075c07181c28adb14fc032806b1962199c0d987291f0201ac0328f130bfe0eb680889b6838b10e401080110926105a08dc06500d6019c75881570a7e04642b683ad1d1a046c75d81bd036206546c688ac823704642b6806500d6019c75881570206078c92e87870f0247941d68e8d0a7e046406a811b034a010c78291a51e1e162478981c5032a22b43bfc5c11b190716032806b1962199c06a80d1038e071439485ff0bbd0eb6032806b00ce3ac408192231d76078c3bf83ac8bf739ec779456d8a7e01ac0338db70a6a17142e98eb7077f261c2a68990875b00ec08d420d804200442dc90ee8387019403580671d62077408180691dc2034c068805b042a1e8490a80df19be0c941d68f00807f004400f82bf04b100360358065001a421c1df856d0bf63d8c73b803f1d3a019403586670312429c285921d257500fe0328f0d08723ba42508e7701aa030c26a847b00d2019c032805b079e3a8c75c8189038607ac7688ee7041a1a6c34b8ef7214e0b3c285872903923a4c0dc808d007e219c75f420d80d601a403286551e3a016c16e863f135e22dc44e842b245a08349174f798b7e3dbe26e85169ec715b493245fb8ada01942fd8efe9ebf01ac0348f5b8de6195a714c2cf1c5117ee2b685fb210d3d0e30387289dd31714035806724e939de032801d00221b747a18c8a9c530b5477447ed898e39f22fdc0651f463a8a2b6c06b00d217ec81085fb0002421c03587ed0c02181c2b68e290e52004400f837d04b2400a2b6c6070c0200040358e611ef61ca40c4856d214d070e0c481c29c27170c28b47ed887217ec1df9087001a01ac924806b1ef600042e281890fda156c85347ed8312461c03580670fd924f6379853c906721c438045fb906617ec21e83bf210e019c304893d1eb605647b1493da10e20cc2fd81511fa920ce2fd8151087a00041df908700ce20cc7bc893d02b23eb249ed1871fbe070e0e18e12906701ac92445fb877e01ac9249087077e10f42fd81891ef117ee1df843d00d601a480f8285209a1a6c32a85fb21251fb62bf85050a1614f490e86f706c50efe84383bf0872008400880d50186196670684d4877f24f4843801d00223eac00687ed0cb10ee61df83b883430b740d047ed906611ec250806900ce3db47af8489092607ac7be8f1f0fda39dc7c147ed81c2024c0348f6d01a6016c00f87ed245a490c917885705aa0a8c14d8f6e9eef0a44856475b8eb61c02331c06b00ce1b2c35f853c8adb15b43314659927a421c7de8658927b4904932800d094210e4010801124ce105c249806900ce3ddc7d2901b1e8a07ac070893d050a411a49ec0692036019c7d280210022105c244906b00b61a6c83b90a705ba39dc0a8893ca4cf421c2868f76a3931b3c361853ca10f00347c0c5c51c8137d606a80d300424dac441d1c9000517d684384412131108e21e843f211900367c084231bea0034441927b087210f421f85f524f21cfc000872900d2007c933900b238f0a0c81245f5a38e17d4845527b9bea0034441843f00d240941429050a4f3487c728526785722132441c00d08463e0493385f50e7e00040358e610e5201ac03490210506220c804527385ee0a147f7526780d6426a913ce591b3d471e01080110a1e43be2dd84168bf718fc45b400d88463e046fa8e41244e488421c85fb0bea0e6c0358065001a43bc933926d1d1a10ec74550ef80ca487c9368e92801b01a40328ee7244201ac03292711e2a0e6c21c921f21de02342fe806700ca016c75c8ed102b6077407191c70d363c7416e84a30c7e00328e3c0651dee01942fe8ed101c6019c75c815b0372471c2e990dea4e301ac0328f1508763c32006ce1f127a0034215526d802239f4394526780d6019465c8cb1087632b2930c4dd1bc1220e00f8882a38f01a403380651d723b9c7688f171d7e0b3c0ee80930936471a1cdc06b00ce0e6a922c065210a18d2913c4c70845487e01080110dba1b6c20d4df5884601946fa85f71e3533b667685cea30f007400886dd0255421606a806900ca008482ed36b1fbb00f438344ff8b4e13fa7d1c1891fa937d62118f811bea155c21e806b0bee3e8c8314df588463e042fb8df49fab155c8534df59bea3f747ea850d214d3f560c481831fa93f763048fdc9f7b14347d14df580d600740088df5210a418c7d5c50d1e8706240954df59bea10e430086070aae3d0c82e8fa38312429a7a1c0e7000201a4033805b0042004420d84170db611ec2448493214e1ca40c481b91f7a40647d190691e86041c0f1898a9beb) (ReplayFast.packedGroup 6 0xaf40c78151070600321dfc5c3092d0e0e0818382877707ac32c438380ca0ae40ee83bb070603ac77b43bb80d2019477b82cf1dcd0e0e24d8e1e864f034c0689289000506ee06a80650042024c0dd936b0e0d06ee193809300ca06ec2468f16837706ec21c80d50186019426a88990ade264444d83ed19590c9e04680651d2506ee046809101a6019400f81bb1d0e0df414d41bb811e024c0328011037639f42468ebc86331e1c92e42bd842a0e6c133843901aa030c15e860111ad0af60328cbf210a32248428065197e0df43c042b980ca3b4210ac2150736099c0c780691f9a085401f843d0736099c0c782bd1fbe00040c78439243e0a5424882831f92322415c8780857b08541cd8267031e0a147e7429581aa030c010801109aa15bc20b4215807e10f400681510736040c21c80d50186016c07381dd042a180426a847b0922125424583bf050a0e0c79d898b2095085601f843d001a00040a8839b04ce10e406a80d30186007c10a8285052a135423d8319041a1234193869b0d3a395c84490930e52126c1e9863f05ba200c15e8665053640f2193c439041a413218cc43901aa030c26a847b00b60a1421e831907063cec19382831ff50e0e0ee80e702061a6c7a49093094648ea18cc43901aa030c26a847b050a00d4000921f0bfe1e1c92181c505063cf4644878105723cc214ac0e702a2008400885e10bee15bc07284c7082d03960ee81031c8a0394848420da43e083210ac03f087a00340a8839b0872158c0ee80e7006a14fc08180d5018601a402d84d508f60eec1df848908463cdc81181c50f06126c1e9876d0ed21dbc90a874b0fce1ff43d180df063211942318215052a16941c14423811a024c79a43bf80d2407a1ddc0d5018613540348493203d0c9e07380350022007c2ff878724860c9c04f43ad901e13f21cdc3ad001a0e6c0aa803f087a00d421f81030232019c032805b077e065444b8f810776369c2e988ad117e22c436b84d90b4e13f440688190b1a163c24d83d303c649743c3878f0e8e1fd421586e70c320c6c35843bf8c060eb21ddc03f087e428a1d6cf81007e0efc1d6839b087e00340aa82670232019c0328eb71176065410285f110721f941dd8eb7087210fc21e927900020354061806909aa170c39490251caa1a5c4e1863f21490eee10283bb12b20df490188e0877f00fc1df8f81073610fc03490251caa19044d743bf8872035406184d508f600fc1cd843f087a49e400681550002040c08c806900b61c04439883508464094306820d213e3d4424d83d301c209ac2f881eb24750e6e006922102320e6c301843901aa030c26a806b00ce14d492d85c51d6e0efc2a08547136d0e6e0ab8119087201ac0338065032a14d42e2839b117a174c938921f041a488c34448bd91663adc2a688ba8d1304640e64659859e03ac70f426f8d9e0d52133c00d00ca099c137865902aa055c77e465984de00fc03380651d5a10fc7d0426f801a04641338f6702a201943cb803f0872019c32c8ead1a7210f41378f9e8cb30034133815524c909be06a80d10186182434484d484cf01941338efe84d700ec046810303ba0714071876d0ed248543a587fd04de04c2134c1dd12860712106c0d50186004424984d51cfa1cfc106872884cf10e406a80c300d6099c07080e72492495c7a28fd70926182426a426780d6492421c921f01aa030c03580210022495c133906b09121962133c03f001a01a480d8285208e0a0c80280671f4a040c0359257006a01943cb843900b6024c24d83d304ce1e1c66f905b04d23f5c06f81dd137a09ac917426981aa034c0618609076a13542e1831506fa3222133c0671f4a01a480d80d30186016c3a385fb04d2099c81c9211056207740f483151fae0ed482d489d83ba17d6081925c81cb07ac92e403f80d6419401f80e5001a01ac2fa904f01ca01ac0348859850a4082306c0210022122486f8db7082d18162e08f6e8c0717f472041c381aa030c0c78609038517d642c806b00ca199c08c843901aa030c0108011113a180c2fa84d50c1a105c20c86050a261b2c31b860b85721fb2301c3bd2456180c305489d8b8601ac032866719120df40698e7a8c170ef403580650cce034c915860b0e520df473d485980d6398201fc03f00d63f8208dc387244d00fe01f81dd00ce01ac7d7403f81ca003421c80d50186046c26a803f10b222f44d185c3113926f690a810301be09a43a549a38232261e39181d6917b0354061843909aa01ac24a8e61113b01ac0328667191201ac4de485980d601a4810403f807e10e406a80c30236135423d80e5001a00d4035806900ce21647ca8f33020607144d1876c90b303940359241050a0a0c42c904f0572402242cc7270e4a01ac03286670fda1e047fe45ff8206216201fc0e50e4e1c94390806b00ca199c06980c3248200fc2ff83b9246917fe939806b1139046e072800d02361e842ff815f00d601a403389871f2a040c45e498780d601943338283130e131c2de873f24d926463008f42930f01ac008801f19f236d22ffc00d023233d4072800d01ce00d43cf924300d6019433387250e4e17fc04f82a324821e043f69273113b3fbc1418ffc8fdb004452f478181a6030c1dc83148bff01ac7a5411b8bc20394006815f01ce0852072c06b00ca199c00680670022)))) (q (q (ReplayFast.packedGroup 6 0x36a276fc6e907121cca76dc3e526d134f62e1886b10e6203c41a8d3c9daf1bcc2994bfb8a8e2fea3eac7d51a353b3e25982ed1d393b2e9b48ec987ca0f5c88d424d849a08fc31b4e9d854200b49b4481d8dc2150c40e8e9c9c2f385c4474ebf89d200ba75ec6cb0d7e14ca75dc405222d3ace43586fc8f471b843d188509d5721ac3804ea98c363a9637686509d3b13647f94e9189d21b42747c53d0a6605042bf4e8b89b23a2c68d4e8d8a7e14d2745d12b09f93a26274814b1b353a1e6d7886a9d0b052c27481169d0717249134e7780b2097a735c01904bd398e35987289cb3007c06982a09cab0c341644de78db2379a727c0d70465392e72c86fa8ce3185c34086709c8b034c0174e379a6e42c270bd2c11b3d383636986d7163938160f780dc9beb1fcc6dac86b1b3d36464358d5491e300344784d758dc243126b6d1d90591258600689609abb1b546ae4d6b85da1a7a6aec6730c2a36426adc6e11a4934fe978870099c71b843728ada99bf0d847184c7b8a82150c57f4c5f8a8615144fb4c5d91324872401c49f10050bfe16682fe96bb16f48c44a5f8aa2464a4e1c6e91c0926f60f08b5c93470184735499181ce385a2c6c0950b19262e29f91f08bf701842fd49438b4e43f2470c6732279235e36e916c8853128c214486585ca398a2c8c5a50b2121860968864834703f40d1485f85b22182019c03310bd22f62dc8ff8857307ec15c48b38e82432244dc6731c9d215e1c4914281bf017c06f484b81c2215a078c0f110951eb60478711012635b48898d6b0122357498d8d5b0ba235d436286bd0f59226600f80d305420074068916b240e019c03284db08c2041c035866700421c4406a93690e0e126c92280690b8e0b3c0f18003248e493c92f83a08b2b07ec2ca48978ab63d5a054c73b0151219e33e90fe8f73011c3dc480d86ba42aa3f6c55919751f9e25c82ed01b91eb631f865b121d1e8e96086fc8f0708f413b4781a06605aa3b7c56b09be37823a5c5670a691a76129867b1be11a5e171827c8cb320f43d646418052005412f4619847a09ea306c6cd0cad182e36783508c0f46cc03c46038762392a300c4b90bff08042ef45f78476465a2f8d06b20ee199481c45998b72144a2cbc6f50c3619422cac1150b29163603280ed18b912560bd8457236d11962d8846389be16721cdc6d111120c9e311802e842b1b8410a4319822a16648b442dd867a346215cc4b10b2e177a15bc11125090a5607d8233062a099e2de837d1b0d0836084833919c507ae379865083870b8c13c40e58cf218aa04fc6e30c2645c437e405b8c261bf4431886a807f22cc03580670a8622ec29a85c51d6d0036033803f013e0034072843f1f6100360338065013e136c133803f0872003402d8c8f03863a9a02dc439087a0adc033806509b6070c7c6400d80b60a5404f803f001a046410281eb212e071421c843d00ce019426d820d1f5907162e181d681cb01940338eb880b7027c01f806700ca016c21e8eb880b7099c14a925900ce019404f84db007e003421c80d501a6030c034805b003e0ae47548ea701ca3abc26a820d08f612247418eb30076126c1e981c50ed21f9c231858124463a9443382d505423aaa15cc06700d23e5c14182851f26182c7cd4295813e099c01f800d087207ac21e8295056e1804303806700ca136c39442b780ce487c69f42958bee18240338295056e07847d942b780ce3e3214ac60900ce3e3421e843900ce0a547d6806700ca136c1068f22852b057c0738725006a18042f0806700ca136c0348c7b18be11ec15187810fda0a5414282871f1d0a5621e8067004200447068f9883d7019c032809f1d710396069806700ca007c048808d1d560adc741409f852a000404f839b04ce10e407281c30c121b7436c857e81cb027c006829502aa225c01f843d06320e6c081811908720354061806901ca13547bc857f1d6e3f7c80f81eb0942039c1428e1f209a0b7434d909281cb003414a8155007e10f418c839b0bc217dc7ef80e701c90a5618c809f07360034133829502a60c9c30482b8864f046421c8327070718142bf4327870610e436c83268857170428b43bb8b4e136427e43198872487c1cd8267001a0c6414a8155064e0e0e0328df50b0d0c9e03281c31da10c660068153052b027c44f426b90d609a62d384d9075908568be8730816f1d041b4409f801a099c1cd8215013e02dc1358439031e054414a847b04d10af671b85f284d30194768803b020609a2135c327087201941068e92816f10e41cd809f09120a5204fc2150736099c0c78151001a040c01f843901aa030c03282bd013e0ae40ee80b709aa11ec246826b1d16250c2b6426b8872035406184d5091a11ec0ee810300ca010c18c9243038a3a4a0ddc6b90d6614f205bc151031e06ec15c81030bc217dc21583cf00860e0c0ee806508f6123413580b7094231ec748426b80d2019402d83bb1db609ac74443bb83ba040c034806501d631ec74283bb1d2110ae0ee806900ca3b7c7788f0b059e03ac2508e1e870703540108472813f00fc1cd821503760af4133818f02a2003408180d300d2019402d801f07063b2c7718f071dea07741e7804301d60c6492187470bf608dc7768ed705360a8c15a809f1d1d0ade15b829a8847096431c4383807e099c1cd82150376) (q (ReplayFast.packedGroup 6 0x19cc54d50098df638268618e08988f1ce499041c5a012311a056c0ad0389097604d825ca65716ac2d28c408ff701dc3fd8938a653156c6c64def9bde1cd2993c7390dda4c8e1ad8708a6431bbc2ad91268e1b1594386531f8b562a4a988c68114e54c3e30a866aa61b1efc42253098b561694589530581ea075a980c26d0c854bfe0b7817503a14bee00b802902554be689b89f4a5ef0fc482652f587e22bc23fbcdaf0fee110a3fdc8430ff6110a876c0f501112a362a090ec8afb15f48a3442388462a32798c6d51e614bc629b8539096a177a977c1d103a6013c09552ed85e2466a975d11b00b20962974c54f17ed4b9e06c84d4a5cb152457b52e38da6356a7eac20f1faa1c52970c73904054b7e2588e10a5bb139c36845838b061e8a463c20f118d45362a0914ca5b30fb42a0913b07754b5e02981d4a5ab16dc6e652d387da3eb2968c9b9223545de02c9177082d4b3e11e8656a59b170c6e652cb8b5a16ac58152c78fe6223439b52bd89ca1b4295dc4b108e54ade2e285eaa56b186c95549938de6264a959c1eb25630bc413b5249a492356a955c43103d5306610783aa98173064605514d89b20fb495583bb08be203c944914ca55b136422f854125570fb427e84831012204a954d2a90cfa19d453152a996ea19dc52e511fa23e1bea93dd27b0cfa19d454d527b982619dc5414c29985249ec52952a7828e21f2605d2a70b5a169460552a7981a16a461c426984d249227d7c6db1f5d207622f881ca493492433a867715091d9626c8764a54b4a9433a8677150d4a96611867d15614a8e2e48a6c97fb2ff450d529d8a86151c2a58a16a537187c12c5297a22614ca94ac5c3003202b42088f0e97fb15142a48bfc9457311c2a68bf88eb7311c2a88a2a8a031d6c28050eb82d643aa62bc5ab0b4e315a5a9cb5317754a4e3718b4298f70bf41d34ba197422bfc599854116392e865d08c7b0a9a2bca5d0caf70a8e2c525a9c54d174128a65a989b517a1286e5198a1b0a8228a27cacb31166a2ccc7ca8214915300344544e8b8b4e3a2a5cdc6e10dca1b8c5cd528d8a9a279a944cb470b922c9a943c55315ed1f662e081250fb23e9c0ea528381a2177c331528183e6074293ec6d31a7d49ee33e8b0ca4f316b42d28b04a4eb03040658233197949ce04b809503a949c611981d29def444c7088ef70a7903be0e881d501de08ca787cf0f092d49b6170829aa4cf16a4543526587ce00ba85fc87b103242fa92fc40d24bb0f5c239525ba4b619d433b8a90a4b72b0c33e8c34943b15442a69137143949668a58730a4af495c33a8677151d495e560867d186542ae09290aaa4932a9c33e8c1aa3b7476c39952478b82488626e92208b07367c6fa8869216e160c84252458c3618e2920c3d708ed48ee37191f0a46b16b42d28c1aa45719ec04f52238ab61dda910c55b0a214846171869ea40f481c2d485a51849481e62b85ad1839480e5c58bcb0712318a62cc6f50c461b42613cb070b522c820b4c07702d1307e61385a50b5a307a613cc270b5231625d6cbad175e16a45e24bad8b4a16b45d652018cee2a8a8f8c6d31a4946ce29f8cbaa23b447437d51a587d243f28d1d0c30df5465e02b84188f471e8c7be51938dc21b8c618439b8de60e6a538c67314e128de2ae8a368bd30e248c985e90bc60ea444a9142a3270e248588f0510d2179485b9142a313319c2d68c2ca303016402a8516a2fb0bf486e4c11987616a460851718d023df48d18e64a2db31042d48c16981f19d43398c0ea27b129c7084a939526169454a47598eb21bf2895c693043d43fe88f8d54a1fb19cc72991389f3f0bdc7cf50ef8cf61fca876c3f1131e44e2867c3f111c2263e4c78842a193441c89c50c78b4e16bc58250ab844e075a853c54107e213f284bc5a70b5e307a844c8370fc1421e02c841aa10b1a043738730a09b13647d6504b87e636ba81ec253218940462d385ab164130662d385af0b563062804c5a70b563162801c543171d29c633b8a709ffb1b0c36686509ff7184c37190c49ff319cc33b8a4e9fe7150c5974d718c7618dc2088d709fdf1bd41a84fd58fca480a7e7c56910b53ef6366911a9f6713948194faf8dee43b27d6c6d7218d3eae37b81470a6d3e8e37b814711d93e7e10283aa9f372d243408b409f331bcc21885329eaf3d5c5774f97a402295a7cacb350d022cba7c9c3e51e753e3e2bb91469f071b8c37e4f818fde211c7be44238ce6108a1f2c02d00320f927bec6170d0219a2614c6770cea291a55bc0ff06292a3655b867b0cf22a3255bcab70cfa30a2211c6770cea2a221f2c3e507ae108a7b7c2f705813d8e33a867317613d5e3408ae8984319d43398c209e9319d43398c2a9b2336bc6c84f4387ca189279dc4a708e53cce33c809e9b7f36fc28144af87ba12bc2394f318c2a19cc791d1070c593c5e30a867323013c4e30d86f30da11e063c085349e2304840174f0f897a4da26a1c5bf081e350a6f3c3791bcd3c2e36986d5167538de1c08e3692db00344b6496b801a25aa783c00d12893c161c48e3692cf00344b34f018da6246a77bc0d9029d3bd6014802b0542036c9b44e9d81ae036474e4ef383f20e72778c0f901093bb60158019025534f62a18d3d0e013bae71f916903a93ba629986cb03d5347e3398d1e9dc7051c3a54ee186d2) (ReplayFast.packedGroup 6 0x31861c392e897c3267c12686f30c36014c05880a7082e0f543288bd18d2213525e4cb4f17a230f439785c920fe40ec3328bc8969f08542e28b4e97ab090429193110d462d6e1b08b5b20b5148e29190608d4728ac0e28f010d461a9c5ea8c5309b2318a5eac7011a4a21ac33b880f18a20eec6304bc1963e0eec5954b5b9fd60e1c5e08b5b17aa26145f04feb974230f42e2872f169f41845a74c3d82364e925a7cb77169d2f2e5e58ed31fee3faa5e2c4df27011406913850117722f142e48b1498773eb433b8b4497830e1c5e04bc5987a1a0461d4bb98e0221ac40791d3042a2ee458a83bb070e2f125dcc5c9241e0e1c5dc4f01838a3c0463c93bb18a53c0636987011e0221aa0e2d32b03893c0640784fd0fe619dc6284961818e03141ce494592c225b4780800d128a25944b189670b563e1e1c38f86a77719dc7d653a3867214e29d0ce1702363d5a7cacf9527461fca126c24d133d148e28d852304854dd62f89065203641dc31f8abc8eb30e1c3ac5311a54e15fa92fc6f71d21418e831821497fb0c7c5fe516380d2034c9ba51519d12454446b499f80a6267a83ac3390da1418e08d9062a0db1bdc0a392f10a72036421b50698a56147c3685063a62229d2830c4e5270141664eb8a1aa0932acc2e48aa897974e845e5424d849a371c822c4a724bd410e85290810e5e428a81bc4ad09a93eee37b841707aa2e9c2994bfd864200ba17fc4ab09a9093612682bb04aa029c058837d0db60bfc5fe8fbaa0334124781828520393eee89b83690f72135406d8279272d3676178827885ff1b6c1be824d05762ff415a8255014e02c46c782fe97fb1cfc6c3869f142f458c00142ff80a6105c1ea911905fe15fc26a80d909562ff250aca17142a15445f84a178a96150c50b4d03a08242041b78fc285ff014c20b83d52232135406d80d9093212b42558279073a4e046ce800322d20d8419188891a063eec5a98a2b05fe0e2e83b872f20b50bfe80c9069206e41d4822906320b20e2c17f4fbb9f7640d4833904320c2405c836907103ce0bfa681c3610a56340c83b906b20ca40e482382ff20354dde25c806f01ae1a525eec7310e6e1b9c1c38bdc976f2edc9bb8be4a7731a9c27e53b18c3e18da126c37d0f721b6c9d8824d276f361c9d4c3690f2d09369d485c106fa1b6c126931719114e269c480ee849b02c4053837d058209349da52e9871a2d6a5fed033029e14d250dcbfd14364ba462253b599220a825e9c1a703a12f465e9868117a14ece7ab8e1715d92ede5f28bb717ae2f8c36985ad0cea34929d8d13727514ebe33a8baea75b07f41ce53ab8b5a17aa9d4c05301624e9e20b861d0c6d4e9610a9227071a2d5e5ac868116ad3d5e7ab8aeaa74716ac2d68c16a55b19d495653a1850e0a0476e539f8352086c0e8539d85da4e6e12682a0a7330d848375083834e047410d81cc939f26544e785431375414e37b84e906421b421d2d05321060e947f253979dfe411c142901aa72b1704857802f0242144a859d39506c12d466058b5117a9403e59a90b316012ffe0eb81d5043645a2515d00f17fe28aa9cac1471f5614d4273843690fb18042ef81ff10f94e4e0a18194a7231bdc8ac426b8e022cac1358b1e974f36742bf4b5396a62e9c5e0854117a92d4e5a985470a862e92807cc0918a615046354bff8a8e150c5ff4bb597ca2ea42a38bc296ef0e1c8bf4b5196ee2ed25a7cb4f1aaa21ac40783bb1daa2d425e6cbe517be2f0c5e6826b22ad3bbe1c383709797403c7fb8eee9717015c0954b4f9daa2d3a5c1c14d1b352dde5e585c917a92da65c58b7717062da496c8b92821f043408786d0a71f032406c8232a71b1704289938b831e075a112c085044a021a9c4c1f503a14e1e0e9818303a94e161aa834d06d2050c0ba816f270745a40e653818b6e166a1f3c4e707cd4dfe9668dcd0b6e11c29bec06720b6406c7d2832b125225061c38940976b2ed45e58bc125b22e9a9bdc3871cc94de65728add15c62b7c57085c925b14dde3718bde9b0f16f46c3537580ce03441ce834aa6e7029c0e9537189da167291bc6fd1b3e4a4a70bce17246d2fee5fd8c40a6df029c162536d871245fa8b6c37d014e0c341625097a12e45b29b3c6e10daa43f427b8df494f32bf42a992f8944f2c042a9913713f1275e51385470a96275a513ca790aa6276250cca270a8e152c50c4a2797ea154c51353659772151c5d1536387e243229afc6f30ca532a629c8ca90a654d7656e935b8c2a18ba9a8cb2726a22c329accb110b522caa465c00d11954d5e146845b0cdd4d561b48350a6a718543344b6f8b4e16bc5b753518b5234929a7c2e5073d027e1f4809e97d70fcc5f552f78b4e4bda986c35f0e113e3e3788f8e855f4c34157534d912a1cca61fc6ed1f1d307660e85a70b52305260ecc3f0b5e30725f5c3f117d54d2e1f8893889930fbc49c44bb899212ec06e53498b82144a9a3c5c90bd94d163a083c8a2630ff48984ef7a5be3bda9a1c74122460f2a9a0c5a9184542fe2d490bea67f1bcc36883278c420c9a99ec6e520794cee4fa9339a26e2c6a81ec6150ce640f2725c6e11c954cde419862ca01319cc80453358a7e3632999c5591b194cc637b86528f771eec3ef4ac18cf619cc56052c98b5617243b292c9228520ce41688329c13382438050c38cf6))) (q (ReplayFast.packedGroup 6 0x4440a74aa9818e3242547c1f922d129fe2e183050f8229fc71f812304b200b430f8417223529fe2db85c3060a010c0e689bd8f8221768b487ff818a4b9a3e0c0291a211ede02c911a860b1d041bd80430db6087c18287290d8a18e43d28227045615fc044872b08ea162c82c82ab055218d42e7830b05391e9644c81d303ae025c6e4810b2516015c001847987ae00ba182c3050456089c2e185b70afe18dc6c786bf21ca11e23d0d2a51be91d7e2e29226865b383419692a51ab62cca196ce0d065a495c3af479d8a8649ec6fa40f198a603c4635475f963a2c3c594914d15fd0cb691385c924910c16021832d2176469c2e185b70e8218dc31d824d0c3a44641858417060a1a52196c0430e82170c2db86370c761a7c30e911901fe135420b830581b2015c9c1427f842e3d9474f81591eb9087e18782c8842f072475a815f1f1507260a981551d9903c663c8c09186e4ab4631404383921d041bd87b90db6010c2e087290d8a1c4410b90bb0c72362c029913d00060c1411780f10b160dec1d78635043e0b0493590e904fd0c160e487410db60dec02185c10e521c4436282171b1644f400187b9060a0ec43cb430583921d0436d837b0b821ca400186c50c72014c6c5830501e322cc07880b2860b07243a086db06f6170439487b90e0e024c00186c50c7210046c5858b21760e8c1d78635249e087c15180a705821e7c648828d202a372494885c7065a4934194885d059e1edc3e1421783921d0436d837b0086170439487b90ebe08bc18287a50f7207243a086db06f61704394822f0b0e178499285cf01220e8c1d791d50c6a171c93f924f00c208ec6d381b7024a1de41b2924d064a0e4c93582170f421e7493b87fd04e212646d947a580a21d0445983cb04b208f48d68fdc8ebf07243a086db06f6010c2e087290e221ee43cb8305075e0ec431a8587249e1d7c23081d1065a1de4395926b09b635243008107137a1cb23afc0510d8e17040db8dc90a2e096420680a704990cb638886bd0d8e17040e8850d0ef249ac88b93bd0c020cb2182c7410db60dec2e08729235a000a0d1d257060a17243af86a90dce3e1463a40438392010c0d185c30c76014c9d3479f8e820c3c16087538fd60f2223ccb8d0a650c165478aa9153a412453f41cba54a356a0d1d0bb0e820dec1d187b9012a1b6c39486c511321e5c2c586391b8e000c1d783b10c6a161c92781a303a211843bc81db09b6041c0e585e1042e1e7c3d291e50ea60694429821f0546029c1608305190640543ff421f84c633b20e5c6bd0d8e48c48bd85388347371c00191bb1b924464058829f19d9010e0e4837b0f721b6c02185bd1b0e068c944404380a207243a087b90086068c2e18417005a11e412c41a38e82068c4cf4043a64a07243a0837b0f721b6c88b8043039606dc39486c70d7a1e5c2e7821f0afe38fc015810910ba14e210fc7110d7a1b1c230837b03124bfc1b792f10a6e0804227404383921d043dc80430b86087c23cc0a7061e093214bc80f17822c7c58083ed1621010e99280510e820dec1d186db0e521c4433087970b9e11e4021829704b20a8c058830f227a18d40018707059a47541d883d10b8e074492791bb060a04042fd87c0852f0dec6e481d108c20ec414b4dc9805a00a438891692376036463bd36b00050f8e1f18470843f01446e441c9843e3fdc3dc86db18ee04940e493b698ef087c6d38ff6843f087c31d8c7704aa029c05880511fee170410f911b0d96187428b8121221131de028928297274f141b04b6996a2302c9018389172617245b44a7fa5b229fa465c8cb18f63c1a4b2c68112c92fee84b8bfb0fe621ac37e86a723261b8c8668c76a78f2a9c3408aa4a78b05f41aa53c3a3ce39029e0c1472722365c9dfc2ef04f14ef61798694928b251446553bb896a10da9d2c35506c14ba608e8116a547069c0e881f1022d3fde97480511fee4a0e10f82592477187c88d4e8f9eae474a333c66716652e7e1c08b9e96b328ac5ac4c3d98164de25f1d2a314dd2f7e35f86cb1d1e4a0a5acc1c524b649f45a44b57870e0ea252cc8750fca0e9c17e8a568cdb16dc6cf8c3d10d6171498993810b3a116c0cf866d253e2d5a336cd9f10d6213c76a92a916b219b452c4a7797c629dc5f28bdf0cee48ea7fbc21f0db60df47fb8d8725131b1488d4ff7a512187c7fb80ab016202549d2920f11e200ba884d10909a94e9605892891fee187c05580a7043e445c04a932b99821afc365928305fe3a3a941d109250600ba974c21f0c75483e2db920ea513087c88d520f89da06ac81b907fa576168281bc5b72702167423981ab22113fde10f8f018c3a446a5f0c1a90b392f4e7ab821497a33e6c5a24667a51217243408b24857f2e9c819424da06e1a7a10fc0530f72025436d824d21762f442de873f133e0df4053825505760afc0d1869f113231fc2008693005e037410f812117a5068e6e38053012a1b6c1be80b1014e0ad415d82bf082e446434f88990e0e000c2e791bb0c6a0f5404983f51906068c9778461249e0b3433384db0e5a054424d886e969f1b846aa8869216e1ccc1bf8355169d0d16151925b183e1fca191c6f3073614e432b834506452f464cf8be1081a093485d80a704aa2f447804feb8dea2ff43684f0189aa036c25486550b2e09da5e8c0a717a1) (q (ReplayFast.packedGroup 6 0x21fc17a8bc50b8a4e8217ac2f5128a072a182c721060a324a4a2cd5510ea24b63f2852e83971b4c831838722fe4f1c2e4926703950bd66aa88710ff21b4c5d682f51197356c452c67d0cee2eca43fd04503450bd6533844300ee44dc4ea42618de63a420d1c2611692068c130896b0db621fc88b90bb07d210443e0824104b2009452a88a505e921fe130807314aa383458e8aed166616ac5a08f8716890bd658e8c571876136459441a384c22d24130807324ae383429187f3111a325c17a8d8f03464e042e28bd117b9068e2918e0d16a22ca4599838703451a8e39081d68a5f0e1c63d45238a4631142d68c148a4716ac2d78c2488f316ac43f84828717352483c432d9e0e0e1c46542bf8182032c938426b813611e2130c6db057e098488b90bb192e10443e0824104b200948ba83e912da09ac10c838a84c30afc4b682610ba2010c36d87010a5e21ac439880f106a24b424b86a308221c445e08b5b065a148c12c492d9b1e496c5ac93810b8a371a297c45b057e362c38042f598ea0f9495d82f4857f01cc36d82bf222e42ec30d8c9708221f041208259003e009411e892d26be19fc8bf837f00060fa4379839b0cae14bc5a7492da176325c88b841104b2009400f82410f821b6c63a88a58e220e2a196c49707fe18dc36585a1090206ac6b842f59b1e3e4c9c042bf80e60afc2e2811b27650afe19690610ba20cb4676892d00e62514130804307ca374c5ef8d7114fe0bd427282bf06c2229217ac5d1065a33b40398945125a0f945ef8d7114fe11ac6e982611486132c17a867f16ed2f7e25388028a031b2c35f861f057e14f40b88bde865b0cb41308c750ba2010c25e849722ea0fa403982191a0e2d6c2bf85010bbe07ec9bb938717731c8434f4b5ba0a23d4415582a7201629fc820450180e61744021826118ea0cb424b83e91a0e43a494a8b5b057e3a2437b84d70d961b3c5dc86370cfe096434f823d0e424e141bf8a8f1fda14025adc39916b5341e6aa886b101e418c74f8e8f14d90cb60398c0b06592f0654f8ab50b564adc83046a38ba2010c5e0849707d21a8c6834bc18ba2010c1f28f0f07d22f0217ac92d09ca34ec15f81a90732186417a80dc9d3f1c0443490b710d6203c8318e8f154a4f1c9bd4e8f8776172454a4e3d870e0dca6e3c70110d61b4c7ca4db394d616ac5374d0f83a6492c0ea4d07953e0eec5554bd797262bba5eac0c1019a0c5253bc0c301a60c52401c4730c3a370a130cd0714ee09840398d070ba2010c5eb80ff062a0b8c16580cd089e000c36d849721d210441ff83e9128a097423d8bcd036a1d346878259100609aa130c0731a0e2f5c07f831505c60b2c066844f04ba09845e681b50e9a0bdc6aa88750fca0eac10285d10086125c874841107fe0fa40018073128a11ec36d8d0f04b22f54401c523213e426482090a5204a0f4c332863f10052f563e080030bbe45a482181cd0afe2f540c493749a1f18dc6b886cb0c3e36cc0d58d0e9b67177c5ef4bd78e022f5c22d8d8b90d6213c6abcb43168e295c30b82911aad3526845872f211d2f5e17b82611aaa21d43f2931897a70d34953836897270e0456d42619a0e098453bd1172176186c2088259047a1d4e34d935e871713941cd426180e609845eb8bc30b5629da130c75300e609841c5906084c301cc12e844f0e9a098407d823305720e2e2e28bd28573410c0c7838b20e5098604d80730ea61c4412e8f071a0e06d4227874d00861b6c24480ff0c76446c9b087c104821b2c35f826100aa073415c904317a63a3c2bf8b930e5e41da688c6db19111d4e3a98d0780e60c12676c1ab26e12f36170829c979313948b2475380e63c1c0da844f0e9a174402192950bbe1d4c24b83ff01fe1a6c18a91bf019a0b8c5e4861b26bd2f261f48bcd179241bc859836897933c1c5e48bfd26211e863948d0703a5167e037859e836b036c0da479d8da628ac3ce87a08ba31c7c2e085bd0b8617446498c97a22e45dc85d4225809a0892649c24d187b469c34f432d96b230f41c3832c85170bf41454c9192da3c1c4b5800d23a60e24495474d81ae472a2e8c0730b7a170c182444f92c238f2182c0ff192509768d38c96836b032418a407380861b6c1bd874100e616f41178d8703a6075c12e928b254101ce3a0837b0746010c36d81b50b821ca4388830505460c3c10f91df058a095c12a800307924c6c15085d11dea089422d91131d3a129c91482cb0e9a45a431a844f0ef6177c25187ad24de01cc3e143058e821b6c1bd85c10e521c4412e8227045608740448475060a18d4197800318eb129c3a9c3e526d10cbe13191a1054e173a182c30b23ae0cbc001425d8db60dec39486c50f4a1d4c31c41b58e820dec02186db060a06d4394871104ba0c3c8ef82c500060f2474e8ef5044e3baa12ec753044e08742bf825d147e1cac31a847520b20a9c635c5cf14ff08fc14f425d8e221af436383130616475c001911304ba12c4299475386f6074c0eb8dc9109906d6182837b0086170c3a9822b036a0c3c12a93b5058906d63a9822b0b861d041268753044e0c140da85c30b460ef41da8a7f20b2286c94e8c6a94ff4c542bf90f084831b3412092ea8ea70c143a0837b008629fc18782550ea60b12635c6d304a20bdc50c927b05221ef2629c1cd032a07dc8b44c0983ee) (ReplayFast.packedGroup 6 0x1c4408e8a8f0c670364280ce110005072e0e581a306fa010c36d85010e7e08a42b1860f0bb21e82280c04300e6068c0e5837d0cda095412b850122361b3435f861d0c660b141848fc107ca45641cc905b0fb21204907802f12da0e1c78347d998160a5c1c3937887cb0d841f28d0e8c67026472c82a1005e031c907932a8a03010c0d181cb06fa19b412a86db0c66370c2c182c50eea3f047ee8c8887370d8437b81470a7248c49c541cb839601cc2de85b70b46068c1be80430f02095c12a829726f21744188839b03460c4488d861d171a0bfc280439b9b1e0e6c1cc838720b51e060d1837d008619b69d881b888eb0034648896512cd045e08e8141022d072e0e58f0108e90a5e51582971d551746162858395520a8223ac0730086068c1be81cb07b20d8488d84658b7a16dc38f86cb0d9a41b46498189031e0c247e081cd07cb3bcc95343d9858e0b2431c83090c3e0a821d5c6f725b90a3e08e828e839701cc1b085bd0e3e068c0e5801907b2324c188839b85fe3eea0e5c1a306fa010c0e5432da016471c78c429f962a0eec59041cb882e005c12b81b9858e0b2418482a083670494114856f0c1e07342ca8512834706cc88b81b9217601640d185d100e6010c36d87c104b2090400f802510fe14fc1f2839a837306cc88b90bb034645dc2638ba08367072c26381b916921b6c0e5873f034614fc2e881b300e60cb40dcc1cb098e068c0dc8a2700e606e40e5873f034617445da8f9319ae496c369853f212e1fcc3ef829f0b8a183c102822907560bf44eb429f8da62fea0dcc1cb098e072c0d1853f0ba201cc02186db053e160c23a84df1b6e375c0dc840120fe119223ac0730ba2068c29f81cb053e1cfc33684748ebf0a44156466d9b3e0e1c43a92270fca17146dd83a88b07361c1f286c71bc111d633688a50da62ba4571858314f10a7e36d81cb0e7e068c29f85d1053e06ce3888d870ba606cc182429f853e072c0d1853f0086446c6c7863b0d7e187430f87c104b20154660853321ca17649c1429f839611d414f41b38366183a182c5d31a750a7e8bb81cb0e7e068c29f85d100e6010c182875f0f020da431b861f053e1e768028f45055240e23c0d119045245d46298057274d1d7e29f89d704520e1c333c75f0c1d0c1636993650cda22946fa85a70b522eaa0e5c1cb034614fc2e883051742068a182c40d1975072e0d181cb14562d2450e8b348397068c29f85d103960c146eb8ba0860b072c3888073034614fc36d830512d62bb452a8ba11f72137c2008413272a187c1c3852f0c6e41143ee8243178a42dc36f85c50e690c160e58073034614fc5d08fb91b6e10042098125208a2f142e283050a7e1afc30f898b27290c1629f8db7024a0da438886db0c6e090412c823d1792046c514854d0aa228120e5c073034614fc2e883051976072a182c66700e60c12333c0730346174402181cb0826100429f8781012e199c36586bf0c3e144c9ca812513151e0629f81d303aa1f64283938f086e442c3c04667937a18da1f2c6c70f4a144c112924b0f2d072e5a98c0b0f3a199c52a41a38346131c0e590bb222e016430d86db0346174402191770f820964120801f004a08f41f2887f8e360e6a350cf611d8e44bc74d439b89ba0e6a1f2cd870d7a31fc3d2912b0ca5072e0d184c70346072c92d8f931692335c36993591a7d0cb692b832c839701cc0d18f930396495c66b832d95da0e1c5948b41161e2d1422f9170839701cc0d1873f1f26072c1968cd71aaa21d43f283e50da622946ad8ae30b522b7a196c6e10da6418c2e28bc5065a19b63698a7314da29d453486750b05072e0d181cb08eb3e4c66b432f8c6a0cbc23a43e5870e45fc96183a6868b431c570432d870e45fc6148f9726a1072e03981cb14aa383460e925715da0bd649687148397068c7c98cd70dc21b4c6148d5b26a2431c60885831625068e0d182f5222e072c4b690bb0826103436d87c104820964012866d1692496c43f86d3068a21ac80742f5839625b40d185d100861a84196849701360f9478784df0a2e350c09082f4865b2d2492d832d09be145c88d863b02524a6a43fc6d315222ad42d68d3e8d43072c03981a312da17445a4840d176e496c20984010db60cb43888fb909be41142d081ab005e187c31b82430dbe1bec52c86f717ad0cb63698c1f252634920e5c1a300e61b6c0e591172176103420987c10482096400f8025065a19b638884df07350cb6196925715da2ca49038a5516660e1c29785c90fbe1f743f990b70d421cd2196cd5510ea1f94196852f1aaa21a485b838722aa29342e48a4a865b355443586d3175a290c45287f28397068c2e880730086072c206849701360f942658f0f09be145c6a18121024a02141b482f5003e01a453b825917950bd691d802e839701cc0e58a5515da0e1c29787dd216e2d045a28f9b1cc9072e0d180731aaa21a485b81cb05ea3e4c5e285c524490bd62e882f5034601cc0e584df0a2e04a40908fb90e22355443a87e5065a21fc1f284af257600bc336861f22a121fe5e285c52765072e0e589450da62eb446541cb83962f8c83142f5834601cc2e882f514aa2bb433384df070e14bc3ef87dd262642dc8228bc50b4217140cf931c8ccf495c90383870a5e1f7c3ee87f3216e1a8439986670e690bd60d183e900e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x299c128828d058119a649b89af0dc619a475949998e820c3c34f49778e820c3c89f4669926e26bc37186fd10d242dc427800d12c613144bb89bb135e0354069806b00d2019c4d886950c2e1a0484286750cd240a42e2845f23d6366c2728998926f01ac03486550cfe26ec8e9837f16a23b5449b4b5180d601a403386f500861b341aa4b4f880e445a53cc24b054129de3278d9c913b054c44e43bf81620efa539c67326a5299e339930e94b319cc89c458d840216324e2c0e313890c162d88304945316dc676473b8b66375a385c6f10e760d6c3854a27a226000a02dc6d500b5001624e800490df023c43748938daa43ba2f5c5eb11261cd250ec6d71b7d26f6186830701b9262e2d4874e92db0124041496b9c621ca2385c57b0e15259e07e928e92cb34dc37e49459eea3bf40aa8fa0919717248a148a5814e3952401c04d010d0afe04b8095057d1f7604a809b092d1f660a583508f032ff492f47718d9e365a0f5c4350d2207aa3acd279184d1a6630e8401223502962db80a48cdb4e9c31d464d8b4e41322c1c0cd1c89148e8eb800287b31b3435f834e873716dc29142698c9a1b42112c37b045e33d20d1c86b04d249ea08bc201073902969c085a119d607ec06e4073894e1352021c6f50cad00860d1837d00e6010c0108117081a160c26583d9014a1e5c1be840d07b2095412b83bf0136170436d911b19121b2c30e82c50a2e396478841178042045c88b84010b82068c1be80430db60e6c0d181172176095401091170826100430d85c106fa01cc0218323044a19b42868f5f272919b61be85d183ae11d69c78880844b44dc0104117804217040d1837d00e6010c36d822507b2095c2c181171b0e1f640438796822f010c03981a306fa0084112858307b2095412b85c10646045c8b184748b0717041b4812503ae063c28c411780e6045c0d1804306fa08941ec825500e6008419182570b8211d6857851702423c040174225804217040d1837d00861b6c20082250737361c38887a5257211dc0014225804217040d1837d00e6010c1128475003a03448b183691a1e04948b484df073511d603981a306fa008419180430b8210040e58413215e00bc09081d503ae04441cd847501b6220223acef304f20d2a1cdd38d06d1089603981a306fa008419181cb06c20e6413d937d04490c8e2e09273024a49d2112c1a300860df42e084010396104c017812103ae08943cb85d10b821b6c0d1837d0802104c02181cb005e04840ea81d703de01cc18491370529072e30f82550c6d045e23a896c81e34c6c08a86528043068c1be804301e242ec30d825500420b1408a931b26bd045634982a0804303c488b802107fe170c85d81a300e6010c36d8775022e04541b487970395045e2e1837d19121e9495c8002822b42ec3ba837d013619b485d825504ae0df41b08d0f0dea470c0178bfd210604546738c7f1f5d00860d180f12176095412b861b222e01cc36d8d8f022e0df404383690f2e361c2bf9119082e0f5401080270645045e0789117034642ec12b841707aa363c12a837d00e6010c36d81170fb2160c1628775073619b63cb8d10822f03c430d9117034642ec12b841707aa09541be80430b7a17447ad886d0d36165a078c1a306fa01cc02186db01e20da408b85c30cda095c14b80870f2e361c12a837d0d32072e2e1837d1a21045e03980f106d2068c1be80430db6072c336825704aa0a5c04387971b0e1ca49c781170d330b141508465818e393a15cc1ef22d1045e0d1837d0db6095c04387971b0e0a8c02182b11f821a644018116852f075c0e9810b1c7d045e2bf8117143617c450c41cb80e603c41b481a306fa010c2d185b70b7a15fc0e582550ba20bdc8378a1b052e1b843ac9378822f40d483390171e823bf483882d5047619943b840f181e2131c02181a3022e25ac07881cb04aa095c2e1837d08ca0b1404c82a101b60ae41df911b0c3a3b6c01781ab023a075215cc1a300860df423282c5022e25ac07881cb04aa0a8417682eb01b6035c04c82570b860ffc660802f023a380c0ea811103562d242ef8e8d057111960d180f10b860df436d88a501e2010c03981a303963f043ba82570db60ffc3ee40f18db6010c0d1837d08ca1f6407882c9058a08fc2c1446581e216f41f2c71f192503c608b81a306fa01cc02186db06121e04232863b04ae09547e087d922361b3430e896b07ca4e4407885238902483c01740f18a46232c07844658f02045c0d180730086168c2db85bd128a03c488d88cb0c3a1b3412a84652781251631d8781822e25ac0d1837d0db644643c0825704aa1dd47e0826b1fba322408b81a306fa1b6c3c08fc10eea25ac12a911904ae09ac7ee8d870a4601cc6c783110b6e03c417f8fbb11970d841cc8b6920b521fe5cf8be483970df433641178396068c1be80430f02095c12a887f058a026472c82a101b6232c1df911b0d961b3430e8edb005e06ac08b48cb83961e040d1825500860df443f82c50542031c0528e59202a026426382570b8601cc1ff8cc1005e13a41cd939690ff072c2e181a306fa1b6c43f88a5a2361b14644487f808601cc0d181cb0f021b6c263825707fe3f043ba87dd8612170c1be87dd0f2e32223eec3611a1e0f943ee809700d62ff23eec3e50d9e0e6a3ecc73f0452361c67a81d30f42) (ReplayFast.packedGroup 6 0xd471c41378a7e3b6a01ac213044a067429f81190d661ae401a8f010a7210bc27d405b885e14e201ac19d00b6062c21f822502a21b6465f8d4d1c3600d408180e9026d13ee391872501f649cc27d42138db2084c36e8ba0826f01e43b091ff0bea04dc724832507620d8227dc6b30d761b6443283bd26c24e9221fc2130db21b7421c8ba0844b067402d81751c71084e0ce822900b5067636d86dd087e13ec0ce84cd1cae131c20a419d8a7e016c08c8225032a051c21f82130c621b6436e8ba104a213ec29f805b023208940ca8067033a1acc392871d0d720d840b88f5b028a14cc25589bd07920b0416480f31c5d18c636d86d90c62150c3bacb3b04a62952318c6db0b1f2cb42aac2531499084e02d81190a7e08940ca86db028e084c2aa42dd80b22e6420d42138a7e016c08c8225032a067421f815109f61b641b081190e461b6c39286dd03ae341c70180ab042600d46568c9917321072109c6db042636c465682bb04be382c11e82851ba9084e1d186db0e4a1b7420e8415005a10e412f8213075e0b74160455584b6370227cc1470329121e33c8487101618c2109cc991aee084c6d6443f8a7e016c08c8225032a10fc36e8147159910fe29f843f0d661b6436e86b9163a14cc37285c50dfa21a485b8b1f071a455221fc43f0dba13e458a8d990bce39e227cc53f00b604641128531032910fe29f805b023208940ca871d0e46183c2f08531044a016c0a88d99197e398401a80e7087e155403c422580b608940bc8e38844b14fc35986b90a72113411244f18db6012c12f823f04b61c943dc877505890db635986b90a71089608c87230e4a1ee40eb405b80b60db42a5855102c6058408c82250dba2c521b6c16302c21b6436e836d1e4e2c721b6c119044b1b647b2822f044a1f1c64a405b80b61b644fb405b8a7e1b6c36c86dd13d6317c4f889ef09f613c427c854713ce27e47b086e10b8a174c4f68eb513e6367c913805b10d6206c1b6858e9ecb0da471c4f618d661ae47ad85329ebf08bc3074f5d891e10727adc4451cad17d60f485f49e93184c87942238e461c7411185d90c1d3d0633990c892cb1b944b249cf9e023b6c35986b9139e03724a7c6db0dba253a799c1fb1a0d3c9e36c854516653c0635986b903ea07c429b4eeb8bae463a76dc6b30d72483276ac44d0f713ad635986b70862194435c8533097214e40ff869309a23ad2766c2290c1d3ad603381190e461c9493980dc9d671bd41aa4eb18a7a14dc2ac91ae8dd71bac9804e9f97c61a5c34f4e91a0363e94195905a9d1f0e0485683a7051a3dba746c6dd06fa44ca72ac25323a136be6d78d4e970f005c5c34d259a4a3632727c4310ca1391612890c496d316fc20685108f031e04017475d871a1b945b4875d1b3d36461f685af0cf236425b4c26d16d134567228d151db13916722828505063ffa722cff1050e404a6ebc05d1bad0ece38283b29be729441488b3e9baf017c0318eb09ba708f46854dc789ba36fe37b81470a7136ee36e87110b661ca26c5c727058922462e088909af331dc1eb80029a9313746bc4d3791c2151c8d14d339b4e16e42ab8d2580ae1442688c38d062e0dc2687c6d713d5259e04c82ed12cd341e392872303a133d617682a0935f1bac13689ae99db408c84a863f214133ae00c80849977094c59d4cab95a6094c5204c97850a3cda649c03700f132468f1816502b23e821a0c27d04f20d04123481786f6074a2aac767102e1552213c3d30936109a63fc4a724b931d622d859a988b00546224c57862e0dca629c091011e3c9a622c02b0831192e07c864a9877012c88d825e986707fc87142e9848a0ba413b4c278f06012c06391e8983f03bc0f881d0983b01240954c1181fe2fee226808497cb0f5c95d4be385e209f25efc14703351c36377870c97bb188421986568e631b8c340873093b7439c39a49d98e224b52412c82513b6150c4ec48258aa2152c54a45cd8b9a06948f28824912342bc28848419082224249bc615105a211c49b862c97af0de4187934497a3441494b4bcb8c7e41924b8c6e912e2450a5e0cf4918de19e461949cf8f1612a4299400f87a201140074991888211fc65549418bce07844c844638b66118a494d0170656415a109c1df0425181e07380df006a181a486c6ef0cd224a448d85510a8624344a0894b114f44dc45349418cd224a448d85510a8614fc37b8e410b8a25044e7892f226e228a4e7c389244d25064e79137117d225642b889516ad24a649486ef123524a6486801d00221be449485c512822f044538f070dee39042ac83630256486a5e0c90d128224a42e2806b00ce1d2c7834bb780d6019c495874b11452ed64798872928324a437c890d0dee23c44a08922973f0c5c8b9494191d2171433480d301a2030c035806707120e7c3a58233113e0d8c1078fd09253243437b89411252270c4ae49418dee2e7c1c08940973f392c4914b778b8234ca45acf3311692da618b83308427039c109926300f12d6e2e0912096b3008420c4b518b56150c88e490d81aa03444868e4116a2177a486c6f30dee1bbc06980d100d223a4491890d11e2159c1d0838d06ca37ca5a8c37b0d6622642db8d4a937715648fb49b782aa054c76849b18d9a1afc1a849638aca3902334c669136e00349708962935f0c5c1c08330926f)) (q (ReplayFast.packedGroup 6 0x4c40ca81b7006e0dbc693403783be040418786d91c720d84192836902a200dc734910d0ece050c03c42b182de0cfc15842c782620c3c36c8e3906c20da4036811909f104c671c86d9061e0da40c0836100660acc08081311a1a06c467f836f1a2e0cec158c2831a1104c671c86d9061e0da40ba818f06c20c940a880330566040401b805d006a37e46a380910472040c83881310f0e1d1c1e686db0dba02ac058841d1ca20f3c1e88e5b095e399a019c6d9061e00cc0a88f648067050c18782a3056200cc23f42b182861c940808251058e0c44184830f05460ac41b580370e461c9436c81d30066333c07380790ec247fc7798ce503be33841b0818902de0c946798e6919910dae04c8183139d0ac60a1872502020944163872305460ac40eb809906220c240c789ce856300cc67041a18db2128a080c3f703420ac481186db0dba04048098059098a1072080c14307ee33dc187800f0202068432e82a301c210b41b5465d8db21b740a883691c7e41b40b181551c6241e469c442d87ee10b467b447f8db20da4670442d88f60fdc0d082b120461b6418782a31e7610b423f803302a2128e1b48e24885b10b436c83691c5906861fb830f0546334c0a181a0885b054401941a580a61b6c36e81a487ef0aec6e0410186120c3c08080e701c235dc9838cce8343068401941a587ae3d720d0c6d902a23b82080cd990202050c34d86b70d660c2418782a30342194c3288069095204f40d284c5085a112c1fb8db11ca24c1c0b2803319d10fde0ec805d00720fdc15982bb1b4237146de82d9208605946dc865d00f10fde03686d907ee08f44368cf900aa3cec9c9836920da38c47168ce102be00e44c843f7854636f46698165006506961518dc1260e08f44368cf9029a00c402a81a500f21d8c9218cf7138a34820d2c1650f1506860d08fc11b81068608081430d360c241878dc1260e0ac481181a50342007c0088cf8834b330472b90351cfe378c6ff8e61064a0f3c251885f0c7e21e20d0c69b02023704158830f06124c1c811805d054613142608473027a076472b8e7f19ee39b46f1803908fe127c0d041018db604040d28e771b81069636d86dd002e0fda09ec6db0e4a0c4467391bf012a4152080c4c50926404c1588dc0801f1b641878795001e04741b4400f801e1e54084813d0db619046d4802906120c3c1ce9082801f03643ca81091a72042c6b181e30db619046d4813d00ba04040158015003a008c01487230d720c24841820110ca38d42ce8d63011e1c8c36d87250dba074c15980b11bda107423882391c4a38b400785890349420e35986bb069e09dc1418dce8f2b1e5418786d91ec941e60f892528f2b1e5435d86b90e4a1c8c95147958612007401186b30d721e9c3ca81410a7941c60f482831c860cec6ee4cdf8db2337a836c6d906d2344a833c0351a2504f61888015197e0c3c21d83090279418e01a8d08a0b3159c042413d802a021400e80230d661ae422684c108ae037409e85388147028c6435049831e06045d3ccb9006a322a278c6d906c2329a21dd1e92089050e21d8e570d6e13c4359869b0ca20c3c81a84390db61c9436c86dd0622487c20a84bd0926131c71c8369201e404c04c91bf028610e435986bb0db21b7435c8355190a2e9c1b650138db61c9436e82c72046421a807d0151f820b1a4a7c3691b2d13c621d84390e4a0c2472b894f201e005c02c82a1058d10ee36c830f054610ec02e8441087a39cc7309035064a38e41b4817d0312063c6a68d211b32040c06f8cfb221a33dc15982bb1bfe370482180910472003c736443b88721adc35986bb0e4a0c441878cbf206a1a6c27887b90112404c32882c71cc2405421d8e731f1605ec1a850458db20da46535043891a12ba81ac6d906c238e2811c02d003243d23c5c6d902a21e2c1b48d388f171b6436e815102b20da46c28e310c1215fa051c78724860364065806b0e460c24151847b092e028c42583dd01c632543c581ef1ce1404e21c872506220c2415184f10f7202140448049058e004c00c9012a02f021404480490f721c8c392818d03ad404e3dc86b70d6633dc690869b0f4e33040a286531a9a0ba401a83251ce633ec0c68d98a01f014c4a74f3da00a406c1418efe992f3cf464b8e929fef0e1c4fd4ff1a3523b427f6c67d0fe53eee120825a9f373dc468a45eb871a17aa7cbc5df0b3e03727b8c1910c953db67b88ea3050a3db27cac27906a93e4e37893229bd737ac1dd4f8b81ee06440444f8781ee02227c2c017005a106a7b9c675217d3dbe222911a9ec319cc33d88de9e4f004c012825f1e013c5e85891292159267604a80970b82205a4bcc5bf081a1f724bac99d12f216944ba499d8b5216b44ce4f01812a026463e45998ad6166276dc6f91d6b13340104e59880e1fb22cfc711019e032c04d80970b3d376e04a80970302074a6eac6d51e2d1e660aa8f72834b1e640d2460d8d8618326d6c0cd019e1a52683c6ed1bb5315616382c91cb246fa5ccd1a314b129de1be80b1035606a40178a77232a351253bc307137a11ac3ca859a901711ac2ea859a8c6348d49a08c548beb0e1c9a68b568b0b0fcc52c44fb835a0f2a0cec19d163912de3928099012a0b1400d443f896e1612109c23d14ed06761f98b0e826f009404c8013012a43d400d4035826e) (q (ReplayFast.packedGroup 6 0x14cc29c81ff02de4a140a7820d0006235a647c6e519171b4c9794863862e218a643c83f0dd531fe1c392e31aaa392c43a85e518c131c62a88d5498c31f945ab4c4388fe194a5fdd1230e8210b25edc3611f9e0d7a5d4c4b905e62ea41008bdb17f60dec0eb8c4318c2025c9a191230dba042c1d0833b06ae307471f8d1498c30bcc1008ba917b62fec1bd81d72516352a62ec1290a1a4992621c2f304022ea45fd837b03ae0e8462e80690d76461c1ab939097f70bcc08b4be189724ef25edc81707392ea62db85bd0c012da63668321063e4b425aac67326c52b162a685cb21fd288e202863a8ec712c43b14a1b95f228565788a0387e62bca4a0c381071a2ea203cc4411282498c03c404f83a6013c0e849cf80aa4bf23e9c66b0fa60dc24e2c7390f35264633c867518e125161bc8dba8513159c144489d8a8647c243fc87f113a3b141418fca913b0a1c1408ec290ff3f1c76082851f8918b60258086855f0abc31648798b7e3732436c73f2181219639f8de490bf19e43398c1a8fd340a480682831e391ea65918a4b0d3a2c923cac3f301c91e3e2078e128f170df40e847898c4210cc328476d8dc22caa3b3d05b20720dbc7df476387ae4da2246c4a7091a38423b0c1fb22d1058e4a287611eb2058c756476182ba055c74d46a38e860dec6be465d861e0f120b6cc9102d914ae26f86e11b6e145c29f83e91731149e26e8b688a3b15746c644f98d7e35ca278c2911a21128e94f838d033e35fc725449587fa10aa23fc6cd0d7e0d3221fc90d278510ee1798e5e886f487418a418780ca11549ca417f82fe0e340c3442d86f60f22214c71f0d450b1e3c491690b6e0b1a1fbc24704f10b6e02691e8801703e4005417d82fa053c28f852b20e909c69b484730b6a1672134c64704d101e6073816500f105de0bb925280130b6c0044245848a0a820f4c2f1087d002e2268ceb21c100260f4805f06560024917920b24ee002c1384009800e00243d4436d84e246d443b436b80ca03dc06e42d781220b5c9174309891231fa163c37d014e075a159ca1b142a4a742a9854d14450ac633d8679152109de26e8eb0844b152c2a88c42834b0e1c5de4195972e0e045ed4193870e0e345aa418d8a4e1474368418782fe0e04509417f9fee280a0b6cfd31d8e05747c4414398c221fa09ed0b1172d04e65628ab50a862a7a080c15d02c605947aa40df8bba00da051cbfd1b2d01b60a680418dee14da01bc5b717c100ce01682490c6e1072007c30f006600dc0079045192a41240198ca7001f003c01b86d9061e01041b4818b0562340401a8d92808300dc6c280411c6206343254041a0ce003e01b800f0dba0c444438c1d02fe361201bc033001e1b74188830f006e0c942788041009230740b68085030e1acc35c92c480830c3c36c8037064a0d8468982a30082338401984f1014634e4036822519bd028e4e2876d242a2272020c30f0db200dc19283611a2600cc2788311008e00d466f9059087500de080803700661adc359872506121a6c02085290ca2403c13e8495067e329a020c101006e08140198309061e010405180df182232fa06fc6b30d761b6400b8277069e0da40c88cbe814701a4254813d089600cc1888309061e037c00b82770676405c225803103b200cc188830f208a323c0c981510ac604e4027805701462e3206fcc1109e20cec65340418d36040401b806900661adc35986bb0e4a1ae41888309061e19447e0900f202a09e413e8095002e08d421d8041069e321429e4041832206246478cb11bae32646508c8b0082024408180df0f0e1d1c1e783d3195a069465a4101820238e2098d0671c6104060808033197d04066518d2119461b64187803706c20cec19f82a3006a351c0808e4300be040c06f82b305761ee43c38df91b7a48fc048823905ae0a640208747079a1a6c2628f3b1cea1994733403780660c3c01b8c9d026237746e78ca320c504c61588dce806f00dc098830f006641140a384f0826300dc188830f017e01b40a181791a2600dc1878311017e01b40a181790261050e36c836920da04c601a8e3080db0814391872502f61f1c0eb4037801e1b7418782a3006e04c40368143056234e467d8195030e3072158c6d903220da20cad06d0322344a0a1c47f03223382036c06d06d904c60368033061e41146478cb102a2077409c878f0fea1a6c0a18429198501b601b80330e461acc35d87250db20c3c151806d06d20d841aa8131191e321c67d8c8b1bb6062403586b9190a3eaa098c6b30d6e0c4434d84a9089a194c0428019086d04066798d4719f63472036c0330d661aec188830f05460d442788ce11a7233ec689804917f500de01b80331daa32fa01bc033197e1ee422b836c806701b40738e39061e1b641b08037067a0cec192836902a200cc080814319261d848ff82831a62037c3f48d09036e3562036ce39061e1b641b08037067604c408082831af500de0988d991c721b641878369006e05f46a680e702020c3c36c8e3906c20da4192815103ba050c8de8c92806f00cc1598dff006601b436c830f1c720da4098810106c20b1c1588195036e0dac073803686d736241b78d52806f1b641878e3906d204041b082c705623924019806d0db20c3c71c8369026206540db803706de35ba01bc03300da1b641878e3906d2) (ReplayFast.packedGroup 6 0x2cfe3a18cac928b1d044a247898de61e220bbc1f102ed0cbe8ef832e901716c440542238ac6088a0e7c30f039d2ce62ae8dc696631bcc5ee4b27811a314a58dc4dd1a6507de0fb919e961b1b1435e8e4e95fb19cc9b344798dae11e2052c4e501492bae39c8e4690fb12e443e4a8d8b562a3256bc015241d1e9638d87a4836716f40d94a778b564b6201fc53f007d07260ab81c893eb1c445e4421f86f2087a4a1c5b7273d24662f0931e9227169c95647658b4e1d9241cc31f18b10f7e1ea83df0a2d1f262228b8c8f6b01548a2468f830a4572247c05307ae123c20c460b83f238ba2e5c6c10c1513f60f6872f0d1d0b660948121064d0846177827c841716b41f985431b5d08265ab930318e1081e5a3820b15d60e1c1058aeb0f922d1410382092321081e3e48b45107208241058aeb040e2cc42a18551163627d46a48ad7255e2592104c7c9168a082c48c8d09168e1f245a289191aaa21ac9898839040e2cc44a18b1b0b5613f459c820b15d6082410889130b96172459384e50b6e1674449819f070e38f46d1917f06360b643da494384162bac1038b31041e4be248ac6d30bdb16b433c87f289fb246427e8b3f122a21a485b82071662082c575820f13ea44dc58d8d0d1286203c98987c9168a2d1c41c80210ace294c7d58ad7255e232c59385b70bd9294e26b86cb1bb113f61038b3104162bac10789f5226e2c6c6868943101e24643e48b45222e1bcc41c802107d210c42b384fd09ae14ca4a1c9190f922d144358ce09233082c57582071662083c4fa87c91a262d1248ac7c922ae2d12417ce870e011f8e2ad816f0f351f2639c885b26422c6c1038b310f922c342d6882f0db2082c57589150fc62c9c26c856515fa0fb427e880f106215a466185f2922b1f24586932116361b5c1038b310b5a082c6648aea8fc716dc38890d518511f263e4932116351f261018afd0f922ce44178207166216ac1f887e30cf6294c1be89d9164e2d1c479c3bb0b9244ea3f1c7c91672080c57e83f1040e2cc42d586d5105e1fbc7d6882d0d5618aa3e4c82f040e2cc41058aeb122a24641ed89f5041e103458d85ab168e0e1c1d488f30fc51036206869922361b2c30f842b1a863c42198c7c9066120be1038b3125c22bf42a78541267517b65cf859c871709e47e093b0841717b42e2837b0e8220bc1038b31122a246467d820b168a2d1c2e48b270e22139483085b70b3a48e459c894314a60c3c4a28b1b1a0219e458680b11a8a11b453b821f098a005c02a805915fa33d41508e0307e20bac113857f0715340641792e2928748e459c8b470da619ec6ad420b8bda0dec1038b31168e172410545ed92862d1440689f524262b5c5a386e90bd9250e67d894314a620bc3698d011a7e352e37c80209a0333ec4a186d314a61d044178d01161a26a469fcb390cf634fa680c20716621b4c529867d0ead33ee1038b3119f62bf49708d011689250e5a38d4b168a20bc1038b311286484c3748ad69a972d1c417820716621b844a14d47847e33d2698c30f265e087a693c5c10fd933ee1038b310a9a153c67d8b448f071bb475491c121760bc43c148398b8a2d1c37088389a2f0dec3a08dba98c30df46e64839907227d41ed8b451a1a31841038b311a27150c99c4d0d840e2cc42d5933898c33184684caeb1a122d1a630c83913ea081c5988b47101a43fc5a24943933219fc92c4839907217b64178b47040e2cc42f68b450aa243fa417c74106f6081c59885ab0b4a2c6c6dd8b268bdb081c3a08b310dde484c8938ad70a7e156c58d85ed06f60e3418b873512e222340a9880f13b2250c59345ed840e2cc42d585ed105e42dc1c687349073081c5988aeb041e2d1c686873910b6156c58d8cff18c220e2686caeb040e2cc45a38b450aa234261c38e4a9a03150c2a8933a883f0df420f4cff841e151490c4cfb901a27d2351c74306f637ec3514cf38ade2dda675c6f308623ba2674c5af2095339621886f309ba14ca658c6d31be932b62de8f5e994312b421d4207898e2c342668afd168e081c4fa8755168a328429f856f195a2c6a650c755168a32c410389f519421cfc7664ccf99263782103c20715d6333c6724207840e33a2317c6d50c2619e4883862e99d32cfc6728b47098e2c342668afd0df2154c6aa886b004220f459c89178c2618ba103c63d099a081c672420b93b22c9a103cb47070e2bf448989170dc2154c725917f0df6129443a87e523224c64105820705a63c92672c755168932c62668cb115f933866aa8b46999f133457e8ccf196316e42dd85b11636151c89e8cb0999f2d1c650873f045e183c29f8d5510e21fe437c84cd15fa0dec0108b39098e2c341f78d9108862c6c0008864999314fc2b482bd1987083c4fa48658dba2192658cb471aaa21ac4078cb1098e2c32658ccb10776335c5934cb5a6062d5a658c3ed099a2bf2656cd9100422ce2650cca1099a131c5868755168a174c5938b470b521b840108b390cf247c2650c4cd15fa1d545a285530a8e4cea32ec3790e8219721a9c353029d32760c5808894eb19cc33d8a749933185c340864297e71b5436b8bf2992b16fc28847b581221ed2649d0eb0c1d03ee07d8232992314e40848ca887ef1c448e643db8e723f3a106c34f06a20bbc1fb416f89ba36342888057083200ac1ed83d707aa)))) (q (q (ReplayFast.packedGroup 6 0x4b844544157801a034c00f8359238903560ab801e81a319e44c540c38d9e3262035c74306f648f2034c7411d19007e00f88f0807f171459f401f899a15e403484cd121a007c2d18669117626ec06188ad116200fc45f85c921fd01a603584cd121a0074008815106ca26ec09580c311fe19a406a80d11246177c2e480691d41030e2db801e80d71334486801f0b4619a403585b70336246c0a88011003a26ec0958f67040a23dc06188e880d701ac44f419b81aa03442ef85ca8187150c105406b81a6089c0cd401f803e13343a5401f81a6007c1138205099a19a421c891b00d622b445f80c30b8a17243318bb7116213941cf40c38dc22d42035c8f7099a19a448d801f040a01ac033843f12461b845a885c50b92198c061893280d3034c035806900ce09ba331c0d300d601a403385c504df172c37b8d9b076209ba21fc4cd0cd216ac48d8551003e0814105cbb52161030e272890d0a79007e2668669003a004400f820b02560d947b388bb115a228c01f80c3117d0e7e03580670a7a1bcc3ae88b6818742c4435881b01a60dec035806703a2067c3b288b109ca1d744e188b70b8a24f200fc4cd0af2133400e8011025610fc069837b03ae004444c80c300d2007c3a084c524721ca4059825f001e3e6c03480670d761acc1a8415d80d23a647b541579d6e17144b188f081a7007c008815700d2019406180d3062a096468a415791a2034c1cf88b51132034400782950cc624a449588ab1d6e17140ae930708523a347018067114e01940ab827f00d6004400f835f04be15946c78d9a92570e7c0ae801d1c7e225c1b4492980d201947e48ed105063f32468c37d11a1198e1be8663114e083c33488d1916a003c44c8d86916b226403480650022007c68a88b519f2099a45ac8a7073e198c06880c300d201943348233041e3fc2453c8b502ba0e7c45488a706d122d63aa88ab873e0da40ae415780ce01940808ea702ae3a5a453c8a71d6d1c360e88e7d03990e7e478820b899a15e20b6c67904150576478870d02ba0e7c0b688bb115a23442dc856b0f9649847f18e5911560fa445a88b691a305741cf816d115a23c43a5c559194105b60b688f10af301ac033856718b21d2a1cfc70d1236057444f839f0cd205b6478857902d90e7e0ae88f1073e057444f88f10a8616ac03580670ace1d2c6e385c5023223421cfc205113e066e03380650ace066a0b6c06700ca08a40cd415d91e2019c032801d002205440ae84ef0256058c2af921a82bb1c3448d88f10cc6019c032892b02ba15640b6415d82a223c406980d1018601a403382330ad624bc192839f02ba24a47d0415d81a603444978325073e0194102866300d2271c0ae8ef906563b72497d16311d124ae0a8806900ce019400e8011025626540b186a10dc214fc10286fb1e0a21d449787e51a560d2a2e5c06b00d2019c2e58d9a8e1b478438680d301a20e7c006892b00d2019c74846638cc62572453c5c512c5198e6ed8f0725c225643348f07098a25242d686e1114e252c2a186fb223e21ac2e28e410cc6114488d8bdd12ad229e3708f07114e447c2e285591c81229e2a888a69bb713347834dd984564dca6ebc05725ad121e1f784869ba31b3436186c90d9e195c9768ffc9b8f019403381989b2b3a7c1368ee68ae715cc6ca4dc58c3e08f431b4dbb8a862922539ca591ba229ca6dcc37d05811efe04b8e0488cf119c63b475f8f7e1d7a4c3c725130d30ee1be82c889db012c2768ef08f0302340498f2a8c8f1bdc29c8e190d8e1b3c1d54597a15e145a1d5c3ab0f0113b68ba823d0b2e13b4323823d0096019430c8279027e097c0668d41187513b622b9175047a113470c8c3a89d71c4436884ed09d5309e03c84e71d7d13ae275802e8c8f012c12f861b1875165e02591e9018e3a048ba823d0b2e191c61d45979b72309c02591e9018e165c7404db9809647a40638e8122ea08f43248c3a8b2f08f42cb825e9b633f9c7f0863f1f9936be028825e853308ec16a82988f331e6477c47e781321f9a646c6dd1919342668490f89b2f094c52b4d9389ca14da6c8d0771796406a659c1fd03e232cc3a64d89839a46e40fb4d019a02072c4dc42af8cf60bf412982ae9aff07ec258916b00564daa560c0b11e1d2ae65608ab90cee31ba2a2c5c914ed15062a0854525ca2c522a0c9e713de15044f54d7d851a0dd22a2c54f0a8a2bca6bdc6d51e8133a62ad85268f9b0e043e68ce882d3153c0b44d6f89ba14742ae8b39023e0f542884d5b8a8613fa6acc6d31e81354e1c38d0c9a9314fc6c682b2832f0d840cb4d3f8bb201b2699c15b1d29344e179839c9a1b0ea49818d9e9a03340488d4d09a7763862680cd4104ae18ea1f1c53b07c614e2177c77105de172a051c0cd17fa028a67dc08f0b1212740b940a38dee47b4051449f893e482a674c38118ad33861c39140999342dc7324cc39f9e4c3265acf69136e3e32657c6cd04190b0e16190151a2906960d28c4c995b32d46aa4ca1921a47da64cc6c30a71065622890e91c31064e0c9819498b324348f34c538d861aec36486cf14f1049e36686c30d921b3c12580f0823f047c093802e97bb19e46744bc981fa3282144c6e719310826107820880f31bcc1444039807201e25a3c5ab214d1d7e33b875e968b07d46574ad780522b5a452c37b1149) (q (ReplayFast.packedGroup 6 0x246648c8a930b4e2a8260fd015183d2d8e5b191c098eb014402a81d698e3170472c4c5d85e20d5262cc765222d315e2de87432241202e66b84af1015310e7be85c518e9309e1e386690c1d307e13c82e30581300e26e85571a7d3006197800297ff0e1c5724bfd84f236749084bfb88162fde455814b0329016e2b3805a97e3081c33a8b0297d71bd434982750ca52fa6952854324f52f9e33a8206979307e46894bb79132235a1a7c6cd069d09063668240976b3bf47ba815f1fa52e8e31688030c750d3e35f834e96d70ffc88d48638c760ffc4314241848218da45fc999117e19721a7c35116d60d3a08fc61f023d2e7e171834096ef132c25e80dc96d737149df4b698e7e06ca5b3c67508be3e025b1c4ed08b128c610489f0944b28c42a18a2496c30fe444f45b18b621ca2059c01501652d7e1bd90aa96b7137429e4b51843a0dec2db81a9009e02cc40b40df89ca037a5a5c21d078d2cfe27285dd170529f61bc8d3094f7156467245138dba1b4438c851294b71b7438884df0da10cbe7ee832e9437349401749c38982270a50cc2f7137527f65dc89ba938f1f1c63e49c389a203724dec5c10d960b6428949bb858236bc162452d8d9614b4328446788ce31dc8fa87969373003c3a649959ff2081a4b1d15d0f2d192636586490a7925062e08d249277152c2a389e689a71b842d284d2926f2c6c2ab841924c1191e0a586469017174c7d942e78dea0b941738c428bab17542cd880b08de3cea021c273008524ce090802e801b04840064895872a0372437c4e711691f3657985a715e9199e05584188baf04bc57f457987d2138e2ab9260894716e426e8da70aae333a0abc4d902ad08b62e98d92825f04bc1bd8741045a128c2bc853f15ee175c0928b7709c61b1c64645d78aa2279a2bcc37b1602355443490b70af20e3457b88cb12c62bd22bccd5510d61d045b38b650af21c444a28c8d14b62d7c2e6c5ad112515e65b286e116c624cc269c5c9223d128e1168ba1045a2b245808d5510d242dc1c68af711962bd42db8d5510d242dc1c68af711962bd4435931309ca128a182c673126d08b60978741045a06cc5648b01071a0c1429f83650d450c1672585c5059b155c59f422d825e24d4580822f0e8208b429f8b3f0bae176426988b10cc61d2c34f422d95f2131c5798d5510d6203c402822c84df0a340e7422d94362bc41dd86790b5e2bd41378482825f2b240978b01045a0b345d29137140a154463889c310d217244b18ba2859b44dc4f3820915ed08b65648941025e2c0439f81b315ba1cfc18b85c1045a14fc26e8da724c2324c2e28971112a056c4f3422d8e7e270c65685c5040a08b2097cac90dca25045808305025e2d4c5d289c30df617142e4886b17464c4c2db8b9f1a7504be0978bf104120b3491385c50bce17243e68bef087f067c2db8d3a825f04bc2a18af6825f0c5c37290b113864db4656893b059a21ac25281e102a60824097931322b6173471e430592822b245808af915ba2bcc2de873f060a054411482cd0a7e199a166c3172162270c9b68cad127621ac43a84a526261f946888e3d26320b344374305860a2bf450c4305862e1b94858886b2626131c71e843f033e0c142bc91f0931f0df44b3c0b10b86074a4b1c38d216e49548a185c512c6315a3a8c5c90ea1258e0cf846290df03ac437495d8e8608bc21642318e8608c24acc5af1961255e5b0854b13f91a8e11789890d462cfa01fc03f244d25064ab89411695255e1c0838716d5252e36a90f2929319ec7ea493d8dba2d6a499cb650b4a2d8a0cdc20f1c6d05760ae819b14f524be41d882b14cd24ae1488d1e924733d4162401f803e0752271c5c11b6e144c28c84e309c210644918053003d24a6547842c8a2b0fa428a49239bae106248dce031f3e107a486ce09040d23fe1be80b117fd23de1be8cfc8f67090c73b470d9812307a2cac1f9250106ce2e081b319e604942b782290a2a183c02984930b2a1c322cbc2530d3a0bf442287b32151003600685968fcf00343f347bf801a1efa323c00d0c8d13ae00684ea875700341d548f1801a309a474c00d1add1ed600687b4823f003408f48d1801a3402051c00d01450b6600682d8917f00345e4460b801a182a351c00d0d451036006840c9177003462e48b7801a2da2193c00d064d22d6006933e916300345fd443b801a10ea456c00d1fd522ae0068d40915300347cb4891801a2242453c00d12cd228e00689bc873700341cd40a5801a0292135c00d04d5227e00693948977003425d4899801a2ff244bc00d2685218e0068d708ecb00344dc475f801a339a3a5c00d190519a60068c84872300341c84663801a448a06ec00d01b918a600690bc805f003401745cb801a42d22bcc5a70b5e2f9a21fc6790ce62fa21cfcfad0d4e47c2137c45b19ad03962d783f302da1a94353898f01c9085e5ee8d4e80cf152c033420b86f64b320cdc6771801057633d867314f9035606a91d082af218c31483ba81ab1d7c42240d38a8649f2054c3f30b5e3d02033cbdd1d5501965fb8beb1805007e15c81d6803b0ff464a401184e64cc2006c0d5003e15840068011240a034c8f7801e8023004400f80d5015218f497081568023066c00880d3003e203400e8897025603542b0806700ca057474c822f042d066e00f80d3101a) (ReplayFast.packedGroup 6 0xccc00683630dca1bf443593131b5d0d8e199800d13aa4cf4506433380660ccc2bc80330aa2154c00686e506c616e472c8adc86c729bc2af86770b46322a006c6e5006614fc1b186fd10d242dc4b2800d13d624ec4fc88571dbe171433f868119d627ca503c9eb0a8627ba006c6e50df217044da88a1034200344f849b58dca1bf4435883d0a7e27bc2a684dd13ce144420383e914b227c24b2c3630baf00cc199c6e50dfa21a43e2831707020ccc0ad89648af3170401985530df215e426685d68af3154437286fd10d620f429f84dd0a220fa452c8b2c86c71be41b180330af226d4503854314160e640bf8e211c46099a4dac6f906c61b944da86dd04ce0e640bf8e22936b1704505854d140a396469391a5141915e6019854b15c200cc2a885530df217042bc8eb50abd15e601985530df2175c26680330aa22b922afce59174906862bc90fc82c70e647114033840e00cc4f1816300662b1c38088750fca290417e931915b5058e2af81a10e0221cc41a837d00661be41b3816324ea00344da8ad1041e17ca4dacbd90f271314010455f8066157c569870110d6213c41e86730c2a4cdc52c8acd04a20fa45ee8aca8abf1be41b3803303420df42af8ad104122b6a0d0c033158d066e435883d0af229620b4c089236e4574982403382d23b6c01941638db638ec13340338dca1bec435931302d21be41b3819b19fa06843e08daf136a38fc019857f0c5a058c5da81f1029d00ce53f90390f26445c75d89a50066347a4dac6f906ce008453f8b4f20721e4e30c89b51be506860b486f906ce337c3c986f906ce0682680c129024222aa67ec19b0df20d9c67e8a7f14860a4481c4cfd833605a437c8cdf004218dc31d8a230c3e18742058e25073634c266fc16917271be4518ccfd0041066e0b486f906ce0df493a800d172628c40d08d010c3226d44f9819b165d2e4e37c816906fa49d40068367146206840b486f906ce340430c89b515d128c63c98020801b17040108cfd11a2101c0e5825700191e4e83784510c75157e2dc88651c821e4c71941a18afe41ba0b6c0c70622314c160416982d205b437286fb10d64c4c5188e0513e21be41b3819b165a337c2af84c715f22c5c584841507da389c0d08266946305a40b686e50df621ac98986f906ce38141be8e2f167a28c45964793973a1e5a0b4c6e50df621ac41e91d10ce605b498981690f2649f470482170b5637d4263858e8f2705b437286fb10d621d43f2883d23a20944989837d1d1d05a637286fb10d620f452c83e902da213c26e84e31a4e10ac5c981191732391c0b489e926b6279a0b4c8730f26083c0b48f051601391e57b935b160d05b637c836715ce1b9437d886b107a391c42786730c2a474452c825107d2364c0b68cdf0abe392a66fccdf1c66099a0b6ca5907d21b947258d2715ca2b7c0b68ae09c974d7456f4e4795ce4744721c2531485390643286c70f2e145c45e915c94cf0a443408a669c6f16ac5684e2f90ca155c7194e258cee19d45344bff97fe2cd2500d3131401382637286fb10d64c4c7bb8a4897271b9437d886b26262e4c702cf77149d37ee7bb89dc97271b9437d886b262620f43398a59191e0fa46d784e317263ddc5264b9394be17a45c94df59eee291a6f2d15d087a3bfa5ccc67317310e7e1f6839e9733402430a8b991bb709441f48d929bb316b46474acb9b262b2a173c2e305cd192635f86488a5b1bcc29640e58a8603926e8c3791bb1049e35d8126806708f401944a39806128a008c62300212d1607e8b4495af00ac56b47a58e321e925b5c61d16d51e060478780892b138424a40498e3606e2023c0150e361c6438880470092007a69ec5ab1a7922ee28288ba9b8f1b543a747e38dde1f8a44ec5ab11390b1e0fc82c6830f01340c3447987da11e23cfc3790f3d0e2e171838a8067005c0194a8da6d64dfa4bcc673151910364bc840c9b5f3ddc4e94d9391ee4d5c1df4d719a6e1a9c8674d6fa126427421e8f1c9a9f424484d843d1e35350683e8f03087a41ea698cc0b24f91ac667a8654883b222402b841c89e71b4c30a90fd09e61ac245ac711090222d23b1c00322261d8c29e4d2b955a16ac54b4a3f854a299a27dca3f09f51e2e09285c10f1534962b5926096a303145a84d1f934a4ac495a4bc398a22f0c7bb8a9e94d72c2c2d78b18940329ac5e149ff9402150c2a889fe9a272b442a18acc9a2316cc72c4d018862072c30d92b3134933f6203863a99e74ef40014ce7965a150c58b4c6598423192672c6bb1ba1111e29b84470a7930be5e785ab17792df633b8c2e940328042a58b7c989f313c2a18c6897033fcc58c4a259722150c5c04225844a2892667c5c1226e32b637984310ab21374648933299431b6c90e4b85a5962c542d78b0694232de42d78b8493f728444fd4bd997b22dc42d78b7c97b316b42d58b6c977f051403c4b95972a150c5c24a75818e0314064822b074222c2535ca7514d513f625284fc9423284427889d494eb13c45df4a7194ea29c45ec4c998d2619522e5d2cf0b9531268618a970cee31224d2c6f31349324e33e8675157917669b7824c825f1be409744a38bb2128a642cb690df20d942ab86a296f72dec2d48b6c916b139445a4c8385223eb43558d2e95270a4478b42218e820f141e382210cc5060e0c18189078d))) (q (ReplayFast.packedGroup 6 0x1e5a518c6f914622e4a5ccc5ad19612e4e0068ba5172642ec5cc8bd9255228925c9c00d17262e9685d8ba5039d2e4e5c98b990dca30a45d74bb58e2232825d7cb8519152e665cc837b00192eae33a8a24974b26642568104853f2c545838af707da0a7a5ccc6db262e361a5cbc0f705912e560fd80dc946b150c51a4b918dee1b4429c833d00052e3e39f85b0970f1d0c2d84b7f8a8e0eea346c68d0f1929763ae8a5c96f70bf481544eb956219cc556424f9156093c2754249849222ac066827896e722ac2754b71804a009c3124a2d8f8e06b416247bb945a117c510432b86563c0a156c2ad0f7631ea497c92f23a12dbe1218cd0950716b42d58a82944b49f45128c8a9597094c5654b6d860e18a2196d02520160cb41408ca320a103fe07f84d49583170c56047f787e21fda4bed0651bca417a032c97d00c926b636a89ac96cb2e1c44486249577054c75742b185622aea5aac6a51595190e3098642944b1b8c3728a24957730b433e8aba943b1b547a446b1a6361ac2505c1591f5126de50589b71d451cce5e68bb88cbf323c32f44f58fde28747d6882d09e90cc637487330662223a4becb5516ca312a466cc8f172d219e4be886711992d961f683f118552d561f783f118292d4e14888e295fb0f7429e45b18e2216c2565c6d51e452a4e0b28fd6946b152c51a446f945e27742ff853c814b037c23780a4950f3bfc7eb81591f4929fe36186cf25b529c666385388f331e647ce41dd818a0e820edc1db03ba11848ce84da948314842578bc49427444c654802b17a1283677b802b08ed282e8e78cb490df063432b426184c221bc0174a0183ea47f24ffc5c10b8610524dbc9b71d710cae75c832b1dcd124624888b288df11bc06e49fb839e33d44cc48bf8f5638ac1e444919e7e22fa245c491198901ce24580728d8310f481045cb8d961b042e540f981f202224efc2911a5d035612980d493bb036c92849d58daa2d524dad3bf06a1158e36b87ef105a0fc431586ab1f5908b637b8563028e08b24abc7110b6e48e244ec8ab176d215e271830919ad00ce26f803307ae1682261ce1d064e22b2240c6e30dc2313a199c41f11ee0b8453c400d801a081a0bfc5d319ae13944da400d89863b6c1998ad30986131c0068333098612040bf85630452215c5b78b7a90af168c2e9873f0c1d05fe27183e902fd120619984c3098e120436987f310d6367c56d44c389860ccc00691371c6e2b322f4cddb14b1130e2f48857098517a64ab83331a260ccc369870110d61fcc3398ad289870ccc00689dd0666255c2f4889d0cea0ccc26145e9801a2754199800d0bd2277689b8bd8913b2db42a18b708cbf400c5bf45e9866612044ab927d098732c45ca44818ce619d45b943638dfa4b046e34157901e055a199c2070902215c32f8995001a1204199865f098e44dc37286fd10d64c4c64785e9113a0d8c7bb8aac86c71b9426183628bd3003424084c7226e0ccc32f86e50dfa21ac98989dd0bd22f0a32fc481066600343729137098e277c37286fd10d242dc58b8b2d167a150c44e8f170cbe3b7a4efc6730dfa21ac427883d13af185487e8ddb23a10cce240833310af1be43c94333866629c424086e5001a44dc26386fd062e322c4358869185e13cc50043338df20ccc3c984808667120400686e5226e131c42b86fd10d6275c5e78bc7177a136419949d7909e1be45cc84c516a5215e1be90db0dca037c3ed875f083e094437e886b107a474457345798c2e1a04375448193be275c240800d12ae1cfc37286fd10d242dc435883d2582158c11485bd099a183c2e285d310ae27ec2bc8c2d11c22fb24fdc6d31882303c4c58c1693af275c4efc6f90042133424049d78902255c0068f630b7a08a42b1873f0c1e174c1a28c8e936b12bc76b4481890227ec372800d226e26d437e886b2626275c4ee85791eee2a1a4eecf771529275e37286fd10d64c4c2a189dd1eee2a0a240c00d226e27ec4eb89df090215e458344818dca1bf496086f90da6303433a898b090230e24efc00d13f644dc2a18b0313bb19d46ec49d793ae30844ee49d78a86277a4dac9fb001a44dc37286fd136a21ac2a193af13ad27ee00689fb13ab1be44ea802093f7003489b89df0af227743398b0893bf303c4eecb85191d275e36987f3113a16bc5d749d58ace4e624dacbbb175619d44bac5ad19151d26780875f0e920372240cad70b6e12044b2c8d10041255e89b800c898719cc26190fc8baf3ee44ba45798cea16bc647455f8b5e2a1a27bca490b562932261c4f719150d8e37286fd10d6213c4348b8517320c5c54984f314910cce1be80b11a79027e33a889c8067137c83f8462801b081c00689e30066154c006809f13fe13344ab409f806600342a985c1013e3964564409f8066170400685530aa2027c27183e915a605fe87e86e115b5027e5c78b650ce632b43f6809f172100361b18333001a1b9401984c30dfa21a443a90b70fca157c2bc817f18f515e64eb89e11dbe19fc34092b513bd157e019800d06c6130c37286fd10d64c4c41e855f0af219dc64784f714b237ea2bcc9dd15fa27822afc33306c627aa261c363142600346cf886b262627ea1b1c5d70066152c570833386c60ccc00686e5006614fc37c86d30b8226d437e92c10042101c261873b13da30a44c589e886c7) (q (ReplayFast.packedGroup 6 0x1af473141fd825e1d0400d81fd1c022d341d041fd897a22c2002c37b06ca0f1c1e5826313ba38042ca820103f207f477691fb04e24bbc3cb80290e5222fc6c28ded1c6a358c69c8ca71c5a373c16a80e70009055e0978741056e170c37c862704b608442758157073e38e43a0839f06f6096c00d8a750df61f3c34b82831286221c0c1843a89d7189c3bc867b09d6150c86146fb8e8227741d793bd0d3d0a0e00d82831161055e5cd86fb10d620f40ab889285071d0486985c308d612ac2cd41578c4e163c655815726122892108c74106f60d941e383cb042238042ca91fb0f2e1ca46d48dcf0506329a3bcc6271736394c5184123824602b2243ca070a96154458a443b9b7a37741418cb8856f131c09742b1805a39aa10bc779056e0742097c7410df2189c097803f105e1904818830f128a1f3c10b89dd151e266421d88b30f160d92097c03f04a204bc2708d9f112e21aa097c87f007e0944313837b0b7a08bc63a8a7d099a027409782b1112e21ac7f48b791422121a44bc83d1127474410342b18dc2367c435883d040e0ac469b8b0290ff189c417c25b007d055e37286d50cf61bec5248a4b02ae21aa3fdc67b15951ea679b863f1e951e8e83e863f203904e637e886b0df21b546458893153e04e4532815715551b3e1f88b7e8d4b37c4664883a8cbf09b459b4629996223321b1c6d306c61a9487945cd97ce2c22270cb35163e039458840a5804e0292019c5b300650076270801c822f1c448898523000612d42ff87170e32148438d82e5022e0ebc613801318220862295c6d71905145609088ba89fb170c47f41e783ce33ea16fc2df09f9140e2d9852a830f0fe40c344a383ae042c547421786f608ac05383cb0d9e0d920d9c65f24f9068629f8514809f32e470a82871b7900fe01f804f027e2cf458881a1166a039458f91370e820c3c0e7821f1d1a4c6c3e38374834300fc09f8b3d1622249c02787430b7a081c0d989f9042e019c58f81a10dbe155c25186a302de2db4314839312b9085e671821721fa0fcc58f41b38e862cf433c81b3163e0fcc2d7882f21fa14fc67183570d450dd64618634842f338c0d041dd818e07741e4403f809e00fc6cf887106f21d041878217040d0ac69ad858515e5085e89f8304807f013c09f803f1612085c1038741061e087c4a28e8d113a1f1c591913d08be1c1a10bc13f042e2cb467384d316461d0418781cf043e22743e3839f263611fa10bcd9f10d6203c117813f16122c5c2d78379061e087c2668bd7116608c43e3841515f224ec19e833b13e20fb403b887f1576140a01fc13f161204fc01f8b2d17ce2e6201fc13f161204fc5698217071a155c01f4217827e2f9c4ac8b16809f04fc027837505622c446cb8217166a16b45aa8c8a842f0dd42e68b1114ae013c10b8b6913f21e8c2668b008f470fbc2a987fa842f2c7c52b8b1107e6039449c8b351086205410b853f0a961a8c1ab89f8842f16bc1f993b9042d17566cf84c3912621aa1bac04f066a367c96086d3148e19e41ba8fb714990dd65238d9f10d620f42668a4526b6081a19acd9f10d620f472a8206809f04fc59e85cd027e1e8c5278a9708461ea4584890b0b821b746cf886b262632c42d48b2309be2d442ea8711045e0dec4588897040e2b5c1bf83350522130c1ba819f009d1ea65848b9916591e8e09f84231b3e21a485b886b107a2cdc58482070e621e8c2e2845b08be41843d445cd827e280c556897514ae2cd45dd886b0b9a2c424bac13f14062ab43708b73148e04fc5018aad09021b844ba8a4c955b2cf458486e1155a19f44ba8b2c955b2ab42d68ba494072ef450187430df22f0c6cb8bc506ca36ac49e4bc596d22ef25e1ca03027e2cf25deca03027e2cf45e18bbd12722c7c1f98b10978729945488a9f0dca085c2a384cd15012ef641688711777338c37e4a8987e60fbc5fc4a03990a04fc6cf886b107a2a2454b8939099a280c97a8b02940713245014a97961219f46588b090b5e2c5a544ca89090232c452485af148d2a2654b8a890b5e2e962118cb096e740f41034a31946237c45c04a318b1e094c6dd49578df22e823e7c37b085a43ec1e244818cf619e4523447f9b82378c1418cbe873f0dec1fb428f86fa255a0d1c5af0a8e0e7a09fd0bb1a96068c78088d1276218dc23f8a310db61be435f86cd0d960df460f8481027e0a3c1aa87cf1775120635f8ba48347352c638863b1db6352c20583e90c6e4ec436686bf16e6302c24081a296e71b6c56b85b70b3e2dca106c14b0419068e38081a31a612eee3f582c0974b052c1b48bba890312045f48c8a9717036c8b0447fa17611fa44ec37b06ae089c1e5447f9a9631c423f4629931218a23e4c6cb1a0210aa23fcba5177a0dec6a58a3108fe22741d783b5197a0dec268863b27620d3c7d387650212362223fc7c9177a352c51886f706f61d0431b84d10c764ec423f8bfd0d9a3e9c1de83551b12052c5c547c99a9625741bd86db0e8218dc268863b07920fdc22887c921ca3af25deca3106ae051c1a74bbb8d961b14657489d9a961d0431d93b117fa114c68a447f8e8218dc9d88bfd08fd104e209840111392d7e2e080150252007a367c5c116bd0986130802f0d9e10cc29e4bb789ba157437b814725e10d3e1a7863684630d5c1184bafa26e4a344f74b9386ca) (ReplayFast.packedGroup 6 0x94401f42bf871a1f4a14ac6d515f10a0e1c38adc84e31d041cf426b84ae0954017426986be1bc41b441c1a09e216478a41a19d923cea0c3c2f1068209a419b8ce48217075c0e9810b1839049e7218ae6810f15940448087018a00540a74125825e1bd489b80a4821f016402981b8814b043c313812506fa061c052803f0e820c3c02c932f1d1a1f1c10c40a5824a029437c8369024e0df436e8267171e1b1c3cb82830b32021a093c0a5024e061c1f4810f03421c440878125030e0fa4052812703421604097870110d620f452c86f906d20df42e086dd0c4e1ca426e93331b1a20e45208b3f06fa18f43589065137611a4173829520d6123c21441a18e0221ac41e8a5910e620d43ac83630cf2217c5d98c23143e30d41079346830f029430241278b824cd2092c627021e108c0528125024e081c0c385a90cca140c6cb418786c6068493e412784a6291a092c6f9021e189c12d803f06d24012052c125014a0df41bd81c1024e1be41b4862704b640147eb8e430cba083c271858e824f049437c80a506f60da4313837d04b6070438d812f0dba141c2868839030e40148378eff15261972052c125024204a4087812f0dba189c37c80a50a0e0afc1b48309066620e4135812f064e049c13843278be2081a184c1250df2189c097810f014a141c15f83690dba04a42e08e3b1072329412f8187200a411c1438efe830f049409491e9010e03040c342bf824204a436e83270d261a4418440a59ad20494087812f0c4e1be428280a5064e0da42b58027019a033c15f456b824a189c282812f014a1be4087832706d204a4092833302421b7441c8789005d0cce5868962864f048409486dd007e40c412d81230562097c11f82d9161a09cc32d916d126e2e32052c6dd025e04a40908505021e189c37c86930d220c2409283690d221a4c31382bf0562029406289610e92401482d8e43070e365a052c6910d2604a4310802d0866029470883e6857f141409285c1064e0afc2b58936864f048409486dd05b2226401788ad04e631dc9d68fee861300fc818825b02460ac453e8c77014e2252087c6dd021e1c4426f8d171f72350c0068309115a11b48984309821e3ee468b800d09be350c19382d9035621fa087c3090d9618440878333137a0b6470983e9086f14fc41983c794b2081a199c5c1098e1f7419183e906fa3d841e3894a8613170431384dd098e25d41849131066602643ee83e9206223dc4ad43339a861b74456812e86131b7426e862712ea1b442628d430996021425e85c101360c248899369025e10ac015812306662fac30683371dfe10dc8028287208d25d62628d430996021410c496b8d22196a4adcf61078e0d8a13fd26d1ad507262d48b6682c310c43798c90820309fc080895b03920584753495b820234cc74b42ad85fa0ab244fc1d7113e0752238d19908e125663e38b970111255e02e80631df5250e38f90b892772f5404c895b13a2238c49d838716f524ee5a989ca921719dc4ef4903813602642f889ca91ff47a42769183069923366a887b10589230e7e082c48147102c1fd80a30ec912c627383e70a7a12c42ef42c7858e073245dc4070f931f2488d420d8db61b2c362861d041913fe0e5802f04ae218a106c6f71132083401740a382961654051827885df172489d84fe838b0bbc0e2489f83de03ea2cac6f70b29225e77580dc90ff0c8474245738e8226a208fcd730ae61a6408f4405880a101c5c247d98d022cd23d5c6d715e51e2e573820f13e11de688d863700b20eaa1ffc3ff082222623b8c6d7162d17b636a85ec8eb7094c52246fb86fa2762355cfad0d56252a372c25309ed19961298a4a89eb1b541f884f48cbb094c4e9459586421f622afc14d03ea1dc46cd41578ab210240ab45198b8204a46eb842a881304a4204842a89d70dec1ca8b4a894f0fc4581440f803a227c20781290a31119e59985ab163910ee541855f15290f1e48385a512050ede5d78551250d0e6e37c8ba100f22e0215bcab50b562a7a14ecb350b562c7a052c0a507350a0e0558b5e84e31fac98d834c8423035c06c869483fb3cc410341c5873a1dc20abcb61112104e61be932f083d04be002800c815b40449848b14809f28d43ad4005800a04bc2e1837b009e089c1158741191a345c10890d31a8602b420180830f2e0ec400184a71af102b62e18e13037e05ac24b90e522262d6a027c005025e1be43e5913706f6013c4ce874114ea32340418b92809f04a40564005825e170c1bd80050162013c09c83b7076a4ae46a2841f21ae346411f89cf19f104e60278227000a1be41b2865c82470ac43da404f825e001405885c3102e0c3c5eb8d191a890016097804f000a043e3a090d0809f0adc1138487025e170c1bd86f90e82013c1d8810e809f1d0437c87cf0616013a087c4c50afe38cc4b5404f843a04bc00d8b76806f043c9774005856e04bc3a090d303fa09c41bf8201006e001433f91d315b607143728138800b07f4097874121a609c41bd85c30b2a036437c847b056e055c00281230c4e096c00d8a75098a255c04282831c5600b42338729009e0ebc71c404f87960624027428386f6170c3a082110ca509c61bd812f0e8207f406b829d01b21be40ab87cf01be1a6c2e182110ca61eac0168c7726d21ca473f8dff1cda098e33282068423))))) (q (q (q (ReplayFast.packedGroup 6 0x27f2088c20704a204444f886730c2a35d44fc41118df20da471c8e3b001a279445089f9022219fc0ca4111a22e016430d8beb0dea0044328865304b20f5408884e904d50afe05689eb13de0afc97085411a1e27bc05682bd015a27ac4f782bf05b647e215fcc5f057d0b6e107853f015a0b6c2b282be85b702b41078d0f13d614fc400883513ce0b6c4f4856313e21d5c2e2830713da17244fc4307823a274c4508a29040e218c148825105fa1ef216dc3ed25a611e49d5864d09ae116c2e2938113d90afe93e89f6853b18b44ac427b8ed61a5c160424fa22e42ec3c180591711092688b90bb0f0601641ea811d082d083639c86ed1985079e5ed901a83cb3c0c5058fd8832b0e1c8e94149a4261b6c3bb861b21761e0c7dd818c80f705a4085923300f61efa09fc67705220c5c15f40a3829205340a380a302124e5c09f8595116e0d4c17289c28293028c09f86f7116e0d4209fc0a320360c9408480970132022c04a809b1e8a3bfc81c906b1f7e038416a9397027e1a6c7d2907703c6041c24f413f828e042405189a5027e406c04c903905aa3bfc04a8f4501c2025c7df809b20d6018497093970d360c1c48185f10a5214c445c906f20e615440f3413f813602644e093970d3617c2051c01b021210e411e80a30c7a10c468f832512ae04fc04b8099012a026c7a28eff207241ac8328fbf01c2109c24d87f1245a443443b8fa5068e416c0f282d6827f1b6c051861b003608f468f81090f2e414c62c40a38036186474080cd047a028c88d801b0c323a04066823d230a3f0436683d9041a360c028805501ae031c6ce84cd0d3e2ee43a082331b11006e084863b0c6e42ec205801b027e3cf41a7814b049104fe00d8637217618ec084813f1a2a0cfc0ca413f853a4b84511813f21762d0431b86c50d96042436d8b9f0292033406789cb0d2a1a043f44149a17618dc00d8bfb0c75006e2608391021218dc30f90bb04f6345479e86cd061e006c936830b09a2288c31d840b099a1afc09f92e10db60b6c06e8195186605241274391821218dc30f90bb04f63cf4970836085b70b6c04c8095019603341d08c7d126a24ea16dc6370c76102c1f588aa853b0424511863b2176102c1fd813f25c218dc30f89d1186e22ac14e827b1e7a3454260847307220b6c1f5c3650d7e1b2c0a088ec87230c2c1b042db84f631e45a08695088a2744676845f18c617744e1429d8c7642ec31b840b144604fc97089d117ed0446456919a82130b6c31d86370892102c22a8e1925320a74455814102120444666429d85b618ec22a863708923864511813f25c20264011809518fa0a7447181790f390b6e16d804b072222ac229911a874f00341cdc36106390e4602580c123d211342b3917522361b2c70c8dbf02e10c760a1905a861b008c0148646860f2f2c83b42db88a60b6c2b381412236113470c42db809649a214ec63b0c6e102c16d80c111550a5e2fe82fe835305ec3254123a062048a099cdc52561046e6918d210e5102b610380ad052e276408d82a3053a04cc14881a90a460a8c17e8387205e113c81d413382661cca14bcb850f260a7418e8467170a1b846cf8869052e42dc6a992250bca2c5410384c51a6e2bda15bd0890d390a5e29181a9815a0dec08d82a303521d041fb825b1b82046c15186e5056e163a0d4c0ad0e22168c650411b815a0e6c08d8b8509ee168c2cf83a70d721c741f58357035221644cc41a981620dec1868307077a259c14b81a9072211ac62a43eb81620dec27583c50fb6228a1e2d1dd07890e9e138811a8737046c1cd80050f4a119a1cdc11b170a13dc358831d965a0ade2d58b1682372e143d2846702360adc1be85a3025e0c741cd8251083e003c056871119110c76056837d0b461c4418e8251083e003c644431d8e263fec18e848687371c4c486431d89ca051c1cd431b86fa367c6a9838710d621d410293130fca259c18d83a6856f047415b8b2c86370bdc0cf8d7d1a890ade2d5887e82371e9445d843b1b660adc1c386e10236474c2528d9f1a1a21ac43488750bca07843e9883d0fca23544698a950d0e1a041d388330606232c69584f321fa474418e831b008a0faa465cebb0041046e3d288bb023636ca45dca9d0b562aca43fc11d162d216620f8d471a891e9636c87390f4a21642d18c610e2202b242cc3f7123120ce55785ab15311f4e55885ab15351e961be84f68f131c446e647318b461c4c62187308ee31bc436c8711222e186c1ff92bc8a472b842d58ae4865f000c19791d50f2d13fe0ed8586823b1b6c058811d09fe435c36287a5223513fe38b81aa8723170c1c8859a8357170c1be8dcd0f2504765b581ab023a13fa0d5c5c306fa1b6c04d902d0a46322208ec77116d61e4c10d86b10162170c1be811d03aa06ac4668ac121be000c6e647718d6202c42e1837d0f2637344ec92b916d6000c9b484c7271d1d6e74e916a8e9302c410f46b185da0c3c6a242eda7360bb44cc469189b225e2306c6a70ea1140628087288c0b22ec01045999bd6232a156c3870559163611785bd06f6087c63a8a7c8ad7081c470875a8327050c09781928a0f03d464e45058daa1dc2281c553090e1f2c58044698b1a2ea2214c74b012a2ea21dbc8b1045603721a0c25b0eea3702199cc7504b10c9e37c83b717410c26290878285cf) (q (ReplayFast.packedGroup 6 0x45d412b82551332124410c867f1c2e171482983ab06720982124c149166601e459a8d9f10e203541878379165a081c4bb8304834727bc03c80d50346052406a8079061e1d044cc867f0f9e079e0a48b3306fe474c59a41a3861e1d0444e414980f205240d192e101aa01e41bc815103ce453c14f829d04910a7e30c876b039d092606a807903464b8457b807703ce453c5978ad104da05443a085c71dca3a342a041e7a5c22bdc03b81510c9601e40d18b2f0e82484c6ca8ad083474b8457b80d500f2233c3bb835906ba14fc04f820700ee488c0568b150346092459641a38ce61fda03cc20700f22bdc14f8b33055a2c1c33a81e703462c520f3c29f120e079c3028b2c83cf0a7c59981e7024a2cba156c29f166601e410381e7165e2bdc06a811d064e2cb409280ad1ae22c5214fc07915ee081c06a81e7165e1ddc29f829f06fa04744ec8b2d164219cc91192f716290a7e06a81e7165e0df44ec846b040e2c1c59087590cea079c59787770a7e01e457b83ed209901e61038079165a19cc30a80d503ce2cbc59a92e116661b846cf8d75069e21ac12883e9107a213c14f8d93160d0a7e3ca8125162901e60f38b2f01aa241c0e588d11a3e4b840a584e9014601e41b441e783ce2ccc59a8ae508e6081a0f3cae525c2079c39c86f1224e14fc5ff873901aa2cd437382070d0239948ed888d05ee0df44ec880f0d3e2164990829e83cf1ce431e8ad11d3e09b40f34149901a27ba06ac20708be2cbc0a48a4d0522101459987390dda1c2433b835915ca035459690bb04a20ab459a40d5949a101459987390dda1c241ac8ae505fa03520a4c45f165e1014599814908d7488c58a414995a2081c22f8b2f149a0a442028b330e721bb4384877725c215a45ed8af7166a13c43e8883726962cb488b90bb02922e74635445f880a2ccc39c8207149a0a4499082070c2e293433b80ad162a1b5c3ec8d2e866b0cd41734405949a1be42028b35066a2cbc4838cb1015a181422f8b2c880b19dc1034335880a293459683351669101688b8a4d0df211ac202802088d7081c33b8cb116690b9e59782e708cf19cc10342e79ff6094437c82e70e921552173cb07040e185433c8b33166a0b9c6ba445f8b1e3fea0abc4dd02ad100e1bc830f0bb10d1e3d48f52860f0da44da42db9fc23f7c21e8ed084df18544d641118bda21aa04fc9f904de0b6c04f8347098e044216dc26f13f227a416d840308ce0c1c4f944038816044216dc9f9013e0d1a137c9f905b627a404f826e85b7100c67489f1098e0b6c1034403914227dc1a3801108061f244f8434793ee008400889f084df11ec13789ef08161cfc2dc89f100221f8c4fb426f88f6279c4fc826f13e20afe6238020822327ac10389ef0db21ce44fc92e1057e279c1a389e90cea244c4f6839f02210afe970820713de11ac4f882bf08bd11ae103846b13da4b842a089e70e7202b44f58d0f222e446c4f986110d0211e44f483ed090e0a3c4e944878cea14aa23cc7110b6a48e41be890b13a511ae4f792e10a82279c05689eb0b9229dc4f482db13e2445c4f9914b21090d1e05689eb13f20d1c4f783e908d623cc4f6446b8e7227ac16d89f113f227bc38885b524720df44e98677130a044490989e285b727e404f89e7068e004416d89f7057e156c26e8c9510f2200c39542bf802227dc4f382db13de27ac34882bf0f1227b222fc9f1013e09bc4f34347813e279c29f834723f227da1a3c0110a9a27c420589ee813f4b844fb86d3002227c4205809f0a7e121c2938b4f1a2227a44f9834713d9027e97089f7002227c404f89eb09ba1f2c2ac869909f234444f489ed17a2081c22f909e813f4b8404f89f7002227c400683690145027e97089f7002227c420589ef0dc215cc4f4809f040d09be4f485ad0c4e09bc233c9f1002227dc233922313d5119e4f8801113ee1ddc4f4856113e2119c23589e688cf0044233446b93de11ac2a289ec88d70fcc2d7801113ee1ddc29f86790daa1c442db8c6108d6274c4038837099111ae241845b20c217143ab430793e200444fb92e113ce27ac2d7862e80231be400886f9040e185433989f90dc211ac6ba90fd06f20c3c12882c9007e131426389e71a6e0c1c4f5426f8c5e27ca008c9f704de00444f9426f840e27dc13789e513f211ce340819484df27e44fb8f8310d6213c10386150ce61b8c862825108d61a04137866a88d727dc3708b7313a5119e97089f688ab0ba48c582c088a7137c6c7444d8d0215e44208ede86730ce41b244498f7628f2222c7b70c6d10ee33b8cb0884f081c3408b4887c30f848bc8cc0882f0a44156440b899a1d5401043e1998243a41f0863887f72c3c5a4834716510fae37b8bd287b31b6c78943979b2e2cf21c8c65d13e10a6e3ba9004803b007450d427f84fe0a6a1a9d1b702150d3e87e8206868f0724103430787d216fc4fc89ef0ce63de491089f72366367c435884f036e0c1c22d8f7d024a27ca183c39709a627b216dc9f90ce60b6c33f868113e60c1c4fb86e11a6e04944f543078e4e1c9438d87210dda1c242638bb90772488c08842db8e4a1c6c39090d713a60a4432e892e857f16fc2da85bb13d627b434889ee82230afc4f24011801a1be44f28369022242ec80289f10cba27e46cf88750fca065433f8011070e4c6482d82f70fd6) (ReplayFast.packedGroup 6 0x18840168c1e8083015c1be852b0082138c19284dd0e32162c33084db0a22011402f80b7005a0f340dc81b70f5a118443b81070f0e1d1c11b82390b8e4c6c2e740b78e22137405b816f220a000c25585fe82df1e5c38886f709ba14f413b9113000649ac19d8fdd0c6902de26d87970e221bdc192863d016e14f4889800306764a2c2e38fdd08c208dc31a82cf06d902de38886c50dee148488280030676180432d404186fa43dc07780550dee1374286853900820f5425a93bb083202dc388811718ee0b0417585ff040212ea05bc2d911ad015e1be90f701de015437b84dd0dba052c05b850d00ae14ac0918889083200bc0b6c24b11ed048e388830d07ae2f4205bc4e3029a052c1be80af0dee137436e85c11ace04a429485250a56048c0b7830d1d1a05b40db80b7080a3efc83590730b122bd2186c797250a000a0b7c37d0a56138c24685c1029a1bdc1be84dd0dba05b663e82c905c207dc53c81d30f2e0ef407d4123825217040a580ef00aa1bdc26e86dd0e22296c45a859b08c63d0c0db824b18f903c660f83b306a903be63880af0041031e3cb9183010902be2ad86f701561c5c89340ab86fa17046e6405580aa02ac7de4055815602bc6938054815f02ac9234055815e02ac190831f0d9a1b2437b837d09ba1b742e09137085605a409180ef00aa00fc1b4816e80ab03bc05784dd015610ac09483210dba1b2437b812306fa170489b8055063e1b3418681b902da03c45a08c1f018e3642186c31f068503be057805506fa44dc18f832109ba02ac21586dd0d921bdc09185c102d2359c29484af148203bc18683438f3e0da2186ca87089241aa077c03f06d22a1c04f40af81560c8418f80ef0b7e1f74057802f07ba0efa130c3fb168103be055805506420c7c36684dd0b7e1f74057802f07ce263c2368540818f025437b84dd0dba00bc1f385c1112210ac1a184b3036e0d2c29280ee81570154190831f0d9202ac0638095005e104c130831f05621e7a130c0ab063e0c840638095005e0f54364837d04c20c342878dcc84c302ac18f8321018e025401786c908260ac41fc83d5167246dc36686f706fa1b741b485c102df03c460f8f3c81e303c42a28650818f015426e80c70aae34fc42b8b5c818f0c840b786c904c247e420980cb1f723cfc5db80c684c30c7c1be81b90156097a0b7c37d0a12015428681d6818f0c84364837d0826032c1b488cd067102ae18f837d021d015618f80c702de156c2ae855916360df408780ab037201541c140af86fa1374057878f00aa06e20b7c4dd1281031e06386c91d19031e364837d10ca0df40638899205a0f0c19140c78e82031a077c4dd1a76384428a8532818f1c7c18f802711d205bc19086cd0d920df436e83c101de06fc06380d7029a07d40f98c530696098446140ef8e3e0c7c01388e902de0df426e83df01de103c0d880c7846603ec063852287831c7c18f802711d20df426e855482df0c8418f837d07820c8c0b7802e8aab06e40df81b107be03ba0b7c3c10e3e0c7c01388e902de4ca41b4416f863e009c38f815706421b2437b855507fa104c286816e8aab1c7c1e0831f004e23a4910836886871bdc1a184290a79151665282c081df4e245c180ee8a830c843b08b8322d10c3637b84dd0ab64e8c186452ba36e2e5c041430782960c8401486f7060e253a291cc53058900ee2bf82b3007513e627c8675129913e64aa897e89ef0ccc64586e312210ce604c80970ecd005637b86db08620ce44d2861b256a005402180a30eca0cdc19f80cb13ea47f429a44f38c261fea264c005044910b610e842c893f4c2c1e5445d838e250a0e6c7c7110a042a059cc091412053c05981cc808f171c0238ef087a7190471f432da21e03d43c7808285ab1d2c1e4429998ca308433c8c2283c715c439c86bd1d19022e7858c2b18b631bc0e48c72807741bc04b809900763ec419e8d028077026482080971f8641bc192803b1efe022c19d836f2101022e04b8fc310ee1e1c921923f03c6041c04d909f012a3d4404c90410182022c012902505aa0cb4426888705463c6414c80e110961174905403b864a025c7e188770f1a46ac3c381070136427c04a8f5101324104837803b1a060cec81285fb0bee0f4c1e8863d213243a48464269a24e09a4387449b815a1fca15bc2b718f5121e1ac879688f30efc5c644738e2247cc51344178cee105a235c5a50b924b1a124c1cb0816092222fc6731961029637a80a4861b4ca438f879a82ab05543034015802a0c320bdc7110eb5021e0bd8086881f07cc2af42978b82103a07ec0fd052d010e31180428667175c05641f98d6a1c6c38c87171b920ccc15d87a103f21c4489a825f023a18ca130c6f304c1101621c897c81531b5405443ab89ce29c219ccb6324890c9e0608a74860b0d742bd86a285cf008457c42ad8ce6275a14fc0b10b19092608e824884ab0c3c1bc8bd7038e248a124c999095a1d0444084030fd62f5a0d1c0d500f205240d1815103ce0d9424841e782922ccc03c824903ce0b9c59641e78346054406a8079061e1d041bc890704aa13444688015133247a433f821903ce48e45eb81c7273a362a12ac0d500f205240d1815116662bdc2a980770e822e8c78c82191d1a15fa124c1491666068c0a8807901aa241c37a8b3504921b6c88b90bb0c36))) (q (ReplayFast.packedGroup 6 0x31e092808a816f02bc04580ab024a31a2057c0ab01162c4491583ef07d2349c58040ab8dc219ec64580af01560a8c04583351b3e21ac42782070b4a299c0928b24815f02ac68b808a8157022c0558d9f10d621a442790b70baa01e42d28ae309be081c398812515d102ae37086fd10d242dc33d8c8b0346027663f85e32449022e056867b034632c40698b1e8107081c51f889280d349f429f890480b31d0421683b680a71b742bf82b31c6101361c9889480670f548cb402b808200041be84dd0b8244dc01580531b4e10ac0ea80b100661bcc02b870d271214f404583d50099015e0208045004200ac2e0837d00a6074410e804100661bcc0ea80a7016244dc26e842b1b4e00040268c4507be053c17f8b5a806744dc022800106ca170402984dd008200ac1be8033226e4d2428c842b01061e5c034403389ba014c215802b0b820df40ea80b100660fa46d38045000200345a0920701162f0402b405380a6000402c8069073101660298069008244dc022800106ce00840c9905a80a7011401591370b82010400084dd00a6155c286805906ce00340a1816280b31c4436286bd1ba201642378003141a263c560821d02d612c202cc711222611e2029cd650e221af46488a1300064634517896d0a6e045c3a5926b0c6901160558717264100ae0158121226e0004029835f138a00341af8399063900ae02280590056014e4a28741061e014a041c773010603b40eb40598082137421585c1265201645ac84dd08560df400b810e80b3011418784dd1a8602c408e8138808b0004020837d008a170489b8da706fa022c02c80b11c06227c2328d6d1a89022e2e0932900bf010401040598b8244dc26e842b1b4e01041be8419009a460444f8c3a808b1704994800d226e0d9c6d384dd08560fa49a48c09092a10045e080450ba1015e50e808a808b02740d891b70d42288451b8a330b5a1b548814041808200046674041808a01040344055a65a0b22029c2b912510116693840703c63c2c3e5804504c215646db80451a4e44dc00083670f96048406f814f006606bc1cc81431fa23e7482b815b013d0116000800c808344dc2ac80010f961c4438c87ed2482000c1cc89dd0d7a137436486c50a2605849de89988003137402a8041226e00043e585591a4e0fe4022871108ee000c02b86f722ce016437b805280af016437b8f9100a7052c091833d11fd011602086dd01de000469386f709ba1eca000d1370dba137437b805501de01040008045009318b410c404585622dba000c5c100021b7437b804109ba090c077918104bd000689b804101de1bdc26e86c50e320004022896b00a6374c28b4045808244dc26e871901de18b43cb80451ba60cec6bc8516808b010489b84dd0e32000402a80ef008a00ac316802d0e221b1437b837d0cb6393467a8d0b058a369c28b848f10fa0c345ad404589ba1c648c086c50dba01240298c7726d601142ab8b91018d014e38886c50dee032472e879712d60cec19f876280931c6436286f709ba138c28b80451ba625aa022c7110dee31dc9b585ff1d122d6c316830c8003000438c8711226e010419284dd084210cc21a911318ee011427185170a2217fc94585290f5a18b490484db0ef61e5c3968461067612740838c010b8e3f7415a81bf1c5218d4927920a808b13740208719230203bc20c8c770e22444c89b862d0f2e0cec2498c00808344dc07780550dee137436e80450082009404a8b7100921b42020c0450082349c1fc84dd0812015c0908053015e1bdc36e802f00be40541238369138e1e5a02fc4dd0082102469383f900ae048401780530ab21f2c37b86dd016e111c819806d085e12bc02f824b0ebe36e205bc053015e015437b935500821f2c6938be509ba10241fc8057024200bc0298559015e015437b86dd029a017c12586f717a61ec46dc405f8246000c4b080be80af15643bf40538dba014c37b804100aa137402280ef11ae2dc40ab824b039d014e02085590f96015437b837d09ba1b14388871921ee144c28892410006048445283950726225c97880bf0245011602085590f96015437b84dd0dba3e442188a7b0296011436287110a264b7c5c88003061a460c05f40458082137436e883902ae03bc793404189ba01042158057008a014c13989fa80a7011402b80ef0082137459880530f1e124c53e40538832014c10f40578082137421585c106fa011402a80ef015e137436e8057059246dc029805f0e2e387420f841880bf4ea4394405786fa03bc36e8057236e123c02f87290f2e3f7419d800280bf0114077805300aa137436e87171c3a02c420c405789ba011437b86dd18fa0b8453c8c7d0d8a4c6c3a9404d8cce10aa022c04101de015437b84dd0dba013424a804511ae05b4312404580820112026c04109ba10ac02080ef00aa011437b86dd16ca235a022c37d09ba1c6410c8517009a14aa020c12906fa43dc37b84dd0dba01040228057048e24ca02bc04500aa010446b805701de02bc26e86dd136202dc02f86250c8a26641b4405f80ae1bdc02a83550082235c4d8804506fa1b74311805f1a1102de02b86f700aa0d5402088d713620df426e86dd0a72017e28583b30e51011602a804111ae015c1be86f70dba00b431083ab0a161ca402289b10dee01541be80f0808b0df4020805511ae) (q (ReplayFast.packedGroup 6 0x22c3a083790db605ee12a850082e70b3c09140738e2206ac039416f9ee23fc20b6c7391f9e1ce41af893082d70df414e411f956e1a7a08bc0c50e9a0932061d01f0d823b9a05cc01510d602a636987f280fb1f2c417404f8a9a2c5200ac015098e013c03e8d9f246e0054380853f02fe049484b80b917da301c0548bf88173151c60b8c511512356203ec01508161c046cf8af90a8e154c6268a391b4e138c59c84c70065013e26680158df201f405c807d009e1bf437187011b3e0054634855101850056380853f00fa1be400a8020818728ec60289c9023d01f602780010e0214fc37e86e31b3e030c2a6811700fa2afc0348c6c822f2be40348a808187319c0348ab480fb137453d84311f22045c0a689c3019e3ee42ef404f8e0214fc37e86e30dbe367c37c8a2b009e313c0a3801508623e440218ee301861ae436384e50a5a47f450080cb11e201f49c98459098a10720b1c38d1601001e0038a6082c3001c16f415b800e05ca0abc0071345053e0038e1e8297001c3be413b800e1ff209cc007245d04a600392be8247001c3e1411784ea326208ac58304f1041e31e8421064a1dec2398c77007a171c19e863509b60b3c083846106da49ac11a823b022a173a083cbc924d5014e8db830f116611743cb8cd518c2014a082c61904f503c627283d881df2854072c3ef094d037e2ba912c81a735ec10340c7a25a2baa05ed04f1f0e3c5205dd12d06bd02e621c8020816f02dc15482ab1bd102de6d082a71b49029671f86dd0f69024e0f888a6812312842528fb5214a14a484e408f9dce3c5431f8f1c811b12ac5ca408b8e820a3a02cc40b04b501161ca805880131b5c1a44007801202f405b897b017221ac4028007011a2632003c009017a02dc4bd8679011e024441e9313000e0fa431586ad06ed001e40d8093107a011400480bd016e25ec003808b074600346f088bd0ade25a448b80a5121d024e05e80b712f6023c04984d709be26842d48592808b002405e80b712f6001c04583a3001a01a44d988dd01ca011205bc009000e34a442892c1106e1c0452c853f07d202dc6b480ba816f001c0048d2910a220dc52c83e901160e8c00692c10e0214fc6cf8855104202f4047809309c6202c05b40bd8012001c04583a3001a023c04982071a52214442a92c1106e20846cf86fd0e02296429f83e9120a02ec4cb8d1b0a961db411688c08177024c04880ad1ab90116000898c8013001c0458045011e024400489cc808b001c02288512582367c37e8701137e1b8c48780bd0a7e001c75d852712de151c4cb4045800e022c05d890f011e024402280bd137e00266cf800910d502f6003808b0746003430d90bb17d6024c04891d9034240fa022c0070176243c05e89bf1b6a011404540bd800e1be446540bb8126024430b86710cde26fc33b867511ca04744c0408b811602e60038d9f124902de4d58d1b132d02d636d839e811723bc04580b4811b024c0468679090902d6435884f121234a4103408b90d6022c36d840b10d6079c3a0881b011e024c4928591073e2402045d313011e23ac94f8924800f001c48e407395ae2592003c08b018e001c47788c5124a01143ef852e808b023c0488009a626368a003c0df016e034c3c0808d0126024479c80071e8e258430540078126034c04680b700123d3c07786fb0f0207dc79080731e9a33bc00380bd017202ec047872f008a257c4d58981132e0e0426c813b1ee61a32004c0ef01be1bec05b80d30f0207dc0398093011a2f247a386ef001214d429e856509d22172004c093011a1e040fb8f2101223ce408280b5017a024c046863d0c9e002479a40ef8126034c04680b719e203ba06fc6fb016e034c3c08093011a024479c80db01b21d12069c0d301bd03be1be92cc81bf023405b809100e62c9c66d86fb06fa4b3406f40d38df63b3c0778d5101a601cc05b808f011a3cb47978f290e5e2492077c6fb1d3901ce37d80b706fa1bbc07780c501b207ec0fa81ff0f02263c0e983e30aca01ca077c6fb21c502de492837d13b202dc3d687391d1a02b405880f101de041c4b989830dae21ec33a89a0820f23bc04780930b22208c3eb80911b4503c604780930122254c4cd8b150faa368a077c08f0122495407789511b4626aa077d2551032023c04980911ac2164a06fc1f70a761b6437791c90a7a11c406c8318816f06f405b40c78b7a031c05bc0b718c1034e74e8ef522d102de049808d01221c443d680d319b602dc67840d38f5a372438880b101a61fac150800301b63842069c7ad233a024c0488d351bee21846bf8dfc818f022c2b088ef118a023420589090eee243c30982ae816f3bd40bd40ab8ac244b2045c08b123a2404055912d0a7e023c04980911a363a2c40f83e9108e081c6948925121219c488b890e8117022c48e40af901a027a055d12d0ab623e2045c37b0e7a1b641fb40838ab644b2034c08b015e02ac33d82a301060cd405b83e900d21694595873b0a7e365c48640b7825e249c36e867b24560d8c5a185a516561c4426f8839086e0a5a041c08b226e02bc23d80ab011619ec15181a3013e2bbc49089250a06297c380886b10ea20f442787e518320c0417c8125168648ac1f480690b4a081c6ab8083070a1a0c1e88cca815f02ac04580af016e031c61885ad098644dc51d85510e01) (ReplayFast.packedGroup 6 0xdc6ef8090806f0244060880d012202840608091225a156c0608ac90346014c0568b0101221bb40b1831715e61ba404f8091225a14fc39e86d9073e0dec57a85c90b324b240618def12e203bc0cf8611040a04b42e180f9043200dc4db40c38dae172406140c7812200649118bf309350306048820d00a50296048801902b9014e57d8047960202d4060804716021b9c052809100320a5457c837d0e72081c33980cf018e22cc1878227045e014c1e240cf8122006414a8359018f0a0c8b740479592081c0238b01089a2b72023c63d01820df40828b0101221b6439e839f040e2b2457a826d008e24f486b87ab03922bc2061c4d913b503060488019014a2be42798a44817b0dec49e85c102d2162a059c0190121029658080b3014a168c0488a45159202f46f38711090e1f3406f80f8817b024456e801915f20a0c05a86e701771c4c73286a523b6223c140883f0c8502ce04883db016502d634082068167024437783250166158406340b3815a156c05d89c4814b024400c8af90d3a20ec415809100322be453382068143006457c409195fe02440508af9025e0054435883d109e224c58082070dc229640528af301de0ab42b540a583360052050c40b01230b9c57f86d3025e0054960809108ce1d3a048caff00d229140568aff000204ba041c5c922a501d67ff8f8b1db101c609780ad0365013e2a3804e80c716f44a388fa80a3096c14d4043a13e428c2c48fc280630aec01f402f86f6128c40b4019805e1ce400c92131f261bc489392e11746014401880d7023e010c108403180a200c400c9213005e090420586db00ea16d42cf877113ea187c06740518032484c39c86f1224e4b8401782410816045c0608075036a1c442298faf00a1006639c82030dde03c4018802f0032090439c86db225a485c38183090106018c03a80d90402084463b80510d3e01c41dc8411021901d6018840b21c501c639c89a680c71ce405a40518e72102c26a80ff187900c61ed92e10062029439c8051075e24c2028c7391262014425e803100a200bc00c8c770415014601780310032484c89680511982156c127405180620294909802f061639ec89687030626102c2ad8d8f0a7a1ffc059403182da1ce401786f1224e159400c80a5036a3e4c6ef824117462f54084810719823a2408788ab081603fc43180510ab638fc23d825d023e0b2c3658d9b067a04b4018853f0e9a03ec031809f15f6409c050808f012201d402e8071027502860f081ed0f463f6a03ac0710ed236c40af80a11e3d018e0b68739005e1bc48938565003202940da8f931bbe09045d18bd50212041c6608e89021e22ac20580ff10c601442ad8e3f082211ec12e811f05961b2c6cd833d025a14fc3a680fb05ee350416d81df00c6017403b8075017a409c0488d6f01860d1c09d863f0ed215b47bd40bd94760e1c507406385b6023c05e8d6f1a9e3a4c03180e302c1043e052802f036a1ce40b68f930de2449c2b28ba300322f546ef82410212417436d9069089e0d52083c6db0c36195c083818c82131b6c19f838b1b8a0cec3248c770ef1029639c83db014a44b413440a58e72080c01783db0032090439c864b0d3e12b420586db242e1c0c0879213018211ec26580431b5a0f84089863b22361f0436586c5277a084434a80a51156061c11982cb00a240640e08c971eda05bc03180e30ada077c3b4813b094204246a783a51409044e6d684ad0db612242088a171d124ef41088695115605f462e4043805e090436d91172176186c4cf848908220964197818d0085030601780c1222e42ec2ad9176821f156c087824f0181043e1ed92170e721a7c0998703005e090432586db021e445c30d8657133e1224600818c821f1ce41ed921706be1a7c0178019095a082c1bd8a8d19e5043638c848a81831ce434f84ad08162aa434a4019803245e434c8b6b0cd900be39c808b01821afc384802f06b605b2084cfe51eda057c78d402f81821afc011808b0e721c241af837d081649d401740f18e72330a060c3db188e047488d873922ea022c22286db04061bbc8fc8d8f1b8644645c4893106be008c29e8b83061a05f2017c02f0c36187439c820319823a22017c61d039609ac017810f0c75008e0e5808b0182008c06580d701b207fc10085dd1d96000c07883a70db61de41f5861b04f103c639c86ef23f224c428d8bdb07b23e52011c0c10816008c30d81eb0bbe1c4407840238182072c04580cf0116008c00683990735008e000837d0396008c31d810f0372006c249866c80470df406081cb0116095c06781090046009c04a891f022a23341f5800c8213102c04580c10396033c08480730bbd042606d8b8b1d020fac1d340cf8e721bbc8fc870917fa14945ed83550f622f8434f40c186fa102c08480c10196033406785df0b6e22a2084c08b02260f6c0848361116e0082084c11307b600842b388d10212050408681988227022c0bd8369004223440518109021a044c006839902861e6404f417b8d9a111488d86c30d92022c20587391b9a080c384835f11320ffc19b8b3107ca0c4417f408b82fe022c3a083791e7e1b6c0e58999095a092426884c5009a05ea0bfc2491e7e234426881cb0922266426284ad05da073c0bf83f505e60e849de81a70c363dbc3c18ce50b964ba41b2417f895a)))) (q (q (ReplayFast.packedGroup 6 0xa40078457002e00d47394017801e1c8c39286dd005a07340058725009e0b2400b86db0db201ea027c02d0f8e003a016ce39001e1c8c392871d010900a600787b9001e38e401681850052261a016c063005338e4283800e802f003c014801708ae39ca00bce39001e141c00b4029805238e40078017031603e429f806e805338e400780170526062c07a867f00161c942e281f50fce0b0401682150bfa00a2016c00b0e4a38e40078017052603d40fa87e70582062c36e802d009e1e14046404f93c2152c54f402d805a003c00b804f110a3472027ce39001e014c00b402d9c72003c00b829301ea07d43f385c5009e00b4029c5f908ae0172027c67f006a0852016c00b0e4a0b0401a8e151b7a37e41528a56802f005c02784b900a6016c0164053809e014c08c8091012638e4007807f02f212e435986bb0e960d541788f3301b9024e007807f1c7205e40c8800b0e4a1c7436c8197096e0b52048c053006a38e40078063032239ca029ce39001e1c8c392871d00a6018c042c1850235018e00787230e4a1b741a9405380a6013c25c8e39001e002c39186b30d761c9438e86d908d20f2400b8179030a01fc0cb81d124e60d540fd82f101b9014e22b800e802f003c39187250dba005a027ce3900a6021402786dd001e1c8c3928017001e1acc35c8062809f003c39187250dba00dc02e8353009e061468e4085801e1c8c392811903ae1ee439187250232075c71c800f00de06443e3406f801e1acc35c91b080c705e4476405d801e1b6436e81910afd014e71c800f0e461c747b8860e801f32fc0058e1b001e026201cc00b0e3a1a7a016c7230d6a025c04d80cb00dd003e005871d0d3e0bc4122800f0cfe1714005872500a60b046e086db0db21dd470b8396801f1acc35c805d0a6632fc007803700ba00e40168e72807300e40078cbf0db61b741ea908700c501760078e390e461b6c39286d90dba021402e84150926131c91881d680c70a1c6e0405d801e32fc72b8037087a002c38e80390d3e398414282871bc6084c6e040398016386a007ce39197e00e473c800b0e3a1a7c228844b09a210e40dd80a1001e382c7078e07079e1284212922d00ba039c0318d81012606c46f4836f1abd01760f6805d00160b5c0488de9067e0ba2007c05d01d239842508e571c9232040f682d1001d00e635986b90a661acc35c8537007239e2050c33d02e20fd201cccbf0072002c38e869f09a238e465f87230e4a1b746cc8e1b02ea23ec0f48099850a378a01ccf5b007239ca048c00b03da055c09c82d11b95014e00586db0e4a08f4029408d801602dc66e8cd3054a3362042c6d90dba18248804063801603a40708cdc80b71c9436e806280a726ec12d403b864a0e8c5ed402d8882395a00bc7c70215003e3fa814a8017016c00786bb002e1acc016834d077a014c0a6814700161c8c35b871d0db21b744c98657086a14a4298860f0076198a016c053002e016c00586b70d660ebc0428ca701ee00b432b4085801e016c1da83af00a6051c00b800b0d6e1acc04285290cad02166c28e3102ca027a029c017001e016c00586b30d760d441d78eb2802f003c02d8e39077a0d5c19f8d991a9a027c39187250e3a05640a98cbf1946046a007ce39001e016c189813706161adc00581eb01ba014c0ec86db04b61c8c392871d0db21b7435c83af077a0d940a88223177e02b401b8017009e37046a68e731b32392465583970b1e060c7c5838f158a046c65f810301ce053a00bc00f002d016e02d800f13721b641b086db04b636a40938cab269e0e5c1c48e2080b71acc35d86d900b60b941718bd280b7003c55b40298db61b7411280691049005e36d86d90681002e36d800f0016026404a90311b8237fc67b82a91b5a237c47388db0d0239fa005c029002e1acc35d86d900b6002c042836b0cc60b941aa83a6810b036c25587a70375002e01480f7017e06a402d8029002e1acc35d86d90d72002c29984ab0cd2198c5e98361026101ee3ba8d0480b7036406b8029001e1c8c39286dd0e9a014c02d8085222a1f1c03d408581b21c941108201001606ea02dc02901ee003c029874d01ae005c39186b30d761c9436c86b9194639ec1d7835506ca064429b808d03a1014e39286d9028a05341b28cb2805b02fc29481308053003c00b86db04b611fa00bc00f00b6014c7e082e30dba09f413c8017005200b404285670256159c00782e30db638e46e0833f1cf626dc1c840858db61b7401b841b1cae32fc660843d1cc1016e17186b30d72070c07b8017004a021488a827d062a051c8af805b0099014e7e082e3001e1b6c35986dd0d7209f413c8325002e00a40168053067e39ec29b8539277610e4048812b02022e9c1c88d771a5a0554682409185c6014c1ab8ab680a71aec36e813102562f7c65b8d82808f0e1c445403781221d5401b804715f6488c0484037806e052404840379602014c05980a1015a00dc04880a517de17240608af915c21eac04893270eee2fd404f853f0ce6231a052c05301662be405080370f5602b457a80c308ce172404887f30149031e1c385c90e2a432c3a8846b0fae1aa41318370818700dc029809115ba03061ac88ce814b20c467f9327013d02860608053012200dc050835b06b2027c05280c70fbe2c040d18ce115b9030637d80908143) (q (ReplayFast.packedGroup 6 0x54435884f107a001410388930ce618542f44005800a081a004c0a5000d001602480070012001400a867325821b4c0298009000a0054435883d23a20944263803e80930124004406f88b601a62cd800680c3118c003400980120184263806880c30024263812f002a21a485b806f0c4e290c52b89950152027406a4009825e005443490b700de002403080690da6295c24080d5013a1fca037c86b002a04ba035c4cd00510186097806914de00540888a68801301fc3698009024a01bc0308a4315be01ac574406f8da62c4452b8b4300d73e0c91592c100dd018603084cd0dc200dc1f7834e80c3291c5858387056d002603f800915be2c441c3806a801302ac370800915c20fcc1a74009814e1f843f292c1001200540308acc81572c7c1f985af06c5029e09780a7196216bc52440a7802a32c443588690b5e20f485b88f5244a4c640ca8d53094a0c0417c81e1099a04a401b8827122e4d6c345407f8cf219ec2638a4680df0fa41f7898b006e1dbc003406b9b3e21d43f28c7b148d018619283a300190136113800d044e08a489b80ad043608143698015028e21ac4398875258220d43f28061009a14fc2a18ae10e9e0ea40d280690bda19cc524806b09d213940e2818109fa304a035c1470dee44dc05685370b8a17ba030c229034501361028229226e00544398835015a17ca017c3ed006d007e74181a2800700c41bd87170e221c640038003061e107c160801f044e22741e483cb13ba34642ff8e1103a20614429401f80060dec18782c90f8e000c1bd830f05824c6c1ba40038e320dec001822700d61c5c001822702a21c64388803106f60e8c44e83c913ba462c01785ff01620ad4708801f0b0e13fc31a85c70e5a1c1c927927f00c239bc37f401f8006089c38c871106f61c5c1e48031113a27742ff83cb231a31d435e86c71de2327c47640038e2e0dec00184fb035a1c64388871706f60a4c1e487c7005d000e3cb871101160134001848d00de0dec00187190e2201541628ef51a16007a037c71906f60ef4035c2bb03f2074a026c7190e220a8c1bd83a3076200bc1d791d5042e13fc05380b1056a18d4194927f24d6493c214872d227a048c24e87068063022c037830f00fe00c44ae806b1312133c25f804d06c901fe2bb912c80df02ac2de803106f605a42c6807f014e2624117874305460e8c1b2830f12ba127c10b804d093201bc2c381db0c6a171c19480eb02e501fe2de879700dd00c611787430b7a0dec1828b69099a022c14f80c100ca00a41ab823109d600c403f40c1811613345b4829f082a02442c687b90cc102fe3a08062816f1c4404840b394ae2b6c57785971685002e005886e814b002c1cf40a180162e3a04cc00b170d024e0058c568123002c133408d801621b2042c00b21ad02060058cd480ff002c3d0407b8016361a03cc00b107101be005911080cf002c8cd406380161ca202ec00b0da1016e36a894880a7326c0d1404f9a9600a2025c5b5000d00a6014800c8093002c138403b9aaa04f2014c037000a2b4c0148b3d1b3e21ac989803b149e13c4103403b80161d040028b3d1b3e4b041bc85b1000e131c3698b090b9a262a014c1a30a9a2cf4008c00b06f61d0426983f7000f00a4571800700322c8c0088007225a156c024847b0032105401b83ef0076096c332900680770044024800708f6012c39e803b061e0c9c126404b8156001a024c007101a2c14008800706f6170c1058169043100ee003921315c600a60038029001600ec0038b2b159e01243858f8f013e00dc03b804b14960df4133829d0431012e00b87af0a5d012659582070092292c33284168093081c00392e1005600dc58980ad13a900ee595803b089a081a01dcb25000e341c39c803a805b153c01b4011a5c2001e5958011165200345948007005a01a4103801510d620f452c91d10546213c21d892b08fa131c024402d840e001c33b8b2908762c8c2058021015a18145a7840d09ed001e003802d040e2ca400a8869216e00445918ae3023a102c6a99225160a01e42f3867518fd001e016820716520054435884f107a1b8400882ad14b20fa40038b0515c64d6c2c28209006e2c4c6928078800f081c339809f16521b8400a886b109e20f401682ad002202e4003834516d22eb2003cb290172081c00a88750fca21a485b8d5326320654912809d03c20b4c075868511fa001a016c01114da081c594801510d242dc6a98195244a19fc3408aa50096179c63f802d256a0082025cb291542102c0278aa28093094c542401180162ca4025800500a60c3c3a0889d0022435c20f84c50091004602580110c262ca459586e1007e217c722401180b62ca40258005002a21ac427883d16561b845928125061e1d04589889d0022019c58282ad040d016e594804b00a70014027c01510d620f4332889280972c8c5948b2b1b3e21ac04586d3081600843a089a900962a9c3188fed1835012e0458b2900421d044d4840b1656292c3ac843a807313d401b403587e200da016c71308be4802014c0191645005e129828a801f264461691d11869002e01c800f0e4a38e400b86db04b6012c67c823f145a00a435c800b00aa020435988ed001e38e439280170db6096c0258cf9047e28b40c2800b00aa02040769031052613b401486b30d761d2c1aa8092802f) (ReplayFast.packedGroup 6 0x4ccc6d3851d1a92027c000806f1a86125405583e91e16001437b8023001a2264009820f008e2d5c03887df00ba20f4308862a81571d04021825b017901be002867b1e16003400f85ad0fde1d5c40485c50b9201bc24140a9a6520004004405180120144103401b80360082053c1a318be003a046c071011901ce03b8ed280d301cc0344051800a18543398051135902960058042814300ac02140158b4a16a400a409d80160024009800d125a211201bc443006d01de03b80368137152401b40998b02177a04bc58122d1001e2ce8006812b168400340918bb6001a045c5dd000d01f62e9800680f716dc00340738b66001a038c711000d01963e5832c80bf0064010405789de015a02ac5a705dd00762df801c808f0e1c03585a500e5002e0058207009a012402a8065000e02dc03280070e22017c785800d000601ac43d92550fe62234002861500260e1c0d1837d09ca01ec02386a90dd23bbc008828d00f2286486e40478006004c006838700d6017c78587f3111a1d3c40880050e6a212418b80110002011c007820f0bce2d1c04f8071006d01ee0018013001a0e1c35386af0e6a0dcc2e2843e80cb01ac006800300be3c2c3f7882d00260e1c03281a300e71834063406586fa002c33f805f000a00ac007807b161a238401b405580ca1c4402a80068017000c009805f1e160014006806b0016001c03981a3040e01f42d4807f898e007a03ec3870fe621ec8b78dd5111a495435487370b1238f2039c00b000e000c009805f1e160034035838708d5002e10387110006004c02f8f0b000a0034035838700ca1fcc43d8dd522de223492a845b00150196151809100ca02b2005c7370d521714005837280ab169c02a40718862159c6df8f990022171437485ea80bf017c011807280bf017c08e801f000e16a4006806b1c1a003c26c80030816004c06381a280d7081c33b86750ce6002400f811d0009015e05685a706f6015a032c02b0011015e04c800680ab00ac00740538e72011637891271f26192a018c0431359002e0cf88c8800700c40058379061e022c3a080450006021444e82270f9e100c12680f3114a01543208d0b058d01163a0837900ae002c159857f053a1cac031809f006e022c04289ff005201dc784400b9332002c187874109824ef45eb83790006018c21681c7114e362a005c3791e7e0c3c3a0804513321344260869301ba000c216821d07ea10a421886f314fe14d429e86cb08aa002a022c4d113321a4c79f84c101ba0c3c0224005800a2cea028c0051975013e0028050809b00142134049800a2d02021c0050ee900fe0028b32807700140ce4029800a0192013c0051571009600281428047001448f401f800a2c3a00ac0051849004e0028aec8023001456c400f800a2c72006c0051691002652a8005801a00242e08005176a00440028009001e079c277800d0df2001c2d2808b0042004c05c4011800a0024638804e80130014004861b0022013c9558133134900260048011001a00142b9804e8013004400780ad001a00140458741002a002400f80230cee2892011c0ad1736322c92d867d0eba2dd200fc01f15861d74531401f815a2eac52e8a908013007c54c8abd15162afc40e8008803f02b45128c9316f900565cd92a519150046006800501160054435800f015a1be436987f30f2630a2006c0050df20084008800f001a004c1be811d003e2fc2009c4c510ce181493d400d800a1be40108011001a1314614400d800a003c00880130df20084389800d002a21ac407802300e6234400381e70a86294c1dd83e9222e3e8c183401389de1be40108713001a0054435880f012e00940098027012a026c06580cd098a13e41ce886714a6008c1be903703ce49d400383391ab6010c0c786888023003437c800f000a008400880b8803f0c8c3024011815a18143e58332801f102c002c00f000a00c441784c7001d001600880050052007c01f8b3c803f0014008801f0b9a0014003801525821b4c4c58b088053001400a88750fca2cf4014852f149d007e002800f0e22024400f837b167a1604008801510ea1f9443490b70bc200140149319032a2d5c912852f05f60c0c25281e111b2056a014c00515cd007e050800e802301ac007c00f0052079c0078029002a21a485b886b00a6004401d801f007f001418d8ae680771b4c01d80490fe5003e26281a3001e00fc006801510d242dc024801510d61b4c01d87f2809300143898048801f014c007801510d61b4c02080ad0fe6131401dc0050b99007e0028b3c802300143a08057061e029444e81e7000e08942698b3c801f0df4002800d0e82015c18780a5000e003c264804d07922cf41bf801e801f003402b80ad04a2001401d886b107a18a40018741010a003c008829880a7014c0568071132a02e2038c99500e1014e029802900fa0032029c6d3002a4b040d180531a2e001c4ca8c9a80a7005443581a310d242dc02987cb006e15344ca800515ce001463f8b3c80a7001436984230fe601262d69189013a2ec2002c04900560012024c12f002a21ac4078053006e01fc00386cf00924b0436980d1160501fe029803700920394024807f002a21ac41e8a59000a0df40508b15002a21ac48a8c1280ff014c01b801510d620f4470820680a71334056804908ce32c42704049825e))) (q (ReplayFast.packedGroup 6 0xac04f8077003a00445248b19002e1a72008c005003a00a400680430056027c03b80350042004452840219272005e32c8016803b00040068005004e2c640108a6b06fa0072010c00100422c62013c02900230e1c0084021806a034a008c6e7016a004436a846722dd004605a86e700520e1c05d4005801a002c00880470a7e007c01481a3000a00840a8820f00ee05ac7684005800202b41038673000a2922010c00100420944023809f004e02b410386730daa00a43f98d7b0fbe246c0774021800202b40fe40118002081c023862700520a8c17e825304b600840088077013e01040568f308043000401d80290096008405681a300b6027a014c00d005200240184029800200b401480370c4e017401a825b200e00e47c2820704fe0a447fa402d801200040188207001a00dc01a8a59108620540178045008e00cc026802c808b000401b853f007b0eec0388052805b00040188037006a29cc01c8a591086205441d88290c2a1bac144802d04ca00fc022801b007a0df429f8063077601ea022c001007200c401b802b013e011400680010c7a00d403b8f0d05ba105424982c2808700e4021401180ea0042021c057002100ae0218010804f0624008401f8002004400f8047031e01240f98609009e018402a8051004e00ec015808521b2220c57e8c76805700440238609031e007c02c8027005601240f7806100aa3dc4004853f1cf6096c0338065026a3452032c505015a170c0278051040a366c26b86c709ce0204738849707d217cc15e8831075a312202cc0470c12068a00fc011008e063c3048065004e007a015c011008e063c01540138026011a029c07b00b1009601c80248007014c0014045808a000a003c0070165019e003811e80cb001c23a4061800e119202fc0070f1501760038e4280b331840014057800e2f6a02ac00702ed01460038b44809f001c9c7404d800e3d5a025cc3f000501260039252808f1ddc001404386b6000a020c57b000500fe378800280771bb400140398e72000a01bc00715c100ce0038ae88063001c573402f800e2bba016c007158d00ae003835e8053001c52140278e0a000a012c85b0005008e32f8ad2804315f4001401f8406000a00dd14700050066003835f0021005604d8035006d004e2b480028023485c001400f8ac2000a005c7550005002600c8002800f002c0018019015e47bc03b912d0012149428f8561034620340009213010e302478d800f162e2cf42e4800700961054584802f1e19003e0018019015e47bc03b8001041610540778f0c8013000c057880d23de1bbc03b8011045643b40059213115e003c30180db095212b40048655011e0cac56a4011800644b4057801106f6203465e91ef00ee15840d186ef0a7e000439e9213115e26dc08c8013117e005468a83af0d3607941958f1d15b62b3439780551e36022c04888b0802b000c406800100320f4a009c00125f50046001880d0c9644b2007c00323de44b42b0820b1101003697080028017000c8f780030d7a22bc1ae871b24260864001873d1f0e022487681dc8013000c13e80670d963a92001c0010005001601a86aa8007004c00580ad000a3834035800d0346200441a800300220d5c053808300160dec00a40038026068c007800b000600240068985040d0056038807b017d004e263800b0816000c12d8043099a00a420a9006800b002c0078057002a002c0018059002a006c12880130009006e005800300120054706820704b60034051893f0021005600f80ad0036002c0018014803f002c20580a51b56024a009c00f00d62e8401c400b8026007c0058009001a383403580ad05e9007e007801f00fe002c20585af00a1007e009800f1c1a01ac006800b070e0024010801f0b5e45f200fc4c5003d008601a80058042001200ec5a7011a02b200ac00f00d600140218015006a131401d401584de081a000c02b002a096c89b8c4700020d9400e8015188e000c027401d8002311c1b38015004a0e640509000802b0afc6238001008200746b98b4f0c220054024401d803a0004667401d988e01246238041000a184c0008015840e0044004800d009a04fa000c0010032000400a8407004100560008d2700bd00062e080010ab64522000c0150002007469383e9040e0014021809d1135007600a9137008e00041b4809f0086096c8ae8072802b0054693804706f60004011868f0039008e00a8d2706f644dc011837b02d1008e3cb80be803b010c12d858b017d0056023812100ba0004013800509ba0fa400e81af004600b401883f92576081c04a8615002900c601680470002009c090805d003a03f4011402d808e0dec090805d003a143489b809f09ba1f2c01f8065005a1cac05f4023835e0814000850d226e027c785800502321bdc26e853700c204b4103861500461f2c01f802d19361e440b3402387d2001400ac01500610076000837b008e143409084dd003a01b48198023006612bc034809709a24492011c001226e01ba00ec37b0046011c2868121003a01f403880be803b0dec37b800109ba031406c839503f607fc8928d790a721f2c1fe801d00f24eea03ec0470242017404b88170132000489b80c91f4e01be3e580aa80bb0dec00084e318060b34117807d133e025c0e940479b4e068c9948005015219ec26e851707d2) (q (ReplayFast.packedGroup 3 0x3b42003c005000200240098b36800b00140d1800f0c7a00040048b3d016a001a002c009005218f40008b3d0dce02d4008802b15a6008c1c480048023000459e802900be17d2003c0070002006c852803f17c6008c81240078a7e0092002cedf0662223c3568c86800300040068011163e00d4003801d000a00ac04f809b002e204c3fc8014802f000401e8b1e800b00440028b4300522b6c00b80010022003458f8035078d00760008011001a2c7c01a83c7000a00445a1800d00ee027c0158adb0052005e41d87c5135d001e000800d00222c7c01a80050052295c0038021005601dc04f40118002003400280290086) (ReplayFast.packedGroup 0 0x68007013e01dc00c80010012002c0d1805f000600140008b37003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40237 : (runProg 6 (evenMask 217) (s40237,get4 s40237 0) p40237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h52 h64 h78 h84 h90 h93 h104 h107 h116 h117 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s40237 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R Z7522 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z4806,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R Z5694 u117 117),Z1746,Z1746⟩,⟨(R u104 Z2491 104),(R (R Z6488 u52 52) u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R Z188 u84 84),Z3876,(R (R Z7792 u52 52) u116 116),(R Z188 u84 84)⟩,⟨(R u20 Z971 20),(R Z5257 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1934,Z5902,Z1934,Z1934⟩,⟨Z2836,(R (R Z6712 u52 52) u116 116),Z2836,Z2836⟩⟩,⟨⟨Z387,(R (R Z4283 u26 26) u90 90),Z387,Z387⟩,⟨Z1196,(R (R (R Z5362 u26 26) u90 90) u127 127),Z1196,Z1196⟩,⟨Z2160,Z6110,Z2160,Z2160⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6849,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z584,(R Z4551 u127 127),Z584,Z584⟩,⟨(R u29 Z1554 29),Z5468,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2295,Z6306,Z2295,Z2295⟩,⟨Z3413,(R (R Z7170 u52 52) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R (R Z7616 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z790,Z4857,Z790,Z790⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R u121 Z2547 121),(R Z6534 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z3988 u26 26) u90 90),(R (R Z7842 u52 52) u116 116),(R Z269 u14 14)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5285,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),Z5982,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2933 57),Z6745,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z4309 u26 26) u90 90) u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1277 121),(R (R Z5390 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2220 107),(R (R Z6162 u52 52) u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3203 126),Z6911,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u29 Z615 29),(R Z4635 u117 117),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5588,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2346,Z6354,Z2346,Z2346⟩,⟨Z3471,(R Z7253 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,(R (R Z7683 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R (R Z5193 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,(R Z5767 u127 127),Z1833,Z1833⟩,⟨Z2633,Z6580,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z318 71),(R Z4047 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),(R Z5308 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z6024 u52 52) u116 116),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2956 121),Z6779,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4366 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1376,(R (R Z5410 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2253,Z6204,Z2253,Z2253⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6997 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4696 u117 117),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1651,Z5615,Z1651,Z1651⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z6394 u52 52) u116 116),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3546,Z7367,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R Z7750 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z915 u90 90),Z5217,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,(R (R Z5834 u117 117) u127 127),Z1885,Z1885⟩,⟨Z2729,(R (R Z6646 u52 52) u116 116),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z335 7),Z4246,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R (R Z5342 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),(R Z6062 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6811,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z559,Z4474,Z559,Z559⟩,⟨(R (R Z1442 u84 84) u90 90),Z5444,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2274 107),Z6252,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3351,(R Z7072 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),(R Z4783 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z5648 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,Z6440,Z2454,Z2454⟩,⟨Z3616,(R (R Z7472 u52 52) u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R (R Z7550 u52 52) u116 116),(R u1 Z13 1)⟩,⟨Z768,Z4830,Z768,Z768⟩,⟨Z1753,(R Z5707 u127 127),Z1753,Z1753⟩,⟨(R u104 Z2498 104),Z6500,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R Z192 u84 84),Z3880,(R (R Z7806 u52 52) u116 116),(R Z192 u84 84)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5262,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u104 Z1951 104),Z5956,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2842,Z6720,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4291 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1212 120),(R (R Z5367 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2173,Z6118,Z2173,Z2173⟩,⟨(R Z3119 u116 116),Z6859,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z588,Z4564,Z588,Z588⟩,⟨Z1560,(R Z5484 u117 117),Z1560,Z1560⟩,⟨Z2310,Z6314,Z2310,Z2310⟩,⟨Z3425,(R Z7192 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R (R Z7632 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u78 Z797 78),Z4866,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1790 u43 43),(R Z5739 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2566,(R Z6542 u28 28),Z2566,Z2566⟩⟩,⟨⟨(R u78 Z288 78),Z4002,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1082,Z5290,Z1082,Z1082⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5992 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2941 57),Z6751,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4318,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1353,(R (R Z5395 u26 26) u90 90),Z1353,Z1353⟩,⟨(R u107 Z2224 107),Z6172,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6923,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4646 u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5597 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2356 62),(R Z6362 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3503,(R (R Z7263 u52 52) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,(R (R Z7703 u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R (R Z5198 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,(R Z5775 u117 117),Z1848,Z1848⟩,⟨Z2655,(R (R Z6594 u52 52) u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),Z4196,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u118 118),(R (R Z5315 u26 26) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u104 Z2071 104),Z6034,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2960 121),Z6786,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4426,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1386,(R (R (R Z5417 u26 26) u90 90) u127 127),Z1386,Z1386⟩,⟨Z2257,Z6220,Z2257,Z2257⟩,⟨Z3320,(R (R Z7014 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z695 78),(R Z4708 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1656,(R Z5628 u117 117),Z1656,Z1656⟩,⟨Z2404,Z6404,Z2404,Z2404⟩,⟨Z3575,(R (R Z7409 u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R Z7756 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z919 20),Z5236,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1897,(R Z5846 u127 127),Z1897,Z1897⟩,⟨(R Z2740 u61 61),Z6660,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4254 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R (R Z5347 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6070,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),Z6818,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4499 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5452,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2278 107),Z6264,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3372,(R (R Z7080 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4788 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R Z5659 u117 117),Z1712,Z1712⟩,⟨Z2467,Z6450,Z2467,Z2467⟩,⟨Z3632,Z7489,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,Z7581,(R u65 Z19 65)⟩,⟨Z778,(R Z4834 u117 117),Z778,Z778⟩,⟨Z1757,Z5712,Z1757,Z1757⟩,⟨Z2507,Z6508,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,(R (R Z7815 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u29 Z1032 29),(R Z5267 u127 127),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u104 Z1961 104),Z5964,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 Z2857 120),Z6728,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4296 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1224 120),(R (R (R Z5372 u26 26) u90 90) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2183,Z6128,Z2183,Z2183⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6865,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z592,Z4582,Z592,Z592⟩,⟨Z1578,Z5489,Z1578,Z1578⟩,⟨(R Z2319 u61 61),Z6328,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3434,Z7203,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z7643 u28 28),Z35⟩,⟨Z803,Z4883,Z803,Z803⟩,⟨(R u107 Z1799 107),(R Z5746 u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2586 u52 52),(R Z6554 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u78 Z293 78),Z4018,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1103,(R Z5294 u117 117),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z6002,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6757,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z514,Z4332,Z514,Z514⟩,⟨(R Z1363 u28 28),(R (R (R Z5399 u26 26) u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2233 107),Z6182,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6957 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4658 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1638,Z5602,Z1638,Z1638⟩,⟨(R u126 Z2377 126),Z6370,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3512,(R (R Z7288 u52 52) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,(R (R Z7728 u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z864,(R (R Z5203 u26 26) u90 90),Z864,Z864⟩,⟨(R u104 Z1855 104),(R (R Z5785 u117 117) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2660 u116 116),Z6614,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4224,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R (R Z5320 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6044,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2964 121),(R (R Z6791 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z546,Z4439,Z546,Z546⟩,⟨Z1391,Z5435,Z1391,Z1391⟩,⟨Z2261,Z6232,Z2261,Z2261⟩,⟨Z3324,(R (R Z7032 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z701 78),(R Z4732 u127 127),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u1 Z1666 1),Z5633,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2427 u43 43),(R Z6412 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3593,(R Z7444 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3862,(R Z7765 u28 28),(R u20 Z158 20)⟩,⟨Z943,Z5241,Z943,Z943⟩,⟨Z1919,(R (R Z5859 u117 117) u127 127),Z1919,Z1919⟩,⟨(R Z2745 u61 61),Z6672,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4266 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R (R Z5352 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2140,Z6080,Z2140,Z2140⟩,⟨(R u121 Z3048 121),Z6831,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z576,Z4516,Z576,Z576⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5457,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2282,Z6284,Z2282,Z2282⟩,⟨Z3378,(R (R Z7126 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4793 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,Z5665,Z1726,Z1726⟩,⟨(R (R Z2479 u40 40) u64 64),Z6460,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3647,(R (R Z7499 u52 52) u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R Z7594 u28 28),(R u65 Z23 65)⟩,⟨Z783,(R Z4845 u117 117),Z783,Z783⟩,⟨Z1761,Z5725,Z1761,Z1761⟩,⟨(R u57 Z2522 57),Z6524,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3931,(R (R Z7828 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z5272,Z1046,Z1046⟩,⟨Z1977,Z5974,Z1977,Z1977⟩,⟨(R u120 Z2913 120),Z6735,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z440,(R (R (R Z4300 u26 26) u90 90) u117 117),Z440,Z440⟩,⟨(R u57 Z1250 57),(R (R Z5377 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2188,Z6136,Z2188,Z2188⟩,⟨(R u126 Z3198 126),(R (R Z6879 u52 52) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z596,Z4622,Z596,Z596⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5499 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2339,(R (R Z6342 u52 52) u116 116),Z2339,Z2339⟩,⟨Z3446,Z7240,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R Z4893 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z5761,Z1818,Z1818⟩,⟨(R Z2611 u118 118),(R (R (R Z6562 u28 28) u52 52) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4036 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1113,Z5301,Z1113,Z1113⟩,⟨(R u71 Z2023 71),Z6014,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),(R (R Z6762 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4344,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1370,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1370,Z1370⟩,⟨(R u107 Z2239 107),(R Z6194 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6976,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4668,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1643,Z5609,Z1643,Z1643⟩,⟨(R u126 Z2386 126),Z6378,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,Z7309,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R Z7738 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5209,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1868 u116 116),(R Z5822 u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2664 u116 116),Z6632,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4229,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R (R Z5325 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6054,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6804 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z551,Z4462,Z551,Z551⟩,⟨Z1427,(R Z5439 u117 117),Z1427,Z1427⟩,⟨(R u107 Z2270 107),Z6242,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3333,(R Z7043 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z705,Z4774,Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z5639 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2434 107),Z6424,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3610,(R (R Z7459 u52 52) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z163,Z3868,Z7772,Z163⟩,⟨(R Z966 u84 84),Z5248,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1923 u117 117),(R (R Z5871 u117 117) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2789 62),(R (R Z6702 u52 52) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4275 u26 26) u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1184,(R (R Z5357 u26 26) u90 90),Z1184,Z1184⟩,⟨Z2149,(R (R Z6096 u52 52) u116 116),Z2149,Z2149⟩,⟨Z3071,(R Z6839 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z580,Z4528,Z580,Z580⟩,⟨(R u126 Z1541 126),(R Z5463 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2286,Z6296,Z2286,Z2286⟩,⟨Z3386,(R (R Z7150 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4798 u26 26) u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,(R Z5671 u127 127),Z1740,Z1740⟩,⟨Z2487,Z6478,Z2487,Z2487⟩,⟨Z3656,Z7513,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,(R Z7524 u28 28),(R u1 Z7 1)⟩,⟨Z754,(R Z4812 u127 127),Z754,Z754⟩,⟨Z1749,Z5696,Z1749,Z1749⟩,⟨Z2493,Z6492,Z2493,Z2493⟩⟩,⟨⟨Z189,Z3877,(R (R Z7794 u52 52) u116 116),Z189⟩,⟨(R u20 Z973 20),Z5258,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1945 u40 40),Z5906,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2837,Z6714,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4284 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1199 20),(R (R Z5363 u26 26) u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2162,Z6112,Z2162,Z2162⟩,⟨Z3107,(R (R Z6854 u52 52) u116 116),Z3107,Z3107⟩⟩,⟨⟨Z585,Z4559,Z585,Z585⟩,⟨(R u29 Z1555 29),Z5471,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2297,Z6308,Z2297,Z2297⟩,⟨Z3415,(R (R Z7172 u52 52) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R (R Z7621 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z791,Z4861,Z791,Z791⟩,⟨Z1771,(R Z5734 u117 117),Z1771,Z1771⟩,⟨(R u121 Z2548 121),(R Z6536 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z3990,(R (R Z7849 u52 52) u116 116),Z270⟩,⟨Z1076,Z5286,Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z5984,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2936 57),(R (R Z6746 u52 52) u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u78 Z477 78),(R (R (R Z4310 u26 26) u90 90) u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5391 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2221 107),(R (R Z6164 u52 52) u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3205 126),(R (R Z6915 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u29 Z618 29),(R Z4636 u117 117),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1606,Z5590,Z1606,Z1606⟩,⟨Z2348,Z6356,Z2348,Z2348⟩,⟨Z3472,(R Z7254 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,(R Z7693 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R (R Z5195 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5768,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R Z2635 u52 52),Z6586,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4048 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),(R (R Z5309 u117 117) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 Z2067 104),Z6026,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2957 121),Z6780,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z525,(R Z4367 u127 127),Z525,Z525⟩,⟨Z1379,(R (R (R Z5411 u26 26) u90 90) u127 127),Z1379,Z1379⟩,⟨Z2254,Z6208,Z2254,Z2254⟩,⟨(R u126 Z3306 126),(R Z6998 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z691 78),Z4702,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1652,(R Z5616 u127 127),Z1652,Z1652⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z6396 u52 52) u116 116),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3550,(R (R Z7393 u52 52) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R Z7751 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5218 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R Z5837 u127 127),Z1893,Z1893⟩,⟨Z2731,(R (R Z6648 u52 52) u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z336 7),Z4248,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R (R Z5344 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),(R Z6064 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6812,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z561,Z4486,Z561,Z561⟩,⟨(R Z1443 u90 90),Z5446,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2275 107),(R Z6254 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3352,Z7074,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4784 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R (R Z5649 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2455,(R (R Z6442 u52 52) u116 116),Z2455,Z2455⟩,⟨Z3618,(R (R Z7484 u52 52) u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R (R Z7562 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z775,Z4831,Z775,Z775⟩,⟨Z1754,Z5709,Z1754,Z1754⟩,⟨Z2499,Z6502,Z2499,Z2499⟩⟩,⟨⟨Z194,Z3881,Z7812,Z194⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5263,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u104 Z1952 104),Z5958,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2848 u56 56),Z6723,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4292 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1217 120),(R (R Z5368 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2175,Z6120,Z2175,Z2175⟩,⟨Z3120,Z6860,Z3120,Z3120⟩⟩,⟨⟨Z589,Z4570,Z589,Z589⟩,⟨Z1563,Z5486,Z1563,Z1563⟩,⟨Z2313,Z6316,Z2313,Z2313⟩,⟨Z3427,Z7198,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7634,(R u65 Z32 65)⟩,⟨(R u78 Z798 78),(R Z4867 u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1791 u43 43),Z5741,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2581 u52 52),(R Z6544 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u78 Z290 78),Z4006,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1088,(R Z5291 u127 127),Z1088,Z1088⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5996,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2945 57),Z6752,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4322,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1358,(R (R (R Z5396 u26 26) u90 90) u127 127),Z1358,Z1358⟩,⟨(R u107 Z2225 107),Z6176,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3229,Z6926,Z3229,Z3229⟩⟩,⟨⟨(R u78 Z632 78),(R Z4647 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5598,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2360 62),(R Z6364 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3505,Z7269,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,Z7706,(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R (R Z5200 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1849 104),Z5777,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2656,(R (R Z6596 u52 52) u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),Z4206,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R (R Z5316 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6036,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2961 121),Z6787,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4430,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1388,Z5431,Z1388,Z1388⟩,⟨Z2258,Z6224,Z2258,Z2258⟩,⟨Z3321,(R (R Z7020 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z696 78),(R Z4716 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1658,Z5630,Z1658,Z1658⟩,⟨Z2409,Z6406,Z2409,Z2409⟩,⟨Z3579,Z7412,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z922 20),Z5237,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1899,(R Z5852 u127 127),Z1899,Z1899⟩,⟨(R Z2741 u61 61),Z6664,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4255 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z6072,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z6822,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z573,Z4506,Z573,Z573⟩,⟨(R u29 Z1458 29),(R Z5453 u127 127),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2279,Z6268,Z2279,Z2279⟩,⟨Z3373,Z7103,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4789 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,Z5661,Z1720,Z1720⟩,⟨(R (R Z2475 u40 40) u64 64),Z6452,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3642,(R Z7491 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R (R Z7586 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R Z779 u14 14),(R Z4837 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1758,(R Z5713 u117 117),Z1758,Z1758⟩,⟨(R u57 Z2509 57),Z6512,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3885,(R (R Z7817 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u29 Z1034 29),Z5269,(R u29 Z1034 29),(R u29 Z1034 29)⟩,⟨(R u104 Z1963 104),Z5968,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2858 120),(R (R Z6729 u52 52) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1228 120),(R (R Z5374 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2185,(R Z6130 u28 28),Z2185,Z2185⟩,⟨(R u62 Z3191 62),Z6866,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z593,Z4584,Z593,Z593⟩,⟨Z1584,Z5492,Z1584,Z1584⟩,⟨(R Z2320 u61 61),Z6334,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3437,(R (R Z7213 u52 52) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R Z7646 u28 28),(R u1 Z36 1)⟩,⟨Z809,Z4887,Z809,Z809⟩,⟨(R u107 Z1805 107),(R Z5748 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2596,(R Z6556 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z296,Z4022,Z296,Z296⟩,⟨Z1105,Z5296,Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6004,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z6758,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4338,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1364 u28 28),(R (R Z5401 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2236 107),Z6184,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6964,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4659 u117 117),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1639,(R Z5604 u117 117),Z1639,Z1639⟩,⟨(R u126 Z2380 126),Z6372,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3515,(R (R Z7290 u52 52) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R (R Z7730 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u20 Z877 20),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 Z1857 104),(R Z5788 u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2661 u116 116),Z6620,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4225,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R (R Z5321 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6046,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z547,Z4443,Z547,Z547⟩,⟨Z1392,Z5436,Z1392,Z1392⟩,⟨Z2262,Z6234,Z2262,Z2262⟩,⟨Z3326,(R (R Z7036 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4768 u26 26) u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u1 Z1672 1),(R Z5634 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2428 107),Z6416,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3594,(R Z7449 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z159,Z3863,(R (R (R Z7766 u28 28) u52 52) u116 116),Z159⟩,⟨Z958,Z5242,Z958,Z958⟩,⟨(R Z1920 u117 117),(R Z5862 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2777 62),(R (R Z6694 u52 52) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4272 u26 26) u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1175 71),(R (R Z5353 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2141,Z6086,Z2141,Z2141⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6832,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z577,Z4523,Z577,Z577⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5458,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2283,(R (R Z6288 u52 52) u116 116),Z2283,Z2283⟩,⟨Z3382,(R Z7128 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4794 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,Z5666,Z1729,Z1729⟩,⟨(R (R Z2480 u40 40) u64 64),Z6464,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3649,Z7503,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R u78 Z785 78),Z4847,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1762,(R Z5728 u117 117),Z1762,Z1762⟩,⟨(R u121 Z2535 121),(R (R Z6526 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3935,(R (R Z7830 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5273 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),Z5976,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6738 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4306 u26 26) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u107 Z2216 107),Z6148,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3199 126),(R (R Z6881 u52 52) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z597,Z4623,Z597,Z597⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5502 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2342,(R (R Z6344 u52 52) u116 116),Z2342,Z2342⟩,⟨Z3449,(R (R Z7246 u52 52) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,(R (R Z7658 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R Z4897 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z5763,Z1820,Z1820⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R (R Z6564 u28 28) u52 52) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z309 7),Z4042,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R Z5302 u127 127),Z1114,Z1114⟩,⟨(R u104 Z2058 104),Z6016,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2953 121),Z6772,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4356 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1372,(R (R Z5406 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u107 Z2240 107),(R Z6196 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3302 126),Z6984,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4670 u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1644,Z5610,Z1644,Z1644⟩,⟨(R u126 Z2388 126),Z6380,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3528,(R Z7358 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3824,(R (R (R Z7739 u28 28) u52 52) u116 116),Z88⟩,⟨(R (R Z912 u84 84) u90 90),Z5210,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨Z2665,Z6638,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),Z4236,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),Z6056,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6807,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z553,Z4464,Z553,Z553⟩,⟨Z1430,Z5441,Z1430,Z1430⟩,⟨(R u107 Z2271 107),Z6244,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3337,Z7045,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),Z4777,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z5642 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2438 107),Z6428,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3613,Z7460,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z180,Z3873,(R (R Z7774 u52 52) u116 116),Z180⟩,⟨(R Z967 u84 84),Z5252,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,Z5874,Z1924,Z1924⟩,⟨(R u62 Z2790 62),(R (R Z6704 u52 52) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4276 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u20 Z1187 20),(R (R Z5358 u26 26) u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2151,Z6100,Z2151,Z2151⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6841 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z581,(R Z4539 u117 117),Z581,Z581⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5465,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2287,Z6298,Z2287,Z2287⟩,⟨Z3388,(R (R Z7156 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),Z4800,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,(R Z5686 u127 127),Z1741,Z1741⟩,⟨(R u104 Z2488 104),Z6480,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3658,Z7514,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R (R (R Z7529 u28 28) u52 52) u116 116),(R u1 Z11 1)⟩,⟨Z758,Z4826,Z758,Z758⟩,⟨Z1750,(R Z5701 u127 127),Z1750,Z1750⟩,⟨(R u104 Z2495 104),(R Z6496 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R Z190 u84 84),Z3878,Z7800,(R Z190 u84 84)⟩,⟨(R u20 Z976 20),Z5260,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1949,Z5910,Z1949,Z1949⟩,⟨Z2839,Z6718,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4286 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1206 u56 56),(R (R Z5365 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2166,Z6114,Z2166,Z2166⟩,⟨Z3116,Z6856,Z3116,Z3116⟩⟩,⟨⟨Z586,Z4560,Z586,Z586⟩,⟨(R u29 Z1556 29),(R Z5472 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2304,(R Z6310 u28 28),Z2304,Z2304⟩,⟨Z3422,Z7179,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,(R (R Z7628 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u78 Z795 78),Z4862,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1787 u43 43),Z5736,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2556 u117 117),(R Z6538 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R Z271 u14 14),Z3992,(R (R Z7851 u52 52) u116 116),(R Z271 u14 14)⟩,⟨Z1077,Z5287,Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z5988,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z6748,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z479 78),(R (R (R Z4311 u26 26) u90 90) u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1341,(R (R Z5392 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u107 Z2222 107),Z6168,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3206 126),Z6918,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4644,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1614,Z5591,Z1614,Z1614⟩,⟨(R u62 Z2351 62),Z6358,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3473,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,(R Z7694 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R (R Z5196 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1845 104),Z5772,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2651,Z6588,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4191 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u118 118),(R Z5312 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6028,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2958 121),Z6782,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4422,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1381,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1381,Z1381⟩,⟨Z2255,Z6212,Z2255,Z2255⟩,⟨Z3318,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z692 78),(R Z4706 u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1654,Z5625,Z1654,Z1654⟩,⟨Z2401,Z6398,Z2401,Z2401⟩,⟨Z3572,Z7398,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z5221 u127 127),Z917,Z917⟩,⟨Z1894,(R Z5839 u117 117),Z1894,Z1894⟩,⟨Z2735,Z6652,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),(R Z4251 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R (R Z5345 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6066,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),Z6814,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z564,Z4494,Z564,Z564⟩,⟨(R (R Z1444 u84 84) u90 90),Z5447,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2276 107),(R Z6256 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3353,Z7078,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4786 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5652 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2458,(R (R Z6444 u52 52) u116 116),Z2458,Z2458⟩,⟨Z3619,(R (R Z7486 u52 52) u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R (R Z7566 u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z776,Z4832,Z776,Z776⟩,⟨Z1755,Z5710,Z1755,Z1755⟩,⟨(R u104 Z2500 104),Z6504,(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R (R Z7813 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5264 u117 117),Z1023,Z1023⟩,⟨(R u104 Z1954 104),Z5960,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2849 u56 56),Z6724,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4294 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1222,Z1222⟩,⟨Z2177,Z6122,Z2177,Z2177⟩,⟨(R Z3121 u116 116),(R (R Z6861 u52 52) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z590,(R Z4575 u117 117),Z590,Z590⟩,⟨(R u29 Z1566 29),(R Z5487 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2316 u61 61),Z6320,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3428,(R (R Z7200 u52 52) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,Z7637,(R u65 Z33 65)⟩,⟨(R u78 Z799 78),Z4881,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1794,(R Z5742 u127 127),Z1794,Z1794⟩,⟨(R Z2582 u52 52),(R Z6546 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u78 Z291 78),Z4010,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1098 u30 30),Z5292,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5998,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2946 57),(R Z6754 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4324,Z493,Z493⟩,⟨Z1359,(R (R Z5397 u26 26) u90 90),Z1359,Z1359⟩,⟨(R u107 Z2226 107),Z6178,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3230,Z6929,Z3230,Z3230⟩⟩,⟨⟨(R Z651 u93 93),(R Z4648 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1633,Z5600,Z1633,Z1633⟩,⟨(R u62 Z2362 62),Z6366,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3509,(R (R Z7270 u52 52) u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,(R (R Z7710 u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R (R Z5201 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1851 104),(R Z5778 u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2657,Z6600,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),Z4212,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R (R Z5317 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6040,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2962 121),Z6789,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4432,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1389,Z5432,Z1389,Z1389⟩,⟨Z2259,(R (R Z6226 u52 52) u116 116),Z2259,Z2259⟩,⟨Z3322,Z7024,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4719 u117 117) u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1659,(R Z5631 u127 127),Z1659,Z1659⟩,⟨(R Z2423 u43 43),Z6408,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3589,(R (R Z7421 u52 52) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7763 u28 28),Z141⟩,⟨(R u20 Z926 20),Z5239,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1902,(R Z5856 u127 127),Z1902,Z1902⟩,⟨(R Z2743 u61 61),(R (R Z6666 u52 52) u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4256 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R (R Z5350 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6076,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),Z6823,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z574,(R Z4510 u127 127),Z574,Z574⟩,⟨(R u29 Z1459 29),Z5454,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2280,Z6272,Z2280,Z2280⟩,⟨Z3375,(R (R Z7105 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4791 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5662 u127 127),Z1723,Z1723⟩,⟨(R Z2477 u64 64),(R Z6454 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3644,Z7492,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R Z7588 u28 28),(R u65 Z21 65)⟩,⟨(R Z780 u14 14),Z4839,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1759,Z5715,Z1759,Z1759⟩,⟨(R u57 Z2512 57),Z6518,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3886,(R (R Z7821 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1036,Z5270,Z1036,Z1036⟩,⟨(R u104 Z1965 104),Z5970,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6731,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),(R (R Z5375 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2186,(R Z6132 u28 28),Z2186,Z2186⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z6867 u52 52) u116 116),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z594,(R Z4586 u127 127),Z594,Z594⟩,⟨Z1585,(R Z5493 u127 127),Z1585,Z1585⟩,⟨Z2334,Z6336,Z2334,Z2334⟩,⟨Z3443,Z7220,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7648 u28 28),(R u1 Z37 1)⟩,⟨Z811,(R Z4888 u127 127),Z811,Z811⟩,⟨(R u107 Z1808 107),(R (R Z5749 u117 117) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6558 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z302 7),Z4026,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1108,(R Z5297 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6006,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2950 121),Z6760,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z516 u43 43),Z4340,(R Z516 u43 43),(R Z516 u43 43)⟩,⟨Z1368,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1368,Z1368⟩,⟨(R u107 Z2237 107),Z6188,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6965,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4660 u117 117),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1640,Z5606,Z1640,Z1640⟩,⟨(R u126 Z2382 126),Z6374,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,(R (R Z7292 u52 52) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3808,(R Z7735 u28 28),(R u65 Z69 65)⟩,⟨Z897,(R (R Z5206 u26 26) u90 90),Z897,Z897⟩,⟨Z1859,(R Z5819 u117 117),Z1859,Z1859⟩,⟨(R Z2662 u116 116),(R (R Z6621 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4227,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R (R Z5322 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2078 104),Z6048,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6797,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z548,Z4444,Z548,Z548⟩,⟨Z1393,Z5437,Z1393,Z1393⟩,⟨(R Z2264 u43 43),Z6236,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3328,Z7038,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z703 78),Z4771,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1689 65),Z5636,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,Z6418,Z2429,Z2429⟩,⟨Z3595,(R Z7450 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3864,(R Z7767 u28 28),(R u20 Z160 20)⟩,⟨Z961,(R Z5243 u117 117),Z961,Z961⟩,⟨(R Z1921 u117 117),(R Z5864 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2780 62),Z6698,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4273 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1177,(R (R Z5355 u26 26) u90 90),Z1177,Z1177⟩,⟨Z2145,Z6092,Z2145,Z2145⟩,⟨(R u121 Z3059 121),Z6833,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z578,Z4524,Z578,Z578⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5460 u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2284,Z6292,Z2284,Z2284⟩,⟨Z3384,(R Z7133 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,(R Z5668 u117 117),Z1734,Z1734⟩,⟨(R u104 Z2482 104),Z6468,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3651,(R (R Z7510 u52 52) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R (R Z7603 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u78 Z787 78),(R Z4848 u127 127),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1763,Z5730,Z1763,Z1763⟩,⟨(R u121 Z2541 121),(R (R Z6528 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z3955,(R (R Z7832 u52 52) u116 116),Z247⟩,⟨(R (R Z1073 u93 93) u117 117),Z5275,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z5978,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6741,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4307 u26 26) u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5380 u26 26) u90 90),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u107 Z2217 107),Z6154,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3200 126),(R (R Z6883 u52 52) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z598,Z4624,Z598,Z598⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5505 u117 117) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2344,Z6348,Z2344,Z2344⟩,⟨Z3469,(R Z7248 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R (R Z7665 u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R Z4899 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5764 u117 117),Z1822,Z1822⟩,⟨Z2613,Z6572,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z310 7),Z4044,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1116,(R Z5303 u117 117),Z1116,Z1116⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6020,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2954 121),Z6773,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z520,Z4362,Z520,Z520⟩,⟨Z1373,(R (R (R Z5407 u26 26) u90 90) u127 127),Z1373,Z1373⟩,⟨(R u107 Z2241 107),Z6200,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3303 126),(R (R Z6990 u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z687 78),Z4674,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1649,Z5611,Z1649,Z1649⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6386,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3531,(R Z7359 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R Z7745 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),Z5211,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1874,(R Z5828 u117 117),Z1874,Z1874⟩,⟨Z2722,Z6640,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z333 71),(R Z4239 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R (R Z5340 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6058,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z555,(R Z4466 u127 127),Z555,Z555⟩,⟨Z1439,(R Z5442 u127 127),Z1439,Z1439⟩,⟨(R u107 Z2272 107),Z6248,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3339,Z7049,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),Z4778,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z5645,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2440 107),Z6434,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3614,Z7465,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z182,Z3874,(R (R Z7780 u52 52) u116 116),Z182⟩,⟨(R Z968 u84 84),(R Z5254 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1929,Z5890,Z1929,Z1929⟩,⟨(R u62 Z2792 62),Z6708,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4281 u26 26) u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u20 Z1193 20),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2157,Z6104,Z2157,Z2157⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6844 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z582,(R Z4540 u117 117),Z582,Z582⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5466,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2288,Z6300,Z2288,Z2288⟩,⟨Z3390,(R (R Z7161 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),Z4801,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5691,Z1743,Z1743⟩,⟨(R u104 Z2489 104),Z6484,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3661,Z7515,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R (R Z7544 u52 52) u116 116),(R u1 Z12 1)⟩,⟨Z764,Z4828,Z764,Z764⟩,⟨Z1752,(R (R Z5704 u117 117) u127 127),Z1752,Z1752⟩,⟨(R u104 Z2497 104),Z6498,(R u104 Z2497 104),(R u104 Z2497 104)⟩⟩,⟨⟨(R Z191 u84 84),Z3879,(R (R Z7801 u52 52) u116 116),(R Z191 u84 84)⟩,⟨(R u20 Z982 20),Z5261,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1950 u40 40),Z5954,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2840,Z6719,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4288 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R (R Z5366 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2171,Z6116,Z2171,Z2171⟩,⟨(R Z3118 u116 116),Z6857,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z587,Z4562,Z587,Z587⟩,⟨(R u29 Z1557 29),Z5483,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2306,(R Z6312 u28 28),Z2306,Z2306⟩,⟨Z3424,Z7185,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3753,(R (R Z7630 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u78 Z796 78),(R Z4864 u117 117),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1788,(R Z5737 u127 127),Z1788,Z1788⟩,⟨Z2560,(R Z6540 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u78 Z287 78),Z3998,(R (R Z7852 u52 52) u116 116),(R u78 Z287 78)⟩,⟨Z1079,(R Z5288 u117 117),Z1079,Z1079⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5990 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2940 57),Z6749,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z481,(R (R (R Z4312 u26 26) u90 90) u127 127),Z481,Z481⟩,⟨Z1352,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1352,Z1352⟩,⟨(R u107 Z2223 107),Z6170,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3209 126),Z6920,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4645 u127 127),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5596,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2354 62),Z6360,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3501,Z7262,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R (R Z5197 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1846,(R Z5773 u127 127),Z1846,Z1846⟩,⟨Z2652,Z6592,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4192 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u118 118),(R (R Z5314 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6032,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2959 121),(R Z6783 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4424,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1384,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),Z1384,Z1384⟩,⟨Z2256,Z6218,Z2256,Z2256⟩,⟨Z3319,Z7003,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z693 78),(R Z4707 u127 127),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1655,Z5626,Z1655,Z1655⟩,⟨Z2403,Z6400,Z2403,Z2403⟩,⟨Z3574,Z7400,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R Z7755 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z918 20),Z5235,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1895,(R Z5842 u127 127),Z1895,Z1895⟩,⟨Z2738,Z6658,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z339 7),(R Z4252 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R (R Z5346 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6068,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),(R (R Z6816 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4498 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1445 u84 84),Z5448,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2277 107),Z6260,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3355,Z7079,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4787 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z5655,Z1706,Z1706⟩,⟨Z2461,Z6448,Z2461,Z2461⟩,⟨Z3620,(R (R Z7488 u52 52) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R Z7578 u28 28),(R u1 Z18 1)⟩,⟨Z777,Z4833,Z777,Z777⟩,⟨Z1756,Z5711,Z1756,Z1756⟩,⟨Z2503,Z6506,Z2503,Z2503⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,Z7814,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1027,Z5266,Z1027,Z1027⟩,⟨Z1957,Z5962,Z1957,Z1957⟩,⟨(R Z2850 u56 56),Z6725,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4295 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1223 120),(R (R Z5371 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2180,Z6124,Z2180,Z2180⟩,⟨(R Z3123 u116 116),Z6863,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z591,(R Z4576 u117 117),Z591,Z591⟩,⟨Z1571,Z5488,Z1571,Z1571⟩,⟨(R Z2318 u61 61),Z6324,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3430,Z7202,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R (R Z7641 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u78 Z800 78),(R Z4882 u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u107 Z1796 107),(R Z5743 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2585,(R Z6548 u28 28),Z2585,Z2585⟩⟩,⟨⟨Z292,Z4012,Z292,Z292⟩,⟨(R Z1102 u30 30),Z5293,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2016 71),Z6000,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z6756,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z496,Z4330,Z496,Z496⟩,⟨Z1360,(R (R Z5398 u26 26) u90 90),Z1360,Z1360⟩,⟨(R u107 Z2230 107),Z6180,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3231,Z6931,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z679 78),Z4654,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1637,Z5601,Z1637,Z1637⟩,⟨(R u62 Z2365 62),Z6368,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3510,(R (R Z7276 u52 52) u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,(R (R Z7716 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z859,(R (R Z5202 u26 26) u90 90),Z859,Z859⟩,⟨Z1853,(R Z5782 u127 127),Z1853,Z1853⟩,⟨Z2658,Z6608,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),Z4216,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R (R Z5319 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2074 104),Z6042,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2963 121),Z6790,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z540,Z4437,Z540,Z540⟩,⟨Z1390,Z5433,Z1390,Z1390⟩,⟨Z2260,(R (R Z6228 u52 52) u116 116),Z2260,Z2260⟩,⟨Z3323,Z7026,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z700 78),(R Z4730 u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u1 Z1663 1),Z5632,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2425,(R Z6410 u28 28),Z2425,Z2425⟩,⟨Z3591,(R (R Z7442 u52 52) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3861,(R (R (R Z7764 u28 28) u52 52) u116 116),(R u20 Z157 20)⟩,⟨Z928,Z5240,Z928,Z928⟩,⟨Z1908,(R Z5858 u117 117),Z1908,Z1908⟩,⟨(R Z2744 u61 61),(R (R Z6668 u52 52) u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4263 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z6077,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6829 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z575,(R Z4511 u127 127),Z575,Z575⟩,⟨(R u29 Z1461 29),Z5456,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2281,Z6278,Z2281,Z2281⟩,⟨Z3376,(R (R Z7116 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4792 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,Z5664,Z1724,Z1724⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6456 u28 28),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3645,Z7494,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R Z7593 u28 28),(R u65 Z22 65)⟩,⟨(R Z782 u14 14),Z4842,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1760,(R Z5716 u127 127),Z1760,Z1760⟩,⟨(R u57 Z2518 57),Z6520,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3895,Z7827,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u29 Z1038 29),Z5271,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z1975 u118 118),Z5972,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6733,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨Z436,(R (R (R Z4299 u26 26) u90 90) u117 117),Z436,Z436⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5376 u26 26) u90 90),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2187,Z6134,Z2187,Z2187⟩,⟨(R u126 Z3195 126),(R (R Z6872 u52 52) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z595,(R Z4587 u127 127),Z595,Z595⟩,⟨(R Z1600 u93 93),(R Z5498 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2336,Z6340,Z2336,Z2336⟩,⟨Z3445,(R (R Z7225 u52 52) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7649 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4892,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z5752 u127 127),Z1814,Z1814⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6560 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z306 7),Z4030,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1110,(R Z5299 u117 117),Z1110,Z1110⟩,⟨(R u71 Z2022 71),Z6008,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6761,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4342,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1369,(R (R Z5403 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u107 Z2238 107),Z6192,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6969 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4666,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1642,(R Z5607 u127 127),Z1642,Z1642⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6376,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3524,Z7308,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R Z7737 u28 28),(R u65 Z70 65)⟩,⟨Z909,(R (R (R Z5207 u26 26) u90 90) u127 127),Z909,Z909⟩,⟨(R u104 Z1862 104),Z5821,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2663 u116 116),(R (R Z6622 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4228,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6800,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z550,Z4446,Z550,Z550⟩,⟨Z1426,Z5438,Z1426,Z1426⟩,⟨(R u107 Z2269 107),Z6240,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3331,Z7040,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z704 78),Z4772,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1692 65),(R Z5637 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2432 107),Z6420,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3596,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3866,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u20 Z161 20)⟩,⟨(R Z964 u84 84),(R Z5246 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1922 u117 117),(R (R Z5865 u117 117) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2781 62),Z6700,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4274 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R (R Z5356 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2147,(R (R Z6094 u52 52) u116 116),Z2147,Z2147⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6837 u52 52) u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z579,Z4526,Z579,Z579⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5462,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2285,Z6294,Z2285,Z2285⟩,⟨Z3385,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4797 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,Z5670,Z1735,Z1735⟩,⟨(R u104 Z2485 104),Z6472,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3653,(R Z7512 u28 28),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R (R Z7610 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R u78 Z788 78),(R Z4855 u117 117),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1764,(R Z5731 u127 127),Z1764,Z1764⟩,⟨(R u121 Z2542 121),Z6532,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z3986 u26 26) u90 90),(R (R Z7838 u52 52) u116 116),(R Z268 u14 14)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5276 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z5980,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6744,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z470,(R (R Z4308 u26 26) u90 90),Z470,Z470⟩,⟨(R u121 Z1276 121),(R (R (R Z5381 u26 26) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2219 107),Z6160,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3202 126),(R (R Z6899 u52 52) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,Z4630,Z599,Z599⟩,⟨(R Z1604 u127 127),(R Z5508 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2345,Z6352,Z2345,Z2345⟩,⟨Z3470,(R Z7249 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,(R (R Z7676 u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R (R Z4900 u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,Z5766,Z1827,Z1827⟩,⟨Z2632,Z6576,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),(R Z4046 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,(R Z5306 u127 127),Z1119,Z1119⟩,⟨(R u104 Z2061 104),(R (R Z6022 u52 52) u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2955 121),(R (R Z6777 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z522,Z4364,Z522,Z522⟩,⟨Z1375,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1375,Z1375⟩,⟨Z2242,Z6202,Z2242,Z2242⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6992 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4691 u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1650,(R Z5613 u117 117),Z1650,Z1650⟩,⟨(R u126 Z2391 126),Z6392,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),Z5214,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,(R Z5831 u127 127),Z1879,Z1879⟩,⟨Z2723,Z6644,Z2723,Z2723⟩⟩,⟨⟨Z334,(R Z4240 u117 117),Z334,Z334⟩,⟨(R u7 Z1149 7),(R (R Z5341 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z6060,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6810,Z3018,Z3018⟩⟩,⟨⟨Z557,(R Z4467 u127 127),Z557,Z557⟩,⟨(R (R Z1441 u84 84) u90 90),Z5443,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2273 107),Z6250,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3341,(R (R Z7051 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z713 7),Z4779,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z5646 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u127 127),Z6436,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3615,(R (R Z7466 u52 52) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z185,Z3875,(R (R Z7785 u52 52) u116 116),Z185⟩,⟨Z969,Z5256,Z969,Z969⟩,⟨Z1931,Z5898,Z1931,Z1931⟩,⟨Z2825,(R (R Z6710 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4282 u26 26) u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u20 Z1194 20),(R (R Z5361 u26 26) u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2159,Z6106,Z2159,Z2159⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z583,Z4548,Z583,Z583⟩,⟨Z1553,Z5467,Z1553,Z1553⟩,⟨Z2294,Z6304,Z2294,Z2294⟩,⟨Z3412,(R (R Z7168 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z749 71),Z4803,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z5692 u127 127),Z1744,Z1744⟩,⟨Z2490,(R (R Z6486 u52 52) u116 116),Z2490,Z2490⟩,⟨Z3663,(R (R Z7520 u52 52) u116 116),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40237 ok40237)
