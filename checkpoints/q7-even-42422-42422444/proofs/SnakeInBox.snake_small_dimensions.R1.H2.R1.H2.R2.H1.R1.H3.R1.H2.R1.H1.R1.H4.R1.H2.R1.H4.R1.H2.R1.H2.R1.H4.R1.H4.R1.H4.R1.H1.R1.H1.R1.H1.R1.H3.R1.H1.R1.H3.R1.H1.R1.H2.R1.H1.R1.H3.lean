import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s31924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060483112) (lf 7969786164642314584102) (lf 57349)) (node (lf 1035923583015338118) (lf 128653330301004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1744981) (lf 136347495694408) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 101165404733448) (lf 8121147479) (lf 8121147479))) (node (node (lf 352267) (lf 116557293027412) (lf 1044957172092092478) (lf 352267)) (node (lf 11216124826914795094032) (lf 116553870311464) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610379350171) (lf 1144030862041186388) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 1071971067906097160) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 10469802008) (lf 10403094675) (lf 10403094675)) (node (lf 5033730115) (lf 128654404042828) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 9372063008604333998182) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 7305703368091958116372) (lf 3490121) (lf 3490121))) (node (node (lf 2214846491) (lf 1053962166686400536) (lf 2214846491) (lf 2214846491)) (node (lf 1053962173398212746) (lf 1144030866470584404) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826438324303) (lf 1103489671985922086) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506545) (lf 1044949473094664218) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597573) (lf 126455380754443) (lf 1044943976341749798) (lf 1597573)) (node (lf 129204227498147) (lf 1053962170041974874) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510330671253) (lf 1053958868151468108) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775456441) (lf 936838887815544840) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 385041) (lf 139646433148939) (lf 1044946177512521798) (lf 385041)) (node (lf 169328146415636) (lf 6711590952) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332690034775) (lf 131948912345174) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 7305577262904345001996) (lf 3162395) (lf 3162395))) (node (node (lf 116558232961156) (lf 12886310936) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042054213) (lf 139649520484438) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 1103463281961631756) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 1044949472692011028) (lf 3391829) (lf 3391829))) (node (node (lf 14966579355) (lf 12886179880) (lf 14966579355) (lf 14966579355)) (node (lf 7449747535) (lf 12885721184) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 134705745100848) (lf 131407411994831) (lf 131407411994831)) (node (lf 3408255) (lf 1044931881311010848) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409392645) (lf 12885721099) (lf 7674728336952530599984) (lf 1409392645)) (node (lf 1062946280693907620) (lf 1144050655263965304) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106603593) (lf 128649974775884) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884026638398) (lf 972874282441244680) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1302663) (lf 128649974775819) (lf 1071984268622544976) (lf 1302663)) (node (lf 1556650) (lf 136347495727144) (lf 1556650) (lf 1556650)) (node (lf 139652943790238) (lf 1035947767908565082) (lf 139652943790238) (lf 139652943790238)) (node (lf 3457321) (lf 7453250294686092181516) (lf 3457321) (lf 3457321))) (node (node (lf 48929945346057) (lf 139650862661656) (lf 48929945346057) (lf 48929945346057)) (node (lf 98531217785703672605851654) (lf 1117019162968784998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098570) (lf 134702523645972) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375457) (lf 7969732112650693017622) (lf 3375457) (lf 3375457))) (node (node (lf 105563922088080) (lf 119858311430234) (lf 105563922088080) (lf 105563922088080)) (node (lf 16040845519) (lf 1144042961098489962) (lf 16040845519) (lf 16040845519)) (node (lf 202317723467824) (lf 1103500669249847366) (lf 202317723467824) (lf 202317723467824)) (node (lf 9060401176) (lf 8191102056431446442020) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 581639) (lf 128652189450312) (lf 1071964475802632260) (lf 581639)) (node (lf 11879702695) (lf 12885606440) (lf 11879702695) (lf 11879702695)) (node (lf 53332287234073) (lf 116554675699796) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326211) (lf 909834881834975240) (lf 3326211) (lf 3326211))) (node (node (lf 5436088337) (lf 1117019159478976523) (lf 5436088337) (lf 5436088337)) (node (lf 1564847) (lf 136352328155256) (lf 1564847) (lf 1564847)) (node (lf 6778806339) (lf 1080992560946430048) (lf 6778806339) (lf 6778806339)) (node (lf 3277119) (lf 7305586274501646270484) (lf 3277119) (lf 3277119))) (node (node (lf 8043492070650799079562) (lf 136347495530520) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 44535120437257) (lf 139650862661704) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071985919098699946) (lf 1103472079396962336) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3359083) (lf 7969930271034297679894) (lf 3359083) (lf 3359083))) (node (node (lf 2751766563) (lf 136352328024184) (lf 2751766563) (lf 2751766563)) (node (lf 14027440272) (lf 1117009263874179144) (lf 14027440272) (lf 14027440272)) (node (lf 811091) (lf 891794094777597960) (lf 811091) (lf 811091)) (node (lf 116558702633044) (lf 8191237164420267802660) (lf 116558702633044) (lf 116558702633044))))) (node (node (node (node (lf 548869) (lf 128652189450280) (lf 891813892429758502) (lf 548869)) (node (lf 26940786647049) (lf 116558702313556) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522515988) (lf 136347495727176) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114800375) (lf 747685501624123400) (lf 17114800375) (lf 17114800375))) (node (node (lf 1400971) (lf 1053958868151468039) (lf 1044943978355015748) (lf 1400971)) (node (lf 106114751766673) (lf 128649974612008) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066907) (lf 119853479051350) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 127558247759880) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 139648446742552) (lf 14161240211) (lf 14161240211)) (node (lf 13624713411) (lf 116559776055380) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 9372063014101892137072) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342667) (lf 972878684514615316) (lf 3342667) (lf 3342667))) (node (node (lf 2080595991) (lf 131948912312344) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921869) (lf 126456722931798) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332567638062) (lf 1103500667102363686) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3252619) (lf 828752502127362080) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 139649520484363) (lf 1044957170481479718) (lf 1204363)) (node (lf 8633859947400709554314) (lf 131951865233504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9003002017000365523092) (lf 6443155532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521933496) (lf 101166210138120) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 385055) (lf 1035947767908483083) (lf 8781587036667273412678) (lf 385055)) (node (lf 16577405095) (lf 1053962166686400552) (lf 16577405095) (lf 16577405095)) (node (lf 69825498701903) (lf 1080990361923141718) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293467) (lf 8191020978444014092300) (lf 3293467) (lf 3293467))) (node (node (lf 47830836387863) (lf 136350985551896) (lf 47830836387863) (lf 47830836387863)) (node (lf 97926681079912863791333380) (lf 1053962171115716698) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076843046387410583718) (lf 1103478675124649996) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539285) (lf 6051252714582900473878) (lf 3539285) (lf 3539285))) (node (node (lf 1318945) (lf 10469687336) (lf 1318945) (lf 1318945)) (node (lf 6375989319) (lf 136352327729248) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452495) (lf 134704671424600) (lf 140203773452495) (lf 140203773452495)) (node (lf 10470088715) (lf 1044943975939096608) (lf 10470088715) (lf 10470088715)))) (node (node (node (lf 4630814725) (lf 131954281341040) (lf 1044943977012838448) (lf 4630814725)) (node (lf 1433647) (lf 11543429160) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 126450683117644) (lf 66526963769431) (lf 66526963769431)) (node (lf 140203773386943) (lf 108863999754248) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1695903) (lf 136348770959456) (lf 1695903) (lf 1695903)) (node (lf 12752076954) (lf 1117024657037197352) (lf 12752076954) (lf 12752076954)) (node (lf 53332690018385) (lf 1144034160576069722) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309867) (lf 999900281742016524) (lf 3309867) (lf 3309867))) (node (node (lf 48930482233353) (lf 6443040792) (lf 48930482233353) (lf 48930482233353)) (node (lf 113263053914246) (lf 1117024660526923888) (lf 113263053914246) (lf 113263053914246)) (node (lf 13355938164155175485482) (lf 1103512760522489876) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3490145) (lf 7969741119849947774998) (lf 3490145) (lf 3490145))) (node (node (lf 2885984291) (lf 136350985846904) (lf 2885984291) (lf 2885984291)) (node (lf 62127843434573) (lf 5771984968) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 1103500669920936016) (lf 132507191877809) (lf 132507191877809)) (node (lf 9060515864) (lf 7969786163542802956324) (lf 9060515864) (lf 9060515864)))) (node (node (node (lf 22541666164741) (lf 119852807847947) (lf 999907981276201030) (lf 22541666164741)) (node (lf 12819226795) (lf 128655746220072) (lf 12819226795) (lf 12819226795)) (node (lf 1777876) (lf 1117009263874195540) (lf 1777876) (lf 1777876)) (node (lf 3383707) (lf 127556502716424) (lf 3383707) (lf 3383707))) (node (node (lf 14026940557) (lf 1117021358502264843) (lf 14026940557) (lf 14026940557)) (node (lf 17114325151) (lf 11543429192) (lf 17114325151) (lf 17114325151)) (node (lf 6913024035) (lf 1144050653250650208) (lf 6913024035) (lf 6913024035)) (node (lf 3547567) (lf 1044917586854330388) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 116554675683352) (lf 86322065875085) (lf 86322065875085)) (node (lf 12101460473106039078920) (lf 12885688396) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131957302050988) (lf 1103478676735262756) (lf 131957302050988) (lf 131957302050988)) (node (lf 3506539) (lf 1044953870872805398) (lf 3506539) (lf 3506539))) (node (node (lf 11544076450) (lf 10469687368) (lf 11544076450) (lf 11544076450)) (node (lf 16107839632) (lf 126450683002952) (lf 16107839632) (lf 16107839632)) (node (lf 2023669) (lf 720658405899026440) (lf 2023669) (lf 2023669)) (node (lf 10469769227) (lf 1044943976207532068) (lf 10469769227) (lf 10469769227))))) (node (node (node (node (lf 286739) (lf 139646432772107) (lf 999900283486847014) (lf 286739)) (node (lf 1400875) (lf 1080980469271363668) (lf 1400875) (lf 1400875)) (node (lf 119311307530437) (lf 1144040757645852744) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089207) (lf 936836688792256520) (lf 2089207) (lf 2089207))) (node (node (lf 9887797105876965343236) (lf 119855827861590) (lf 7969930296323065118788) (lf 9887797105876965343236)) (node (lf 864788446912544912) (lf 981901273039798312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253867162) (lf 6711672918) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227925) (lf 5903624713299868942348) (lf 3227925) (lf 3227925))) (node (node (lf 1677893637) (lf 116553870016536) (lf 1677893637) (lf 1677893637)) (node (lf 14161600707) (lf 1117009267364134996) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 134701985955848) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 7969876226739257507860) (lf 3457357) (lf 3457357))) (node (node (lf 6375596055) (lf 131948912345112) (lf 6375596055) (lf 6375596055)) (node (lf 12248998395249496195084) (lf 139650862661718) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203907735787) (lf 134702523826218) (lf 140203907735787) (lf 140203907735787)) (node (lf 3449251) (lf 8191093047033168429088) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 12885524491) (lf 7969885246033140170794) (lf 1597587)) (node (lf 95119232770189) (lf 131951865233508) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 131948912230476) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007261) (lf 972868784883023880) (lf 2007261) (lf 2007261))) (node (node (lf 1187979) (lf 1117012562409111563) (lf 1071984267951456326) (lf 1187979)) (node (lf 104465954029718) (lf 6711672872) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825364418591) (lf 1117021358502264918) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277089) (lf 7231817308207136849932) (lf 3277089) (lf 3277089))) (node (node (lf 10256777031044682629126) (lf 12885606424) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 116561454579844) (lf 126455380754528) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355549880550) (lf 1103492968776024076) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391835) (lf 7969714098252183502870) (lf 3391835) (lf 3391835))) (node (node (lf 10625756950164884619280) (lf 128653330300968) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027448519) (lf 131954281152612) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762365821102) (lf 1103512763341062206) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 10469179403) (lf 1044949473497317408) (lf 10469179403) (lf 10469179403)))) (node (node (node (lf 11074183301) (lf 139650862661643) (lf 1044957171152568368) (lf 11074183301)) (node (lf 7449485359) (lf 126455380754472) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882073) (lf 139646433263692) (lf 66526426882073) (lf 66526426882073)) (node (lf 140203706269886) (lf 122058139484168) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1140957193) (lf 128649974808587) (lf 1140957193) (lf 1140957193)) (node (lf 1432213954964602910) (lf 116561118855252) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1585320401457315920) (lf 9371999951612480929882) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244337) (lf 8191264172823892541452) (lf 3244337) (lf 3244337))) (node (node (lf 1270064574955216906) (lf 136347495497752) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 1035941177349128326) (lf 12885606472) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962059) (lf 1103489670912180246) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424613) (lf 891813891356016662) (lf 3424613) (lf 3424613))) (node (node (lf 11208532131) (lf 116561118724180) (lf 11208532131) (lf 11208532131)) (node (lf 53331750395921) (lf 131948912148552) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367919587536) (lf 134706148212846) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 136348502523928) (lf 936849888569327652) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 40134926082057) (lf 128649974611979) (lf 999910180299456586) (lf 40134926082057)) (node (lf 16040583343) (lf 5100863528) (lf 16040583343) (lf 16040583343)) (node (lf 16644776148) (lf 116554944217172) (lf 16644776148) (lf 16644776148)) (node (lf 3260681) (lf 999907975236206600) (lf 3260681) (lf 3260681))) (node (node (lf 936845490254913676) (lf 1144046255204073483) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 106115288670369) (lf 131952938975304) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442819) (lf 1117021358502264932) (lf 15772442819) (lf 15772442819)) (node (lf 3162439) (lf 1044923084412551188) (lf 3162439) (lf 3162439))) (node (node (lf 121506840682645) (lf 1144030862041055256) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291179273090748661770) (lf 131954281152588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 1103490771363348516) (lf 62129856929871) (lf 62129856929871)) (node (lf 3285391) (lf 7453250302382673575962) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 126454307012680) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 139646433149000) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 101165136265224) (lf 2023635) (lf 2023635)) (node (lf 128653330300939) (lf 8781587017975575740452) (lf 128653330300939) (lf 128653330300939))))) (node (node (node (node (lf 1106053) (lf 116559775957003) (lf 7674728331454972461094) (lf 1106053)) (node (lf 10994736874783047434250) (lf 126454307012694) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 117112149942421) (lf 1117024657037197384) (lf 117112149942421) (lf 117112149942421)) (node (lf 25233924214) (lf 747687700647411720) (lf 25233924214) (lf 25233924214))) (node (node (lf 702640716170477700) (lf 126450683002891) (lf 1044953873959813188) (lf 702640716170477700)) (node (lf 1080969475564863632) (lf 1080980466318344232) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14832853205) (lf 136347495694422) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 6493920523659648335884) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670533) (lf 128649974317080) (lf 117108525670533) (lf 117108525670533)) (node (lf 8338874188302428700867) (lf 11543543894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 134704133701640) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244369) (lf 1044943975133790228) (lf 3244369) (lf 3244369))) (node (node (lf 12819112095) (lf 1144042956669141016) (lf 12819112095) (lf 12819112095)) (node (lf 1695823) (lf 1053962172457893978) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 1103489672657010736) (lf 132507192058063) (lf 132507192058063)) (node (lf 3219847) (lf 7674593220167616217120) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 119859653066763) (lf 936849889374634032) (lf 872488965)) (node (lf 130304007577765) (lf 1080992563899269226) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151174) (lf 119853479051340) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826438225983) (lf 855780690384781320) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695889) (lf 9060515936) (lf 1044953874362466378) (lf 1695889)) (node (lf 135252682260630) (lf 139646433230888) (lf 135252682260630) (lf 135252682260630)) (node (lf 140202699612367) (lf 1035947767908532314) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 6272613637970259607564) (lf 3260711) (lf 3260711))) (node (node (lf 13745439023113) (lf 126456722931736) (lf 13745439023113) (lf 13745439023113)) (node (lf 56630151028807) (lf 128654404042852) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355549880550) (lf 1103512759985618956) (lf 136355549880550) (lf 136355549880550)) (node (lf 3244383) (lf 6125057705276382412822) (lf 3244383) (lf 3244383))) (node (node (lf 864779649745649808) (lf 11544002632) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14966972619) (lf 1117019164310962278) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 1103500669115629636) (lf 62129856716849) (lf 62129856716849)) (node (lf 12885098503) (lf 1044957170078826528) (lf 12885098503) (lf 12885098503)))) (node (node (node (lf 1105927) (lf 119855827861576) (lf 936856486981271620) (lf 1105927)) (node (lf 4228243495) (lf 139649520484392) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865737) (lf 1117024657037197388) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 972881979022753800) (lf 3227907) (lf 3227907))) (node (node (lf 2214731785) (lf 139646433263623) (lf 2214731785) (lf 2214731785)) (node (lf 17114341567) (lf 12886311012) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401054597152) (lf 131948912345184) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506485) (lf 8191327223218675843084) (lf 3506485) (lf 3506485))) (node (node (lf 120407060603027) (lf 6443073560) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933703852103) (lf 126456722931784) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458690250) (lf 1103512760656707606) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3359079) (lf 7674728322658879438870) (lf 3359079) (lf 3359079))) (node (node (lf 15235080355) (lf 12886179940) (lf 15235080355) (lf 15235080355)) (node (lf 101553310987325458780586000) (lf 116554675683400) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085497268139327664) (lf 675621309442588680) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 12886179851) (lf 8191210142822503530532) (lf 12886179851) (lf 12886179851)))) (node (node (node (lf 79791760605869320014209030) (lf 139646433067019) (lf 1071971072872398928) (lf 79791760605869320014209030)) (node (lf 62125695639569) (lf 128649974579240) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558297154224275482) (lf 1144030862041153620) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 127556905418760) (lf 3195149) (lf 3195149))) (node (node (lf 3422724115) (lf 10469310488) (lf 3422724115) (lf 3422724115)) (node (lf 106115624206496) (lf 11543429196) (lf 106115624206496) (lf 106115624206496)) (node (lf 195719848542244) (lf 1144050653250650212) (lf 195719848542244) (lf 195719848542244)) (node (lf 3293511) (lf 7674584206371291693076) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489084556) (lf 136347495612440) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 129207314800843) (lf 116561118265428) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574799) (lf 1103512761596231716) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408241) (lf 936849887898239002) (lf 3408241) (lf 3408241))) (node (node (lf 88859811084653856798556166) (lf 116558702215244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916691) (lf 1117012562409111624) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 972859988789870600) (lf 2007253) (lf 2007253)) (node (lf 12885229579) (lf 1071984265669754916) (lf 12885229579) (lf 12885229579)))))) (node (node (node (node (node (lf 90117) (lf 6442778635) (lf 1044931881713664038) (lf 90117)) (node (lf 26940786663461) (lf 131951865233484) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734814781461) (lf 139646433230920) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 936833390257324040) (lf 8523800679) (lf 8523800679))) (node (node (lf 614411) (lf 116554675683339) (lf 7674737355146901635140) (lf 614411)) (node (lf 106114751783085) (lf 119852807847976) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510733439131) (lf 8855491114249139077204) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162383) (lf 999917870841004040) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 126454307012632) (lf 14161191059) (lf 14161191059)) (node (lf 5033746499) (lf 136350985551948) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365639) (lf 9150666053121420951658) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162443) (lf 7674638249566820237332) (lf 3162443) (lf 3162443))) (node (node (lf 2214846487) (lf 1117012562409111576) (lf 2214846487) (lf 2214846487)) (node (lf 1053962173196812426) (lf 119859653066838) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826438291535) (lf 1103490771497566246) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359091) (lf 1044953871141240858) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204359) (lf 128654404042763) (lf 7969930279830390702118) (lf 1204359)) (node (lf 15772000427) (lf 1117012564825276506) (lf 15772000427) (lf 15772000427)) (node (lf 9003002018649834406084) (lf 1080980466318344268) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775325369) (lf 972867685371379720) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 385035) (lf 119853210615819) (lf 7969930297422576746566) (lf 385035)) (node (lf 12819308711) (lf 126450683002920) (lf 12819308711) (lf 12819308711)) (node (lf 69825498701915) (lf 136347495727190) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 7453151215494289850380) (lf 3195163) (lf 3195163))) (node (node (lf 954848892909928580) (lf 11543429144) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042086981) (lf 119858310938714) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 1103466580496564236) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424597) (lf 8191327227616722354196) (lf 3424597) (lf 3424597))) (node (node (lf 12819095703) (lf 10469572648) (lf 12819095703) (lf 12819095703)) (node (lf 5302214727) (lf 126456722931808) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 134703329247300) (lf 131407411994799) (lf 131407411994799)) (node (lf 3441023) (lf 891813892027105312) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483134469) (lf 126456723202150) (lf 7969876242132420296752) (lf 2483134469)) (node (lf 1062946280693907596) (lf 12886310952) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426882133) (lf 131948912312396) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310388959) (lf 127555160375304) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1433735) (lf 131950455947360) (lf 1044957173836922968) (lf 1433735)) (node (lf 1556634) (lf 139646433263656) (lf 1556634) (lf 1556634)) (node (lf 1144036915530023070) (lf 1053962166686482522) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162411) (lf 7674611223571009454092) (lf 3162411) (lf 3162411))) (node (node (lf 18143619751945) (lf 5100863512) (lf 18143619751945) (lf 18143619751945)) (node (lf 98531217821735768226848774) (lf 1144040760733057126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098538) (lf 1103490770289606676) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408225) (lf 8191093041535610290198) (lf 3408225) (lf 3408225))) (node (node (lf 105563922071696) (lf 11544002660) (lf 105563922071696) (lf 105563922071696)) (node (lf 8781650092566125297862) (lf 1117024661869101168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107241) (lf 134705745281094) (lf 132507192107241) (lf 132507192107241)) (node (lf 119855827861528) (lf 1044926384021225508) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 1237127) (lf 131948912115723) (lf 909835988728627270) (lf 1237127)) (node (lf 12819243183) (lf 119859653066792) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769369) (lf 116554944135252) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 936856480001851400) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 1144040757645852683) (lf 5436219409) (lf 5436219409)) (node (lf 1564831) (lf 139650863038590) (lf 1564831) (lf 1564831)) (node (lf 6778806307) (lf 1117021358502264928) (lf 6778806307) (lf 6778806307)) (node (lf 3309887) (lf 7674521155976508391444) (lf 3309887) (lf 3309887))) (node (node (lf 88521223397525) (lf 139646433067032) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166948361) (lf 116561118134348) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177963) (lf 134702523744288) (lf 16175177963) (lf 16175177963)) (node (lf 3391851) (lf 8191291199919214952470) (lf 3391851) (lf 3391851))) (node (node (lf 6778331173) (lf 139650862907518) (lf 6778331173) (lf 6778331173)) (node (lf 131955422773392) (lf 119852807929928) (lf 131955422773392) (lf 131955422773392)) (node (lf 811059) (lf 936830091722391560) (lf 811059) (lf 811059)) (node (lf 116558702215179) (lf 7674737337554715590692) (lf 116558702215179) (lf 116558702215179))))) (node (node (node (node (lf 155659) (lf 131950724382760) (lf 909828290939273254) (lf 155659)) (node (lf 1333091880732508196) (lf 116558702346324) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1531270608053633044) (lf 139646433263688) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130791) (lf 792721498568917000) (lf 16712130791) (lf 16712130791))) (node (node (lf 1663115) (lf 1053958868151468043) (lf 7674755369545411149892) (lf 1663115)) (node (lf 132504104607917) (lf 131948912148520) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245001371) (lf 1035947767908483158) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 130857453862920) (lf 3293455) (lf 3293455))) (node (node (lf 945840594210685075) (lf 11543052312) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 14161584323) (lf 116559776088148) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 134699569741832) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375437) (lf 999900282278887444) (lf 3375437) (lf 3375437))) (node (node (lf 4228112411) (lf 136347495694360) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 128655746220118) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332299202606) (lf 1103503965637296166) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3375481) (lf 7010501426313609642016) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335435) (lf 12885491719) (lf 7674728333653995716650) (lf 1335435)) (node (lf 97318390292645) (lf 136349911810144) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834291348) (lf 6711590988) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1121531563521802424) (lf 882796790993436680) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 647199) (lf 1053962168632688730) (lf 8191327255104513048646) (lf 647199)) (node (lf 12819161239) (lf 1080983764853276712) (lf 12819161239) (lf 12819161239)) (node (lf 69825498701855) (lf 1117019159478976598) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326235) (lf 1044916486805815308) (lf 3326235) (lf 3326235))) (node (node (lf 10256524826167014998022) (lf 12885491736) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14228693186) (lf 1117012565899018330) (lf 14228693186) (lf 14228693186)) (node (lf 9076870068535266164902) (lf 134702523580428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359063) (lf 6493974572352735019030) (lf 3359063) (lf 3359063))) (node (node (lf 53328528793625) (lf 119857237147688) (lf 53328528793625) (lf 53328528793625)) (node (lf 7449731143) (lf 139650862661728) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017742) (lf 134705074077790) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 9060024331) (lf 7969903254934091546656) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 10000375941) (lf 131954281152523) (lf 7969930285327948841008) (lf 10000375941)) (node (lf 3288719403) (lf 119858310889512) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348761) (lf 128649974808652) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204243271902) (lf 111063023042568) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1695919) (lf 139647037456480) (lf 1695919) (lf 1695919)) (node (lf 1564735) (lf 1144046255204073512) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 8634112174264247173210) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326251) (lf 7453340366678639755276) (lf 3326251) (lf 3326251))) (node (node (lf 10330573015638421438472) (lf 6711476248) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1035941177349128326) (lf 1144050656337707128) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245347) (lf 1103473178237517846) (lf 131407546245347) (lf 131407546245347)) (node (lf 3514795) (lf 8191102048734865047574) (lf 3514795) (lf 3514795))) (node (node (lf 2886000675) (lf 139649520730238) (lf 2886000675) (lf 2886000675)) (node (lf 53331750395977) (lf 6443073608) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057856721) (lf 134705745363024) (lf 132507057856721) (lf 132507057856721)) (node (lf 126452897726488) (lf 1044931881579446308) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 40134925950981) (lf 9060483148) (lf 127556637884486) (lf 40134925950981)) (node (lf 16040452267) (lf 131954281152552) (lf 16040452267) (lf 16040452267)) (node (lf 16644776148) (lf 981901273710936148) (lf 16644776148) (lf 16644776148)) (node (lf 3178761) (lf 1071964470836232200) (lf 3178761) (lf 3178761))) (node (node (lf 11879587985) (lf 1144042956669140999) (lf 11879587985) (lf 11879587985)) (node (lf 17114325167) (lf 119858310889544) (lf 17114325167) (lf 17114325167)) (node (lf 15772475619) (lf 1117019159478976612) (lf 15772475619) (lf 15772475619)) (node (lf 3178821) (lf 828750302298767380) (lf 3178821) (lf 3178821))) (node (node (lf 121506572230805) (lf 116554944118808) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 12885721164) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 134702523777060) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 8781623039076013375510) (lf 3162479) (lf 3162479))) (node (node (lf 11074289796) (lf 119857237147720) (lf 11074289796) (lf 11074289796)) (node (lf 1728595) (lf 128649974693960) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 738672804676943880) (lf 2007267) (lf 2007267)) (node (lf 10469801991) (lf 7969930278730879074340) (lf 10469801991) (lf 10469801991))))) (node (node (node (node (lf 548883) (lf 12886310923) (lf 127555698212902) (lf 548883)) (node (lf 1342097980609806346) (lf 1117009266290393172) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 119311307530389) (lf 1080992560946430024) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023655) (lf 972865486348091400) (lf 2023655) (lf 2023655))) (node (node (lf 9887797105876965343236) (lf 9060483158) (lf 8191291225207982391364) (lf 9887797105876965343236)) (node (lf 1080969475564880044) (lf 116554675683368) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 999920078253801626) (lf 126450683084886) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162391) (lf 6051198665889813790732) (lf 3162391) (lf 3162391))) (node (node (lf 5704458261) (lf 119852807553048) (lf 5704458261) (lf 5704458261)) (node (lf 15235342531) (lf 1144030865128407124) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 16443179016) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490125) (lf 7674737328758622568468) (lf 3490125) (lf 3490125))) (node (node (lf 6375858207) (lf 136347495727128) (lf 6375858207) (lf 6375858207)) (node (lf 1495239061920104460) (lf 119859653115994) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090831) (lf 1103489672254357546) (lf 132507192090831) (lf 132507192090831)) (node (lf 3473785) (lf 8781388857392947822624) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597603) (lf 116561118134283) (lf 1044943976610185258) (lf 1597603)) (node (lf 130303739125925) (lf 136349911810148) (lf 130303739125925) (lf 130303739125925)) (node (lf 47834326425623) (lf 136347495612492) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941725) (lf 127554489204744) (lf 1941725) (lf 1941725))) (node (node (lf 1187975) (lf 1144034161180262490) (lf 7969930299621600002122) (lf 1187975)) (node (lf 135252682408102) (lf 128649974775848) (lf 135252682408102) (lf 135252682408102)) (node (lf 105784551419033653416149022) (lf 1144046255204073558) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 7305604284502109274124) (lf 3162407) (lf 3162407))) (node (node (lf 10671546515) (lf 119859653066776) (lf 10671546515) (lf 10671546515)) (node (lf 116561454579844) (lf 128654404042848) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355549880550) (lf 1103496267310956556) (lf 136355549880550) (lf 136355549880550)) (node (lf 3440987) (lf 8191075027137100775446) (lf 3440987) (lf 3440987))) (node (node (lf 10625756950164884619280) (lf 131951865233448) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14966989007) (lf 136352327729252) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762097385646) (lf 1103490773510832196) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 9060024344) (lf 8191327234213792120864) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 13221666949) (lf 5771952135) (lf 1071984266475061296) (lf 13221666949)) (node (lf 3154468903) (lf 128654404042792) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 1117019159478976588) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 15570763784) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 131948912345095) (lf 2214731789) (lf 2214731789)) (node (lf 1581247) (lf 12886310998) (lf 1581247) (lf 1581247)) (node (lf 1585320401457315872) (lf 9150666044325327929434) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309873) (lf 8781559983183671934988) (lf 3309873) (lf 3309873))) (node (node (lf 10404368998033136959498) (lf 139646433034264) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 44535120453701) (lf 119859653066824) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 1103490770423824406) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457381) (lf 936849887629803542) (lf 3457381) (lf 3457381))) (node (node (lf 11476967587) (lf 12886179926) (lf 11476967587) (lf 11476967587)) (node (lf 62127843418129) (lf 136347495530568) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587504) (lf 666609712007053320) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 136347495104523) (lf 999900283352629284) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 79790579942186610048679940) (lf 131948912148491) (lf 972891881070067792) (lf 79790579942186610048679940)) (node (lf 8781505959783715651750) (lf 116553870278696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794139) (lf 1053958868151566420) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 127556636950536) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 1144050653854679160) (lf 1204243) (lf 1204243)) (node (lf 869299194036617376) (lf 136350985551944) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442787) (lf 1144042956669141092) (lf 15772442787) (lf 15772442787)) (node (lf 3211591) (lf 828752501322055700) (lf 3211591) (lf 3211591))) (node (node (lf 121506840682637) (lf 119852807929880) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291233317385788735498) (lf 136352327729228) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929839) (lf 1103496268921569316) (lf 62129856929839) (lf 62129856929839)) (node (lf 3309935) (lf 7674611231267590848538) (lf 3309935) (lf 3309935))) (node (node (lf 56627600613411) (lf 128653330301000) (lf 56627600613411) (lf 56627600613411)) (node (lf 5839151123) (lf 119853210615880) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 882787994900283400) (lf 1859795) (lf 1859795)) (node (lf 136349911810059) (lf 8191327236412815376420) (lf 136349911810059) (lf 136349911810059))))) (node (node (node (node (lf 1138821) (lf 119858310889483) (lf 7969876236634862157862) (lf 1138821)) (node (lf 11745468587) (lf 128653330301014) (lf 11745468587) (lf 11745468587)) (node (lf 121510599237829) (lf 1144046255204073544) (lf 121510599237829) (lf 121510599237829)) (node (lf 206716307161176) (lf 101166075904008) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 774698310208405636) (lf 128649974693899) (lf 8781623064364780814404) (lf 774698310208405636)) (node (lf 417829) (lf 1117009263874179112) (lf 417829) (lf 417829)) (node (lf 14832853149) (lf 139646433230934) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 828743704692031500) (lf 3293463) (lf 3293463))) (node (node (lf 85771907383428) (lf 131948911853592) (lf 85771907383428) (lf 85771907383428)) (node (lf 1613893) (lf 126455380754518) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 134704670638088) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293521) (lf 7674755343157132083220) (lf 3293521) (lf 3293521))) (node (node (lf 14966595743) (lf 1117024657037197336) (lf 14966595743) (lf 14966595743)) (node (lf 5436465227) (lf 1080983770222166106) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735759) (lf 1103490772168654896) (lf 140203907735759) (lf 140203907735759)) (node (lf 3416479) (lf 7969741125347505913888) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 12886007904) (lf 127555698294832) (lf 1409359877)) (node (lf 130304007577741) (lf 1117021360918298730) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215151126) (lf 1053962166686400588) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640414) (lf 882802288551657480) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302667) (lf 6711672843) (lf 8191327260602071187536) (lf 1302667)) (node (lf 16711688377) (lf 126450683117608) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612319) (lf 1053962166686449754) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309863) (lf 7453205258689818394636) (lf 3309863) (lf 3309863))) (node (node (lf 48929945346069) (lf 128655746220056) (lf 48929945346069) (lf 48929945346069)) (node (lf 56630687899719) (lf 136350985551972) (lf 56630687899719) (lf 56630687899719)) (node (lf 16644964585) (lf 1103472078591655956) (lf 16644964585) (lf 16644964585)) (node (lf 3277151) (lf 6493992586751244533782) (lf 3277151) (lf 3277151))) (node (node (lf 88521290514576) (lf 11544002636) (lf 88521290514576) (lf 88521290514576)) (node (lf 16040714443) (lf 1144040762075234406) (lf 16040714443) (lf 16040714443)) (node (lf 202317723713616) (lf 134705745264708) (lf 202317723713616) (lf 202317723713616)) (node (lf 12886007832) (lf 828753601907441700) (lf 12886007832) (lf 12886007832)))) (node (node (node (lf 73735) (lf 9060483144) (lf 972885284000301124) (lf 73735)) (node (lf 7449468967) (lf 12885491752) (lf 7449468967) (lf 7449468967)) (node (lf 48933972287513) (lf 1144046255204073548) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 127556100014088) (lf 3252619) (lf 3252619))) (node (node (lf 3288473609) (lf 139646433263627) (lf 3288473609) (lf 3288473609)) (node (lf 17114341567) (lf 126456723505254) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 136347495727200) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 1044957168736649228) (lf 3522869) (lf 3522869))) (node (node (lf 14698127515) (lf 6711509016) (lf 14698127515) (lf 14698127515)) (node (lf 44535120453641) (lf 128655746220104) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458690218) (lf 1103475377529241626) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3408231) (lf 7674737329858134196246) (lf 3408231) (lf 3408231))) (node (node (lf 15235113123) (lf 126456723374182) (lf 15235113123) (lf 15235113123)) (node (lf 101553901283135817486237712) (lf 116554944118856) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 720657306387382280) (lf 974947) (lf 974947)) (node (lf 10469572619) (lf 1044939578160955428) (lf 10469572619) (lf 10469572619)))) (node (node (node (lf 1138699) (lf 116557292945492) (lf 999917876880851032) (lf 1138699)) (node (lf 1369121227842846736) (lf 131948912115752) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1558297154224209946) (lf 1053958868151599188) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244301) (lf 972891874627551240) (lf 3244301) (lf 3244301))) (node (node (lf 5570207763) (lf 11544002584) (lf 5570207763) (lf 5570207763)) (node (lf 106115221553312) (lf 119858310889548) (lf 106115221553312) (lf 106115221553312)) (node (lf 1603336999258325028) (lf 9150639029324633423974) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 828753600833699860) (lf 3342663) (lf 3342663))) (node (node (lf 990878240020267148) (lf 139646433148952) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129207314768067) (lf 1035944475413495892) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574767) (lf 1103475378334548006) (lf 69826572574767) (lf 69826572574767)) (node (lf 3441009) (lf 7674728324857902694426) (lf 3441009) (lf 3441009))) (node (node (lf 10847144907794660253702) (lf 10469769292) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14698569923) (lf 1144034160575987784) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 999881586956746760) (lf 2023543) (lf 2023543)) (node (lf 5100601351) (lf 828755801064947750) (lf 5100601351) (lf 5100601351)))))) (node (node (node (node (node (lf 155653) (lf 6711214087) (lf 855785095410728998) (lf 155653)) (node (lf 22542605918217) (lf 136349911810124) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972254741) (lf 128649974808648) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 127553683800072) (lf 8523800663) (lf 8523800663))) (node (node (lf 1155211) (lf 116557561462868) (lf 7969885260326791331908) (lf 1155211)) (node (lf 132503030849709) (lf 6443073576) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510733373595) (lf 9371999948313946046548) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 127557845057544) (lf 3211535) (lf 3211535))) (node (node (lf 10403111059) (lf 128653330300952) (lf 10403111059) (lf 10403111059)) (node (lf 6644359235) (lf 139649520484428) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 9372026982006338224234) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 1044931880505704468) (lf 3195211) (lf 3195211))) (node (node (lf 4228128799) (lf 1144034160575987736) (lf 4228128799) (lf 4228128799)) (node (lf 8634058124478159274122) (lf 12885688406) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438291503) (lf 1103492970520854566) (lf 69826438291503) (lf 69826438291503)) (node (lf 3424627) (lf 6125057710773940551712) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335431) (lf 131952938975243) (lf 8191291208715307974694) (lf 1335431)) (node (lf 15772016811) (lf 10469802080) (lf 15772016811) (lf 15772016811)) (node (lf 9003002018649834406036) (lf 1117009263874179148) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136904835801273) (lf 999889283538255880) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 647179) (lf 119856096378970) (lf 8191291226307494019142) (lf 647179)) (node (lf 12819308695) (lf 131948912230440) (lf 12819308695) (lf 12819308695)) (node (lf 69825498701911) (lf 139646433263702) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244315) (lf 7674512144379207122956) (lf 3244315) (lf 3244315))) (node (node (lf 116558702747780) (lf 11543543832) (lf 116558702747780) (lf 116558702747780)) (node (lf 55530505150469) (lf 119858310971482) (lf 55530505150469) (lf 55530505150469)) (node (lf 9076870068535266394278) (lf 1103469879031496716) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473749) (lf 1044957169273520148) (lf 3473749) (lf 3473749))) (node (node (lf 14966579351) (lf 10469605416) (lf 14966579351) (lf 14966579351)) (node (lf 6375989323) (lf 128655746220128) (lf 6375989323) (lf 6375989323)) (node (lf 140203773485263) (lf 134703731900490) (lf 140203773485263) (lf 140203773485263)) (node (lf 3473791) (lf 936849888300892192) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630618117) (lf 126456722931723) (lf 7674737344151785357360) (lf 4630618117)) (node (lf 1062944631225090188) (lf 11543347240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106603545) (lf 136347495694412) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310388927) (lf 1071953475719790600) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1695879) (lf 136348502524000) (lf 1071984269562069086) (lf 1695879)) (node (lf 12752076954) (lf 1080992560946429992) (lf 12752076954) (lf 12752076954)) (node (lf 139652943691934) (lf 1080983764853358682) (lf 139652943691934) (lf 139652943691934)) (node (lf 3195179) (lf 8191120057635816423436) (lf 3195179) (lf 3195179))) (node (node (lf 48930482233365) (lf 116553870278680) (lf 48930482233365) (lf 48930482233365)) (node (lf 98531217821735768159698950) (lf 1117021361992040554) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545428901930) (lf 1103496267847827476) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3440993) (lf 6494001593950499291158) (lf 3440993) (lf 3440993))) (node (node (lf 1335331) (lf 126455381196902) (lf 1335331) (lf 1335331)) (node (lf 1712209) (lf 1144050657679884408) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 1103512763877933126) (lf 132507192074449) (lf 132507192074449)) (node (lf 9060483096) (lf 828759099465662500) (lf 9060483096) (lf 9060483096)))) (node (node (node (lf 1368199) (lf 136348502523976) (lf 936857586492899398) (lf 1368199)) (node (lf 16040468655) (lf 12885688360) (lf 16040468655) (lf 16040468655)) (node (lf 66526426767385) (lf 1035944469373567060) (lf 66526426767385) (lf 66526426767385)) (node (lf 3482023) (lf 972885277557686280) (lf 3482023) (lf 3482023))) (node (node (lf 10805715085) (lf 1080992560946429963) (lf 10805715085) (lf 10805715085)) (node (lf 2089151) (lf 11543347272) (lf 2089151) (lf 2089151)) (node (lf 7181492323) (lf 1144042956669141088) (lf 7181492323) (lf 7181492323)) (node (lf 3326271) (lf 7969669061156398088212) (lf 3326271) (lf 3326271))) (node (node (lf 88521223397517) (lf 116554004594712) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933703852041) (lf 12885606476) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 1103489671583268896) (lf 15906726061) (lf 15906726061)) (node (lf 3441003) (lf 1044949472826228758) (lf 3441003) (lf 3441003))) (node (node (lf 6778298373) (lf 10469605448) (lf 6778298373) (lf 6778298373)) (node (lf 131955422773392) (lf 6443155528) (lf 131955422773392) (lf 131955422773392)) (node (lf 679987) (lf 972858889278226440) (lf 679987) (lf 679987)) (node (lf 10470088790) (lf 7969885242734605287460) (lf 10470088790) (lf 10470088790))))) (node (node (node (node (lf 286731) (lf 136348502523944) (lf 936849888703545382) (lf 286731)) (node (lf 1333088032240467976) (lf 1035944472997576788) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1531272257522401300) (lf 1053968763756265544) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2040055) (lf 101165807435784) (lf 2040055) (lf 2040055))) (node (node (lf 1155085) (lf 1117009263874179083) (lf 7969903274725300846660) (lf 1155085)) (node (lf 132503030833297) (lf 136347495530536) (lf 132503030833297) (lf 132503030833297)) (node (lf 120410684874907) (lf 1117012562409111638) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 5534689831825006821388) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 12885229592) (lf 1220629) (lf 1220629)) (node (lf 15235326147) (lf 1035944474071318612) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 134701180551176) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391821) (lf 7305793440084505690132) (lf 3391821) (lf 3391821))) (node (node (lf 6375596059) (lf 139646433230872) (lf 6375596059) (lf 6375596059)) (node (lf 44535388872717) (lf 131954281152598) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361574202983892762670) (lf 134705745018918) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3408249) (lf 7305649331493499338784) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597579) (lf 12886007880) (lf 7969876238833885413418) (lf 1597579)) (node (lf 97318390292621) (lf 139648446742624) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 126450683002956) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121530463204868280) (lf 891803990382395400) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 647215) (lf 1053962166686400523) (lf 1044953874094030918) (lf 647215)) (node (lf 16577454231) (lf 1117012562409111592) (lf 16577454231) (lf 16577454231)) (node (lf 69825364451415) (lf 1144040757645852758) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 8781316788803793485836) (lf 3178785) (lf 3178785))) (node (node (lf 84023517438318590189256710) (lf 12885524504) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 116561454579844) (lf 1144034163663290458) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870067985174806694) (lf 1103489670241091596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490135) (lf 828750302432985110) (lf 3490135) (lf 3490135))) (node (node (lf 53328528744465) (lf 10469769256) (lf 53328528744465) (lf 53328528744465)) (node (lf 7449862223) (lf 126456722931812) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017710) (lf 16443572408) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 9060401163) (lf 8191264183819008819232) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 11074117765) (lf 136352327852152) (lf 8191291214212866113584) (lf 11074117765)) (node (lf 3288719399) (lf 11543511080) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882121) (lf 131948912345164) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204243271870) (lf 114361557975048) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 7600842271574581133446) (lf 139646433230859) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 174826577051678) (lf 12886310984) (lf 174826577051678) (lf 174826577051678)) (node (lf 53332689952801) (lf 9150621008329054142554) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 7969885229540465754124) (lf 3178801) (lf 3178801))) (node (node (lf 1269787) (lf 128649974579224) (lf 1269787) (lf 1269787)) (node (lf 126457193447558) (lf 12885524552) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407546245291) (lf 1103478675795738646) (lf 131407546245291) (lf 131407546245291)) (node (lf 3375461) (lf 7969786155846221561878) (lf 3375461) (lf 3375461))) (node (node (lf 3422871587) (lf 12886179912) (lf 3422871587) (lf 3422871587)) (node (lf 62127843418185) (lf 6711509064) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856689) (lf 1103512764549021776) (lf 132507057856689) (lf 132507057856689)) (node (lf 126450682494987) (lf 855785095276511268) (lf 126450682494987) (lf 126450682494987)))) (node (node (node (lf 40133852274697) (lf 6711509003) (lf 1071965575314260038) (lf 40133852274697)) (node (lf 12819226791) (lf 136352327729192) (lf 12819226791) (lf 12819226791)) (node (lf 16644776148) (lf 8634058127770183745620) (lf 16644776148) (lf 16644776148)) (node (lf 3211529) (lf 936857579513495560) (lf 3211529) (lf 3211529))) (node (node (lf 14027071633) (lf 1144042956669141003) (lf 14027071633) (lf 14027071633)) (node (lf 106115691389105) (lf 11543543880) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 1144040757645852772) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 7674566191972782178324) (lf 3195205) (lf 3195205))) (node (node (lf 121506572230797) (lf 1053958868151468056) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979623499) (lf 126456722931788) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 1103486373316771876) (lf 62129856929895) (lf 62129856929895)) (node (lf 3244399) (lf 1044957169407737878) (lf 3244399) (lf 3244399))) (node (node (lf 94569074278532) (lf 10469769288) (lf 94569074278532) (lf 94569074278532)) (node (lf 5839167571) (lf 131948912230472) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 747680004065902600) (lf 2007251) (lf 2007251)) (node (lf 10469801995) (lf 8191291207615796346916) (lf 10469801995) (lf 10469801995))))) (node (node (node (node (lf 548899) (lf 11543314443) (lf 1071957877524906022) (lf 548899)) (node (lf 10994736874783047434250) (lf 1144030864054665300) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510330785989) (lf 1117021358502264904) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 127554086502408) (lf 2039929) (lf 2039929))) (node (node (lf 95118293082253) (lf 9060515926) (lf 1044949475913236548) (lf 95118293082253)) (node (lf 1080961229026328720) (lf 116554944118824) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990912328639266970) (lf 128649974775894) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 6124985642184786214924) (lf 3211543) (lf 3211543))) (node (node (lf 10182981044251920580612) (lf 6442778648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161633475) (lf 119858310889558) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 134703328296968) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178833) (lf 7969885233938512265236) (lf 3178833) (lf 3178833))) (node (node (lf 10805829787) (lf 139646433263640) (lf 10805829787) (lf 10805829787)) (node (lf 1495237412451287052) (lf 119859653148762) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090799) (lf 1103496269324222506) (lf 132507192090799) (lf 132507192090799)) (node (lf 3506553) (lf 6494001599448057430048) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7158066364012550996100) (lf 12886007894) (lf 1044957170749915178) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 139648446742628) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641372183) (lf 139646433149004) (lf 52232641372183) (lf 52232641372183)) (node (lf 16376496348) (lf 882798990016725000) (lf 16376496348) (lf 16376496348))) (node (node (lf 1302673) (lf 1144034160575987723) (lf 1044949476315889738) (lf 1302673)) (node (lf 135252682408086) (lf 131948912312360) (lf 135252682408086) (lf 135252682408086)) (node (lf 105785658228184424664121374) (lf 1144050653250650198) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 7453178237092054122508) (lf 3211559) (lf 3211559))) (node (node (lf 86871553228934) (lf 12885688344) (lf 86871553228934) (lf 86871553228934)) (node (lf 14228693124) (lf 136350985551968) (lf 14228693124) (lf 14228693124)) (node (lf 16108036326) (lf 1103503963892465676) (lf 16108036326) (lf 16108036326)) (node (lf 3473755) (lf 1044923084546768918) (lf 3473755) (lf 3473755))) (node (node (lf 106113677910173) (lf 139648446742568) (lf 106113677910173) (lf 106113677910173)) (node (lf 16040730831) (lf 139650862661732) (lf 16040730831) (lf 16040730831)) (node (lf 9372022478413690945710) (lf 1103492972534120516) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 9328459800) (lf 1044953871543894048) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 13221798021) (lf 9060401224) (lf 891820490707484740) (lf 13221798021)) (node (lf 4228243499) (lf 131952938975272) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 1080992560946430028) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 130854232637448) (lf 3187075) (lf 3187075))) (node (node (lf 3288473613) (lf 131948912345099) (lf 3288473613) (lf 3288473613)) (node (lf 12953575599) (lf 119859653738586) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457250336) (lf 9372063002007264231514) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391797) (lf 7969930265536739541004) (lf 3391797) (lf 3391797))) (node (node (lf 10671595675) (lf 116553870311448) (lf 10671595675) (lf 10671595675)) (node (lf 48933166964805) (lf 12885688392) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 1103496267982045206) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506533) (lf 972878684648833046) (lf 3506533) (lf 3506533))) (node (node (lf 15235063971) (lf 119859653607514) (lf 15235063971) (lf 15235063971)) (node (lf 62128917192777) (lf 139646433067080) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919390896) (lf 909804095508938760) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 139647037456408) (lf 127555698196516) (lf 139647037456408) (lf 139647037456408)))) (node (node (node (lf 79791760533807327459983364) (lf 136347495530507) (lf 999913478834339920) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 5771952168) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 1080980466318442580) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 936859778536783880) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 1144050653250650123) (lf 1543675923) (lf 1543675923)) (node (lf 106115624272048) (lf 139649520484424) (lf 106115624272048) (lf 106115624272048)) (node (lf 1053968771877191842) (lf 1117024657037197412) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3227975) (lf 7010501419716539875348) (lf 3227975) (lf 3227975))) (node (node (lf 720662262378037388) (lf 6443155480) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 120410416439491) (lf 139650862661708) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826572574823) (lf 1103503965503078436) (lf 69826572574823) (lf 69826572574823)) (node (lf 3342703) (lf 882806692369694746) (lf 3342703) (lf 3342703))) (node (node (lf 56628003282983) (lf 131951865233480) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698586323) (lf 119853479051336) (lf 14698586323) (lf 14698586323)) (node (lf 135256306630866) (lf 891795194289242120) (lf 135256306630866) (lf 135256306630866)) (node (lf 139648446816382) (lf 1044957170347261988) (lf 139648446816382) (lf 139648446816382))))) (node (node (node (node (lf 1204357) (lf 11543511051) (lf 7674737338654227218470) (lf 1204357)) (node (lf 129204361732267) (lf 136349911810134) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510599237781) (lf 1144050653250650184) (lf 121510599237781) (lf 121510599237781)) (node (lf 25233924184) (lf 855774093314916360) (lf 25233924184) (lf 25233924184))) (node (node (lf 774704907278172292) (lf 136348502523990) (lf 1044957172494745668) (lf 774704907278172292)) (node (lf 417813) (lf 1144030862041055272) (lf 417813) (lf 417813)) (node (lf 14832803997) (lf 126450683117654) (lf 14832803997) (lf 14832803997)) (node (lf 3326231) (lf 7010429357724455305228) (lf 3326231) (lf 3326231))) (node (node (lf 954848892909928580) (lf 136347495235608) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 46734412161093) (lf 128654404042838) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 16443572232) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342673) (lf 7969930269934786052116) (lf 3342673) (lf 3342673))) (node (node (lf 10671579287) (lf 1144050653250650136) (lf 10671579287) (lf 10671579287)) (node (lf 5436465223) (lf 1117012567241195610) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 1103496269726875696) (lf 140203907735727) (lf 140203907735727)) (node (lf 3359103) (lf 7674638256163890004000) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483101701) (lf 12885688331) (lf 1044939578966261808) (lf 2483101701)) (node (lf 130303739076749) (lf 1144042958682570858) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 1117012562409111628) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640382) (lf 891809487940616200) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1433739) (lf 126452897726560) (lf 1044953874765119568) (lf 1433739)) (node (lf 16644571321) (lf 128649974808616) (lf 16644571321) (lf 16644571321)) (node (lf 139652943790286) (lf 1117012562409160794) (lf 139652943790286) (lf 139652943790286)) (node (lf 3326247) (lf 1044923083875680268) (lf 3326247) (lf 3326247))) (node (node (lf 18143619768329) (lf 131954281152536) (lf 18143619768329) (lf 18143619768329)) (node (lf 56630687883331) (lf 139649520484452) (lf 56630687883331) (lf 56630687883331)) (node (lf 1925227) (lf 1103473178103300116) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 828752501456273430) (lf 3318163) (lf 3318163))) (node (node (lf 105563922088092) (lf 116559776546900) (lf 105563922088092) (lf 105563922088092)) (node (lf 14966972615) (lf 1080992566315188330) (lf 14966972615) (lf 14966972615)) (node (lf 202317723713584) (lf 1103512763743715396) (lf 202317723713584) (lf 202317723713584)) (node (lf 9060286488) (lf 7305658340891777351716) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 188423) (lf 9328951368) (lf 999906881764573252) (lf 188423)) (node (lf 7449600047) (lf 12885524520) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865689) (lf 1144050653250650188) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 1071961172301299720) (lf 3260675) (lf 3260675))) (node (node (lf 5435957257) (lf 1053968763756265483) (lf 5435957257) (lf 5435957257)) (node (lf 140200686117039) (lf 128655746760810) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913040483) (lf 139646433263712) (lf 6913040483) (lf 6913040483)) (node (lf 3162431) (lf 5903633724897170210836) (lf 3162431) (lf 3162431))) (node (node (lf 14698143899) (lf 128649974611992) (lf 14698143899) (lf 14698143899)) (node (lf 48933166964745) (lf 131954281152584) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458493610) (lf 134702523695130) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3424615) (lf 7969885235038023893014) (lf 3424615) (lf 3424615))) (node (node (lf 1017906985415508131) (lf 128655746629738) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 101553901350691461298454544) (lf 1035944469373550664) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974931) (lf 101165002031112) (lf 974931) (lf 974931)) (node (lf 10470088780) (lf 7305793448880598712356) (lf 10470088780) (lf 10470088780)))) (node (node (node (lf 106507) (lf 981901276059746388) (lf 1071978769453793374) (lf 106507)) (node (lf 11216124826914795094032) (lf 136347495497768) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558295504352788506) (lf 1080980466318475348) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 999913472794427400) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 12886179864) (lf 1812127763) (lf 1812127763)) (node (lf 1597507) (lf 11543511116) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 9371999958209550696550) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408201) (lf 7305658332095684329492) (lf 3408201) (lf 3408201))) (node (node (lf 990879889489035404) (lf 119853210615832) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 981897982089117834) (lf 1053958873923010644) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324327) (lf 1103478676869480486) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457393) (lf 1044942876024799258) (lf 3457393) (lf 3457393))) (node (node (lf 10847144907794593103878) (lf 10469802060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698569875) (lf 6711672904) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 127553415331848) (lf 8523817079) (lf 8523817079)) (node (lf 5100601355) (lf 828759099599880230) (lf 5100601355) (lf 5100601355)))))) (node (node (node (node (node (lf 286725) (lf 126453166161960) (lf 882806693175001126) (lf 286725)) (node (lf 26940786663433) (lf 139648446742604) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522516036) (lf 131948912345160) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798679) (lf 738678302235164680) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269899) (lf 1035944469373550603) (lf 8191246189211708604484) (lf 1269899)) (node (lf 132504104607919) (lf 6711509032) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245066955) (lf 9372062998708729348180) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 1071975465952673800) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 136349911810072) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 116559775973460) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 9372063010803357253738) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293515) (lf 936849887495585812) (lf 3293515) (lf 3293515))) (node (node (lf 6375612447) (lf 6711672856) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921925) (lf 12885721174) (lf 44535388921925) (lf 44535388921925)) (node (lf 110620845065368920025317422) (lf 1103496269055787046) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506547) (lf 6493992592248802672672) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597575) (lf 136350985551883) (lf 8191327237512327004198) (lf 1597575)) (node (lf 15771984035) (lf 128653330301024) (lf 15771984035) (lf 15771984035)) (node (lf 9002984002601856041108) (lf 1144030862041055308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933528) (lf 127554354970632) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 385031) (lf 1035947770123173978) (lf 1044949476047454278) (lf 385031)) (node (lf 12416508055) (lf 119853479051304) (lf 12416508055) (lf 12416508055)) (node (lf 53332690001951) (lf 1053968763756265558) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277083) (lf 7969660049559096819724) (lf 3277083) (lf 3277083))) (node (node (lf 47830433718291) (lf 128654404042776) (lf 47830433718291) (lf 47830433718291)) (node (lf 97926090784102505085681668) (lf 1035947772606201946) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8781695141208057757862) (lf 1103472078054785036) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490133) (lf 1071984264596013076) (lf 3490133) (lf 3490133))) (node (node (lf 14966841503) (lf 116558702215208) (lf 14966841503) (lf 14966841503)) (node (lf 7449731147) (lf 131954281152608) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485231) (lf 134704134553680) (lf 140203773485231) (lf 140203773485231)) (node (lf 3506559) (lf 7969885240535582031904) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630683653) (lf 128655746220043) (lf 7969885249331675054128) (lf 4630683653)) (node (lf 1062946280693858444) (lf 116559775957032) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348809) (lf 139646433230924) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310257855) (lf 107764488110088) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1433759) (lf 136347495694347) (lf 1433759) (lf 1433759)) (node (lf 1392794) (lf 1144042956669141032) (lf 1392794) (lf 1392794)) (node (lf 1144036915530023070) (lf 1117012562409193562) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244331) (lf 7674638245168773726220) (lf 3244331) (lf 3244331))) (node (node (lf 48929945329673) (lf 5771952152) (lf 48929945329673) (lf 48929945329673)) (node (lf 127007486173379) (lf 1144042959756312682) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630361895557480490) (lf 134705744871444) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473761) (lf 828753600967917590) (lf 3473761) (lf 3473761))) (node (node (lf 2617548835) (lf 128654404452458) (lf 2617548835) (lf 2617548835)) (node (lf 53331750412365) (lf 116553870311496) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074417) (lf 1103496271471706186) (lf 132507192074417) (lf 132507192074417)) (node (lf 6442647563) (lf 7305703376888051138596) (lf 6442647563) (lf 6442647563)))) (node (node (node (lf 1630343) (lf 139647037456456) (lf 972886383511928902) (lf 1630343)) (node (lf 11745452199) (lf 12885721128) (lf 11745452199) (lf 11745452199)) (node (lf 16644776148) (lf 1080980466318360660) (lf 16644776148) (lf 16644776148)) (node (lf 3514795) (lf 999906875724562440) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 1117021358502264839) (lf 11879456909) (lf 11879456909)) (node (lf 17114325167) (lf 116559775957064) (lf 17114325167) (lf 17114325167)) (node (lf 6913024067) (lf 1117024657037197408) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 8191029990041315360788) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682651) (lf 981901273039798296) (lf 121506840682651) (lf 121506840682651)) (node (lf 12101460473106039095364) (lf 119859653066828) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175177901) (lf 1103473179177041956) (lf 16175177901) (lf 16175177901)) (node (lf 3457387) (lf 8191327228716233981974) (lf 3457387) (lf 3457387))) (node (node (lf 94569074278532) (lf 116558702215240) (lf 94569074278532) (lf 94569074278532)) (node (lf 131955422773392) (lf 6711590984) (lf 131955422773392) (lf 131955422773392)) (node (lf 1666396739890462770) (lf 127553281097736) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 119857237516378) (lf 8191246171619522560036) (lf 119857237516378) (lf 119857237516378))))) (node (node (node (node (lf 548875) (lf 139646432772103) (lf 972878685722574886) (lf 548875)) (node (lf 1333091880732491784) (lf 1053958871507091540) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121510599237843) (lf 1080990361923141704) (lf 121510599237843) (lf 121510599237843)) (node (lf 17114783975) (lf 891800691847462920) (lf 17114783975) (lf 17114783975))) (node (node (lf 1206973497100812292) (lf 1144030862645379156) (lf 1044946177378304068) (lf 1206973497100812292)) (node (lf 132504104607889) (lf 139646433067048) (lf 132504104607889) (lf 132504104607889)) (node (lf 999920078253867210) (lf 1144034160575987798) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195157) (lf 5682263784414951669772) (lf 3195157) (lf 3195157))) (node (node (lf 1677893651) (lf 5100601368) (lf 1677893651) (lf 1677893651)) (node (lf 13624729795) (lf 1053958872580833364) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 134701314785288) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440973) (lf 7674728321559367811092) (lf 3440973) (lf 3440973))) (node (node (lf 4228112407) (lf 128649974808600) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920104516) (lf 136352327729238) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090855) (lf 1103512761730449446) (lf 132507192090855) (lf 132507192090855)) (node (lf 3424633) (lf 7969732118148251156512) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335443) (lf 12885491723) (lf 7674737340853250474026) (lf 1335443)) (node (lf 130304007577771) (lf 128653330301028) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232775720983) (lf 128649974693964) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007277) (lf 936839987327189000) (lf 2007277) (lf 2007277))) (node (node (lf 81605370723245044590002182) (lf 1080983766396960858) (lf 1044957172628963398) (lf 81605370723245044590002182)) (node (lf 16577257623) (lf 1144034160575987752) (lf 16577257623) (lf 16577257623)) (node (lf 69825364451359) (lf 1080992560946430038) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244321) (lf 6272586616372495335436) (lf 3244321) (lf 3244321))) (node (node (lf 10256777031044749778950) (lf 116561118134296) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 13222035588) (lf 11543543904) (lf 13222035588) (lf 13222035588)) (node (lf 136905372803303) (lf 1103490769752735756) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359067) (lf 7674566193072293806102) (lf 3359067) (lf 3359067))) (node (node (lf 1297054836638023696) (lf 10469802024) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14027448523) (lf 128655746220132) (lf 14027448523) (lf 14027448523)) (node (lf 8855513644349823500462) (lf 134705745215550) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 9060483083) (lf 7969930276531855818784) (lf 9060483083) (lf 9060483083)))) (node (node (node (lf 13221601413) (lf 136352327729163) (lf 8191327243009885143088) (lf 13221601413)) (node (lf 4228259887) (lf 11543543848) (lf 4228259887) (lf 4228259887)) (node (lf 48934106505241) (lf 136347495727180) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204243140798) (lf 118759604551688) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1187857) (lf 126450683117579) (lf 1187857) (lf 1187857)) (node (lf 1432213954964602910) (lf 12886310988) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 53332287299617) (lf 9150639022727563657306) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211569) (lf 7674755338759085572108) (lf 3211569) (lf 3211569))) (node (node (lf 1270031589404983306) (lf 131948912115736) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 126457663250566) (lf 116561118134344) (lf 126457663250566) (lf 126457663250566)) (node (lf 130307900137643) (lf 134702523662358) (lf 130307900137643) (lf 130307900137643)) (node (lf 3391845) (lf 8191147084731138834454) (lf 3391845) (lf 3391845))) (node (node (lf 6644097059) (lf 12886179916) (lf 6644097059) (lf 6644097059)) (node (lf 62128917192781) (lf 128649974612040) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 134705745428568) (lf 132506789224625) (lf 132506789224625)) (node (lf 131950455947288) (lf 891813892295540772) (lf 131950455947288) (lf 131950455947288)))) (node (node (node (lf 40134926016521) (lf 126450682920971) (lf 936859785516154954) (lf 40134926016521)) (node (lf 16040452263) (lf 139650862661672) (lf 16040452263) (lf 16040452263)) (node (lf 2031833) (lf 9150566961834990714964) (lf 2031833) (lf 2031833)) (node (lf 3227913) (lf 972886377069330440) (lf 3227913) (lf 3227913))) (node (node (lf 14027202705) (lf 1117024657037197323) (lf 14027202705) (lf 14027202705)) (node (lf 106115691323553) (lf 128654404042824) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 1080992560946430052) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 7969714097152671875092) (lf 3227973) (lf 3227973))) (node (node (lf 88521223348365) (lf 1117009263874179096) (lf 88521223348365) (lf 88521223348365)) (node (lf 99739700883462732043010058) (lf 128655746220108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574827) (lf 1103489671851704356) (lf 69826572574827) (lf 69826572574827)) (node (lf 3260783) (lf 828753601236353050) (lf 3260783) (lf 3260783))) (node (node (lf 11544076420) (lf 10469802056) (lf 11544076420) (lf 11544076420)) (node (lf 6107603027) (lf 136347495612488) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 792716001010696200) (lf 2023651) (lf 2023651)) (node (lf 126454307012619) (lf 1044949473765752868) (lf 126454307012619) (lf 126454307012619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543347211) (lf 7305793449980110340134) (lf 77978150488493595035746308)) (node (lf 1342130966160039946) (lf 10469802070) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 121510330785941) (lf 1144042956669141064) (lf 121510330785941) (lf 121510330785941)) (node (lf 206716307161176) (lf 1071944679626637320) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 95118293049477) (lf 126452897726550) (lf 8781587035567761784900) (lf 95118293049477)) (node (lf 1080969475564880016) (lf 1053958868151468072) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 999919527894007962) (lf 131948912312406) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 6272559594774731063308) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670547) (lf 6711214104) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235375299) (lf 11543511126) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 134703462531080) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211601) (lf 8191246162823429537812) (lf 3211601) (lf 3211601))) (node (node (lf 10805829783) (lf 1117021358502264856) (lf 10805829783) (lf 10805829783)) (node (lf 1495239061920055308) (lf 1035947773948379226) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203907735783) (lf 1103512761998884906) (lf 140203907735783) (lf 140203907735783)) (node (lf 3187075) (lf 828753601639006240) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 12885606411) (lf 882806693846089776) (lf 1089541)) (node (lf 97318390243469) (lf 1117019161895043174) (lf 97318390243469) (lf 97318390243469)) (node (lf 65426780905495) (lf 119853210615884) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 101166881308680) (lf 2089087) (lf 2089087))) (node (node (lf 1433745) (lf 6711672839) (lf 8191327257303536304202) (lf 1433745)) (node (lf 135252279607446) (lf 136347495694376) (lf 135252279607446) (lf 135252279607446)) (node (lf 105785658223678075989245982) (lf 119853479100506) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227943) (lf 7674539165976971395084) (lf 3227943) (lf 3227943))) (node (node (lf 18143619768341) (lf 12885721112) (lf 18143619768341) (lf 18143619768341)) (node (lf 1630279) (lf 139649520484448) (lf 1630279) (lf 1630279)) (node (lf 16644907238) (lf 134705744805900) (lf 16644907238) (lf 16644907238)) (node (lf 3490139) (lf 8781370837496880168982) (lf 3490139) (lf 3490139))) (node (node (lf 106113677893777) (lf 12886311068) (lf 106113677893777) (lf 106113677893777)) (node (lf 13893198023) (lf 1053968769527660646) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 1103496271069052996) (lf 1974385) (lf 1974385)) (node (lf 11542921227) (lf 8781623044573571514400) (lf 11542921227) (lf 11542921227)))) (node (node (node (lf 882795696851353733) (lf 5771952139) (lf 909834889216999492) (lf 882795696851353733)) (node (lf 7449468971) (lf 136350985551912) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332377) (lf 1144042956669141068) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 936853181466918920) (lf 3195139) (lf 3195139))) (node (node (lf 5435957261) (lf 136348770959460) (lf 5435957261) (lf 5435957261)) (node (lf 12953575583) (lf 12886311008) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738332016672) (lf 128649974808672) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3473717) (lf 1044949472155140108) (lf 3473717) (lf 3473717))) (node (node (lf 10537361555) (lf 5771984920) (lf 10537361555) (lf 10537361555)) (node (lf 40136939708425) (lf 12885721160) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 134705744887830) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539301) (lf 999900282413105174) (lf 3539301) (lf 3539301))) (node (node (lf 11476983971) (lf 12886179936) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192721) (lf 116554004594760) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367650955440) (lf 936825693675814920) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 11544002571) (lf 7674701308757696561188) (lf 11544002571) (lf 11544002571)))) (node (node (node (lf 79791760605864921497911300) (lf 136348770959436) (lf 127557308973136) (lf 79791760605864921497911300)) (node (lf 62125695688745) (lf 6711476264) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558297154224275530) (lf 1117009263874277460) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 972888576092618760) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 1144050654123114616) (lf 1812111379) (lf 1812111379)) (node (lf 106115624272032) (lf 116559775957068) (lf 106115624272032) (lf 106115624272032)) (node (lf 195719848542276) (lf 1144046255204073572) (lf 195719848542276) (lf 195719848542276)) (node (lf 3260743) (lf 7305649324896429572116) (lf 3260743) (lf 3260743))) (node (node (lf 990879889489084564) (lf 6711590936) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129206509461699) (lf 116561118232660) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856897071) (lf 134705745002532) (lf 62129856897071) (lf 62129856897071)) (node (lf 3375473) (lf 891813891624452122) (lf 3375473) (lf 3375473))) (node (node (lf 10846892702916925472774) (lf 136349911810120) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14295916739) (lf 1053962166686400584) (lf 14295916739) (lf 14295916739)) (node (lf 2040053) (lf 936831191234035720) (lf 2040053) (lf 2040053)) (node (lf 12886007848) (lf 8781650068370359042084) (lf 12886007848) (lf 12886007848))))) (node (node (node (node (lf 1335429) (lf 11543543819) (lf 7969885243834116915238) (lf 1335429)) (node (lf 11611234467) (lf 119857237229658) (lf 11611234467) (lf 11611234467)) (node (lf 119311307415701) (lf 116554944118860) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456473) (lf 891802890870751240) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 253969) (lf 139647037456470) (lf 7674755370644922777670) (lf 253969)) (node (lf 303125) (lf 6443155496) (lf 303125) (lf 303125)) (node (lf 1826911) (lf 128649974808662) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 7231790286609372577804) (lf 3424537) (lf 3424537))) (node (node (lf 116558702747794) (lf 139646432772120) (lf 116558702747794) (lf 116558702747794)) (node (lf 55530505183301) (lf 136350985551958) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 134706147213320) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375445) (lf 8191291198819703324692) (lf 3375445) (lf 3375445))) (node (node (lf 12819095707) (lf 11544002600) (lf 12819095707) (lf 12819095707)) (node (lf 6376005711) (lf 1144034165005467738) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485287) (lf 1103500667773452336) (lf 140203773485287) (lf 140203773485287)) (node (lf 3383707) (lf 7969786161343779700768) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 12885721095) (lf 7305793455477668479024) (lf 4630585349)) (node (lf 792728653582860428) (lf 1117024659453182064) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287348821) (lf 6711672908) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563509310) (lf 936845484885409800) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1695883) (lf 126450683084811) (lf 1044957173300052048) (lf 1695883)) (node (lf 12819194011) (lf 131948912345128) (lf 12819194011) (lf 12819194011)) (node (lf 122610177917086) (lf 1144034160576036954) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408169) (lf 828753600296828940) (lf 3408169) (lf 3408169))) (node (node (lf 48930482233367) (lf 136352327729176) (lf 48930482233367) (lf 48930482233367)) (node (lf 98530627489893313900199942) (lf 1053968768185483366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 1103478675661520916) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342687) (lf 7010501420816051503126) (lf 3342687) (lf 3342687))) (node (node (lf 864779649745649808) (lf 11544002646) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 16040714439) (lf 1117021363334217834) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792661942320) (lf 1103496271203270726) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 9060319256) (lf 7969741127546529169444) (lf 9060319256) (lf 9060319256)))) (node (node (node (lf 319495) (lf 126450682888203) (lf 127556503666756) (lf 319495)) (node (lf 11879702699) (lf 116561118134312) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769417) (lf 981901273039814740) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 891820483057057800) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 1080990361923141643) (lf 3288604689) (lf 3288604689)) (node (lf 140200686117023) (lf 131954281644144) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181475939) (lf 1117019159478976608) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 828744804740546580) (lf 3244351) (lf 3244351))) (node (node (lf 14698111123) (lf 131948912148504) (lf 14698111123) (lf 14698111123)) (node (lf 48933703852101) (lf 136352327729224) (lf 48933703852101) (lf 48933703852101)) (node (lf 1062978719843958954) (lf 1103492969715548186) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3457383) (lf 1044943975268007958) (lf 3457383) (lf 3457383))) (node (node (lf 1351717) (lf 131954281513072) (lf 1351717) (lf 1351717)) (node (lf 16107839694) (lf 1080980466318344264) (lf 16107839694) (lf 16107839694)) (node (lf 974899) (lf 882786895388639240) (lf 974899) (lf 974899)) (node (lf 10469605387) (lf 7674728330355460833316) (lf 10469605387) (lf 10469605387)))) (node (node (node (lf 221195) (lf 116554675683335) (lf 7969930293024530235454) (lf 221195)) (node (lf 1369155862660497424) (lf 139646433034280) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122610379350219) (lf 1117009263874310228) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293453) (lf 127557308121096) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 10469605400) (lf 10134659219) (lf 10134659219)) (node (lf 4765294659) (lf 11543543884) (lf 4765294659) (lf 4765294659)) (node (lf 195719848296484) (lf 9150666050922397696102) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457353) (lf 7674593213570546450452) (lf 3457353) (lf 3457353))) (node (node (lf 1302559) (lf 119853479051288) (lf 1302559) (lf 1302559)) (node (lf 1053955576127045770) (lf 1117009268706312276) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 61030076833839) (lf 134702523793446) (lf 61030076833839) (lf 61030076833839)) (node (lf 3482023) (lf 1044943975536443418) (lf 3482023) (lf 3482023))) (node (node (lf 15503515811) (lf 126454307012684) (lf 15503515811) (lf 15503515811)) (node (lf 981901281160872082) (lf 128649974775880) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147495) (lf 1071939182068416520) (lf 8121147495) (lf 8121147495)) (node (lf 9060401192) (lf 7305703377987562766374) (lf 9060401192) (lf 9060401192)))))))
set_option maxRecDepth 524288 in
private def p31924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53a913c4f10069463606d918ca44b039404cc08501311b0e12780df04f508563618214a44717141f3435180ce0d42910c5650485487e2c88650a43b03b41f146e38e7a1b8a58ac4a516291c263738708a43719dc350c7970d41486603e80d50086023a90bc0f5026e04aa90ac08703424822909c1e321b548460cb80cca41f00cc199520d83a207aa344c26b0b6902be34480aea41703bc1d880cca41303bc903c3b3019948160409190a4071bc4335465f80b6020c32f91e8a4031a8c37951ff80ca146c1a751db8606476a8b8d171015d453e129914ea3fb03bc8fc51fb8de61c163cc8704a3f3022412f80cc8703022c1c0468380b602bc34187970cd601dc00391d4a3ef0a3406651f581d606ea8b9c0af22e604b21c2c08b070947ce0328261019947c61b083d8a3df062c03f80fd232147b605c8296a3c7478c1c240938072024a363c66f0d8d47a61cd805b060647a28f5c05b23d30d6c1a046878d0e02ba8f3c71507b54796331808ea3c7009c06646878d0e19bc03b468d8d1a02ba8f0c41f08d1477e20f8470a3bb016c09e812ca3b714fc1b950e3899a438a8ecc66f0e31196e02d865aa35704f48d551d78d0602ba8eac1ef03f1474e2e78296a3a3014408d51cf80b6081401e80728da319bc36851cd827a0364103824d0d75472e26683dca2b705fc8e446bb80b645ec39e86bb03ee0044003915aa2f7016c339869b22f545c68b881faa39318e416846e18ee21b828e3c5cf0529458600b80af22c2195a364c73d0d91471603181a5026946fe0c5807f237d1bbe3c486eea387074c12151c18b8e439a37dc6e70df546fe166814f0dc61cf435446638cc602ba8dec04d237708c48dcc1d303cd1a1634280aea2c702bc8b1814ea1c702bc1ee90e30d0546de02d80d1011e01d48dac66f0cf546ce1f884a108f146c62508cdca35f0fbc20342138102084a8d6d1a104161b043c951ab80b603640c181af02561a5c35751a98e3a1b9c34051a78d921cf433f51a581ce08dc14851a3920a044c50746c18efe1b028a0c3ef08ba4502333c6670e4d0fa61f484d2a34317f430c519f8f421cc63cd8730a1fb134c1f4861a8f1f1e443c7468b8d1602ba390c79b0e411b0e36190fd04f5467630284a50c7d1e763cf879d227d1a3e34787990cd9466e1da80cca333017c34486b9015e160c0fe46c5842a02bc8b086c4a32f1e5c3615195839614140fe46b78f121ada8c9c6af0cdf1e24337518d80be081c8c6519180ba02bc8b98130a31f03b40e0518d807601ca33cc7990cf1452e8a5827ca2ab13e42f391550e994606040805f0396460410a918b8d6a46263cc86c4a2e345c435b516d80be4602359c0af0122198e34187970ced197e37d80af0cc61a3232ac6b30d76195432f866b0df245b237ac687015d196e05786830d0e195432d866b0dea45b68b68076a30f0bfc05783410d0e46163c486f4a3071aec39e86f8a303072c0fc517f860610d41a2517d81fa45ba8bdc073000a04aa367c08f04f619e43cc86cea2f3022c8bbc3af019945d68b980aea2df45bc05746978f121a5a48dc91b0ade247a8b9c69722e31e24343516f8d1243d4095427f84fe1b4e32f86d2a2db00241a046938f2e1a4a8b5c05d007a036409e916980e6452605791490cd51a9e3b886a6a2af455c3595167831204aa8b2c7970d651a8e3cc86a28de31e5c37851638d4645863cc8684a2bf1ab40d8515d81be06bc05791490d591a6634c87710d71456e095807322b31a4c8abc7970cd545563cf8782a2a7197c35d51518f421d8e3cd876283df1aec057865f0d1507a60f4801f03dd453e0e581f6a29b09ec8a5c0af0d9a45263cb86828efb1e942de86658cca1df28a3c5fd0cd218f286ac5fd21a945162cb864ca28707642fa514188121c9c30d86678cce1e52334c6690f3944fe2fe863ea27b1e3436ac79b0da919a6334878b0c3510e6303833b087144ee06584c4a27318342fb82bb0c55448e2fb9122a26f17f430d5135a1de00d2899c723081144c6268912f8e421e6c3a1512d87e211e2895c3ef08111e163c285e68e471e4439151298c121932893c071089e37e238fc71f0e5f1e7c39751258e5e1e7c3c551238a5e189a395c79f0e55448688d85f4a23f0be488ec28f050e033288dc02f006213d288cc1db04d608a288bc2670451445631d85bb22271e743cf8776a223185c887c4d107d31e3c3c8874487bf0f7c05c83e8a21b1104885c3ed080d442600e80310659441e0e982c6a20b0b0c163808903a609a4114510385b20b0a86fc30f21bd440604583b7061e0e1287fc11b005e07aa87ec7970d991b763cb86dca1f702e406481baa1f30d64739434980ce0d2287bc6f721eb1dc434c50f38a1a145c2fa50f1817e031401a50ef83aa17d2876c067076e0d22875c3c101993c5e1d981c29dcf3c8c77384311e2d070e0cd84be837b070c05a81bc8c5b17dc31650e987660f9a873c0eb05e20a5a872c3d90de2438e3cb87148a6318243078530a1c309942d950df81160edc1be44c181160c2486f434b80ce0c1c1a544bd8982032425e50df875e0df286ec3b10691436e30c84f921b31e343a7c79b0e9d435e1b6847ca1ab186431e878b21a71e7c3ce50d18c02114430d50cf82120582866c45f0c39432e1fb83f90069432625083f108ed431e1e683d51889) (ReplayFast.packedGroup 6 0x11f43c6870d072621ba23ed2d111c611f44438455226d4c1e3b0870a8f9b1c8425292fa88fb4c1496888e30f9a0fd423e88a911321cc4251844925f71d0c26847cd8fde4c1496888e30bfa12743e684630c361e543a484d1093e128c97d88a8a60b217c1e5886ea607128c23d447d80fe020c1f583f508f94c0603f8083259244ce1f791330e654bfe3c6861aa5fb126c97dc15b09214be61fa848ea5ef020c0408544a3ef0a148fb52f58bd218d223ec47d11514bce2ce80cca5cb4b9431a52d1a5a222fa978c08300fa0e4c1e6885ea5df01fc041849d093622a49648886a5d70a2c17c52e18446156a968d2d10ed21c4c041807d25d621ba968d2ef11ba4b4404180810a8a15ac970864ca5df4b8441092ed84460b02975c3930796217a974c7110e694b9e14585d4a5cb159c41052e3810601f496d52e185b2211296fc08301024b2a96ec78f0ec94b6e1e78392a5b306a417c52d78c8e0b0a968c8451132182447084490bf601fc96888a925ab46cc969d2cf0e654b46881815b0fdd4b3e3c7861aa59b0b6432652cb89be151a964c3ef08f94b1e02f86f9230a454c37a800d03f14b1604183a70e954b0e04280e50199079e00e81e6a5830c1c1a452bf809e0262901c05103d53b1e33c86f29cbb037406880db1d8d39161a0920300ed38e672e8e3904ba3912903c19b01da481a87bc05d086a1e6c87b81308f23010402e80d3011e1e443498676a57b093c16652bb89d6156295cc24f256f1a2c95ac6e305994ace06a838b008a0242958c0d5071601143594e5d84a2093c72e52af807e0d5c1a092ada40601d281fd2ab208e0d8c81f52ab86ae0d7482152a984c60bb48e952a784ca17241da85aea54b122486752a3831e04aa950c30724a9469e12981cb234d4a7e06b804524a14a760cb82ef0381489e2799226a53702140bd5299893a18d294bc313062217d28b1c08104aa458a362c08104aa1b1294ac3b106a11dae3b5873308ed4a4e2cd864aa523441c0f5528381ce4a0a947c1c7239e455e8ab81f6a3a703bc8e9528d873e1d2a945c30721b94a2603181a301994a1e01c8361071a4a1603a91b501214a0e11b804d01354a062db8586a4ff158c93ec5910ab949ee13285c7052948460319210a4f308e431a527784ae1bd293ac0cb07c149ce0c5814ea4e3159c12242d785ae0332937c263034e4822875c1a721d549b62d985b124d713ac2af526985fe0cfa933c593019949962b28244a4c71b9c35e526180aa0cb2915c1a300c648aa92fc13524bb00c41a4523b878248ea875c27121d5496e1de834ea4b3158c2af5257a3b20f628c9d193036149561de8348a477192491d52538b6e14d2928c38d0121493e01981eaa49b133c0d8524b8d3207f2924c12d21ea1972923c3b107c149162e58634a48700cc197524180120cfa91fc5f70c6948f621a8130a2bf1d2c8af51e78e96479a91dc2710b6548e601281e6842b036c1258081042948de11e8634a46b19bc03b5233877e0d2a918c2ff06811cb638a83d88bcf1cb42f3522f8e5e11da912c307065d485e074809aa4170c1c19851a7811e469c10c430b861a0c2c2fa51f1831a1d2a8f7c07322b2459a8f5c74909a14776126820300851b3e090849d02f1010e06a80430d9d476e07683e0a3af0fbc18e8406a3ab04f48b351cd8c4a14e28e5c04b02de4892367c07d0d9d1ace03e86b2a36f017c8ea517180be45c28ccc25b2331197e1d1865e8cab018432a516b830645aa8cac0dd23e146061cf91caa2ff093c14050ff8106476a87cc25923dd1e7e03091948f370e948bf479980fa46da3cbc05121fd1e460c192168f13019c9054787830647723c2c18323991e0e1ce91ea812701f4049477f84a646023bac05103cd1dce1b290f880ef016c03b407380b601ca03ac05b00e901e602d8078829f01fc0a741f780be07da0a9c07f02a50d060308340811f01f4047437181060dc219fc061067d0d160308344868701841a1415180fe05420fec05f03f907e602f81f883f7017c0fd413180ba04c2096c05d025904be02e812e82570174095436f81060dba048c07d01211dc61e7838e8433020410c437381060dca10bc081042d1dae3c887848ebb1e443ae469f8f221a7a3a8c7910ea11c363cd870c8cb31e2432c46918f121a423a5c79723ad194e3cb86528e071e5c3b546e98f2e1c0a36dc6e90db51d263a587488e6f1d2c39b472d8e961cb2393c74b0e4d1c4e3a587128e031d2c38047678efe1d9a3afc77f0ebd1c463bf87108dff1dfc37f47538efe1d4a330c79f0cc11d863cf87608eb31e7c3ac46e78dce1dd239fc6e70e7d1c76373871c8e7b1cf43b9473b8ee21cea358c7710d61195e3cc86568ddb1e6437645e78f0e179a330c7830bcd005e33080168cbb197400b46598cb2005a32bc657002d194e3298016a29f017c8a7516781fa01748b35229830248a28ffc3b123fd44660449118a22f022488b50dd80ce4372916c0ed21d10df6045837c813b021404e409b810a026a1bfc08b06fd0e0e0458382840301941004229811208a2313c5f70c4d10962fc8424826b018c09a442b8bf210aa213c5f9084d108e2fc8422885317e421446298bee18a2315c5f70c55433e04390ce82c3021c0b0434d80ce0d321a7c067069d448e3059122a1db0c3c876522b84e2466a914c07f01ee)) (q (ReplayFast.packedGroup 6 0x314059882d0f7601c41f08e7ea84308ac148541f85b20be2a09c49b0c695026032806305ca0ae281cc6090c52031405990390a5e0f84a044fa380ce018c7a88e49027a3e8aa04c0c10166019c83294090382504ca0ec7cb0f7a0cec3e05039818a02cc1f394092071506e0328e291ffa08247dd5419818a505e05983e0a82b081c1028fc4a0733934032900d0186030405981c1052e504c81c82070f65504e0318f531c9a04f47d2541180ce3924a07c2051f9d503600c802503d5502e06280b324455026032806305b60ac2437c11310dd501e242837ca80b19c437b835b067e002403a52bd830a4af2a01c65503f14fa62f981dca4a3067409a521b81ae063423a925124364fa2a00c1c727ff096c0fc53fd893a108a9fdc3d9246b48d438c53f98042009c01680332196109a9fbd0f106a14fd61df8350a7e7146c9b353f1819202e40e053ef84ce075c11791170ac60a529f6c0b9016e19242da53eb86120df29f4c0f702a54f9e308864ca7cb094406a86f4a7c70dc42c3873d0e0d4f8623a8152a7bf064c12e91c8a7bb062407e8130a7b701740c8868aa7b30c5c2fa53d784a607f272bc6370c920b3c72b45518776154418b837ea7ab04d415c53d39202044c50553d180ca080401580cca79f1e343a784f6a79b165c9e5c60f0c954f2630685350c4d1ca6190840d0e4a1ca43a986db09fa4f1e2f182a0a78b0c849e1c4df09ed4f0630893bf85b6193a9dec31f09ed44f69de875309f2176c2f18619227a0a829dec6d70f260a842ef8618a777128c9dd85e10bba15048a8863aa777128c45f93b0a773114c9dbc321262d100e2f0840309f94ed626e84f7071e4ece3898754a653137c9948540a763128c23b526b89be1d343b08540a0db022c044926aa0c309d42de4e55a0c239541ab906ca75f38a4803835720114eb67fd900b0a7e40529d5c1df09f11dee3a8877aa28b183c8a253a9893605e29d3c3cd0b754e9604580870936124a9d1c60b0c514e861819160a73f0f2c18e9092a4fb158c93e539d8e4e101a9cdc12102f54e662b5863ca72f021400d808900564dfa9cac08501120a2c9be53938b161cf4345539189be13e29c7c36d08ed4e3622b912aa7170fb42228408a7130db42a346cf810a00a400d80870d9e05d29c3c3f509294e163198178a7070fc486b5381807201ca285c50b0be94dfe0f58244a6fb159c121537b817a02c414b5379803600ac0f5527d8116022493e5377894611e2942c039250916fe13a85bea6eb02f40588294a6e7099c0eb8200a6e34564095536f84c24d9a540ca9515020c7c53941db83b617d29b6c5f503b60b1a9b5c4a10e621d0c26953698102092c345536783a208029b2c3a306060d148fd8372a6c703bc1f2536181d60bc4148535f874e0c0c2828344a6bb14141a1535b81fa45ca85bc083074a1d2a7d6c25903261bd2265c4cb099e39f27d5cfad216e13347d54fad8992133c7d6535981ce08b404d53578c0618f29aac0eb033203329a9c0eb26a3066c066534f877e0d3a9a6c5cf07620f8a816d02d04be410a3cec79d0f154d2e1f78478a69313fc9a3d0d90c314d1626f84fca6870e241c38e9ea6830c7c1b6908aa67f16f499ec6650f254ab6956833ea6773a9c0a08e8ca673467c23c533781da0394752533580720e2404846cb8dce1b2a999c0510241053e0c480fd029d4cc6044826901991a3e1b184050d1e01d2997c0f501fa3a3a347c68f02294cb604d856707c945ce02e91728d8f1b1c10952f180aa07aa977c05500694b9627692d18c2617d28bac0b9016e19242d851558496072410c48e38b720a021c9c3b7072523860c19175025d237e16588dd84220b0245fc7370f4e1cd43b3856f0a82176c31d42998476039c04d4293853202dc14948a985ee05c431a489985a60b02443c4dd09f121be1f6843f08111d663ac874c824b0fb409248458e9e13e2410c4dd22a91fbe21f84a5233a134c3a487a6824b10fc8ce84090e461e8a08fc125003a047a19ac3350fdd11f62b7863c866b0cd441088a908fa238496888e300fe020c21e8845117e128c98187370e621e9c3a184d3035222648ce82cb05760bda410c47d11c2126c2fb8635110e237c96888e301060204410856511ba21bc98287690e264bc2467c3f50845221e24d847d11c217dc972485f8ac618d21c9c30f06a10cd642f92d111c601fc041807d117e0cd49778887093221bc1c988a8866b0cd423e88e10bee20844678887084617c431386352657159c29a48cf917e208419a885f08fa23842fb84530c6a159c43783df119e237c18f83cd21214ca627b931f8ea21d9219ad31f10de0cd4210831b08fa23842fb808300fa0e543858761119e4b7c46e8821264f159431a532180a60cba19ac86f0636217c041807d2642221a195c32b00420cd2992c05506694c8e027830906594c7e42f931f110e020c03e886f063a4c861ca870f0e46443444c52ef917e4c8497787eea643020c03e87350e2221bc1e5831d07214c7e96888e300fe020c03e9319115221bc45f839387964c0c39a871107254c763888394a637128c269531989320fd421253178e421d3c27b85e1080d4c561fa8428a627056c0bd53118e1a1d0a987d30726094c36252844909a54c2e24f913ea613088c163447d88fa22fa982c56f0a8911f6982808300fa) (ReplayFast.packedGroup 6 0x443a0e7c1cf00ce3be478987f71e193be605281cf1df2019c6f080651dfa031405983e70b9e477c7804ef980ce3c620e7c1cf014a506477c51df840e200277cc35b1df1443e3e2807110013be677c80651dfe433610288009dd703140598ed5a48a0f8a740c7c508ca23120e7c7bb207211bc6f241cd839e07343304e5788621f02719cde506b2378a701c31b09b613dc45c40a59dd63b5405294191bc51a7e37b918521ea1bd4005812c814b3b547758067014a5064736414b87c239ea052ceeb1daa029400c8025283207ac71040a59daa3bac3dd80a526b6135c3a2878f0d3e052c86687d08f53509471940a59daa506477587bb014a4d6c73d40a59dd639f468c87bb23be398c23882ff0092107473f87a9014a38fc31a86b98b9a14ea052c0631bee060c0328e2f038e080c06f80a50d711ea603e807f1bae380c0b487a88d73093402c83398d16454c0fb40a580ca38bc12680631bee060c06280c100b202941d5833907463a040fc8e750d6a1ae432b86e101fa380c2458e5709853b567228eeb288a0d748878ed4a88f1c1435a46bb84b21aea76ad44506ba511c77587bb018a02cc032802528920f9c81192031fd60814406404380ca408c126820500c63d8406080b3027a3ebc0dd816f00863b52a24d44506ba5124a238eeb0f7601940129203101a513ea2782050412408c2e79000a89f3efc7f582070b9e3f22a22c7bb26b6512477587bb018a02cc03380652146407c1f385cf288a411a295c0c501660d7429554499dd65124033944da832429aa24ceeb018a02cc1ab944928970f8484a544986ba1eeca2391df018a02cc775852b87c242f2293c52b0bde149aa23ceeb018a02cc033944707c23c4aa22c2072889511e775835d2832511c77cd40d1df1511e0328eff040a1eeca22c80d221f443c30e505fa0be0d5c8355443a0ca51061ab9058a87f009c00c8330a8375054a0d4fa38c3a199c8864eeb9f460d841b28eeb0f76019c23787f7210950f6349812aa86b17f431d541184b223827d1c7bb1f464d6e22f84610fa13e8e0338eeb1c8a39ba7b6c41108cd3bae1a9835b06b21fdc7328e458f7611ba3dec0c5004e1ef2424c30306dd210e0c4935a9077126431a47f7804e006419747cf826e134a3dec56306fd1eee06080b30f7620eca1a87bd0c4a1fdc42181c110920d6c1a98e47083e3bac3e7852f28392126312806700ca40247d187b3281a5042421c067004e00644218e4906624aba421c02700320d6c1a983311c8d20d69578e488fef50d441647bda86a1ef441647bf802a001c72247bd818250d43de87bb018a019c032806310923db426287bf0a56192415c47bf80ce1fdc41a884300e20cec73947bd8f761efc3de543b8c1218a2a1cc28b05f51efe3e283cb0f7d50d641d806500c63ffc31282d305613c36033943506b60d84786543580ce37841a98dde9dd7018c77552af86b60d8482a4ec79d8e02427ffc60d057618a2424c067215e0d6c744483b907644e4416483ba0721eec89c80c10166019c0328019004a070441d835b255e407c3d982051ffd20ee0338e6f106a0cec41d83d51092448c42152af80ce018c1ad8f5d027a3e9a3e7c7c507aa1f3a7ffc1eb1fc93ef62e686349e7310c479c4f9b85fe4aba7b1cfbd04123ffa7a7c06700ca0d641b28e2c9e673ccc7a4c43f08a62152799c85b0882224a44ac203040a39023e4c6d104f91eeea1e8f330f76225481c87b31eda1f2473d862700ca38c40618019004a474c7b147c98f66006401287c9040a081c3138f4f0186006401291d303d63f2244ad43d018202cc0e087bb0186006401281eb112a40e47a48f9b1cf61fdc1018e8523a639027cdc2050fed3d260318f411c4604f47c74895803200940f58f49286a2254225880103c622e27a4c06500c638c47a4813d1f351f263d98065003200940f587c903c63efaa1ac06500c650d244ac019004a07ac03280630f821ffc44a81e3286b38640a08f38a07340e4a1a889308c22152a1ac44b089e216a81cc7c50f7a111c3e04f6d818a030481c4f639c82080c0f58e229e9f07ac7f54f33a86a0aec3dd8f3300c63d9c85d94391bf6030405981c11f6604f4032902701861ecc10390c323a6413a799c7bb2872018ca1d8f63287a3cca7a5c6ed064d3cce6fd806300ca3d2c06180c10166070479981490f66081c7b691d31e9d50f615d9434a8771eeca1c8dfb02821f1422387bc9bf7019c0318e831bf610c47385439a86a0aec41a543782821f02a1ac7bb285550ce0318067018a02cc1f390bb1ec642941ae843110a950ae306862aa073182426247bba07250ac3dd4eeb9dbe3bac6ee80631e5b04dc6f84eeb80c6383476fceeb027a050c76f4eeb9dd604e4796543183fa1a64098542f9bee04dc6f1542d80460064090542b818a0304262542982723d4a3ddc0c1016650a43dd8fb9857607023ddc7bb285218947dc94191cf941f620e86349f733ee483e5429a83241d27dcc13d1f7141f60318f6c9e1739447ab81391e151eee3dd8625207203140608065098a40443dd90392852030406284c50c4a019c83a940b20d2141483e54298f76189481c80c5018202cc3e5852f07ce131483a47bb8f76509e3068628a3d747ac3d347bb85761eeaa12c2031c85508e16582b89dc704f40a18ee2a07340e431282bb0fee))) (q (q (ReplayFast.packedGroup 6 0x4e446147b38f66230ea0c8e4d014a0d4c82d47b3918601bc3d948c3814a0d6c03288c31be640348e7940d1fa137ce021803b118601cc6f98e0f281a506a707c0c501664a3a6f9c8c3014a010c06280b300ce0194809918d20760f8c2e485272839230e03388c30fee417a461c7f71185378621a87c09bbf064421a812c918702941ab8065200e0d6c82c86730da60314059806707ce502c2db85cf1caa40dc128820704f9029606280b300ce029446187f7255e0f8483248c38fee029403388c32832360a461c0a500ce50643d788c29b0742241b090a69187230c1b283632105230e8428361214522e631a85cd05291ffe33d808e8f8b08147e34775803248e235cc0d3012110de023921a814b019c0218e4900ce018c6fa80c1016640e4737846f0f76506473680a51f72383a052c137099a1f12021d419014a1fdc03380431c92391c1a98e4c80871fdc052804300ce39cc10ace6906a639fa021c7af008507b60318df306a637da0e7d33d0b750296021806700ca02943ff8361039e402477e901d1b06408431282151dd5073e0629417039e1ffc1b080a50fee010c0338f13282207b210ac41d08e107b6011801920fa04820e7c7ff06c202940338025039e1ae410a81cb038e07b421b902f0eea3f8a0f6c067003200948198fe9046607b235cc0671e2610dc78c41cf8ffe0d843fb80c50166019ca2181cf20bd08563ff8361014a019ca2680430ffe0d8405280670c4a1ae421b9045040e14ec0618067004a172c2b185670b861ef4114909f2152085481747ff814a1fdc02180670ffe41523bac2330ee9085629f82148fff019c84487af8c4a11ba3d6c7930c3902961ad83570fee010c05280c50166018c3d687af11721ffc312846d083a230c3e084351bbd230e02187f706ae0d6c3d687af0ffe1894236841d1172031405980631186377e76a8f58918701c47d780a48fff0d6c3fb80c50166019c1f094428f5f506478747ad86b60d5c3fb80c50166512a283c1650131132e2ba850680b3180430d4043a832010c0528067004a38cc02c87ad09963d3c3d790a31f4e133486647af80ce018c799836306ca420c7ad8421085e21ea3d6c0590f5a3ccc1ae8359085a0d5443d84211cc51eb60328063004a41fc1ad90231ec2480c21a8feb040a1ffa02cc0c1016605c40dd4043814a019403180251bc2230c719804300b20ea481c8e411cf637e471880e3049a10d43d6920327b6388c8a981c7040607da02cc06700c639b47378df509925092021c06700c6010c7a7805906ca3d6c822842f1dc101660338f4f00c6009485190471eba0e7c103824d24063c347668fa7099a1ebc8b5404380ca018c012835d06b6408c7b0904b240601640218fea9187031405980631bbe3a041ab835d11863d4476a8f689ea302947408de11bbe0d5c1ae8f51086a1fdc77092aa9ea301943fb901a9d03377c03380651d02407c1b187f7202d3a0606280b300ce018c7408d531daa3d7a740cde11bbe019c74087f7207d3a066ef8207014a3a040338dc10c6a1fdc88785cb215901661d48059032210d43d68f1581b6081c126874b22e619ac00280729dc3081c3ff4e81885e1ffa6efc0c50166377c68d8ed51d0a377e6ef8ee10fee3a02770d10f117249126efc0671bbd37860338f511dc2377e6f08de506aa1fdc6ef4ee19ea23b841ab835d0fee3c42770c0a500ce018c77094371e2938ce0338e3320ce3c541b28f12a0cf0d741ad8f1c9c67019c7198de09f5f10d43ff4f51814a019c7d78f511c92393c1aa905b8fee391a7a8c06700c6416c8338f51286f10bca1b505b86ae0d743fb905a9f5f3ebc05250ada1120d8c8564faf91723ebaa19c35706ba4262a08cdbf26b70d846d94faf80ce18d49ad94191f5e22f43fb85cd28223c042655411a82250261ae9408a8233a0483f4fafa8320bb4a198faf207241fe0318e131cf637e4266843511253ebe1d4806500c601641ad835d1f5e408c7b0907f01b204f421a87ad282150cea0c806709963c0489c86b88997127c03380631c1e39bc2658df5284b10bc449540986b642f29adc0c101660bc40e0528f8b9e0f8a8efc1cb236d230e4618db8a2db094c8b651dd840a4a3a887c0c501660f8a77cc79d23413a060338e759ce60d547344e458ace18d2701c6090c4d23160c181b29187009c00c85f9066122f606180b3052d22e601180190bf20482435ce750716375a400c15b058514ae3089408886f031405981cf8b960f8a052ce4510d602943dd88c5039e0314060806700ca10dc1ad835d11723be445e852b1126180430b878d0f261d3c3328e0310021314307852d0ad6165c2dd88c2900301940128801286510de43580a50f76231406280c100c63a047418df902963be445e8893098a10dc30886170636019c032878d0f261d3c37f8e0306d214b42cb91dd11853be619d8892829703140598e6506a6052a45cc35706b6031405980652132424480d83e70b9e477c955486b9df2443c05280671cbe22e418f886aa3bb0f34435510f814a1eec462910f039d3b3606080b300ce06ec0b791dd1d992006901944f10013a0605287bb1d01443e887844d1125443e06280b307c2009c00c832d083e3d3c03380251cde433690190cd1e193d3e0338065203e3d3c80e4f0d9fca0d947f14f01a14e0d948564ef9814a) (ReplayFast.packedGroup 6 0x20b6021882ca5f71cc497d4027804e51828a0c1132281519615e8d6a8eef1d843bb5463806200840905461818a0e12a2fc7270ea95176307852ca5a74b4ca1953e1a7c21e8aa2dc2b528b306740828160a8af1794204534d85b24d32a2ac14d28a70b4c161486d90da1d92a28c78d0c39513e165814d058544ce8999432a89b1d8ca25c7790b75512630185750c75511626f90a8a887221c2de82030a1150fe0778296a86f182c2914c0f8ade15f460752e388ae4b8aa19c3ef276144961f793b10bfa4492a14c60925251c7e1f792c90e3e101a97ad2f5252550962568c92a83b0b0c1658ef8a837044c47e541789463be2a06c0e323cd502e26f9212a8131cbc3a05405804207aa892d1250c31500e0ca82f8a7ff0eec2ea53fb8512091a9f2c0c703811e763ce861a8a9313942be8548981b303460953e3892217b431a51478ade451a334c66923394f863c791a0a7af15d49ab53cf832a03329ddd2f50c9d238602e88e0a76b17f486d537f84be0a5a9aec7210ec6101c2f08546a5bb4b74982535588a610fc5a8534d8ca2193c3079038a67b1824327532d88a6115421f8beea5c7114c21f8946a55706540df52a584d616c294ec0dd27f54a1e1d393e2a4a3015419751638316458a362c18b0d893cce1dd8f32a47318bc9bf44cb8c06132a90dc0dd2809471e03e93e4a3830c7c9da48e381c6238a7d6c05f1f5943de0c890f68cbf037432f4d83878a360a449c56511254636075929ca15b50cc85651818ade4eea8bfc18d27c145ae1d5935ca23303bc9a6511784c64d52887c19b0989441607791c6a1ff01040474fa781ae4a1a109c25504253dce07091809ea3037c8bf4efd874643fa3cfc2570f3d1e6e030879a8f3300e43cc4e8189324412456c0551f4d226e1cd8f509103068477e486383423a0235cc0410d7120a613291c0904b065c09a4823820a4942049c0d10125207e2878880903b0684952481b8aa644622a2c781102a026a26ac4d50a8a158c2b28824902f0e041bf83f5061210a240ac01f0042200e11480cb06fd1f5e28290368f6f056c1634781816e02e4114803306fd151626a85448e8f0f042dfc26b019915162a28817010601f42df881f25be1da43898395063e20522dfc817010601f42b388d525be1da43898395063e218a2a2c8e50ace208a26ac8170c6601fc04180810a8a16fc24f87810f6e11ec45688290e221d1c3eb882302b6200c1e784d5035205e411a8095012e3dc47b983b9265920661e784d08f6f151440b87350e2220723c0c5bf0aca1e0424f85450c6601fc04187d710521c2c388872f0e8e11ec40d815b0f6e20641fa84950a9e22623dbc545102e200c1e784d108ae1eda414c8170a8a207697188028b7f16fc3c0c7810aca204a3c0c545108d1c3e041889b219222b22dfc545102e200c971870f0e161e3c39190d30e5e445c2df8781103a20a416c910f0c9d2076319815b0926440c16182c70596153c44d919d11d91e06319807f0106159440e888b06464b24456815b0922226c1f5843f080d16fe2a2881725c61c4488b87130f021d1c385872f079e18cc03f80830b7e4414414856511da4c0c456482980fe020c4149303103516fe31982d90b7e193c0d485f109b2440c21e81630849445e2a287d68b7f0b6432882f90ad616fa3ebc7f10aca1f5a45dd0cd0cce434240ec56511a1200e4608565103915162a288030106020496f930511b5200e40b87650ed21d4438992e31176137c401510f8bf6182430c882690db1e3c30c4545902e020c04085450a8e1d943b487510e264b8c436510582b63d8a436c8bb100742a440145458106020427284df066a210430782d90c9a15ac2a287690e264b8c45d481790da205c2b2887125be137c3b2875121521ff2866c113271542a60f184f8a13f4b4c864507f8ad641f616d93e6a0cf00bc00e81eaa0bf0074018832ea0b7170499e861ca08b036c81b44d78352135a81fd15900e940e61dd826b0aaa16ba81bc7bf280540ce1e081a70c92130a817c1cb27ad048e0288122a0430c8c9a250178c0e18043028d009b070d6c6c14c11981a30442b68c16981b15d42b78c0c9e030b1c11591048ee73c0473f87731d093c06a048f0094e30c8c1908a709f5f071c12c81f69f4f08ac8dc4f6387ea12427adc5f506163d6627780349dc317f47704f5186020e1c1b74f4f8a264fd2799c55506fd3c360eb91168f8b3d8c10387c49dfb0ee424584c29dd7267c0f189c29bc30a442b382968b5b03ac0e045ab8b56032c2d6489384460902440c5ef0bd617cc8a187f784c2080210ac4450896114463b41ed8bfe13749e786188297052c440844910f5052e22a84431125029628293fe8087010c05294190fee018c0f6835706b63d62021c14b014a085402181391bc11ece2fc85f708e1085605287b302961fdc2378625283208526f0c46f1bc21eea770c6690c753b56312853a9d9b11cc25f4e818916058272bc18301be45ca72ac2130d924da2719c0c301660a52707c5cf0a7537ce35781b09be31eec3e8480d840e20320a5c0c501660f84052814b06b60d741ab90910086043406280c11be210d485d84bf263250fa6f8c043029604e43e0414b8086052c052813b1cad052e05287f70295230e2f882b88f67010c3d980a500c6230c6f8835b283250a2461c0430f66)) (q (ReplayFast.packedGroup 6 0x13948a89356940b07b41c08b8107060c5c8808549077650dc1b58b6316f62de45a78a0516ed421e2fb860d0be93f865859445148d2e065c081ed1ccf0e041c180cb075e0eec0198cbb19fb08a444c4cbb8ace4b9a5c0d47f0a9232ec5c08b7f0bfa137c9098a5e999737842eb486d8bfa21b42724cc1a68e4f0a65dc54916f13126224909e968713948a89020967f0c849e28af5a73a1d52577c1e314851526a3f854895d711542218b1691ff05b4122463d845a0b1a2a4c8ff0ace07b41c08383062e0eec880836b15d650dc2a48b3916022ccc59f8a0515dd15260f688ff07060c5c1c083bb22022baca1b8567019600cc114836b0c7a527456a854915b518f62b38383062e0e041dd9101286e0dac31e8b3c95d707b447f856706d62bd40f688ff0ace0e041c18033019608a4575862f11320c54972935c95d70e040658383006608a444c8ae291ff07b447f8aeb22020dac1c08383075e0eec0198021062e0c240f594371686312465d8cc1199612b42518c9499973f8484990871cce078c1ad8a7899830c8c1908bce9977335c6258c0509464e7a624ccc3197630ec6658a0517ed2d0e6798ce518ae33f45028c16960b044c2044aeb91fe07b4575836b15eb2d1c5948b33224a2d12575c1ed11fe0e041d783bb25ce0dac5cc8ba5178244945df48ff91fe07b45758381293a470231ecb3715ea2d0c5028b048a9315f430185490f424b4c31e4aeb91fe07b4880836b07020e0c1d783bb062e0c24973943727fe2bac26f8c49064613dc3a687550ec21c4c272838f17460f2c5ac4c4996ce3124a198b6898931ccc3a893c516992bae6248aeb174250cc39a876709ca2eb2575ccb717ea2bac6604c49987230fc62484a30a921e8481053ff96ea2eac5da8b61140a2eea9aec36b27fe2e749ae8ba8a7ff0dac9ff8b9316621524401c78d2341152639887632592200c2a4548984220b1a9ffd12515a94d76a1984a30e6e1e9c5dc90218afa180c31d4aeb8afa0c741e59096937b11642218be491ff07b41b589bd20424d745758b3b11fe1cd43b389bb25952bae1b585fd29122bac9ff84df2943484c5264aeb964611542fe861b0f1a1d3c9e28aeaa93f0c8c98b5489964a449459753ffa866128c39a87370ece1e9c96588df227d4d765968b4b07de2cf459b8b0508aa0c8ca448725080d40864de81ed06d62b8c56a8ad7224a2b824dec1ed137a0a2c5058380937b07b481089bca5a70b2c160502186d64b4c5d48bb3173a50cc399875116e64ffc81052d38bfa4b4c5c9914112694b4e2fe845525a62e5426f935d16cd26f60f6836b178a2eac5da8455173e2dd41f78323080e1c943a987110ece40841ca92cb03be023410882449007084440148ff965650cc59a4803829a0b1a0f6c8ff0ace200c0f685671379205675084351d5107b647f88150c66525c3c082d90c5e527c2b38ae1279a159ca508acf03da2b6aa50c56715b11e063de85670116194416083bb0b3a1e04066549f8c1250a4325837f0aa20c542fa549b85b20b0240ac8ff0ace200c40a89c6a49f116c39449bb8422226240ac8ff0ace200c40a89ba9437044c4fcca1b0ea9205647f85670c5e1ef431989f9102a26da4ddc56706d6526c4dd89c5249e272aa4ec89905a6183415d8f0d056529660f18a589377159c4dd549b8ace270a927c4e50eca1d4492748158c26022ca298899091a20540ed92e500695266252863a900718cc40187b6a92f057417484910be2193aa4ac4dd0bfe436aa49c613056d524624685f4a91f031c0dc548d84d60b02a45c6090c9552263a993c2a90f17fc30c547b878a15ac2ea48ff91fe51ec3db8899136d4f6618a93d8a90b110c22a8c90a383032c05c91c089cb13942be8540a90303bc148539b8ea213da401c803102a15149cd547b91fe51ec9f189bca737056c9cd547b91fe08441b593e3138e4f8c4e192cb0eca1d444dd924f9dd640828e0c2911415200e0178031100523fe47f91c1247e121416351c1a3824f8c47f924f13a14ffe0f18a6ca38351fc8e093e311fe493c4ee51c1a7c623fc92789e313c2273c4ec84df0646470422189d2a49f0a2c505824104860dfc026924ea77703a404c535d8646470627b90d9226d286e393840c94170ebc9ff49f987fa057c24849e783c6221a47fd3e311fe282c507821127c60dac26f92cb0eca27e43a893bd13cd23fea3d948511fd28161e591c091ff282ca3d93bb051608449f1836b11fe28041918a3b147a17f450284038c361e34390840d053e100a502c4431435100e30d878d0e9e1c84201840691ff4b2c3b287690ea21c4ca40878f140a281c2fe861b08ba23fa505d3e3145e4f8c505947b26ba521691f848528a54d76a3d93bb04224f8c1b589fd146628d42fe94850c361e349ae831d13dd521622c89eea7770b649dd84852205520e1d7837ea9030c8c810839503be023412341ed864607b2a3fc2e528fb1844327547ba7c6274410893e306d627744ec89cf25961d943a8902103c62682a1bc52f286d51e666d843f194551de191910aa8eb0c3c1db837ea7c7126c0ad93e2a8e717f43018ceaa8e30b040cf816090b7010c42d546f8116432c21184250612045c01a546d895a11daa35cb9921922e2a644c4a519114b3e2fe92cea8d31d943a893c2a8cf040408d54618086219a432c04310c9) (q (ReplayFast.packedGroup 6 0x1eb2a34d46926d9436686c861c9cab092c72a5535842215ac2a14b11a5f62c42a99c15b161954c697d8ae0aa5f185c86cd0d9272154b6305852f0c51546ea8d9344aa57167488e9529a8520332a93c2110a8d5276a2f9344a45f48bc3a644b3815e1cec259524f8226493a97dd49d25f5549630283f1095a4ce431f54b9805e52e2614cc29095a311aa90d33d299a12fa8f1c08b23c54bee97d8ad68e031c043aa52fba93a4bea996c43f28ed4bee97d9521265a2b8c2518acf15a62b7c56e836d1686432456d873122461d0c21e84d107962b32996d32d15a9548697d932d2a41548e2ee8478aa432b8c56a8acf28d62b724b9c4a3094a25ca9ffc4a327fd4db626f8542a65b4bec9964b0fa6da2c3a996d32d2a3f126c0ad92fd092a4d34a62532d87ea4cb2a6ec77b0b81533689483c126794c461dc84bea5f74bec881815b29994bee56c8add29ba4bec9888acca70f12740ad9386a6232b4424e8ad5159e056c1fa8e8107960c7c5698495093e0dac2239310a5f74bec566551d86da0e3a97dcacf12420f2c1b6846125f62b4aa6ec40129ba2b5456e8acf080e2b32a6ec15b09365374587551b8e5e1d32a8cd29706a1545e19191af28be13faa6ec01f005e537298ed31d0e6954560bb817900960482886d10d17ae112c4a25501aa022f942228948824b2d2c0928b1eaa27180496a551181920f82a87c56b093e522aa86c0cb04d65422a85c3c1097d542625f8650aa0f03b40e0938b81920f923e7d38b0f9e10eaa82c3b907014e762b7939caa0712b43978478aa03110422d8974a21b111c23089648f9b114c3e6910ca9ff0c741e5845329fb44c48d754fb8e661c8c8d74c2398460f545e354f9894a5122996c15b09364cb2a7bc3cf07962d72a7ac3cf07962f7aa79cf0d29e30a8c16054dd82425372996c3fd161e007c99654ef81721312a76c3b906fd53ae18e910ca9d31e4c3af8508a9cf15ac325538d82264e32a72c1d329551bae32986eb0651101e1f7836d08a60c741e58407071e538e3888724a9c34ba41c754df82262542a6ec17702f6039404d54db87de435aa6cc3cf29af15bc2dd54d5803e483a892c36d22494dde1f79376a9a7115c22d8c0098d331a45bb532d8242530a634c45f169d26f64de932d297a08564b7821518d126f6a6a89bd29a553566308c77089a2f62a69cc0108823262a68c1350561533e1dc946ea99b182416c93bf299744a41e094a9097d53261c094c787720eeca45540989a2502423d54c5877213129a3c36d268d530ea5682c3033205daa60c08701120b12a5fc3c1038552f6231844908be251aa5dc0b10176070436754b982ae2c3a624cb0d02ae3122228d4b908a211945f254b9929211344ba4c49961a31240aa8134a96f02e425f54b5965646cc58f529b810e4a6aa59c2f92963032c05c8294a95f0b6417b54ad82ee05ec07281c0a957097c11454a983424d32a53c26b0c993126172861118920ae2a52c4bf29470f04326481b8582206c2fa546f86120dfaa36c56f286951ae1b69180a5f7128497d90c8a2fb01748be41cf839e44da988c38f26221342a27c46308be2532a14c1b705f144562ba9114a7ff12945c153d58be21044313539f85a64f529ced33f234114a6294852526bb0efc1a4534d834e0b0a9a3c3f1095a22fc23b52f587e251b2973c1a902ed33f60a68b0d85ca0b0a4e3c2e505811e06184838283db4d34a4d4027938e0e041dd83af0f0207b458685671976009c9738cfd247d4b9e1c083bb075e32ec5df4027938e0e041dd83af161a32ec2b3878103da2e9401392f519fb12744ee40278f02271c1c083bb075e32ec5e089c707020eec1d78cbb0706008401980270f0207b41b585fd13ba1274a37843d0c361e34398946a961b271c586838300660e040658cfc961b1e0456e49c783da1e042fc84990c6a159c74089c68f031e045868e6787060c5418b9086962b128c58a4c8989463222586c1ed09321e042fc86350ace5274586486d83c629323c0c78107060084019802703da4b9c3c0838107760ebc4368cbb268d21b63c081ed10da0e0c24e8033004e0084733486d90da27229a3c86d13c1295e0f18a56a5ff12b42518c98a5cf1274733c46f28dd312678682c0961f0b1c1618269045121b63c08e670f02009c0f68381070600cc010886d252617ec1b58b0f093a51bc97a843d0ace186c3c6873115ae2b548648ad2961f0dac4eb89d51892274a436c78107060c5c18a80210066009c0f685f906d64b9c26f8b0f093a51bc21e93470bfa21b497f84df0bf24b943a78b6d277a2d629a3d3470bf617d29a3d21314dd4b9e0f685f913b212747228ad8a5a70f2c2684b0f89be2c3c4f151c185960b12880c4ad19211e063c081ed093217e431a85671d0227223c0cb0d03da17e424c86350ace3a043c085fd1386137c909899e8f030fd424c849102ba17e431a87810ace3a044e5509fa1b2185a7f0c49907ea108c98c8b8186124c823c0c2d90f012c3658681ed1d0226da587c5fd161d2df617082c0961f484c4d04b0d83da28162fc856710751d4602a80510851152625187330f464c0c272d44f227d07b62a484e5161e07b42a484e507020eec1d7856725ce2df2272cb810a9207b4502910107020e0c1dd8317286e0ebc65d942906d62c4c58684e50eca1d447f04b7b8afa) (ReplayFast.packedGroup 6 0x1124ac0c4630f811fd624f885b0be218444659581094a4bf43fa55818c22232c24f85f12aff4bf43f242cf8dc20b3a3dec48f0c6a1ef40f6557d827a134aabdc5051dc155e61ab90949197216c46584a50946224242ac04310a9219e3ea84a50f81219642d804310ca1eec304885590aa1294433557789461392abad009086a4042a21c139026e38523aec4dd0f421e8c3d2874f0eba1994a2152e18aca4b82ab9c5212a81238e12888e2a55b04dc956555f8ac6557a99cc49b267143fe06990fea90b126ca4248cf8932233aab8c0ff1049456e12e915aa2df01748b752b9830a4ae234fc05d0d3d460e282935f230607ea956c1832aa5486e1b0803f00e91e1e09e921b06b643d43c38013000a4ab2141c28905060332276c4ed069136a62368da8a2134424a8d556f8e9e13faa9bd53722890cb6029832ca33703b48cd52f38b364bca7aac2f51e1309949a94e4f9e12393c09c8f54aadb2264169822b05f14fee04a93faaad702dc05c85b0aad3031c06485b0aacf021c0458494aacb42b474255638be2042aa7dcb590afa2d6aa2ac6a30cd9251e22e8459128d147e28f85f4a8670fbc20553e5875e0f8280bc0b727c9323697f8c8d19793cb680b94549dbf53eca194e0d9dbe38347968ddcaac306840ba555f8b1e156aaaec08701120b1a777c08b1ddd4d3626188812699556e1d984c4a90b0564a425559898a124aaa8c0cb2aa1555e12f82650ab5544605a9510aaa302e414841e7805e079a777c30900693b96643955119d137e66fc8eef1bca04f477255558b121b9c372555381ea04b2798c28b048d37e67098df902863cc2709c1370272384aaa8cd07183a31742038cd4aa9f14fc10c554d862a0df2aa5c2b70566068c09a4b11816a2c42aa4c26d04015316a6284948b6b09c42da4843886a210aa5ac49b07fa0564a5a953fa9da1252a5ac49b296a12441bf815921e152f6a9f85d8a82b00ec03a52878a7e4a1a71bce371c3650547dd4451a97a1142aa3c2b72a7b041c2fa5217809e485a71bd53d1c6d55161d983e0aa8737f421a8e72aa8309bc100553f87c20ed42e94f1580be3c52a69d4d3295932362528c8c997f311c1b68cbeaa7b08241018e28aa730f2c1b448cb919622cc250889ea077394c81d94a7840e404a5d4c49d219600d408b842492fb25f45d4444598d211124bed513294d25ce4b9897d095a25d2886d2e3221954c64c2897b894225ea71bcffd282a38daa8dc0530241544e5ce84a31751316e60d83cb18b5540e30682b2a9ff159491f54d3833605daa5cc2bd056552d624d848ea94f2dcc5ce8b7f29fe2d7aa50c4a329fd527604a8178a90b0ff424854558bfe32b2a25c265052d4f869f0943485af0b5416b4445888a2dfa634cc69088631a422e8930a5ab4b5423e4b07a4262a6210ac21529a6512a222cb8f088a24fa575caeb160e1134573544b92a211044bc533f89be4ef299cc15b09294beea8d90d6a5cf0c1c1a652d989be150296ac8df26d945462b7933f226d1fbe19187ee9eb3056ca8a4c6380e2388a394c1130e5131263a7944a966752748d74b3182aa4d32591c7050e2d2c5ea818b8a9627181425683f1267218ea588c0b9098d2c2e174815505851fbe1908bd288f30b9ca5382c0824b049423c8b2e8cd34b64269447988f22c4c58887ef024a2c8c5928b190c022d1425083f125aa2cf223cc1250cd21fbc6248b17167a322459285fd0c362c2c58c83ed08f11f3e3e790d08cd304943f78b171892056c16182cb167a17f43348b189647118c4924b17a90a11246314b13824a2b623f7c1252a710bee88e82fa824b1fbc59984df0fde04945898b1129722264a298c4904223c340aa939f0bf6184c58b8b23166e2cc4256857d22a218ea5a5c4ed1eb104963f78b3309be04943f78b4b0bfa52825a5cc490fde2cda58ec4ad08f12c4e56b87ef96262c743f74b47a7c251b258ec4630892248a3f7c7ef16262d2c58e84a30bfa186c23c85e12426294a58ecb4b0fde2c4c56e8b47168a2c725a5c7ef1626137c5a585fd242617f430d878f0a920db452252d588f2186a590c92916412d2e3f78b13169631245908c5fa8aa24a25a5cc4915c513961f784798f1a1e2c39890d309ca11e23e7c78d0f161e54390872b0e921f3a5a2c6012206053496a479d8bfa1e72594c2cb05862c9e0a689288f5b1eb427c4b15849e038c8a647ef96261fbc5888b15165217f45a54b1596261fbc5888c4919a2323c26f860124262aba3f7cb45162652e43f790211132514c7868155273e184c5948c5f162a2c9c2be8ee0a59f467496787a2a043056ca294b4596262d142fe902116222ca45a5c4df169540865a2902115a9317e224845518bd4086589815b05860b2c810844908aa2c1a810c5fd0cd22b4a5a5d21314952d163f78b1115a92c4e589847325f652e4a988c491132514c786814d02aa4e7c3098b4b09462d1439b94b4968b1e9c5a2902116812c4e09292fb16562c460ad82c30bf20fd4740951f0c8e2c3a494c4492a251fbe0928c490fde2d1c22a8a5921b11fbe6248b12824b4bec59a8b11189254c497d8b4b024a2caca29814d26ee1ccc391938d1251049697d815b09360b0c1658b4b024a2c7c08692e70fdd45468a88542aa770fac97e5539a5f62cea3b8c36d0ee154de2cb93cd0ba649bc2e847ad8ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x483e90781ea928f17e44a38964a9bb0a0ca9454af863e2552a48c223113151866dd8055241551360e39435849a07e2a16c0dd24351f3e0e987cea41717e49054a138226284aa11c4dd0bfe484a4b9c9732a6226329f7c56509d6156a9e2d3c11e1241f29c5c5630b22174491e85d2a69706548814f5585b2533499e8f552251206e40e881a9eab3d54a5752d7812a091a94cc5f925310c5618a848707094b3e15982b70346551c09a52b7843e0b1a710ce2106ba3f8a921c01f24854a960b3956ca007167c83e4f0987823c227e5d4dd09fd3f0e1e083b925751ea67e187a91c4d3f0e7e18207040a3f2a7e1cfc30412400a6fac05b00ba01846fa524b80b6036c12580ae907717e441d523da91649bc894522f894650d23f0c49d0fc146fe1f784df064613dc1b6922ea2fb4f1422c909ea2ef014c21150fd87e24e3a83dc56f0a85413ea4882c6a08b13acaaf50278b8e40e27dcc49d08513ece2c792ba9ecf0224135919a9ec718c40bb47d787561f5a7abc0d100ed3d360c280e10d193d262d585af0782193a7a0c3b1069d3c8e25190d30e5e548c31d48618a7e2182459c03d11653c6601e80749dcf3b9c0a4813d1e993b9e78c8dee839b3b9c0a481cc9e3304fc7204ee79c4604fc6f54e4f84020aa48a14e33805e046a6fdc02d065d37c601c808e98bf43bc9014c49834a2d1607f813496530ee49f54b159e4a10d478c4a0b88e60582479c30d065d1b46368827a91974fbc31a48b3841201ca457c30307460d02455c03900e9229e05a938a913f0ebca37489da3f2226244bd4ad032e05da448c00f002a46da447c4a513a521f613291ed21c113461d683a109a116361d6858c90f7159c12044a98af212a431d486781b61f2403b48658cce016242dc5970a4521661cd83da90ab112496743178be6124424a831729d9213624d923e905b0ee41be480d8ade31249c847f5879a0c7c3f3c5bb0ef613da3f2c193073e4ada3f0d0cb08451f5650585930ab11e961cf819316291d7e3af87a48fa351342a047cf80aa3bba3e5c24d20891f0e3a7872109fe0a7c205465d832a021c076917680930c04024865c82d305a40b0468780b61a1a3e0c51b06951ef601d80f701b2054ca2a80748e570aa4a8c468f8112099c066466987460c0c19f45fb81ee06040a9452b80761a3a21dc191247910e62aa92a4886716442e944098b22156a1f9c4991ec5073609e8f408187036c03b40198a560064061861508dd052e27592e08187216c42a80c30f7603040328023273e213200cc0c501821314061885b00c600640a581cd07e610243e888670f7510262258e4e87e718ac44e41cd80c607343e084631c9d073603184491c9e219c83d414b8032031406084c510b6019c032806328c2052c2fe83f3226e1e2c8698409094a46746fd90ab204e3d9c7738259086655ec07a818f027204ac0e6924a8813052ca3083f3226e1e343908019018a0304262843911964c6443d87c1022610241f5957e8873010c033806500c642ac8138f671d063c8c770879d2af60eac1a180f5031e04e437b90f502590fce21c814b90b651840a583f3094a112c6f843f38296216c00c889d0f76232c98c8f4910f5052ea308019018a03042628063029622743e08df9018202cc7dc414b90b6019c03184a50f7637ec7b38ee702721f4200cc0c50182131401180190296227ca1683f30faa046c21d88f30f763a04465443b913e031406084c510b6018c02c87951d021d244658dfb2afa3d9a1f9c85b08961f520a5c02300320484061885b07e6232c3dd814b113a019403194232b021e720a5c3f31196031406084c50296031406084c51bf61eec42d80b300ca018c21d87d10896409c7b3813d1f660704178880d209d10ee03380631eae41ec21890688297216c2248065204e018c7b38dfb087604f406c81830f861124302879d04b2052a21dc85b0892181487e43f3818a030426283f50046006497e811a87db17c40ad92d725f9030e061882c8297186c3ca87490f161cac3c6873107e224a486484d1087601fc1cd917c824f03d41f9843a8187216c43280c307da049c44f8c5f1165049e0a5866907da031406080c3098a1fd442d88650c2a049c23787bc824f1f2c309879d1dc209742fd85e9024e229c3f385750afa1274457885f1155049e868878b0e560fc4494843b024e46fa3e5c7c316521e720a5c66902951ef60338065204e42acabd8613112d19a621c886487db216c4329583018a030406184c50be2052c24c88650c2a008c00c92fd023611bc212414b818a030406184c50fea216c432814b0c261854033806500c6008c00c812108d6409c7b38e8321563c8c09c957b0f95052e2fd889f111e0fb43e787d4818717a406280c1029612fc0619103090218d2061c14b0c8e216c2fd88650872186c3ca87490fea134c0d482f9018615942b18e328187216c0618025058208a411786688873560c42d414b8c1e1fd443285fb0bd2216c060802322060b64160814d0ca21ef40b084390fc212740a5887d168a21ea3f0c0c5018618d42a685af0fbb3914092443988aa186c3c6878b0e621cac9a58891114e0fb421c88588f7b440c3fa885b10ca17ec2f887bd25fa1264242814b0c361e343ca87210e9213443f087e5003202cc04c910b0fba0e341c38ed08f7b17a42f887bcab07) (ReplayFast.packedGroup 6 0x3596040807f1ac73a5c6b0c2bf1d1d3576126805f229535668768ea09aa7144c7554d51a1da3a8a6a7cd210c692ca61ce8d4f0eda46141a082fd002a0bfc5948e9e9a9f09442dc839d0b1618dc4408e8f031606246a6ce9d05563a32594c2510b720e7459494ed091614f47479251031606247498e9d1d1a0aac74a85050406161c93181f8860b0bfc74f800f05fa09442dc80e3073a0184346868b23ce1b9c36483050b0e14042828e9524a23a4c8aa8d4ba6e63a5a182c30305fe0c1400a80e3073a01841ca870b0ec239542a34d41861600d269ac50505fe0eac1a2450b8a22142a699c0cd25e64a4c1d985d49a5b34b4732835b212134b61a983571cf534ae26784c91f21117622e846318e1349e0a0814702923b72692cd731ade0e346934d139a263c6c1c58ea49a270e341c38ea297ab037491a88588c7b04f4097443f877e55cc290803306a101260248d1286670e74267835907b901262fb828b057a0122198c0812afd08566a98dc8809301242fb85f9042a36a2091c3ad0e9501262fb8567087e2f5419883c5009256541b085c70c7a14da024c43f05163494198843f17aa08ac91c9379024601241468285051616dc69a8333071a17dc6a6433381ba17dc2fc928501261a0415e93331a821c7409c83db1a9e0e649084331887e2f5411585672b320ccc5ea822b087e17dc2b385b72b2a14dc2e785c70a02411431e8d331b2a37341ab8257066236fa199c43f066634cc2e78d3686670a2c024812317aa34ac0688333250934ae2fb85f9057a4ccc6a08da70272352c6a74333887e0a2c1998d258bee0af46954333887e2f5411592390bee0a2c1998d251a5a0e2c6a6c2bd1b4534b62fb82bd1b4934962fb9483057a369a199c22b0bd6159c2ad85c70b92372a11bc38710b214fc38b870506e1048e142828b024603640688d61234a3492091c5f70ace353409183332b2a171c29b8d2d046e35bc6b9920b2a6134b62fc863d065635ba31ec5eb0456563c2ad8db71b2636f41ad82571b66563428d94750cee36046da91970396553a199c12300920a2c21f83331aa2359431e8d2c9aa308ac91c8d358bf249825eac28b0665048e091843f851608dc199c5f728c9048e1458d4d066600fc02486310bf2159c2db8bd51a66349c1b0822b087e48e403a86750e3a3dcc69a8d5107822164698837d08e6122c691817903021ef40918d2090b30e1c42c4d518bd634e42ad83a129da0f6c1c38d3097ab01242fb828b0b6e2f54aca836106ae14dc2e38d731b9a36fc280822b1b2a411412b8331a8ea0cc46e34bd58bee519431ec799087f17e40a193331a810cce2fb82bd1ac50cc6180838b250d01262fb828b057a012419881010c6217e4146828b0382047c31e81788093032419880ff1a9e04046ae818920ce35ac689805b01e600c400e8023005218c42fc85ed087e069c88b8dab0922047c6ae807f0c6217e40bc822d1b220ccc1be81c91b46369402484750d4e054a21fc5e905690cc601180290bd217dc2f6828d050a0a2c15e8d5902160cc4066819f05690cc62f68d5902163544689828b0bee0af48338d6b087e35346d380dd01e600c400e85f906622f546d64d599aa217dc14582bd20ce35ac6a081051b0a065c6ac4d858bf23d8c9e981e311f13566145828d03813546689828b0bee0af46a08029051a0a1409c81431a9e358c9f892109a9b0a2c2fb93b29a97065c8c74bd5873217dc13a85c70a6e352c5ea866b1e32473c90d835b1b02146c6d94bd58bee14dc28083990bd21a4c37487031a9a35446ac83b7077a146c6c292931b1636041c3889b06c22f242568bd49ab314042db812b015206440c7858b0f3a35641ad935a9ab317dc60481e314f935462808dbd1b1e3e6c28d8dc49a9b45943498205254650048b68db1057e365a6a5c5011ab235446a6921b0a3619ac6a59165040a50026a0c5f7057a350221fcd130bee0a2c21f93b38b9e564a21fc0f30062007421f444381ba0d941ee91d900e910fe2fb85f9057a369c6a080dd028e14ac1998da2842b08542fb843f128e110c66d81e3156d10fe2fb85f9087e11249d9559ba3520f6aaccc5f9048a48e49305597a6e64dbc12255958bee0a2cac9c2bd1b59344e14585f71a2548e6019802124715646905846d1b71482e027920aab1f17e4195558d9a5a36cca3a8093071236d2ac5d1730d3e5616009833eab030b1c0cf82c08f771eecac29580ab13077c449555989865564066558784020ae2ac2c3b32a221312ac1d4a9098d56062b185d10b261eeca5484c4a7170d6c1a98e6888ff11fc59447bba4fa16449c5948b093e1eea9cbc567272d216e2f985f110b513661e784d8a4e302140449270aab302fc05d808b010e5562abfc25522dd41b62b2906caafb0214044937ca4db49b42ae53a187464e82900c79b240245faabdc567247d427e300909f278502661118893048a039c04c555fa6e6207c2ad554786464f0aa91cd1d2a46372aa30c35b06c25182a98c35b1ae154a62fb853aa8c351846e1552386b6370a6a9c35b1b8135366a68d531aa203747cd4d5581ba036c6ce4d4d9aaa173c6a653b398fe078c54d486d90da2cba1cbc397276613fa4a3c5f918e2078c5494215928e085422e846508c617e45ec42158bee17e410a4d13857a344a4a3c5f7128e25e2a8cccbb0249)) (q (ReplayFast.packedGroup 6 0x4b66e985011ea23a840918ea5004a3a5402f817f019204b41a88393060e3a8c74f808326863ebc8f385b7220904b60128e9504b207d474e872b1b2e04b27d7d59902463a940128e9500be05fc90d866b0d261d2c03f800b1d1e04ac0ce8e8c9ea3009474a8f511d1a068c74e825902fe0674747807f02463a940cb8e9101c20694754805f1ba60d6c87185b71f5e441674d8ed51d5543e61a992689f5f048c7528f511d1a065c74881a51d5213347538faf06b225227d7cea71ea2567c7464f5182463a941ce80251d2a05fc7a88e9101c23ebc21a8ea9034e068474e8e8f265e096403f916f027a374a7d7c1231d4a3d44748839d01c21e1e3c38dd29ea3048c752839d004a3a540ca819b0332374c7478ea91d3a037421a90f890870ea47a88ea08247374c0128e9500be05fc75581231d3a06640cf81a70e563a447478ea901b201fc4218ea11ea23a6c954928b1d323a7c1268207007e45a27a8c3ad074a3ab40978ea29087048c74e819f1d1e01fc0cc8e9101b2069c75481a31d1a4cbc3958eab004a3a540bf80c7075210d46ef8f15108643d474c82530ce23a5c8e7915b1d25048e75580c9016a048c882412f861e3d3a091c12f1d1a065c74880d9033a3a3c03f81a51d523aac0128e95019202d410383e7004a3a5412c805f02fe16dc2e28f511d5a048c366412fab3a009474a8eab019202d47d7812f1d221e14882d28f1d313ebe0128e9504b23aac0bf80c9018e1a6c87a86e322a63ebc10282071d263a6474d91050b9e439c1158e911d2e0b4406c8081039640bc31b91990a0243847564faf804a3a54755817f018e1aec7d7914f01b63a4c74b8e9922b708ac88251598b920f9a6cbd15900f11cae0cc81a31d2204f474646c3a5823a7a099c0db1ba504be0cb81951d1a459c747412d8332068c0cf8e9123aa3a32012cd970049030628d8200804b3a346e9959d004a3a440cc8e9d03363aa40ca8e8f0182568c75691670d361b8c8ad40c19d2206640ca81d7059100966e980c101b204f40978ead2b460744749803d00e619ac33986930da6009474e86c324c900960bf819f004a4cbc096412f9ba604f46a8812f007a55cc749412f827a030406c817f025e01cc0059370825f567402d80c102fe03648f791691d1e09740cf8e9c81830304ace8dd2818305fc0638dd31d5603049b393731d26568474b82091e363ab404082571d323a3474d95a90546474c3958ea51d224d6c06e8195265e45ba060ceab1ba6140428a851b0a323ab475083ab025e3a340cb8e9101b23e6c74f80c1017634840ff8f1b02663b74749412f9d561454756851b1d420eac6e9812f1d52069c0cd95a6ab53374c74d82091d320bc417695a78e563a42097cea1086a3ab4280817f025e1a7437d958d068a01bc007801322de0974ad2cd931d39568e063929304015686749820924cb3aac9328e98ab3f065c74881491ba55676aca95999d4e4cec0a481971d21565675587af1d35564e7508501069d35461d583a71aa23a82ac6c43506851cae7558dd301b23a740648d212ae63a4c1048e991d364994756958d1d42146c3955265819202d406385c70a2a49ec2d7937324c956360bf825d0756563421a8ea903423a3c997807f22dd563634f88e1010255fe0078e97068a14049b955739d56374c06c80c703a24fcc9b38ea10a02145475683ab1f364bc474f51d5a3aa3a3a459c8b31d253c661158294804b4a4c0eb8e9703a23a4c019802b004a4fd475084351d520f048758649034e3c648efd10f23be03c2a98c24f04ba3a6475680ef076a47ca906c39d06b655cca988037007a483474955738cd61bc41a0850126e60aac160553186b603741ce80611b4a208c747807f2906140428a83411d5a46141558e9d04ba062c37a5483a6de3c6c749521181d64842a32c39b06020dc2a18c00b025550360c7805d27ba1bd48c886b7002207f29eec00b001a50c29e9c26d1b1e3a529d9c1fd0d324f729b4c5b928194bbe34586e3257946960c181851a993c660778ea526b6033c6e980eb1d224bbc74a80b71e323a849b482009e3303ac7488dd3027a060c040805b01de3a9406780b9016a0d6c3c384351e323aa4335866f0e9648e412b8e9d234a3ab29b4c03301720d429adc39b073a3a8c1c98ea0a5df04f412991dca527145475550e3873e438a943c1a723494a162e38eaaa4c70614127874aa473020412a86f4a46b0e741cd83a11d423a8c75692239aa60e4a8fec24d04a63a648fe8e96a3bf0ed48d2c64909893d8e94b90dc9e37081474d82a71d293b7618592ee9b9b019469088b300e63a4c01b81d1007e00d41858e9e9b8f0a9c7464dc5820a04d2471ce990412238a182c30507b936d699b8dd30eda082401e8da49b630bb474d4daba1ce3a6a6d4c1990b59369e1788e9a9b4b037403b476d86b6374a381cd8f1d2a038c38187150eda461439e83ab00c20d6c1ee83050a024dcc9b38e9704da4da474e818f1b473a346cbc2a71d350c161ad83ab0f0647a41a183051d46129c5948ea88d97095c10c86cb0b0d365612f82970522088c013831587720c526c9c2a31d35350604091de8c8f0154690817f030e06140c181811d523a747468e8f0766018c0438105098a12fc323848921de35026c8c2071ba5363e6e98d8b81c6096c1038d8586b61f5a6b7d2231d55) (q (ReplayFast.packedGroup 6 0xeec2aa815f07091a8e1148e8d014606442178ea1086a03cc8c84213a58e22441a2410b82161a8c75682291d1a062403f842f1d42028c079802300520094132851f0426033407580ef1ba63a44752813d073a45ba109c6a31d5a08a4746818900fe10bc750805d01460e641dd83c1076a1a347518ea91d4a1bec18184350eda0cfa085ce990426042c74a842f1d4208a47468023005200946cb8e9921ee3a7409986a31d5a08a4746818900fe10bc75080a301e6008c0148025232210d475483c121d619248ef50f7842604cc0858e95239e10bc75082291d1a008c01480251b2f0e641ce80cd266e374c3c28e90842704cc3518ead02163a541148e8d031210bc75080f300620094065827104d63a7474b8213239e054c1d483a308e63aa475183850b4e131a351c6a31d3204cc87b46a3a3fa032c2178ea102163a541148e8d031203cc012825f1d2e072c6cb879f1d521ad43518ecd02a547f62178ea102163a5428282291d1a03cc0118029004a43dc06781f5019a3a941d983af1d52480475151d5a3d23a8a87bc42f1d420eac1148e8d0312028c03f805d0d1a1bec345915302163a5428280f322de1fde8b881fd002a0d040388dd28a3b10bc75082291d1a03cc0118029004a033c0fa80cd1d4a0ecc1d78ea921ee3a8a085c02f23aa042c09987f71d31042e0a6810b0a3a09b48e78e9c8a3b475428e51e7876612fa085c42f1d4208a47468023005200941cc83ab07520e747568ea91d4a09bc8cd9209019a042c6e983fd05a22c428eacd9304520534ab18eab23aa07d40998ea51d3209848e982b51ba60bc406c8e90a3ab3a7475585151d5a10bc75083ab239f08a4746807f031203cc051805d0d0a1a8c93951cd857e3a5a217d25d077a3aa41148e8d073206441d88ea503ea03cc05183b71d46020c8c8842f2b2a3a9a8ccc7c11d55461e3548076a2ff081c06186a9800e07da34cc699205d084e35486c90396084a8bac1c11d21459e3b687d71ba53c0635a9189043119661dc8ea2845308a474e82a51d35147e0118029004a033c0fa80cd076a3a92114c10505960b0a051c2291d5a028c94980a30492147601782008453097474e8d930145029e28e851e8147028412480f30062008c014802f004a3a5412d8259049a094c7568e9d1d323a5c0519117019a3a446e982bf1d1e029c1148f0123ee3a4c8ba85af1d52196408383fd1d1a0e1409e8ea3239e51548bf46599a42142c75540a79d2a096474e80a304b63ab405392871d51029e74a82531d2e096c75685551d4614f412c8e9d057e3a3c05680f3006211d48bf86ab0e120dcc181935d1d41028e74a825b1d5a0eec75183bf1d420c0c1e08ea904a63a5c1268e9904b23a7405680a7014603cc15f8e8f08ea45fc35286ab0e120dcc29e8f011d26071c32c803d1ba5456e12d8ead004a0ed48fe51058c9617bc2ac50e183260a9474e503f804a04d2813c1351d193ebe019834c9ea3061c8714f4d8a7e3a5a6cbc25b086a14149d94d4b87420eac1d38ea51d423a8c04587889167099497980cd052e0f049e042d18c6e3a440c180cf01623a641378025027a03c474d82a31d3a54c41688eab0dbe145433793671165004e0c7866f00ba07d491c8e970cd61bc400580130e96096474a8dd326e6140429087831d4110fe0c7805d03ea04f478d8f4d0cd619bc37886930256002c0098d971d5a10fc750839d0f0648e42808d4a9e9b07d4690921b1d3e0c2c03a835b1d423aac28d834c9e37063c02e81f500060024002803d02563a4c34e869726de1bec28087831d4214847568d978742097437a4d1384be456a061c207018520a617f839d00c207d47cd8341027a1bec74d8e8d241a208c74a82a51d1e096c74e807f1e991cae06c814900e9196e32d8193030e3a747488db1004a16b232dc35b03ea0eac0308257010202bc3a5868d21ea19ac37d872b0cb6141474a936f1d2600f403b94831d1a10d4ac2843a8cb7020412b83ab0e5601840fa868b22a61a3437d835b0cb6563474694830f3e3a52395c06103ea1a3437d835b004a140432d958d1d1a04d478d90671d251b161a991868d3f098414a82970772067c75191e90de6462434f8e9704ae14fc10b469f87723a8c8f486fb0cea0d6c0fa822b1d2600f416980771d3a3c6c12e8e8d031e197a341c2572a9d067e280819f1d2a098414b853305763a6a0cfcdd30a020e740fa8061004a141475683c104ca16bc870923b0a7a18dc74e812d23f2033474b808703961b14747412d84b2018c746818f1d3620a4748813d05a21b7c3708697286202ba091c69f067d017e8a9902e804b374c01281231d4a3d4475080c906c21b0a012c1231d4a00941cd8ea31ea23562012cdd31b2e3a440918ea503ea009403f800300163a3c0ce819f1d1a3a7409e903f254500967558d971d22048c75281f51ea23a840128e9501923ebc756851306963a7c02f825904a6093474e8e971d32069c39590271d52486c68984cd24ad017e0648f511d423ebc756851306963a7c0918ea503ea04b40128e9500be05fc37a86830cde081c90d8e991d3656642e391cc9f5f048c75281f51ea23a840128e9500be05fcace825b0dea19bc90d80751d3e00dc9124d9782463a940fa80251d2a05fc0cb81950332374c7468e8f265e3a7403f82592b3a45ba0fac0dd1ba5) (ReplayFast.packedGroup 6 0xcc49978087242a1e2440a405f81de098401283991a9647cc02f8eac855f09541088081087e469406c806500b6005413a82af04123aac74992ef03a20e64263851f00ea0b2474f80550a39147e1cc8065002a00dc01f8e9f0a3b3bbc3e08ea307463a82263c66b0dba4af2164c35710863a84754851b24b50abe74c8d931d3a0abc04382c8855f10fc8d28133002a4af436f86e30cde45ec6e682af1d1910fe09e8da288773a6c217c2a705460aa4746843f1d390cf6753835d05463a741538e8d267610c40c7958a85a30e4c94a83130a6a172c2ac41599d56171474d81591daa3a9a0acceab085e374c0ac8e99076a171474d83e505a23a54103824d1d2204cc0a4833d0da201e2168c0b70a2a16cc15382d11d1910be1da8d6e836706140d943e784de14549e843e581da17141da83e6867b0d8c1ae8e9f1d42144c1a54229a8323d9a109c3071e9d056675585c5076a4d8a098c2ab23923a72085cda71d21028e00a903e80d315941234029830e42da011ce911ba600a40118e990b9202cc1cc83e48053017c012802904ca482202fc0150056006c016808b1d463aac1d18ea10a264fda011c065004500a67488dd31d3200a41cc8025019a1e1474a82d107320094262402984de008e3c28e94802b00c42178ea102163a3c00a839907520e8c0ac8ea8802b042c74782291d1a028c07980230052009421d8ea9002a017c0348ead11220f0406681311d4a4cdc90a8e911d32374c09e8e568263084c0988e90842701a4756843b1d521a8c74a842f1d42028c01180291e121db46e98e9904261be437d91530cea45fa109c42f1d421db40348ead08763aa400a83c102163a3c018866902b3147c751413180be10ec754851d002a10bc75082290f0e3a32034c43b1d52017c28e801502163a3c2178ea104523a3401180691d32485475281310f0e3a42098c13100be10ec754802302163a3c0348e99242a3a9400a82291d1a1a8c74a851d014610bc7508505281a3a74014935305de03ac3b68dd30772554414b916b040a3a8c2db86f91d261cf41158f4d0b0d04c602f843b1d52008c0858e8f00d23a6490a8ea5085e3a843518e950a3a028c8b34069885e3a843518e950a0a10ec754805f0a3a00541148e8d0146008c0148d910426060c74892071ba6362c752405f802a1a8c74a842f1d4208a474680a300d2017c0ac8ead0a0a503474e826304d23a6474b8d9127a645b475286bd0df64d7c69a8ea309823a7a02fc0150d463a542178ea104523a34079809f02663a64132825f02623ab474b869b0a0a017a0acc01504523a3405180f304e209ac74e8e97031e4812034c01508763aa40858e8f04523a3405180f309163a8c041806902b23ab41388e9d031e46420acc06902163a3c21d8ea909163a8c23980150d463a542178ea104523a340518505281a4d9474e853f04d23a5a034c01508763aa41148e8d01e6027c0998e9904ca097c0988ead1d2e1a543828efc802b1a8c74a843b1d5210bc7508025002a04cc28e8e990196099412f84bf1d5a3a5c282902f288e3bf200ac42f1d4208a474686a31d2a10ec754810b1d1e008c01480150306063c7488e9d0d32374c7568069240e3a946c58e9926a60bbc9f84069816e032c88781c305ba05649554015885e3a841148e8d0d463a5402e80a301e6005475688910dea1a148b7866f0d6e131c19d833d00d207ce8c38dd280d31a8c74a82291d1a017407981f30cae01a46e944c784523a3405180f322de017437a86b7230a1a8c74a842f0fee3a8200ac4c70d463a5421d8ea902163a3c2178ea104523a3402e80a30046141487b86f522e2461435b8d9103fa3a6400a921506821db475250f7885e3a843518e950a0a15ac21d8ea902163a3c0188023005200940408083066a3a5c75183b909160e140668b110aae5172263c6a31d2a10ec754810b1d1e10bc7508031004a032c87b808101063a5c751826b09160e1475684c70aae1414a2e8334a1ef43dc74c86a31d2a08a4746805d01461bd435b91cd1d5a09ac74b8d91229d47362178ea1014614146c881faa1ef1a8c74a842f1d4208a4746805d0146099412f8ead1d2e14140f7c08103de40ba351c43b1d521a8c1338e9704de3ab404080a304c23a6409982291d1a01741368e9d031e1a343848efd0196009425f4efd82163a3c2178ea108e6122c77e8ea28d47042c7478109005e348410092d10a1e3aaa34cc3c10c92443a28fc48b06f914760118029004a033c0fa80cd07663a9221dc51f1d2a10ec13682291d1a06442178ea1086a042c74780a301e614748c8808123991476017851c8877147c74a802f087604cc74c82610a3b1474280820088773a7421d842f1d4203cc1148e8d032210d4051919111223ab415a86110c72228221dc42f1d4203cc1148e8d08761a7437d86970a3e3a540c8843500ba028c34c9191247255fa34cc10b1d1e042469081331d32098472785010a39147e3518e99085e3a8428f8ead0a0a1a641148e8d032210d405180f30a3a4f748c84699885e3a841148e8d01e6097c74b86990875147e3518e9904523a340c8842f1d4210d405180f304ca147c8c8889182163a3c01888908d471a8c6e94d978a0a364410946a3826608a47468191085e3a8421a810b1d1e028c01882070426141475686a3112302040418e971d46)))) (q (q (ReplayFast.packedGroup 6 0x4cc33586750de21c7418240c581823a8402f82751ba600949b38e93007a082415786730da6238c100843f27a1030628d80c080bf3a64755805f018a3a54130851b059103160858ea51d32017c0338025025a03141d0839b1d5a3a8c132808b0199031674c819f018a3a5c129810b1d4a07d46e9805b03de04b40628e9703963a6c74c805f00ce067c755802501560b0413182ed019a1a6c14b808b1d5a16dc751853f0d9504b60628e970396094c6e98e9b02163a940fa8e9900be016c1cc83bd076e0efc7548ea31d5a04b487081911d1904b6040868b0d921a0a062cdd3025a3a6c1028e9302163a940fa8e9900be019c02d802523f204c406288ad077a0edc1df85b705e20bb474f8ea91d463ab47488e9d06c2020c12d818521c504b60858ea503ea3a6402f8067033e009474d829123f204b41cc83bd076e0efc7498ea91d463ab40e380832802096c8a98333236d0a4674d810b1d4a07d474c805f00ce067c7558dd300b6009474b808104a645b48a983c3052203341cc83bd0d163aa4199d0e127b63a32148ce970116201c751850d0a261584756853f101104b60858ea51d32017c0338dd3004a47e409888ad076e16dc74f8ea3007e0d845ea410b9d323aac88c805f9d56017c947805f1d42067c7558dd3004a3a940fa835b073a042c75191e9230a1c640968e97011247e48f98e9505220ccc2db85c707b63ab49a1825b0c7a22b41028e928523018c7468dd30522197c12c86588523060c0c78290825b26ec108810b1d463a846e98ea506b6017c7558025025a3a5440f83e723e615844308eac825b067c6e991e90de6462475581cb0d361a0c756410b9d4a017c085812d06660a5c1e1c26305810cce01288bd23f104b602f8025011647cc74a8ea1073a07d47558dd300b60ccc7568265019a0f0c74b84390c6e0b640968e9c8787084432a8e9a86670e746e981f500b6096c31e82051d263a6c17882ed1d223a740c281311d2e48e435b879e8263097c78c410b80be009404591f31d2a3a947508eab1ba6171c756825b0c7a0814749810b05161dd488e410b9d56171c7568ea50b9a348431a8dd304b618f41028e93018a3a5c32d8ea906b6067c755802508fe3a7c4149174818b097ca10405f9d42067c7558dd31a42032c02f86330262031434d91d3052e3ab475285b702163a5440f95970a320ccc75183b91d52196c74b8d950be90cce6e9835b03ea00948f491850e32216474f832b0836127475381bf06663a42085c3991ba6096c31e82051d2608ac74b865b0396042a062c1310732067c6e983c31d2a369c74880d9018a3a9432b8ead07820eec2178ea91d4646140418fad0cb336c474e46579ba6096c31e82051d263a6c115865585da0b02062cdd31b4e3a4406c83990196031405f805b002a009490483af22b63aa4751818701061bd48c2879b204d18f66e981f51b0910be6e981590776475475243c382620a2c1e183df1d490f0e0658dd31b560b3e21d8e908263067c0658eab24f60a547568dd30b9e3a942db955102623a5474d82f1085e3a42098cdd306b60e6412d8e9b05e20bb47488e9d030a197c75183b91d523dcc31c871b014b1cf42c5405f81963aac69080a51172032c7558dd31a9e17346f0822f04723a5c74982051d2a3a6c87382ed1d22017c74e410b8d963aa429f8658814b067c7508eab1ba634840858ea5014a49ec1dd8ea323d21bec33a82af007a49e474940a587323a846e9819f02163a940fa835b0caa1efc6908ead014a3a540988ea307723aa432d88cb1d2d04c61cc8ea1033e374c0858ea506b607d43df86551d5a029474a8eab1a420dac1e18fbd0d3d042e0cf83990196031405f8eab004a05642e79209075e3ab414a8ea91d46173c0858e95059e3a4c6898e970a7e1dfa085c30323a6374c35183450dee43d4370833102623a3431e810a82630cc409882ab04ba3a72167d401038e1ad48c4853b0d0648fc1178e96855f0d6c6d242918cae3a720cfc19f1d2a3aac167869b1d5a141475086df1d560b3c34d8ead033e3a542828ea10a020e4c75183a70106019c12d8dd300b600940fa82af04be47e414883bd04563aa47498205038e0ce40c393f11d210abe0fa8eab059e1a6c756819f1d2a1414750850107263a8c6e98e97055e08de1d383610602494c11b469b8b8e512a167c19f1d2a140475586dd0b8e173c1438ead1d4a096c2828ea103ea00946a58dd300b61a6c1c983bd1d463aa40418db11d3a18e40c982cf015d1b7e88c8ea48dbb140429a8eaa8d37019c066802d06a1067e2808eab033e3a942e78534833f140475593731d2e009436e8ead04c24f4434d8ea11ba6196c754819f0b9a1b7cacb95508dbf4dcc44c46dd84c24f4405f80650b8e49ec45995970aca16aa351ce9b086a371a34dc26105911a668a182008caf0bbc748412384a21bd2007c39d030604fc1ac84310246003cac54123827e0d64091451fa38a3aa2091c1830862048a28ec39d06a648c20f9cea11d2a093403081f50732363c75683bb07823a8c75480830eda131c345874b22a619ac0f944c78322028c746443f9d5a0f0475481c500c207d41cc81d71d2e3954198c19103263532164c0c11d550abe9738e9e81833ebc060405f9d360abc74c826104aa020421f91a501b2019401282a7085e3a34752805f11c2) (ReplayFast.packedGroup 6 0xabc0068e9e800f00140518e8d008602cc6e98015002204f4748933700be19ac0858e9f000e1af435b91530df6018c04080831d2e1f3c75140639ba6010c0518e8d027a3a4499b810b1d3e033c02d86f527b607bc75492a11d420d6c92082ae800f001402180a31d1a374c008813d1d224cdc02f866b02163a7c02a81f71ba6042c74f8043016602c400a81c5000e00d415783071d41017e0058dd301463a340028043019e016c8b28d650e9606248a78d628023001402180cf00223a6436880050086033c6e9807300c6000c02f40638086028c74681831d224cdc0c88ea9019e374c90d80791d3e1db49508ea080bf004474c800501463a3402180cf0172374c02d874b0dea45a478a866b0d6e001c03c81f90676564a008c005001635940518e8d008603ac748818301de3a9406780b91ba6016c3a591690cd600fc0088078800b002c0518e8d0086033c6e9805b040e3a6407780eb1d4a3a4409e81831aca1d2c335805f000a45ba02fc043019e02e46e9921b00ea004674f835b001b4b04750400b9d3a002c74a800d00fe3a3c0418ea301023a5c02180b91a423aac9b9850f0c2617d4246954c801b028c746818f0086033c05b8dd300b61d2c37a866b230a017c00680111d323a7c08582091d563a4c9f993671d42140428e405f8086033c6e9805b1d4a4cdc0778e9125723a62008c0a31d1a063c6e9805b0086033c3a5866b017202cc05880151a420f140068e9901e23a6c15480111d2636d48cc8ea08023074476e400d8086374c07582ce8017028c7468e9d031e010c06780b91ba6016c00686bb23ba081c7498e9901de3a94005874b0dea45bc33586b7000a004490d807503fa3a7c1ad850106963a82005c04301de3a940518e8d019e374c040800b1d2e04ac45690f51d3e19c490d400d81463a3474e818f0086033c05c8dd3027a3a4499b80eb1d32081c0ac8e9f25823a841ad812d000600348ab80c28087010c750806300be0ef42638ea880bf010c7508dd300be019474a820700c6028c746818f1d3a0624747808700ce064475490eb1d5a02ac75285b9049a04cc3e480ab1d4a010c7508dd300be019474a820702161b0a031c0ab1d4a018c02f80651d2a09346e98207026604c474f8159807e0d8408586870cd600348b281f68263010c750830700863a841a480ab1d4a018c0218ea11ba6017c0328e95040e04cc1df83b71d5a3a8c2dc80831ab9042e01f83611b4902ae0ac80431d42067c0558ea31d5a010c75083b1004a019c098810b26623a5c29f80651d2a072c02f824d1ba6081c780916c826302ac75180830262010c750819f8a023d02098c06300be019474a824d1ba6081c099917082173a741d88025032606147548e9124b648b48a284c48157010c6ac40639aa23ab40218ea11aa64d3a021c015004a018c055804280c704c40318ea51ba6017c09980651d2a0934103810b02b23ab481b83571d3e07ec35e86e7033e07bc8c18ea3075e227c1f1853d250107be00a80250252409a0cfc0651d2a018c752810b1ba6017c103824d03f61af4373813102660564756903706ae3a7c00a802523ba3a4c3238e91026a3a340c88ea9076648b488785b70c6e162a098c015004a010e09a804282171414060404380c63a9402180c182b23ab2021c0c10a02374c02f80651d2a3a340318ea5049a081c09980250fae0eac6cb80431a8210d474b8ea9076643a426293312289030602f80651d2a09346e9820702660304756850507560cd48b840c180c605647524063866e017c0328e95049a374c1038133004a362c0f9835b073a3ab481b85011d56030474b808904d603340318e8d02161eac096c05b0dea1a1c35b86a88217063c0968e9c8183019474a8dd300be081c126839d02660d6c81b8eab0a02362c756833703e600540608e9d04e2042c0968e8d2512021c747818d0a3d04b600a80251a4206240c881831d1e3aa4748923b0b8618d40b3848102c1042e0328e95039602041ce8dd300be0934103813300b60ce2060c0651d2a072c040839d1ba6017c12682070266016c19c8015004a063c813406580be04cc6e9805b00ca0924137826704da3ab474b8e9d0102030475283a10b7204b4750835b02163a4c0e88703026214042c585870c7214fc7548ea325e22ca43628e9e8263374c02f813300ca09241378ead04ce3a5c0608ea5025a3a8475583a101023a6c19e86250a6d04b60608ea500ca099c74b826f1d5a032c02f81331ba63aac3e0851b1d3e0e4c11b8ea2821700f410481c90d8e01da062c1d125e1030693a806580ca017c0998dd300b6009469080c11d4a45e4751808302163a8406283a30606082475581591d263a6c756936705460a9c15482510a02143c74e8e8d0bea063c37a918506820d741ab8ea71d3e18947b6410b81823a940328025076203340168eab0a364a52062c0c11d4a0194012836b018a3aa41d9868f019a3a5c0ac8ead0a7e43a40ac8eab0b96157440440c581823a9402f81591d5a0cc412881331ba6016c96286cd04a20a042db83de81833aac02f8dd3004a34840608ea1073a031428085150a32143c75682510b72042c09682091d263a6c38182a3054e162c2c38e9d1d1a14f431c85f5031e3aa432f8ea30772121c8f1412d8266374c15780090f061be4369827c821716e41ce8dd306b6)) (q (ReplayFast.packedGroup 6 0x1374a7444e789ce13a2689c2091c6132e60db949c98c3089c1634bf387ea433a1f1c2d929820f8a5f1c4b907e52f565ea8e7f2af2429a5eacd83271639ca5a4cfc50c4a3f22594d0c1269e429a58ec49d085515062a085ba950318440928a7785ca07ba538c3890125284e04393ce8f233ec476b87911e4127e603e80831d6925a624383b92a991cb6266872c91e70e6c1c483d923520242471d0cb0851238666d8cf919ea33c48c08cc6867b180419e48cb8bea0ff61fe83fb006922fe22a8a98917b0e842dc83dc917350fc065936291670b944e395350c9922b600883bb25c122ae02681ea912309d4ac44253a5c21e6c008421999b232842528cf68397072c129821890c3390c2dc8e7e9093550c74448438aca13cc110855a906b05047db4829844648823a3c0890e8d207e03f91f08e5b0e6c07080290e59205e06d805b04a20eac8b447cb86b61f2a27dc4dd03c613ea40ad10119b9202625184a117e115061c38540900f471415c47f787424da23f3c64d1e12193a3eec08104961bd2263c4511802112c4a8448d898e12323ebc6f923f619a23eac32313f205623e7c45112f22fbc2308c988f93054c40b47c189ba4ef23dfc2ed0a591ef630184a30c7d1eae1e785c08f3f006c6fd479b87760df23c4c20705511a7e09f8dd884db0a142ea40a3814609b434f478781a24e023c2ca13120d1dfe869935684b33bc4a218f3484ab096412a8ffa804b12841e580248eeb18042fe8c8e8edb323466a42f783020bda3afc3a92b19003e070800e8ebb1814a4c471b8102492a381c5630fa91af601786bc85bb031c16e46f987462122344c38728c917ae2f5868888ff03bc23f46eb873a43e236fc0d111551b76145887a8da300e47ab44098ac6102235dc6150d751b362b38f308d97126497c426182c60982363c5631f651b1607492be8d870ee49a646bd803a52d216ec2dd2a1904ee09d8e128d7717f479646b78976525a35ac307062210a2355cbe317f612945f945bf8ab2157c1df85be8a0f039428340b3891602ca354c05122691a8e0278309065d1a7e2f882b68d37064c31c939280cf019c696835d06b20d54731406780ce1a6c1b1835f1cd91a6e84183651cbd019e03390848d1f20d483246898bde096a343c119022e2d2a201c32308aa100a33ec337048d196e24f8e808cb3126c3ee46578ace4a6232ac5f1277e122488144e989ba13a437546478b2e41f21f4c3e900b102ae0cd80aa89af4dcc16041ff99764bac1e284d683bb07fc0ee46418aea1d74a24463d9046514a2e1c0530b6b054c19745618c1a189a295c45923ad147e1958f1080cf019c85144cb83aa480a263c4c719fe15f468144c78ade15d467d448d9a0234242b68d0688ff0ed48ac447b830e06143ce443f89ba51243af84ca84d7157c2ac826b0b6510ee886950117b225a42278c608873089c0ee406585760b4c0329452885f0ad415b826d0d310f9e7cb8f47027a38a21f1c2d905930b249df43c3873a0f6a1a5c4db0bb64e642ad433d889254ba19cc44900b10cde0f481eb0ace470a199d22724b10cc6320911320c10bde0a187bc85930bdc17a8f090c990aa615482c9150d0c1606b80391d8e47a2176d29706910b3e05b948e85932a04154831d14ed0aa65388a80852315bc9b642818b2241f213ec60f0c9d09c607b852a837f020c9d040bb816202ec0df42678d1216d4160426380964eea130c101032a058212dd297069909366468ce8846f14bca9b41fd83fa08dc70582051f2908de10482031c1107f67c38e07040e3e120fdc1a7228907e62b28223048907de1e785ba83eb1d3c36a93c709f107ce16c94cc83df164432641c7a8a62264169810526e60ae20cfc567051617620b4c59524cd056619184f682a700c4010811a82672d2459a83cf160504c604583b926a104b67a98f0702723932095d0bf0b724142091c4a3192d030664584a5197102ce0d09310815b25544ac845512c102ae87d84c4814717c415a4079aa82156a039ce831d0e18e472c40679a5a0d8473740658c1a018e41182b480bf0db445f847a808713743f3402586da538487e40238ac623cc2ac401587e22c72009c56527de09042b5906080231594111855e801b04040b4400b81be048a004c39f01ae0e2423a81530d561a9c384867d06de0024048400781c24a32002c007000a010c0058e9901e20944060400b801a3a54ad2804301de3a940068e950016028c7468dd3000e3a4409e8005015a02a4067825d1e363ab4039866b002650f2006ce9b01463a346e980071d2204f402180cf001a3a4c01e800504b23a741298e97001647bc6b0400d800a096474e824d1d320bb41298e9704b63ab411592850525002e0028dd300163a54126825b04b2094c1028e991d5a3a7474b8eab1d263a6c17685c704560a4a005c0071d22001402180b11ba600946c98e9d049e54c474c843b1d49001e002804301d63a641278e9d049a001a002c043000a002c91a933680170014008804301e2002c751800d1ab1002e0518e8d074e0e940054011800a00347508043016e00940778d4b1d4a3ab41cd92231d4500360518e8d00860e741d583a91d4a4cdc005cead00463aa2002c00b000a001e6c98e94800b001c74981c7000a455c0038e931ba600f400280a31d1a010c06780b900e604f474893370216) (q (ReplayFast.packedGroup 6 0x32262b78cec902b322440a4f1b804e124a25fd561097d030606084a328493c261f7938e9d431174784469b875a1a6a471c28b11c52716a369305093e3a822cec2eb0b3a4f9a36ac1251389186e30d878d0e421b54a2b82a09e33040ca8d48bf917e2ad278ac0c7016a0a5203cd37300f13c46a7680269e1b18444e38f0d1b2d027604e80f09e13261c22a896a9e034dcc9b38240902b205465b4efd816a53ba778d45302ba4e7a777c04f02f93b862fc85f49dbb17e41fa85f49dab0b8476a4ed785c60b0a76ac2e301993b1e31785d89d6b0c1c9ae4ead898a068424a4eab90460b0a293cf53027a3932276c5270a4a0ef42764ea9848222ac1214ea7a7e20dfa752d17708493a8e2fe84a322213a861b586ca9d3f069c0664e9ba7820f0483e4e1383a62262703c2d328b6514a031c063058537566ca82c29b2f2c341728d9590460ae26c7c3c11d29360e16588549adf12942248ee09a9f0b2c1a54be59826137c5eed21314f52bd60868fb88b7b16f486a93e10fcb16ec12780e30fc927d62b29298934707cc5b045a18d56128c2568be48a5b16842d180cc87d314b495d41f383e60fa46ca89a28f931f24a7649ed8ace195c16082c310764dcca2c82b88a63417c00c43e987d214c457949eb85b218449e0881b20f914c61f481f30a62195c4fb43e983e614c41f489f113710fa60f9853113d614c40f989a305b24bac32b81a913da0fa44f449eb940a195c4f549f18cae17e424e8d4e87d311241f449e58b2217424d1c9cd0a6207cc32b8acc83e707cc4fa8af513e207cc4f789ed05b244a42b589a313724bb44f994450e9e1de40fb89e497b33d2432649f183e62f644fb8af513720b645ee89f10c1e358c32689f30ad6137c4d18899215208445efc74d0ec24db25eec4dd0bfe484c4d14bd983e627ba5e5cdb108492f26319824695eb07cc4e6482b817203240dc41f38a6220ac0f98bc9283e12742fc863515ea2f2c08c829902f205545ebc61111752f2e24e842b02fa013c14c4bc995ea15a624e81b50ad2058c8814569884a17c445d41f390560b64298849d0bf218d423781f322524cf4459941f179209942b482951ade02d40ad95209793507c16c94c1047605e40aa8282916706dc0da81c30e8e360a3f3c611116508ee16c823b046a507c0b282c4839b07343f38f8f02823ca23f3c1cd1c0d1f5e23a87d685df0bbc3f3486b90d60e1c1c68dd4978f193ca5f864c905720ac598c2e516162004a904af59fc24e1a415c63716ae20bc4158b5d16be24ac5aa8b4d08c618743ca87490f2619943c6874f29ee07dc26c88190b82134412881ab035a453434681e3288a1b9ca4a858c94e7013c1974897848209140738296900f208c44b47bf8be61efa3e7c2d929822cc470945318f9e14c416c94c10ccf0aec74d45318f9e0b643338bdb17c214c48a28bdd284629ca298c66717ae2f844a2846d137a43443ca874917b22f7c3e78bc707be0f3c40c90bd093e14c49df46678f9e199c16c914505b2184444c93c1038e4dcc40348e385b2530417c942911c606d41f68e6d0c99238e16c94c105f250a40da8e6d1176542432885ef07661c0ca8c4667937a199a45dc2d9294a4efa0f6c65503da123a333c4711b2e199c45d8d8f179522ee2018bc91176250a333cbfd17ce252c4378667067121962368dce8f9f2d3c4328b5715ea27342fb88e3169a2d4c6c88b5b0f9e2b3274ec125136d1f3e2c882230f9e522a471c84d0ac6196200cc01911c51d1e00c87469427006450948cb8032232a1f1c01907c51aa600c86a88fcf00643f345bf803216fa74dc0191ea91a1e00c868685930064164433380320cca098c01902612d2e00c8b4a846f006411b4e998032447a0b4c01902d13a5e00c91789a6700646994e9580325372749c0192ab1227600c889c9d2300649e24e8f803248f23f0c0190fc10a0e00c82829d1b00648cd465d80321972736c01925e5397e00c8f089cb3006477742d780320b5a5d4c0191751384e00c952a85f7006417d4e0b80323d6a704c019266137ee00c91169bc300648fb4dd980324b0a6e9c01921d5373600c92149b8f00649044db580324472066c019019900d600c80349b6300648654da98b22088c6d44dab8b224b8411185ef24fe0b1c059864a9b531f3c3254af5969e2d544328b4d16ba2d5c9aa8af49b4f0c8c4a14da39aca4b821f4c4a107d1365e1ef832b18322f4c3f78d9718012f265f78d8f179121965a88b57137a2d345af886528ed14b6876852c962b2c5477441598bc2056257ac323262e1d0c3bc88192a1e07da201c3230806176c2ee8af509ed365e1e790909b2b3ffc15d82db20fa171c17a47cfa4fe1f3c2044d9386da4ca20f7c0190ac616442e8843324fa44142ac926f0bde07ba6c8c32306da46fca8793289b1f527ca284d8b960a252a6c2d09d211e11d47be4d8382b60b126b7d1290a9a0b123f7cbe10fde30226b2c019244d358e2cf814a905b0c8c5a747cf89e220b2263c4c70f9d10ce2b1843287fb00643db92fd043e0ff26b0c2ef1b513576075937e9ab354f409a4d5385fe0c9a6a8c81903ee127ca734d0f8406343a6a7c85f0249353624c931483fb07f47738149027e07341018dec9a97382c79581411f3d35061028f449a6b11cc1be409f813e01d2696c41f2a353486305862a89d3) (ReplayFast.packedGroup 6 0x330c9c68c7a8ff725fc4c7912512d5015e2fe8c71196e45044c340138ffa46843c6874f0032015c009809913821fec8d087930cca26948d0878d0e9e078ca2284ff03ea2414513831b021a118c1e78d4d1d46288204cc2230132428c4af801d1a9a51c498440578ffa46843c98665003227f4a488056934b26b4a6c89b0802746843c986650f1a1d3c4d281e32722525427f89cb0646280c500801313fd272e5078a11141a004e11180128ffb006436e86cd04360b4ca2992eb21f62cfa3fdc7a503c64e4450047a5a3421e2c86987930cca17f45458a890ffa1fec23e939d168e15bc3d249c18bfa26cca058a3882b31d3c0ac49bf83c655ba3e0cce118aa100c6414541a45e51ec75144598ade15021c7c31d1ef9015e5128a3129b228ba00cc019166e514c4e5814d20422c845964019953a11643e0801915fa514c810814d137d00663e08019149a40844f8890b14962954231838e80331f048d0878d0e9e078c0fa84ff021a0c6c7dc85f1093a4a6c169889928a604946ea822703e200648d6827500ae059417c47c18f82267a4dfcafb12522be23e0c1e323421e343a781f509fe043418d89bf1a9a00544e043678f820d9a22cca9d23421e3422c8a44953b2cf457f91a10f2a1d245768b2f08be4b4c2528b18871f0f3c751436788be4b4c1e5831f267e128c252838f26ca0d9a523ca9d1572100c5474a45a3421e34527874f148a291c0acc32302b12b9619184fe88b31d3c573910d15ca11649db4ae795ce078c81f84fea21b0c8c0f184fea20b117c969510182b64f8c24f941c9f4711647d150f985ca018a87bd0850e8d29de3088a7691e7035c47950c785ca4f9ca468bd8979f31045e78c55218e30ea878c7c51c5a387a158c89928a64dcc158489d9d36514c0aa889c8563516415850eb8c222f62874d4cf119d438e262955b07821752870c2d305e9434630882c8a1972acc1e78a88a18f0f5475150bd86da2a4285bc2d905f243ec9a58dd8a15b0f2c50150a38132013c0fc509f8976033284cd37329e1423e5ea81f28b8f328c6638cf121fa313a078c5c701e1421605a94b69cdb453c0e5d18b039538f61da83b30ca138b63e28e2d040638f2078c5c501e239b21f4c4eb07d136a66278cc706da33c25efcbdf2721102611184091b5135463a187791aa13e3e2b38f8ea10731cc1e78c20934f299c52e8a650806297a4d2c9af135a269c20189a498ff51e463f4ee381de0f823f7d0830fdd27ee1ea83cd13f50ad630882b5238a193a6f3cee3285d369e19192fa881317bc204498998fe115c66d495f8132012c0fc494392be250a157c03d055d25c673a81f292c72624161450989ba14224a7c96312e2100c4c641a383460b0a12cc259129e379a689d34f1e8217424a2c6cb12e513c64a28da712950fee2798d6509e20224689437b82b6126c1fd837b09291d663ac84f8863317c42f783188a9702dc05c85b289e316ac6b285530a9602f42785083a10631fc18e8321189d420e18f8321184940068639000a0ef46c466444f189e2344c87885b2991315b46444c8da98a12423b6d0c5049b3234126876d094232d2835c4a1186940fe18f832115ed3ba610290229cf311d473c425984b2050c09e8ee89ceb39d4ab2435fa07e41ac1b1835f1cfd41ae73483652129418683083cb07aa2a2a830cab5079a2a12232c465123a117c48a446588ca118455b503fa13242f41b08e84a00330645e983cf18013efe24e832a929f510c6fe4943929e250c1e789489313208c158495f92be26241e689589f7b3efc7144c0f92f2260c256899c898f3ef42634b4b981e2d2a4afc3cb07aa257a7dec4511f793f2680781411e8d3efe804835b2019344e2ad855d0116359244acd13112a388c1038fc89a2740046898fbea06f388c7f5835b1fc9409e1958066a03b0cac3474fe19f9e0d6c7e84e2f9fc238bc1ac8e2c9fc30d741b2901c980738c480f835b204526064b6898f1302545c4ae45178a2e0bb2355c0b7018e06ea115c22b29c916862d086ab1012300a608d26b2721303e6088c0e9cc338d4735853f1cc139d68568e749f8b21847454777a60a1ddc7c34faf9946331c2568cf88d1f1a3c7d794411c993ef67de8461088e25e27dec98b089e3262729ce5320ee0d6c8354fb7a4b64d3ca454c0f981e306a7d9c3cb18b13ebe95783531c8d3eb613285ae981b3f44726820520192d2e6068c168f872d2c96845c18bc2102a18bc49b02b60c5a0acc1590f8513461e781f709b220642e084d104a2061c8ae4f9f81120214122482d863e20b27cac56f1b253e3e9388de125ae03327c3c56f274d3e161fa953f07e53d6635e8f589efb01c4a9c47a58f4a16ea7b6c1ad22990b3e1678dd89ecf36c410f93e89eb70c4421143fda74a0ff2201c455080522f607188bc8c83180c3204df181a237c278cc4191e313d5e24d93128d7b00c435e4c0b83e6302a4fcc07f13f13d560b8841d023d206e15f881a9e9b016c8b441bf80c206fa3fbc2510fed0c161c4830484e3051c1384f4581be498a003c187000d00260c680088133159404c444d889a427a59fc1951bb117768be85dd167d1efe2f887be9e6b0c7c6104f31a122410c2dc909a9e5b0c84a57427d85d252a413e4f2b85b22f62794d12b263648a49bb4ced88c6245a472c56f0eb9235647292df11a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ea4afc5ad018e253a4acd3d906f9253e075829691db02dc93a48eb86b238fa470ce2d1f8d237e7768e1102723cba46cc6b5069911fe23f8e8e91670ed42d9489d8c220b6c159488b893632323b6c5f10ed922266d488e08f9f1f3c67c486f9bb2091a40dd3732a920b023c8c7911ec92046251913122551ff63fe931a901f06542d647fda25e44aa3e7ccf519b651cc6278ca319d60f3c25291148b7f0edc2df47cd895a017a3e5d36b23650ac615886131c0d1f260f18a528f83078c52a47ad88c2114c49747a583c6242a35ac1530d690ad601782b48eff15f422688df17bd1df63be93568eeb356488d8134898f12f412683df0b6a131c23790ba8ee3208c646476d8be64b3a386c3f502211bfe1e68fca8bbf0f7c19584670bbd1b3e2cf90c68d370f2c3e6465b98ba0c8c64345df8fde26f42da90908bb7126427845b5a002339c7d98c188b3f0b94976458d897a1db22a3cd2b1fd913c61fa8c8c89df184487c44e3843e0b02270c157058d136616c8b0b08f24efc6c7864c803300646e044d180665012259c1e90025118e2b5814a88b3088c6a7444d910e1dfc3a640998026276400989cf0026274c4e68013136e0c7c2268fa313ba02644e844398646102a1f1c4eb25a10f4e4ad896b063a252a1e4cf2d09e10e3e75285b508450d9e2798438867b12647c24265840e09920eec4ef03b90c961e088b285bf0ee43e442c984ba1a6a147c0e11ea10a264f59452850f18446cb4265873a1f2a088d5332a3d00661ab8db88027004c143801902220994144889c84cb41f42cf8f0c8223004c83e828704ca3a6c08880190c2a14cc7d6828f0aca0b2474881b51bb2022412242c98aca4a6483e826505b63a6c9e086cf1d2a06840d2846b137a3da47c18fb501fa46ac742428f80260a1c08882db0c224dd416482db0c22514c84c8d94850f004c16d8019278241f417c9429036a07de3a389c68223004c00c8e9b20fa1f3c9e0405783de10cc2c88563050e0a3c2e88e9705be487c6e691028033004c00c8057021f3a6c9e0907d0c220b6ca48955d1132514ca54821b103a0a0c85b8f49048e18bc056c0a71ba9015e00980190dba1b3416c821b25d64d2c6ec859b1c7a32ea00cc0131386005c9e0907d0c22185444c94530422206c77585f9023e15ac5ef8d771a7614cc2cf91a2802f191c9e0861128a60f8ca5481c721323bc40b040138026006402b80ad064a005c5478c4718ae078c19e8c34802f27c400b8811101e2ae45638acb021e118c48f410f879e187482d87930f2a19943a484d103ee206426c85730ae2061c7b6401793e2078c00b84df27221eb486d87550eae10f42ef86010e261b6c150810d163a4c6418d877519661dc464d401793e2078ca4a8ce51a0a23ac47683cf227a513c4cc861d0f5a416c08781110f26176c27084e304ee1994888801703ee1b9c2c643259586314466e8cf311b623644f88cf7079e2654231861d20b61e343c9879504ee09e438686650e9207dc1e988190ae233241b6951d25b613640c3804523c902b602b8019002602b452381e3064a311c6138c5708aa4362192c1e3064a137c9c887ad0e9a1d8481088990422151c4a78463197d0c966728403190902b60098cdd1902115430e878d0e4226544378ca480af006400989b5146a078c5168a3d09be1eb42318908803300643fd801300ae006404c8a07142a100c5164057802600643fd8a348027015c00991a10f1a1d3c00c87fb015a0c941b387a503c64e4427f81f518820c6c086944f1a9a2f3a1b3d1a10f2619943c687630e9e17f41b384df19824cfc909845914f50d9e8d087950e921e4c37f878d0e1a1d3c1c783c906ce0f3c1e9944f1d462fda1e9d3871d02127ca678819087a233a1e4d1a10f1a1d3c55981e309fe0c7c5ff438fa3421e543a487930dfe1e34386874f19c20d9c6094325a3421e2c8698325187e3134625856f28da48bc24f8e8118710c968d087950e921e4c3328325071e53647c38bfc871f46843ca874919b208648828c06864b33bc66b898f079e118c75188190cb6330a056c0570032004c3fd91a10f1a1d3c1e480ad23421e4c332878d0e9e17f40ac838f07a646843c6874f02b20e3c3c590d30f2619942fe8a9712da1f0444588892106078c90984630f5612a40fb911109fe07d427084e304a209e42558325021e45821e9c4df29b22c1a1e4c7fb23421e2c869878d0e4217f475083c9189a256c6258c1f28da4504582849f2a7630e21e4cea123421e543a4878b21a61e4c332878d0ec61c842fe89590ffa257c23e856f273a5364a3692f70b76093c45b898703260f241e99141219a12ca4afcea119b2086489284d312be33123feccef19ae263c26c87fd12bf06a44aec49b1eb125666388c7d29b231ea3fdc56503f24fec042809725da0b5c2a0c8ad1aca055c98440ad8f4a078c9c881f512ba044c610405780ae006436e82110026159c14591a10f16434c3c6874f0bfa185488089f111261fec4ac895f0a82118c056495f987651145414959a3421e2c869878d0ec617f40ac895909be4b2c90990bc92b331b44b684630a811fee3a7838f02b225648a08c36871f31cca228a9280af004c00c8567051646843c590d3220227c44498ea100ae150461c91a10f16434c2a08aa718d61e4c37f85fd0ff60e3c8a08bf48ffb) (ReplayFast.packedGroup 6 0x4aec1b590c9154e126ca7f80591581197655f8ab11542129440c8a868b1b112c48b458981b2457a2c3d02703e5155e811904b040e39ea2a6c51504de4d9a274c69f1129131e25291eb0eb910fe1d98e9e87c73d7c3128f5c876f17fc27494868733007c71942b1810249da140ce2f180509ae2bf8370849b11cc25e41c7826e04920b4cc5318b2512462e4137a92207a400980ab04d62264112945305a6158c0b48555073255746da815d050222040e3949103d216dc11380650eee04dc158824d1fed04de6b68fcd0c6a1214a2c82f11f163f641be8153026e303a1ccc5d50cba0be2158c53d056209741d693df0c725552158c25d0a7a35d431a848528b23d0c0c782cd0dca1b9c15883ab21be3f9a158c25d0b0e0f8c280839284d7071c44c81690aaa155ca4880ab03d20a042db822705a6019429e83990e060edc1dc837900260ac43bb82f1049a3fdc21f8fd8838f22640b485550aae524405581e90ac616dc11282272aba514c16980650a7a05540e383990e060edc1dc83af00261ddc135854d087e3fdc7f884c71f2515367c58fd91fae131e2668b34887f09741f1876f0dc20b349ef81851f210f8e12e85890b0e18e42808fe7103614147e0426ba6c2059c6b58634838f3a640db80cc82d302acaae945305a609ac0aa81c70b2605a46da9428838f226411380ab0d8e206c16984c70ac615642f781e0815702aca4884b281570f8ca488065015614cc0f487771aed02ae0e3863505a60f8c44c82271036131c0f086110be2514c0e3949100ca15342a7876b0b1a10fc24780ab296613122c6c065204210fe0f485330f9e12f4126858d20523fd45a087c114b2141421f44c785a6258a1f1d4910966400c03283e3098d1dde52b8b3a87c74084135d49104d5071ea4881c7204209ae03281e783d202644e441c7838e5244319929900ca07a400985de838f0b4ca2994910ed618c4319828902c2433c01883e3038e17bc0f394b106fa09aa0f3c2d328a652443b581610c62433c1f18899044e206c0f380650a661ea44cf476b9e2a500a22cc4810979113622c844d183116f68d0878d0ec61cc4251836d1df24ec498182cb0bc20534a9382c48a530fc4256876a88b301945ae444d889a301c0f98c1b15e215942fe86190f16434c5ee845925d911360f98c1b0bfa2f9460343338afa113213cc1df002506fe0df8be683c342646ea41bf837e07cc5f88be903c22fac53a81e30efd07865a8949115d101362b1822305161b744148ea920ce134402681d5220e0ccc4569406837f2ba40df85f716a227a40f08beb09d615943fd941309a2094a0f0cb5117ce29d413c856b03c106fe29481bf17d914a60f98bf117ce09e42b5858f17d614a45f785fd21aa1864165878d0ec623749b6452996a214bc7ff427984f2052c574452389d61b1c876943684f329d45f5827917ce07cc26f81e317e24ed45f7852f17ce2fac26f81e303e62fc49da8bef1ffe2d4213ccbed17d62d4483e8bf10ade2f9c0f0c1e313762f7a0dfc1f317e22fbc2db853b23421e4c33281bf0ad615d42b78be917d613ac309852321da4aec2b28ae8837f215c42985bc82f740dc710836506b2387a05dc1bd0a5206fc29783f907ea127405d842b104a18949f8950703861a3c0f985a11ca23b2483a8f0b1f4e417205dc5290a5e02ec0bd89a51aba37ec160417b837e0fdc0bd832e837f0fdc9f8834882f714a42088055006e0c6c24e852f07ee0fd42f983eb135a094c11f878102f6084415f814d1046230c28a9129131e08fc10889fd14722e1c5d881e1037e2b0c5538777157907866028c0b0f9a2fd20dfc0711c7201c422791271c82388c6f28e771cde03d4094827903c206fa51ccbcd18a230ac5438c4b189a01c42b7844f1d0d27f611f821113fa28e45e88a8b186201c40f18a3c94732dbca34856f16e927f64fe8b9927861d343b08b9b05222e7a4fec9fd03c629bc5348f9514d527f627f92fb0e9a2c5c5e0498f931e27f40f1893b12664bec49649fd9226243c4fe8918931f252c4ca898f12b625fc4c8877786da1dda4d6c52f07be28445669037147226b44854a39924228e45694a3d889e388a51cc44f18c514a62f886270be206f424e93f101760fdc2f985f9082214a41768523247e09bc2f893f10bf20bb40de849d0c5205ec0ca8a1313e23a345ea81f32ad61534a7840bba97602ea516c60d0579289e13780a71c9d2856030808307461bd21e1c6810e3a19ec8c2851d078614042db853284fb09f4ab44a1195de2b6209bcef5026e3cfa501c6571405283e0f18a689407280c506c1e900263a723e1d55d0f85281e3438fb8940717e424e885e902b392c72884751c011f163e28815194927fe1af92951ce927f626f90d727361cca3bdc31f274e1dec27f49eb93822c8c44d49d1a4864bc24e5c38d21ca14724e1c513269d27061cd838723290f0e1a983c2936b1a4c3788435075256146ef48e1807e01d4a1680d91f311f1640a90768d3f238434f87c5040638b42188dec8f8b387c2188dea8d3f1f1410482071e71051606389b4827737e4693869f027605146f4469f9a4e1a7c6ed48e191c210c479d8d411bdd26d605a829683fb07f444a423984720a4a4d8cfdb207a082472d49ad889e2b4a4d2c0cb23d926662e48e8e92db4fc48ed496b912a2682407c17d101e)) (q (ReplayFast.packedGroup 6 0x2dc05c83ab201a13347cb8dd91d7e38a401c805b01d63ff41cf83ad019e024c33d8681230a19bc38e89fd0da20f6c2db82770d66129c1a180a98a0214d2003c3ab201a13347cb80b5016e02e46ec8ebf1c520e7c1d68303071229c433d8677230a1ba433484a106dd00068088001201202a475f82671f2e001c479900a800f38a400383ab201a0e7c1d680cf04d60f6438b8679012509ae0758ffd00fa01841d5900d073e033c05c80b5071a09ac8038ffb0612092c1bf853d051e4624364868527b606347a38dc51edd0a3e184915524a23eea133c2671c5109ae1c68f330612401a133c0cf00721ffc097c1a9075a02d4157400780c20eac806839f075a033c80a812f1ffa03ac7cb8e29000e402c181838907b21cb438c871704ce1c141354007a02a04bc7fe8e2901d63e5c03083ad0756403405a8007051e3dcc38c82af8cde214a147c12f1ffa03ac7cb81871c520eac806839f075a033c05c85770af6272c80382670e7212d423993ea84cf0eb405a91850cde1d7c36f87cb1e8d001e7cb807d075640341d680b5000e19ac42b412f80fa01841d5900d073e0eb40678251117a1c543a5881f03221d12054c0012012018480883ad0756403407380e51ffa3e5c054900b010604bc80a82510b720a3a097d00b060603947cb80e71ffa38a403083ab201a40441d6856b04ce04bc8034267873e00fc4e08387253a1c6438b872d04121bbc382824b06522f7c344412fa016020c0728f97030e039c7fe8e2900c20eac80683ad025e3fec125865f051e14042db81f30a9504be027900b01ca3e5c0738ffd1c520eac806812f237638a471b82af1f7504be181808300c20eac806839f075a033c05c80b5016e35fc33586750de23d1438e91e9067e40141ee8501086a16dc2a585af1e8e19142a98d58815303947cb818701ce3ff403083ab201a0e7c1d680cf1afe02a41ee88bd0b6e404c80a82fd1ff61f741339185025d0bf679990390a224f62133c2ff0d46401a097c3ad075640340738ffd117a40541cf80cf0aa20f742db80e51f2e061c71480b91afe1e0c28090390a963fec31b871b0e7612d4239954d0c2217d2054c0e51f2e38a403083ab201a0e7c1d680cf0e321c548c289e901ce3ff471483ab201a02e46bf824f04a2092c80290151ff615541bf82fd27b21e0c322850104cd00068088001025e402c18780a91d7e039c35c40a9a02200040548e288d731c247fe40a9825e402c05483ad019e1f347fe80eb1f2e1ae477d814323261b7a3e6c30f0e13094412590151e663fea35cc3ab201a0e7c1d680cf01721ae433a871d13911ae61d680b5146e1b7a097c3ab201a0e7c1d680b5025e1c6438b866f0e0a19e43848ffd01ce03ac75f8f971c520e2435c87cd0dbd28de5a283e68e130eac806824f049640147fd8709146e401a384c89b08ea1c2251bc0b9258127f6a5386d0825f0eb41d5900d019e0f641c483871d7e401c0738ffd04a227f2000c3ab201a40441d680011d7e039c0728e291ffa28dc45e812f202a404c80582131382401a51bce2900b63e5c1d5900d073e0eb4067871513d327a440f8a3707cd27a602d87190e2a19bc003800300e904be1d683ab201a22f480a812f202500061d5900d20220e7c1d680cf017201f40008f4700ba06443a5871513930f641c689c880030eac8069011073e033c05c80b7016200047cb92111c523ff402d89e9103e28de4118f6e93fb4054109901293d300e41d683ab201a033c335871500ee0f6445e94a7071a4054109900691e738a401c83ab201a0eb4479400180fa0eac8069011073e0eb44f48007000243b4479900a93d30eb41d5900d019e1c541ec83890f8343b480543ad875a02e43e089c9a582401a3e0c3ab201a1e1e1b08e28875b0eac7de43158aaa0c5428593ec875703bc0748ffd1d7e38a41d59015075a1f043c394a70b8a0f7a4ddc9c3202526b61b1835d200e404c1099008933f4a84804498fa4523dba384c2bf1edd0eb671480ed1f2e02d43e743ab9c5203a475f803901da3e5c06783ab075a404438493af0f8201d44b1c3e70286312477d4709875a40441d5900701de3ff40748ebf017202d41a491e721da0bf4239900b074e0e2c1b787090d024aca1d6c0ed1f2e061c0748ebf1c520eb40778ffd04a20eac803805b238e19bc05a8857275e43b4958900a90af38a47cb88538dbe1f3e1f387cb82861f2a3e0c66d0cf238a40748df11d7d1dbe15f8ffa875703bc7fe82511c52016c0748ebf007201f40768f97019e4a2c80483ab0ede403c1ae872b0cd61dac3a5476fa51640241d580ef1ffa0944714805b01d23afc03e80ed1f2e033c3b786850cf21f023e6c3e70f972d1477d47c1a1fe1e068f08efa8edf03b47cb876b8302060c3a2cf6f10463d1a3a0c6ad01b64932381cd470c691b9e0ad93088dcb189482346cd834a556a1bec03120be35341be46c3a0661b0c2ae42b385662ee232ec21b0485170627e87270b8117a66ec86cc856704dc16982b30bd2514c32e8cff146e1b8609292eb0d3f059c722465d856632ac66f86111a0204dc67d9453029a23943d08a370e6240848d98ccc856722645a0821f04360b4c32e82010565197616981e08b1b112c3e54059935e2ac4550858d157e2ac4550865d0e861d143a087310f1e434c472875d29f22af42b58abb0aca) (q (ReplayFast.packedGroup 6 0x132492a9010823b38a4004900d0136403c07e9009200e233c08e800702a250b2097c3651c5103f604d900f001240341ac80fd037d047626784c91f2e40441de81c281fb10b4218901118923d1a04dc009201a001c07e809b128503f6004900d083e401c3c38401000e38a401f942d0cda1bb46a9832720120c043e0409b883e401c0038001071a3afc8e5804b013638a4a1c8361125501761b0803f285a0e1c1808f4b0cd900260008009200e008c92383e12a8a0ed480886cb00ba4ebc2d0948b08dd01768089009201e0d5421681be8073001c25e89732021008e00093e48013108402e4007801240341ef80231d7e38a401c80d1001240340038f970b6e404c1f285cf202a3ff4128808f04fe19fa049c11f0236040c2114023800e3e5c01181730012403402ecd7f008b0f7c92290128047001c7cb8001037638a40038f97032e01147a340098012001c7cb80010376008c80480071f2e065c7a3819b202210d41e28fbd037d011609c80448013008c00483c5000e3e5c000816f02e63bec7148fbd02723d1c0cb81c100ba40440b9805d032e04d444e94850b4101760cb91c5020e22743b884bc804700240038f97004601168e58efa804738a40069007000e3e5c09c8f47032e208c7b78d7f0eda0d84876925f037e402c1de9011092e07cc23a8bfb094a27aa006cd7f00890026006900700120324960800d200e024c7148fc91e8e04e477d841f000e3e5c00481951ede066c8088ebf078a40247de84350046402c184832c80470e243eb40098046001c7cb85ad0046001c7cb80931e8e35fc000800d200e38a409c8efb1ac240140c7805d1d7e035c0dd816311523dbc07e811d20220e7c004916320163fec2a7822f0249047606b807d00024a84804839d22c63fec12f874702624054805825d0cc64cd2049c023000e3e5cab88efb1c52051c807846f231a540a011c00d200e0f146bf80231f7a01168098307069a1db487940239d7e38a401c8ffd00463eec71b9219236a3692011c00d200e008c805830924a1008e75f800d200e38a401c8ffd01ae0e241cd9335008a008c33d85b70b7240ec8c29015042614d4804850123d1024607f8d2c808b035cacd8090804700e46d2866d0cf2035c048400d8f0e3afc0038f97004600346b094c0801b001c7cb800d1c52016c1c680d700fa35fc6b09005008a4a7c34086790e3a0f6c2db895f012647d40bf81970d0a3d1c7e48255027208bc77d8f550c69024e0038f97253e19dc802800d1afe06d4141809304aa097411790150c6a22a472f83bb02ce3bec808900b086e3dba049d00501ae01f43a5818f03163d1c7b7810529a101160038f971ac200341c680d700024a7c340871d07b616dc14a825f0581008e7148ebf008a1bbc7148ebf004601161c6867b0125008e7fe8e2900b60e34022807d000e3e5c8c2866f0da227f471b820900463bec028812f023a4024ab8805b1e8e06cc3fb89c3202906ce09481be823b3bec0038f9705fe0e741a08d530dd60ca4303840109ba0474ab8884502c63d1c3ad8f6f03121fdc284412f9df6016c01880f301fe04047a38f6f03121fdc80a8f4f20120bfc1ce83410dd60ca430384e70eb21422011c0071f2e04e47a390671049003e4128f46801b0e841cf90151cbe4042003ce2903520f9c00381a303521f3a003c1a910460f9a001d1b5253d000613390070046403c714812f1d7e03947cb81490756403426780e71ffa016c00083ad019e02d40588d7f000e40241ce81b3202a09442dc88bd001e110c38a8f47000600ec01e8f450e963bec7dd9005030203fc1568f6f06161aa4244800c83670eac806800720120e740978ebf0046403c71480e51f2e039c7fe8001075a06cc395800304d60abc802426b8292016c0c28f450e8106ce1d5900d025e3afc011900f1c5203947cb8149099e000406786710d620abc0d9900484cf008c8078e29025e3afc0728f9702920eac80684cf00020eb413388e102a319d438e89c10f8104be71483ad0f3238a4011900f1f92051c77d80b5168903ae4dd90148047008c00083ad017203ac7cb81f3221d03ae75f8e29007204bc33d86a507564034842847301d60e24805848b1ede06040a840eb819e0242011c00700020eb406780e51c5203ac1339007004601d401d878080470004003900901ca03ac13390070cd60a3c02780e51f2e039c7fe83ab201a0e7403083ad017202d4058844d04d64014157901505f6008c351900a80471bc41b588af00461404a7d89a2855f192477e428f8de2000400380e501d6099c8038f9701ce3ff471483ab201a40241ce8061075a35fc2db85b9202a404c13590052476140428591e908224c8c805426b85963d14179882e84cf03947cb80e71ffa38a41d5900d20120e7403083ad019e02e405b803f20263e6c03a85010cd619d433786e90e3a099c2db85b9202a48ec2d790050a7a061491c86891ff615548054267875640340728f9701ce3ff41ce8061075a033c6bf8859201602cc7b7807f03023d1400587dd200a405418a8ffa81d73e5c4b18e28800f000405c8d7f2026145c92d4001817235fc00080072012404c4e1834f0f7e43ca003c0b5016e02e41d5900d202213347cb8dd91d7e38a401c80eb1ffa0eb4003900b04ce0f3c1c6826b200e4054184825110ce494471b4267816a) (ReplayFast.packedGroup 6 0x35fc36281730089008e007900b00163e5c1c483871d7e401c02785071ede008c06e8e2880470f140048efb000e38a47de803b00ea026c335400b8016016c714400b8016008c80684cd01c2003c80583a5030e020c003915f007e401c04780a11d6a405412880471ff902860118fbd0cde008c80680e100123bec00394151c51023e011800b201a13340708187000e37ca023c02301ae3afc01f9007009e095c0c6403f8046002c80684cd001e402c003818a8047008c0209009275e00fc0048efb0046401c023800b030e003c80580070312285433780751c5101060009246807f38a40118d7f007e4ebc80983b10a2e0d3a01fc023200e002c000803f248e402201fc00700123bec02380a100ea19ac124800f20160e947cd89b50a023d1c01f8ffd008217240f988b2808340542bb90130052113201fc001049e092c12890051ff64054044922a8053173c2e280fc8047002c0c380091df6001c0118f4700524ab434b86af007e02840d7403f8016008c7a3802900123bec07a800f20160e940c38083000e06248b94029886a03ea011cd7f00523dbc809802308e651641ef8fbf2489008e0118e29202600a47b780d900b6003c805800b074a061c041800725164024020833b007e162434584a50e7a0f7c2db85c50b164052020c0291ede00fc007900b060638a480980d900b6002c1d2818701062854342868d230a1c1439f834506e612dc2be80f707bd00fe0ce80870002092406683b5202a097412b876f200900a671480d900123bec007900b0016061c00384750bf61a8435681ae8047008c7b78087007e0674714800f2016002c1d2818700123bec003800100b600ec06c80750cd619c437886e900521ac412481b1019a0ed41d8901520120c0c33488af094215fc1b9403f8016002477d80071e8e38a401d80d900ea19ac4da80fa8047002c007900b00123bec23a82f71c51002e007900b00160e8c80483a701d5002e005900f007e405401189ad1c51008e01f9015004640140c2800b201e4044007900b0106002477d80011c5200ec06c872b011e19b4338824f04aa19e43588ffd0e8e01040a781a11d7e133c7b7822d201a09c490b90068083002487f8efa807f008c80281850016403c007900b0106002477d825d020a3afc02080d3007e38a4047c05b011d00fe01f90070016403c8088e2906ba267a082c03f200e002c80781051c52013c1ae922520110416011900504ba0614005900f001e402c04180091df638a402d803b01b2023e8a4872a807f008c802825d030a002c807800f2016020c714805b06c603648a4803e8047002c8079011001e402c0048efb0002008c1d9808f200e011c20283011c520d8c01f866d0dda0c9c1c58ebf010a3b52047ce290046002c807808f06ba03ee9459008811f03640048efb00764044011800b201e1cac336867901f6023c75f40fb8cd6465c0d38001076638247fd800f010a374c21f93ad0492085a011c00b201e4044007900b00123bec0038001201a035c2678ebf010a374c80a8e29007604bc1b2872b0886401c33585b9009e465c7fe935925063fec7dd81c90d05002e808802300163ef480880f980025512005d0110002551400380091df64044714803b01b201d433586a10cde0474011900901ae3afc02780f91e8e060c00581a1131d03e6808811d01ae3afc0278085037e008c804800f20160e8c181800700123bec714803b01b201d433586f10682181c3378061087a020c0008d7f034a002c0c081851ede40140828dd3055a40541858503006a071432980f901f6179c093400b810a003c80583a300c2020c000874b0492002c0668ffd07824054158818da6b23fea0c4c0d91c5104760009545001e402c011900907460c0c803811d0e2e06241a08061010640340708859031a1dac342418d8b6e14041248577202a0f040f985b2831704bc71441898de60476007900b000202ccaa2900c81671c1444d847303e612f2011d25b0002008c80680b308dd045675684bc8167001c30586290a5e250a011c3bd07c1003e7148023201a099c8038115001e3e5c0048efb000e50b433586a10166263a08ac00f1f2e008c80680e1000e40440c384cd0362001c133811d200d003e0e1900d001e0452079c4730709003e0038267200e38a4a16866f01ba016c1098ebf0002003c7a38825045e065c00e8f6f00fe03cc0c6818b202240141dc813105d6443a079c39d0116000437a8249019a0eec80a82b104a23fec9ac8ffc801f0e74007800704ce401c714942d0cd61a4c33780dd00b600046ef9011016604c47b7824900fe062437a400f80123bec07980f5001d084e133821284d7377c21a869d0df649a2133c6a31d7e008c06b422f820a209207bc5c52029035e0048efb01ee035a08ad0ed2011035e117900d01ae002477d8041000e38a4133900b266a19ec348811508020caa133ce29000e43b47de8798845f403400390071f4e38a207bc0f501ee1d12109ce29000e401c7d3900d03870ebc8ed41b38002491caa2957482a311cc260414f800e06940cd8f47118a3e5a097d42d23b2270201fc03f0e550476357866f285a38a207ed01504a23ff204dc6a1029d002e000800b049e40546e9900480130024234900f087600260038009201a026c807812f129203f4804811d060e0024806809b201e)))) (q (q (ReplayFast.packedGroup 6 0xfdc12942d78dce55dc5b342819a8a34fc2dc8d48817b022404580bd017e49b2101cde711bd00ae00d802a82f705ec1408203040a225447590f08443470c12340df8066037a015c02b05d5037e2b284f301bd07562b281eb03aa037e11082d6806b4adc01a40d981b2037c72142f38ea207aa175c63303d63e7a16bc55b0f36157a16ac2051fbd0b3e0e888aa856b078c40642b19cfa4094103904c855f111c22581c8855b2074752946708490a5616b82c285234cac0f4428f869a4b9c9fc428383c6285a13fc1e306460a8436b86d90ea6170213ec1e30e5109e60f18b1884e31dcc973835e84d70a9409d4267a0ce4cca02cc0591585095e35a834884ab1844aae84ef09b20af2128c611161a0b944e3947f034243dc326424f8a264954a45422f9c2e20d479b421789d2274a07bce370c4a1ea205bc2d91e56507c32680b7064a06ea06dc63311fd035672e80e301aa375a06bc0f702ca20aa069c8030e9e035c9c881df0026200c06b874f042e137c27b91a1045e034c19180db12ad034e10b91a10f16434c0698637049e126c0ad880105960b8c278919d12c9093e5018966845f085c8d0878f01a655dc2a4836d1406255210bc0d71006084e3a7939103be026206bc53d01ae049447d80d781a6159c29e895b120224dc2de89f112fe504c24d86bd02b64f8c2f69515008232e4098933881a746843c98665042653644ad821323421e4c332878b21a615bca3685bb0992034c06b42138bfa264426f92130165035e49b87b901ad024e049842a83bb0c7c37f41cf809a4c9a0e4c1c9129a04dc49541c9925601944a881f30306254c26f93b50367078c059c917121a23e448581890166247423281370c3a246444c878d0bba08443b1891126da27c42b5907d123502ce48a890f0366246405989f10ace238c4268911123e528448940b38166245a0d9c9170bee243c3da856529fe1feca099299009a134448989110156094ca508453277217bc6a8891e816702ac26f87f50ad602cc48d418d894a42ba055c9b30156202c3088a5509b229aa055cacb03922b2455f80ab021a46843c681f504f229aa055c0ab13662ad454581b3154a06346a68fb9155617cc1fb84a104a62b1487e87330f1e0ce456481c980ca29aa0c6c18d00aa07ac0e9889914d506365358013031906ce4d981c715bd02ae53581b315922a644d988bf0c3a1e34398902128a602ac555814d158a536c54541b395322a942268ab503922b2c0d98a8a839329ac4058666838717b43df40f7832a03da0d9c31d0d3506c6300917c835f03b4aa241a58ac627920cec45d1311064627583fa831b01945644189830e019452d418794b6060c53e801303be07cc53f85fd21b604dc26f8a7883072bb45ab8183181227bc0c4885d0ace48fc0268c050bee213494c818d17ea2f6c5fe873307de061c3918d8a830706242b38c0b234227bc94c8bdb03061e2c8698c0b227e1394165880117e906360c4856725322f6ca09818317ea3c245e6418ba0ce05820c4cc0b089a06fc3028189181218643ca874917fa302c252844910322f320c4c06516ad060e5fe81831815061e22b894a830712940df418188360caa0a7c1391ec904be76a92ec824f1824367411d9fc2386a083c2850cb90416a798dd481fb089c0ee40fb9e0e189478e40f99a3a370c1ab8dba81ef059416740eb8ade131a06ec1e31559036e42a80150596200449940d78bfa185c3c590d309521e343b1874f272200a4148946d22a20f5c0e484ab1ca9034e30e80d18f1a1d3c13c939081670b6489440a58b1e148a050c89d056a550204fc2bd09dd026ea4085d0811f296459e40758f4a2492030c7771fa9011e296814a808b034c06a8fa08083086c16a82c4807f137c3f340398ad62f7a014c56f039d008e04b8242801f2ddc0328b7718ee2c24a488b0918e6003c169945314121b844a38c7111c6137c9da8c78801f31cc43f888318ea003c63c91a1273a15bc3c993e121aa19943f2400f9612221483e82db1d36184450484791e5609f474a400d968a04d40838426801728440f4853b057a3f52004cf3d1c3604f47c44007a0a63a2c1048ff88003001c80680410001001e007900b0012401c714800706c250b4097866b0cda1ba405981f3113620248084009801a0006011800900163e5c0cb80010c7a06e2011c00b1f2e00240cb8825045e041c0058f970002070444e888b007100267a39009001e402c0048efb000e38a401d80290046011433440238052002477d8e290076008c7a380f5001e402c8048303074601840058f970106001c7de901307ca405407c90110322377c92486950d3a071438286fb06e20d1429e93ad0afe45cc06d80d11ffa3afc11694aa805338a40118f47001e402c80483a300163e5c21a9011033600fc7de833b245a3c5caad90130b6e11cc31b83e500521be480a80a50e0d00fe0058f970336002477d803b001e402c80483030746001c07c900d01ba01d433586750de21ba438e88af0df20dc41ed856d08e6542c80a402380123bec7a380f5001e402c80483a3000e0004011900d007e401c9d7826b2a8a4042022c6f70df643d433a809f2aa500fe7a38023201a402401f8ebf1c5203440048efb01ea003c80583a30106001c00083df2a8a06cc808819122e600a4809403f9e8e008c806800b1f2e) (ReplayFast.packedGroup 6 0x193a053c18b2782029c0da907d036e07da053c1a103160b6c74d8611014e0be4009906726664a0c1b841a18316071c24e85f927820b6c30880a717ae2f1c00981a1246e05e20c5c0a709660b64976910329360264115830f0315078626893f524a2423a0e5c3b5243902de1878499140a07b432180b6814f0b64a6086550c2a1844868864d026e22640f08d9708a2041410f82f7014e17e4432419388be114c63740c1839640ba050cb891546327405081e306f630b2050c193014232b46538c930daa32740f193910e9e28643bc8c2d29b232a42b389f1109a319464580c1237d0dee0c99139087a17dc58d93270aca286424e941318ca545c6454193993a064c1598c9d00fa1e343a79391026e329a0c9c1e31545038e071839f03260dda1a0c0e3073e0d021bbd2b506810dce5b18b4f001e1eb449783cb14be2de4416831486e3193c5e384be8137026c2e9436f80fa1e3439084b3159e2b4456994eb15990016002881685930014164435f800a3d321a2c0050fed0d0e0028e56815f00140574341800a1a2a19fc00522950ce67738d4a84ff0c8c0f1827f0bc6179427e945f08710cd61a78f41269e344c06580b919950cb68a2952d05460cb20fdc1fb27990cb630493cd0b2e14bc27643298dca4122193ce6f0c4a39ca06cc0d905f90c560388369137e1bf2187d34b283d0b76a4d82dd0c1e0b642d7865129525422181c18b28a50c0630884d885ff07cc17e4289838e0a22050c2db20fa0aec05042fd97f60bf455782ff19aa18743c6874f1992078c9c88cd1026e2e7a17fc065173d0bf64c2844f191d06ee0cc81ba84c308cc8dc40e7897212ec6da40d985ca532ca3f4083828e02ca040ca3f147615bc520407f80fe020404183f5120e3a0499c846f21d1020e03f899712c2020c4cd898b130651ac128899c810702044f889068103264c04087550e4e25bc4c58961265a25e2040c96f00fe265caa3896080ff04dc49f407b845e04fc0a48dfe808b03640228ebc800b001403d807d88a2187203dc2610f1a1d8c17e830106061d8c03d92df20420bfa03dc07b00fe020c03e80810fda126c0ad84d50c6a348c9f180e71abe356c1dc837b1002151476a823127f50c0e181808300fa04dc44c945305a646f411581e920ce134417c8f11032a34c434f81608607004c0024301826e235217ec78d0ec6098417e92df0e620c0409b90210e1e2302180c2610f1a0bf43b192df05ff04dc3f842fd8f1a1d8c09b88d105fa4bdc83f88da84c3098440942fd800a020c04092dd2341098617e884b000a020c04082ff0f1a1e2c3b190d306022144982884725da0b2c86a93d704c10c0617f878d0ec6167c42392df10810bfe00286190c0220da17ec2ff05fa210217fc2ff108e21049c8931f25bd0bfe41e87d9000a204c53b86e725da214441c82cb282d0bf60f187f885f72c34240947e852b088c2b2930925da121416593990ab9001600282950fb109862318334800b0a5442782950009075630681e082d7044c007400590260bfc2fb81d5000a1824a638958800b07540b582ff05f617dc03e808104c20bf41808ec5000a18344ac400585f601f40028081075e4fc4761817d1d72133424e800f02261f1a180c2bf044605d49f8838085fb0bfc0ea92ed1ccd098603f807d0102541444082231d5d075617d807d02d60bfc04180811d8227e415f81551d9654840ea93f102fa3aec428826108b23b42130c08300fa18e476983b51d9e133441e41d585f601f404189f902aa0bfc2618ed110a220e4251883c82d7075417d89f902d60bf20eac2ff05f6098418194c703aa0e0c1808179093a518a180c2ff02d655ec41e830f060107560fc837700a20752181c38103f2037c901426180fe01f4040826127e23abc111838085ff0bec03f807d093655ec0ad86e713f205e4a3a8eb327e2541ca378eb706063ac417f835303e50c0e03d8f5702b627e426a946329da126c0ad81791eae521499982471bf60b0a17fc49b02f20fcc0cd85da85f701ec2fb82ff05f60c541818840862b025404b849b0d6e504c1fe823509720b1417380cc86074c2403f8083010253247b88235253220c441c88331b22211a17dc2fb0ace195c42688511062210403f808300fa0c0c451800f25920c8c98e4303907201fc041807d26061cd43888395064620ca17dc2fb0606233418a887886070bfc17d884b107a4c24041830310d2460443842fb907a212c3738831108e0bec42841918322004218ac07f010601f447888b511424b6c97491b2861f21444258303810601f496d82fb0e161cbc3874301810621cc43c88712302056c43442ff82da0bf62fb84d50c690bae2dc80aa852b01943e982eb052a019445884d505fa223494c87f285fb044c22b930085d701944634295852a0bac2fb84d528261ec2175d139087a17dc17584d528261fa4041807d0fb61f7c08983cb063a1034a71839085d717dc17584d510750bae26a94130fc50a5614a88e90fe6126c46382eb00fe020c092815b008232e417e88ef1c8a3c6c6af94a907723a4a17ec8f505f621d214ac7f302b64c2441340e782b6126c03d807f010601f4040863527c6356c6af8d2307720a5479980e701d2175217dc08300fa020498792da85d70bac3f9815b22050bde28a954085d701ec33340bda72a02f2129c5f307ea)) (q (ReplayFast.packedGroup 6 0x62410380c2800706fc8de80f903a607ac02a80bd018a01242fb80ab000603540858d191a1634542dc929f071a347468f83c30a26345a085c5f902160aa46db410b8a0216e40858dbb1b0236f413285131b65042e280810b0cd619b437886790a3a4a7c69b8d390a2634ba001c0491b3a34446948d990006042a07bd5291b4100f62fb81b10bee031401e80c38a76363201ec0bd0bee03140c180ab03a200f428080f9289a459433580c303da14ec6e580f70216482c6dd41d18a02031407c8d0d1ace35cc13285b91ae235dc2898d788307060c0e88d0d040e359a0e8c2091a1d060e0248d111ad208146be40bd818a03e402485f70a6634746d08dcb1b1a081c05585b9017a3742062c0f9009217dc31781f1018a14cc9b98d1d1b42372c0c18d77048208243bb8a5514a2293c2dc83b68307012431781d1030507b607c85f70a76548a062c5f7018a03e429d81f2818b07b407c851b0a4234746e58dd100b616e405582091b5a35dca3080c5059e0a8c1538dbb1a6e36bc6ab838d031e0d120f9d523009907b60248da10a36012468880f91b3a366c0e4c35b009903de6bb80490bee18bc12380f7001503e607c81bf809217dc2fc81890a7636846bb82092b1e0aa46dd41b18a7634720c4d5291a3904260248d1106c6366207cc10901f1060e75481e881f30134a9480f9076213441a4410980aa17e49074049830604242fb85f90a7601240f48d0d0eee2bac0c3c46d1a35060e68e8109830604240c441838312061c87685f70bf214ec29b80490d8e07a40c1832b036234943bb8013142106c602685f70bf22bdc5818aff160206c457c4187809a17e40df8187065650420c3c1bf009a17dc2fc835b030d06fe084804d0bee17e46e1835d10c906de1b18dba831317dc2fc89bd10c9060e2fb85370bf2060c6b981890a36482c6c38db7040a0aa20c4c04d0bee17e46df818786ba11b46e44183809a17dc2fc835b06c20d940c1846d1b81060e2fb85f92b2104ce7508c7e821317dc70740f789661dda05ecdcb1a3a0134a91923306c236ea026c04d036e4a640df404d809a061c5aa404d817a04240268065169d013607b804d030e2d4a026c10900ca04cc026844d01ee07b2026c04d03060424a96818905760724089827f169904ce0268109014a04240998065139904ce2518133009a118c026906d089a06dc11192ed0426090c1658330809b0134084806516b106fe0c389cc81ef061c07b89cc809b061c4e681bf030606240f18133009a07cc05e877f16b507ce084828b057643820dfc1090a02013405e81f30b562d2c22681bf057606dc2fb941303d906fe084844d07be41e403281be83db2d6c5a98b5528d62d3207bc1b7109a0422026c04d017b07cc0c38b60809b01342268575026602f49eb87a10e9e060c44388910ef902f609982cb25d9013609981f3036e042407b923f017a013207bc109036e17dc0998635030603dc0ef8603110e1d3486992ed05960a545aa87bd16a503de0c48109030604cc28081b70bee03dc4f389cd0e9a48fca09822321a62d545a980db23821ef207bc10922720a2c36e937301ed04ce56681b702664a644dc4133826604220dfcb4d079e2d520dbc183030e2b340c389a30aca061c5ad81090c6655ec226856f036e061c0c481e317be304410889cd06da1edc5a941b7969a061e0328109830e04242b281ec8213042403e878b21a61e343a781f7037e06dc0c3955d0446060c114d2ed04260b2c0fc834b2755084e04a809725da150476a41f7830e07b609b8acc837f268c09b8186836f061c09b89cc830f06dc0c389f3021206dc0c3818300fa084c3c641b78212060c03e878d0e9e07cc60b81b72721061e0c18109037e137c2fe9213030d06fe084807d16b640845fb8015037d07862b781e0821304245af41e18eca1e8c96a410993ee04dc0928c1503e6307460081e1089a2f4ca358bf902123a042ef41e196be0b4c4fb81e117f230040e389f1137a238c9758be1183a06a4a6f87fc83c32bcc5af856702124f8c4fb410983c252a44fb815b0936440c9848109191907865af856729520a2c0f990e28213307460a844d0ade127c0df86050c761e840c181b715e61d3c2f99391182a22b498480112b0604240ad8862836f078c0c3413388d244e201fc09f026601f43c68763014e00fa099c09f014e04ca0cfc0a70c2a167c53b800a807f277401f89d88267167c4db41058dce102204fc10514ee027a082c09f016f029c30a859f0015027e0538c69014e0dcc053807d0f1a54cc31b87210e9e027c1f7912b160a0a7c49b93911301027e17f8b9327722e52034c0a70c2a027a02bd41f00570194034802b00ae0b649df83250c9900ae01580690bf20b649a591f5020a4514308864d117602dc144410585b21aac87d802b00d2041432a86110bf219340568bd8820b0b6416e8bc680d34f04032846b05b24d2c015861120fa018c4e38dd5020a0c9411490990a2a14840cf810f264a25c2030d061031100ae801802a80af0fb423785688057019402b806905b2029c17a8dad00c21844993802b05dd01860f4806080d3019429b405780ca14dc83e85a500ae48740f085a70b4a01949e0819b1bb2015c17880a700d21ddc0998fee829f3c840a78e7e836b42e486184751f05068665b8c3f19224e0c66b418ba946) (q (ReplayFast.packedGroup 6 0x5d20cecfab216504ce6839525196104c6220804c80832cec020819d02623ebc6518cdb176633e444485c70e6e1cc43d38743146646743ae8657059615ac09981fe833b04dc5d9413197662cec46b8301146503ae16c82c4808328cc5d98b3b19b6049c03f804107ea067432a80ea808301fc0d0849b02b64bf499c86e7008232e4098895c8343336c24d88d7140a328c225815b25fa01040758cb917c6427a0c8c02f0a61057e0ab8223032200442ae802309d621f2075ccf5189e0f3c67c86e719e203ac65141278ace08aa014c127005201945da806502be015ca358b6a82bf01941fa811113b1049e093815f00ca2e82093c611161a0b940a681a119b6049c894933d04a2122400141a180fa1e3439881a12a6628920afc02919b6337403e84510ade4f843c6878b228e1f143b190d3059623744e24029805233e46528c5100fa114430083cf0f2644443328bb50f8a16eca29902107ea1264644815f01321d4415d4029805222241fa8111146500a62b78d6f08a230ac1e7802881c333bc650804d19b2111c10c80e119e908660328bb081c30bd466c807d0f2a1d24650860111a633dc10c88551ade4c34888825d0b02038423d837685eb029c5d842f196fa225a177c5cf07bd0bb6287851903050b6e82e905708ea3dd20bdc1e3126d04160bd804c81bf44e44db40cd82762482033c067009902b60c493208143037c5c580ad019a2e1c569856716ca274c115865700ae2e141b9836d064636445c884a31dbe2d0c21e91230141037e0668ad30ace2d944e9822b020a195c02b8b8517220dcca50804c819b274c06f8b8b015a03345988b90819b2e1c5b28b8d09be15bc06640df95a615945c282230dce037c5c38b8d15a62d945308ea905b609d43bc87aa815b02b45c742db8e9e0b6c4f380a0815b18545c380ad06e6111403e878d293e2d92056cb8705da2e2c03e878d0e9e02b49c842ed93a6127413d8ad285bb115c089881085b72e140f187310e9e4e445c58ad3044613ac6b185650abe2e44854836b0bc24ec406e89d2815b078c5304003800602b2167c003144d0b3600186e08577000c3e1429f80063d8a14ac0030ed90a2600191208503000c3ba427d80061a6213dc003264d099600193d884b7000c12d424b800643ca120c0030cb108ae00194128453000c6ac42158006232a102c003085d07de00182ec83e7000c42f41ed8006142a0eec003209d076e0018c5e83a3000c58741cf800639120e2c0031c1506fe0019142836f000c0ed41b180064a5a0cfc00325c9064e00192448313000c1854187800643ba0c1c0030be904861d88256821701344fd90ad14510426001863481ef164432540dd8dce015a06cc9f107bd01de347804c80af015c032804d14c624cc5c9846100ee03dc1b94077809a24cc5c9846101b2037403b849d14c601344998071172e015c5c1833b021218941938a63009a24cc0388335269e3d041a78b9b134a3f12084ce6f01f30d349738f5a81ef09f45ca40d99726298c026893300e2015c06c863727fe12f472840dd972a013402b807701ba2e6c8918a63087a24cc13e89f106e503765c9804d07aa2e0c2238a63009a24cc18a831f16cd03462b28223045103363fa804c813f084c0fc408d88c2013202bc08d00ae01dc06682fd013e195c07b408d81a2037402b807d0f1a1d3c066808d00ee280c07c954716cd03e6046837281bb037407bc08d15a9037600180dd019a01dc24e808d10be2e6206ec05700fa023403b8b9517320dcc5c9840305ad034e16686e30681033602b808d019a01f43c6874f01a618dc17f8b9517324cfc5b340d3811a2e6c02b82fd0bfa0234066807d0f1e2e540f08b9881a302345ca40cd811a2e54046800b019a03444fa807681a3015c03e878d03c62a0c0ac8a90819b0234005856500ae01f43c590d30f1a1d3c27c819f04464bb46a782fc811b034402b808d019a04dc55440d180ae023405382fd0bfa013409b80cd03c64d2418f8c3a819b034403e408d964a32dc02b80a705fa17f40468cc50c321e4c33281371986536461c408d996e229402b80a705fa17f403b89f1002631ac0ef8455011a330c30d811301a5023600181ce80af331c06e8b9d187a331c026831f1656033466983cd03ba1dec1cb8275011a20a4667856f00ae0bf2066ccc7009a2cac03b8657197a31bc0c9872900fd031676a82c1058608940aa80cc81870c8402640bd879a013203bc9d500ca288c50f89d5014e04dc17e8a210bfa137c90989aa8093026417291450b3a4d9c143403d86b2013200cd0ed0229000e2fc8077009a1ecc001832b00320d8c1ae8db2800701243d98077000600f42fc832b1b72013405e91ff0f12362205ec1b71b9d01263d9804d009217e46cf832b021101de2fb85f9007a061a001c03d0006012431785d51d8e17dc2fc89c3030e01342fb85f908da085201ec5f70bf226f201dc3650099000e02485f7021617dc0618003017a031407c803d031200ec29d8dca807701246aa862f03d23aa40e2801f20ce02ac28086310bf203dc0c180770076048469e8703050209942898d42830719ac33991650da650d413d824b1af503de2fb853b28c1030e06285f70186012407b410b8a763682001c0f9009206fc0e981eb00aa000c6ce8d111b3203561b0804c8007000c06285f70187) (ReplayFast.packedGroup 6 0x78487e813280833a0402b40138026038a005c00b00810206005808080ff002c03f42b380160aca0b4c00b02d10a6e005865a84ef002c5bf4273801616d212ec00b0fdd094e00587848477002c246422b80163b92112c00b2a250876005897c8427002c97f420f80162782105c00b10ed07fe00588c883eb002c47b41e1801632620eec00b178506b60058c248357002c619418580162dca0b0c00b18b104ce0058c448223002c51540f7801628fa071c00b177d03860058ab681a7002c59a40d180162b82062c00b19cd02de0058bc4815f002c68440a78016317204fc00b1969026e0058ce88133002c520408f80162a3203ec00b163d01be0058a6c80d7002c50e404980162a6a009c00b1476002c03f9453029a0b4c1668ce30016012402b8d030026341c4738cb10266163458981ad035615e42bd83768093002c8108a3a8027002c0098a3a807f1844172947d2952451416181cf103a0bec14481608027094400581250936056c1158bbf005608ec0bc401187ea015a005c013014e002c01f849d03e602da005c0a70022004c04c80490c2a013429b807d2aba1e4c360800b0aca1b9c111809f04264bb40ef882904ea082c107806f00d614f436187c5206a469c76d400b802604dc30a8011015e17bc279881b2972023c0088013026e185400585630a6e0b8404d40af802604dc30a800b0ac6004429b808f0ab6089404d408f814e004c09b8615001607a4aae80110a6e01242b58593018a02bc165880116221f149f0808f1fe902be02490d51769029e0098049026e2762034c56509d60874aab85a304e5004600880690c2a12cc00540698022004c30984eb03061b1c4b480f706d60fac03e878d0e6201241b78edd00d2015a008c01309d6184c0c188ad00225534008822303b901a63e2847680530f54026401593fe0132009ca0d002a01a40098049146900560098015009228ba00ac01300922894009801523421e543a4804900523be49f082cb0ad611440ff89d8805301242528a16802b46843c590d30f2619942fe80130092026400a802928da4e74a6b847d095609dc3f580d28053004c0248a30802b004c0248a24802702640248013002a00a42fe91a10f261e2c33290d328a640840a68057014e02bc45b8cd928da4e74a6b847d095e09dc06940af9e4615bc07040a78092335c4948c9e805300540098069015e029c024805719ee33cc03e878d0e62514c014814d1902536c62840af809201a459e40a7a04200560348049176a17f4009807d0f16434c3c98665009202645d7883f17624e74a6b847d28da09dc071401380d20494053807d0f16434c00980af002a015c400849b02b60b2c9858f1a815f01245da40138ace042400992a528a500563c78049002a1524615836d193d029e034804919ba46843c68721024a159c61f81090cae126c00780570a56013204cc0d10092026456180a714cd02660888099009244dc3ca8749015e015c24d815b030a1e7426982cb0352299c1628179237a004a0c2c4a5154102be08891370f2a1d243c590d30f1a1cc43908049150e201404c84a31d4648bc98d879d10320f1c1e8818504ba02ac05786a71e5227c454a41118132012467640d1809226ba04ccab1009301f43c6874f00920c3c0ef801300fa034404c82f904a61e2c1f5811109be283a088c29b01421804330409981a20c9418a8099066a185418e82bd09de07d40f1811702320aec35d80490222015c0f0829b014229bc26f836d0a510cd619281f501a20c5404c831d00fa1e343a78fb906364f0c50743319ca60132192c2f9062a02644fa80d083eb01f43c6874f09fe0c6c0689391063a07d457a89dc8607514c24c956d032a0c0a18ec013062b012403e878d0e9e077c187c4ff06170c7c02641e180fa1e2c14d81e10bfe13740888b8b0cc20fc402b41e185762eda024c0d10092078424e8315061603441fa8057061e012403e878d0e9e029c00981df272230bc00a8c56862b01247098012861f04dc024430b85e6004a0f0c04900fa1e343a7809903be4e4409b8a0082b3353402b4049809201f43c6878f0ec6056426f81e10fce2dd216bca07030505665b78b6505f21594068859f25da4c24165883b029a015ca9289291755012617c804902b2026403e81df0f1a1d3c9c882d716ea2d945b78b691b064bb216bc0d105f2056404c81df00fa1e343a7939105ae281409b945300ae30bc5938c4085af2dc409b8c5482b305645b88c312042514c6218b2700ad0566068865705f1012606880a716e20be432b804881a3034418a815905f2159403e878b21a61e34398874f25da088c98482cb029a43541a5856b0aba0dac96480570dce4eac04c415986160c3a068c0d100fa0c5418581590f1e2dbc5b8830f03c317f40f040d180fa1e343a782d703be0c2c18a8ae500fa1e343a793910f16434c17c89cf061e4e5c0688b6e862b0c2c1b942d781320c2c18785fd00fa0dcc4d381592426137c16b430f807e0dcc0ac8b7485af0be41b98b6905ae2dba0acc07d02b21e32185c04d0026077c09b807d0f1a55bc190874f27223cd4ab74301891e015a17cc4b305f10bfe1f9805685f30be45688ad708062b3a17cc9b715a60be417ec70d00ad0be656b82f919fa24a217ccae32342005456942f5833237ec4374219863a01320d0c243057e))))) (q (q (q (ReplayFast.packedGroup 6 0x10e01180d0806b008c0e380d080470954011402b846a4e12011c02b01c6514c01580db01c6042416180350056036c07180230596010c11a81790332011c12093f10989011e009836b16f60acc30982651d4d010e07182c6806b0374015c043005600d4161402b8056010ca2981dc8057008c0218047002600ac099934703c100ae009800b09be51ac0d5946b0b6e00ac3d08763291241ea023d3090087010c0708023029a011c02180c5001604cc0e081e100be1904589801308c60aca021c00b00fe010c39a87670136008c023809503ba12741e7825d06e5026e44c8137046102560ee827b28d6004a021c07f008e0534011930300860dac0098565026e057a03fc0230946011c0a681ab0056467c8964047829a01240c280350046002c023801309be010c39a876711ba4e22023c03525d9010e1b6930325ea0782011c2710046514c05b4023804605540718043044613ac2b28047115a157c04a8d3509a207e2021c0e3029a029c009836d048601fc04d81c1013e112ca044023814e07d406d80e30566002c13880af0486008c009823b04d2010c1b5820b053507d6139801304e2008e00580a70aca0acc26e809b03ea02bc12180230ef21d3c27b92990535008e11184e10aca16ec3d5856b04ea008c6d14273814e0db41348271809202da134c53d00160acc26e80af048608ec3e8425d85ba01fa128c3df04e6140429c90c0848702bc1e7809a843b0874837424181c6036c08f41018202282a11bc0c9017202fc2df4231858a004a117c3c907a508b67138fef03923fa2115ce891cf23812112cfb11f52072470a421f9e423c142dc8f26843b41d423a8f78842b034c18042138e225472105c011023907fe15784c6827b0044069842480f701ec1178f6b027a3a1a0fdc19b1d9907be1d78d3483d70ecc76641c18426026c250809e809b0da402641ad86a601320d2c357009906861ae804c80db01b4026416d86c60132038c071009905a622d804c82c30d54026415d889e01320adc33b0099052e23983fe825f11cc261412788e60e0202bc49100ad047e2498056823b125402b410f86f2015a083c15d00ad03d6243805681e30dd402b40eb890a015a073c48300ad039625c805681c7056c02b40db8936015a069c49900ad02c600b8bd8811f55740974047a0da011a044c017021d00ae0b080a7094a1d7447281690ad6052c009401b96923f3c7798f3d1f123f4c1d480f5086a0d0a00bc0890036005c9cb957b00562c34172947f2952059c0b680f1225102265408016807f01340f48eeb0239005e01f8017136d00fe6d5803e807310540c484f51dc1006e015801b0a6d00ae01580390ace4e5c2e885d90b3637841748251097651f203ec271009900e601581a51e1900aea8888ed007200ac03e8e9d0ace073c04494bd0ba603a42b5937d179208440ef80b1011e004c5ef800a811f077c04782412a4102c60e78567297a03a45e481df26fa084411085d30ad603b4083808f93ba2f7c4ec40898036371c9538999006a194203ec43303de03bc74b402b85b200aca0f8e3d1b6900e6043808924fa03ac9cb8e9c805b07a402691e11c1a01d408e4025830e0bca00dd14505b2165c00d802d0ace174c29780352289006e0fd93cd0036009407384b91bc200b619680d0804b00b42b18567009a191c196805700260614005831f01a6009403e402d80ae4f3400d804d093e08dc005802d1f86004c04793c30e9a1d54397871301c600e41e5951c8073183c0fd8038811f002c026860f03f60c7c01cc8bb030900b600d823703f637846da80d0803701342cb801b005a022c05880bf24fa0f8401c8057011e174429781ff0026082c005832f07964d02047d27d228a159c16c8e9c807302fc05883e1005a165c1a480390ba2216c3199566807302fc05883e1005a0d24043927d067a14bc2338586806b00d402489f1041d00d6024820f006a0b1c01c80db039d00e6172803880df0f2c0264039806a0b2c01c8049016e4114159800b09ba077c0248603030a0dcc19184fd041e1d3437390d3044a18fa01cc049041e00d43db804903be004c00580570072053413b818507de369a01cc2c7006b00d411682bf0072012400580e502f205d424e810d00de061413f8372806b0124107808f00ae0afc01c849b006a05e2047c049011e11cc10789f10439023e04782bf0072012408f820f006b088c10f82bf04d2022418b953309361af404a809713e23c6c01a82150656069c74983b9077a0c6208fc0492752083a047c049041e015c11180130016137c13482110072159c08f82e90cae023c12e80b9012a3e3c0d081df021a4d143a687550ec21c9c9c494330359047e4f8822a820f08c40f580510341023e174808e8073066401c80490b5900e601c80e58092083a01cc567007209a4083887b0046047a01cd57d024e0664024856703824fc407282f5048620a40ef82110026175401c800a84a7407402641658ace19f2093c1990092463a08fc1652521023eabe856705ce18446994049857a0134005807f08e226f40478253023e379403880490642147a047c567057a26f4238810900fe0134005828b024e3efc02b825d1cca01c40708049011e493c20381df1126004a15ec65705790b1626f821127110af60e7889928a60b4c10d92eb060643ec0ca85e881c7) (ReplayFast.packedGroup 6 0x8d6032893c8463019449a422180ca24ea10fc065128108760328ba4843701945de421780ca29a210ac06513b9084e0328938841f01945d6420b8a5e000a101c065052507fe0328a6483f318ac00141f580ca2e9a0edc065176906b60328bc082c701945dd412d80ca297204bc17d0212025c14c412380ca2682050c065014103fe0918cb281f7000c79080fb01fe3c4c0d08de281ff03fc973800300ca3c8407f8de3060e00d4312852f0a363bfc096813d25824a8412789a51e3e3c0c1038041095a05662518a9e825b0cac07fc0031e4203ec787816d1bc503de0328ad8815f01941b9409580ca025204fcf991c22081c7ce4091802a0044057813c80ff056c2ba8b2880d7478484a404980ca290a01ac03520e601ac024906480d73934035803520e605b4973905880d7000c01a8d20809306847264035806a01ac0d6403580ca00d4048906500d601240ad8938809301940358930806b000c03280490822106c305806b0166009401a4049800601fc0ac809f287601dc001860b1386093c325864d068e012204fc06b010e03da03fc00300fe027c07f93a3012103fe001809f28c64e8c1a6807e813f01ac8f09059045e000c03580b300fe187c20980910a36076c6064091800643b4035925b1f6e251483a407fa3c201da035c0ff025a027c03590ed23c201fa035c06501223e9407f812d013e3d5423481bd27e2104c035816303f604720a1c169011a003a07fc06501223e940cb8e4d104655c4783814720e611a40de849d2959024672681490286149c8398f07012203fc03b91c521da208c5a2821d01920bfca31834883df019449041ad865606b2015c1f503ce0f7c0f7824d005507d603281e7055e2e420f7c06503de42ec01584a1172107be0148c5a83db0194001849d0c1608f40128413017605f2015c0650056278a0c5c0c90172032c1d9818a82234a84088402b83da00ac94c41ed80ca2b8a020c06514dd00ae24e801101c6010408e82c70772443c01541e780ca2eaa07cc01501f1078603289b683bb01944e741d3893e128c05bc0db016d071ea7a8c2283830ef476641ad845e41620d5cfc50286087a0d3c5cd0211068e8438002833b11fc001419b83260f7a0c5ce9700bd061e0a08259128505061018140826f04dc0c2c17b212904de09b8e69035a39ca0bdd0a7034a39fa0a0c087217d035684584751ef5029e1158d8501aa029a09bc0d503924222009c01305b504ae1268fc5025601c40434133805202f454240df864e000a032c0650005033607182c2810f021c4bd898c810f12b4043409b9ebe07247b2409582c606f2009c815034a004a043c4a312e9005600180150ac101460019139019900e67f38ff303423892010c0950399005600a8003093a037a00ac015000644e424e81bd0c6600842f883f7082e00e4028828f26ba0d2428d9123049e0fa4064800d027602cc4a189d913c6277c15a89dc80a304dc00186330042127489c912300ce021c09988ed00a202cc0068f01028100e6001802107ee17cc24e80d30c66077c01c801f0136019c043813307be23b40f785c5001a005c89182010ab2230c16589011206242419989048137000c20b83f7227212740de83490192003409d88fc8073127401085f126f2026c6d84015800650ac00184152486005431089d1224600e20a0c0032272085a00ac0150042015482f82ba80ab4f2400140218006108c319842727fa005489c802104c6015445c82212406091a02ac00304c606140b240518b9e22e2010c0030282000c21393fd0042182c033815306990086033824b04b500560018ea50c66008489c8055084e01440258015179209141a4834d04be02e4891829680ab000c752804f00aa2f240bd83df030b173c2b0417b80063a943198055009e09145e4825f01a61274010913902aa05ec2809123028a26944a783491d9a34d40c3818513c5061e0f693ca830b000c89c89d7094606141578547050626a20c2c19d217642ac74183051db105ee02a8ea5003e057c01c4179a14a42ec0d08e7c80731274851803882bf1834001415580060506313860b00f90056001802100a60144025806717920f7c2e791230029021e2f985f1010e050441181a3045105060019123227206f409d8419026f0f7c0334087800617c4043862682671054a888066810f000c2f89139037a14d431581cf13da105c1354043800644e44b540038006010a023c087008d0446876805e81ef093483a405f80220852001c00300bd026e04d8011030d0386063913a81a3086488540438086083a062c36d2a3a4c1c96c409984261c92044c21925c646ba040cecd03160932035c41302c6087410a4049834e3b3201ac17b1fa1008e10e88150392004e8348f7708ea418a005c00b1c8e072482a400b835a0354724400380ca00d4a2982d3026e004c309802300164efc966881d0005008e0328035011201aa009c06500920b4c44c821b026e43ac11d85ab04a20aca005c0c51132077c01182110092002c009808117bd01ae0628049004603dc0628099026e004c011856f022201ac01481fe8133008c04c40c58046083a05bc0e300ad02be9908422814f3e0485f84752169027e7a990730282393204dc02f220e074cac08a0a812b0234436408b833604ba03fd0591c9a0694832405f806a079a023c08b0239)) (q (ReplayFast.packedGroup 6 0xb401ac34907ee067a016c5a9077a0b12011c3050245007600082a3059e4f9a009c2f30115002e040947c8013000403387af026d0006277800080070ed4162400180120004196815f0026000c2f982290192229c0054013852a000e00980090006057c18c8469003a01c412880a103c6386c012906701a647140158e50803b024c0004013800608ea004c00300020cb405f81bd1c1a1e5c004825103c6048a005c31908d2057c0fb833100ee104417640038006057c031400380020cb41ef831d006a0004196800b0006004c14a82ab1c1a250a009c00100160bb419694930496039c24e831680070004196833505e606646ec894300c201c46ee8003093a02ec18b82ed2925002e000831923c201dc28d850d052a068a001c16b07be00d408981c68003015c0008003063211a420d81930639000e18c80011e8211a400188230d9a0bfc00983af001604d45a2837c80170c640008f4100061b34411846905fe004c05a93e48007000c0af82048007002c02b831d0002172c18c8f4108d217cc1fb83f900220a54126820100f2000c051400b80ae0c74000831908d2057c017954b037e103c0c94003904604d400980c901e5000618c846902be000400e802f00660d34aa58077082209f2000c31908d2015c000815f018e032c19a80e1069e01dc8f084110836009400188230502002c2b1859504da00fa001c31900ee4784124831d087a00b47068285000602ca00ec15f04020adc02b8201003a0a5418c846902be208c011803105120d342b19309253200fa011c823026a471406482ff069e01dc72c8022803b057c00e954a80af14d418e4001841e0c64234840100ae25dc4ca898702b6129405980011ca241a487692e71e8241c482e805d0069000618c846902be0934070925b0022034c13e80251c92503c000405783b6083c13880a1048601c40ad84a51ca2496c724400b806a002c7df817500ae1a8c01140efa14242bc23a8f7e81db029c08f4029805201bc12e40e981b6073a073c3df04a5035613480bd03e9024e19680930155000e0f18002817f0f7c4a18034813f173c101409d85f608c2007c00f18ce4b8c64b409382660f7c01a40598192282a025c1050091003e09882af001d007e05c80b5006600bc00f804b06a202fc02c8c6101220cbc50580d900cd016605f80b9006602d4017809300b2005c4f88f11098a017c50582c280b3007c04984e3013e016404e40938126012c06a8534813b04941ef809c81ab02fc00a80b90066012c1a88059016a00bc00f801713e2073c78884c500be057c01c81f9023609aa05fc0bf012602e4019804b06a2535403385cb01d2027c05a802f003e04240b280d505820b0c11381251416057c07381b681ab02e4019804b06a202fca6a806701d2027c00f833702ca057c0fc82a306ce10ec0928042817f024c0258534813f02e4019804b06a203bc03394d5012600540d3804b01de0552049c29b064e0aca01cc1e9002e021c03a80388097024c01980b90692012a049c2b507bd01ae149829a80b300cc05c834900b100f60bc806b1ce200f4741406b80760724855405981da012e92180668057128425681e680373fac0d08fe2801b00d407d806b02f60c9c0c280ad006a0c9c14d801500ce108c1a185130a3643b408180110386032400687970126282c025801b0246035443581dc801b00d4193829b00ce146c28980150846070c1a180c9001a0ad419082f3017e004412781190fc24a6401580fd03be09840f493ef00b2155c11c82b1013e0d0409f808680b302ac02c880d042d03f67b380fd0249061601a817b00d60c9c07d87af083e104c0c290ed033e07dc0c19255017e032402f86870202029a0bdc46901f644241a280fb006a0c9c035829b2212019c28d8267045d01ae07d806b02f60c42117c2f1045e0b521a2c34501650c4603380f928c60d320bdc0fb006a0c9c056406b81f601ac1a683130622068a035c0350f5e05ec0354345815e0aa40b4909082ab14d40aa43438686019a127c015049e108a11cce6320320b54103823920810d0e1de81f6849f03e41fb824e868337dc0b68f6081ab05b477480d48433086405742d59cc60b5480c42198186086412a42f180e2050c73d40d5806a3fbc3d78fea8037035484940038036000a032c06505e10cf6032896c83ab0754001433b80ca4dea194c32900050cd6032901686670194407424f849e000a196d52d0005035e03280d68177000c03280ba864f019451640a5814a000a192c06512bd0c8e1f180028473019411c432180ca269218fc065129d05160328144863b509c0014319a856000a18bc065100d0c567db8002861f019474e430780ca2b6a182cb3100050c0e032941a86031eec00142fb80ca223a17cc0652aa10bce03293f085d30194a6942e7a98e000a16dc06529850b6603294ba85a74f5400142cd80ca2b72162d48b00050af67018002856b448c00142b38c5a000a14dc62700050a663118002852f188400142938c16000a147c06516e90a2e03289d6850701945d1427f80ca2eba13bc06513b509ce03289e284e30194533426980ca2da2132c06516dd098e0328b6c84bb01945b8425580ca2daa128c06513b1091e03289de848b01945d8424380ca2e820dcc065037106f603281bc84830194496423d80ca24da11dc06511f9) (q (ReplayFast.packedGroup 6 0x12401e800b2ab6016c00dc3f917e647441ef801b05de008c00a81cf0072008402180330585016e0118015071d012601e8399004a008c06382e30572080415a82ed1e32229c004403d8016008c00a813d0092016c0ca8823055a04ec043803d114e073c01c405b9dae01260118015084a0fe409e800b026a06e409d8087049a011e0cd803c8083073c0f040298052035201dc023083e096201bc24d014200ac857909d034a3a22003c01101a643b4003805e8037034c00880230846017c1848090803342fc74481c9215d001e1de801880030004280856b00ba010402380a90ac607a40248007016601d400d80631c3e07c40ad8161041a1afc4df8976803707a4012802302da00ec0d08fdd0036027c8789373031215740a880910655001e2b58501000201740208047015201240f4802302ba016c01b8147029205b40d08ef71fba3e340039108806f0004020805d008e02a40ae805b0ad6140402481e90ac6008c0318033006e557c70e81cd0baa18e40d78e2480b709e452440478082017400080230a0215ac023805b00ea07a403080491fc901860ad892280b7008c02a40478002008c28080550082017400080470ad607a401180711c461404024806504f101262b1802505a206c42ea82f906a1011e02480418ad6000402e856500c2019c42180230afa1404050815b02ba01a403280710082032c100901f1cda088c81840418ad614042c285750b06000402e806100ce02840ad80230aca01a4032805b00e201b402085d5051a023a020c15d004618dc2e78047067e04a425880410d9a42aa034c34f0bd608da033c56500464c240e7822300ce053400a855d12ca10ec1b580eb12ee030c38f40618aea018411a40678aca4bb4984822302120b2c0a6855d2a4a03aa030c56b0002018402e406582b6057473740619086159401192ed25c20b8411180610026132c754831f027501862b2822300c901762be82cd0afa0884280805d0afa085c03884d70002008c2be857500c214140ad8e31028600540e78cae80c3017400080230a0215ac030807324b639ba030c57d011a057464a405d8002008c2be821700ba018400a81cf0002008c2be8033042e018428080f903d2249c03880630f922ce2031ce190a0a387a030c22104fe02bc0618169143613ea02ec5750afa086a000c57d0aea000402e80ab042e0c040ff80a102b6063202ec0010afa15d4280856b0156085c2b1805d0ba100062ba85010ad6000411a80630142056c2ba857d0002028411a822104620c040c640018142056c280856b00e20574030800100c73d041a78d130bae159c17c40618a0202840ad815d00e215d40fa84a50002496c744405d87620e4c1a883130ab101460288c288003037c000405783aa0002023c329000101061918000807f42640004037854e0002019c2a3000100be14c8000804b0a5c00040238f5e0002009c2a50001001e19e8006801f06d411581a101dd001e000800500fa0a5c20c9321061a060a002c007000a4c8478c819e800b0004002800724861e7c3d7800f002a10940198bca800f000400287af001e0054003842300ce0fdc009400f8002001c002820b0f5e1404195802500ce146c10c802f006e003c01f820321ce0cec1908dfb04be01a4a3a80231c6a398406040238076425c8158023211500fe71d803b208100de80c803b1c55003e0178219000a001c195820b004a00dc7318e6b0b72003a01bc02f000e00ec1038083001900be0008219000a1ebc003832b00ce146c10580251cca406c01b802f040e410a01bc001000a082c195802504321ebc84d800700ce146c80d850104ea080c873833b064237ec816806928ea4234011c53f0181004e1798348800f001410583de800b0cf41498005036206240044005800e000400281e9066a4d8401f400780020a8c00281bd0526001c09282c300ae0334275818302ae02ec0a5400780020a8c04a82c2800b000403581bd05e60cd421e82930352002c002810d02e20254006827b039e042416182c7064a16c41518211046614943d485f309b6010405590cb0ade150c3b481ff0e92074c2694005837a002c16c82f3066a0014319849d01b6059c00982c326120bd409384d124c2029a002c06b08d201ac0de827b05e60b6c071800b00260cd450980cf039e16c40ab80570666042416c82930a02008c05d81ed062e07dc0e2823f1bea00dc15f8005000e04ac4d882c91fea3a241049050800b0104002804702b1015e0b780d702e60b6a028c4a320d5008e05d8428800b008c86290811d12001479240478056008c8628849162a4204002d051215e063c09c8004807f1ea40244033809e02ea017c32b01560aa479840258a26072c004400b80160a1a00ec1fd06720bac03d400b860a000400e82bd05464f9c0af82f703ae153400b8399004a005409e842b001602d40a2802f257e08fa017c001003a0af415193e705ee0e640de82a700a1009600082a302be007415e93e705ee06fca3e851504de02c40ec81d7006600bc0a580f50abe15940f04023813637f200ec4690002009401f80230f5e005c208841f0836015c0238111003a1ea41018325033a025c11681e304a1015e000803f0822009401187af002e057c17293e700160b3c0a287a8804b00fc0af84690822106c012403f802e0f7c2348009062a) (ReplayFast.packedGroup 5 0xa6c20f80072a220022009c00d001e0004149829b0006107c0038009019204040c540078006003c0a990ed0692495402f80c90201000e006800105260a6c20e800f083e000c12b800907be042400082930022073c2b181d08007003c006800105260a6c20f81530192001c86e818b000600da003c001001e0034149829b02a6107c00490ed005a49540538006801f001424e801302ee045c007401382ae003e000800d05260a6c16c849d000a004416b841f1dde0712000c00f005e096c0078001000a003400a8009083e002c1268019010e004c12c401580360f7a007c0010022003400a82bd1d4a109403e824d001e0364a33401b93e2006c0068d130c66236200dc041002e00040068015030200da007c01501f20004008800d08462e0400740018002017c17e80d30036007400fc02102a6007c1bf4021802210a444f801f83e60f7a00ec00100be0e4c17f82fd000a0034004807d083e208c050827704b2056c853801d002e250a00ec00d00fa000402f8393000a0bf413982ff1046002420f8259013a006200dc00100be0e4c17f82fd000a00340c580f1021e0b9c004807d1e22107c1238823014209cc13b8259128601fa000c2fd001a006c1de80e507820284139827702b60004858401b8036041c00584c48037034c008811d05fa078498482de800b004400281bd093a006c17980d9069e002420f801d016e038c174401d801606f400d80d9000a0bcc1a7800d03f6006424e8009083e0c5c4f88051010e00ac07f80bd029d004600685f105a6004400281bd04b600fa008c00d0be20a6c207801105a6002c00e801f024200da00fc01d002200342f8800b049a0a6c20783f905a6002487681f700b203b200ec011001a17c4005824d0536103c20989f101b20c5c0c3400383d6000a006c023001a006e00281bd13e20152006c023001a008405a800b002a00745a28efd003e002421180d90035007e0068021003a008c00f955d004a106402981891752016a00ec023001a008405c80b500160054012813d084a04bc2f982290276021c023400d8016008c01280f9053e146c12581f7000a0ad41fc801101920ef41908135001a04ec059808712860ac2006c033004603e412583f9004a07dc0648135056a0c84002829f0a36270c0868797001a00744a14033804603e40128005053e0ad401c810d00520032010c021006600e401e803f81b2002201ec025015900e60118015004a10ac0be818914e500ce0109299004600540028057007e0a446b08535039e064c0254021804a00f41cc8021000a06ec0dc86ab032e561a010c0210027004c7554021807a00842e180088043)))) (q (q (ReplayFast.packedGroup 4 0xe000802907be05ea000c0070002032401a80070006051400380c9001a0004149829b0022005c05295110012106ca3780a1022a017c01580188007000c00d8007016a00342b394bc8007001c0bf80b50006003c006800105260a6c00288a70012089418d841b048e006c13d92bf04a2085402280150422004ca3481e303ca15ac43085730ae206ac1af4015ab02001a009c00d00020a4c14d800908360424119822c800f00440018015085200040038085009e064415d40078022000c00a8429000e004c006800520be04d412c89430f210056009800d00020a4c14d841b002a002200dc00f03c1005606981c1000243b400682930536106c00380130006003c0028015014e0b14411810b02810056000800d00260a4c14d841b001243b4069800f26ba0efc0188ecd1416029a003c013001a0004149829b000e18cc0c085d10b3207dc00440138002003400983df002e0294319955b004e017c1e2800f002a0ec477185d30ad6007400d8250803b003c0ee401b801e0c2c0628214802b0004006829300260a6c1ef8017014a0604aad8027006e017a009c3df000f003400082930006003c14d8005002210a40e7905f026a00ec47d4003801e003400082930536107420f8003000e002400980150202002caad801f00bd005600680010526) (ReplayFast.packedGroup 3 0x4057800502c609dc10982dd01d20c1a006c00d0016076a006c23d0006095407b8001000a083c052827f015e05a40898251000202bc074836d2266090a002c001001a003c0578011001608f40ed8255000a0914074824300de0b72008c00d04a1003e07b800d800202bc005800d001e044c10f400d801e044c0f78011001e00340f1860302260a743bf882104420fbc06e40118606003e00681e313ce1d543ab87270db60a842f280c3081500360598169022613743ea812c8013128ca7e4007818601c49e18701009900162db80038002000c057823d048206cc57287550e4e028421d80d0800700040018113015d)) (q (ReplayFast.packedGroup 2 0xa2c2e880e90ad6364a003c001001a02bc0618005000e0a0c13482b5014a10f410e830f051603a404c91ae800f0034005800f014a001c000800f014a02bc14781dd04820b74074830e800f0c3c00080af0186003c052800901d24b8c10a823b000e048a004c001015e4b8c04487250e22547400481ac801f) (q (ReplayFast.packedGroup 1 0x2bc06180050006001c1e2800925c601bc13180a504ca07741878001015e03a409681e31665002600080af0186001414182690416029410e830f0ace) (ReplayFast.packedGroup 0 0x1001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31924 : (runProg 6 (evenMask 217) (s31924,get4 s31924 0) p31924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h68 h76 h84 h90 h91 h93 h100 h102 h107 h112 h114 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4162 u84 84) u112 112),Z7584,(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R (R Z5008 u14 14) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2136,(R (R Z5691 u100 100) u112 112),Z2136,Z2136⟩,⟨(R u57 Z3021 57),(R (R Z6769 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4562 u112 112),(R Z7794 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u32 32),(R (R Z5138 u84 84) u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2325,(R Z5778 u114 114),Z2325,Z2325⟩,⟨Z3380,(R Z6877 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4745 u14 14) u76 76) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1666 1),(R (R Z5264 u22 22) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z5868,Z2613,Z2613⟩,⟨Z3658,Z7121,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z707 7),(R Z4879 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1921 u102 102),(R Z5616 u32 32),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2839,Z6418,Z2839,Z2839⟩,⟨Z3831,(R Z7390 u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4235 u22 22),(R Z7616 u52 52),(R u65 Z23 65)⟩,⟨Z1056,(R Z5032 u14 14),Z1056,Z1056⟩,⟨Z2180,(R Z5713 u102 102),Z2180,Z2180⟩,⟨Z3106,(R Z6801 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z305 7),(R Z4619 u107 107),(R Z7821 u52 52),(R u7 Z305 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5159 u84 84) u107 107) u114 114),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2402,(R (R Z5804 u107 107) u114 114),Z2402,Z2402⟩,⟨Z3441,Z6894,Z3441,Z3441⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4771 u22 22) u32 32) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1726,(R (R Z5284 u22 22) u107 107),Z1726,Z1726⟩,⟨Z2658,Z6030,Z2658,Z2658⟩,⟨Z3708,(R Z7165 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1987 7),(R (R (R Z5632 u32 32) u112 112) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,(R Z6526 u52 52),Z2863,Z2863⟩,⟨Z3882,(R Z7442 u52 52),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4447 u32 32) u114 114),Z7707,(R u1 Z40 1)⟩,⟨(R Z1124 u94 94),(R Z5056 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2244,(R (R Z5734 u102 102) u112 112),Z2244,Z2244⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6835 u68 68),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4659 u112 112),(R Z7848 u52 52),(R u71 Z327 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5181 u84 84) u114 114),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z5823 u114 114),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3512,Z6976,Z3512,Z3512⟩⟩,⟨⟨Z555,(R (R Z4837 u32 32) u76 76),Z555,Z555⟩,⟨Z1788,(R Z5305 u22 22),Z1788,Z1788⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6130 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3758,Z7211,Z3758,Z3758⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z4929 u14 14) u22 22),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u71 Z2023 71),(R Z5649 u32 32),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6638,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7498,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4500 u100 100),(R Z7747 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5118 u32 32) u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2260,(R (R Z5754 u107 107) u112 112),Z2260,Z2260⟩,⟨Z3327,(R Z6857 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z343 7),Z4703,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5245 u22 22) u32 32),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u57 Z2515 57),(R Z5847 u112 112),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3610,Z7046,Z3610,Z3610⟩⟩,⟨⟨Z647,(R (R Z4857 u76 76) u102 102),Z647,Z647⟩,⟨Z1831,(R (R Z5597 u32 32) u100 100),Z1831,Z1831⟩,⟨(R Z2771 u125 125),Z6294,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3801,Z7283,Z3801,Z3801⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z4989 u14 14) u32 32),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5670 u100 100),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u57 Z2945 57),(R Z6741 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4082 u14 14),Z7543,(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4176 u84 84),(R Z7590 u28 28),(R u1 Z7 1)⟩,⟨Z982,(R (R Z5014 u14 14) u112 112),Z982,Z982⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5696 u100 100) u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),(R Z6780 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4573,(R Z7801 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,(R (R Z5144 u84 84) u102 102),Z1222,Z1222⟩,⟨Z2334,(R (R Z5790 u107 107) u114 114),Z2334,Z2334⟩,⟨Z3386,(R (R Z6881 u52 52) u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4750 u14 14) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1692 65),(R (R Z5270 u22 22) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),Z5872,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3670,(R Z7133 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4886 u76 76) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1928,(R (R Z5620 u32 32) u107 107),Z1928,Z1928⟩,⟨Z2849,Z6434,Z2849,Z2849⟩,⟨Z3854,(R Z7401 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4251 u22 22),(R Z7630 u52 52),(R u65 Z28 65)⟩,⟨Z1072,(R (R Z5039 u14 14) u112 112),Z1072,Z1072⟩,⟨Z2187,(R (R (R Z5718 u102 102) u107 107) u112 112),Z2187,Z2187⟩,⟨(R Z3119 u128 128),(R (R Z6808 u28 28) u68 68),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4631,Z7826,(R u7 Z314 7)⟩,⟨(R u91 Z1376 91),(R Z5168 u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2409,(R Z5808 u107 107),Z2409,Z2409⟩,⟨Z3447,Z6898,Z3447,Z3447⟩⟩,⟨⟨Z500,(R (R Z4782 u22 22) u76 76),Z500,Z500⟩,⟨Z1735,(R Z5288 u22 22),Z1735,Z1735⟩,⟨Z2663,Z6058,Z2663,Z2663⟩,⟨Z3715,Z7188,Z3715,Z3715⟩⟩,⟨⟨Z758,(R (R (R Z4912 u14 14) u84 84) u107 107),Z758,Z758⟩,⟨(R u7 Z1995 7),(R (R Z5636 u32 32) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2868,(R Z6554 u28 28),Z2868,Z2868⟩,⟨(R Z3899 u14 14),(R Z7472 u52 52),(R Z3899 u14 14),(R Z3899 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4458 u32 32),(R Z7716 u52 52),(R u1 Z45 1)⟩,⟨Z1129,(R (R (R Z5064 u22 22) u84 84) u107 107),Z1129,Z1129⟩,⟨Z2248,(R (R Z5738 u102 102) u114 114),Z2248,Z2248⟩,⟨Z3257,(R (R Z6841 u28 28) u68 68),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z331 71),(R Z4668 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5190 u84 84),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2459,(R Z5827 u114 114),Z2459,Z2459⟩,⟨Z3524,(R Z6998 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z564,(R (R (R Z4842 u76 76) u100 100) u112 112),Z564,Z564⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5310 u22 22),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2745 u61 61),Z6166,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3762,Z7223,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4935 u14 14) u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2033,(R (R (R Z5654 u100 100) u102 102) u107 107),Z2033,Z2033⟩,⟨Z2914,Z6674,Z2914,Z2914⟩,⟨(R (R Z4026 u76 76) u114 114),Z7518,(R (R Z4026 u76 76) u114 114),(R (R Z4026 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨Z155,(R Z4523 u102 102),(R Z7751 u28 28),Z155⟩,⟨(R u71 Z1169 71),(R (R Z5123 u32 32) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R Z5759 u107 107),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3341,(R (R Z6861 u52 52) u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z364 71),Z4715,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1595 93),(R (R (R Z5249 u22 22) u100 100) u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2522 57),(R Z5852 u112 112),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3620,(R Z7051 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z683,(R (R Z4861 u76 76) u112 112),Z683,Z683⟩,⟨(R Z1844 u52 52),(R (R (R Z5601 u32 32) u102 102) u112 112),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2821 u102 102) u114 114),Z6358,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,⟨Z3808,(R Z7288 u52 52),Z3808,Z3808⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z4993 u14 14) u100 100) u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R Z5675 u100 100) u107 107),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u121 Z2949 121),(R Z6749 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4095 u14 14) u112 112),(R Z7550 u52 52),(R (R Z4095 u14 14) u112 112),(R (R Z4095 u14 14) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4187 u84 84),(R Z7594 u28 28),(R u1 Z15 1)⟩,⟨Z1023,(R Z5018 u14 14),Z1023,Z1023⟩,⟨Z2164,(R Z5701 u100 100),Z2164,Z2164⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6788 u68 68),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4590 u107 107),Z7808,(R Z269 u14 14)⟩,⟨(R Z1229 u84 84),(R Z5149 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2344 u125 125),(R (R (R Z5796 u107 107) u112 112) u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3415,Z6886,Z3415,Z3415⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z4758 u76 76) u84 84),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u65 Z1700 65),(R Z5275 u22 22),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,(R Z5986 u68 68),Z2644,Z2644⟩,⟨Z3675,Z7148,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4891 u76 76) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1946 u46 46),(R (R Z5624 u32 32) u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2853,(R Z6454 u28 28),Z2853,Z2853⟩,⟨Z3861,Z7408,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4427 u32 32) u102 102),Z7669,(R u65 Z32 65)⟩,⟨Z1108,(R (R Z5044 u14 14) u114 114),Z1108,Z1108⟩,⟨Z2198,(R (R Z5722 u102 102) u107 107),Z2198,Z2198⟩,⟨(R u126 Z3205 126),(R Z6814 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4643,(R Z7832 u52 52),(R u71 Z318 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R (R Z5172 u84 84) u112 112) u114 114),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2420,(R Z5812 u107 107),Z2420,Z2420⟩,⟨Z3472,Z6924,Z3472,Z3472⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4829 u32 32) u76 76) u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5293 u22 22) u112 112),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6078,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3735,Z7198,Z3735,Z3735⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4917 u14 14) u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u71 Z2010 71),(R (R Z5640 u32 32) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2875,Z6598,Z2875,Z2875⟩,⟨(R (R Z3975 u14 14) u76 76),(R Z7481 u52 52),(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4467 u32 32),(R Z7730 u52 52),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R (R Z5068 u22 22) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2252,(R (R Z5742 u102 102) u114 114),Z2252,Z2252⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z6845 u28 28) u68 68),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4679 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R Z5237 u22 22) u32 32),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5834,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3547,Z7024,Z3547,Z3547⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z4847 u76 76) u100 100),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R Z1817 u107 107),(R (R (R Z5589 u32 32) u100 100) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2757,Z6202,Z2757,Z2757⟩,⟨Z3778,(R Z7250 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4981 u14 14) u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2045,(R (R Z5660 u100 100) u102 102),Z2045,Z2045⟩,⟨(R Z2925 u128 128),(R Z6710 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R Z4042 u76 76),(R Z7526 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨Z161,(R Z4539 u102 102),(R Z7756 u28 28),Z161⟩,⟨(R u71 Z1175 71),(R (R (R Z5127 u84 84) u100 100) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z5768 u112 112) u114 114),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3355,(R Z6866 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R Z386 u68 68),Z4727,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1649,(R (R Z5255 u22 22) u100 100),Z1649,Z1649⟩,⟨(R u121 Z2550 121),(R Z5858 u114 114),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3642,(R Z7080 u52 52),Z3642,Z3642⟩⟩,⟨⟨Z691,(R Z4867 u76 76),Z691,Z691⟩,⟨Z1894,(R (R Z5605 u32 32) u102 102),Z1894,Z1894⟩,⟨Z2828,Z6374,Z2828,Z2828⟩,⟨Z3823,Z7337,Z3823,Z3823⟩⟩,⟨⟨Z917,(R (R Z4997 u14 14) u100 100),Z917,Z917⟩,⟨(R u57 Z2095 57),(R (R Z5679 u100 100) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4107 u14 14),Z7560,(R Z4107 u14 14),(R Z4107 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4215 u22 22),Z7607,(R u65 Z19 65)⟩,⟨(R Z1049 u29 29),(R (R Z5024 u14 14) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2171,(R Z5705 u100 100),Z2171,Z2171⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6793 u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4603 u107 107),(R Z7813 u52 52),(R Z295 u102 102)⟩,⟨(R Z1234 u84 84),(R Z5154 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u126 Z2380 126),(R (R Z5800 u107 107) u112 112),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z6890,Z3427,Z3427⟩⟩,⟨⟨Z484,(R (R Z4764 u76 76) u84 84),Z484,Z484⟩,⟨Z1706,(R (R (R Z5279 u22 22) u107 107) u114 114),Z1706,Z1706⟩,⟨Z2648,(R Z6010 u68 68),Z2648,Z2648⟩,⟨Z3691,(R Z7156 u52 52),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z739 71),(R Z4900 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1977,(R Z5628 u32 32),Z1977,Z1977⟩,⟨Z2857,Z6502,Z2857,Z2857⟩,⟨Z3868,Z7418,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4439 u32 32),(R Z7692 u28 28),(R u1 Z36 1)⟩,⟨Z1115,(R Z5051 u14 14),Z1115,Z1115⟩,⟨Z2210,(R (R Z5726 u102 102) u114 114),Z2210,Z2210⟩,⟨Z3231,(R Z6830 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4650 u112 112) u114 114),(R Z7838 u52 52),(R u71 Z322 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5177 u84 84) u112 112),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2441,(R Z5818 u112 112),Z2441,Z2441⟩,⟨Z3503,Z6934,Z3503,Z3503⟩⟩,⟨⟨Z548,(R (R Z4833 u32 32) u76 76),Z548,Z548⟩,⟨Z1771,(R (R Z5299 u22 22) u114 114),Z1771,Z1771⟩,⟨(R (R Z2717 u84 84) u100 100),Z6098,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3753,Z7202,Z3753,Z3753⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4925 u14 14) u22 22) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2018 71),(R Z5645 u32 32),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,Z6614,Z2888,Z2888⟩,⟨(R (R Z3997 u32 32) u76 76),(R Z7486 u52 52),(R (R Z3997 u32 32) u76 76),(R (R Z3997 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R Z4482 u100 100),(R Z7743 u28 28),Z88⟩,⟨(R u7 Z1146 7),(R (R Z5072 u22 22) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2256,(R Z5750 u102 102),Z2256,Z2256⟩,⟨Z3321,(R Z6852 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z339 7),(R Z4689 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1583 93),(R (R (R Z5241 u22 22) u32 32) u114 114),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5840 u112 112) u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3569,Z7031,Z3569,Z3569⟩⟩,⟨⟨Z632,(R (R (R Z4852 u76 76) u102 102) u112 112),Z632,Z632⟩,⟨Z1823,(R (R Z5593 u32 32) u100 100),Z1823,Z1823⟩,⟨(R Z2766 u125 125),Z6230,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3784,Z7267,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4985 u14 14) u32 32) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2052,(R (R Z5665 u100 100) u112 112),Z2052,Z2052⟩,⟨(R Z2930 u128 128),(R Z6731 u68 68),(R Z2930 u128 128),(R Z2930 u128 128)⟩,⟨(R (R Z4071 u14 14) u32 32),Z7536,(R (R Z4071 u14 14) u32 32),(R (R Z4071 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨Z166,(R Z4551 u102 102),(R Z7762 u28 28),Z166⟩,⟨Z1201,(R (R Z5134 u84 84) u100 100),Z1201,Z1201⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5773 u112 112),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,(R (R Z6872 u52 52) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5259 u22 22) u102 102) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5862 u114 114),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3649,Z7090,Z3649,Z3649⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4874 u76 76) u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1911,(R (R Z5611 u32 32) u114 114),Z1911,Z1911⟩,⟨Z2833,Z6398,Z2833,Z2833⟩,⟨Z3827,(R Z7357 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z940,(R (R Z5002 u14 14) u102 102),Z940,Z940⟩,⟨(R u121 Z2119 121),(R Z5685 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6760 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4139 u32 32) u84 84),(R Z7566 u52 52),(R (R Z4139 u32 32) u84 84),(R (R Z4139 u32 32) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4163 u84 84) u112 112),(R Z7586 u52 52),(R u1 Z4 1)⟩,⟨Z971,(R (R Z5009 u14 14) u102 102),Z971,Z971⟩,⟨Z2145,(R (R Z5692 u100 100) u112 112),Z2145,Z2145⟩,⟨(R u57 Z3029 57),(R Z6774 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4563 u112 112),Z7798,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,(R (R Z5140 u84 84) u102 102),Z1210,Z1210⟩,⟨Z2328,Z5783,Z2328,Z2328⟩,⟨Z3382,(R Z6878 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4746 u14 14) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1672 1),(R (R Z5266 u22 22) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2625,Z5869,Z2625,Z2625⟩,⟨Z3661,Z7123,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z710 7),(R Z4881 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1922 u102 102),(R (R Z5617 u32 32) u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2842,Z6422,Z2842,Z2842⟩,⟨Z3833,(R Z7393 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4239 u22 22),Z7623,(R u65 Z25 65)⟩,⟨(R u93 Z1058 93),(R Z5034 u14 14),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2183,(R Z5714 u102 102),Z2183,Z2183⟩,⟨Z3107,(R Z6802 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z309 7),(R Z4623 u112 112),Z7823,(R u7 Z309 7)⟩,⟨(R u91 Z1372 91),(R (R Z5160 u84 84) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2404,(R (R Z5805 u107 107) u114 114),Z2404,Z2404⟩,⟨Z3443,Z6895,Z3443,Z3443⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4775 u22 22) u76 76) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1729,(R (R Z5285 u22 22) u112 112),Z1729,Z1729⟩,⟨Z2660,Z6038,Z2660,Z2660⟩,⟨Z3710,Z7167,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4909 u14 14) u84 84) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1990 7),(R (R Z5633 u32 32) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,(R Z6538 u28 28),Z2864,Z2864⟩,⟨Z3883,(R Z7446 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4450 u32 32),Z7708,(R u1 Z41 1)⟩,⟨(R Z1126 u94 94),(R (R (R Z5060 u22 22) u32 32) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2245,(R (R Z5735 u102 102) u112 112),Z2245,Z2245⟩,⟨Z3254,(R (R Z6837 u52 52) u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z328 71),(R Z4662 u112 112),(R Z7849 u52 52),(R u71 Z328 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5182 u84 84) u114 114),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2451 u112 112),(R Z5824 u114 114),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3517,Z6977,Z3517,Z3517⟩⟩,⟨⟨Z557,(R (R (R Z4838 u76 76) u100 100) u102 102),Z557,Z557⟩,⟨Z1790,(R Z5306 u22 22),Z1790,Z1790⟩,⟨(R (R Z2741 u54 54) u61 61),Z6142,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3759,Z7212,Z3759,Z3759⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4931 u14 14) u22 22) u114 114),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2024,(R Z5650 u32 32),Z2024,Z2024⟩,⟨Z2905,(R Z6646 u52 52),Z2905,Z2905⟩,⟨(R Z4018 u76 76),(R Z7499 u52 52),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4503 u100 100),(R Z7748 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5119 u32 32) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2261,(R (R Z5755 u107 107) u114 114),Z2261,Z2261⟩,⟨Z3328,(R Z6858 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),Z4707,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5246 u22 22) u32 32),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u57 Z2516 57),(R Z5848 u112 112),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3611,Z7048,Z3611,Z3611⟩⟩,⟨⟨Z679,(R (R Z4858 u76 76) u102 102),Z679,Z679⟩,⟨Z1833,(R (R Z5598 u32 32) u102 102),Z1833,Z1833⟩,⟨(R u126 Z2800 126),(R Z6310 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3803,Z7284,Z3803,Z3803⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4990 u14 14) u32 32),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5672 u100 100) u107 107),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z2946 57),(R Z6743 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4083 u14 14),Z7547,(R Z4083 u14 14),(R Z4083 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4180 u84 84),(R Z7591 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5015 u14 14) u114 114),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5697 u100 100) u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z6782 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4575,Z7803,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1223,(R (R Z5145 u84 84) u102 102),Z1223,Z1223⟩,⟨Z2336,(R Z5791 u107 107),Z2336,Z2336⟩,⟨Z3388,(R (R Z6883 u52 52) u68 68),Z3388,Z3388⟩⟩,⟨⟨(R Z436 u89 89),(R (R (R Z4751 u22 22) u76 76) u84 84),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u65 Z1694 65),(R (R Z5271 u22 22) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,(R Z5954 u68 68),Z2640,Z2640⟩,⟨Z3671,(R Z7134 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4887 u76 76) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,(R (R Z5621 u32 32) u107 107),Z1931,Z1931⟩,⟨Z2850,Z6438,Z2850,Z2850⟩,⟨Z3858,Z7402,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4421 u32 32) u100 100),Z7662,(R u65 Z29 65)⟩,⟨Z1103,(R (R Z5040 u14 14) u112 112),Z1103,Z1103⟩,⟨Z2188,(R (R (R Z5719 u102 102) u107 107) u114 114),Z2188,Z2188⟩,⟨(R Z3120 u128 128),(R Z6810 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4634,Z7827,(R u7 Z315 7)⟩,⟨(R u91 Z1384 91),(R Z5169 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2411,(R Z5809 u107 107),Z2411,Z2411⟩,⟨Z3449,(R Z6899 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4826 u32 32) u76 76) u100 100),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5290 u22 22),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2664,(R Z6062 u28 28),Z2664,Z2664⟩,⟨Z3716,Z7191,Z3716,Z3716⟩⟩,⟨⟨Z765,(R (R Z4913 u14 14) u84 84),Z765,Z765⟩,⟨(R u7 Z1996 7),(R (R Z5637 u32 32) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2872,(R Z6558 u28 28),Z2872,Z2872⟩,⟨(R Z3903 u84 84),Z7475,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4459 u32 32),Z7723,(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R (R Z5065 u22 22) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2249,(R (R Z5739 u102 102) u114 114),Z2249,Z2249⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z6842 u28 28) u68 68),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4670 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1553,(R Z5191 u84 84),Z1553,Z1553⟩,⟨Z2461,Z5828,Z2461,Z2461⟩,⟨Z3525,Z7003,Z3525,Z3525⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4843 u76 76) u100 100) u114 114),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1814 u100 100),(R Z5312 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2746,Z6182,Z2746,Z2746⟩,⟨Z3763,Z7224,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4936 u14 14) u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2041,(R (R (R Z5656 u100 100) u102 102) u112 112),Z2041,Z2041⟩,⟨Z2916,(R Z6682 u52 52),Z2916,Z2916⟩,⟨(R Z4030 u76 76),(R Z7520 u52 52),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4526 u102 102) u112 112),(R (R Z7752 u28 28) u52 52),Z157⟩,⟨(R u71 Z1171 71),(R (R Z5124 u32 32) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z5762 u114 114),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3351,(R Z6862 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z368 71),Z4717,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1597 91),(R (R Z5250 u22 22) u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2544 121),(R Z5855 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3632,(R Z7072 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z685,(R (R Z4862 u76 76) u114 114),Z685,Z685⟩,⟨Z1871,(R (R (R Z5602 u32 32) u102 102) u114 114),Z1871,Z1871⟩,⟨Z2825,(R Z6362 u28 28),Z2825,Z2825⟩,⟨Z3818,Z7289,Z3818,Z3818⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4994 u14 14) u100 100),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2083,(R (R Z5676 u100 100) u107 107),Z2083,Z2083⟩,⟨(R u121 Z2951 121),(R Z6750 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4097 u14 14) u114 114),Z7557,(R (R Z4097 u14 14) u114 114),(R (R Z4097 u14 14) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4203 u22 22) u32 32),(R (R Z7595 u28 28) u52 52),(R u1 Z16 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5019 u14 14),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2166,(R Z5702 u100 100),Z2166,Z2166⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6789 u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4594 u107 107) u112 112),Z7809,(R Z270 u22 22)⟩,⟨(R Z1230 u84 84),(R (R Z5150 u84 84) u112 112),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2345 u125 125),(R (R Z5797 u107 107) u112 112),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3422,Z6887,Z3422,Z3422⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4760 u76 76) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1701 65),(R Z5276 u22 22),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R (R Z5990 u28 28) u68 68),Z2645,Z2645⟩,⟨Z3677,Z7153,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4892 u76 76) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5625 u32 32) u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2854,Z6462,Z2854,Z2854⟩,⟨Z3862,Z7410,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4431 u32 32),(R Z7671 u52 52),(R u65 Z33 65)⟩,⟨Z1109,(R (R Z5045 u14 14) u114 114),Z1109,Z1109⟩,⟨Z2204,(R (R Z5723 u102 102) u107 107),Z2204,Z2204⟩,⟨(R u126 Z3207 126),(R (R Z6816 u52 52) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4646,Z7833,(R u71 Z319 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5174 u84 84) u112 112),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2423,(R Z5815 u107 107),Z2423,Z2423⟩,⟨Z3498,Z6925,Z3498,Z3498⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4830 u32 32) u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5294 u22 22) u112 112),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2714 u84 84) u114 114),Z6082,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3737,Z7199,Z3737,Z3737⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4918 u14 14) u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u71 Z2012 71),(R (R Z5641 u32 32) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2876,Z6602,Z2876,Z2876⟩,⟨(R (R Z3978 u76 76) u84 84),Z7483,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4477 u100 100) u107 107),(R Z7732 u52 52),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R (R Z5069 u22 22) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,(R Z5745 u102 102),Z2253,Z2253⟩,⟨Z3317,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z336 7),(R Z4681 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5835,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3550,Z7026,Z3550,Z3550⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4848 u76 76) u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1819,(R (R Z5590 u32 32) u100 100),Z1819,Z1819⟩,⟨Z2758,Z6206,Z2758,Z2758⟩,⟨Z3780,(R Z7252 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4982 u14 14) u32 32) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2046,(R (R Z5661 u100 100) u102 102),Z2046,Z2046⟩,⟨(R Z2926 u128 128),(R Z6713 u68 68),(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨(R Z4043 u76 76),(R Z7528 u28 28),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨Z162,(R Z4543 u102 102),(R Z7759 u28 28),Z162⟩,⟨Z1177,(R (R Z5128 u84 84) u100 100),Z1177,Z1177⟩,⟨Z2295,(R Z5770 u112 112),Z2295,Z2295⟩,⟨Z3357,(R (R Z6867 u52 52) u68 68),Z3357,Z3357⟩⟩,⟨⟨Z387,Z4730,Z387,Z387⟩,⟨(R Z1653 u94 94),(R (R Z5256 u22 22) u100 100),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2551 121),(R Z5859 u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3644,(R Z7085 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z693,(R (R Z4868 u76 76) u107 107),Z693,Z693⟩,⟨Z1897,(R (R Z5606 u32 32) u102 102),Z1897,Z1897⟩,⟨Z2829,Z6382,Z2829,Z2829⟩,⟨Z3824,Z7338,Z3824,Z3824⟩⟩,⟨⟨Z921,(R (R Z4998 u14 14) u100 100),Z921,Z921⟩,⟨(R u57 Z2099 57),(R (R Z5680 u100 100) u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),(R Z6756 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4115 u14 14),Z7561,(R Z4115 u14 14),(R Z4115 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4223 u22 22),Z7608,(R u65 Z20 65)⟩,⟨(R u93 Z1051 93),(R (R Z5025 u14 14) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2173,(R Z5706 u100 100),Z2173,Z2173⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6796 u28 28) u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4607 u107 107),Z7814,(R Z296 u102 102)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5155 u84 84),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u126 Z2384 126),(R (R Z5801 u107 107) u112 112),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3428,(R Z6891 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4765 u76 76) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1712,(R (R Z5280 u22 22) u107 107),Z1712,Z1712⟩,⟨Z2649,(R Z6014 u68 68),Z2649,Z2649⟩,⟨Z3694,Z7158,Z3694,Z3694⟩⟩,⟨⟨(R u71 Z740 71),(R Z4901 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1981 7),(R Z5629 u32 32),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2859,Z6506,Z2859,Z2859⟩,⟨Z3875,Z7419,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4442 u32 32) u112 112),(R (R Z7695 u28 28) u52 52),(R u1 Z37 1)⟩,⟨Z1118,(R Z5052 u14 14),Z1118,Z1118⟩,⟨Z2212,(R Z5728 u102 102),Z2212,Z2212⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6831 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4651 u112 112) u114 114),Z7843,(R u71 Z324 71)⟩,⟨(R u91 Z1427 91),(R (R Z5178 u84 84) u114 114),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,(R Z5819 u112 112),Z2443,Z2443⟩,⟨Z3505,Z6940,Z3505,Z3505⟩⟩,⟨⟨Z550,(R (R Z4834 u32 32) u76 76),Z550,Z550⟩,⟨Z1773,(R (R Z5301 u22 22) u114 114),Z1773,Z1773⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z6114,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,⟨Z3754,Z7204,Z3754,Z3754⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R (R Z4926 u14 14) u22 22) u102 102),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u71 Z2019 71),(R Z5646 u32 32),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6622 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R Z3998 u32 32) u76 76),(R Z7491 u28 28),(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4486 u100 100) u112 112),(R Z7744 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5115 u32 32) u84 84) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2257,(R Z5751 u102 102),Z2257,Z2257⟩,⟨Z3322,(R (R Z6854 u52 52) u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z340 7),(R Z4691 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1586 91),(R (R Z5242 u22 22) u32 32),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2507,(R (R Z5841 u112 112) u114 114),Z2507,Z2507⟩,⟨Z3570,(R Z7034 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4853 u76 76) u102 102) u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1825,(R (R Z5594 u32 32) u100 100),Z1825,Z1825⟩,⟨(R Z2767 u125 125),Z6246,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3786,Z7273,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4986 u14 14) u32 32),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2053,(R (R Z5666 u100 100) u114 114),Z2053,Z2053⟩,⟨(R u57 Z2939 57),(R Z6733 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4075 u14 14) u100 100),(R Z7537 u52 52),(R (R Z4075 u14 14) u100 100),(R (R Z4075 u14 14) u100 100)⟩⟩⟩,⟨⟨⟨Z194,(R Z4554 u107 107),(R Z7763 u28 28),Z194⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5135 u84 84) u100 100),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5775 u114 114),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3375,(R Z6874 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5260 u22 22) u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5864,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3651,(R Z7097 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4875 u76 76) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1914,(R Z5612 u32 32),Z1914,Z1914⟩,⟨Z2834,Z6402,Z2834,Z2834⟩,⟨Z3828,Z7372,Z3828,Z3828⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5005 u14 14) u102 102) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u121 Z2126 121),(R Z5686 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,(R Z6761 u68 68),Z3018,Z3018⟩,⟨(R (R Z4145 u84 84) u102 102),(R Z7568 u28 28),(R (R Z4145 u84 84) u102 102),(R (R Z4145 u84 84) u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4165 u84 84) u114 114),(R Z7588 u28 28),(R u1 Z5 1)⟩,⟨Z973,(R (R Z5010 u14 14) u102 102),Z973,Z973⟩,⟨Z2151,(R (R Z5694 u100 100) u114 114),Z2151,Z2151⟩,⟨(R u57 Z3030 57),(R (R Z6777 u52 52) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4564 u112 112),Z7799,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1212,(R (R (R Z5141 u84 84) u102 102) u112 112),Z1212,Z1212⟩,⟨Z2330,Z5785,Z2330,Z2330⟩,⟨Z3384,(R (R Z6879 u52 52) u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4747 u14 14) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1675 1),(R (R Z5267 u22 22) u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,Z5870,Z2632,Z2632⟩,⟨Z3663,(R Z7126 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z713 7),(R Z4882 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1923,(R (R (R Z5618 u32 32) u107 107) u112 112),Z1923,Z1923⟩,⟨Z2843,Z6426,Z2843,Z2843⟩,⟨Z3837,Z7398,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4243 u22 22),Z7624,(R u65 Z26 65)⟩,⟨(R u93 Z1064 93),(R (R (R Z5036 u14 14) u112 112) u114 114),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2185,(R Z5715 u102 102),Z2185,Z2185⟩,⟨Z3117,(R Z6803 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z310 7),(R Z4628 u114 114),Z7824,(R u7 Z310 7)⟩,⟨(R u91 Z1373 91),(R (R Z5162 u84 84) u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2407,(R (R Z5806 u107 107) u114 114),Z2407,Z2407⟩,⟨Z3445,Z6896,Z3445,Z3445⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4778 u22 22) u76 76) u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1731,(R (R Z5286 u22 22) u114 114),Z1731,Z1731⟩,⟨Z2661,Z6042,Z2661,Z2661⟩,⟨Z3712,(R Z7170 u52 52),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4910 u14 14) u84 84) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1992 7),(R (R Z5634 u32 32) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2865,(R Z6546 u28 28),Z2865,Z2865⟩,⟨Z3884,(R Z7448 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4451 u32 32),Z7713,(R u1 Z42 1)⟩,⟨(R Z1127 u94 94),(R (R (R Z5062 u22 22) u84 84) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2246,(R (R Z5736 u102 102) u112 112),Z2246,Z2246⟩,⟨Z3255,(R Z6838 u68 68),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z329 71),(R Z4666 u112 112),(R Z7852 u52 52),(R u71 Z329 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5187 u84 84),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z5825 u114 114),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3519,Z6979,Z3519,Z3519⟩⟩,⟨⟨Z559,(R (R Z4839 u76 76) u100 100),Z559,Z559⟩,⟨Z1791,(R Z5308 u22 22),Z1791,Z1791⟩,⟨(R (R Z2743 u54 54) u61 61),Z6150,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3760,Z7216,Z3760,Z3760⟩⟩,⟨⟨Z811,(R (R Z4932 u14 14) u22 22),Z811,Z811⟩,⟨Z2030,(R Z5652 u32 32),Z2030,Z2030⟩,⟨Z2910,Z6650,Z2910,Z2910⟩,⟨(R (R Z4022 u76 76) u112 112),(R Z7512 u28 28),(R (R Z4022 u76 76) u112 112),(R (R Z4022 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4506 u100 100),(R Z7749 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5120 u32 32) u84 84) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2262,(R Z5756 u107 107),Z2262,Z2262⟩,⟨Z3335,(R Z6859 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z362 71),Z4711,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R (R Z5247 u22 22) u100 100) u102 102),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u57 Z2518 57),(R Z5849 u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3612,Z7049,Z3612,Z3612⟩⟩,⟨⟨Z680,(R (R Z4859 u76 76) u107 107),Z680,Z680⟩,⟨Z1836,(R (R (R Z5599 u32 32) u102 102) u107 107),Z1836,Z1836⟩,⟨(R u126 Z2807 126),Z6318,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3805,(R Z7285 u52 52),Z3805,Z3805⟩⟩,⟨⟨(R u26 Z884 26),(R (R (R Z4991 u14 14) u100 100) u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R (R Z5673 u100 100) u107 107) u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u57 Z2947 57),(R Z6744 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4086 u14 14) u107 107),Z7548,(R (R Z4086 u14 14) u107 107),(R (R Z4086 u14 14) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4182 u84 84),(R Z7592 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5016 u14 14),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5698 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6783 u28 28) u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z247,Z4583,Z7804,Z247⟩,⟨Z1224,(R (R Z5146 u84 84) u102 102),Z1224,Z1224⟩,⟨Z2339,(R Z5794 u107 107),Z2339,Z2339⟩,⟨Z3390,Z6884,Z3390,Z3390⟩⟩,⟨⟨Z440,(R (R (R Z4755 u32 32) u76 76) u84 84),Z440,Z440⟩,⟨(R u65 Z1695 65),(R Z5272 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,(R Z5974 u68 68),Z2642,Z2642⟩,⟨Z3672,Z7145,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4888 u76 76) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1937,(R (R Z5622 u32 32) u107 107),Z1937,Z1937⟩,⟨Z2851,(R Z6442 u52 52),Z2851,Z2851⟩,⟨Z3859,Z7404,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4422 u32 32) u100 100),Z7663,(R u65 Z30 65)⟩,⟨Z1105,(R (R Z5041 u14 14) u112 112),Z1105,Z1105⟩,⟨Z2194,(R (R Z5720 u102 102) u107 107),Z2194,Z2194⟩,⟨(R Z3123 u128 128),(R Z6811 u68 68),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4635,(R Z7828 u52 52),(R u7 Z316 7)⟩,⟨(R u91 Z1386 91),(R Z5170 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2413,(R Z5810 u107 107),Z2413,Z2413⟩,⟨Z3469,Z6900,Z3469,Z3469⟩⟩,⟨⟨Z515,(R (R (R Z4827 u32 32) u76 76) u102 102),Z515,Z515⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5291 u22 22),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2665,Z6070,Z2665,Z2665⟩,⟨Z3722,(R Z7192 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z776,(R (R (R Z4914 u14 14) u84 84) u112 112),Z776,Z776⟩,⟨(R u7 Z1997 7),(R (R Z5638 u32 32) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2873,(R (R Z6562 u28 28) u52 52),Z2873,Z2873⟩,⟨(R Z3939 u107 107),Z7476,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4462 u32 32),Z7724,(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5066 u22 22) u84 84) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2250,(R (R Z5740 u102 102) u114 114),Z2250,Z2250⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z6843 u28 28) u68 68),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4671 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1574 u27 27) u29 29) u32 32),(R (R (R Z5235 u22 22) u32 32) u100 100),(R (R (R Z1574 u27 27) u29 29) u32 32),(R (R (R Z1574 u27 27) u29 29) u32 32)⟩,⟨Z2463,Z5830,Z2463,Z2463⟩,⟨Z3545,Z7018,Z3545,Z3545⟩⟩,⟨⟨Z599,(R (R Z4845 u76 76) u100 100),Z599,Z599⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5587 u32 32) u100 100) u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2749,Z6190,Z2749,Z2749⟩,⟨Z3775,Z7244,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4979 u14 14) u32 32) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2042,(R (R (R Z5657 u100 100) u102 102) u114 114),Z2042,Z2042⟩,⟨Z2917,Z6686,Z2917,Z2917⟩,⟨(R Z4031 u76 76),(R Z7522 u28 28),(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4531 u102 102) u114 114),(R Z7753 u28 28),Z159⟩,⟨(R u71 Z1172 71),(R (R Z5125 u32 32) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5764,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3352,(R Z6864 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z369 71),Z4719,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1637,(R (R (R Z5252 u22 22) u100 100) u114 114),Z1637,Z1637⟩,⟨(R u121 Z2547 121),(R Z5856 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,Z7077,Z3633,Z3633⟩⟩,⟨⟨Z687,(R Z4864 u76 76),Z687,Z687⟩,⟨Z1879,(R (R Z5603 u32 32) u102 102),Z1879,Z1879⟩,⟨Z2826,Z6366,Z2826,Z2826⟩,⟨Z3821,(R Z7290 u52 52),Z3821,Z3821⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4995 u14 14) u100 100) u112 112),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u57 Z2086 57),(R (R Z5677 u100 100) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2952 121),(R Z6751 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4099 u14 14) u114 114),Z7558,(R (R Z4099 u14 14) u114 114),(R (R Z4099 u14 14) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4207 u22 22) u100 100),(R Z7596 u28 28),(R u1 Z17 1)⟩,⟨(R Z1046 u22 22),(R Z5020 u14 14),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2167,(R Z5703 u100 100),Z2167,Z2167⟩,⟨Z3071,(R (R Z6791 u52 52) u68 68),Z3071,Z3071⟩⟩,⟨⟨Z287,(R (R Z4598 u107 107) u114 114),(R Z7810 u52 52),Z287⟩,⟨(R Z1231 u84 84),(R (R Z5151 u84 84) u114 114),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2346 u125 125),(R (R Z5798 u107 107) u112 112),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,Z6888,Z3424,Z3424⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4761 u76 76) u84 84) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1703 65),(R (R Z5277 u22 22) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z5998 u68 68),Z2646,Z2646⟩,⟨Z3689,Z7154,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4893 u76 76) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5626 u32 32) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2855,Z6474,Z2855,Z2855⟩,⟨Z3863,Z7412,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4434 u32 32) u107 107),(R Z7685 u52 52),(R u65 Z34 65)⟩,⟨Z1112,(R (R Z5046 u14 14) u114 114),Z1112,Z1112⟩,⟨Z2207,(R (R Z5724 u102 102) u107 107),Z2207,Z2207⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6821 u68 68),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4647,(R Z7835 u52 52),(R u71 Z320 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5175 u84 84) u112 112),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2425,(R Z5816 u107 107),Z2425,Z2425⟩,⟨Z3500,Z6926,Z3500,Z3500⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4831 u32 32) u76 76) u112 112),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R Z5296 u22 22) u112 112),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z6090,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,⟨Z3738,(R Z7200 u52 52),Z3738,Z3738⟩⟩,⟨⟨Z787,(R (R Z4920 u14 14) u84 84),Z787,Z787⟩,⟨(R u71 Z2013 71),(R (R Z5642 u32 32) u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2877,Z6606,Z2877,Z2877⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7484 u52 52),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4478 u100 100) u107 107),(R Z7741 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R (R Z5070 u22 22) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,(R Z5747 u102 102),Z2254,Z2254⟩,⟨Z3318,(R (R Z6847 u28 28) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z337 7),(R Z4683 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1581 93),(R (R Z5239 u22 22) u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5837,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3564,Z7027,Z3564,Z3564⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4849 u76 76) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1820,(R (R (R Z5591 u32 32) u100 100) u112 112),Z1820,Z1820⟩,⟨Z2761,Z6214,Z2761,Z2761⟩,⟨Z3782,(R Z7253 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4983 u14 14) u32 32),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2047,(R (R Z5662 u100 100) u102 102),Z2047,Z2047⟩,⟨(R Z2928 u128 128),(R Z6725 u68 68),(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨(R Z4046 u76 76),(R (R Z7529 u28 28) u52 52),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4547 u102 102),(R Z7760 u28 28),Z163⟩,⟨Z1182,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1182,Z1182⟩,⟨Z2310,(R Z5771 u112 112),Z2310,Z2310⟩,⟨Z3359,(R Z6869 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),Z4731,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5257 u22 22) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2556 u114 114),(R Z5860 u114 114),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3645,Z7086,Z3645,Z3645⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4869 u76 76) u107 107) u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1908,(R (R Z5607 u32 32) u102 102),Z1908,Z1908⟩,⟨Z2830,Z6390,Z2830,Z2830⟩,⟨Z3825,(R Z7354 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z924,(R (R Z4999 u14 14) u100 100),Z924,Z924⟩,⟨(R u121 Z2115 121),(R (R Z5681 u100 100) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z6757 u68 68),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨(R Z4118 u14 14),(R Z7564 u52 52),(R Z4118 u14 14),(R Z4118 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4227 u22 22) u112 112),Z7613,(R u65 Z21 65)⟩,⟨Z1053,(R (R Z5027 u14 14) u107 107),Z1053,Z1053⟩,⟨Z2175,(R Z5707 u100 100),Z2175,Z2175⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6797 u68 68),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4614 u107 107),(R Z7815 u52 52),(R Z298 u102 102)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5156 u84 84),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u126 Z2393 126),(R (R Z5802 u107 107) u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3430,Z6892,Z3430,Z3430⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4766 u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1723,(R (R Z5281 u22 22) u107 107),Z1723,Z1723⟩,⟨Z2652,(R (R Z6022 u52 52) u68 68),Z2652,Z2652⟩,⟨Z3696,Z7163,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z742 71),(R Z4903 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1984 7),(R Z5630 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2860,Z6514,Z2860,Z2860⟩,⟨Z3880,Z7439,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4443 u32 32) u112 112),(R Z7703 u52 52),(R u1 Z38 1)⟩,⟨Z1121,(R Z5053 u14 14),Z1121,Z1121⟩,⟨Z2242,(R Z5730 u102 102),Z2242,Z2242⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6832 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4654 u112 112),(R Z7844 u52 52),(R u71 Z325 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5179 u84 84) u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z5821 u112 112),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3506,(R Z6944 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z551,(R (R Z4835 u32 32) u76 76),Z551,Z551⟩,⟨Z1779,(R (R Z5302 u22 22) u114 114),Z1779,Z1779⟩,⟨Z2719,Z6118,Z2719,Z2719⟩,⟨Z3756,(R Z7205 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z4927 u14 14) u22 22),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u71 Z2021 71),(R Z5647 u32 32),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6626,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7494,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4492 u100 100) u114 114),(R Z7745 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5116 u32 32) u84 84) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2258,(R Z5752 u102 102),Z2258,Z2258⟩,⟨Z3323,(R Z6855 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z341 7),Z4695,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1588,(R (R Z5243 u22 22) u32 32),Z1588,Z1588⟩,⟨(R u57 Z2509 57),(R (R Z5842 u112 112) u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3606,Z7038,Z3606,Z3606⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4855 u76 76) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1827,(R (R Z5595 u32 32) u100 100),Z1827,Z1827⟩,⟨(R Z2769 u125 125),(R Z6254 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3787,Z7274,Z3787,Z3787⟩⟩,⟨⟨(R Z859 u89 89),(R (R Z4987 u14 14) u32 32),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z2055,(R Z5667 u100 100),Z2055,Z2055⟩,⟨(R u57 Z2940 57),(R (R Z6738 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4078 u14 14) u102 102),Z7539,(R (R Z4078 u14 14) u102 102),(R (R Z4078 u14 14) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4558,(R Z7767 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u22 22),(R (R Z5136 u84 84) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5776 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3376,(R Z6875 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1659,(R (R (R Z5261 u22 22) u102 102) u112 112),Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),Z5865,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3653,Z7100,Z3653,Z3653⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4876 u76 76) u112 112),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1919 u102 102),(R Z5613 u32 32),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2836,Z6406,Z2836,Z2836⟩,⟨Z3829,(R Z7375 u52 52),Z3829,Z3829⟩⟩,⟨⟨(R Z943 u27 27),(R (R (R Z5006 u14 14) u102 102) u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u121 Z2128 121),(R (R (R Z5687 u100 100) u112 112) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),(R (R Z6762 u52 52) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4147 u84 84) u102 102),(R Z7578 u28 28),(R (R Z4147 u84 84) u102 102),(R (R Z4147 u84 84) u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4172 u84 84),(R Z7589 u28 28),(R u1 Z6 1)⟩,⟨Z976,(R (R Z5011 u14 14) u102 102),Z976,Z976⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5695 u100 100) u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R Z6779 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4571,Z7800,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1217,(R (R (R Z5142 u84 84) u102 102) u114 114),Z1217,Z1217⟩,⟨Z2332,Z5788,Z2332,Z2332⟩,⟨Z3385,(R Z6880 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4749 u14 14) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),(R (R Z5268 u22 22) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),Z5871,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3668,(R Z7132 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4883 u76 76) u112 112) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1925,(R (R (R Z5619 u32 32) u107 107) u114 114),Z1925,Z1925⟩,⟨Z2848,Z6430,Z2848,Z2848⟩,⟨Z3840,Z7400,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4247 u22 22),Z7627,(R u65 Z27 65)⟩,⟨(R u93 Z1067 93),(R (R Z5038 u14 14) u112 112),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2186,(R Z5716 u102 102),Z2186,Z2186⟩,⟨(R Z3118 u128 128),(R (R Z6804 u52 52) u68 68),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z312 7),Z4630,(R Z7825 u52 52),(R u7 Z312 7)⟩,⟨(R u91 Z1375 91),(R (R Z5166 u84 84) u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2408,(R Z5807 u107 107),Z2408,Z2408⟩,⟨Z3446,Z6897,Z3446,Z3446⟩⟩,⟨⟨Z497,(R (R Z4780 u22 22) u76 76),Z497,Z497⟩,⟨Z1734,(R Z5287 u22 22),Z1734,Z1734⟩,⟨Z2662,Z6046,Z2662,Z2662⟩,⟨Z3713,(R Z7172 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4911 u14 14) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1993 7),(R (R Z5635 u32 32) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2866,(R Z6550 u28 28),Z2866,Z2866⟩,⟨Z3885,Z7470,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4455 u32 32),Z7714,(R u1 Z44 1)⟩,⟨(R Z1128 u94 94),(R (R Z5063 u22 22) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2247,(R (R Z5737 u102 102) u112 112),Z2247,Z2247⟩,⟨Z3256,(R (R Z6840 u28 28) u68 68),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z330 71),(R Z4667 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5189 u84 84),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2453 u107 107),(R Z5826 u114 114),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3521,Z6987,Z3521,Z3521⟩⟩,⟨⟨Z561,(R (R (R Z4840 u76 76) u100 100) u107 107),Z561,Z561⟩,⟨Z1803,(R Z5309 u22 22),Z1803,Z1803⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6162 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3761,(R Z7217 u28 28),Z3761,Z3761⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4933 u14 14) u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2032,(R (R Z5653 u100 100) u102 102),Z2032,Z2032⟩,⟨Z2911,Z6654,Z2911,Z2911⟩,⟨(R (R Z4023 u76 76) u112 112),Z7515,(R (R Z4023 u76 76) u112 112),(R (R Z4023 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4510 u100 100),(R Z7750 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5121 u32 32) u84 84) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z5758 u107 107),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3337,(R Z6860 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z363 71),Z4713,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1594 93),(R (R Z5248 u22 22) u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2521 57),(R Z5850 u112 112),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,Z7050,Z3613,Z3613⟩⟩,⟨⟨Z682,(R Z4860 u76 76),Z682,Z682⟩,⟨(R Z1839 u52 52),(R (R Z5600 u32 32) u102 102),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2813 126),Z6350,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3806,Z7287,Z3806,Z3806⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4992 u14 14) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R (R Z5674 u100 100) u107 107) u114 114),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6746 u52 52) u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4090 u14 14),Z7549,(R Z4090 u14 14),(R Z4090 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4185 u84 84),(R Z7593 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5017 u14 14),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2163,(R Z5699 u100 100),Z2163,Z2163⟩,⟨(R u121 Z3055 121),(R Z6786 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4586,(R Z7806 u52 52),(R (R Z268 u14 14) u22 22)⟩,⟨Z1228,(R (R Z5147 u84 84) u102 102),Z1228,Z1228⟩,⟨(R Z2342 u125 125),(R Z5795 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3413,Z6885,Z3413,Z3413⟩⟩,⟨⟨(R u26 Z443 26),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u65 Z1698 65),(R Z5273 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,(R Z5978 u68 68),Z2643,Z2643⟩,⟨Z3674,Z7147,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4890 u76 76) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5623 u32 32) u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2852,Z6446,Z2852,Z2852⟩,⟨Z3860,Z7407,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4423 u32 32) u100 100),Z7668,(R u65 Z31 65)⟩,⟨Z1106,(R (R Z5043 u14 14) u114 114),Z1106,Z1106⟩,⟨Z2196,(R (R Z5721 u102 102) u107 107),Z2196,Z2196⟩,⟨(R u126 Z3204 126),(R Z6813 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4638,(R Z7830 u52 52),(R u7 Z317 7)⟩,⟨(R u91 Z1387 91),(R Z5171 u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2417,(R Z5811 u107 107),Z2417,Z2417⟩,⟨Z3471,Z6920,Z3471,Z3471⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4828 u32 32) u76 76),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z5292 u22 22) u112 112) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2697,Z6074,Z2697,Z2697⟩,⟨Z3733,Z7197,Z3733,Z3733⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z4915 u14 14) u84 84) u114 114),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u71 Z2007 71),(R (R Z5639 u32 32) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2874,(R Z6594 u52 52),Z2874,Z2874⟩,⟨(R Z3947 u112 112),Z7479,(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4463 u32 32),Z7727,(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5067 u22 22) u84 84) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2251,(R (R Z5741 u102 102) u114 114),Z2251,Z2251⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z6844 u28 28) u68 68),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z334,(R Z4675 u114 114),Z334,Z334⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R (R Z5236 u22 22) u32 32) u102 102),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2472,Z5833,Z2472,Z2472⟩,⟨Z3546,Z7022,Z3546,Z3546⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4846 u76 76) u100 100),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5588 u32 32) u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2755,(R Z6194 u28 28),Z2755,Z2755⟩,⟨Z3776,Z7245,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4980 u14 14) u32 32) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2044,(R (R Z5659 u100 100) u102 102),Z2044,Z2044⟩,⟨Z2923,(R Z6694 u52 52),Z2923,Z2923⟩,⟨(R Z4038 u76 76),(R Z7524 u28 28),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨Z160,(R Z4535 u102 102),(R Z7754 u28 28),Z160⟩,⟨(R u71 Z1174 71),(R (R Z5126 u32 32) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z5766,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3353,(R Z6865 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z370 71),Z4723,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1640,(R (R Z5254 u22 22) u100 100),Z1640,Z1640⟩,⟨(R u121 Z2548 121),(R Z5857 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,Z7078,Z3635,Z3635⟩⟩,⟨⟨Z689,(R Z4866 u76 76),Z689,Z689⟩,⟨Z1893,(R (R Z5604 u32 32) u102 102),Z1893,Z1893⟩,⟨Z2827,Z6370,Z2827,Z2827⟩,⟨Z3822,(R Z7322 u28 28),Z3822,Z3822⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z4996 u14 14) u100 100) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2089 57),(R (R Z5678 u100 100) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),(R Z6753 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4103 u14 14),(R Z7559 u52 52),(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4211 u22 22) u102 102),Z7605,(R u1 Z18 1)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R (R Z5023 u14 14) u107 107) u114 114),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2169,(R Z5704 u100 100),Z2169,Z2169⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6792 u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z290,(R Z4602 u107 107),Z7811,Z290⟩,⟨(R Z1233 u84 84),(R Z5153 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2347 u125 125),(R (R Z5799 u107 107) u112 112),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,Z6889,Z3425,Z3425⟩⟩,⟨⟨Z473,(R (R (R Z4762 u76 76) u84 84) u114 114),Z473,Z473⟩,⟨(R u65 Z1704 65),(R (R (R Z5278 u22 22) u107 107) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,(R Z6002 u68 68),Z2647,Z2647⟩,⟨Z3690,Z7155,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z736 71),(R Z4899 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5627 u32 32),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2856,Z6490,Z2856,Z2856⟩,⟨Z3866,(R Z7413 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4435 u32 32) u107 107),(R Z7689 u28 28),Z35⟩,⟨Z1114,(R Z5049 u14 14),Z1114,Z1114⟩,⟨Z2209,(R (R Z5725 u102 102) u112 112),Z2209,Z2209⟩,⟨Z3211,(R (R Z6829 u28 28) u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4649 u112 112) u114 114),Z7837,(R u71 Z321 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5176 u84 84) u112 112),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2427,(R (R Z5817 u112 112) u114 114),Z2427,Z2427⟩,⟨Z3501,Z6927,Z3501,Z3501⟩⟩,⟨⟨Z547,(R (R (R Z4832 u32 32) u76 76) u114 114),Z547,Z547⟩,⟨Z1765,(R (R Z5297 u22 22) u112 112),Z1765,Z1765⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R Z6094 u52 52),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,⟨Z3739,Z7201,Z3739,Z3739⟩⟩,⟨⟨Z798,(R (R (R Z4924 u14 14) u22 22) u32 32),Z798,Z798⟩,⟨(R u71 Z2016 71),(R Z5643 u32 32),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,Z6610,Z2878,Z2878⟩,⟨(R (R Z3983 u22 22) u76 76),Z7485,(R (R Z3983 u22 22) u76 76),(R (R Z3983 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4479 u100 100) u107 107),(R Z7742 u28 28),(R Z87 u68 68)⟩,⟨(R u7 Z1145 7),(R (R Z5071 u22 22) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2255,(R Z5749 u102 102),Z2255,Z2255⟩,⟨Z3319,(R Z6851 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z338 7),(R Z4688 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1582 93),(R (R (R Z5240 u22 22) u32 32) u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2479 u64 64),(R (R Z5839 u112 112) u114 114),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3568,(R Z7029 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1822,(R (R (R Z5592 u32 32) u100 100) u114 114),Z1822,Z1822⟩,⟨Z2764,(R Z6226 u52 52),Z2764,Z2764⟩,⟨Z3783,(R Z7254 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4984 u14 14) u32 32) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2050,(R (R Z5663 u100 100) u107 107),Z2050,Z2050⟩,⟨(R Z2929 u128 128),(R Z6726 u68 68),(R Z2929 u128 128),(R Z2929 u128 128)⟩,⟨(R (R Z4055 u14 14) u22 22),Z7534,(R (R Z4055 u14 14) u22 22),(R (R Z4055 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨Z164,(R Z4548 u102 102),(R (R Z7761 u28 28) u52 52),Z164⟩,⟨Z1189,(R (R (R Z5132 u84 84) u100 100) u114 114),Z1189,Z1189⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5772 u112 112),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,(R Z6870 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),Z4732,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5258 u22 22) u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5861 u114 114),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3647,Z7088,Z3647,Z3647⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4870 u76 76) u107 107) u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1909,(R (R Z5610 u32 32) u112 112),Z1909,Z1909⟩,⟨Z2832,(R Z6394 u52 52),Z2832,Z2832⟩,⟨Z3826,(R Z7355 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z5000 u14 14) u100 100),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u121 Z2117 121),(R Z5683 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6759 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4138 u32 32) u84 84),Z7565,(R (R Z4138 u32 32) u84 84),(R (R Z4138 u32 32) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4231 u22 22) u114 114),Z7614,(R u65 Z22 65)⟩,⟨(R u93 Z1054 93),(R (R Z5030 u14 14) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2177,(R (R Z5711 u102 102) u114 114),Z2177,Z2177⟩,⟨Z3105,(R Z6799 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z304 7),(R Z4618 u107 107),Z7818,(R u7 Z304 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2401,(R (R Z5803 u107 107) u114 114),Z2401,Z2401⟩,⟨Z3434,Z6893,Z3434,Z3434⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4767 u76 76) u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1724,(R (R Z5283 u22 22) u107 107),Z1724,Z1724⟩,⟨Z2657,(R Z6026 u68 68),Z2657,Z2657⟩,⟨Z3707,Z7164,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1986 7),(R Z5631 u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2862,Z6518,Z2862,Z2862⟩,⟨Z3881,Z7440,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4445 u32 32) u114 114),Z7705,(R u1 Z39 1)⟩,⟨(R Z1123 u94 94),(R Z5054 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2243,(R (R (R Z5732 u102 102) u112 112) u114 114),Z2243,Z2243⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6834 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4655 u112 112),(R Z7846 u52 52),(R u71 Z326 71)⟩,⟨(R u93 Z1487 93),(R (R Z5180 u84 84) u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z5822 u112 112),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3509,(R Z6961 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z553,(R (R Z4836 u32 32) u76 76),Z553,Z553⟩,⟨Z1787,(R Z5303 u22 22),Z1787,Z1787⟩,⟨Z2735,Z6126,Z2735,Z2735⟩,⟨Z3757,Z7206,Z3757,Z3757⟩⟩,⟨⟨(R Z808 u112 112),(R (R (R Z4928 u14 14) u22 22) u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u71 Z2022 71),(R Z5648 u32 32),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6634,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R (R Z4006 u76 76) u102 102),Z7497,(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4495 u100 100),(R (R Z7746 u28 28) u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5117 u32 32) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2259,(R Z5753 u107 107),Z2259,Z2259⟩,⟨Z3326,(R Z6856 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),Z4699,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1589,(R (R Z5244 u22 22) u32 32),Z1589,Z1589⟩,⟨(R u57 Z2512 57),(R Z5845 u112 112),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,(R Z7043 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4856 u76 76) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1829,(R (R Z5596 u32 32) u100 100),Z1829,Z1829⟩,⟨(R Z2770 u125 125),Z6270,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3789,(R Z7276 u52 52),Z3789,Z3789⟩⟩,⟨⟨Z864,(R (R Z4988 u14 14) u32 32),Z864,Z864⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5669 u100 100),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u57 Z2941 57),(R Z6740 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4079 u14 14) u102 102),Z7541,(R (R Z4079 u14 14) u102 102),(R (R Z4079 u14 14) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4561 u112 112),Z7787,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5137 u84 84) u100 100),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2323,(R Z5777 u114 114),Z2323,Z2323⟩,⟨Z3378,(R (R Z6876 u52 52) u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4740 u14 14) u76 76) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5262 u22 22) u102 102) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5866,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3656,Z7102,Z3656,Z3656⟩⟩,⟨⟨Z705,(R (R Z4877 u76 76) u114 114),Z705,Z705⟩,⟨(R Z1920 u102 102),(R Z5615 u32 32),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2838,(R Z6410 u28 28),Z2838,Z2838⟩,⟨Z3830,(R Z7381 u52 52),Z3830,Z3830⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z5007 u14 14) u102 102),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2131 u107 107),(R (R Z5689 u100 100) u112 112),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3020 57),(R Z6763 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7581,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31924 ok31924)
