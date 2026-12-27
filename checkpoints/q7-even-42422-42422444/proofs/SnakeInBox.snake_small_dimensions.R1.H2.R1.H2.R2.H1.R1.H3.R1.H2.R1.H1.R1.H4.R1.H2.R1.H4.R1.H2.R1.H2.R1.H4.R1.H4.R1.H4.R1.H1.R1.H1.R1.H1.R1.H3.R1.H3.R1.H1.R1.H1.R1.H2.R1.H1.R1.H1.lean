import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117004867103031372) (lf 747687700647411744) (lf 57349)) (node (lf 88859811084653856798556166) (lf 8265096202707324796972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 7896161336625625464904) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 1103500666968145956) (lf 3252619) (lf 3252619))) (node (node (lf 106507) (lf 864776894657495068) (lf 15973417070) (lf 106507)) (node (lf 105564995944592) (lf 116555346772020) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930377) (lf 9150611998930776129622) (lf 136904298930377) (lf 136904298930377)) (node (lf 3408183) (lf 138002265882694) (lf 3408183) (lf 3408183))) (node (node (lf 46732801122323) (lf 112155286732840) (lf 46732801122323) (lf 46732801122323)) (node (lf 105565935550622) (lf 9371900852629469298742) (lf 105565935550622) (lf 105565935550622)) (node (lf 1108016365720846502) (lf 1103472078054785036) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359103) (lf 882806691161735176) (lf 3359103) (lf 3359103))) (node (node (lf 981871590588432522) (lf 1144030862041055272) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120453641) (lf 1144037459110920250) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007267) (lf 134700241305622) (lf 2007267) (lf 2007267)) (node (lf 119855827861556) (lf 6272586620770541846548) (lf 119855827861556) (lf 119855827861556)))) (node (node (node (lf 1138823) (lf 1035947770391609434) (lf 747687702794911780) (lf 1138823)) (node (lf 26940786647049) (lf 1080963973643681844) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522516036) (lf 1026930673317609544) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195149) (lf 1130534359494672422) (lf 3195149) (lf 3195149))) (node (node (lf 112711552966797) (lf 864776894657544220) (lf 15972810822) (lf 112711552966797)) (node (lf 105015777091763) (lf 1026943867054456884) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853149) (lf 9150666047623862812768) (lf 14832853149) (lf 14832853149)) (node (lf 3178833) (lf 2007120) (lf 3178833) (lf 3178833))) (node (node (lf 10256777031044682629126) (lf 1026920777309929512) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033730115) (lf 918839882200645690) (lf 5033730115) (lf 5033730115)) (node (lf 7584129097) (lf 1130522263121756172) (lf 7584129097) (lf 7584129097)) (node (lf 963856091224653852) (lf 74772159971336) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 2214846491) (lf 1117018059967332392) (lf 2214846491) (lf 2214846491)) (node (lf 118760746287240) (lf 7527172407557188288576) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007253) (lf 1130496975293464602) (lf 2007253) (lf 2007253)) (node (lf 1008906381149601846) (lf 7969903248337021779988) (lf 1008906381149601846) (lf 1008906381149601846)))) (node (node (node (lf 1409392645) (lf 1144040758250029158) (lf 8781505954281794551846) (lf 1409392645)) (node (lf 26941055082509) (lf 900825483422728244) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 8486511192379956658252) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277079) (lf 134701986136112) (lf 3277079) (lf 3277079))) (node (node (lf 1302663) (lf 864776897476165660) (lf 1302663) (lf 1302663)) (node (lf 9076653868811560468630) (lf 139646433312820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101296856) (lf 1103464381204840456) (lf 15101296856) (lf 15101296856)) (node (lf 3440987) (lf 7453160220494521352200) (lf 3440987) (lf 3440987))) (node (node (lf 14563860617) (lf 900825483422728232) (lf 14563860617) (lf 14563860617)) (node (lf 125907840311491) (lf 1026930672914726970) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574823) (lf 1130500273425743892) (lf 69826572574823) (lf 69826572574823)) (node (lf 109960223064104) (lf 5682272791614206427148) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 2885984291) (lf 981879282806980652) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 8265096213702441074752) (lf 1679437) (lf 1679437)) (node (lf 17114783975) (lf 134701314785312) (lf 17114783975) (lf 17114783975)) (node (lf 119856096297018) (lf 882806692101259286) (lf 119856096297018) (lf 119856096297018)))) (node (node (node (lf 188423) (lf 1008892084880736284) (lf 972874282441506864) (lf 188423)) (node (lf 7449468971) (lf 1026930672914726964) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 8855419056655101018196) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227943) (lf 16845832272) (lf 3227943) (lf 3227943))) (node (node (lf 11879456905) (lf 819749693805658152) (lf 11879456905) (lf 11879456905)) (node (lf 434221) (lf 7527136373262611120182) (lf 434221) (lf 434221)) (node (lf 134155788370116) (lf 137997836664840) (lf 134155788370116) (lf 134155788370116)) (node (lf 3482023) (lf 7010501413119470108680) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 1035937872303685672) (lf 50031738724379) (lf 50031738724379)) (node (lf 47833655337027) (lf 1144030862041055290) (lf 47833655337027) (lf 47833655337027)) (node (lf 7584210993) (lf 1103466581167652886) (lf 7584210993) (lf 7584210993)) (node (lf 94567328596012) (lf 972854491231813644) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 55528894308389) (lf 981879282807029804) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465223) (lf 8412724209487914467392) (lf 5436465223) (lf 5436465223)) (node (lf 2056413) (lf 134704670638112) (lf 2056413) (lf 2056413)) (node (lf 1035933476472012864) (lf 747682203089240090) (lf 1035933476472012864) (lf 1035933476472012864))))) (node (node (node (node (lf 548869) (lf 1035944471588290644) (lf 96761721258016) (lf 548869)) (node (lf 127005875298467) (lf 8855464070661142249516) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839151123) (lf 8855392028460266979400) (lf 5839151123) (lf 5839151123)) (node (lf 3350935) (lf 1130496976098770982) (lf 3350935) (lf 3350935))) (node (node (lf 1155211) (lf 981870486713958428) (lf 1071961172301365310) (lf 1155211)) (node (lf 3691421747) (lf 1008923970718318644) (lf 3691421747) (lf 3691421747)) (node (lf 9150593986187843240136) (lf 9372026971011221946454) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3309887) (lf 138003205521478) (lf 3309887) (lf 3309887))) (node (node (lf 10182981046450943836164) (lf 123151745187880) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139650796011678) (lf 9371909859828724056118) (lf 139650796011678) (lf 139650796011678)) (node (lf 1108016365720846502) (lf 1103478675124649996) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506559) (lf 972878683709308936) (lf 3506559) (lf 3506559))) (node (node (lf 2214830107) (lf 1117010363385823272) (lf 2214830107) (lf 2214830107)) (node (lf 48933703852101) (lf 1117018059967332410) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023651) (lf 137998776270870) (lf 2023651) (lf 2023651)) (node (lf 125353386082356) (lf 7969687075554907602964) (lf 125353386082356) (lf 125353386082356)))) (node (node (node (lf 1204363) (lf 1026943869403299936) (lf 855785095276511268) (lf 1204363)) (node (lf 58827831877675) (lf 109955995090996) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307530437) (lf 8855473093253559795784) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162383) (lf 1130507971483648042) (lf 3162383) (lf 3162383))) (node (node (lf 7527046286980976582794) (lf 963856087936090140) (lf 130856380121176) (lf 7527046286980976582794)) (node (lf 101717107859607) (lf 1117015860944044084) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 9371981942711529554020) (lf 14832804045) (lf 14832804045)) (node (lf 3375445) (lf 16846094424) (lf 3375445) (lf 3375445))) (node (node (lf 10671546515) (lf 109955995090984) (lf 10671546515) (lf 10671546515)) (node (lf 15235326147) (lf 1008911876090232890) (lf 15235326147) (lf 15235326147)) (node (lf 6778593321) (lf 1103464382010146836) (lf 6778593321) (lf 6778593321)) (node (lf 1116978478555529244) (lf 909801896888844296) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 4228112411) (lf 1117019159478976552) (lf 4228112411) (lf 4228112411)) (node (lf 118760746287240) (lf 8412616123096857378880) (lf 118760746287240) (lf 118760746287240)) (node (lf 8121147479) (lf 1103486372645683226) (lf 8121147479) (lf 8121147479)) (node (lf 1080963975456096310) (lf 7453178242589612261398) (lf 1080963975456096310) (lf 1080963975456096310)))) (node (node (node (lf 9463472261) (lf 139647305891946) (lf 8781559997477323096102) (lf 9463472261)) (node (lf 97318390243469) (lf 981890277923356724) (lf 97318390243469) (lf 97318390243469)) (node (lf 135254427492562) (lf 8855473095452583051340) (lf 135254427492562) (lf 135254427492562)) (node (lf 3195163) (lf 134701986218032) (lf 3195163) (lf 3195163))) (node (node (lf 1140957193) (lf 8265096193911231774748) (lf 1140957193) (lf 1140957193)) (node (lf 16711688377) (lf 864791188308705334) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 1130493675550572552) (lf 7181492323) (lf 7181492323)) (node (lf 3375457) (lf 6051225685288554807304) (lf 3375457) (lf 3375457))) (node (node (lf 14564139157) (lf 1026926274868150312) (lf 14564139157) (lf 14564139157)) (node (lf 125908377215173) (lf 1117002666804314170) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076833871) (lf 1103489670777962516) (lf 61030076833871) (lf 61030076833871)) (node (lf 125353386082344) (lf 6272586616372495335436) (lf 125353386082344) (lf 125353386082344))) (node (node (lf 11476967587) (lf 94565113954348) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 9150539929242110165056) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781943) (lf 134701985955872) (lf 16577781943) (lf 16577781943)) (node (lf 126452897726522) (lf 855766397270605846) (lf 126452897726522) (lf 126452897726522)))) (node (node (node (lf 1237127) (lf 1116978477548240924) (lf 104465953243198) (lf 1237127)) (node (lf 1450033) (lf 1117002666804314164) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 9150593983432754987092) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 2056376) (lf 3195179) (lf 3195179))) (node (node (lf 1812111379) (lf 981879282806915112) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 8265006136212335362102) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 1103500665089097736) (lf 1892455) (lf 1892455)) (node (lf 3473779) (lf 6494001586253917896712) (lf 3473779) (lf 3473779))) (node (node (lf 85231410240267290920763402) (lf 1144024264971190312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98530627489893313900199942) (lf 1117010363385823290) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974510) (lf 1130493676490096662) (lf 1974510) (lf 1974510)) (node (lf 1116987274916986924) (lf 972878683977744396) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 125905692565667) (lf 1080958476085575724) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 9371954901322555981888) (lf 7449731143) (lf 7449731143)) (node (lf 210015244697710) (lf 1130494776941264932) (lf 210015244697710) (lf 210015244697710)) (node (lf 954873081225707592) (lf 84667093221402) (lf 954873081225707592) (lf 954873081225707592))))) (node (node (node (node (lf 548883) (lf 981902375571374166) (lf 5369282592) (lf 548883)) (node (lf 126456052375686) (lf 100059450884148) (lf 126456052375686) (lf 126456052375686)) (node (lf 14295916691) (lf 8855401035659521736776) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 1130507971215212582) (lf 3383707) (lf 3383707))) (node (node (lf 1155085) (lf 85769020932124) (lf 12751339582) (lf 1155085)) (node (lf 12282388627) (lf 1080981565829988404) (lf 12282388627) (lf 12282388627)) (node (lf 1126020867820241098) (lf 1035947768177016922) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211591) (lf 134703731048522) (lf 3211591) (lf 3211591))) (node (node (lf 14295474325) (lf 131948911951912) (lf 14295474325) (lf 14295474325)) (node (lf 4362477601) (lf 8412724203990356328502) (lf 4362477601) (lf 4362477601)) (node (lf 6913040425) (lf 1130507969470382092) (lf 6913040425) (lf 6913040425)) (node (lf 85771235426332) (lf 855758701360300040) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 86322065875085) (lf 1080983764853276712) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166948361) (lf 1117019159478976570) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403)) (node (lf 136348502523956) (lf 101165002129428) (lf 136348502523956) (lf 136348502523956)))) (node (node (node (lf 1597587) (lf 1035953267949748324) (lf 118758262374436) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 119852807700532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510330671253) (lf 1117002666804592712) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293455) (lf 138000118448170) (lf 3293455) (lf 3293455))) (node (node (lf 647215) (lf 1035913683047759900) (lf 647215) (lf 647215)) (node (lf 100617327796375) (lf 1117018059967332404) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 9372063008604333998182) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 630578716770140168) (lf 3490133) (lf 3490133))) (node (node (lf 14429708439) (lf 119852807700520) (lf 14429708439) (lf 14429708439)) (node (lf 1613893) (lf 1080969471201902650) (lf 1613893) (lf 1613893)) (node (lf 8120770601) (lf 137998641659924) (lf 8120770601) (lf 8120770601)) (node (lf 94567328481320) (lf 130851011411976) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 12819095703) (lf 1117024657037197352) (lf 12819095703) (lf 12819095703)) (node (lf 58829979639883) (lf 9150485886046581620800) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523800631) (lf 137999044624410) (lf 8523800631) (lf 8523800631)) (node (lf 105562176487482) (lf 792716001010778134) (lf 105562176487482) (lf 105562176487482)))) (node (node (node (lf 10000375941) (lf 1144050654123114616) (lf 93463857643562) (lf 10000375941)) (node (lf 95119165653132) (lf 105560230330420) (lf 95119165653132) (lf 95119165653132)) (node (lf 135254427492502) (lf 8265105231896812109908) (lf 135254427492502) (lf 135254427492502)) (node (lf 3211553) (lf 1130534360165761072) (lf 3211553) (lf 3211553))) (node (node (lf 2214731785) (lf 8412724189696705167388) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 963870381587251254) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 1103478674856214536) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 747672307484590088) (lf 3514795) (lf 3514795))) (node (node (lf 118759605059732) (lf 1116998268757737512) (lf 118759605059732) (lf 118759605059732)) (node (lf 125907840311429) (lf 1117004865827602490) (lf 125907840311429) (lf 125907840311429)) (node (lf 132507192058063) (lf 1103492969312894996) (lf 132507192058063) (lf 132507192058063)) (node (lf 9329000488) (lf 693631313797922828) (lf 9329000488) (lf 9329000488))) (node (node (lf 12013854883) (lf 7084369473998944649260) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 8855401031261475225664) (lf 112713566560397) (lf 112713566560397)) (node (lf 206716307161176) (lf 134702925594656) (lf 206716307161176) (lf 206716307161176)) (node (lf 131950724382778) (lf 104463671476246) (lf 131950724382778) (lf 131950724382778)))) (node (node (node (lf 9740205138888510980100) (lf 7822194192156302082076) (lf 12752191550) (lf 9740205138888510980100)) (node (lf 91880723694654925561987088) (lf 1026932871938015284) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136903762043081) (lf 9371981933915436531796) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211569) (lf 138001460625470) (lf 3211569) (lf 3211569))) (node (node (lf 12013707411) (lf 94565113888808) (lf 12013707411) (lf 12013707411)) (node (lf 96111964126363120197550110) (lf 8412616117599299239990) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7449927719) (lf 1130534357481406472) (lf 7449927719) (lf 7449927719)) (node (lf 3408249) (lf 7453232278088559411208) (lf 3408249) (lf 3408249))) (node (node (lf 87421711769747) (lf 1035940071326973992) (lf 87421711769747) (lf 87421711769747)) (node (lf 98531217821735768159698950) (lf 119853881704506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974947) (lf 1130496975025029142) (lf 974947) (lf 974947)) (node (lf 9328607284) (lf 972854491232206860) (lf 9328607284) (lf 9328607284))) (node (node (lf 125355399856260) (lf 7822284272944942678060) (lf 125355399856260) (lf 125355399856260)) (node (lf 62127843434569) (lf 9371981922920320254016) (lf 62127843434569) (lf 62127843434569)) (node (lf 140204511772910) (lf 134702523777060) (lf 140204511772910) (lf 140204511772910)) (node (lf 1026930675263766600) (lf 792718202181648410) (lf 1026930675263766600) (lf 1026930675263766600))))) (node (node (node (node (lf 1138821) (lf 1117010364392734806) (lf 118753162035232) (lf 1138821)) (node (lf 2751782949) (lf 963870381587218484) (lf 2751782949) (lf 2751782949)) (node (lf 14698569923) (lf 9150566955237920948296) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 137999850012710) (lf 3260681) (lf 3260681))) (node (node (lf 81000834017453136398098442) (lf 819740897981153308) (lf 972885277557784644) (lf 81000834017453136398098442)) (node (lf 1499191) (lf 1035947767908483124) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 9372026973210245202010) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3342663) (lf 16845979722) (lf 3342663) (lf 3342663))) (node (node (lf 1237015) (lf 864791188308672552) (lf 1237015) (lf 1237015)) (node (lf 12953567408) (lf 9371981917422762115126) (lf 12953567408) (lf 12953567408)) (node (lf 8121016393) (lf 137998105100300) (lf 8121016393) (lf 8121016393)) (node (lf 85771235573788) (lf 882780299124572168) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 120956816408716) (lf 1080987063388209192) (lf 120956816408716) (lf 120956816408716)) (node (lf 5436416009) (lf 139646433312826) (lf 5436416009) (lf 5436416009)) (node (lf 1728691) (lf 1130493676758532122) (lf 1728691) (lf 1728691)) (node (lf 100064886734902) (lf 91269397528596) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 872488965) (lf 126453166194790) (lf 909828290939273254) (lf 872488965)) (node (lf 1417261) (lf 7114014772) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 9372062992111659581512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227925) (lf 1130534359763107882) (lf 3227925) (lf 3227925))) (node (node (lf 1302673) (lf 1144000075715264540) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 1117019159478976564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101296856) (lf 1103458883646619656) (lf 15101296856) (lf 15101296856)) (node (lf 3424599) (lf 666607513789169672) (lf 3424599) (lf 3424599))) (node (node (lf 10134659209) (lf 7114014760) (lf 10134659209) (lf 10134659209)) (node (lf 55531042086981) (lf 954873077803057210) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 1130494775867523092) (lf 1957999) (lf 1957999)) (node (lf 100064886702120) (lf 828743704692031500) (lf 100064886702120) (lf 100064886702120))) (node (node (lf 10625756950164884652048) (lf 864785690750517292) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 927853687049044106) (lf 8486421113790339317824) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114800375) (lf 16845586458) (lf 17114800375) (lf 17114800375)) (node (lf 116557292929082) (lf 7453250300183650320406) (lf 116557292929082) (lf 116557292929082)))) (node (node (node (lf 13221666949) (lf 85765799608348) (lf 855780691592855600) (lf 13221666949)) (node (lf 4228259887) (lf 918844280247222324) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603593) (lf 9150548947436481200212) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195173) (lf 16443179078) (lf 3195173) (lf 3195173))) (node (node (lf 5436088337) (lf 1035913683316555804) (lf 5436088337) (lf 5436088337)) (node (lf 483357) (lf 1035927976698921014) (lf 483357) (lf 483357)) (node (lf 1876069) (lf 1130507969201946632) (lf 1876069) (lf 1876069)) (node (lf 3441003) (lf 6125057697579801018376) (lf 3441003) (lf 3441003))) (node (node (lf 1269787) (lf 963880277192015912) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 1035944469373550650) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139654084813006) (lf 1103500665894404116) (lf 139654084813006) (lf 139654084813006)) (node (lf 139647037456424) (lf 765688905285763084) (lf 139647037456424) (lf 139647037456424))) (node (node (lf 8338730055520019054755) (lf 864785690750566444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120960038027404) (lf 8486484164185122619456) (lf 120960038027404) (lf 120960038027404)) (node (lf 1121531563521802424) (lf 134703730999328) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 139647305891898) (lf 111060741341206) (lf 139647305891898) (lf 139647305891898)))) (node (node (node (lf 13490004101) (lf 9150359765465805717532) (lf 12348686406) (lf 13490004101)) (node (lf 106114751766673) (lf 963886874261880884) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 8412724221582542372950) (lf 15101272277) (lf 15101272277)) (node (lf 3473717) (lf 1130534361105285182) (lf 3473717) (lf 3473717))) (node (node (lf 12013756563) (lf 100059182432296) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372703) (lf 8265060179407863906358) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 1130485979237498892) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539321) (lf 7010528434717234380808) (lf 3539321) (lf 3539321))) (node (node (lf 711654513434574986) (lf 1008922871206674472) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4899528773) (lf 1035951066443415610) (lf 4899528773) (lf 4899528773)) (node (lf 679987) (lf 138001058545686) (lf 679987) (lf 679987)) (node (lf 112159514787892) (lf 7453160227091591118868) (lf 112159514787892) (lf 112159514787892))) (node (node (lf 56628540153895) (lf 8412616112101741101100) (lf 56628540153895) (lf 56628540153895)) (node (lf 62128917192777) (lf 9372062987713613070400) (lf 62128917192777) (lf 62128917192777)) (node (lf 3187075) (lf 1103489671851704356) (lf 3187075) (lf 3187075)) (node (lf 1117002667811340360) (lf 909811792493494298) (lf 1117002667811340360) (lf 1117002667811340360)))))) (node (node (node (node (node (lf 90117) (lf 963886877550231636) (lf 765703198936973344) (lf 90117)) (node (lf 88859811120682653817520134) (lf 8265105209906579554348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839167571) (lf 8265096218100487585864) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 16443015204) (lf 3260675) (lf 3260675))) (node (node (lf 221195) (lf 900805692213329948) (lf 104458973921342) (lf 221195)) (node (lf 131953275011216) (lf 1080980466318344244) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101272265) (lf 9150621006130030886998) (lf 15101272265) (lf 15101272265)) (node (lf 3522871) (lf 16442327110) (lf 3522871) (lf 3522871))) (node (node (lf 46732801187861) (lf 116553870114856) (lf 46732801187861) (lf 46732801187861)) (node (lf 139650863194294) (lf 8043744286519220420662) (lf 139650863194294) (lf 139650863194294)) (node (lf 130857387704486) (lf 1130493675819008012) (lf 130857387704486) (lf 130857387704486)) (node (lf 3383707) (lf 101164197134344) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 981902372551442472) (lf 1286173) (lf 1286173)) (node (lf 5973286983) (lf 1035953265466703930) (lf 5973286983) (lf 5973286983)) (node (lf 2007251) (lf 137998776188950) (lf 2007251) (lf 2007251)) (node (lf 119856096297012) (lf 828747003763834900) (lf 119856096297012) (lf 119856096297012)))) (node (node (node (lf 1204359) (lf 1080983766665396314) (lf 91270471270436) (lf 1204359)) (node (lf 3288670245) (lf 1116992771199516724) (lf 3288670245) (lf 3288670245)) (node (lf 1531272257522515988) (lf 8855464086054305038408) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244301) (lf 1130500274902138922) (lf 3244301) (lf 3244301))) (node (node (lf 6346382602072256233604) (lf 900805692213379100) (lf 118760812511306) (lf 6346382602072256233604)) (node (lf 101717107957927) (lf 1035951066443415604) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 9372063005305799114848) (lf 15101305045) (lf 15101305045)) (node (lf 3211601) (lf 2056272) (lf 3211601) (lf 3211601))) (node (node (lf 10256777044238822162438) (lf 1035927976698888232) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5033746499) (lf 954868679756480570) (lf 5033746499) (lf 5033746499)) (node (lf 7584129065) (lf 16442818572) (lf 7584129065) (lf 7584129065)) (node (lf 1008892087498440732) (lf 972852292208869384) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 2214846487) (lf 1144039658134208552) (lf 2214846487) (lf 2214846487)) (node (lf 13490487432) (lf 7822320312737077985344) (lf 13490487432) (lf 13490487432)) (node (lf 2023543) (lf 1130500273828397082) (lf 2023543) (lf 2023543)) (node (lf 1035927978913873974) (lf 972858889278717972) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 2483134469) (lf 1144040758518464614) (lf 909818389160575014) (lf 2483134469)) (node (lf 97318390292645) (lf 918839882200645684) (lf 97318390292645) (lf 97318390292645)) (node (lf 65426780905495) (lf 9150593979034708475980) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293463) (lf 138000521019440) (lf 3293463) (lf 3293463))) (node (node (lf 1695879) (lf 9371810766343270563868) (lf 1695879) (lf 1695879)) (node (lf 12953526455) (lf 1117024657037197364) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 1130485978969063432) (lf 1859683) (lf 1859683)) (node (lf 3473755) (lf 675614716265152520) (lf 3473755) (lf 3473755))) (node (node (lf 14564139159) (lf 954868679756480552) (lf 14564139159) (lf 14564139159)) (node (lf 125908377182403) (lf 1035937872303685690) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856897103) (lf 134702523645972) (lf 62129856897103) (lf 62129856897103)) (node (lf 116557292929064) (lf 675616915288408076) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 2886000675) (lf 1008900880973856812) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 8486457142587358347328) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114783959) (lf 137999849668640) (lf 17114783959) (lf 17114783959)) (node (lf 123154362794042) (lf 909828289865531414) (lf 123154362794042) (lf 123154362794042)))) (node (node (node (lf 319495) (lf 1026906483658653724) (lf 1071953475720052784) (lf 319495)) (node (lf 4228243495) (lf 1035937872303685684) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 8412724220483030745172) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260711) (lf 134704671424600) (lf 3260711) (lf 3260711))) (node (node (lf 96766755176584) (lf 94561892663336) (lf 96766755176584) (lf 96766755176584)) (node (lf 434205) (lf 7822284278442500816950) (lf 434205) (lf 434205)) (node (lf 134155788370084) (lf 1130514566271811592) (lf 134155788370084) (lf 134155788370084)) (node (lf 3359091) (lf 738665111048454152) (lf 3359091) (lf 3359091))) (node (node (lf 50029859659795) (lf 109958276907048) (lf 50029859659795) (lf 50029859659795)) (node (lf 47834058006599) (lf 1035945568885194810) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856716849) (lf 134700240994326) (lf 62129856716849) (lf 62129856716849)) (node (lf 1026915282100977708) (lf 6272640659568023879692) (lf 1026915282100977708) (lf 1026915282100977708))) (node (node (lf 55528894341157) (lf 1008900880973905964) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 8486511185782886891584) (lf 7449747535) (lf 7449747535)) (node (lf 2007261) (lf 2007072) (lf 2007261) (lf 2007261)) (node (lf 1035933476740448320) (lf 765696601867157530) (lf 1035933476740448320) (lf 1035933476740448320))))) (node (node (node (node (lf 286731) (lf 1117009264881107028) (lf 107764488110112) (lf 286731)) (node (lf 100066766635142) (lf 9150611975841031946284) (lf 100066766635142) (lf 100066766635142)) (node (lf 14430150867) (lf 9150539933640156676168) (lf 14430150867) (lf 14430150867)) (node (lf 3482023) (lf 1130500274633703462) (lf 3482023) (lf 3482023))) (node (node (lf 1269899) (lf 1008892084880834588) (lf 909831583702794302) (lf 1269899)) (node (lf 3959857203) (lf 1026938369496236084) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 9372062999808240975958) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 2007110) (lf 3350935) (lf 3350935))) (node (node (lf 10537312403) (lf 125351036878888) (lf 10537312403) (lf 10537312403)) (node (lf 1581121) (lf 8265123229802647207990) (lf 1581121) (lf 1581121)) (node (lf 7584145509) (lf 1130500272888872972) (lf 7584145509) (lf 7584145509)) (node (lf 3539327) (lf 12349145096) (lf 3539327) (lf 3539327))) (node (node (lf 15944730714125) (lf 1008926169741606952) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436416069) (lf 1144039658134208570) (lf 5436416069) (lf 5436416069)) (node (lf 2023635) (lf 1103500666028621846) (lf 2023635) (lf 2023635)) (node (lf 126452897726516) (lf 738671705165398036) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 1335435) (lf 1035951068658057312) (lf 882806693040783396) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 112155286782004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117112149942421) (lf 9150620998433449492552) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211535) (lf 134701583482922) (lf 3211535) (lf 3211535))) (node (node (lf 253969) (lf 981870486714007580) (lf 253969) (lf 253969)) (node (lf 135802102669479) (lf 1144037459110920244) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 9150666049822886068324) (lf 14832803997) (lf 14832803997)) (node (lf 3391829) (lf 16846274670) (lf 3391829) (lf 3391829))) (node (node (lf 12282159251) (lf 112155286781992) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 1026926274868150330) (lf 14161633475) (lf 14161633475)) (node (lf 8121098313) (lf 1130485979774369812) (lf 8121098313) (lf 8121098313)) (node (lf 1116978478823964700) (lf 111059801817096) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 4228112407) (lf 1144040757645852712) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 8486403099391829803072) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 1130507970409906202) (lf 8121147447) (lf 8121147447)) (node (lf 1116992772206690358) (lf 693636811356061718) (lf 1116992772206690358) (lf 1116992772206690358)))) (node (node (node (lf 10000343173) (lf 1117024658312331376) (lf 118758396592166) (lf 10000343173)) (node (lf 792728653582860428) (lf 1008911876090232884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 118761685926038) (lf 9150666036628746534988) (lf 118761685926038) (lf 118761685926038)) (node (lf 3244315) (lf 138000521101360) (lf 3244315) (lf 3244315))) (node (node (lf 2214731789) (lf 8412670146501176623132) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 900819985864540214) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913024035) (lf 1130494775062216712) (lf 6913024035) (lf 6913024035)) (node (lf 3408225) (lf 6125012661583527231496) (lf 3408225) (lf 3408225))) (node (node (lf 14564139145) (lf 1035933474257109032) (lf 14564139145) (lf 14564139145)) (node (lf 117111478853765) (lf 1144024264971190330) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826438324303) (lf 1130511268542185492) (lf 69826438324303) (lf 69826438324303)) (node (lf 125353654517800) (lf 828747003226963980) (lf 125353654517800) (lf 125353654517800))) (node (node (lf 12013838499) (lf 1080958476085526572) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104516) (lf 9371900858127027437632) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16577650871) (lf 138000520839200) (lf 16577650871) (lf 16577650871)) (node (lf 126453166161978) (lf 7453340372176197894166) (lf 126453166161978) (lf 126453166161978)))) (node (node (node (lf 1368199) (lf 774704901304713244) (lf 909831590682116158) (lf 1368199)) (node (lf 35737416605737) (lf 1144024264971190324) (lf 35737416605737) (lf 35737416605737)) (node (lf 136903762043093) (lf 9371954912317672259668) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244331) (lf 138004682702958) (lf 3244331) (lf 3244331))) (node (node (lf 1812127763) (lf 1008900880973791272) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 8412580088802280210486) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024071) (lf 1130522262853320712) (lf 6913024071) (lf 6913024071)) (node (lf 3506547) (lf 828753600028393480) (lf 3506547) (lf 3506547))) (node (node (lf 85232590831888008332066826) (lf 954875276826345512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217785703672605851654) (lf 1144031961552699450) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175186096) (lf 1103473178237517846) (lf 16175186096) (lf 16175186096)) (node (lf 100064618266676) (lf 855760900383555596) (lf 100064618266676) (lf 100064618266676))) (node (node (lf 125905692565637) (lf 1116987273641410604) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 8486529200181396406336) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563640382) (lf 1130496975964553252) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 963880280480464968) (lf 972862187813208090) (lf 963880280480464968) (lf 963880280480464968))))) (node (node (node (node (lf 548899) (lf 1008923973335646294) (lf 118753161953312) (lf 548899)) (node (lf 1035927981061849222) (lf 864791188308672564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698602707) (lf 9150548940839411433544) (lf 14698602707) (lf 14698602707)) (node (lf 3178761) (lf 134701315047462) (lf 3178761) (lf 3178761))) (node (node (lf 80999653353768227677749252) (lf 1080949679992504348) (lf 118760007204926) (lf 80999653353768227677749252)) (node (lf 100067571941522) (lf 1117010363385823284) (lf 100067571941522) (lf 100067571941522)) (node (lf 1126020867820241050) (lf 8855473103149164445786) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227975) (lf 138002265931850) (lf 3227975) (lf 3227975))) (node (node (lf 14295408773) (lf 136347495333928) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389105) (lf 8855446061760190873654) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121098343) (lf 1103489670241091596) (lf 8121098343) (lf 8121098343)) (node (lf 85770967089180) (lf 104462731952136) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 121506572181645) (lf 1144034160575987752) (lf 121506572181645) (lf 121506572181645)) (node (lf 4899512329) (lf 1144040757645852730) (lf 4899512329) (lf 4899512329)) (node (lf 2056371) (lf 134700509429786) (lf 2056371) (lf 2056371)) (node (lf 136348770959412) (lf 855765297221861396) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 1597603) (lf 125353654567012) (lf 93469628776486) (lf 1597603)) (node (lf 11544125578) (lf 123151745237044) (lf 11544125578) (lf 11544125578)) (node (lf 9003002018649834406084) (lf 1144024264971468872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326223) (lf 1103500667370799146) (lf 3326223) (lf 3326223))) (node (node (lf 81605370723245044590002182) (lf 85769020981276) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 1144039658134208564) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287299617) (lf 1117024657037197418) (lf 53332287299617) (lf 53332287299617)) (node (lf 3539285) (lf 630578719991365640) (lf 3539285) (lf 3539285))) (node (node (lf 14429905047) (lf 123151745237032) (lf 14429905047) (lf 14429905047)) (node (lf 46734412161093) (lf 1116998268757737530) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076604459) (lf 1103472078591655956) (lf 61030076604459) (lf 61030076604459)) (node (lf 9060122664) (lf 6051198665889813790732) (lf 9060122664) (lf 9060122664))) (node (node (lf 104464276209814) (lf 1144050653250650152) (lf 104464276209814) (lf 104464276209814)) (node (lf 58829979607107) (lf 9371846814931498893376) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798679) (lf 1130514567479771162) (lf 7986798679) (lf 7986798679)) (node (lf 105562444922938) (lf 82468741054486) (lf 105562444922938) (lf 105562444922938)))) (node (node (node (lf 11074117765) (lf 774704900767809564) (lf 909820588586516522) (lf 11074117765)) (node (lf 96768634421388) (lf 1080969471201902644) (lf 96768634421388) (lf 96768634421388)) (node (lf 135254360342678) (lf 8412679184486756958292) (lf 135254360342678) (lf 135254360342678)) (node (lf 3244321) (lf 138001461477438) (lf 3244321) (lf 3244321))) (node (node (lf 3288473609) (lf 8486511165991677591580) (lf 3288473609) (lf 3288473609)) (node (lf 532539) (lf 981884780365168694) (lf 532539) (lf 532539)) (node (lf 15504007363) (lf 1130500272620437512) (lf 15504007363) (lf 15504007363)) (node (lf 3457381) (lf 74771488571400) (lf 3457381) (lf 3457381))) (node (node (lf 972878684649324680) (lf 1144019866924613672) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125908377182341) (lf 1144026463994478650) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203907735759) (lf 1130514567077117972) (lf 140203907735759) (lf 140203907735759)) (node (lf 131950724382760) (lf 7969687071156861091852) (lf 131950724382760) (lf 131950724382760))) (node (node (lf 15235080355) (lf 8043600165833586163756) (lf 15235080355) (lf 15235080355)) (node (lf 121509793800333) (lf 9371909865326282195008) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905775325369) (lf 138001460477984) (lf 136905775325369) (lf 136905775325369)) (node (lf 136348502523962) (lf 82468741365782) (lf 136348502523962) (lf 136348502523962)))) (node (node (node (lf 79791760605864921497911300) (lf 7895981168451274506268) (lf 1071961177267748926) (lf 79791760605864921497911300)) (node (lf 91882494582086001678942224) (lf 112157300195380) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384969) (lf 9150666041026793046100) (lf 14564384969) (lf 14564384969)) (node (lf 3244337) (lf 1103500668712976446) (lf 3244337) (lf 3244337))) (node (node (lf 14161191059) (lf 1080958476085461032) (lf 14161191059) (lf 14161191059)) (node (lf 96114251527134608856825886) (lf 8486403093894271664182) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6912794663) (lf 1103463281961631756) (lf 6912794663) (lf 6912794663)) (node (lf 3424633) (lf 747672310303211528) (lf 3424633) (lf 3424633))) (node (node (lf 120407194837147) (lf 1080976068271767592) (lf 120407194837147) (lf 120407194837147)) (node (lf 1646665) (lf 1080983764853276730) (lf 1646665) (lf 1646665)) (node (lf 974931) (lf 1103478675795738646) (lf 974931) (lf 974931)) (node (lf 105562176487476) (lf 118756651761676) (lf 105562176487476) (lf 105562176487476))) (node (node (lf 125355869642884) (lf 864785693569187884) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750395977) (lf 1080969471202246720) (lf 53331750395977) (lf 53331750395977)) (node (lf 1148555360443678910) (lf 138001058660388) (lf 1148555360443678910) (lf 1148555360443678910)) (node (lf 1035937874518523976) (lf 855768596964950042) (lf 1035937874518523976) (lf 1035937874518523976))))) (node (node (node (node (lf 1204357) (lf 1117010364661170262) (lf 14496235552) (lf 1204357)) (node (lf 26940786663433) (lf 1026920777309929524) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569875) (lf 8486511190180933402696) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 1103500667102363686) (lf 3293449) (lf 3293449))) (node (node (lf 95118293082253) (lf 8264961085922410414108) (lf 1071967769371164742) (lf 95118293082253)) (node (lf 34638307581975) (lf 1080983764853276724) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 8486529217773582450784) (lf 15101305051) (lf 15101305051)) (node (lf 3195211) (lf 1130534361910591562) (lf 3195211) (lf 3195211))) (node (node (lf 47832446984211) (lf 900819985864507432) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953518256) (lf 1144014369366818870) (lf 12953518256) (lf 12953518256)) (node (lf 8121016361) (lf 134699570298892) (lf 8121016361) (lf 8121016361)) (node (lf 864776899690758172) (lf 7969876220142187741192) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 990878240020267148) (lf 1117015860944044072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973286921) (lf 1117024657037197370) (lf 5973286921) (lf 5973286921)) (node (lf 9224480056518695862450) (lf 1103473178505953306) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 900819990092513334) (lf 81369229738004) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 1409359877) (lf 1080990363735162982) (lf 12349390886) (lf 1409359877)) (node (lf 26941055131685) (lf 131948912001076) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834291348) (lf 8486457149184428113996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162391) (lf 134702523875376) (lf 3162391) (lf 3162391))) (node (node (lf 1695889) (lf 7379562406379015110684) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925142) (lf 1144040757645852724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101296856) (lf 1130480481410842632) (lf 15101296856) (lf 15101296856)) (node (lf 3490135) (lf 666607516339306504) (lf 3490135) (lf 3490135))) (node (node (lf 12416376981) (lf 131948912001064) (lf 12416376981) (lf 12416376981)) (node (lf 112713432342723) (lf 963880277192015930) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129856929895) (lf 1103475377126588436) (lf 62129856929895) (lf 62129856929895)) (node (lf 9060171816) (lf 7010429357724455305228) (lf 9060171816) (lf 9060171816))) (node (node (lf 10625756967207516225552) (lf 900814488306352172) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 981897982156300426) (lf 8855355995265201438784) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712130791) (lf 1130534358689366042) (lf 16712130791) (lf 16712130791)) (node (lf 116557561364538) (lf 765694405394120726) (lf 116557561364538) (lf 116557561364538)))) (node (node (node (lf 13221798021) (lf 864776894657396764) (lf 96762392526896) (lf 13221798021)) (node (lf 7449485359) (lf 954873077803057204) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 9371909876321398472788) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309861) (lf 134703731900490) (lf 3309861) (lf 3309861))) (node (node (lf 5436219409) (lf 8855473069064303984668) (lf 5436219409) (lf 5436219409)) (node (lf 532533) (lf 100062672142390) (lf 532533) (lf 532533)) (node (lf 6778560549) (lf 1103489669972656136) (lf 6778560549) (lf 6778560549)) (node (lf 3457387) (lf 6272631650169745866760) (lf 3457387) (lf 3457387))) (node (node (lf 50029859676187) (lf 981894675969933352) (lf 50029859676187) (lf 50029859676187)) (node (lf 8412670170696942895236) (lf 116555346772026) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144046262788341966) (lf 16442884116) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 139647305891880) (lf 101164465258508) (lf 139647305891880) (lf 139647305891880))) (node (node (lf 1351717) (lf 900814488306401324) (lf 1351717) (lf 1351717)) (node (lf 120960037978252) (lf 981890278997311552) (lf 120960037978252) (lf 120960037978252)) (node (lf 136905573990584) (lf 138002265882656) (lf 136905573990584) (lf 136905573990584)) (node (lf 900825487650652224) (lf 972859988790345750) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 13490069641) (lf 9371720694350722990108) (lf 1507398) (lf 13490069641)) (node (lf 132504104607917) (lf 1008922871206674484) (lf 132504104607917) (lf 132504104607917)) (node (lf 136903762026697) (lf 8486511197877514797142) (lf 136903762026697) (lf 136903762026697)) (node (lf 3506485) (lf 134703328395332) (lf 3506485) (lf 3506485))) (node (node (lf 14161240211) (lf 3892740136) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117047) (lf 8855355989767643299894) (lf 140200686117047) (lf 140200686117047)) (node (lf 131407143526567) (lf 1130488178260787212) (lf 131407143526567) (lf 131407143526567)) (node (lf 3187075) (lf 765686708141637640) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 1026937269984591912) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 40136939708425) (lf 123152416636986) (lf 40136939708425) (lf 40136939708425)) (node (lf 1666396739890462770) (lf 1103486372377247766) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 116557292929076) (lf 675621313334919188) (lf 116557292929076) (lf 116557292929076))) (node (node (lf 30239724199971) (lf 8486403088396713525292) (lf 30239724199971) (lf 30239724199971)) (node (lf 101553901283135817486237712) (lf 8265060189303468556360) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195139) (lf 134701180829732) (lf 3195139) (lf 3195139)) (node (lf 1117002668079775816) (lf 7969903251635556663322) (lf 1117002668079775816) (lf 1117002668079775816)))))) (node (node (node (node (node (lf 155653) (lf 1008922873824018516) (lf 11140382752) (lf 155653)) (node (lf 88859811120685952419553286) (lf 9371927868729675431980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107603027) (lf 8412670170690432434248) (lf 6107603027) (lf 6107603027)) (node (lf 3285391) (lf 16845668388) (lf 3285391) (lf 3285391))) (node (node (lf 352267) (lf 954848888547082268) (lf 972881979022819390) (lf 352267)) (node (lf 131954281685136) (lf 1117009263874179124) (lf 131954281685136) (lf 131954281685136)) (node (lf 16711950553) (lf 9371981935014948159574) (lf 16711950553) (lf 16711950553)) (node (lf 3244351) (lf 16844980294) (lf 3244351) (lf 3244351))) (node (node (lf 46732801122309) (lf 117653515960360) (lf 46732801122309) (lf 46732801122309)) (node (lf 139650863194270) (lf 8855401025763917086774) (lf 139650863194270) (lf 139650863194270)) (node (lf 135255434215590) (lf 1130494775330652172) (lf 135255434215590) (lf 135255434215590)) (node (lf 3408255) (lf 909828288926007304) (lf 3408255) (lf 3408255))) (node (node (lf 18143888236565) (lf 1008923970718318632) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166964745) (lf 125351439925306) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007219) (lf 1130514567211335702) (lf 2007219) (lf 2007219)) (node (lf 123154362794036) (lf 7010456383720266088468) (lf 123154362794036) (lf 123154362794036)))) (node (node (node (lf 1335431) (lf 1117012563684425818) (lf 6494019616045590200356) (lf 1335431)) (node (lf 2751766537) (lf 1144014369366392884) (lf 2751766537) (lf 2751766537)) (node (lf 1531270608053633044) (lf 9150611991234194735176) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260685) (lf 134702523826218) (lf 3260685) (lf 3260685))) (node (node (lf 7526974222789667537028) (lf 918820090991296540) (lf 130855440597066) (lf 7526974222789667537028)) (node (lf 105015777091751) (lf 123152416636980) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 8855473108646722584676) (lf 15101305037) (lf 15101305037)) (node (lf 3244369) (lf 138004682096720) (lf 3244369) (lf 3244369))) (node (node (lf 10256777044239291965446) (lf 1144014369366392872) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13624713411) (lf 963875879145439290) (lf 13624713411) (lf 13624713411)) (node (lf 8121000009) (lf 16845471756) (lf 8121000009) (lf 8121000009)) (node (lf 1026906486276390940) (lf 9127378952) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 4228128799) (lf 126450951569448) (lf 4228128799) (lf 4228128799)) (node (lf 118760746287240) (lf 8043681241621995257920) (lf 118760746287240) (lf 118760746287240)) (node (lf 8523817079) (lf 134702523695130) (lf 8523817079) (lf 8523817079)) (node (lf 1035927979182309430) (lf 693636808134836246) (lf 1035927979182309430) (lf 1035927979182309430)))) (node (node (node (lf 4630618117) (lf 131950724382826) (lf 91264834388006) (lf 4630618117)) (node (lf 97318390292621) (lf 954868679756480564) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104419557713788998) (lf 8486529206778466173004) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3326231) (lf 1103492971191943216) (lf 3326231) (lf 3326231))) (node (node (lf 1695903) (lf 8486403079600620503068) (lf 1695903) (lf 1695903)) (node (lf 136902151184567) (lf 1144046255204073524) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 137997836353544) (lf 6913040483) (lf 6913040483)) (node (lf 3490139) (lf 82472499068936) (lf 3490139) (lf 3490139))) (node (node (lf 12416360585) (lf 981890277923356712) (lf 12416360585) (lf 12416360585)) (node (lf 117111747322053) (lf 109958276907066) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826572574799) (lf 1103486372243030036) (lf 69826572574799) (lf 69826572574799)) (node (lf 117656804573224) (lf 6051225687487578062860) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 6644097059) (lf 1026915279751774252) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921869) (lf 954868681233039424) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114783927) (lf 134701583253536) (lf 17114783927) (lf 17114783927)) (node (lf 123154631229498) (lf 101165136740374) (lf 123154631229498) (lf 123154631229498)))) (node (node (node (lf 581639) (lf 1035913683047612444) (lf 118759067680816) (lf 581639)) (node (lf 7449468967) (lf 109958276907060) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 8486511196778003169364) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 138003206307928) (lf 3309863) (lf 3309863))) (node (node (lf 1204243) (lf 900814488306286632) (lf 1204243) (lf 1204243)) (node (lf 368669) (lf 7896071254737473241142) (lf 368669) (lf 368669)) (node (lf 1099004218327990436) (lf 134699301863432) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391859) (lf 90169080578056) (lf 3391859) (lf 3391859))) (node (node (lf 50031738740763) (lf 1080973869248479272) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630687899719) (lf 117654858416186) (lf 56630687899719) (lf 56630687899719)) (node (lf 7583965233) (lf 137998775877654) (lf 7583965233) (lf 7583965233)) (node (lf 1026915282369413164) (lf 855785093665898508) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 88253503491431971867082756) (lf 1026915279751823404) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302214727) (lf 8855446067257749012544) (lf 5302214727) (lf 5302214727)) (node (lf 16779215068) (lf 2056224) (lf 16779215068) (lf 16779215068)) (node (lf 1116998270033264704) (lf 101165404782618) (lf 1116998270033264704) (lf 1116998270033264704))))) (node (node (node (node (lf 548875) (lf 1117009265149542484) (lf 972881979022753824) (lf 548875)) (node (lf 126455045701766) (lf 9371972904725949218860) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698586323) (lf 8265105225299742343240) (lf 14698586323) (lf 14698586323)) (node (lf 3514795) (lf 134702523793446) (lf 3514795) (lf 3514795))) (node (node (lf 1400971) (lf 1026906483658752028) (lf 7969903271426765963326) (lf 1400971)) (node (lf 3959873587) (lf 1035945568885194804) (lf 3959873587) (lf 3959873587)) (node (lf 190221619183690) (lf 8855446081551400173658) (lf 190221619183690) (lf 190221619183690)) (node (lf 3547567) (lf 2056262) (lf 3547567) (lf 3547567))) (node (node (lf 14295408787) (lf 126450682724392) (lf 14295408787) (lf 14295408787)) (node (lf 4362592305) (lf 8412697182392592056374) (lf 4362592305) (lf 4362592305)) (node (lf 8121016421) (lf 134702523580428) (lf 8121016421) (lf 8121016421)) (node (lf 9060122635) (lf 855758700689211400) (lf 9060122635) (lf 9060122635))) (node (node (lf 18143888187405) (lf 1026940568519524392) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120437257) (lf 126450951569466) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 16442900502) (lf 2023603) (lf 2023603)) (node (lf 9329000500) (lf 747678904554356756) (lf 9329000500) (lf 9329000500)))) (node (node (node (lf 1597579) (lf 1117015861950873696) (lf 12349374500) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 116553870164020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510599237829) (lf 9371981927318366765128) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244303) (lf 138000118366250) (lf 3244303) (lf 3244303))) (node (node (lf 647185) (lf 1008892084880883740) (lf 647185) (lf 647185)) (node (lf 105015642841255) (lf 1035953265466703924) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832738461) (lf 1117019159479009382) (lf 14832738461) (lf 14832738461)) (node (lf 3424597) (lf 5460866824533992112136) (lf 3424597) (lf 3424597))) (node (node (lf 14429642899) (lf 116553870164008) (lf 14429642899) (lf 14429642899)) (node (lf 15235375299) (lf 1035933474257109050) (lf 15235375299) (lf 15235375299)) (node (lf 8121098281) (lf 1130488178797658132) (lf 8121098281) (lf 8121098281)) (node (lf 1144000076319801372) (lf 972852292208951304) (lf 1144000076319801372) (lf 1144000076319801372))) (node (node (lf 10671579287) (lf 131948912394280) (lf 10671579287) (lf 10671579287)) (node (lf 50032947060803) (lf 900825485704495168) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523800679) (lf 1103489671180615706) (lf 8523800679) (lf 8523800679)) (node (lf 1116992772475125814) (lf 84672461881366) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 11074084997) (lf 1144046256076603504) (lf 130853024677926) (lf 11074084997)) (node (lf 96768634470564) (lf 1026926274868150324) (lf 96768634470564) (lf 96768634470564)) (node (lf 1108004270019068054) (lf 9372062994310682837068) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293467) (lf 1103500667773452336) (lf 3293467) (lf 3293467))) (node (node (lf 3288473613) (lf 8265105201110486532124) (lf 3288473613) (lf 3288473613)) (node (lf 4228341787) (lf 918834384642457654) (lf 4228341787) (lf 4228341787)) (node (lf 15504023779) (lf 1103475376321282056) (lf 15504023779) (lf 15504023779)) (node (lf 3440993) (lf 84671522357256) (lf 3440993) (lf 3440993))) (node (node (lf 101165137297544) (lf 105560230330408) (lf 101165137297544) (lf 101165137297544)) (node (lf 125907571875973) (lf 981896874993221690) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438291535) (lf 134700107087892) (lf 69826438291535) (lf 69826438291535)) (node (lf 126452897726504) (lf 7010456379322219577356) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 15235063971) (lf 1116987273641361452) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920055308) (lf 8043744292016778559552) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9372063017957162926262) (lf 16443179040) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 9060565050) (lf 855766397941694486) (lf 9060565050) (lf 9060565050)))) (node (node (node (lf 1122313) (lf 774704901707366428) (lf 104465953325118) (lf 1122313)) (node (lf 62125695672361) (lf 954875276826345524) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384981) (lf 8486529211176512684116) (lf 14564384981) (lf 14564384981)) (node (lf 3260715) (lf 138001460543550) (lf 3260715) (lf 3260715))) (node (node (lf 10134659219) (lf 1026915279751708712) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 8486367065097252634678) (lf 69823350956087) (lf 69823350956087)) (node (lf 7986864231) (lf 16442785800) (lf 7986864231) (lf 7986864231)) (node (lf 3252619) (lf 7010510420318724866056) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897477251082) (lf 1008918473160097832) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 98531217821732469624815622) (lf 1026940568519524410) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175186096) (lf 1130494776001740822) (lf 16175186096) (lf 16175186096)) (node (lf 100064886702132) (lf 76971183226892) (lf 100064886702132) (lf 100064886702132))) (node (node (lf 94569074278532) (lf 1144008871808286764) (lf 94569074278532) (lf 94569074278532)) (node (lf 15973605578) (lf 9371972915721065496640) (lf 15973605578) (lf 15973605578)) (node (lf 210015244697662) (lf 1103478676735262756) (lf 210015244697662) (lf 210015244697662)) (node (lf 981894678989979720) (lf 6272640667264605274138) (lf 981894678989979720) (lf 981894678989979720))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026938371845161046) (lf 573472) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 900819985864507444) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430134467) (lf 8412697192288196706376) (lf 14430134467) (lf 14430134467)) (node (lf 3211529) (lf 137999849930790) (lf 3211529) (lf 3211529))) (node (node (lf 81000833945388945089052676) (lf 1116978477548339228) (lf 107757508804676) (lf 81000833945388945089052676)) (node (lf 3557072917) (lf 1144031961552699444) (lf 3557072917) (lf 3557072917)) (node (lf 1126020867820175514) (lf 9371981937213971415130) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3260743) (lf 1103500669518282826) (lf 3260743) (lf 3260743))) (node (node (lf 117108525670533) (lf 139646432870440) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115624272048) (lf 9371954895824997842998) (lf 106115624272048) (lf 106115624272048)) (node (lf 7584145481) (lf 1130511268005314572) (lf 7584145481) (lf 7584145481)) (node (lf 85771235524636) (lf 8781505937789120135176) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 86321998758028) (lf 1026943867054456872) (lf 86321998758028) (lf 86321998758028)) (node (lf 5973352521) (lf 131948912394298) (lf 5973352521) (lf 5973352521)) (node (lf 1859795) (lf 137999044313114) (lf 1859795) (lf 1859795)) (node (lf 139647037456436) (lf 81368558338068) (lf 139647037456436) (lf 139647037456436)))) (node (node (node (lf 7158066364012550996100) (lf 1080989264223535204) (lf 792724799251415078) (lf 7158066364012550996100)) (node (lf 94569476931722) (lf 125351036928052) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834406036) (lf 9150666034429723279432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178773) (lf 16443064362) (lf 3178773) (lf 3178773))) (node (node (lf 1187979) (lf 1080949679992553500) (lf 1187979) (lf 1187979)) (node (lf 135802505322647) (lf 126450951569460) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520556769360) (lf 1144050653250650218) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359063) (lf 76974940848136) (lf 3359063) (lf 3359063))) (node (node (lf 118209782145171) (lf 125351036928040) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530505183301) (lf 1144019866924613690) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545429098570) (lf 1130493676355878932) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 9328558120) (lf 6124985642184786214924) (lf 9328558120) (lf 9328558120))) (node (node (lf 53330676293661) (lf 819749693805723692) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291233317385788735498) (lf 8265060184905422045248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798647) (lf 137999044706330) (lf 7986798647) (lf 7986798647)) (node (lf 109960223064122) (lf 91269531746326) (lf 109960223064122) (lf 109960223064122)))) (node (node (node (lf 13221601413) (lf 85765396955164) (lf 7969903260431649685546) (lf 13221601413)) (node (lf 3288719403) (lf 1116998268757737524) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 8486466160781729382484) (lf 1777753) (lf 1777753)) (node (lf 3277089) (lf 134703329247300) (lf 3277089) (lf 3277089))) (node (node (lf 5435957257) (lf 8486529180390187106332) (lf 5435957257) (lf 5435957257)) (node (lf 483381) (lf 1008906378532044854) (lf 483381) (lf 483381)) (node (lf 15504007331) (lf 134702523547656) (lf 15504007331) (lf 15504007331)) (node (lf 3506533) (lf 74772159660040) (lf 3506533) (lf 3506533))) (node (node (lf 118759605059720) (lf 918844280247222312) (lf 118759605059720) (lf 118759605059720)) (node (lf 8412670172896167502018) (lf 963886874261880890) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140203773452495) (lf 134700107169812) (lf 140203773452495) (lf 140203773452495)) (node (lf 136348502523944) (lf 738667307118886924) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 12013887651) (lf 8412535047308448284716) (lf 12013887651) (lf 12013887651)) (node (lf 120960038027460) (lf 8265123235300205346880) (lf 120960038027460) (lf 120960038027460)) (node (lf 136905708437720) (lf 134703328296992) (lf 136905708437720) (lf 136905708437720)) (node (lf 136348770959418) (lf 10066903062) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 9740205152082650513412) (lf 8412490002516081475612) (lf 107764488126532) (lf 9740205152082650513412)) (node (lf 91882494649641645491191824) (lf 1080976068271767604) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711885015) (lf 8855419057754612645974) (lf 16711885015) (lf 16711885015)) (node (lf 3260721) (lf 1130522266477199422) (lf 3260721) (lf 3260721))) (node (node (lf 10403111059) (lf 1116987273641295912) (lf 10403111059) (lf 10403111059)) (node (lf 96114251527134608588390430) (lf 9150485880549023481910) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808365639) (lf 1130484879725854732) (lf 61029808365639) (lf 61029808365639)) (node (lf 3449251) (lf 91268592222216) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 1117004865827602472) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535120453701) (lf 1117012562409111610) (lf 44535120453701) (lf 44535120453701)) (node (lf 811091) (lf 1130500273559961622) (lf 811091) (lf 811091)) (node (lf 105562444922932) (lf 5682272796012252938260) (lf 105562444922932) (lf 105562444922932))) (node (node (lf 1368103) (lf 9150449846254446313516) (lf 1368103) (lf 1368103)) (node (lf 62127843418185) (lf 1144019866924957760) (lf 62127843418185) (lf 62127843418185)) (node (lf 140204511772862) (lf 1103486373316771876) (lf 140204511772862) (lf 140204511772862)) (node (lf 1035937874786959432) (lf 104463939911706) (lf 1035937874786959432) (lf 1035937874786959432))))) (node (node (node (node (lf 1335429) (lf 1144031962157006934) (lf 6494001601647080685604) (lf 1335429)) (node (lf 3288670247) (lf 1035927976698888244) (lf 3288670247) (lf 3288670247)) (node (lf 8043744303020015894674) (lf 9150593976835685220424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326217) (lf 16443031590) (lf 3326217) (lf 3326217))) (node (node (lf 112710479126669) (lf 8412535038512355262492) (lf 118753162035270) (lf 112710479126669)) (node (lf 11437512784544503578662) (lf 1117012562409111604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853205) (lf 9150612004428334268512) (lf 14832853205) (lf 14832853205)) (node (lf 3391821) (lf 134704670638160) (lf 3391821) (lf 3391821))) (node (node (lf 47832447049751) (lf 918834384642424872) (lf 47832447049751) (lf 47832447049751)) (node (lf 1597507) (lf 9372062982216054931510) (lf 1597507) (lf 1597507)) (node (lf 6912811049) (lf 137998105182220) (lf 6912811049) (lf 6912811049)) (node (lf 900805696709787676) (lf 107761266884616) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 120956816359564) (lf 1035953265466703912) (lf 120956816359564) (lf 120956816359564)) (node (lf 119310502109321) (lf 1144046255204073530) (lf 119310502109321) (lf 119310502109321)) (node (lf 2040053) (lf 1130494776270176282) (lf 2040053) (lf 2040053)) (node (lf 954863185621057590) (lf 9932685332) (lf 954863185621057590) (lf 954863185621057590)))) (node (node (node (lf 2483101701) (lf 1117019160485757030) (lf 855775193363628070) (lf 2483101701)) (node (lf 26941055131661) (lf 136347495383092) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 9150539935839179931724) (lf 1761367) (lf 1761367)) (node (lf 3211543) (lf 1130507971886301232) (lf 3211543) (lf 3211543))) (node (node (lf 1302667) (lf 7822284264148849655836) (lf 1302667) (lf 1302667)) (node (lf 9076626847213796245654) (lf 131948912394292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843420) (lf 1103463281693196296) (lf 1843420) (lf 1843420)) (node (lf 3359067) (lf 666607517010395144) (lf 3359067) (lf 3359067))) (node (node (lf 14563860629) (lf 136347495383080) (lf 14563860629) (lf 14563860629)) (node (lf 117111478853827) (lf 981894675969933370) (lf 117111478853827) (lf 117111478853827)) (node (lf 69826572574827) (lf 1130496974890811412) (lf 69826572574827) (lf 69826572574827)) (node (lf 9328607272) (lf 666609715362562060) (lf 9328607272) (lf 9328607272))) (node (node (lf 1335331) (lf 954857684640104492) (lf 1335331) (lf 1335331)) (node (lf 981896882577490058) (lf 9371864829330008408128) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16712130775) (lf 134701180551200) (lf 16712130775) (lf 16712130775)) (node (lf 117656804573242) (lf 792716003158392854) (lf 117656804573242) (lf 117656804573242)))) (node (node (node (lf 1105927) (lf 900805692213231644) (lf 972874282441424944) (lf 1105927)) (node (lf 3154468903) (lf 981894675969933364) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348809) (lf 8412697198885266473044) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 138002266783818) (lf 3162407) (lf 3162407))) (node (node (lf 9731940489) (lf 9150620974244193681436) (lf 9731940489) (lf 9731940489)) (node (lf 532525) (lf 1116992771199549494) (lf 532525) (lf 532525)) (node (lf 1603336999258325028) (lf 1130511267736879112) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3285391) (lf 6493992579054663139336) (lf 3285391) (lf 3285391))) (node (node (lf 32437539397651) (lf 1008916274136809512) (lf 32437539397651) (lf 32437539397651)) (node (lf 8412670172895966150788) (lf 1080980466318344250) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139654017630414) (lf 16845537300) (lf 139654017630414) (lf 139654017630414)) (node (lf 94567060111404) (lf 855760899175350284) (lf 94567060111404) (lf 94567060111404))) (node (node (lf 29140078370853) (lf 954857684640153644) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 8855419045659984740416) (lf 1695823) (lf 1695823)) (node (lf 2089211) (lf 16442327072) (lf 2089211) (lf 2089211)) (node (lf 963875882433953856) (lf 118757322850326) (lf 963875882433953856) (lf 963875882433953856)))) (node (node (node (lf 900799099506311300) (lf 819740897712701468) (lf 1507408) (lf 900799099506311300)) (node (lf 132503030833297) (lf 1026937269984591924) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564368585) (lf 8855446079352376918102) (lf 14564368585) (lf 14564368585)) (node (lf 3522869) (lf 1103500669115629636) (lf 3522869) (lf 3522869))) (node (node (lf 7748434236364146507923) (lf 105557411659816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117023) (lf 9371864823832450269238) (lf 140200686117023) (lf 140200686117023)) (node (lf 135805726941351) (lf 134699569905676) (lf 135805726941351) (lf 135805726941351)) (node (lf 3219847) (lf 93467615510536) (lf 3219847) (lf 3219847))) (node (node (lf 981871590655615114) (lf 1035944469373550632) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 48933703852103) (lf 1080987063388209210) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023669) (lf 1130507970141470742) (lf 2023669) (lf 2023669)) (node (lf 116557561364532) (lf 6051225691885624573972) (lf 116557561364532) (lf 116557561364532))) (node (node (lf 56628540203047) (lf 9150485875051465343020) (lf 56628540203047) (lf 56628540203047)) (node (lf 101553901350691461298454544) (lf 8486421118188385828936) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3219847) (lf 1130514568150859812) (lf 3219847) (lf 3219847)) (node (lf 1144024265575612488) (lf 972862187813601306) (lf 1144024265575612488) (lf 1144024265575612488)))))) (node (node (node (node (node (lf 286725) (lf 1026937272333533268) (lf 972870983906312224) (lf 286725)) (node (lf 88859811120685952352403462) (lf 8486529189186280128556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 8486457146985404858440) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 1130534359360454692) (lf 3318163) (lf 3318163))) (node (node (lf 614411) (lf 963856087936040988) (lf 12751257662) (lf 614411)) (node (lf 1466419) (lf 1144030862041055284) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 9150666042126304673878) (lf 16711885001) (lf 16711885001)) (node (lf 3277119) (lf 134704670638150) (lf 3277119) (lf 3277119))) (node (node (lf 10182836931262867980292) (lf 119852807651368) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1144019871287656606) (lf 9150548930943806783542) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 135255904018598) (lf 1130496974353940492) (lf 135255904018598) (lf 135255904018598)) (node (lf 3441023) (lf 101164197216264) (lf 3441023) (lf 3441023))) (node (node (lf 18143888236557) (lf 1035945568885194792) (lf 18143888236557) (lf 18143888236557)) (node (lf 4899528713) (lf 1080989262411497530) (lf 4899528713) (lf 4899528713)) (node (lf 2056439) (lf 134700241387542) (lf 2056439) (lf 2056439)) (node (lf 123154631229492) (lf 693635711173345300) (lf 123154631229492) (lf 123154631229492)))) (node (node (node (lf 1597575) (lf 1144034161180262490) (lf 792723699739787300) (lf 1597575)) (node (lf 3288670217) (lf 105557411708980) (lf 3288670217) (lf 3288670217)) (node (lf 1531272257522401300) (lf 1035937872572366920) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326221) (lf 138001058709546) (lf 3326221) (lf 3326221))) (node (node (lf 7527046280383705464964) (lf 954848888547131420) (lf 15972810832) (lf 7527046280383705464964)) (node (lf 105015777091735) (lf 1080987063388209204) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101304989) (lf 9150621013826612281444) (lf 15101304989) (lf 15101304989)) (node (lf 3342673) (lf 16443441240) (lf 3342673) (lf 3342673))) (node (node (lf 84023517546408279781031942) (lf 105557411708968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 981890277923356730) (lf 14161584323) (lf 14161584323)) (node (lf 8120999977) (lf 1130534357749841932) (lf 8120999977) (lf 8120999977)) (node (lf 1035913685531148316) (lf 1071931485487415304) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 2080595991) (lf 1080990361923141672) (lf 2080595991) (lf 2080595991)) (node (lf 14497161352) (lf 8265042170506912530496) (lf 14497161352) (lf 14497161352)) (node (lf 8121147495) (lf 138001058578458) (lf 8121147495) (lf 8121147495)) (node (lf 100064887128118) (lf 693636810684973078) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 4630683653) (lf 136348770959466) (lf 11140644902) (lf 4630683653)) (node (lf 95119232770189) (lf 963875879145439284) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104419557713788950) (lf 9150611993433217990732) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162395) (lf 1130514568956166192) (lf 3162395) (lf 3162395))) (node (node (lf 927828394321723526) (lf 9150485866255372320796) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 16711622839) (lf 1144050653250650164) (lf 16711622839) (lf 16711622839)) (node (lf 7181475939) (lf 1103472077786349576) (lf 7181475939) (lf 7181475939)) (node (lf 3318163) (lf 693629111553441800) (lf 3318163) (lf 3318163))) (node (node (lf 14563844233) (lf 1008911876090232872) (lf 14563844233) (lf 14563844233)) (node (lf 125907840344261) (lf 1080973869248479290) (lf 125907840344261) (lf 125907840344261)) (node (lf 69826438324327) (lf 1130507970007253012) (lf 69826438324327) (lf 69826438324327)) (node (lf 123154362794024) (lf 6125012663782550487052) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 11208532131) (lf 1035922479140732972) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 8855392024062220468288) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781975) (lf 138000118136864) (lf 16577781975) (lf 16577781975)) (node (lf 125353654517818) (lf 12349259798) (lf 125353654517818) (lf 125353654517818)))) (node (node (node (lf 1122439) (lf 1080949679992406044) (lf 882809992917844030) (lf 1122439)) (node (lf 7449600047) (lf 1080973869248479284) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 8855446078252865290324) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162411) (lf 2007224) (lf 3162411) (lf 3162411))) (node (node (lf 1543675923) (lf 954857684640038952) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 8043645207327418089526) (lf 1564735) (lf 1564735)) (node (lf 134155788124324) (lf 137997836746760) (lf 134155788124324) (lf 134155788124324)) (node (lf 3424627) (lf 6272640657369000624136) (lf 3424627) (lf 3424627))) (node (node (lf 50031738707987) (lf 1117002666804314152) (lf 50031738707987) (lf 50031738707987)) (node (lf 56630687883331) (lf 1080981565829988410) (lf 56630687883331) (lf 56630687883331)) (node (lf 1657386792661942320) (lf 1103472078725873686) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 1080958477897957420) (lf 882806691430170636) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 88255274378863047984037892) (lf 1035922479140782124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731147) (lf 9150593972437638709312) (lf 7449731147) (lf 7449731147)) (node (lf 2089087) (lf 138004682096672) (lf 2089087) (lf 2089087)) (node (lf 1144019867529101376) (lf 855768595756744730) (lf 1144019867529101376) (lf 1144019867529101376))))) (node (node (node (node (lf 286739) (lf 1144030862645379156) (lf 12751192096) (lf 286739)) (node (lf 1035927981061849222) (lf 9150620983040286703660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916739) (lf 8486466154184659615816) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 138001058676774) (lf 3547567) (lf 3547567))) (node (node (lf 1663115) (lf 1035913683047710748) (lf 972881979022901310) (lf 1663115)) (node (lf 12282388643) (lf 117654858416180) (lf 12282388643) (lf 12282388643)) (node (lf 190221619183642) (lf 8486529214475047567450) (lf 190221619183642) (lf 190221619183642)) (node (lf 3162439) (lf 138004682096710) (lf 3162439) (lf 3162439))) (node (node (lf 10537312389) (lf 7113965608) (lf 10537312389) (lf 10537312389)) (node (lf 35738356162593) (lf 9371927874227233570870) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040457) (lf 138001058463756) (lf 6913040457) (lf 6913040457)) (node (lf 136348502523915) (lf 7453340364479616499720) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 2214830101) (lf 1035947767908483112) (lf 2214830101) (lf 2214830101)) (node (lf 5973286981) (lf 1080990361923141690) (lf 5973286981) (lf 5973286981)) (node (lf 2056419) (lf 16845553686) (lf 2056419) (lf 2056419)) (node (lf 131950724382772) (lf 765693303332274196) (lf 131950724382772) (lf 131950724382772)))) (node (node (node (lf 1335443) (lf 1117015862219309152) (lf 90165322760228) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 117653516009524) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307415701) (lf 1080973869248757832) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 1130514568553513002) (lf 3260687) (lf 3260687))) (node (node (lf 385055) (lf 1026906483658801180) (lf 385055) (lf 385055)) (node (lf 105015642841239) (lf 1080989262411497524) (lf 105015642841239) (lf 105015642841239)) (node (lf 8265136760400524181660) (lf 9150666050922397696102) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473749) (lf 5682227753418909384712) (lf 3473749) (lf 3473749))) (node (node (lf 12282224791) (lf 117653516009512) (lf 12282224791) (lf 12282224791)) (node (lf 1017928978064244931) (lf 105560230330426) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7583899689) (lf 134700106776596) (lf 7583899689) (lf 7583899689)) (node (lf 94560953106443) (lf 118756383326216) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 12819095707) (lf 139646433312808) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 8855337980866691924032) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800663) (lf 1130511268944838682) (lf 8523800663) (lf 8523800663)) (node (lf 1144014369970962486) (lf 765694402843901974) (lf 1144014369970962486) (lf 1144014369970962486)))) (node (node (node (lf 13221568645) (lf 1144050653854679160) (lf 855785095679164458) (lf 13221568645)) (node (lf 96768634470540) (lf 1035933474257109044) (lf 96768634470540) (lf 96768634470540)) (node (lf 1108004270019068054) (lf 8043744303011894837332) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178785) (lf 16845766704) (lf 3178785) (lf 3178785))) (node (node (lf 5435957261) (lf 9150548916650155622428) (lf 5435957261) (lf 5435957261)) (node (lf 3959775259) (lf 954863182198292534) (lf 3959775259) (lf 3959775259)) (node (lf 15369789635) (lf 1130496974085505032) (lf 15369789635) (lf 15369789635)) (node (lf 3490145) (lf 738665108095631368) (lf 3490145) (lf 3490145))) (node (node (lf 118757323341960) (lf 1080969471201902632) (lf 118757323341960) (lf 118757323341960)) (node (lf 125908377247941) (lf 1080976068271767610) (lf 125908377247941) (lf 125908377247941)) (node (lf 140203907735783) (lf 137998641971220) (lf 140203907735783) (lf 140203907735783)) (node (lf 126453166161960) (lf 693631313126834188) (lf 126453166161960) (lf 126453166161960))) (node (node (lf 11476983971) (lf 1144008871808237612) (lf 11476983971) (lf 11476983971)) (node (lf 121509793849541) (lf 8265105220901695832128) (lf 121509793849541) (lf 121509793849541)) (node (lf 2039929) (lf 16845832224) (lf 2039929) (lf 2039929)) (node (lf 9329000506) (lf 7969849206241004863510) (lf 9329000506) (lf 9329000506)))) (node (node (node (lf 9740061023700435124228) (lf 7084324429206577840156) (lf 972881985465417790) (lf 9740061023700435124228)) (node (lf 62126769446957) (lf 981896874993221684) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272279) (lf 9150611997831264501844) (lf 15101272279) (lf 15101272279)) (node (lf 3178801) (lf 1130514569895690302) (lf 3178801) (lf 3178801))) (node (node (lf 10403094675) (lf 1035922479140667432) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 864791191127326774) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449927751) (lf 16845438984) (lf 7449927751) (lf 7449927751)) (node (lf 3375481) (lf 747672309632122888) (lf 3375481) (lf 3375481))) (node (node (lf 85232590957989897410068490) (lf 1026932871938015272) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821735768226848774) (lf 1035947767908483130) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974448) (lf 1103475377260806166) (lf 1974448) (lf 1974448)) (node (lf 9060171828) (lf 909804095912099852) (lf 9060171828) (lf 9060171828))) (node (node (lf 125355869642914) (lf 7527136367765052981292) (lf 125355869642914) (lf 125355869642914)) (node (lf 53331750412361) (lf 8855473088855513284672) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204310388927) (lf 1130500274499485732) (lf 140204310388927) (lf 140204310388927)) (node (lf 1008916276754251848) (lf 91269800181786) (lf 1008916276754251848) (lf 1008916276754251848))))) (node (node (node (node (lf 1106053) (lf 1035945571099918422) (lf 111056043720736) (lf 1106053)) (node (lf 22542605918217) (lf 954863182198259764) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 8486484168583169130568) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 1130514568285077542) (lf 3227913) (lf 3227913))) (node (node (lf 81000834017446539126980612) (lf 1144000075715215388) (lf 972885277557702724) (lf 81000834017446539126980612)) (node (lf 1387137825643986964) (lf 1026940568519524404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224362949183415074970) (lf 1080983764853407834) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293511) (lf 1130522267282505802) (lf 3293511) (lf 3293511))) (node (node (lf 954848892909928580) (lf 100059450884136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953567416) (lf 9371972910223507357750) (lf 12953567416) (lf 12953567416)) (node (lf 7584145449) (lf 134699570216972) (lf 7584145449) (lf 7584145449)) (node (lf 85770967138332) (lf 882780298453483528) (lf 85770967138332) (lf 85770967138332))) (node (node (lf 120956816408724) (lf 1035951066443415592) (lf 120956816408724) (lf 120956816408724)) (node (lf 48933703852041) (lf 136347495776314) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859763) (lf 1103472078994309146) (lf 1859763) (lf 1859763)) (node (lf 100064618299446) (lf 972858889278324756) (lf 100064618299446) (lf 100064618299446)))) (node (node (node (lf 1089541) (lf 1117018061242564708) (lf 855785095410728998) (lf 1089541)) (node (lf 11476942986) (lf 126450682773556) (lf 11476942986) (lf 11476942986)) (node (lf 9002984002601856041108) (lf 9372026963314640552008) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195157) (lf 16845717546) (lf 3195157) (lf 3195157))) (node (node (lf 1187975) (lf 1116978477548388380) (lf 1187975) (lf 1187975)) (node (lf 7010591510958326464662) (lf 1080990361923141684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556769312) (lf 9372063014101892137072) (lf 193520556769312) (lf 193520556769312)) (node (lf 3408215) (lf 5682263782215928414216) (lf 3408215) (lf 3408215))) (node (node (lf 7896026205551422750854) (lf 126450682773544) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55531042054213) (lf 918844280247222330) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630361895557480490) (lf 1103473178103300116) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 100064618266664) (lf 6272559594774731063308) (lf 100064618266664) (lf 100064618266664))) (node (node (lf 10625612834976808796176) (lf 94561892728876) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8043708269824413548682) (lf 8412634137495366893632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986667575) (lf 1103500666297057306) (lf 7986667575) (lf 7986667575)) (node (lf 109960491499578) (lf 765694404723032086) (lf 109960491499578) (lf 109960491499578)))) (node (node (node (lf 11074183301) (lf 819740897712603164) (lf 972870983906623530) (lf 11074183301)) (node (lf 3288719399) (lf 1144019866924613684) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 8855401042256591503444) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326241) (lf 138001864130628) (lf 3326241) (lf 3326241))) (node (node (lf 3288604689) (lf 9150611967044938924060) (lf 3288604689) (lf 3288604689)) (node (lf 483373) (lf 1026920777309962294) (lf 483373) (lf 483373)) (node (lf 1035953273856082082) (lf 138001058430984) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391851) (lf 9127067656) (lf 3391851) (lf 3391851))) (node (node (lf 118759605043336) (lf 954873077803057192) (lf 118759605043336) (lf 118759605043336)) (node (lf 7822338331541218279556) (lf 1008922871206674490) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139654084813030) (lf 137998642053140) (lf 139654084813030) (lf 139654084813030)) (node (lf 136348770959400) (lf 747674506507845644) (lf 136348770959400) (lf 136348770959400))) (node (node (lf 15235113123) (lf 8486322023603420708908) (lf 15235113123) (lf 15235113123)) (node (lf 112713499443340) (lf 8412697187890150195264) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905708437688) (lf 16844898336) (lf 136905708437688) (lf 136905708437688)) (node (lf 139647037456442) (lf 909809593470238742) (lf 139647037456442) (lf 139647037456442)))) (node (node (node (lf 9740205152083120300038) (lf 8486276978811053899804) (lf 107764488208452) (lf 9740205152083120300038)) (node (lf 91882494649641645491159056) (lf 1117004865827602484) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709622493385) (lf 9371927891819419615318) (lf 123709622493385) (lf 123709622493385)) (node (lf 3309873) (lf 16845881406) (lf 3309873) (lf 3309873))) (node (node (lf 14161207443) (lf 1144008871808172072) (lf 14161207443) (lf 14161207443)) (node (lf 96114251522628260181950494) (lf 9371846809433940754486) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 56631493189671) (lf 1103464381473275916) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506553) (lf 8781397851398063046664) (lf 3506553) (lf 3506553))) (node (node (lf 120407194820755) (lf 963886874261880872) (lf 120407194820755) (lf 120407194820755)) (node (lf 48933166964805) (lf 1144034160575987770) (lf 48933166964805) (lf 48933166964805)) (node (lf 811059) (lf 134702523662358) (lf 811059) (lf 811059)) (node (lf 109960223064116) (lf 675621312663830548) (lf 109960223064116) (lf 109960223064116))) (node (node (lf 30239724216359) (lf 9371810775139363586092) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192781) (lf 9372026958916594040896) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162371) (lf 1130507971080994852) (lf 3162371) (lf 3162371)) (node (lf 1080973871060746312) (lf 84667764621338) (lf 1080973871060746312) (lf 1080973871060746312))))) (node (node (node (node (lf 1597573) (lf 1035947770123173978) (lf 828753601907441700) (lf 1597573)) (node (lf 2751782921) (lf 100062672109620) (lf 2751782921) (lf 2751782921)) (node (lf 1744981) (lf 8486529204579442917448) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 16845684774) (lf 3178765) (lf 3178765))) (node (node (lf 95118293049477) (lf 9150404801462079504412) (lf 14496235590) (lf 95118293049477)) (node (lf 11437512784544503578646) (lf 1144034160575987764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853197) (lf 8855473106447699329120) (lf 14832853197) (lf 14832853197)) (node (lf 3457357) (lf 138003205521488) (lf 3457357) (lf 3457357))) (node (node (lf 10256632915856606773254) (lf 954863182198259752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4765294659) (lf 900825483422728250) (lf 4765294659) (lf 4765294659)) (node (lf 8121098341) (lf 1103500665357533196) (lf 8121098341) (lf 8121098341)) (node (lf 954848891969896476) (lf 909801896486158344) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 1302559) (lf 1080989262411497512) (lf 1302559) (lf 1302559)) (node (lf 14497161412) (lf 1144050653250650170) (lf 14497161412) (lf 14497161412)) (node (lf 2007269) (lf 1103475377529241626) (lf 2007269) (lf 2007269)) (node (lf 963870384875814966) (lf 909808493958610964) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 4630585349) (lf 1117019160754192486) (lf 104464745218086) (lf 4630585349)) (node (lf 24741897609229) (lf 139646432919604) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 9150548943038434689100) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 1103489672657010736) (lf 3227927) (lf 3227927))) (node (node (lf 1695883) (lf 8486367050803601473564) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651826838) (lf 136347495776308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843416) (lf 1130484879457419272) (lf 1843416) (lf 1843416)) (node (lf 3391835) (lf 675614715594063880) (lf 3391835) (lf 3391835))) (node (node (lf 12416376969) (lf 139646432919592) (lf 12416376969) (lf 12416376969)) (node (lf 125907571876035) (lf 1008916274136809530) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856929871) (lf 1103478675661520916) (lf 62129856929871) (lf 62129856929871)) (node (lf 105562444922920) (lf 7969660049559096819724) (lf 105562444922920) (lf 105562444922920))) (node (node (lf 2617548835) (lf 963864884029063212) (lf 2617548835) (lf 2617548835)) (node (lf 981897982089117834) (lf 7896161332227578953792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130743) (lf 137999715434528) (lf 16712130743) (lf 16712130743)) (node (lf 117657073008698) (lf 7969786155846221561878) (lf 117657073008698) (lf 117657073008698)))) (node (node (node (lf 73735) (lf 918820090991149084) (lf 909823887121399856) (lf 73735)) (node (lf 4228243499) (lf 1008916274136809524) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769431) (lf 8486484175180238897236) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 16443179088) (lf 3211559) (lf 3211559))) (node (node (lf 11879456909) (lf 94561490010152) (lf 11879456909) (lf 11879456909)) (node (lf 532509) (lf 7379562420672666271798) (lf 532509) (lf 532509)) (node (lf 125909316706469) (lf 134699301781512) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457393) (lf 828752500516749320) (lf 3457393) (lf 3457393))) (node (node (lf 50029725442067) (lf 1026930672914726952) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412670172896167501956) (lf 1117009263874179130) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1974385) (lf 1130534358286712852) (lf 1974385) (lf 1974385)) (node (lf 94567328546860) (lf 76970511826956) (lf 94567328546860) (lf 94567328546860))) (node (node (lf 55528357437477) (lf 963864884029112364) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465227) (lf 9371927879724791709760) (lf 5436465227) (lf 5436465227)) (node (lf 2056411) (lf 16844980256) (lf 2056411) (lf 2056411)) (node (lf 1008911878707740736) (lf 738675003700281370) (lf 1008911878707740736) (lf 1008911878707740736)))) (node (node (node (lf 1138699) (lf 85765799706652) (lf 14497022040) (lf 1138699)) (node (lf 132504104607889) (lf 1035944469373550644) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711885013) (lf 9150593984532266614870) (lf 16711885013) (lf 16711885013)) (node (lf 3359031) (lf 16845930564) (lf 3359031) (lf 3359031))) (node (node (lf 1220629) (lf 109955995041832) (lf 1220629) (lf 1220629)) (node (lf 140200551833759) (lf 8412670160794827784246) (lf 140200551833759) (lf 140200551833759)) (node (lf 135255904018658) (lf 137998104789004) (lf 135255904018658) (lf 135255904018658)) (node (lf 3416479) (lf 855785093397463048) (lf 3416479) (lf 3416479))) (node (node (lf 981870491076804746) (lf 1117009263874179112) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5436416071) (lf 1117015860944044090) (lf 5436416071) (lf 5436416071)) (node (lf 2056437) (lf 1103489670912180246) (lf 2056437) (lf 2056437)) (node (lf 117656804573236) (lf 6125012668180596998164) (lf 117656804573236) (lf 117656804573236))) (node (node (lf 88858040197222780681601030) (lf 7896161321232462676012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 101553901350691461164236816) (lf 9150503904843137646664) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3227907) (lf 134701180911652) (lf 3227907) (lf 3227907)) (node (lf 981896878281670732) (lf 118757591285786) (lf 981896878281670732) (lf 981896878281670732)))))))
set_option maxRecDepth 524288 in
private def p27483 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7d689181f50036447c8b586052376452a0fad1230c0a46ec0fa911f22d6452e8b4821d224623c471b50cf8bba155c2ae855f07ba17f2478c25700c617740e1914b07ba15742ac84e90abe433c8c141f58c0a45a48dd825703ea018c89185df0bba00bc0148031237a03142ae8559077e13a42af81af22d607b48d68e370bbe23a44789117076246728dec031005200bc30291692376095c0fa80632246177c2ee8305061607b48d688e911e21cbc88c83dd076215742ac83bf09d2157c8ce8e2ea37717740cf91b986120b0c182515b9bb6068c6c2515983423792333c19f1b8e06840d18da103e635c2302c21d0ccd1536302854c935f047c07580e71a591536031862f0cc602cc2a682068ccf3aac0fa858f0b0e14248ac46018df6199a2fcc3e907c63a1212dc06304b602cc31686010cc218a42fc866f0bba070c8c1911d229613a414c915b060626bc185854104ed46de0468233046e08e40de914aa36b02cc8d9d177223946c63768660a35f047c6b851ad842a086c66451ab8ca646a63768616a34b018c10d91a4a34f060c0db4e278c02389a8d2c03b00dd468e70b84f91d01188637e8620a22f445c13951a180a6028a8c9d193232d197e04280630386460c116865f233f1bf43345177a2ee198264ac53d1929467670b8ce32306034c867519b8c521bec30f519980aa029a8cbc0890092028a8cac5dd172614f45c651938bc2464609c8196a2db0f9c1f48e808c131a6405986090c65181e32e86650bf2181c309869722d9463e31680b2a31b02cc314862d0bf21804309869322db45b4039518b81660dac31691898dda1a4a8c3c06300ca38528c2c1bd046d460e0e18200a30300bc11b517380c607fc88e81bd046e388a8aec3e91c8507ce04581f29c4f18fc08f423b9d56389c11d8e68935b26b4114893aa2af01bc002811e8bfb45cc059423ba27e448c03585df0bba0a94184820b017a03140cf8033037a071c1df91571c9e018471b8e990bfa08ec11e8d029c4f01ac71381c722ba39a28bfd179016545d68ba80b2a2fb1bb431f517b8bba2fdc5f9854717dd25362ee894d12a614f44a751798c7e45de376862ca2eb181431751738c6209d43038676a2e336e48b7c1a71b1d45b6004836aa2d7020c0428da0a2d3036c0698ce6a2cf014c0f651658df618ea713ce2700d6163c2c3916389fe08328b0c061007a034403780b3222b4454309515f80d64576152820a9c4f02248aa824d1d5617842ef801d005e00cc88f8e2722be02e4062819f01460efc0cb8e37037a45740308e051c9e088411d85fd1cba051467145fd84c202141f38533045a19a42fe862b0166035c6f2515f8bba0c1418482a5063545762ee915706120a941598d78a2af06c46c74e27811245541268eab22ae0a94104915922ba456c713515d8bba26944d785410ad626b28adc5dd045224fc2a38936a2b3177447888f70a8e23ba8abc033011245542ef85dd061203141df824d1c6e3a6429988f105ae24e28aac1cf046d454e0f08c78a2a344ec327514f8bba0c4c1528302a227444c6f3514d8cc618163028641023d452e12b80630bba02cc88c862d061618041818661053207fa8a4c30b05320c0a893d1270cb9451e0d3811ea19b09c486681fea28b1bec32e514385860c6a8a0c6fd0c9144fe1278253227b02340e48236a2771bec34751398c9244de37e862aa26b06dc05991150c9d44ce2ef9131811605f2897c305225b02e4140511f835e441a1f8c21b01ae447c03181b70c9e194c32a85f90c02181431486170cea02cc03b827707e23a92895c11f00de44a631d91278df6184a31bc6fd0c6d44961528308a247023411951218c0e199236bc7050dfe1b5a88dc6650166181c31841f38bbe446a0f7c1ef003a07ca88fc19f0bbe06840d18dbb1b22022c88d511d838607fa88dc0f5030144661389117816619bc88ac6fb0c51444e06c8ea4a2230144051510f81720c22886c06b0dbf071c105460b8c161b7a885c01f221300cc0f651078bbe44160458180a20717742ae80c5060944062a785f28d07172c1618133051e0aea307c5a1068a12a421941d38c1e1a0a0e8c1d103a6166a04ec4ad013943fe2ce847b0ba943f621190fb8d621744306c60d0ded18463088700a1f304cc15e50f78b4a17b2308c6110dde174287ac5b306ca1112879c5bf0b3a0b142ec50f18b4a1742877d0c3006943b62d885ec8cff1c0c33f50eb896a1aac37f86caa1d304440cb50e78b42102c23684ab022210d2872c4050845438e2de847521c11b9e373857a8d5b1bd435646bd8e061af2870c59d0ba91ad638186b4a1bf0c6486ec27f018d027604e8198a1b71bcc37a86cc89c3167c27050d988b2435e2018420a1ab006c0188356a1a72e3c28d893aa1a34344796837f1e4543461ca83831e41433e13990cd8cba1bec33750cb8bba1792000c009000a00041f0837d087e0da409090c98d2a431e36e8640a18b02fc0618034a187072c0e6859aa18312941ec50bf8062045a85ec4a507b5176e2ce85da973317745cc50bb80ce038403e44518d1e1bec350444b88a2162c22550b98bc2130285bc5910b0642d625685e4a16712942f250b18bd631f63778c678e061c0262bcc5718ce116c63e4c5788be119462b50af8b561742208c40f082200d2856c407091942ae1fa83f91885) (q (ReplayFast.packedGroup 6 0x67c336911501a2017c04191ed0c76190437d86dd0c2618bc33185491a16457401c821700dd19b6068821b04ae44aa2a4c05f033e47b432086dd0cc618ec37d861301a203142ee8549043e44ac0378265000e00f433691618406381e274855c8cdb38e411a8e068a93017c0cf91ed0c821b74336808301a2031405c81c304ba0a0411c8549045945760cf80c50bba37bc0e1825d0166081c8ae84e90aba394288ac05f033e44548f6863b0df6184c32086dd0cc6458410b821b1c9e34b4702516181a2067c062805f0bba44ac037825704ba0994003803d1bde080c34484e90aba38e288ac0d10236067c88a912b04ae09746d186891b41445608d821b042e34c688a8da2823734c408d8e1e8d1f097c12a8e3c823747dc08d9219035e067c05c80bd00be177c73b8de51c6e0344042825f06da02cc314862d0df61bb430f864f0c7e485408f830b061e039400280e71c9e05fc6ae8281030646ec11c80931a490db6746821387c23a8a08dd2191a6206bc0cf80c5018202f402f85df0532387c73b8de523ee034471b808504be484c702803d0382488c8b0806f0c261bec34785f7244a3a641df8e8d00660c741928213002a39fc274811b06f60db2912c3e51d19488e14c8d311c3e484c1128e049a7300e401d8d05237634e2910c2671c71487e06880d51bbd48761878276a42f47dc6f5921381821b7a8c2c37b06d54536274820c9a6307cc6c7806d1a62453406891691b954536698914d22af086c727514da42e067c90982632257017c32186c70cca07fc0078007225534c690b819f017a017c10f921304c634c432186c70cca44740ff91851c6d190e02f861b0c86455a698c21f2426098c90b819f00be03440648cff23761a246988dc701ce453488e5177a2ee0812587c5df0bba2c3c1758ad2a42b067c05e805f0bbe047c0db80e52429485e90b9218a4370c2c11c8280a43307cc6c752178536484a90ac18302fd484e0d78e768a9309740e180850bba18bc33180b3040e13a42a4855d1d5548462ee91bca41f03ac0d3808505a20a6c0b491ed241b45f43255137802a02cc89b85fa9bdf37bc89e8e22a4170a9c8e85207a40e36ea11ac1c9046948261df8dfca40f0b4471c46998d161a62344c089048a08ca326c6890d8e1932902c2d51145466e8cd80b2a407014c1239201839207b28ffc6fd23fb18ac059513985a202cc89c8168935f177c4d7811f011603940bf51fb833e44cc8b851f99c460b4471e51f7811a455211ac08d048608d28fad1ab036d47ce0e3915e970f0b545c351f18b1e161c2824d3580be03248f84cf5807200ec69a8cf5170a35028f8c09300e247be8d48622a3db03ac08f51eb85a208aa8f4ca6b05aa2d2a247c407091d479e2ee91e5835e0c128f1c40508414786042822a975b0b4c5d651df8aa215a20bec08b0bc2177c14080b901be05f48ecd10701de067250fc08b0bc2177c00d805700a6287a8eacdb90d5601b48ec91d50586476e8ed8a38a3bb0b5c51c51db85a629428ecc6ab1b7201b48ea82c323af0b5416d8b2ea3ab07cc2c98587029a033415d51cf80be03440d181b7023e472e8be8652a34300e401e8cfb222b3664696c0df04920a02459c8c105a622ca5ccc2d511652e1604480df049246825bdc38116cb02cc88a807096b7006c0248a1f833a05fa355c6ab143e1aac8e785dd05de472a577c145062d1aae3558db88f9b178425e46ab83e6363c56d8b990b62177c5b891cf15de2c6c173829b0d560c5c1648b97170a1f345b28b5b080a2dec69685d096cb177c5b885e10afe164421a90e708aa2d948e2c5d1080e34b637886bf091d1f363e687cf0bbe05fc017820b1c3d2e168e78aef16360b9c35587cf15b60c6451c829b0f9a47142f0857f0b22367469681970dbe22cc1058d9903ea040c00e81e101be2d6c5c280a5069e10e2355d1cf15de2c6c17386ab172e474e16483168d572b6c5cc85b10d562dec8e98b5a96f711542f0846509822dea355c0ff0bbe2dc42e886f10dfe1aac8e990e516b5474e0888a3905c622ca306c60d0d6147462ee83130605287e16a8a1ea39f177473b83091cee06bc6dc51cd8116177c0c0817d0bc200bc00d80ef03da09240ce46bf8dfe1afa8e5c2d51581436e25b90db0ba11bce37a86f2a39336ac0f98d7ca38f1bfc35544bb88de12ea8e2c93905aa243a8e1c3bf1cdd2bbe1858aef23862e6258dcb2f15df177457782e905de2fd2577c5dd16360bac57751c385da2b6a8e0c5af0bd946fe0458232a37b06bc18441f3835a07ca8ddc08b0bbe03bc0c8817e8e031c0c38090f6a37336842998db2a33b05946dc51118bba3aa62b78558815302a47344de986460052475c5dd03620a9c18448e7844237a2066c0ef223d02a606685e1229623c40d780a9032e04440a4810f0976444447388f511d611947545111828a088c1138ccb1992214e0e381ec815302a4435872f85aa21b2054c0c5017202f405486051a4a36e40c38de48c0b02e405e9110815317842ef81f5014602a400f8055077e0f520fac1f50c0a33d40c28cfa8c0b06340c38d2c83eb34c46ca818b19fd03362f0857f0b2218148dd81f50296051421a88f1017206bc0cb919710a61cbc06680d719fd23c62ee91b88e5f0874891872f11ce23c446f81031a79214e10e8852a297177416482c70605) (ReplayFast.packedGroup 6 0x84c08d800323ee45ac0cf805f129a02cc0518674963745ac58d816f1a0f03ac6c74b1b85a238da33ac26f0426000c08d80c5018202f42ef8b1b077e19d41928dae8147000c8fb8e370146046c00191f722d609bc0cf805f04262534059862b0dfa19a432482d102d2004400780eb045608e46be838507023a7c6c4813d01d2355a11fd1f71c6d06261e083ba8147046c00191f722d609bc0cf805f04262534059862b0dfa19a432482210172030405e8183031208fc0fa8d0305a2349c0b7800f01d208ac6a5823900aa028a681cdc7030a34f211fc1890306046c00191f722d609bc0cf805f04262534059862b0dfa19a432480b9017a340c1688d9502de08fc008800f1a2a08ac11c80a31afa0e0468e4d038306046c00191f722d609bc0cf805f0426253405986290df6184c1108e311b8e0e040c38d07170a37ac01e80708313060c08d800323ee45ac137819f00be084c4a680b30c561bf4334822104d205846ca823f0312001c01e8cf51bd6340c6d3822a8313046c00191f722d609bc0cf805f0426253405986290df6184c0c48ddf070201c26dfc05f024108fe0c38dc71b7e070411f822a9cd702e405e80a51a49345600191f7042625341378221023645ac0cf80b9018201640288d071a4e34526cac0030182163c2c381c722c535f608d800323ee45ac137819f00be084c4a680b30c5e1b74343862d0dda1a4c11080b901820dac2748d5d84220a0414c830b05e1349e02f80b30c5e1b74343862d0dda1a4c31586fd0cd20dec18f836b09d2083410881bd053208ac90d82f09637000c8fb811b15cf47548dc8dba876b14cc1da49ad85d206da4a6c25f244119d631686ed0d260c74019805f06f645341b5454b8532082a137c21307d20f8475242138426017c062819f000647dc08d916b0bba1574274854b070e09bc34986ed0c5a02cc319c25f1c6d09be02f836b064609ba2fec5df0d4a1a9c376868b0d2618cc1b580b3063a0c8c12f83bf1c5d152e11080031cee15168a78e6884430884727453f8a6608c4117800f05ca05a21f8c25f05a20044009816f076608c2110c0c50bba3aa411042f5844e0e1c02f918c84430884001823b1ba60fc400191f70476245c110811b22d6067c02f85dd1d5617e4059862d1b2a371c18c86ed05a22cd459786930a660bd21f8c003044208ec1868dd285eb17e42a3826f818a02f402f85df1d320efc746831d064a19d2116c00323ee38a408d916b018a02f402f85df007a070400a822d063a14cc8e14221800603142ee856f0ab208ec2a58221061e158473c42218ade000c06285dd0ab208ec18c854b04de47dc48b811b0a8a08846dd8e39161e09340e3800323ee046c9038dbb033e030402f820b1cd60a6415482f11b220fc434242218236000c8fb916b033e031406080bd00be177c29f911904420bd41059217163600cc0e3853324110bd608d800323ee45ac0cf805f0a7e02cc31786dd0d0e18a437d864f0bbe0a6417a82f10a7a36e45ed8161036d151608d800323ee45ac0cf805f1b5639e429f80b315ce446229fc5dd0a7e15145fa426f818a17742ac826f04da17f44a68e788bfb09b4137892704da09bc06285dd0ab2046c00191f7129a481a2a5c003018a17742b7855904760c648fb854b0bfa2cc45f982291c6d17f68fb830f04d626b4714454b800647dc06285dd0ade156411d89170632046c0cf805f1a4e45ac2ee85fd17ee2cc45f9854b240e39e2693c30f1cf217e4187811b1b56000c8fb916b033e017c88b80b315cf08843168df715ce1bb49098d7d0c7e0a648f64d0ba2da3a3c1f28e9a97bf18a40594b0f861e0b444ec4ae79bee394c1549212922f1a3c12c8e288dcb0314339c5dd0ce5000e06285dd000619ce8f8855c8007000c0d886730cef19dc13282671c2119de71082631cf119ce755921f000606c408d8e1f1cee36e43398e3705a217e43398e370386046c6dc8083033e031405e805f0bbe02cc315862d0dfa1bb43348693046214cc74c83bf1d1a0c7419284f90ceb461473f4673823636e4041819f018a02f402f85df046e00cc0de81c9077e381474c821707ce190c27c8e8c8007000c6c74643a236080230bc58f0b0e14245c64003800637922a4c6ff0dca15ea2a1c2eb122d0fc6376863f23d90fbe2ef85dd161e0ba41768b7684e3177c2ee8ae717be0bbc59340038c86342c70f80d100be15241f786530caa1bb436e86170cc218bc33a800322ae01ba001d1571c9e00e40038003006e03440cf80c500be177412b827104ee02cc10081830abe150c2ac83f084e3067c06280b9017a177412b827104ee02cc10082390abe150c05185591a4d0fbe2a49157033e03440db81bb0a92046c02f8db90106357433986770dda1b1c72786170c62095c03b80b307de3a8a6aec183030a061c7278d251aba095c1388da7847218122a4c5490532343e8e88e688a93046c0cf866d1a1e368c6d383130a91343e0cf866d01a2017c04180eb23da473c31d86410306061c37d86dd0a92184c31786631b3245741898d0e9b33017c10b803d00dd343e6878b851be5190e2ee830b0c860a641818d0b8232046c0d946438616387c2a4c0d10236067c33685491b46190c6cc82351b42097410f912a8c87034408d819f018a017c2ee8217037e44ac32182650d8e36ec33291608a93))) (q (q (ReplayFast.packedGroup 6 0x20c02f81a9016619cc31686ed0d2618a437d86131d560e041f082211a2213e470f4b1b9cee0e041f082690106017c0d48e790cee02cc314862b0df61bf43098649172a10f458d80c302b60564001805f0bc2164c2c38d03026e0ae409d8071032e00f467a4b1b810606a402f80b30c561bf432480bf02b605641378b1a972b18b437686930c521bec309838107c2017c5ca4e7983520f84041805f1cf202cc1318e1e9cf30fac1f0862b0c5a1bf437686490d2618146888df789e6387a681c1a9017e020c01780e501da08dc0b7816b05a2340a302c1a902b6020c008832302de0b443024d7d816645e40904b9580e200241b448eb82b217740d091711ba61a5615983088ccb177c318c08f077d14fe03580c687c734743448e3084ef19243348276861b17741f18ea91d1d0bd6172822a8443017c11042f389620ff213bc2d104be06a4041853e84c3086c14d912a8427084c74083df1d09084e1f283e11d25057e12c82631c15056e0ad815f1d1a084c90f82311cee23ac755827704c20fa4041805f0386099427c91570c8508c690f808303520b4475582611d1a0fa41188e4f05ea3a8c2ee85630ad62e742a38b9484630c347558e8d07d2098402f80b30c521bec309862d0dda1a4c318806b0c5e1b74343862b0dfa19a43508ea305e63444274820d042206f414c82310a8e0bda179c261011e177c18e8013077e0ef411880bb07820bcc29e83fa8c633aac74683e900be387c27c83ad84420daa109c15b1d56057c74683e9010638dc34a82131cee06a41d6430d861a3a321d6ce8d011e09bc186c3811d45057e90f815e84b7387c755858f0b0e3a3428484f91719057e0ad8eab1d320f9c0af8e77042638dc299825b04ef387c2a2823a84b7056c75582131c6e020c0ac82651c9e086c12d919d1271099600185dd1afa0c12109c0830006017c2ee808d22aa387c11b830904ca06f40e482991c0a085c0ff86650d8e18c48ac80b282bf056c75583e70106017c0d48267016618ac37e86490cd2057c8fb8e370a660b441098231001e05a20afc15b1d560f9c04181a900be099c059862b0dfa19a470f815f1c6e14cc16881c30461057e70f815b1d560f9c04181a900be099c059815f1c9e086c2b08267016618a437d866f061a09da0afc08d0c561bf42fd86290df6187c041805f0d1208cc11b8d25047206f401c845101260eb40af80149bd3453c7304dcf81760a126d3c32501be0f6a179d1f7129a0bcc1858d958ad20a1234ac0d3019203547188e4b0d123472228c039012d056e2ef815b011e0fac1dd83bf1d1a0f0418e83251cfe0dec75183e101aa17742ac855d0abe13a41fd84511a21058e06983e505e9056e74c8ea307be058c0ad8e3722b217742ae84e91d32000c6a58e7706121a54746816587be017c19181649a9717742ae84e907be0354041805f04be02cc315862d0dfa1bb432486690d260fc47468d1180be05961c0836a82b717742ac855f1d4603540b280830006017c0469155046608dc70f8239004a07240638e0504fa085c727825304ae445c04d815b10b1058e74c8ea3017e02ec74683230702352c73b81631c6e3444475c8eb22dd181e88e865d0c0e345637d84e90cde34542ab4d1180061774182830907023a6419183df01aa0594041805f0d2a0dac27485570abe344412a8e4f1afb0c4c7344d1187be02cc314862b0df61bf435086691a211a5614c8e9907be0354041805f0d261a5437686dd0c5a1904059825d1c3e0acc42fd1ed1b1d058e00185dd06120a6475180d50106017c8aa82371c3e06f40e48e05042e00f403986130df617dc00a816302be217a6a5ce8d07020c8c05d80bf07be03540b2808300be17740d4826f1c6e097c05986290c5618b437d86fd0dda1a84334869306d613a42ab855f1a230fec1e083af07860f141178e7f1a4a08e48cc426f80be455411b8e1f0392098c1378e0496df1a841fd4b0f8436190a0b3c23d161d05960b2816102ce34446c780030bba2dbc73b8309060a0a641858d27a39e379268ac55f04ed34460b3816516de39dc475c8eb1cd1217e751808307be217c71b825d2369217e75183df0756020c0ac85e1236e393c3448d2507b206641e2885e96df020c1688e37011a455433a82371c3e3a640de81c904c6381401e8ea300be03541ef80b30c561bf42fd8de91d1919d604682370066177c1f583be8c0b017c6ed8e2f1d2603440469155046e0e0470b81c904c637f4137c0b3042e00f431691a900e5000e90f8002845b071c124916684430024038421385a214cc172822e82bb0f7c752411b8dda17fa051c94d0c09000e746811b000647dc8b5819f00be084c13780a31b76368433a82610165028e2ef815d01462dc42ee8b770426163c2c38eab0a8e13fc5b740a384de084c08d800323ee45ac0cf805f0442028c0af822c82bb057413782130236000c8fb916b033e017c0518221844202ca302ce2904c239e2110c00323ee181475540a38c5a1bb431f86290df6193c05182210006046c0cf805f0bba06cc8a78dcf1a2206dc8a491ec9a23363c051c0a3036239da0aec15d045918161308e36845b08b41108545000508b60c180a304de084c110811b000647dc8b5819f00be38a473c8dd304c206140c380b31a8e34443158b850c0a1bf46fb82390bf619a411640a384de) (ReplayFast.packedGroup 6 0x8342748237129a0e0406a83dd0022017c1188e37010a02cc314862d0df61bb4309869307590ece0d58d911b0a0bd62998d7084df0a6c08f426d83e6164c2c382c1017e177c0018181005e08dc07280d5002208c42c3858f0a12253402f85dd1d5638dc70f8d8f010a13e40e1829b0a9a2c6212bce3909f2382211dc0111b71088673b8011000617842ef822104de088411d801104da17742ac82570ce509b62f085df011602240478cfb07b21ffc6d94257802201ac001853f21ba09f40be8db88443095c1108ea284af004411883dd018602fc90f800300be177c12b8db1010a097c0f981810166360c072862d0dda18fc08f83b305363852110c3eb1d3209b48fb801104620f7406180bf243e000c2ef8221030200bc10684e90c660592110c08704da47dc1c0801104620f7405d80bf243e09a402f85dd1b42097c110816501660f041e183c509d218a46d78cfb0aae1bec02a80a70c2609ec8d08d31044a01ca136c3eb1d32004411883dd017e000c2ef826d030200bc11b82f504be0ed61318e0885eb487c6fb816484db004411883dd243e367413184f302c908ee73b921f0022000c2f085df04da08ec137cdb5047f022c8998181004603bc17a80c68477487c1368011000617842ef823b047e36c40459133030214fc07782f4847f487c13686728477177490f826d0ab2157c11f825f010a004402f85df07c20e0411880b3047618a437d86a107f636e474c83c101160eea136c01104620fac1ee80c3017e08fc12f808500be02cc31686ed0c7e09bc1d9826d1d450ece008800300be177c6d881f30302360c01780e50a96047a137c23f010a097c008823107ba017c059862b0dfa17ec1f580bf07660db41378e928767021400891d50006017c2ef8db11c2a3a040c081c30766039407780150076353a1b6c01104620fac1ee826d84763a6211fc23f04d90bd606f819c84e344ec309426d8ce609c400880bf07d609b412b82590462098c1374271819203541f1426f87ba08ec75142578022000c2ef8db104ae38b2136c0110006177c6ce82571c11096600880030bbe36cc7178257a302060211dc01123aa0ebc11042318356363c0f98db88443021c1c0805f0bba059405984e90c52155c37d855f16dd059602f80870c120592008d21f002106261f7827082b70f7488840119d460994746801102b6177c2c785870bba09bc2b5818904763aac28482f504ae382c27c8c951921062673f826f046247dc051815b002215ac12c82210702020c02f85df016618a431586fb0dfa1a8434d826d1d5638a42b183b510460fec0c48e6e84db09bc11891f70146020c02f80b30c561bf433486490c521bec309815b002215ac12c83811c6e0b441364231802209bc2b5815b0106017c2c785870cee142411880b303523aac17a8e3c8463161c2c785090ad60e0431486fb0c26393c11882f58ac6095a118c05f04623882137c01104424442118c21b00ed08860088231044208ec73f815b002208c48fb8221047615ac12c80a30702020c02f80b30c5218ac37d86fd0c2619243348e37059e09b60ad808300be177c0b78b73000a003c039826d045509662ef85dd23f239445b88b770a7a2dca110c231000617741108e7f0d2a45ba110c231000617741108309054a39a2110c3eb0022020c02f85dd04b21a3c110425987d608c48fb80110106017c2ee8e291c46096411042318022056c2c78587046215ac2848eab04ae158c72742578bbe177464c8c970a8e324a118c3810022000c02f85dd046202bc73f8e1f1c9e0c14184821b06160a6412b86071c6d095e05f8237046606f411c90cc84630044041800300be177411883090532387c727821b04ae02cc8d980bf0702000c2ee8305061609bc119823907d6017c059862d0dda1a4c33082f5219e4464274821b02ca385a17ac0030bba0c2414c80bf1c1637bc10b917284df017c2ee8e231c12095c10d80b3172a34543144231817e0e04008815b0106177c70f8e4f1cee086c1378e3705a224c2110c0b30c0a13a40b6c56f0aad00461b68221000608c400882211bd2004411091f702b6017c0418e7102da38c2008c22100060044118c1a911d5004617a8e8d002208848fb808300be217c05180b31cee18ac37e869b044247dc0ad80831d5638dc11883b51d31217e1c0822123ee39dc0ad806d0bbe38dc6a582d110be3a623ffc3c50ffd217e3e08b3d07760efc19d83a28a8b472c0dd43b586460ed2008c01105eb15141104011802239b411091f705ea00440ad85df0bba3a3c71b82d116e22ddc29e856916e5004673f8e77044247dc17a80a30106017c059862f0dba1a1c31686ed0d2618ac37e86690c9202ec035815b047e0b440b78011001e344411584e90472357217ac22123ee056c041805f1cfe217c7368e2d02db0b4412f80b30c561bf4324866902da05bc00782f49cff06a473b485f9cd20fac11091f70106017c42f80b30c6639da42fc22100d6017c31686ed0c7e1814274821105320aa442f46058c5a1bb4349862b0dfa19240b28d110c0a39ba132c3e11d19088613282209cf345dc059482184ba447240fceab1c22177c2c7858709f2142440f8821018d08861108ea29a0702340634cf5811e0eea5cac05f016618a437d861300e6001c3214b1b84fa031a110ce8d1cee2c6c339867707c2)) (q (ReplayFast.packedGroup 6 0x2b4c1d78acc808708643214007808606cc003404384da04fc73440079b7239dc0418257000e02341198239046e1a2411a9187042609bc11d8e99230e020c344808d046e06f41198239046a363c0758ea31d1a3814692832300860f140678097002a046c311426f800609bc671423b805e00942c985870b2204fc15c823b026d09be0018ccb19ce332465d826300860f14067825ba336025a003c00704af39fc1188daa800f39dc2c3825b0b1e142412b8db90b26001c16082d104de385c6c28e9b23460a6c56c426f84ae096c6dc85930b0e001c160816322d60b446859187059a0c347108e1904de370a186c29b1b06364417a84f90c2d0b362c3858f0a122b6c56c85331c4213cc747425784b636e42c98587000e0b047148e091ae20a6c2c785871c5a142412b82cd15b1096e6dc800702c645ac73b8673230e096a13bc5df15a609ce70f829b1b1d096e1ee8d8f1c3e379475180eb053603648ba40079c6e001c6dc82730b0e163c284826d01c2178412d8e6f1c2239b4755881f09f214cc5c681612322236212dce9905a23aac299825a84e7001c1f6426f81b247fc13b426d800633ba003c67302c6001c130cde501b23a8a11fce9301b2376a11dc1410891088673880d91ba508160018cc501b2339a0b1c16304be09747084163876a38a2003d16b1c6e001c6dc83dd230e02cc31586fd0cd202ec140823902c60b4473b41638456070c70f4007862e000c09f8cee800708ec00380030bba0c14184830b0532177c045800303020394899818303e6349c6c74011a3ce484418982bc800f39dc1108011000e058c8fb8259040a08c474685df011e000c02f823b03020db401880ef077e0ef41ee83c11c9e08fc13080b3010a38da130c6290df61a8475183810ac60fea11fc05f1c72357c752808500762dea102c3eb2221058e00882310442057c00881631c8636c470a80d303e609820b1c221000e057c0b185df011e000c11d818100620efc1368ea282c70044001805f07d619d43328031064a441c6d78da31b6236746d0803f06f6034c10d80730c261bec32e84f32305001e00891d502c6001c8fb869503e60ecc0b1800723ee1a542ef808b00060604072802f04420db40f9894d047e017c1028d851c5e021413780b307ba0c34749426f80d6017c304420582c6001c8fb86950bbe022c001818101de0394017822106da07cc00891d50776253402f8087040a05740594205802247548fb806b00be18b4376863f040a14cc2a591ae840b18a437d861300be357c01d822700dd001e00882310442058c11f86770a9a0db40f98007075a390a003c1630cee088411f854d03e6164c2c382c10c0e001c0aec3e702b9001e8df8239010e177c045800303020394899818306da07cc02f80b30c5218b437d86ed0c3e184c31f860504de001c69c80931a0a01bc12388e6800f021c02f80b30c5a1bb433086290df619bc30f82390022475410d8273223214ec1f78643040a0ebc00381bf0536025c6b4824719f109be02f8d7504de382a303c5df0116000c0c080e503e61ffc331423f82c608fc8fb801123aa3a6471b83e38a663aaa17ac2f51b210eee7238e230a66394211fc0110462387c0b182210cee08ec1f1836d1a1608fc72791bf04720eea1f1c0871d310eee10d85870b1e142402f8eab2232445c27c919505d239e211fc23b06da342c02f823f1c6e3aac72380850386468c58741638442058c888426184c2360a1d6ce1704c236121b6c0d101a6372a11fc32307ca021c0af805f016618a4315862d0df61bf437686130bf6198411f8e1f0bbe022c001818101de03940f9805f0386005401d8d411a56086c14d911c847f177c0458003030203bc7118d3d234a38220b1c2210022000c02f85df017e030c1ee921f046208ec0f98181005e0394077823704b2058c7218e811b06353c04380b30c5218b437d86ed0c2618fc8d2811f0a9638520b1c221017e177c001823b030200bc11b825901de004411880c3047e0834274816284b31a3c48b8e2282c70f8c7188e931c9602140b1423f817e177c001822104760604017823701de03940f980110462487c1ee805f02be096404280b30c521bec309823f243e38646ab91a51c9508fe110815f243e08ec0f985930b0e0b041b683190311088673b8221000617842ef83ad0c0e47dc11f8695011e0eec1df8da70a7d181e30383ad000608fc2a6466380be364471c8e2103560a6c30286410dba198c10f911c8fff177c0458003030203940f9801123aa017c04383e70a6638246b8829b023e190436e862f016603446e3469b8a6638c2303c3ad0022000c2ef8607011e0efc01891071b71181e1d680030d3608fc303469b844200441188677075a000c11f80d51a1600446dd8d9d1b6613e40b2423f8bc2177c11f469580222b9a303c0111b690eb675183dd018602fc11080110006017c2ef80d5075a08c430391f7129a15340f98181005e03947168d83010a02cc304c20b0c5a0a64713460780220eb411882210cee03541ee80bf0006017c2ef854d03e6060401780e5046e38b470a8d83010a0a6c8ba460580be36441378e2084b30f7405f805f04b238246b88087053602cc8bc91ae8a9b00446d843e3870203541ee80bf00be059412c8d53010a00ec5b243ad844208ec13680c30bbe02fc0018181005e) (ReplayFast.packedGroup 6 0x994059418f9b8e14cc6f3416384da0384161828502c615a20bed11301b21a6a0b1c26d000e06f4002806b01c2052c161814500fa0dcc14c8159073e08c40b1800523ee18ca0b1c5dd0bc207cc2c89225010e15fc21a817d0b1e058c69684e3031e03142ae84e91b1e018411080a106ba0c7411786ed0c5a0812117c0610d2618fc1b5811f01ce353a110c061244a021c4d786410dba18bc102c2610165063e04585df22660604050816f80620d720b1c1f30bc206741398d8f00c245fc4d7411b800633140d2808723ee01ac04585df0bba08bc274855d041a031401781808087000c66b4005800e0014737800319b2022c2f085df00861a2411b802f02fe06740a28e528087021c6e981592392068c0f982cd02c639c411083df016618a437d864f1ca6068c0018cd9028a052c6a38e750966063c0dc400f82360622002c00703e6164c2c382c102de06f4007867701c2019c0ac86ab011617842ef807d06e6010c8df8689046e08e4017817f033a2bbc0a282850abe001472e4043800e07cc2c985870582003c33b8043062e08120dec04b037908160b780e11b2906f604585e10bbe2d6a021c16f02b21aac102814503e60b340de8e1722b638bc11f8e9b1bfa070c04285f909e2010a0dec2cd010e0bd40ae81ab04b614cc6af911301ce06f212dc1ab1c12371c71c8e311bd60a6c06c84f1043239e2102c16f028a03848e68205049215a41414205833e056435581f3011617842ef8273033a05fc0728e99037b0b3404382f502ba02cc31686ed0c7e047c14d8e090a663882007c00703e6164c2c382c102de0564355808b0bc2177c0078689046e0f64017817f033a2bbc0a281891cba046e1d78d7904b6046a002c0870009003e00381f30b26161c160816f01c2019c16681590d5617842c7859102c6003c04281bd03b2081418b8281031209448dd804902a201f41ce832f07aa08c433990c507ba039413b825b023e190436e862f016608fc1d7811a84b70a6c707411b82362b82102c16f0afe161c0a5820504671754165420582de052c0a281f3059a0c2c1028e1722b6376c11f8d851d26354c74b829b01ce12cc2a2811e840b0c2c0b7858f0b260764070800f010a019c0f982cd02b21aac04585e10afe0814024807d06e6096c14180a70abe0f041ea84e3067619cc91290c50462039413b823305e20a6c6e180d91c310bc62c785870a0a0b3408f863f0dda1a14178822913ae238428889d484ef02141668d6d1b1235946b48d830386036410c84f30c85096e2ee827b23e2155a102c5e102de0514070800f010a019c0f982cd02b21aac04585df04a209cc0ce828302fe47ec2af801b01ca01f41b98205045209dc1d883af0466363a102c5df0bba081450289e105de274a0dec1bd000d00161398189059a0ec41d78d79035602cc1198629000a1bec12d86a107f63472102c2cd07620ebc10242cd80c2018c6b6420584e617840ce91fb040a08ce05986290c5a1bec37686a10c7e0fec08f829b1c3108162f0819d23f6362467c8d651a560364020825a837b1b948e6400f83e638bc7048dc70cce35c4718808700c60a6c1ef80d9016618b4376863f0cc2047c03185dd01ca003c8838207018a381a0b7c1f30116000c6658ce3198a330c13181a50536021c031800319ce08141ef80b30c5a1bb4330816f040e06f40e18237199d05be00184f319c1001e6dc8e77000e3a620b3c1c703e1056e09580fc800f001c0b7831923ee059c71b82d11c9e3794187815a82db04c42274167800e05bc18c826d035247dc12c916b0bba444405d81671c6e08cc024836d0c5618b437e86ed0c9219a434983f102da08cc03584e9059a0dcc03e42cda44a0dac746427384e6377c0678cfe84e703640658d1c845f000c667820519ce338412f83df00ca0c8c10ac37f231505be73b8e99000e47dc8b5826d244a085407082850abe0a0411c91f70c6608cc73f8261016618a431586fb0dfa1a8432486691d4639fc8fb8e371d1a0b448f5837f045e003c1fd83af02dd08568fb8633244a08cc130821484670194746421581c239fc8fb916b0166085413d8ea3016618bc36e86870c5a1bb4349862b0dfa19a432491f700d638dc16883f11aba13a4746837f06d5085631586fd0cd20c5c07091f722d601ac14182390586082c0de91eb1c6d001e6dc80071ced084e033804d00f9046e2ee811b05d62bf20adc3e3165d001e0038e4f000e056c2c785870a020c646f2856b061e3aac2b0917a82b7084c0468237039208cc11c800702be06a404182731c2e391c6fe8ddb00c6085418780d702b64462139c007042602341198237039206f411c815b02be06a40418e4f059a461c70f80830352057c1b6862d0dda19841d682731c0a08540ff43ad810606a40af836d0c5a1bb433086290df619bc2ee83ad09d2155c2af8de51c0a035c10a921c875b080410a813f1be50b360018ccb198a45a48d68063061e4462109c2131d3108ae09f82c082cf093c71b8e4f1bca059c69242139c3e001c136815f0426037403181a9010638dc16881c306da18ac37e86490cd208ac11c9197059a060c683816886db3a8c186c3df0166036c06c8dca859b03748c942138bc20f640cc8e3705a2084a137c3c51b69095e031920e8477120c26042139a4a37947518187078a229208dc5df15b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1a762cf85e48d37134426780348d2b10341b6469382220ed2347c27b06311a3613d856e8d17138c361468984f615aa343c6c104031bcc2e8400b80c61a5c8c49121231e002c1004685803607b204ec4ad013a031c0448198856b06dc15a80928cfb015405242f785a20bda33bccf50c620c9485e467580ae07c2339c6730cdf069c33746739fea06ac0d48fac8cdf06a47e8427186460e1c1b5827100bd19b60208061019619a405191650c3d19a60c680928ccf167c0f84663894e0672330c0490149197e24184be8cbb024c15a81b8808b033c02283c9012d196e25485a10bc9196625585e48cab021412f913880230044835464986520d5a323c553077d190e16a816883ff06fc6cc912703fd190603481b1018d18fe2e183ba8c770f241fd463985a206a40b4401589260052319c05b06ad0ad63108650855f0ad4157859a8c5f18dc084462da35606e2315c4b3037118a601983588c2f16742f2416b824248340b54609852a0792303c0eb0342188c312917d0926047c0db829906160c022ffc0930bfe188a194c329064e166a302c06f0c0744a41f745ffa35201ba15fc54b09690ade15b858d057d17f603186428bf7016485f416587ca05922fcc08523d517de0408d348147068c05145f5834636fa2f9c1a30cd9114604084508be3097432f407380ae07b202fc05f00e501be02f806e80eb017c03a407180be01c203bc05f00ed05a6041816883ff018c0ff40978102025a0b5c08302d50dae032836a81270204049436980ca0da21b8c06506e10dbe032836e8407018c101420780c6081a100c0630401049e030812682430184090412380c2048a092c0610249047e030811e812b020404a4099810202622ecc3f7079505762ce815c8baf1bd437345d58dea1ae22bdc6ff0d3910de37684368ac71bb431c45618df62f7a219c6fb08651536346867c8a971b4436745458da21b12280c6d10d75139e36886b089cb1b8436d44e38dc21a7a24cc6e10da510e63818438892f1a2c35344958d8e196a249c6dd0ca910d637e843489231bf432c44718dd615ea21dc6e90af510e6371857a802b180c00a44378bfe005221ac5fb002910ce2fb801482fb034402f817c87e3018c41043ef81d601848a343ed895643a21f3c5dd22010ede04783b6814f022405343e38b3e138a105c06b04150ee604783b8877b023c1de420f80d6083a106c06b04190846035821087ab17742f943bf8bba17c21ddc5dd0be90ed62d084348767177c24943b18bbe12521d6c5df092d0db62ef8490826f01a409b40a581120292197c59f09cd0c762cf84e4862b168421d430d8b4210da17ac5a108650bc62d0843880fb019c03e42cd8b3a175a13bc59d0bb105ee045817a82f3022c0bc417f811605fa137c5df0931003e1d5800e846f023411b42618b76438212dc04d2175000e0018cf084b3000c675423f8006339a119c00319c508c60018ce0845f000c66e42218006334a102c003199d07d60018cca837b000c66441bb800632fa0c7c0031975062632981b68303133c197417da3ea01ba0b1c23903d9057e06991a482bb11c42de85d4816706a405991cb036d02ce0d48063053647b2008d03905363f0a007c0050b26161c00781f30021003e0028d0f1cd20a6400285e10626003c0ae8689033202cc136415d8532003c00285dd06260c1405c80c1017a482c2f085930b1e1644136815d009234b403e814503b2065c07e8035014a0cec1ea415d800a0c4c2f08199016705140fa88b2801f003c00285dd06260c1405e920b22e20b342f080b30d12448c11b8199003a09b40b18145135e07d431d863f0df61bb430f864b1bca08e4043815f19f609bc0ae415f810e03ac0b58e6b075e0576065809882371bec32340b3800a17741898305018a38dc29986731d55003e002920b1b1d001e16988aa800b046c72e8007000a046c02181590b26161c0f982bb0d560c540ae8e530166003a0aec007037a019c08d81f30bc2057c05c807d02c646ec0ae815082c717841ec415f800e06f4033811b03e6022c2f085df22660604077819d02a2037403e815d873a0f5208dce771d32001408d80b3a3ee0964003815d244a37940d58e4f01ae0c3c03080870116177c059817f030644d2059c06100d600bc072820b0532047c32086dd0c5e02ca0aed219000d046e73b800703e60b3400280030236338c70b8e4722b6376c6c281450536035c1878d530146052c31d8e970df6193c0dd84b31d25046e003800503e6164c2c382c10632046c0a5857f046502ce043830d0166392c06b8dde823706240ac86ab0762021c0af81f3059a022c00185df1996334c8b48cc3198a0a6c0d5830f016618a431686fb0dda193c31f80a3197e03bc8d3817e8147039c08f40059cee39a4003800500d6058c105802f220e0564355811b003a02e40a58145033e031404585df02fe084427480330dbe3a640c191f703e6081405182f500c215a4142830b031e0574043817d2269081604385e103e616442bf843500d601f41b991f70116163c2ee92250ab2363c1cf84e30abe01841ae83c11bca3a3475180d90bfa0fea08dc00523ee001c0018ce3199e046c2998cf082c700148fb800703e60a64136814502c6456c7178d851aa6097c03080e7023e190436e862f03e6361403091f71c5e02148ad823f1d26) (ReplayFast.packedGroup 6 0x22c20983ac827b00e403891ef08a102765698029017a04f409b90e70f8202fc010808901160274573819909420b3a3b6c2d50ed90b3e16a877d0ef21e1c3c184650f1a023c046808b075e41541678ffa95df119416a877c95cf022404584a703312b4e56987c095b70b4c3f24ad3805202f409e81370112022c0ca813b143a2aee16a87928f8300a405e8137140a1c6409e8abb02761f0450e87d48f83281438c8029017a2aec07f813721ce1eec3cc8089011616ac0cc84a1094e1f043e2840508ca43f255dca050e322aae044808b032928963d982db0ee128762de8276827b0224045813d032928660818770942f06340c28f50942716f423a8276940b0b8c3b849ed9f0a06347a649df830a061c79d49dd83163d824ebc1cf04192756894811e93a70154053496b92f625ac19a89568ae315c42ba8444935f071c10647018e021bba4a6c0690895245e26384dc91cf01846be48e1834e05a4906812091b3016c01a48b989a622662e4859a90db06b407a813690bf12d436591c706f2109a2a2c5450e121b0c272853d0a6a15c42f446f5895a02840ce43c387861bb637689130a462ac2376c52d0a3e242a1e1cac31222149c557409f8b7216fc37686f505b20b5416b83c310be2364445809f1385217e16a82d905a615f42c388810ffe292a1e1c5b90b7e1bb437a82d305b20b5416b885f0b7a16ec2be858710da291c4408a1305de47043828709238e1afc2a585e5095612b42508a4514860f0c524486d85ae0b5416c82c910da2264435486d85920b6416a809f111e0c6c13d88930a2e215242fca57139e027c44b46f58dda16fc2dc885f11c20b8c170886d0dea22e404f89ec91c316e42df86ed10be236451f86f514652366164848502a20c5c0d8830890db217c37685bf0b720b8c436809f11c222b2436c2e105c6239c37e886c8deb217c16486ed0b7e16e446c82e305c21bd44368899862e0c2405c81af0362065c0ca814d095a012405346f591b20b8c42f82c90b761bb437a85bf0b72027c44c8859042223ae0fc903a91b3217c16485bb0dda1bd42de8a2f10fa236443f82e5136e0c6c13d8a3b0a2e23ea46cc31705ce47043828709238e1afc2a588ea90fb15f4373485f8b7e16f42dc857d0b0e21f442f82df05b621fc5178a1105da236451991c10e0a1c248e386bf0a961794475c4ab095a12845168a2b078628c246cc85f05b60b7c37e887e90bf16e4376887d144e236442f8b2891b30b8c45085bd164a16ec37a85a30afa161c47585e90e0a1c248e386bf0a9623642f248eb8a8e2cba46cc4ab095a12845918b21164e0f0e2018457084242b41e184b490bf217c51348a990461aa4453cc670bd1217e17186fd11411ffe25385e48ddb16e43ff885f10fa03fc2df85bd0afa161c3768a2f1422289c17682df10fe04442f28a2d094e1c0c51946ed8b721ffc42f887d0dda03fc2df85bd0b4615f42c382e305b622845648b2502220a2459185e50806129c594882308ae1aa463386b5087217a427a844490fb2cd416d8a3e90bf1ffc37680ff0b7a16e4164887d02220c6c37e85db090e229c13d88a911b2239c42f8a3f05c227b2473ca3305c2278a46cc9df05c228ba454ca2d05c22772453c8a9114e145459f8b3910be2cea454cb9d0a2a2d2a453cb6716ba217c5be487d85921ffc07f85bd0b72236417188a911722384456885f10fa229a470c2c91041236616487ff01fe16f42dc8a3f145e22cc516885f104228ca459c2c910f91ffe45982c90ffe21f623f85da8fff22cc16482d505b203fc2df85bd0b721ffc44b888710fa221417787031116208624285da8fff1bb445982c905ae0b5407f85bf0b7a16e418b831b05ce0c2406286fd104209ec47087ff142e28943818a188fff16e42de82d505ae0b9c410828d0ffd20864e189bf137a1c0c4e747ff85ce16fc2de85b90b7609ec2ad82110ffe2a4428b89048fff168c47087ff1042132446c48e1954e145c48448d98e062b023ffca8715061ffc4814821880610e42a486a90e0a208c5558821154d22ce16a82d905a603fc2df85bd0b72284c4408a57148e0bbc0888a450e061bf452548a5914e0b7c591485f8e060b9c18b48238806115c21148218a8217aa3ffc1f90a824132381c4030e051bb62df85bd0b7216ec3ff86ec903f152c38447ff85aa0b6407f8abb151a223c50e811105de29fc20186fd15461c0e22b91c108461bfe35687068dfb121437d46ed8b7628dc17182db11622cb416486ed0b7616f45b185b9172603fc2d18111062e2d64173840308461aa463385ec8ddb16ec22a86ed146e2de417188b10df7129c26046f58b7e16e451b82e305c20b6c45889e7165a027e1648317063609e418481af036206540a8814d013e121c03e46f3893612f2376c6f31722119422f8b5916c6439c37646f388aa16f45b1845716b21bcc08886ec8de7162c1da84ab0ddb28dc17188b08dd7128c17a46e98b7e0b32373c5870bc91b96270833108411b8e2ca84e086bf0b2413b435586aa007c1af46e180aa0f4436fc32506ad1b7624e840d07691b6e20191c708411b4e20682f08da304cc367c5cb08a51b1e1a483148d8b16541f184e100b60c9c1ab46bb8b9604cc15d46b9899e1382358c6cb096911b62e5813308da1132355c34909c11a9e26880348d431bc42e8469f893e)) (q (ReplayFast.packedGroup 6 0x61c75b4cc5998a3ac40c58ec6998b06340c28eae997f1d347814c9980ce0dfc7814a1d80ce0dfc75d46c980d2019c1bf8ebe8ba7174c39b86c8914f16e416646c9914e1b242438cc4914f0b243f7c6c90ba60b342dd87370fde41ec03584f320751fbe24387f28fc309ec18d47df8eee1e8616a87b48e9b0e041c690748e8b16fc16282cc8e6f019c1bf83991e491b2636485d300d6019c797904b213e0e0410f8067074e1d02364c06b00d21cdc8798a1d059240ec13b907b1f8e16ec21f86c88e6f019c1d385d3072a3312366c2e70581174e36682c90ba61d34035904b00d23f743a287470d9a0304163821f0e6e0a6c3ef90928e9b174c3a287a100d23f540358fb50e8e13cc10f82610e991e8636682c900d61d1421f90470ba61d1c36680c1058e1e8439b829b210e1f7e18387dd8b7243823d0c06b043e411a3a3c06900ce3cbc762843f1e491d1636682c900d2174c22587dd05b61dfa366c5d300d2112c035907f20f63f1c81d843f04ee16ec2df86c9902e1e7c0fc87448bab175482384ef2099175627984f12141174e366845500d6121c23f84750fc20b242e982c70e8e17543648cbf0a0e1e8429c881d102616c466547a18b6e01ac28385390f421f9c16d87948f43332c3ef82db0f091b2603587a10f3e1ebc3d185af0a0e12d429c88a70d91175627485d48fc311d423f848708aa1ba43b887e119321e8a3f0c6cd0ee21ba40608475090e115483d87ef060e41c43f08cd70b6a0d946694cd78ffa0bb43ed47e18fc20bb442047ef8d9a11d483d848708aa0b342dd87ef062d334e40e8813102e12d43648c6709de17a23f7c2e70fde335c1b2881d19a6204a66bc84119a620aa3f7c7fd0fde334e2d18ccf999217b2665c5e919930afc3844cc3a38e109a3c4c06b070e087c822476385aa1ee23aec7890eba07740f087628fd312842f247c38f860b543c247b185aa1ec2366c5b9059a11d423f84870b72115405b806b00ce0b24163874719861754283854f050a3bcc11390348bab1fa43f9882b1012205c3d184030b6e12d436586cd238e1754210837908891fa63f4851d0fd51fa628e87ef0fd212d420186cd0baa43d4662c7db05b61dda661c747198632fc0fc8c998f361e843cf8c990f39330e05b806b00ce005c01285070e92153c0f882850432409c1138ee2997f1f8416d878a8e9301ac65d474780d61d1c3a287410e86100c25a86cb0d9a471c2ea90d921ea0cdc3a68749197713342824c99880643d464bc4b50d6a1b2264ac06b00d20bec15b4c91894206725efc3d1173b0c941db43d58b8a0f525bdc1d104152d96196859a840f0974103416b834e03ac0c2816a96b7037403e4aef85b628ea510c2db14412b9e1f5832d07711b0e27286c28f132b9c3a481dd0f112b9e0f181df0e652aee2a78aab8b820efa502c5cb0b35213623d860e8fef129c25e47c58b8a0bec1dd45738826114a2a2c5450aea15cc29a86d70bd115162a2848c8f7f06640cb8051014d1ede26684e08dbf0f8c270805b0dbd1eb62e584488f070284127475b867e0d3401a416f803605ba008c4510df2066c008875b059a1e0c3c787a9907e145c3ab47838ea620ec28d884a8eb7004422886f903361d6c3a9883b0a36147442587830fed1d6e008875b0f1f14b4289874e8eb700440cd80bf0f1e1d5c3a785b90aba1d6c2a090808f1f066c2978517107e1e0c3fa40118f6e114437c819b013a02fc05e878f0b76170418480110f7e1eb442882ef0f52211a3dfc0bf0a5a1ce43ad82ef0ea21ea62ac853d20e50046015820b017e023c04687a9109a0044177904f108a156429990728f1f1edc22886f90f1e1edc3df852d05aa1cd23dfc19b059a2aec3dbc4510df21f440cd873d0a5e14b43db87d50f07121c2ed476188fe09da228c451173a1d823bec6b5088d0f9e2e083e68ef3023c04584a107611dc62dd82cc8edb00ac105445185ae11423afc4a516f51c6623884e708411c5625683d88b7b11cc22641db9f223e0c0c38f38833716f404e82c916f22f7c0ed819b08a30b543af419b8eda066c0448019011a00ac0f8825083371c64015820b06260224045859f0bca066c0ca877108a1066e07f87150b562b9c0cd84a10efa2bbc3bc477d8ba21bc48e382d50efa43943c1478f85aa1e3a3b8cad30f0e0b445ad47198112023412742f588ee0bd237cc089011a09ec12741db813a0b245bc879917be1d840ed8a050e31076e5738b650f8a076c55580ff0ee20a2414b854d0df21efc39e4bdf85ae2e720cdc089011612ac088819a973b0b843b847bfa15e115422f84650a361efc3dd87cb08162e562e3844e971b3e2c0c38f3296b702240458b5b0f0d2dee047808907b12b4e0468ad316f6061c0c58f8e96f72b4c044808d1e6e06147ac45bd817a023c2ee8309000911ae23585bd21c12d9e047808b093a2d9a5bccabb0fa92dc616b876896df131c11483af0a6d2d9e20683ac96cb0224046825096b72cec14d8f751f4a06347a04b598a461d5a59dc08901163f847bf818d1e8d2c3e3338250943b0b2450e4ad3811202340458f491fc606347c0427187ca09c24f6c25113bf006401581f08f83023c045841304dd1e36293851f0ea51e1e044808b0f0e277c7c9818b1eb91e1e4f68fe68ef30b543c3409d813a1f0438ac2d908a30b5438a42cf811e) (ReplayFast.packedGroup 6 0xb8c16a88ac911728cc16c888a9a733a9c2598de28e3f1c7c171877a97330b8c5cc4d3585b60b8c16a88a09a6328d416c888c9a0b349c6824d2b88ca115c5494d2785be0b4c43f4d1d8596398a688c46308ca29a2687ca3905b22242682c88105b2289a670ca4105a628a266cc88305b228a2454ca130bc918b6068862c8cbb032c32e46558352195221ac5af11510bde12f82f682cb03540b2406380c610d2661c38719c10dee1c3837a8a8b14f42a248e181d62382334c0410cd117e612f85f88bef00e42fb42f589460bd204ac041012932662568cd8984f0b243b040a380c2028a5adc5df02fe00c489880c50c6206bc0024a1380ce09b24eec04916b525561648a1291cf044417848bd87ee12d21eac2fb07a92296239844a90a700bc00d81f09027165c2824805a25201c2103c04d10a5070e0e182069007170c20984488fa7015c08b4789914a0b4c16c88bc8c6f18dc4ee8fea8e6f128c1da46c98b6616a42d78cb08867148421946618c6a30b429d8c328c6b150429e8c268c5f172426684fe8c231844289852d12c118464b38517185517fe2ff90d08c0f038414245ff870e330a2fac1030e0510de2198c250a5a257a219c52f0a562682216c339066e25521b0c03906c10f3e06e86608713166c194837789aa00d21b1cab105aa2e221b0c0c90bfd020e04180eb034e44da0fdc1fb100a117c40141fb88ca116c4094109895a0672040c0690102019c2fa86c91d8502ce189856e816318442f4408187120ddc31780b30bea1e241b0837f01ce0dcc035806700ba009c00b8363010201047948ef31daa0f9419181a3031a032c05883c106ae107c23c847f02121cdc31a9165086607ec05140b18082020407381a3019602c404a436386e6019c759860711ce1f4a1b0c01706e61e24013836101860e241ab842d0cca32621b0c789004e030c33283cf193102c6311862122fa0d8c09080b106c210da64cc3730fa61e22478c1ed0639239e06088f100090d8e31e836323f91cde07388e70ac210f431a873686c70d8c09047898bea341215ac0cb05691cde084841f09110e261c480b28c6f06340c28f528c5f019c2fa8c991e0d10de020808101ce068c04a80cb0c46187c8be84370ac207ec08f4607804e005c1e98d1c8beb0e1c0594257885a17920afc39307324252059c73701660e6480840b38e6e01a469580b302be068c1cc8fd282bf1cdc1bb80d100760dcc03580691a4e41147e9905b01ce057c10d86130c5a459425885f51a1e18dc84e40b39a4e02cc695873706ee01ac0349079208a3f4c073825706160c4c68891ce84af03fc0348fd301ce034401d8373016e009c00b82810dea0e4c3c4909500de0d5c30a841f0c5d02ce695873706ee034407f837300d601a4033814d029e34c469390451fa63fdc12b830b062602cc841425780d23f4c01d863700d23f4c035904501a2030405b8d99205e0a04124823504723db4828809304ae181c8414d31804603040bc46378346039c068803b0c26185430c91650c6e124c2fa8109037210f420f84b10ba61222695c3770182008c0c181851a4e05e47fb4d2787321cda68ec42d06ad1cde03387371e4102560c68094886b02140e18434812b032c04a4d158b960b02371c4a9069e1b8c1784d0f88ba11842e9882c9a0b019c67dcce11e2e0e2c7904ce186fe343a2f9c29b0be518b6316806e90bf01a42ca858908a520ae02185e48fa71f4c2f245078b521742217c60d08410e4612c85e48713019c1c390d0870b0b8c390437b87260e6c84b437786e6217c217850706ee0e241c0837b070a0e444159098872310bc28384c08713217c217850706ee0dcc1c48391072e338484a438986e642741c68ce1212d07fe10b81fe86ef141c217885f06e6019c1bb8f231e420e246708f1686ef019c1b983771e5a0dd46708f1a86ef019c1b9837d06ee3c64670c4c11057009c00b8431094a0d5a414cd051e451f4e01380170b42167c1ad45078a0e217c03381491e151e1600782328e470b543e9450790be141c0a4907a8a0f0e040a4907c885f141c2e9882d085e1464415442f90521c8c283885f19c2174c033842f02920de4780442f905a0dcc2178785091133862e98373004e005c0a48cfb085e1224670835a9a0b0de478d482980ce43441c387228f0b146441447238a0e217c3c287230ba620b4033880508ce3414033814919cd1e1628385d3105a217c391880508ce42740a490788e47141c42f81110e460b8c3c24d118536420a682cf2319870e641cd909c90bf019c42f8ebb07323e6a50eccc30de1217e1c3885e905314944158ce11051217e0338a1d1d79141e03387370a0e3af468284b10a0e019c42f8f0302923c8a682c4b10ba601a422a846908ba112c40c485f8ba6341442f4d0f86f23c6242fc85f0a0e1cdc03381491e59217e1b980670a0e1cdc784806b1dd6174c013801706f213cc780842f09120d6c670885f1011342e26683e29a0f16542c4844e9a0b11a4231880b022233be3c8872985c61ca2283c50719de1cdc1c3839b02924272283c3870e6e3e6a281c5070b12140a67dc393070e41d2678c37b20ed33be39b8ceb870e41e2673c3991e05338e6718fe903163d7a671c18d030a3d3a670c5c70e9133762d285e899b302841ed4cd7822e0532669c49d0bc9332e6628eb91d5a))) (q (q (ReplayFast.packedGroup 6 0xb6c5358531122928762e88a1d1a212e9e5d382db14bd37966f28a84a06b172c87c500fa01e2d82817c0a10e29303609982b697cf3c241b08f6897931b442444ad185d60bb45684ba7974e2ec45e4846317cd2e9e606846708ca2e9a5fccbf917e214645d9502785260ca26e5cdcb05b60b4c51e4dcb9b962952571cb2305de2b8a807c2d5150d2cd659a8a569feb0bac3da4fe9894e185a078c0f101e6166a2d8c5a50b613f9e6f7852d1f093f8e255819c9f8744140ca4fad8b7e3cca7d2c4a106d93ade16a873a94930b543e447e785b61f9a3b9c76f05a61dca522ca4b148229245218eb714893e4e17588fa990b169c6424f9185aa2e6a7c7c2d512793e1616a892689ef13dc21c4a7594ea0fcc53348f38a4e23ca644c5a50b5232227c1cac30a4229a27c0c4c70a693dd629285270a3e259263ac405080631d2583c40508062f32383c7070bd5245e48b91e28b6316bc2d88b06932314a44c84f618c4202627afc5bb16c93d7622f8c529eb3437418d44d38b8e166c1bbc4d306ed3d4e8e38e4a8e0316943804f518806390a100d1c104021c1a4ffc45f08ca27fa3bec77d0ddd3afe22f8ebe91ef149c48a82e111ed3d3e14485b10bad3d362028e42923f149c48f4f498a1a149c4cb4e438b56390a5fdc339066e2fea48bc6d5122d38c60f18e309e830ebc85648e983c223a279dc2890b6e175a506ca0d05c22aca79cc4571c1d3cde2dd8f33858e0b32796c11108fe0ed2794c13b032d0d161a28e8486570fac19586308d871b0c29a49f394c20b6c5d4488193e622024f8c9f1148927be4f782e114853c8e356848e9e37096c1f14ef389c23b8e02d81ec9d8f121c3ee4ec3a162174275fc5a92389392e3828e4a9d7710542cd4eb988c643ac86c4eb786660fcc23186c1a1d6478a356c6c10d5a478a725c5af1c953ace16488a69d63121c7464e2f8a7238ba757c75b09c13ab602d910906ad3aae19990d89ca3154c2b443cb880a0ebc231833307e610841e584e389c61aba345c68b079534560998d149c7b007401983569133167c26688988d0f0ebc3434d119a22146428d895693eb27d471e4d11980e14c44be4c0d981a2f02217c42f0ba131a65348ab90a3a244a52fca5f14d22aa42318a8494bf297c688846914b5297e52f846714f530362348ba29807146c7284c0193ba0532456cc03115a30047554c03980630347564c0398a231a42308c02981b116c2338c0c9d5b307422c8c7e9d57316422e8c0a9d5316942d585a716313a9623f87dc9c730ebc71c4ea387ee0fe452c49b585ba26d274fc9bf05ba291a74dce9b0a5614b447f4e9b922214c45334e998a5a146c55b4e93a12212cc80746b1875e1ac2747c34f064a0ee22a2c3af0a893a3616485da8d631ac48564e858956044423e83149cff04440ce4e798b1610a48704e77a18607b273ac325077927ce16d89f29ce30bb48e04e3d9c7a2952737c5c909aa166a736c1e303c223d2473c4ab11cd39ae292894091d3078c4744383872a0e3c1c190949cbb171c2cd4e3183be2422713c47d07690e262e4838891e3016c02b82f0865b33d41de83eb0d120cb236bce270dae391a440ce31139121be43788f1110121be16d82e310dd21d6171887490ef0b8c43b4a0785c2281a728ca4f05ba271a727ce2319e9392e70f85e893eb0b6c4fa4e478a8e16b42f44e438512152435049f585c227d271ec2dd139938e652482dd138127de71c82db05c227da71cc9cf05ba295a6d1c4a5097135e62dd8da2911b0b9444646a7865e0f8c1a886a68a03152c28084e70b5e100c6bc4e37948214c447e4e3185ba2942710ce2114ad38be2dc83be90df0b84437488190d60b744404b6589024382195c32b16c938b668585030c5e4432714c45b08ca31e2196c033003e0cb2711c0bb1c45389e26485470a6923c616f88f093e30b844f8487585c221d24f9c2e113e5388e1408d0e91e30b944dc432d865a0c944784e218a8e293a70fc5390ad1386616d88be9c2f17141dd4e1587e60f2a707c33921ad382e1cf804f074d233622d88cc9c1314c428c899c99b3336417192049c0f0b644414e058a3e14945334dfd8bfe33866fe8ce0840316941004dfd85b60b5458f4df781021ff23edc0810fb537be16a8b308d631afc3584deb88aa0d7a6f4c2d3146d379e51982d31495379616a8b5e9ba70b6c16a8b289b970b545994b3585aa2cd26e3c2db05aa2c9a5bbc2d516ed370e51882d314912f1e16d8bc69b7f0d1c64c4dbb826622926dac4ad0c2d17ae2d882ed0bd5222616c88888dab139c36a41d783ae07241f146878b4a11943438d7c9b67223c16f8a4e9b5f11bc2244dab868e1eda6d3c1ad01ea05ea6ccc3310f6d35766cc8d5c9b3b13346ce4da385920b326d0c5ad0a8217a26cec5bb09fd366617182db1185365629e854718513646243839e9803117c2348c009afb10142464d79884211141ba84b49aeb105c2cd4d71825a114a6b6c2b3029935a620b8135826a1b3a6b2c48721c1357e00f81f09a1f0fac2b54a2d945a0b5416d8b22945b28b41698a44985f0b4c51f47018e0217425cccb991a1d18d631a8c2e9abb225c16f8a569aa70d1c1d14d4f8bae1b626a5c2c3056d351e04087769a0b34d46824d4182a20e740a64d3d85aa2da2609ca3b05b2224a456c46308ca115c609488b9116) (ReplayFast.packedGroup 6 0x7ac11c8183149613842cb8589099e217c127825b135e1bac87c83030d721eb41678175006a37dc3ed80811fe91eb64d987ad14891bae16586eb0331217e046885e949701cc03180cd064e290c0f5859f09be1b7c525824f04b626bc8394b2f8596172c099844f02920672525c235209e15b2193c0cd0472018c0c184a7064e292c24488ad1ed2290c0f489f104b63c245f385310bed292e1938073094e1284066823900c6060c52581e9136629144f8825b135e1b1485d83030f5a1ae2525c0cd00c6290e1908a1189a20f8a3d6c2db05a60bb450846b99eca40dc77f821f06c10c9e19386b9019a018c19386c903d207ac03984a70f5a12244f8825b2236287686289f58aba15a24f8c237049d1eb60398063019a0c9c36482cb0f5a13820c7c18f14bd1eb62ca85970f5a05244d781950dd7479468a46c984a20c74268823688cf172c75d432780e626cc19880730596129c25080cd00c616942338033064e0c842b7825b217612244568f8501fe2872233c0cd00c6119a356c6c91909119e1ab801d03d60c8611b825084671ab46be418f85aa0c82066c07313ea08cc0c78455019a018c2cf84670ffe11a42c886ea936b146c5d54467831e01cc4da846693df0b4c4db446799c2119c4f848ef8a36303a119c073031e03340318e7f174d063e0c787b70b3e08cc0668063044311a43ff418f8b3e08cc0398063031e42f486083411c4644020c7c59f0466445447740a9844202a40c748ef80e6393c06680730b3e43644f7856a91032e445a4851d127908ce60d823300e623bc3db8331069e290c87e89f511020b7487886ef18ce2cbc17590f6910343c43788881167d23be03988ef13e9290e7118e8e93df44bc8674881948622044f782e11c71290e2bd8c2f149615ec16a8a431c2a2902617cb211652385458f49f78b8e35d2119c23300e627d2196c08f065908ce039823313ed27ee002911f033108ce4778d0b04661edc1a881ed038e140c4aec539016123be477807305ba2572477c8ef13f64422347c5df0d1d306e03989f68d1f42c43474b3fa1d22762597c2db136d281616a8b2493c712246fe49b585b60b4c16e89b692bb38dc59747b18a6214644d5468f8826281211ec5e523b20662119c7b71d5a342a102c2db13690336066856e835b344423284671836146c4ae40cd80e612b425581ad0ad2033475687b6835b342c0398569019b42fc140407380c6167c0d684a70ffe06640ce8073019a1a3a0d6c063035a081413d80b3049e07a411b4205895601ca054d123015208f410240738b3e17942c7846900e60c720d6c0630b3e08cc0d685e500e609ec89f40738332067488e80728397165c0e58ef2835b1a340d646e1835e44120d6c4ad046606b408781ed006613441ab84e0835b1284256823300c6065434291050172031410981ad029e122436285690aba171c2294685805e1a1210dc21b20c919c602d84e08467018c2cf82330bca163c18e8469942606640ce808b223a03bc0668059000a0cb6192803486430c8459f846716ad0c86232846884eb0b844f1423380c615a468584ad09420f8c19784cf21aa0d5c2ae80c500b23f0a117ca9d05aa2dd2090c0e7024102ce13d825280c7018c4ee859f095602ca031c063045e12b419780551c4108be4ee859f016709b42f240638f6227742cf8063094e1ffc059858f09c1018e02987b113ba018c05984ad06ae00cc0ddc68d03d902ce370859f0bca010c059800480c727742cf8063032606442f280430b0e16440a48f2904b2113445640638f6e1ec44ee8063095a1a346174063a406014c185855f0b3e17942ef822f008608140dd8047224e07b411c80a104f60cb41108005046609548f9832103ea065c8b4911f04ea03940318670a24f065c88ec033005e177c882911f018a42463328004985f014c84880a6966b2cd416d8c2ea22f445c165511b8216434288cc2b9222f050c16051158bbe1ffa889c20d206919360c8815685ef03a431c864d05ed35c62cf8b26965f2cb428c8b1e8f632cbc0298d710f6207b426884e0a123037c5074fa5a036424c18790649ae34244597485f8b1216546b8885f00692cbe3d8832e964f177c3f44175883612847d283b3077205d48624b2382e60eca525c2d51495291652282d516462c7c5948b27165e0f2c590510991de23924fdc51b13f5441e2e490b10b35440e1758aca9c6f0b5471b4969985a146c4b451018cca1ffa850c925127e0ba44a94543a142150c48c50fd881a3e92234c469167143d653d82d516ad264e8f18992941f42fc2b548ef941e14c44774ce786fe339a3d8c7b10ade037c14050f38b9635d2477c51911dd283e507851d11e943a616a89b8a1630a3c85849e385aa278a86cd0750bc9434686682caa19f00142f250cd8256053a85fc0bb0ab942ee2e58bc9089142c61488034a1430bb417789268f631ec4848c2490add41d688180049d87169476140b18b4a02c2839c7850bc938861ab84cf07c51ec602a80a10f6129467108a508f63167c1f1858f099e1ec2827c59f0aba08dc06283eb00660c1400287b18cb20d5a3b9c77305b61ec2822c1712073042c0ca4f85832a053c0d6812b220930e62e584170522166a5fccbf905a60b6c47d4bf99f0a23f2534cb4905aa29a2535c51911fd26ce53589b3187214746584a6b97f2)) (q (ReplayFast.packedGroup 6 0x1ebc3ce85010f3d021e0338f2f00d6412c39d907f0e02424c189821b0eb100e606180c10b1602dc035806900ce01740138023002e1c5c0b2837308fa183c8258fdd1e5e427c34983b7014a05ec8518f731ffe021c19183e5007203240d380710c2644ec8b2856106d607f41f741658f86173c2d1806b00d2019c6fb80810ba202c438087ed0de21bbc37b826705ce101c75f86bf0d6a152c2f7866f215a111c22284b50b9a1e6c274829b02ca3bd238bc81d0e2e11f404087ea8e2f01ac825909f09e6205c2e4879f0e761c021c2c4f70f6a00543e1845f0b1611540fd83850d2712ac349467f89ee1f0c00a87b50cfe115422f87548cff01dc27b87170cfe37dc23e86dd02221cb233fc7b500ee00542e7867f0b9a02c403585390a051cee035806920960a6c7ee467f8e2e19fc060806900ce008c16181790222053238bc7b500ee13dc3e1801500d2019c3be8717058617bc173814d05aa03fc3de87030f711c5e38b879d0e020bbc3dc47178a021e7c38082ef0f7914062e785cd09d20c2c2d185d1063f100c37886ef0dee471c63386b50a96140441190d721ee337422284b5096e040c18f81a507d203640db915106d519fe2c583b309420a7c27b45ef80d601a46a54077802a1f0c27b87b50f5615f403b829f094222a214fc2d505c61c5a03bc5a30b8217142e886f70a961bbc185873b05ce17bc25a84b701b21fe4040867f05120a7414f8a4903f21e840d180770c32124c17181b68f43019c79284f91e611cee0608023220a01a433985a30b8217142e886f70a961bc48e3830b0f4212d425b80d901021e2c16a87c90f2e1cec3dc81f91046041441ec06b00ce3bd47f78071030a47d23d5c5c10f86117c3d588168f4301a40338317010220f40a7847d0f4120f6035806902920b548258fdd21260a6c3cb48158956044471347f985aa1e5a3d5c0810fd6019c22a81fb074a02043f583490a1a20523c5c2d50f791cb6171872c8efb0b543eb47778f8601a4033880f104603fc0a6475583f61b74387c111070913de27b80150b821e2c28d87328d6f100c22244f7802a1f0c3da877f08be1e5427b806b208e01a47ea870120f60a6c161876a89ef1f0c3da877f0f2a005422f806b00d2019c27b904b1dea3ed43bf844108be173c1c387770f2a11f44f1877a89ef168c279878b0b921dac265840308821dec0348fdd08fa351a265c70105361df4283436780d20a6c7e34015802a174c3c8411d81a206dc8d58070802b2e9c2e987f90b8a1eac2e0883d0f6a20644058403105a168c3e1806b002a1adc2238445023a412c14d84f9212617bc854411d8f6a2e9c2e98819105a1f0c3fc848906e617143d5880b0806168c2e0883d002a1adc223811d088a1b2c14484b5096e03641b386a9099613dc2d1806b1f32052421c831709ea17bc82644cb861601ac0338103020a06dc3298755235207e40388ef486cf0364201830b00d6019c2108823020606dc3298755235207e4080c8291de9005614484030e1e0c2c035806900ce01748e3882302060414080875503f2411c77a8fb5200a0d9c08e854901a206dc26580148ff31ed45d385d31032202c20187c3105a213c607840300d601a4033904b1fba427c60d87050e12471c28084210ff20cc41d04c1b8b4617b42f4829b09f21eac2e4883c981f12244f1c06717ce1c148e389e308412f9e2d1806b00d217b42f482e70a72140c6a585cc974f174c5d3472982221ca25d3c0810ff22cfe23e8a5c8f6b1ed44a64b2f88ca436a52ec067074d1ed63da84731a8d1ed604082d508e61ed2525c5c300d215ca522d0f10db61bc2521c5c900e6165c16049fba35201c24f1c3310745275e1a487b6905b10f40fd880b08ae20b24d9c4ab1e5922062ee869c90bf0b6c6934669819619a2030c06122e920ae0d1812090530e3401f80708fb7013487747ad88e60e9a13cc279018d1d2618790848e6f01641ab46eb88f21cda364c553018d1ae623c84c0836b06d425b456d80aa01640ca437b86f620a227ed09f070e3cba1c8d0b121e50e2606e80a6864f133c1a184e0846b388419742218b2e162415d41d789fa166a039c5c90a09018e031807302223f8a0eac4d103d20f8a066c1d7046d01ce066806303aa342c0f489f103aa1edc1108341095a033403980630e2a342c12d859f011e20ac68581e903d60b2c2e48749006a41148ef8b1a8443075426686df0f6e033468581eb06ae009c01686c521aa07a403980630b3e08d411b824f04b620ac4fd8220846b075426687b7019a342c0f58357004e00b436290d503d201cc031859f0bc2129c4f8825b044208d4886838905622f240aa42358a0a171c4f14221859617241c482a30a0907560ea8c6905aa22020eac0cd03aa08d4817856d1a1e15720eac235095a018c1ed80cd00c608d419381d5095a167c110825b095a122445683908cc72cf425dc2d514b90c9e256859f0d9211a42f241d5846a033403181d503d227c40318073046a07542cf89af04b612b441586eb0b322cba0eac4ad019a01cc031859f04a2094c36489d704fa0d4403e832103aa1bac415423580c6167c19382350ffe198c0cc823d0bbe042c37082cf818a33d4002423580c603341938a43059e07a42cf8489115a08d4127825b072108d611a89f0859f0c9c25d806300e603341938a4303d2) (ReplayFast.packedGroup 6 0x17d43c943ad811e022c24d83ad0b16165428287430b460b3441b87570a521fea1b8c08d1dfa3b14162802d017a0dc4184808f054e3c121b8c02d058a13a479280bd06e21a5c89084fd06110dc619183e509d202f40148371087a04dc1538f0a89fb0a6415981c31de900b679287511e6e02740168ec4842b01940678214805b3c4c0d584e900ca023c044807f011a3cac75a8efd07ca097c0169189231e032c76b402d811e3cac19183e5005a00641b8836b087e0dcc1bc84fd1e3a11fc1ad47518f2620dc00c808d0056022c3ea875703e207847708ec905a23b6a162cf250ea20f9c3aa88a7058a229c3ee83e70b8202d41428019005607c4044802d011635940a4847f06b60654661808315a61c723aac759106d1d4678587550ea20b16162819a8ea3023477e80b5003200ac3b685030a9e0a140f880838112023412587670106148c419876504521f1a041c751010608a439e47678ece211411487d08edb00ac8af4755906e1d542a7875996b2212a3aac02b22be140a3a3c35d07451d0e05e91248b4700b400c875f074e168c1d147419e4e13c4777473b817e1f74130855c8e63023477d808f1e3e3c9c29988471b3a20e2203c407075e3cec36c85348e5b12ac44046758b3e19d2387c70f15091ca60468089049e114238bc6f908a11c3e19c8a768d7f16742d086bf14f1034e06a80d31c91080e0df821704051c3663781e112fd1afe6958a888cff454c4c24675849207ba337c59f0b42318c4bc81e114f5196622a8d391bba12cc75043d187a20d72314c59f0b3a18a446b4643878205ba315c1fb103118a62cf85a11196119446845fd8bc612e2224c4550bc6167422485fd0c52262423284b9130918a6307859d1a7a2a4a307c4550bc6167c2328527097231e22fec59d0b4217f462c460d95720b545c844498b0615f422a84488bfb167c2d08c530a4e25da2f9c43f1d1517be2e482c08bb3168432c45d381e200d22e6c01d0c510e461c880348b470d7423b83588ae3071c33a450b8b42177c669417b8936129c0bd438980920e22247d091064a0012236c40b08d911162858445091d15862f181968a1706342474509831a06147a3400b89e6002a283cbf1165a0bbc5764501838e0acc10544f9887e20aa27bc4f7208613bc82444f789e613c484d44e389c63cf2265c4cb1e6913d650c87ba89d73cfc7c481871f2d138e7ca81871f0d132e7bf81871f19123e7ad81851e9511160c58fe48873111421c89a11362142c4d441e39342244c0f188f488e307740ef8ab0888b1114238899f0a262672238c50d0a3e269a222c51b0a4e14b46524441809a39da21cc4391956145c65344398a22148c65744098a5232aa1d9c76d018d0e1601e807086d3084410682ab03a10d9e9028882863f0c8c1f2836a84cf006c133428b85aa27a2133c03106b1098e0198031204d086e02684e103e1080606c862a83fb214c09b41f79d26424a0e7c89b10c207e44694013839e082a006cc9b18da1194653400b80160dac00680130bf907166e7855a82cb435c306850682c3117c10041018bbe128430b40c188ae176427190d6810f116c5224083811a0224125873080c30f94191836880bb1f0c0438161010603043ca84550a0e1bbc63391c10162099c6a3870d0dee152c35a86f1238e16a4035806700ba11f43bd84031046435c59784b5088e111401c81a301b20f848c780612352132c08040c1838a00540438161010603043e181f703fa115428386ef18ce02042e7806b238202c4173853902ca0c2c17591170b2e14243e441f7838a021c0b08083018211540a4821b12ba07da10dc0c103fb1ebc16187e683ef0204035806900ce02c40fe8fb5200a3bd40fb8f9883fb01a427c87a1202a3f547ce81f781a2028c01d8804838b00540438161010611543e185070dde319c04085a900d20a243be91c11ce202c429c8165038a0a6c27c8fd4838b01ac03490471f6a13d4220843882cb16a422a806b063e05943a087f30a12133429387f082cb01ac23e8743101214242668527100d030622a85070dde319c37891c70102059406087fd08fa1dda0b2c4550efa141c3778c6700d601a48e080b120f640ec173853909e60adc28187a2818301ac06091c082c3174c082c7230f21021e04380c380d2019c0a74087810e1df43ca408781fe1f0c03580690046005c0128087022e060c04187470ba620b48258fdd0102406c06880c30e76098c2f981ff20ca40c40f68239049217dc7b940c38e021c0c4054087810e1c3c3bf40c186ce40ea043c087018603042e987288183030c17185af0f86117c035904b00d23f7484f84410996030c0608023022205ec7ff81a701d60fbc31e91410c85030e2e987c30f22117c06181110e25030e3c080c10046060c0bd8fff02c21dba043c40d093a0ecc06080230d2605e2041c78b0efd01de0bc83b2802b00543b9403981ce10242234015870a19fc3da807709ee1f0c00a85cf0616168c01c808709120dcc0b280c30ba21bbc6338be70ba21bdc2a586ef0d6a1bc435f91c700ba207440788270eb2208c2018b2f215a123c25a81051c86111c22280d903460c8c1f28159107a07140fb808282cb00e42d185c9058617bc1738701103a203c42087d708061ddc14586a909ce11c435a84eb0ae1021e0348067010e030c16181548187))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4112807481570a6405780ab035607fc73982a51c35168e2ce8d1c8973073c13d84550bc612e403685a28c1f37c4304c2bb0891168e22a859f10a6167422482bb21a237c227ac4490576359c21f8dfa857716742d082bb09ea115c22f8a8489eb0aec2ce84f50cdd0aee2cf859d057619bc22d8c9d03c2266a15dc59f0b3a168422b845f0e19073e13e8ced004600a42c0857d0ad2073c2a880c70a0a04a4017857d0b06082c15d85fd089e17cc75385338cb214cc21f8d8c8a6716742d08c51130a183c63f42bb825215f42c285830296051c15d81af01f9073e299802f041a09ec676857d0b0a156c0e7812b02960af20e7c02f041a14cc13e801b19da01f42cf85a10bfa0e7c0b781cf0be613cc6b58e1b0b4611222f9cd811d0e17cc224455b8b3a0b2c72c84f31c1914ce676859f10a614cc2ad814b1be1156e2cf88530a6637ec017820d04fa006c676807d0afa16742d085830bfa0e7c700816f001a073c2278d67087e156a299cced0bea17f429945f58296399a299c02f041a09f400d8ced00fa167c2ce85a1073e05bc0e785331d0e17d470941cf827204ac09f80f50dea36946e68e0d1cbe398c6a181850966073a299c5330afa16742d08583089e156c2d18d6b1b1617d610c897d132e11944d445a3887e3a9a2adcc830a4e261a299c59f0b3a16844ce800d0432386a27ec2db14c113de2ce82cb19a913d622d8aa8891b167c42984f5007a123227ac0d50b3e214c11c8d5b00e2185431084911bc6380c33482251a46091471a81c10c11138e1e2818d1bb1123601d8d32816b09f41b9848d09c639ec7418387016a3392271c393091a138c67244eb8066007c58744e3891a0dcc13e807d009e39ec246838f1d3a052c72f448d87160dcc24689dd06fe0e6466f448d86e6178c2cf85a109c60d5424683d904a20c941ad801d046d138e1cc839519b639f40a58e54891b178c2cf85a106aa016c1ec832506b5114606a8385105237e2221c443043e086476f4443a03e08947754423890a43821d9c3b32002087c76743b3844a0864768429b85d60bb456a421d85de333a041c29b0106087414d80831db90eb6176910286e32c045b082e917950b165b58b0905d22f4a14dc223044a0864774421d843a3b62140c2df05a6228a0c5cbab05b6298a0b4c6ff23c503ae07586230c3e18948be811b09260fbc4d68168817f038405ac04f00f902361c5909c80230044512801105a60b543ba40118e2e0042015c4a704750046008818b08a2023405a84cd017e00ac31787c50ab100ae015820b017e141428185c10ab102d6008878f0ea6146c41d408d816a02240468285049d069e23e81a684d7100c22d8422849718dc27541a786920e7a0cdc4a308ee1b1a0c5c18b0e9614b441a418b8f1a00420afc3af0d86123205ecd9921ad02762dd8d6480330e1c0af401180322de47d6801080ff2e347be40219eaa3f7c0c58f8a80230044010873f05b61cd2010c09d0022087c0cd87dd017a0c0401080bf016a0ecc044808b08fe05240ca807f10be1c6a03fc089011601fc3c38b3b09960b4427a419b843e008405e80bf016a0ecc00880bd060e02340459033207e069c7f7409d804202f405f80b507660044453809d043e40ea04ec0bd060e1cfc39c873d05d241c2008c7450021020e10f8227044a407203fc089011a022c7f68f63030e400a00cc0191f5a2de2016c18b1ead00660168019017e02f401080b5076632ec28185bb0b82066c2ac4019802200b43948019017e0a0404185b900fe157404e87308107022404590e1059a35940a481951996020a00cc24b017e02d400c807d04d60a141408ec713e90a063c982db0fc909ae37c8eb10f52212a125c0b505061c5c140411999c6138a04ec0bf0aba00ac107874109e60462041c7110e4e147438e402d805a020c04e42158b1a204a0cdc7d50e2e2b6a041c0b50032020c03e84870e7615a2041c0b501120064015808b00fa121c7588285033616ec2ed8145032a07c40418ad30e4e1c942888710833702d400c8d6500f9027641b87570a46212c4238757106e022404687d5013a1f944ef819b04961da413581df045240920cdc0b5011200ac1908280813b1f5437c8b70805b02740168f25033613cc015820d1de9066e41f87cb0e8a0a6a04ec02d1e4a01fc04e811909e620fc27982cd0336085214dc2d30fc508563f182d30f950466015820f017e02f4046808b1dce3b2c08c855b06123bb438b81a785a21ecc3cc82ed0fb10466015820f011e3bc404681a71dee13bc41c409d813a13cc418883f0fba13cc24387f50a521d3a04ec02b041e3bd203fc02b041e01fc2dc883f09e63bd203fc02b041e02f4184807f0f4e20e442487cf09e60bbc776407f813a00ac10780bf011a157403f8119034e13cc3d2884305de1f2a0d3cee70a663bda08ccef90a663c5203fc02b041e023c7878ec11de213dc14d87a4805b02f4162802d00fe1724184407f875a0dc408c802d05ce0b1479280bd09fa1654229830900fe1d14182407f89d2023c044807f011a022c4288825108e206c21f84431e563ad47668efd07ca0c8c29983af034e3cc440084fb0ebe3bd4417825d042a333a27ec505005a0b143a18f0a875b00b417382c5011e022c5b383ad04de1de42c58595082614143a182cd10a2206c417880d0e56) (q (ReplayFast.packedGroup 6 0xdf41fe40519a3e362c3368d58808b346c6aa866d1b0d002e05a85850b02092412281d9007e00a42f1857d0b0609ec11c8505008a002c10c8cc71bf627740a5823b089e14cc700400b80a233046668ce519be068c12e80d907c2002a028c0890bc6160c033804913ba052c01a823b073e17cc19d832509ea13cc4b88e9506da38cc2f883af131d01162be85810a0a161415e855b1be20864491403f80e20344037827b0b3a0b2c03682a7054a0a640228245007e00a405a83850c2645948a280510406085c1f884f31c5501462d08d6b01460fbc69b8d9b03220142038c06f04f61674165806d054a0a640228245007e00f46e28dc1042e0fc48a2861300e901b613d859d00de0b2c14c803f007a01b40a1814900e237446978d630356039c057407180de01b40a18d8d01a200fc03881c100de01b40a4803d047202946a2825f016a0e1411286130c2a180424891e105aa0792052c0d1007e09ec2ce806f05960a6401e8453014501c613d859d00de0b2c036814302920a640228245007e00f46b78d3b1b8a1234051406d84f6167403782cb05320114122803f007a01b401485a1019204a40a78051032202941128070814b0114036859d04f601bc01f824505960324094814f0b4200a40288191053208e40e080a501a204f2052cdd11ac602946c9413d808a01b42ce827b00de00fc12282cb019204a40a785a1005201440c88299007a04f46bd8da9044a181209ec03f03820114036859d04f601bc0a785a1005201440c882cb053208e409e8d8b1b6e029605283ee827b00fc0e0804500da053c2d0802900a2064401e8239027a35842fc866b23520bca09ec1a5008a01b40a785a1005201440c1803f007a04f4112862c827b069401f827b0b3a01bc1658299007a12c415d8453024904a614c813b055234bc69d8d451a6e034412f81fe819309ec2ce806f05960a640228245007e01b42f180ff029e0aa40948de11c66386c068825d03fd029631e919f0bf101de00e80a480df00fc1128dcd01a200fc02282451c4a070401e827d047201bc30a861d0922125c0f381e5019201dc0c1813d032236940d082db02f904f614a8d428193157c1e084db1caa02ac72d8e5f07be0fec1c08e5880ef19f426d8e5480eb02d403a40719b3e35bc6e280d10c09011601f803d04f602d406480d500e2184c8b280451a1a16741658077053233cc09e814319fa028c67b413d8bc6347c094c44909820aea03bc59d05960a642f181490276347c67b84c1078e33f2022c0c901aa02d401f803d00e218543108029047204f42fb804507820f14094827b016a08e42fb81830192035401f803d00e218543108045027a184c8b280290bc616742d082cb05320e3403b8117029204ec02c84c11baa39f46bf83c78576068c0924077816a08e42fb81830192035409e83c5078200fc01e80710c2a188402280290bc6160c6a480771aa10e360c183c10bc6160c0c684e300ee3752094c1830bc6160c72a8e5b00ef0c9403b40c9816a00fc01485a104f608e41c683c7022e007c02c83ff019204f41e085e30b0601dc09444b99292114616d890a87ff167c689822509b625241e8c2df10c50f1e0c185f71a350e366aa80b504720e321cbc43f08910e3668d85f7031a37720e7c05b06b904a674883c71cf501de1dc83bd018a01da028c051022d02ae02a859f0b4204a201fc27b007e03440648dbd1a5a33f201fc0b5007e00a42d082390156073c1c68dd51a2617dc0c1818d0fa635221c6c59f00b6168412184eb06ba0f0411c813d1a45073e2d08dbd1bf234042fb8183031a34cc0b7c059022d04a619283d0807f00fc055c2491c0500fe11c827b0252348c0148239016a00fc0b780ab1bfd05be01f85a100e217dc30a8183031a18843e980451aa904a601f8dbd1bba34b41c68cfd015702ac02241239a5219a467b40ef921a0b5449b40ed8b3e09f458d8d03011227b2055c9fb0c4500a62cf859d04f6157c42981cf005203b40778e670596052414c80ab1c02359c6cb8dbd07de191486384970c3237fc068859f0b420e5c25984510c860ffa055c1cf097216842cf80ab02de006c018835b0bc600a42ce827b1cce0524260837307820b2c14c80ed039e03942af8129070a0aec309861d22ca125c0918d631b0e12cc1ff40ab839e00f413d859d1cce0b2c14c802901de03b425c8561044a02aa2b0c59d1cce00a40a481cf0bc6167c2d081290982089426d897b134211944ca412984f6167473382cb053200a40a480ef01da073c6db80b51b16180c1c240ab9b5a18146bf4029839e01b42cf885301ca167413d8029033e04a40a682cb053202ac6998d671b7a00ec08f848d81a2114e863861905e702d403840ab839e00f40148583025209ec2ce81cf00da05341658299033e02ac07285e30b4212e425e8bc906e60bcc03889d51b0d0bce0e78373091900a605581cf0b3e214c01780290256050c07a820b1b9a15846d28df11a8638340c28217052a2152014c59f10a6380c2c181cf0156008c0148b1b09720f742be859d0b42157c01e8ea10c3e02d4038861d08a6125c17984888c3f073c01e83dd00da00c400d859f0b42157c1b980710c3a125c1fd83c10e8d12e606a80d11bb902ae25c81cf00da167c42980e504f6380401e85a3053204ac0a98d8b015602be08f90c70c32) (ReplayFast.packedGroup 6 0x54426f83470556166c20d8e748c530d1c0f840f381e622640f846258eb607c2311c43f024d059e02681668acf0fdc7178566858f0b1c2df876087a70f4c33e461f80a607c230ec2d905aa225230dcc571942321c22b8c728c270d9408c460f88aa25340fd460980d600d4106820b083622620bec3eb041a2e7420d817c8c0b2ff461d8337188917ae8578c7d0bd5180e30188690a1a2192301c5110a4e23722e9c0670096174a26dc2e305c21cba12aca9508b62a1a0cac195033a12843704085810a09548c744b389b612ca2f9c5f303aa1d6a300c3ad169517f623290e48bef17dc5318531121917e6462851b10b917de28d8a6a8be717cc27045f58bea149c2988ba88beb39ac4a445f38d3607ac19745f183aa3aba2f4d0d502dd16de07e83768b4738147c145858b2e0a4475745839786151c5e24571825a341a057cb8305a62faa052c0a5015d15ae60982d505c622d22b1c5ab0b4a2c222b0c5b10b6e2c722adc3f30475044e0868113006905d62d785e8805f00bc0ba405f8732017a13bc2c704ed03b611c80ec815344fc05444f78b9e13da2aac49d0d2914ee2e186468a0f019c3ed42f78a4226420bac01b02e906a60d482f689ef169435644f5851e39ba271c5251c11114e02b90ee83b709240ed405f807a089402f435f8aa238b215fccbf20f1041e8ed810709ee2afa083c107151e0d7c56084e3157a0afc29d435f8a0e29cc27a8aa509c62af41fb855509ee2afc2dc8107151e12d436591c708a60d7c54084871d5629922aac4f7157e16e46f5450789ee2afc2ce85dd0a0e42d44484107820e13de27184f68a9b08344d78a1084ff09fc2b7444785921f820c4c5dd0bb1041e4aa8abe808f16ec65d910d1a1500e620185a908ca174459786f10dde1bdc8e386b50a9609ac86b8447007212d402381a3020e03642b1818881c701ec04d80e28a773ac453242bf89ea2a941fc82c9057e1c246d0877115690afe27a8aa508ba0afa299c11306960c32271c68d09c5141e16c8a3889ef2af4296890e89eb1fdc5cc44eb89461ae2252c4a50979138e8ee89c88207040c21344db89b632bc2a38cb289b714f42a08cac896732c465b853b196912561a384e089231a143e9448d899a39720d5c1ab0579114e2dc8c26888b0b544f5442d8a9a0a5a1ffcc0d0d0608321fec12b05810fc617591c087bf438c16543c785aa24ea1dfc2d512690e5e7c88ac2871b2d1c16a8a668373068c0dc43858b2e0a441478eae870315541df433b868e0cba191c323067625ba1beca6106db296419c8a5a867725ac191833312bd0c8e216896a86030f6c24f863107ad090e1618316833f090c0cf42f386020eea154c2e905de2eca14acad115c9086610c9023043e3b9210cc22504323bd213bc4870b7e09da12fcb77153d0976151820923e6123c8798122848b0bec31f400785be001a11dc3af0d163d020e8c06b03a1080e2c486aa83ff0b6c54441fd8a4e26120f3c2d7146507962cb85890571076e06f8053014e42d45c241d9835e06520ebc1c7135e07bc77187b683a3071c09141c388be11945df41c18026443412841bf842e06fc01e805f03ce125430d41ab83a208320cfc04d2401049e09390c900c105f627d81d6827b1b243e2828480eb191434c836e80db036403a806d092e191209dc06b0562166c19480f708221072094c32306d5049603380e1018d048e19488d880bf035402f41178d9215aa076c03f05ae0b7451340d1888a076a064c98105d624b205ac50717260ba458c40af962e2fb41748b8a814b029457582ef1655029617682eb15ad01be28382ed05d62b62028cae905de2ca2022c4a1164500fe16d82e105aa2762000c0011bc500a67008d67072e37ea000c03f005216742d0827b0abe000414c82cb09ee01140258139022e051c6bb81830b46068c72f80d90402195c24b806d1cb1011613d859d00020a641658d430472011468686690c4a124c0c6803f09ee178c2cf855f1cbe01446bb81410b461304224860f040210f40cf81fc80a319a431384970c4a124c311917d031a0104065859d059616840d1882b0cba080421e84b10b4612241ce83731cb239541f0863a808b09ec2ce800105320b2c01f84f70bc609244ee8df1047618242fa85a2800300fc67685f51cce000401f85e30b3e15f42ce858304f60b2c154804519d2053c2b88cc70982339415d84b3089e19fc35f404580023a9c13d859d05960aa4224843d0bc616742d084c1115a01e427a800b8b3e059a000ce1d007e0004005804502863352022c06904f600fc27b812f01da0f74099859d0b4208e42af8ce90bfa22b41b98ce501b212cc1fe8cd50d4604ec3108cbd0cd2182465c8249198d002e0008139027e350c000827b027205042fe813f1cc6178c11c86091be234b4121819d1a1a38940c686690c52188c8d883f10a22070a000c239001601bc0008045029635dc33681470296350a022c14b1a190006037800b005209ec11c855f00a2000402280a51a2e36043368d4c814b036403686a50d4645f4310812300eb068c21f8124800316840a2804b022e060c6868d771cb2397c0d184b300021972028c57d0b0a168c0288071828a0af2037c00b007e15f42c2827b0472157c27b8cc119be32e415e81a3019619b465e814919d210fc0928645092e3394036c3e10966))) (q (q (ReplayFast.packedGroup 6 0x59209dc06900ce11cc0aa412984d62042040c0810fbd049e43a888d138904862d485ab0f3d047e2cb858d0b2616645bd850482370b5c4fc40f981f22cdc1fb8b4681f30fcc1fc8b4e81eb13440e383e281d70bfc31f40e993fe280c22d8a0080ff2aac1814021804201fa073c37d14fa0ccc5384021804206340c28f4481cb03947ba8437184614c44cf40e581ca30d420489b081cb10cc21b852312cd036e171887081b3105c226408d86f2023206bc04d038e002412d81ed13ba27c2036c2b1026601b409d40ad8b96113c68385910b32022a032c51b00c9028e4ba8c4b0a46311a049c5a90ac5023e1778b308117119c1c84085a10e10fc8494065971e0b5455b40098012071c03289ae80eb044c186406d8bbe166c20d84190069019602681f1099a086a030c5950b6d01067b086a28013071c106808f00220e741b981c7009a019c88682770126059c19f834706921d6c85883b703da00241248247079e042c0208061064a0ad2030c10b030603940268093053213a407e841700c2065c33984a70ade01d42f3806500da0364042811f22fa194c10081b70e924172042cfc91f6e3e9c0d48f7680cb19cc03283e1011602148c4831f1f523de47e581a91f710216329808501b208040db8fbf061e3f3a045c11f01ae191434c831f20aa42347fd81a91f4101d6339855907ba022c03280a30c96194c03a808501ae401c80686391fd502167d88faf01b60212051d18922fa0c7c08f8fd8811719cc03680750ca6193c8be811f1f923edc7d3811b0c7101d606c81b704023e92036d0092026159430d4041838e019c00881670eb60d1c00483cf02160e74047804100c347cc0a84041838e019c00881670eb64434026833f21620d1c00483cf0216023c07a80fd082e01d40c185c9012607b412380e5076e0a6427483730ce6047c31e864522821a64030831f202201047cd40619ff2422c31c90528013071c033801102ce1d6c072804d221a024c19f8347076e42c427d85c9053213a4047839d06e6002c00480a3028a47cc04580fd00ea19cc20b806100da3e8a051c009038e00440b3804d221a024c19f84fb0b92023c1ce800b1cc2174c0a840979522021c562406d9f363e7c1f280d6801301340e38067073a0044047910d0b92024c0b3833f0eb607b411c84fb05320dcc005808b207201b42af80090ba618244f8400989d242e48fd827300120fdc445400984ca363c051863d015a188400480971a49022e04585e108d22d6a036c067009a071c88680110126059c19f8347076e42c43ad829909d2023c1ce837301ce0544079826504e603a403683c507f61a948c4917d0252028c6c1406d9bb6361474b806d1d0103a667c8cff1a4201b468c40e7838e0044886807b011e013404981ed028a47cc11b824f0c1215440d9853e81af18b408f40cb88b611944c24075811e01d47bd40ad8c8a45f434c865306d6375c7448d191b62061c10040a387de36e2049c1c70c5e07c2047c011038e0134033820b03e204ac3ad4075838e03fc07a8075011e01343148fab1f7a3f343398fb302c603a40c2830f01ae0e2412381b71f7619448a08638811f140407c407580220dcc0e3804d00ce26bc88681d7045a13a40f8862f04720cfc1a3875b076e04ac7eb8fd31e860f9409486910c4219a47d940618082019c02681c701ea18a41ce837301ce443414c81f10c5e0cfc1db86732032404431190168083019c02681c701ea18a41ce86730082018403a80e706e6071c88681d7053207c411c833f0c5e19b41db8f6d0c463dba03ac0f5142e0e74026806702c63eac6c48fd31e863f34886819f01d2019406582911f7619541f28fd680c301341ce80f50082071c314822d07120f3c1238183032e018425384ab1f563ef47e68fbb21c215bc18c830f05a2186c599852d124d01861b984e9073a03d4020822d00ea19cc04981b70342023c4158ff3210619140b58699091601841b7908b07ba2f7a049c6730ca6024c8be82ab024101d605680d720b610fc03a84f8811f039c1ce80f5008219cc2748373061e06847f8905b02fa238404782e9024e417a049c0e70ca619448be9141014613e414c8ff7002618e482840418ce6423c7ed8ffd01ce06140208f71045a418418780d7036e194c328917d2282028c31c82990026415a020c1850196010407580930472075a0d0c2ab087e0c3c82d4163838e3eac7de8f431f6606840b1830f1f9a03e68f98fc481eb03d44d78d57009a002c0e38067041607c426f808a81eb071c0338011009a07c43ad80f901f6137c10380f5073a002c13442ab9f9a10fc84142699bbe05442cd82ab2219081e10380f500220e740268067221a09a417382b58016071c0f8815109be0d1c2c2875b055603ec2cd85df1cea0012134d10d053203d4134832504723f3482c866d04923daa134d10d053203d41ce837304d20ad404783251f9a420c847908b01ce068c3114325a3e6350215ac1c702ce18bc106417d9f7a418482d906309f210fc1f440f58022071c026806701ea18920b1c1850082058c15a408f864a013403381c7065a023c00583eb221a4444858817d068e059a1dbc3b707d61992304d10d0c0e0b0c6a08501062d0fa61f48074876f023c1f583b70b0a1822045c33f01161d6c07d91068c5b10fc03a4291838e0cb4148800b03e2) (ReplayFast.packedGroup 6 0x8560088080830f149c086c10d05aa0b84471410d91f60b5c46f407b927e0b5448a407991d2241a039c8f714190186189826505a211f4008806104120acc152839f067a044c0a840618222099416883130ad2154423e801100f20e9c0398215030e01ec095810d00c20202054c78501510c4e13282d108fa044400883130aa20c7c0978e0b073e290c19e848f041213ec18a431f8222099416883130aa211f4008808100f60e9a03cc47d00f20d2c1d243158b4201ac0b343138ad20442004c00907450c2e36d87048503217c14040e38102029c071422b84560ae2178d119074d0b4608882651b76197c2b4853915762cd415ac0b103fb07f4154852705573d7463142a992ee117c4bc429f81da03a20fece2908b611940fe42919d862cd2140cd3505010a364a9852717d90a0647e8527149909e600282a5008509de126861f049d09ce4ac845b12ad09962fa82d305b60992135c2df05b60114298885480c306bc03042698a4e14c427e41fb83f60bc2132ca290a4a28d212ec5510a05080643382d91275044608885cf0786149c28f83c6831f16540394185841201ca088c111170e2aba088c52d0b9e24d416a83c2816f0b7c46a4039882a0612011c02306ce0b6401c802399c202dc0c7802308aa044434982010453164432d418f8fee063c05b8ce1004708a412e802305de3b0c29c82d705aa1a244dd402380462d0212ec02523d1091e05084ad033102de05b82d50b46298211bc23715be08dc1548b1e846f180417483ad15ed08b628d8c1e8453285416a8aca804b009466c421b85aa24a2103c5c30701080625583b5062a103c1ac81d980aa0672012c5dd0bb20092036c2f303b20eea00ac01500d902b600a80ac80c30054030408b802a022a03ac01500e907ee00a84528227005408941d7802a17ca0dbc0150be1069600a83848343005412e4187802a0dda0c2c01509a505ae00a90de82470054091413d802a04f208bc015022d059e00a910682cb005434d413b802a09e2094c0150659048600a868e823b005485840c7802a1a9a061c0150eb5029e00a8b1a8107005486e4081802a031a01ac015006901ae00a841080bb12143ee4045850222ec1718a40804b0094061403b94c60b8c4624025804a00ec2508080807700ec02e8045014e020c0354045808a030e02e803a808b005467080a7004a030c20985c30f8214ec02285731006050c7ac40c3804a00ec3fb88ad091212841aa90cb1cfa0b541be406b80d600ea053c0a71d660392053c0e5007600942ce85dd05a60b643f488ba8077029c5a080231691009603380250076020c02e8025007600e4041c5dd216a00040b5913d0f05019e033806b85ae0b544dd406793b60b84514403b81ca167401285dd216a00ec02ec2d51c0d00ee2ee859d216a00e645182e3145100960128eb300ce017401289f3007201ac08e8bac80732cf408e8b44804b00e4012808300762aec06181211832143460b412181860484605850d180d0486202811b186230ac26381210a7213b41ea868915ea27f41468d4f16dd048626383af1f021b643e28af5051a16d42eb411b8a4e14344b040c3982a301461080c3183e153c08d40c3875e101461284c90b4e048429c83d515e20a3421d84e50a6e08a40614121875e14d436c87c50bae0a34578411b85ae030e34489f88077020c012803b15760b4c5d8850d175500ee01d8083804a2d045a4850d15762d0a012c039018612ec07280250236047404180c2823b0ebc19c87dd08aa478c35784e51c5e3e0208dc0c3020b0b540834025804a030e5a08b470a4624a205bcb41168e147c5a440a79d663382041c2d514b502062ee861680cf019c59b406b85a62e9202ec05d167101a608d8b4080cf0b4c5d0405d85a62e8a01dc2d3175100e659b82d514b1009e5a0802585aa2982011c5271251005e1528012802b1dcc00a82c9002a075c3f74015802a3adc39940158102059401d8015093a059c525806b002e1dcc16184a119de04842e886f1238e020c011833103421c7a011c067074500560b280170ee60b0c01d87c30616008c00a87910ef61dac3c08465215e1bc437b91c70a9617f48f18331004a11cc3bf8ebf096e061401c402580ce0e82011c06708fa030c21883a4802b1c8c0b2803b0bc6005c3b982c3002a284c034802700460094452860f083a0a4c2cd84c305aa1ee43cb8f510f79005e09d803b02ca041405381b708fa1dcc02e8c950242174437891c700d2019c00b814d094203fc094822c814f01a4033845502a900ee59f803a802f01a40338023002e335a041c72105c61dfa035c82d0c5500ee01d8201043500ee08280670f5a059411b81fb048e05240ce803b04ca1dcc0ce8207016e01ac0338017014e04741898082823b081c509833b0bca1d746fa403b8ee60674103818306e60c2c509806704ca1a742f281870eba06946998cc700760472132ca1300ce009c00b80a10bca167c3a34247942617940358067002e00943338ce91c36085c700423780d6019c1038442845b1d8c3bd421b853e1c4a103ca13002e009433385e484030b64171876e83af12140dbc06900ce05520d4c4af0bc9068641690d682534394094419f893a1b4a0c3c06b00ce0eca0bed04109e64222042c0851fa105ae050825282cf01a4452805c82cb120c52e416388b6)) (q (ReplayFast.packedGroup 6 0x167c27085950b1e162407d825503ad0796268820d03c90a9606e80c500c2013400780e30022069419783e314220d342c48165041a095609581ff860a0b020f4c5d10de2471c86b8d35148e0b4c51740078ba21bc48e3842f23c6001c58341cb828a0ea20d4cc650a3625e2097cc550a3625da007c04d00c2058c1a4806101c60134161868d002206940e6800f01d204bc0bcc2a90762146c16a8a7e825f119417281ca801f018402681ab01c60b0c0b1834d031e0f8c2a6868d0d0a04bc0bc859f001e162c2c380dd0ad20fac13781a8825f0b0c17c812f056d037607189f4801f038c02680610586058c1a6818f07c6153434681ed066200440d281cd09ee09fc2cf80dd05720b9c320856f0ad20fac0f490c30f0a003c0a08e9683d315a429c84011d8610bc638851b1301063e00881e9025605920b1c68d0b3e138419785950b1e162407dc4410745038e026806113ae36ec26687b70b92342c168833f06be06ac00881a501c603ec0b183a1018606dc07a83b9031e070c1d68899083a128415281ff04aa0abc16a845b16d507fe0ff83b105d60b540fb8a7a87632d5422f8b5683ff119422d81fe875b1e142b7418f80c201342e48d0b05a200440d28259031e22621d0c10b2199063e02680610f6e0d3468581ed01ea063a15eca05148d0a968f283b082c7018402680fb13ae36ec0b181c3054a0af2168c0d719750af603089d70f110abe635845f18b50a9623282df0395070e0e18bcf08b62f020a9c12b0b920af406b8153008603ca0b1c061009a1edc4eb8dbb01f6058c29c862e8397233446440fb8f6e0d341af8d0b0022069413f868d042a07b417c812f01ea17ba071c04d00c2275c6dd8d0b0f6e0d341af84cd0b9200440d2859f08aa0e7465d862f041214e406181ed02561a34136889901e203ec0b180e303660a946a04163866202c40e582db150e058c54a41cb91860b8c52b41ab868e0e7c24a8dab035607a40a58d52835705046a9415b89c218cc1f1404d82b601342e782d100c10686171886482a326d44a040758b2e0df2026c04d02b6173c03080630d1a06840d58151039601d419882af0dba0e9403342af8b9e0184031815b009a06ac0a8812b0396095c161807509be167c2158139055d01d6193801109c216542688074839704ac362868d0396442c24883a10c6613821d0c2c30b3e00442c785890a0e055a0e5c2c3065e08d42f4804f02ad0546161868d0b3e0e840f484e107c605440e584310dce03720f4c59703d10e86161868d07420cbc11a85e9009e054a1d0c49102a106ae030815b05861a340d085cf0b3e12240d5812b0282095c1d0842909be0abe18b826d055d0e96298851906ee26944c3898f0ab625c21d0c5cf00c2056c161868d034212240d5812b04ae072c22a836709c21624268838105ce1c021c8c5310a320e2649b82d910c9095e008832f07c60d4c0b241ab8586167c0d581cb01ba161c2c4825709c106ae2cf832f07c610a42c785970b1206aa0d0c2c3039a165c0d041238b3e00440b2812309c10e0610682b886fb26bc16041e98b120372063c011065e0d0406341a183960f8a026c391070a173c0308063009a0d441c0839105860d0400881a1025607a401a41a18b9e01840ad81a106fa01341c083890912053a1c8c38100220184026834106a2173c0d0837d0912056c063812b0712053c03e80e1141d0e262e788ad06ce43c437891c70662122407f81450bfe109c4ab851b180d0e1612d856e8703173c03081a106fa1224456907e81bb153415e404d82b6068403084e1099e16242cb858f0b2a173c1be88ad0912018c2cf8011009a0594095838100fa037405d8300870306ac161837b008901360d08061065e173c1be848900c607ac437832f009a015c161815686fb0044193834f0dc61384268811283d307a443741a182b601842e781a105a3018c02285310a320b4443243778a6214644cb43678f6225a20d0c1a106a20d041618011023a07362a6903483430b0c19784e1039a165c889415b8b9e018403187b71a1606841b3805b099a17240088377064e141408e8209062a00d4035811316b6056a1bbc05b099a17242cf80111c7a0d5c3628489115a32ec06b8259113217ec00a82a302a50d9e2e481a10b9e01843db834f115a122468584cd0682141406b82590b3e016c0088209006a099607890cc834311b409985cf00c206843628bc91729068600887b71a16016c1a0811d0b3e13342e4826506ce06841b5836f8bc21994182856f07b20924896436b899a17242cf80111872074465d41a18266172435d81a105810d9e3db8d0b00b613342e48505041206ea1a5c5c505fe0eea19ec2d305b628d20dac33d07e206d4458433d85a62d8a196c49b0bc902de196831f016e0f42159c011056502de28d80b68567029c2b7406185660184057c33d0972146c057433d8a1a149c077432d8b9e1434293860305a30b7c4a5400d88ca0b4400643258a1a149c7a4846512f90c7e5f5851b12910b4628d897a845b08b41684187830e2652159c06102221a34159431385860ffa168c9a30a3632a2159c10d0a4e146c5038aac845b143429389aa830f146c64d4173894205cc3df411b89c6046c271822d12bd049e0c3812680c3018416182b305f20c5a159c11100c20b0c8ef801101060c6a132c55109fd) (ReplayFast.packedGroup 6 0x55a09ace17000d031e030800701160f8c063812b0b9e00242448011000e018455d84d1041a165c2e282c105fe15bc2b4813d01c204ce2ff812185b60542045cabb07c613442cb85c505f60b0c1c040098242002404580eb9d3206d2045c0eb0013002404540ad90aa14b4449408b8266066c003816301e2004403085dd0b3e063c26f805b026a02b40454135851e04d20c7c18f09c1066e030813307c6063e2ca86ce82c704840038abb1d3504860b18121000e063c16d81ab0a5a146c5f7418f85f60c4a0b1c12101d7001c29d801101d6020413f812f856604ba090c1210013001c2e285dd00c2167c00884cd187232ec10480c300110486236812102b711bc25f412180c2173c09086c5217504d6003853b01d6016c15981ec824304d400380f102b614ec0758011010201842e285dd0b3e0d441a0811d0ade15a404180df02c6137c090832b0e2a0b6c1c8815082c735a4063415b80c2001c2ee859f05aa0b6c171815b048a1ffc450415b80c213842ca85cf217504d609a852b02a714b410d4135800e2aec16d87c501c705e4298894e815b0754026407185c221da032c9c705ae28da00ac2e105aa279a007c2e10515001e0038061002a003c03280f103360d2423b82f5065e080c2cc83a901ae04e4038406580c2003c0328014812f0b8447240658946004419380e302c6056a007c015000e0194007851b0a5a2adc07882e30056236a007c00f00c21334032852d000e138419880ad012e2a0a056c0611a1601942968007001e322400a80ad0906054c1618135031e0b0c5e3418f800e116c16d8bd0826b004403084cd09c2342c02d833f0b920b44296859f04b2059c2008bc70ba21bc48e386e4815b019403084cd09c20cc42968007001e14c46048c11010e30da007c01500c204cc23784cd0b3e004468584e100b6003c0ea80ac80cb001c03280f1002a00ac09a40f392060b5449640658022019403087b7067e063c02d811d099a005408681d5036e120c2e482d100b6433485c80f282a70054241801100c21edc19f805b023a133400781d502a606da032c00700ca0b0c0d44065831e018426684e10b92003c0e68cbb01ae001c74d801500c2167c0fd80651ada0c5a0fdce9b0bd2019425385e50636092423441cd894a0052007c4cd09c2016c2e4800e83533a6c032c2db02f214ac4a74015800e005403281a8836b24342898910835706ac4a741b381720a0a0d5c513129506a6003801502ca144c07741958b2e162488c83a882cb0f1c48841358402144c1c440658a5a0192078c0f10b9e18444b2851b185103c6298852b0a32269a00ac061002a03c41a4816508fa0ea2078c00700c2005409a8155099a172407882d107c5055662b852d0197032c15440f180c203c42e48cba81e30184104862f04da14e407882c301622cd2078c5c900c213342cf801502aa0d3419f8011006a03c40958d40831f342c0304165899a0c742e482d082ab1edc0304135899a17240088cbb041200246b480c28013002418e401580c213342e48011009a07541f184e1002a0c9c1a7850502ca035c2ef83bd04f100562e78135091222b40268061099a0f8c0f584e103aa17242cf8011031e0d0465d80d704b2192400a82a302a9063e2e78135091222b403084cd009a0f8c0f581d50b92167c0088505006a035c12c8264826b0134030818f099a0f8c0f58011064e102c0ea81350069063e2e7818f0b2242ea0c7c061099a0f8c270836b0b321b420bcc9410a5a2eba0b2c4cd06a60c520b1c5c901ea32ea007c1ed01ea1412003c00f0cbe001a0adc06b0253044c3754007801e13ac00340e380360d4c12b83270b3e004427085950b1e16240fd40d982320e1c1bf8cc51d79001e2e7806100c6003c02681d501b21b1407183671a221694346856902b607ac0b1833121aa04a483a869d09360594033800682cb172c6d74163809a0184007815b03d615a429c85cf00c60364071836703aa083400884e10b2e16240b28d6900ce3b0c09586cc82b7003c030804d0ade09f42e7806301b20754197867d0641019e688806704e6116c47740e380c21b143db84cd21aa056c36f856f00c218bc2a885c91976167c00880a701c60ab43e688b881c7172465d800511321a74158849b02fe06ca06cc59f0ad215bc06c80e307d627d2071c27b20ea42ca06cc56f04f615a42cf87b71a1615441a090b306de4242033c5310a3211844c3404d821a14c4033400f801e013403080d901bb0d2474240d981b203740718b35019205e427b816282f313dc2e886ef18ce041c05887011c8e29441758a3682c70b542e886ef18ce0b6c8eb8e47165905864a382db12110366030804d0022172c099847301b2038c06e812f821a00fc60140d981b2075a06ec00f00c2013413f80dd01c606ac00881a50586090c0e6868d02c60b9c27b868513a60cc41a48569032a032429c80ff1d861a848e38427201d0376030804d01c6003c09780dd07c613442c4859500220694095810b01fa05c410681fe825f0cbc1f1834d01f70b0c0c740dd80220cbc50880c2801f013403081a701c601340078dbb019305e4232845b18f6146c4c2400f809a003c0718dbb01ba0cc427b85d10dee152c3778c6703d204bc0d4900f02ea05842c181b50a36032206ec00f01c6018402680dd054a26bc0628011034a)))) (q (q (q (ReplayFast.packedGroup 6 0x3400a8009002215a42a8856f0002029c03a84550df6008c0fe859101b101d600a85690a722aec3468074811716542cb858901fa06c41dd407f9a5a411203bc083166901d604b829080d337a4527403f85aa0b6c596400d802a003405c80bb0565008e22a800703fa171c034400d80460054004801100ee00fc22a8da3001a03240eb8571092900fe03a803f00ef008c00a80090d1a36ac1404023800e01d400a8009002201dc01181d700fe115425f8009019204b4452407f800e005403a8077007f0054728868d1aba020c3804023800e005403a80770046115425f800c8047005403a8e51000e01dc116868d1d52174437891c7007e15a429c85eb004501de12e820b00ee070203ac015001201fc05a808b0cbe002403a80148117005403f868d157602da03fc07f13e9020e003806f0a36150a03fc0090cbe019400a80070d1a020c3db833100fe217c0e1407f812607a43c4406580fe0a02011c02300ca022a03fc68d002901d600881d7110201d401883b900fe12ba05ac011014e045a037c06f016901ae0ea820b00d5020e00482150262229203fc41b02ee09ba016c4cb0a1200b47f0407586760d1c24a856f170a133c18040619c520aaa01fc31f0a1a149c4a5400d864a173c0068060802b00fc086851b002901867a48186807f00fc00489d700c101ce5de82e916a500fe03a8009005601cc003803f0a9e01fc1f3403f80e6002401f80830f6e342c1a681ed01ea01ac14f403f80e6001c0418d0b221a01ac04985d10dde319c01f80db01da2cd474f8e71137102c60d8844a80e701cc03a8009000e004455d80df00c20d7c3db8d0b042a0cc41a6817303da03d403585690a7202c407482d705c228ac1d88a331462041c3438a3e8163024c2e886f1238e02c480791e321ae31da030c10d0a4e018451a82d71389037e05c80bb061205aa06dc20515920b5c4e840c7807e03b44f789b880e701cc0048dab010700fc076810d0a4e2712039cabb001236ac0398075002200246d585690a7215442b78083216e031c15a80d98b8e05b2063c4550161025e00380a5018e149c146809705d22492063c0070a86149c0524097927e149c5c5408b800e215c293889c810f0b9416c89b680eb002409389d715761edc6858331069a07b40e3806b00ea022c4e789bd010e26fa045c0db05c621ec043887280eb0b841728887112e021c442406b8b8e32ea034ce0b023e0e7c194835c80cb001c032852705c6286a032c8f91242247419c81028047001c48f8afe8013008c07880230bee01a401185cf001212ac032400980d6008c2fb802301e201a404585cf00121cb40314069804603c404b802300ea031c2fb80691a21031e01185cf094e0196032811a80d3008c2e7800900ca128406181ad0a36008c034896312b613247a640c385aa2d0a035c02300d501d604b802300e9025e01180f10046173c0618097094e019400440c38046030c68880230b9e00242cf80630bba220485a84a10a3214c41bb89a512e20f2c4c740c38046025e2fb808b804614c428c81a080cb22040314015802a019203ac5f700d70b8c2fc4069800e246c28d8af2801f003c4e582d71475006600c8cfa80af339c6758f068047008c74d805702a60b545a340578a6214ac1e3404d84c60d5a011c0230012173c55d8063009a14c4022404d84d623f4171885a80471a34026400980ae173c07280230d1a00242fa40238b9e001c292802280c30b5417089e480af015c030852700d1018604b88fe80af14c429288ed05c2242a004c26908a1001e02b8061034e01d402b8061034e0044003805700c20c9c55d80090b8a17742cf808b03aa07ac2ec820d00d6044c08e81230b3604ac26f80c701fa067c17f91308117001c55d8e1705f600fc2fb400980ae00240308011065e0cc41a98349069e0d0c68580f10bee0f8c2b480fb0b2a134457381290aaa0e9409040678682138202bc0070f8a019c02b808b05a623ec2968a3a811723f42968a5280af0b6c7f3405380a6015c0ce40759d36001c3e282db01c614ac0bc4067800e01842b485531576022c03380750f8a037c2cf85dd0b8a137c00881a50b362aec1be80f703a208ac17840758116019c02d80070ad2154c55d85c50bee1f140618e3d03da0eec17f82b280cf022c00380610ad2154c0088abb0b8a019c03a82ff0ade04941d1407589c2134410681e500ea04fc0ca4067800e022c0308abb0012019c3e285f701861b1409782ff0b8a191c07087f70ade0acc25e825b1a5a1a14248817b01b10386003808b00c22aec00480670f8a17dc06186c5025e0bfc2e286470b9e122407082b30d090386008800700c22aec27084cf0bba167c2e2850701c104be008800700c22aec27084cf0bba167c2e290c3041a17dc0f28075018e141c0a180e186f60482061c009000e2aec2e7856f04b6129424481328117001c00880611576171419783e309a208340458e5101861f1406380df85fe04ba045c0071576022c2fb40c78b2e0ff2045c061000e0024045801115760cbc03383e309a2083426785970b8a031c1a58647010215bc06f80e10de619dc86082350e6e435409a86e10fee036616d80d8826b001c2e29105223215b412585ff0bf103660a8853101b2216a063c06100120cbc1f184cf0b9e122406382350e6e013c0a78135054e) (ReplayFast.packedGroup 6 0x15e0048b7f00aa28cc16d8b2880ab0b2404f82cc8043167c04c865f097e00842c38479094a16242708e3d02d601542cf81668043129432f84bf08f20084270816b1c7a015425f865f0042015c03184a508f21b14242816904da167c2cd82a10595018e25f865f077612140318d0480af12fc242865f02d2015c022c00914d100862c780df09a2197c25f858f004205a402a8479094a167c2cb86490032011202ac479094a06ec11a402180420cbc0f5858f01be01da010c58f0b3e1ffc25f8485099a129402d80090c1a0154267865f08f21cdc00d846f09a205a4067802102fe02ca010c009099a134401040cf897e121426684a500b600243068055099e197c23c873708de13440b480cf004305346d3820d00420552067c4a500b6002402a84cf0cbe12fc23c87370036133423786c5090a05a42cf8143097a0b2c2c783690c1a033c0aa8021035e05ea0aac8690a3a231a059c0b3058608340aa416b8ce20f8a0b4c65f094a167c0b483e3065e163c2cb8589009e13ac32441698cbe0e120b3c7ff1a090466001869c8043008408c860d13120d944b341318b3e123207dc13121060e1c78840a980b60d6423d81ce80ff3c6c2b74031806203ea001c58f001e0f8c2708347000627741364003800602fc89f40038bbe163c2c385dd015218c4118823f07d60dfc2b484ff00fe000a054c005015247cc02140118b3e028485a858f00221382024c4dd09ce01220b1c16921d9055e6648174817702ec0f1405380a607b205dc0bb08e239b44e640bb934211c450540978bba277403e80bb221e025a094c59f0251033e2c48597019e08820aac1551352259c434861313110556010889f10f2225446788c711ba07741b281f92041054e303825282a3016c02a8320827b121c600413581720a12099c543214104c61cc837f1e19048e0918948825f40fc10f8f12825b155c03f9080825743ac87241298bba42d2093c4b5103e3682092cc99205e0cc41d582328247250c19b894080f301e447481df1381048619b8a6c823f187451e82e3116d046e08b89cd05ae28f208bc2e1088904561fc80f482270c2c0ba4111880616cc38c410f87e63ae207dcaa91a562a12045c4d90c0a0ce407d402d805a32840458c34818b27741ed4069818a157201fc03f00d1042e0a486f4820712b4084819902161b82019c0331abd03f619c842481f70cd460340d984ea0362011c43d004503de10190fe81eb16bc66740f38cea076a067c369058101060208d3080cb019417180ce81e30b545a640ef946e0b6444740ed81da147c47940ed91da14b450440eb8bbe2d9c206816681d3043c0ec40e385aa2df2070c2d513c1037e2cf87fe81b7270416b8a3081b3079c4e140cf85aa216203bc4db00ed032e00c83a30049032624f90ca81832dfc5af845716d102de49e8b9b0a462e22056c0cb1336262422b897e80a302b414d8050816b02d417782ed164102d656682eb15c102be27884ef207902b65c08be905d22c52053c2c5052a0bbc5688b24811b0e0c046909906fe425a04dc37115c60bac1768ace805b42ac01640998bbe0cb204bc5e10bbe0014247809680430084665403986f60e6c1c783951e3100d64fb80390069024e04983f307f225ca049c99907ea25b2016cc3517fe0fdc60e40218042085c016407f812601fa04bc3db19e9024e330809281030afc0408cf11e0d024e6ca8c3681170fcc62540818e9a0dd4780407f8c6a30ca03ac31b062e06cc184406786a604540cf40498aea1092018c07514f2117c53d402f81360202011c5a90ac100462f08468801f133c033400d8bc20124025819c8013003400480eb05aa434c289852d01dd002600680070012003c045806b13ae004426681b700fe00ac0aa8dab0f6e0cfc01783310126008c0188a8305aa2d72049c0070012022c007806b002213340db807f005636ac3db833f005e0cc44eb852d01e6025c16a8939126624ac49780931261025e4828107121224044838093875e0302007c00d021a14b40074031a1f600c2045c00d0221021e0438def14a5021e1698aee81070cf459582d5149901fe041800d015a0b6403f852d11f5020e17182d500fe14b442c407f801a15aa03bc08710d60b5c43f407588ca116c544406590aa0b6447d404185c60b54457403198ea1082011c5a90b562c1200acdb305c63862006c009001a00c406e802301260052018c00d0012069c0324023802a1a34006800913ae2aec2d080070b9e0b2c01184ab012e0c0c72985e480470054346800d0012275c140400d8046005400680091b7e024c0118009001a00546df80a10782001c3468abb0606025c0c182390abe0dcc2e782cb20da3d9406780990c4e125c1fd83e120d1008e0068183002a08e42af800906e6001c2e780110d1a0b2c01180a70b3e075c0ea8031041e00bc1de8075018a0f747288307000a1ffc2b7807f1a5a01dc836906b1eca0f14067804107f501fe00380c5060e136419783e30b2a162403f80c9025a16f203fc331000e3aa42e886f1238e01fc041806f06e2146c4c9407f86e641bc836903720520e740df8efe80eb003400480150022029c0eb868d00ea0acc2b7807f02e222040ea83e30642064c04540a7802a008c049c68d015d01d64fa8023802a1a3400680090022008c0eb835f1a1615bc03f80a68047)) (q (ReplayFast.packedGroup 6 0x940078771042240ec0fc852f1925001e01e86fd000d00a6022803d000e01c403f80d9005204a403a4029805200f40038071008a05ec03ac2c923a603ac08180750322091a040c081004901fe022803d001e3a34003807105921f843b8821103de05fc03c807f01d636d40a381bc80ff03845374045807a057401e8eb1007a01fc07b837301b601145e68a2d010a2f5422b808b02260cc46c8408b807a003c0228bdd06e6036c29e8bda810b00f40038b650b0e3fa203fc03d1d6201fc022803d090e09844a2851117b101fe022803d1d622f5a038cfad0079017e7a98f3880b71454012404585a60b6c518403d801208ba014cb6d05aa2a5a013c3f50049005e19b802480273ac401288b321ea255416488b318ba313c007877118c2317c759810f04bd002e73a839e800f001c16a8888800f22ac1718a308003001c005859f0002035c2c0857d0b3a15bc28284388017002c003814b0012002c000859f0b3a00a47268e01007a088c05d824d0026005c161802712a100a6224843d0016001c2f184c1008a04fc014403d9c3616042be859d1d0e141403f4027800239cc726830f1bc1002e0008e3b0ade397c2b280011c76001c2cf85810afa167421c81650a0a088c06b8df0800f001c000856e800f009c00385810afa1412003c59f0b3a10e400085e30b3e016c724803d038e002c0b481ef1c7e0f6c684800704ed00f601e800100b633446f6822502c900f6000805b19a239241cc802509d239041d183a700e20354000800b1bda089402f86150c420214684803d04e202ac72240858c32124c0008149028634fc6e48d73012a06341fb81b880e3000471d805b89d201c404285651d060e1c01283a30116002e02d800a8117089c00080d30b3e16746ff803d04e23a440558d1b04a6090407680ba810b01c4113816480e333942b280010bc6167c0b28223198e071c005816903de016c1ed8cb904ee336c003c0130792001c038407f89e61832030c97f067225d2022c59f0b3a168401880ad057607840308c80800300242ce80450002046a022c59d0b3e01141e14077973e2e6c29e8b9680e3167c2ce80a2808b0b5405b403b801202ea013c59f0b3a10e2012c0451f5a01140128d7919c10096038818b00ee009c0388af3004a01fc038803b00e230b4022859d164e305c6038e8d08aa0b248e98e6905ce36d4045816280ff22cc0224077804a01140078077008a0b24096407780e2062a012c071004a030c5314025808a011c012407180ee01c41c64077808a02640078511004d01c628b809880db03f4031404d801216e4026806d019e06740bc406d8b721704306804d0a2e244a026c04d0b723e3c2dc85c10a2e1832026c04d0b720e5a026c5b9033a045a010c093013100662ee804c801f0084036874521c621b445980191d620b24166858907c61a14270858702d6003c1ab8db502de15bc0798047042240ec068817300e2223a036c0211166006475882c9059a16241f1868509c2161c0b5800f06ae36d40b7856f017e0532034c085012e02bc0be400f803e442c193800f0469008606380198ade09f403b858f019a0064197802100d209441e9869c80d30cbc0ea80110bb2054411a402180ee16248708019065e0e740ea84cd041a1a34078401980ee137c6c88077004215bc12484df0ad21334346806d00d20c147d6801880db01dc2c482cd21c21a347d6814900d9008603b84df0b1e167c2cb858900fe15a4195856f04920f5c34e90e1004211fc257407f9ae2066a03bc19b002205ac270859f1f5a067c03b85dd0b723b1c026407789c2067c7d690e302021a341f1833100ee0c0c07d807f025e15a429c856f049240e40fb8159014e026c22b81131e46097a097c4e1067e09840b581d5143901fe130807e81f73eb4243804700ff01fc34683030ade04bc03780fa833f39e44d94077804201da0cec68d02d9066e3468d04832b374c0314097812e2a32097c0bf01f604cc05f80fb0a3a08da00cc0bf01f6006411b40fb825e03ec04c412f842204ba0c7c009023502fe12d80bf065d06062078180806b00d43db40fd9d4629d2024c33903c201242bb857909ba1b5407e408f811e2fda0c3cc4d187e30f43818c4282430db419a812082f705ec75980c682f7179c0bd84470bce036c0bd8abb1b8e143c54c40b1816218fa0bdc2f701b705ec0c381850d1a038406d418795360b545b941859b8e370a0bfcb0d191e23ac4c6417b8012097c0bd8b7505aa05fa070c2e101c105fe0bd8a9d0a5a241a0bdcec70cc505e62dc811a82ef326c4ca81f9162105ce279907a82e3327c0fc8b12823f002408f411d91e207c2078c21917f103660788a6e806b0d3419f811d0b3e133406c803482db00246e540238b62008c6454169838e187a024c1e106720a5c33c867b0932012204bc2d516c500360fa800d012d045622e811482cf0b8c16a88b082ab0b5416d8b24827b07e457c410f88ba043a08cc4570225043e1fc812681d712b40cb810913ba193409e847510d9037e199810e81b313540c240cf80122b0a029c57f16b6178488e8053049208f40d785df143e07c408c82ce816716840754099843623fa03bc06305aa015a031cde700c62a9c34680d880c7018c6f38745000e2aa2031c90900c614b4554406380c62a8448480470a2e2a8a031c5231211) (ReplayFast.packedGroup 6 0x2ba009c005002601cc40a811e8027063c002810101a2000c16a801300ae03ac06480f9005b01dc09c4013800a024432d401182020014008802d01ea0b0c00980a11cd200d4018840100e600bc0824035800a12ac08f40318202004400982c3005a00240028085023a0414816803b01a60fdc0b2402f80f2131c0a1815e805b004408080050012275c0168013858641f2008c005095201d4008834f018a0b0c04040118202001403a80e4801300440c780090d1a155a008c0110012063c34680b1005e001403a80f100c2004c3468079000a429c018806b07561b5c06180cc806301e4001809b214a0b541d780be805f04bc07840118012063c001803101ea148c07d4005831e00140018009805e01c4256811e800b047c00285dd012600ba002c2d5000a002407f818f0fee00c402b80c9015a030407586f5017e022445e81270d9603c48e390d71c1e0cc43db80f4800b00c42af82d5016e00c416a818f02da02ac07d80050145002607d80310abe1fdc16a800900ae032400880eb00ee10d2008c18f0062157c16a8009014e02dc055816d0fee015c0028031002202fc04480350a2e03c201ac035017a002c095842701321acc143842c814f063c018816d05aa02ac002803b0147145c0ac80f08113015c1fb80be80cf0b54053402f814603bc03c80cb005e10f40ab84b1003217740a880df0142035469586b1011100be018818f0146038405182d5023e03b4033816d009a0eec17e8207027600bc89f40e185aa03820abc18901de028a065c0cb02a30b54051c18f0162054407880190176145c051415182a2006405d80ab0146055c2ee8159806a03720abc019016d054603c80bf023e006405d805707ee177405b80eb00ae1a742ec800701821ac20a4c189023d04c608d812d1e0d026604c8130819f018c07980ce81a3439c235811e8143018c05080ce8113001c01e402f811200ba061c0d107ee030a0a1c2d500ed04fe09f901102363b5209fc12d02523b4a01dc0f503c2000c01d413981b2055a00ac015025f016c08b8164804b0dd4012412d86fe0092094c3990049046e1c38024822f147401241158a520092089c38b0049043e1bc802482070e4c01240f387f2009206dc3650049036622e8024817b118c01240b38a42009204dc48b0779001e25080068133104c00340918bbe001a035c343030100c608180f28007000c08180ce8007157c1e18003014e0264081811f019e00c4033c0f10a2e026a018c0cf0fee018c06c84cd0062035420690e700ce038447380db06860bbc05980d68063033c06f87f700c60fdc2ef80ed083e01ac2bd91c7006200d40128a5f06660f34213809101fe3242018c41f01c200c405e406b883e026c03180ed0d96037401a8031117900d601a806a81bb14bc01240db822a037401240998206001c0538099019d032e03180b18fee047a001c0b1019e029c04c800700061a7a058c68d01b60b4c06c40a187ee037a04cc0790a8a037c37680110141006600c85c51e66040a046c39f011a009204ac5ff0049006608185b9059a43842ee8abb001e026408780b100323b1c06585dd012902c608185b908ea02c408982f2821f040c2dc810f21c1025604a835a82273acc0814099820616e46b28098821f11fc081409982063a9408185b9059a4384007809906aa032e0a580ca815f02fc057840701d5041605f82d501bd040e0b681018d1a063a07ec3f30049028605082d901b103ee16a80a2801300246f240f580120d8a03bc00900ed008e004802281e700241cb40f18012183205bc009016d030600480c0805b002401640ef80121872076c0090f2503ae0048b6881c3002454940df801229da06dc00914a903660048a3c81af002451140d580122a12069c009133503460048cb6819b002462640c980122e7a061c009194502fe0048b50817700245cd40af80122b72056c00916bd02ae00487d4814f002456340a3801224f2050c0091129026e0048912812f143c0124079801204145cb4073881a001a029c16701dd00e601c80248093025c0034045853202d4039400b86660092002c26d00a601e4050858f13ba0f8c2f08005032e051418b82e71d62051c1f6813901fe1fdc2c385dd0b220024732844d06c637940c380ad009200c2002c05300f202842c78591237607cc13689dd1d6220541f18005058637cc6a080451cad00162ef85dd237a0c5c002814b001501e62f08321223a0662029c5e100a609b42f083190bba450c18d8145237a065a030c0090965014e12480530331011600483630e1e0784030401f88b2009200dce8d10dd006600e801b003e0114149841d00f10006000801881330004064409780022c9a04ac00104c5024e00090b4811700043ff4085800213d203fc001218501e6000859a80d30c0c03485d500dd01d603a8229109901d61a2811e80e300048654045803a007c26b403d80021792014c49f000d004e2858007830a001c014803d1d1a1154022802500e222cc4aa91d321ea313c173801307e603d40bd825e80e301c403a803d12aa260c0038029008a009406f898a80e3001c014803d00e201140128b0b12aa037c5814075805201140128333083e0f0401e807105920c6c03a835500fe09ec3b881ef042205fc03c902a80ff001c0148045004a41dc1f983f5191901d601e8071008a))) (q (q (ReplayFast.packedGroup 6 0xd200cc0331e9e1c1a003c05d0021000e00880030042056c48280050006240c00d800f1216005c00f90d70d52319c00c807b0b5e001c2f6402180060434001801100ca001400189030036018c05e800f1216005c02481250d8203f4480401b8006006c008801900f601c4486803300420b7c0158854804300140018011003201ec02a89051206008c031400380420094001801500e22ab2001c011004a00840078aad01a6032402780ef1c3e000c0314025804a018c0668025097e018a012c027022d000e0028021002200645598a7d0036009454582dd1a6204644e280090005009e0028021002a29f4008801900aa2acc545803300470464198806f0119008601b81148037006c000c0190001006e00a80a7003602b40518011000a032406980d908aa012c022401b814e14440554015801e0046043806b0a2e00fc008806b010e148c0414011809e011a003c07b1f2602aa001c00500610006034808701ba001406b8001000e021c01684550006039416d80f3007203ac3604007800e0044013856a8023001c00080590006006c05d80b3002a004411d80a08037001401080070002035c22a800305b601b454186c10023035c00d83310021008600380030169001e06e800700b2035c22a8003009e008405d8099005e011c04a40218042009c03240218006000400380d7003611540278021008e04fc01191e30d5e182c02d80e506220382013c5dd0125001e0028038800300ec2ee8093000a035c00d804f009a004401d800701d2000200ac0150172009c0484045817600e400b8f5321ad010e16d80448067387c019400580c2001443e80ca8067013c0198541144200cc021804f0185010e08b8037813e0362019c0330a8e041a019c03303f201aa019c2db006500d600b84c5003e0442019c033012e00cc26282890b5a00d414e868103a6152438580370072100c01ec055017500de06891c1017500d62a085e70a7215a404740338a820b6c041800f05aa01da004c10b0011009606f8008803b0354004401b82960022008c3a30021004e03980788023006c03f400981ce0044037800900260504008401581e603f4059401380260044037801d01c603b40128015006604340078043030608e42ec803d06aa0c8c780814d03260d847b3403381da00740128015001e00d40198011001e02a40404035803a08442214015a0fa0054108903a804b038c00e804301250076008806101da038c037814701e2003c4ee810906aa41f400c8035003a443c0288024803b004403080ed01c601bc0a380f113ba003c0848355006a43d40c1821300fa007401b820f207605dc5fd8fc120163d9c81581a31c62197201ad07d003203f402b803481e32774108907d2076042400ac0f101ea0054079813d188103d60b28c4903f22bea078c0fd004e05c40b24035806a0092071c0f1001e15ac076907d01c603cc44540f18026019402985110081038e0378010804b419c0129068816b038c0314015802a41f201ac035016a2bf203fc0231e32046c84a405b80b625c202ec01900f5002e01c8017001602c2022c2d500fd000e02e8002806b00d4022400f801e000a047c035011d00fe01a803e81df108c00140ed9042000a054c0a9000503ae01a812281cf1ba40014051806a014205ac0350169020e01a8082810f00d404340c7806a031a072c03502c103862b38002808f011c00140df806a0f7a052c0350149036e7af800281b3359400140d78fba000a04fc09f000503568a5800281a7098400140cf8902000a066c4850005032e8708002819316ec00140c5806a2ef2061c0351231030601a8be2817f00d445f40bb806a0af205cc035176902de01a8bb8816700d45dd40b1806a2eda057c03517c102b601a8a4e815700d447e40a7806a2932051c03514ad028601a8bf2813b00d4460409b806a2baa04cc035128d025601a894a812300d45f24089806a2fd2042c03517e101fe01a8ac880f300d44934077806a2cc203ac035165901ce01a82d511f901c604e800280df121c001406b806a2fe2034cec70005019e01a815480c311fc0014059a1c6000a02bc035060501560ae8002809f3eb4001404b88ea000a01dc0351a0900e6516803580aa000a018c12101cd00be07985b301b6325c35b4029812200a401e402d8166037448540238206043c790401b8252044c0968f16802b03cc013896c801304c478181310011004e3b88002801304a483c40058006128c3ee90e10b7e16ec7468005001e0c0c0044005800643842c584ab000a006a004c00903ee04cc052851100dd00260018e8d032900160018005001212a406882c70026005400185e11d1a214c0f8807f0b9a071c0e485b90b76008c1278135038a04dc0344023879e0e9a00ac00301a200242548431058e004c01183d3079e02e400a814e8047000c00482c70952034421880131d1a054c129814f026a005609b83a704cd004e001826101ee000c74680148023176c001400980060c342ed81cb028a0252002c53300120c3402580048013013c04a400580b200e2001c16d000a0524058800501a20024070800900ce0024001800501a20044011810105aa018c06b80cf01b20872004c003000a034408080bb00ae03ac06480f30059000e002807500260044080800901a201e40c7800313ae03d426382d500ee) (ReplayFast.packedGroup 3 0xce403880b68017036c06780cb0b0e002a006c083022a004a005c08b000e000c17180be800f013c00a8019001e001c274809b03f2002c2ee801d014a0844708400b8032003400a80070036022c0078005015e13a404d81f9001600e422b803c801b006c0078019000e005404d81f909d2002c03782112095002e002803900920844006808b012602bc058800b017a03f4360401b802a001c020401985b6000a007c0070006004400783be800f001401c8003000e013c02140078032144400340198036131400180550032100c033401980aa00cc2da82890a92006438281750175006e001801b00b2019a00dc0030512)) (q (ReplayFast.packedGroup 2 0x1c400b82e3013a245c0144009818e001c06480010012032a003c00700060b5403a4001802200040068071000e014a000c005001a015405d80830016000401c80070092003c00980b70182017c0424013800a015405d803901a6115486b86a9238e1af472590ad018a0ebc044400f800a00340418039000e) (ReplayFast.packedGroup 0 0xa800305b6001400180390106000403581e1000e032406584550012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27483 : (runProg 6 (evenMask 217) (s27483,get4 s27483 0) p27483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h47 h52 h64 h76 h80 h84 h87 h90 h93 h99 h104 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s27483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4548,(R Z7398 u80 80),(R u1 Z3 1)⟩,⟨Z940,Z5270,Z940,Z940⟩,⟨Z2083,Z5663,Z2083,Z2083⟩,⟨Z3322,Z6386,Z3322,Z3322⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4939 u90 90),(R (R (R Z7767 u28 28) u47 47) u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5378 u90 90) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2285,Z5805,Z2285,Z2285⟩,⟨Z3574,(R Z6632 u99 99),Z3574,Z3574⟩⟩,⟨⟨Z450,(R (R Z5077 u84 84) u90 90),Z450,Z450⟩,⟨(R (R Z1600 u87 87) u93 93),Z5472,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2661 u116 116),Z6046,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3880,(R Z6840 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R Z651 u93 93),(R Z5156 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1825,(R Z5571 u93 93),Z1825,Z1825⟩,⟨(R u121 Z2951 121),(R Z6206 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4282 u90 90),Z7056,(R Z4282 u90 90),(R Z4282 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4632,(R Z7494 u99 99),(R u65 Z24 65)⟩,⟨Z982,(R Z5324 u90 90),Z982,Z982⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5694 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3373,Z6448,Z3373,Z3373⟩⟩,⟨⟨Z293,(R Z4966 u93 93),(R (R (R Z7831 u47 47) u99 99) u111 111),Z293⟩,⟨Z1368,(R Z5397 u90 90),Z1368,Z1368⟩,⟨(R u126 Z2384 126),Z5850,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3689,(R (R (R Z6678 u47 47) u104 104) u111 111),Z3689,Z3689⟩⟩,⟨⟨(R Z515 u12 12),(R Z5096 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5510 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2678 52),Z6088,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z4086,(R (R Z6864 u99 99) u104 104),Z4086,Z4086⟩⟩,⟨⟨(R u7 Z707 7),(R Z5181 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5587,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6248,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4342,Z7159,Z4342,Z4342⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4706,Z7604,(R u1 Z40 1)⟩,⟨Z1088,(R Z5340 u90 90),Z1088,Z1088⟩,⟨Z2204,Z5733,Z2204,Z2204⟩,⟨Z3427,(R Z6506 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z327 71),(R Z4987 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1393,(R (R Z5414 u90 90) u117 117),Z1393,Z1393⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z5962,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3737,Z6758,Z3737,Z3737⟩⟩,⟨⟨(R u76 Z581 76),(R Z5115 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1744,(R Z5526 u93 93),Z1744,Z1744⟩,⟨Z2830,Z6128,Z2830,Z2830⟩,⟨(R Z4142 u84 84),Z6901,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5200 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z5610,Z1924,Z1924⟩,⟨(R u121 Z3055 121),(R Z6298 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4392 u93 93),(R Z7249 u28 28),(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4914 u84 84),(R Z7723 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5357 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,Z5765,Z2250,Z2250⟩,⟨Z3501,(R (R Z6552 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z366 71),(R Z5058 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5432,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6004 u99 99),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3830,Z6797,Z3830,Z3830⟩⟩,⟨⟨Z609,(R Z5133 u84 84),Z609,Z609⟩,⟨Z1767,(R Z5550 u93 93),Z1767,Z1767⟩,⟨(R u52 Z2885 52),Z6170,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨(R Z4200 u93 93),(R Z6942 u80 80),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨Z879,(R Z5227 u93 93),Z879,Z879⟩,⟨(R u7 Z1984 7),Z5632,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3198 126),(R Z6334 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4450,(R Z7294 u80 80),Z4450,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4570,(R (R Z7437 u80 80) u99 99),(R u1 Z7 1)⟩,⟨Z958,Z5300,Z958,Z958⟩,⟨(R u57 Z2099 57),Z5669,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3328,Z6404,Z3328,Z3328⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4944 u90 90),(R Z7781 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5383 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2289,Z5815,Z2289,Z2289⟩,⟨Z3611,(R Z6640 u99 99),Z3611,Z3611⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5081 u84 84) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1605 u87 87) u93 93),Z5480,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R Z2665 u99 99),Z6058,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3885,(R Z6844 u28 28),Z3885,Z3885⟩⟩,⟨⟨(R u30 Z655 30),(R Z5163 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1829,(R Z5575 u93 93),Z1829,Z1829⟩,⟨(R u121 Z2955 121),(R Z6216 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4290 u90 90),Z7064,(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4650,(R Z7522 u28 28),(R u65 Z28 65)⟩,⟨Z1032,(R (R Z5328 u90 90) u93 93),Z1032,Z1032⟩,⟨Z2164,Z5699,Z2164,Z2164⟩,⟨Z3382,Z6460,Z3382,Z3382⟩⟩,⟨⟨Z297,(R Z4970 u93 93),(R (R Z7850 u47 47) u111 111),Z297⟩,⟨Z1375,(R Z5401 u90 90),Z1375,Z1375⟩,⟨(R u126 Z2391 126),Z5856,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3707,(R (R Z6692 u47 47) u111 111),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5103 u84 84) u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u65 Z1695 65),(R Z5514 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2682 52),Z6102,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z4114,(R Z6869 u104 104),Z4114,Z4114⟩⟩,⟨⟨(R u7 Z719 7),(R Z5185 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5592,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z3021 57),Z6258,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4360,Z7182,Z4360,Z4360⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4720 u117 117),Z7622,(R u65 Z62 65)⟩,⟨Z1114,(R Z5344 u90 90),Z1114,Z1114⟩,⟨(R (R Z2236 u99 99) u111 111),Z5744,(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3443,(R Z6514 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z335 7),Z5014,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u76 Z1439 76),(R Z5418 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2518 57),Z5976,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3758,Z6765,Z3758,Z3758⟩⟩,⟨⟨(R u76 Z588 76),(R Z5121 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1752,(R Z5530 u93 93),Z1752,Z1752⟩,⟨Z2837,Z6138,Z2837,Z2837⟩,⟨(R Z4166 u84 84),Z6920,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5204 u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z5615,Z1937,Z1937⟩,⟨(R u121 Z3059 121),(R Z6306 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4402 u93 93),(R Z7258 u99 99),(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4919 u84 84),(R (R Z7734 u28 28) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,(R Z5361 u90 90),Z1182,Z1182⟩,⟨Z2259,Z5772,Z2259,Z2259⟩,⟨Z3519,(R (R (R Z6560 u28 28) u47 47) u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z392 1),(R Z5065 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,Z5436,Z1554,Z1554⟩,⟨Z2613,Z6014,Z2613,Z2613⟩,⟨Z3839,Z6807,Z3839,Z3839⟩⟩,⟨⟨Z620,(R Z5137 u84 84),Z620,Z620⟩,⟨Z1787,(R Z5557 u93 93),Z1787,Z1787⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z6180,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,⟨Z4248,(R Z6997 u28 28),Z4248,Z4248⟩⟩,⟨⟨Z897,(R Z5232 u93 93),Z897,Z897⟩,⟨(R u7 Z1996 7),Z5637,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6352,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨Z4474,(R (R Z7300 u80 80) u99 99),Z4474,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4590,(R (R (R Z7469 u80 80) u99 99) u104 104),(R u1 Z16 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5313 u90 90) u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u121 Z2119 121),Z5677,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,Z6416,Z3341,Z3341⟩⟩,⟨⟨Z247,(R (R Z4948 u90 90) u117 117),(R (R (R Z7788 u47 47) u104 104) u111 111),Z247⟩,⟨(R u121 Z1277 121),(R Z5387 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2342 u111 111),(R Z5828 u117 117),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3644,(R Z6654 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5085 u84 84) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u30 Z1620 30),Z5488,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u52 Z2670 52),Z6068,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨(R Z4052 u84 84),(R Z6851 u104 104),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z683,(R Z5169 u84 84),Z683,Z683⟩,⟨Z1833,(R Z5579 u93 93),Z1833,Z1833⟩,⟨(R u121 Z2959 121),Z6232,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4306 u90 90),(R (R Z7072 u28 28) u80 80),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4676,(R (R Z7561 u47 47) u111 111),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5332 u90 90) u93 93),Z1049,Z1049⟩,⟨Z2180,(R Z5703 u117 117),Z2180,Z2180⟩,⟨Z3388,(R Z6476 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z316 7),(R Z4974 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1381,(R Z5406 u90 90),Z1381,Z1381⟩,⟨Z2454,Z5868,Z2454,Z2454⟩,⟨Z3713,(R Z6716 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5107 u84 84) u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1712,(R Z5518 u93 93),Z1712,Z1712⟩,⟨(R u52 Z2686 52),(R Z6112 u80 80),(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨(R Z4124 u84 84),(R (R Z6882 u47 47) u111 111),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5190 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1885,Z5596,Z1885,Z1885⟩,⟨(R u57 Z3031 57),(R Z6268 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4370 u93 93),(R Z7191 u80 80),(R Z4370 u93 93),(R Z4370 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4732,(R (R Z7668 u99 99) u104 104),(R u65 Z66 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5348 u90 90) u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2240 u99 99) u111 111),Z5754,(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨Z3470,Z6532,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z339 7),Z5036,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,(R Z5422 u93 93),Z1461,Z1461⟩,⟨(R u121 Z2542 121),Z5986,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,(R Z6780 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5125 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1757,(R Z5540 u93 93),Z1757,Z1757⟩,⟨Z2857,Z6146,Z2857,Z2857⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z6927 u104 104),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨(R u65 Z851 65),Z5209,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,Z5622,Z1957,Z1957⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6314 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4412 u93 93),(R (R Z7262 u47 47) u111 111),(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4927,(R (R (R Z7738 u28 28) u47 47) u111 111),(R Z163 u12 12)⟩,⟨Z1203,(R Z5367 u90 90),Z1203,Z1203⟩,⟨Z2276,Z5782,Z2276,Z2276⟩,⟨Z3546,(R Z6584 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5069 u84 84) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1574,Z5448,Z1574,Z1574⟩,⟨(R u52 Z2620 52),Z6028,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3859,Z6812,Z3859,Z3859⟩⟩,⟨⟨Z626,(R Z5143 u84 84),Z626,Z626⟩,⟨Z1791,(R (R Z5562 u93 93) u117 117),Z1791,Z1791⟩,⟨(R u57 Z2939 57),Z6188,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7027 u104 104),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5237,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2036,Z5646,Z2036,Z2036⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6362 u28 28),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,⟨Z4490,(R Z7348 u104 104),Z4490,Z4490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4614,(R (R Z7479 u80 80) u104 104),(R u65 Z20 65)⟩,⟨(R u52 Z974 52),(R Z5318 u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u121 Z2126 121),Z5685,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,(R Z6432 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z271,(R Z4952 u93 93),(R Z7808 u104 104),Z271⟩,⟨Z1341,(R Z5392 u90 90),Z1341,Z1341⟩,⟨(R Z2347 u111 111),Z5836,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3651,(R (R Z6664 u47 47) u111 111),Z3651,Z3651⟩⟩,⟨⟨Z493,(R Z5089 u84 84),Z493,Z493⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5502,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u52 Z2674 52),(R Z6076 u99 99),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨(R Z4068 u93 93),(R Z6858 u104 104),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5175 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u52 Z1837 52),(R (R Z5583 u93 93) u117 117),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2963 121),Z6240,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4316 u93 93),(R (R Z7104 u47 47) u111 111),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4696 u117 117),(R Z7591 u28 28),(R u1 Z36 1)⟩,⟨Z1076,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1076,Z1076⟩,⟨Z2187,Z5707,Z2187,Z2187⟩,⟨Z3415,Z6492,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z320 71),(R Z4978 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,(R Z5410 u90 90),Z1389,Z1389⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z5954,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3719,(R Z6733 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1729,(R Z5522 u93 93),Z1729,Z1729⟩,⟨Z2825,Z6120,Z2825,Z2825⟩,⟨(R Z4132 u84 84),(R Z6891 u28 28),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩,⟨⟨(R Z780 u12 12),(R Z5195 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1920 u117 117),Z5603,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3045 121),(R (R Z6284 u47 47) u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4382 u93 93),Z7232,(R Z4382 u93 93),(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4907 u84 84) u93 93),(R Z7700 u104 104),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R Z5352 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2244,Z5759,Z2244,Z2244⟩,⟨Z3489,(R (R Z6542 u28 28) u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z343 7),(R Z5047 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5426 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2560,Z5996,Z2560,Z2560⟩,⟨Z3805,Z6793,Z3805,Z3805⟩⟩,⟨⟨Z599,(R Z5129 u84 84),Z599,Z599⟩,⟨Z1761,(R Z5546 u93 93),Z1761,Z1761⟩,⟨(R (R Z2875 u87 87) u117 117),Z6154,(R (R Z2875 u87 87) u117 117),(R (R Z2875 u87 87) u117 117)⟩,⟨(R Z4186 u84 84),(R Z6934 u80 80),(R Z4186 u84 84),(R Z4186 u84 84)⟩⟩,⟨⟨Z859,(R Z5222 u93 93),Z859,Z859⟩,⟨(R (R Z1974 u104 104) u118 118),Z5627,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z3120 u128 128),(R Z6326 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4420 u93 93),(R (R Z7280 u47 47) u111 111),(R Z4420 u93 93),(R Z4420 u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4935,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u76 Z182 76)⟩,⟨Z1222,(R Z5373 u90 90),Z1222,Z1222⟩,⟨(R u76 Z2281 76),Z5796,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3568,Z6600,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5073 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1585,Z5457,Z1585,Z1585⟩,⟨Z2632,Z6036,Z2632,Z2632⟩,⟨Z3864,Z6820,Z3864,Z3864⟩⟩,⟨⟨(R Z646 u93 93),(R Z5150 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u52 Z1821 52),(R Z5567 u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z2947 57),(R Z6196 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4272 u90 90),Z7047,(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩,⟨⟨Z926,Z5252,Z926,Z926⟩,⟨Z2047,Z5652,Z2047,Z2047⟩,⟨Z3318,Z6370,Z3318,Z3318⟩,⟨Z4506,(R Z7383 u104 104),Z4506,Z4506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4554,(R Z7411 u80 80),(R u1 Z4 1)⟩,⟨Z941,Z5278,Z941,Z941⟩,⟨(R u57 Z2086 57),Z5665,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,(R (R Z6390 u47 47) u111 111),Z3323,Z3323⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4940 u90 90),(R (R Z7777 u99 99) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5379 u90 90),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u76 Z2286 76),Z5809,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3579,(R (R Z6634 u99 99) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z459,(R (R Z5078 u84 84) u90 90),Z459,Z459⟩,⟨(R (R Z1601 u87 87) u93 93),Z5473,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6048,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3881,(R (R Z6841 u28 28) u99 99),Z3881,Z3881⟩⟩,⟨⟨Z652,(R Z5157 u84 84),Z652,Z652⟩,⟨(R u52 Z1826 52),(R Z5572 u93 93),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u121 Z2952 121),(R Z6208 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4284 u90 90),(R Z7058 u28 28),(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4640,(R (R Z7498 u47 47) u111 111),(R u65 Z25 65)⟩,⟨(R u52 Z983 52),(R Z5325 u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5695,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3375,Z6452,Z3375,Z3375⟩⟩,⟨⟨Z294,(R Z4967 u93 93),(R (R Z7837 u47 47) u111 111),Z294⟩,⟨Z1369,(R Z5398 u90 90),Z1369,Z1369⟩,⟨(R u126 Z2386 126),Z5852,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3690,(R (R (R Z6680 u47 47) u104 104) u111 111),Z3690,Z3690⟩⟩,⟨⟨(R Z517 u12 12),(R Z5097 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5511 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2679 52),(R (R Z6090 u47 47) u111 111),(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z4094,(R Z6865 u99 99),Z4094,Z4094⟩⟩,⟨⟨(R u7 Z710 7),(R Z5182 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5588,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z3018,Z6252,Z3018,Z3018⟩,⟨Z4350,(R Z7163 u104 104),Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4708,(R Z7612 u99 99),(R u1 Z41 1)⟩,⟨Z1103,(R Z5341 u90 90),Z1103,Z1103⟩,⟨Z2209,Z5736,Z2209,Z2209⟩,⟨Z3428,(R Z6508 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z329 71),Z4990,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u76 Z1426 76),(R Z5415 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2507,Z5964,Z2507,Z2507⟩,⟨Z3738,(R Z6759 u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u76 Z582 76),(R Z5117 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1746,(R Z5527 u93 93),Z1746,Z1746⟩,⟨Z2831,(R Z6130 u28 28),Z2831,Z2831⟩,⟨(R Z4150 u84 84),(R Z6912 u104 104),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5201 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z5612,Z1925,Z1925⟩,⟨(R u121 Z3056 121),(R Z6300 u80 80),(R u121 Z3056 121),(R u121 Z3056 121)⟩,⟨(R Z4394 u93 93),(R Z7251 u28 28),(R Z4394 u93 93),(R Z4394 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4915 u84 84),(R Z7726 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5358 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,Z5768,Z2253,Z2253⟩,⟨Z3503,(R Z6554 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5059 u84 84) u93 93),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5433,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6008,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3833,(R Z6801 u104 104),Z3833,Z3833⟩⟩,⟨⟨Z612,(R (R Z5134 u84 84) u117 117),Z612,Z612⟩,⟨Z1770,(R Z5554 u93 93),Z1770,Z1770⟩,⟨Z2888,(R Z6174 u80 80),Z2888,Z2888⟩,⟨Z4230,Z6959,Z4230,Z4230⟩⟩,⟨⟨Z882,(R Z5228 u93 93),Z882,Z882⟩,⟨(R u7 Z1987 7),Z5633,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3205 126),(R (R (R Z6338 u47 47) u80 80) u111 111),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4452,(R Z7295 u80 80),Z4452,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4582,(R (R Z7445 u28 28) u80 80),(R u1 Z13 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z5301,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 Z2112 121),Z5670,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3335,Z6408,Z3335,Z3335⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4945 u90 90),(R Z7782 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5384 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z5816,Z2295,Z2295⟩,⟨Z3613,(R (R (R Z6642 u47 47) u99 99) u111 111),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5082 u84 84) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1606,Z5481,Z1606,Z1606⟩,⟨(R u52 Z2667 52),Z6060,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3886,(R (R (R Z6845 u28 28) u47 47) u111 111),Z3886,Z3886⟩⟩,⟨⟨Z657,(R Z5165 u84 84),Z657,Z657⟩,⟨(R u52 Z1830 52),(R Z5576 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z2956 121),Z6218,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4294 u90 90),(R Z7068 u80 80),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4654,(R Z7523 u28 28),(R u65 Z29 65)⟩,⟨Z1044,(R (R Z5329 u90 90) u93 93),Z1044,Z1044⟩,⟨Z2171,Z5700,Z2171,Z2171⟩,⟨Z3384,(R Z6466 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z304 7),(R Z4971 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1376,(R Z5402 u90 90),Z1376,Z1376⟩,⟨(R u126 Z2393 126),Z5860,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3708,(R (R Z6708 u47 47) u111 111),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5104 u84 84) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1703 65),(R Z5515 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2683 52),Z6104,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z4116,(R (R Z6871 u47 47) u111 111),Z4116,Z4116⟩⟩,⟨⟨(R u7 Z722 7),(R Z5186 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z6260,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4362,(R Z7183 u104 104),Z4362,Z4362⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4724,(R (R Z7627 u47 47) u111 111),(R u65 Z63 65)⟩,⟨(R Z1123 u94 94),(R Z5345 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2237 u99 99) u111 111),Z5750,(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3445,(R Z6516 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z336 7),Z5015,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5419 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2522 57),Z5980,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3759,Z6766,Z3759,Z3759⟩⟩,⟨⟨(R u76 Z592 76),(R Z5122 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1753,(R Z5531 u93 93),Z1753,Z1753⟩,⟨Z2839,Z6140,Z2839,Z2839⟩,⟨(R Z4168 u84 84),(R Z6922 u28 28),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5205 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5616,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3060 121),(R Z6308 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R Z4404 u93 93),Z7259,(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4921 u90 90),(R Z7735 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1193,(R Z5362 u90 90),Z1193,Z1193⟩,⟨Z2271,Z5773,Z2271,Z2271⟩,⟨Z3521,(R Z6568 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z398 1),(R Z5066 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,Z5437,Z1557,Z1557⟩,⟨(R u52 Z2616 52),Z6016,(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3840,(R Z6808 u28 28),Z3840,Z3840⟩⟩,⟨⟨Z621,(R Z5138 u84 84),Z621,Z621⟩,⟨Z1788,(R Z5558 u93 93),Z1788,Z1788⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6182,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨(R Z4254 u90 90),(R Z7004 u104 104),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩,⟨⟨Z909,(R Z5233 u93 93),Z909,Z909⟩,⟨(R u71 Z2019 71),Z5638,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6356,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨Z4478,(R Z7303 u80 80),Z4478,Z4478⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4594,(R (R Z7470 u80 80) u99 99),(R u1 Z17 1)⟩,⟨(R Z969 u87 87),(R Z5314 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u121 Z2121 121),Z5678,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3351,(R Z6422 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z268,(R Z4949 u90 90),(R (R Z7791 u47 47) u111 111),Z268⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5388 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2344 u111 111),Z5829,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3645,(R Z6656 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5086 u84 84) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1637,Z5491,Z1637,Z1637⟩,⟨(R u52 Z2671 52),Z6070,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨(R Z4058 u90 90),(R (R Z6853 u47 47) u111 111),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨Z696,(R Z5171 u84 84),Z696,Z696⟩,⟨(R u52 Z1834 52),(R Z5580 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2960 121),(R Z6234 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4308 u90 90),(R Z7073 u80 80),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4680 u117 117),(R (R Z7575 u47 47) u111 111),(R u65 Z33 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5333 u90 90) u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2183,(R Z5704 u117 117),Z2183,Z2183⟩,⟨Z3390,Z6478,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4975 u93 93) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,(R Z5407 u90 90),Z1384,Z1384⟩,⟨Z2472,(R Z5869 u117 117),Z2472,Z2472⟩,⟨Z3715,(R Z6726 u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5108 u84 84) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1723,(R Z5519 u93 93),Z1723,Z1723⟩,⟨Z2735,Z6114,Z2735,Z2735⟩,⟨(R (R Z4126 u84 84) u90 90),Z6887,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5192 u84 84),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1888,Z5597,Z1888,Z1888⟩,⟨(R u57 Z3032 57),Z6272,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4372 u93 93),(R (R Z7197 u80 80) u104 104),(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4904 u84 84),(R Z7673 u104 104),(R u65 Z67 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5349 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2241 u99 99) u111 111),Z5755,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3471,(R Z6536 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z340 7),Z5037,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5423 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u121 Z2547 121),Z5988,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3780,(R (R Z6786 u80 80) u99 99),Z3780,Z3780⟩⟩,⟨⟨(R u76 Z596 76),(R Z5126 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1758,(R Z5541 u93 93),Z1758,Z1758⟩,⟨Z2859,Z6148,Z2859,Z2859⟩,⟨(R Z4180 u84 84),Z6928,(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩,⟨⟨(R u65 Z853 65),Z5214,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1968,Z5624,Z1968,Z1968⟩,⟨Z3107,(R Z6316 u80 80),Z3107,Z3107⟩,⟨(R Z4414 u93 93),(R (R Z7273 u99 99) u104 104),(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨Z164,Z4928,(R Z7740 u28 28),Z164⟩,⟨Z1205,(R (R Z5369 u90 90) u117 117),Z1205,Z1205⟩,⟨(R u76 Z2277 76),Z5786,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3547,Z6586,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z422 65),(R Z5070 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1577,Z5449,Z1577,Z1577⟩,⟨(R u52 Z2623 52),Z6030,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3860,(R Z6813 u104 104),Z3860,Z3860⟩⟩,⟨⟨Z629,(R Z5145 u84 84),Z629,Z629⟩,⟨Z1818,(R Z5563 u93 93),Z1818,Z1818⟩,⟨(R u57 Z2940 57),Z6190,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4262 u90 90),(R (R Z7031 u47 47) u111 111),(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5243 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2041,(R Z5647 u117 117),Z2041,Z2041⟩,⟨(R Z3259 u128 128),(R Z6364 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩,⟨Z4494,(R Z7365 u104 104),Z4494,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4616,(R (R (R Z7483 u47 47) u80 80) u111 111),(R u65 Z21 65)⟩,⟨Z976,(R Z5321 u90 90),Z976,Z976⟩,⟨(R u121 Z2128 121),Z5688,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,Z6434,Z3357,Z3357⟩⟩,⟨⟨Z287,Z4959,(R Z7822 u99 99),Z287⟩,⟨Z1358,(R Z5394 u90 90),Z1358,Z1358⟩,⟨(R u126 Z2377 126),Z5838,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3663,Z6672,Z3663,Z3663⟩⟩,⟨⟨Z509,(R Z5090 u84 84),Z509,Z509⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5505 u117 117),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u52 Z2675 52),(R Z6082 u104 104),(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z4072,Z6859,Z4072,Z4072⟩⟩,⟨⟨(R Z703 u94 94),(R Z5176 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u52 Z1838 52),(R Z5584 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2964 121),Z6242,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4322,(R (R Z7153 u99 99) u104 104),Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4700,(R (R (R Z7594 u28 28) u47 47) u111 111),(R u1 Z37 1)⟩,⟨Z1077,(R (R Z5337 u90 90) u93 93),Z1077,Z1077⟩,⟨Z2188,Z5712,Z2188,Z2188⟩,⟨Z3422,(R Z6494 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z322 71),Z4979,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1390,(R Z5411 u90 90),Z1390,Z1390⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z5956,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3722,(R Z6741 u99 99),Z3722,Z3722⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5112 u84 84) u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1739,(R Z5523 u93 93),Z1739,Z1739⟩,⟨Z2826,Z6122,Z2826,Z2826⟩,⟨(R (R Z4134 u84 84) u93 93),Z6892,(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩,⟨⟨(R Z783 u12 12),(R Z5196 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1921 u117 117),Z5605,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z3046 121),Z6292,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4384 u93 93),(R Z7233 u104 104),(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4908 u84 84),(R (R Z7713 u99 99) u104 104),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R Z5353 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z5760,Z2245,Z2245⟩,⟨Z3495,(R Z6546 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z344 7),Z5048,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5427 u93 93) u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u52 Z2576 52),Z5998,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3806,Z6794,Z3806,Z3806⟩⟩,⟨⟨Z603,(R Z5130 u84 84),Z603,Z603⟩,⟨Z1762,(R (R Z5547 u93 93) u117 117),Z1762,Z1762⟩,⟨(R Z2876 u87 87),(R (R Z6158 u47 47) u111 111),(R Z2876 u87 87),(R Z2876 u87 87)⟩,⟨(R Z4188 u84 84),(R (R Z6936 u28 28) u80 80),(R Z4188 u84 84),(R Z4188 u84 84)⟩⟩,⟨⟨Z864,(R Z5223 u93 93),Z864,Z864⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5628 u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6328 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,⟨Z4422,(R Z7283 u104 104),Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4936,(R (R (R (R Z7751 u28 28) u47 47) u99 99) u111 111),(R u76 Z185 76)⟩,⟨Z1223,(R Z5375 u90 90),Z1223,Z1223⟩,⟨Z2282,Z5797,Z2282,Z2282⟩,⟨Z3569,(R Z6610 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1586,Z5461,Z1586,Z1586⟩,⟨Z2652,Z6040,Z2652,Z2652⟩,⟨Z3866,(R Z6822 u99 99),Z3866,Z3866⟩⟩,⟨⟨Z647,(R Z5151 u84 84),Z647,Z647⟩,⟨Z1822,(R (R Z5568 u93 93) u117 117),Z1822,Z1822⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6198,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4274 u90 90),(R Z7048 u104 104),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩,⟨⟨Z928,Z5253,Z928,Z928⟩,⟨Z2053,Z5656,Z2053,Z2053⟩,⟨Z3319,(R Z6374 u99 99),Z3319,Z3319⟩,⟨Z4508,Z7384,Z4508,Z4508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4562,(R (R (R Z7420 u47 47) u80 80) u111 111),(R u1 Z5 1)⟩,⟨Z942,Z5291,Z942,Z942⟩,⟨(R u57 Z2089 57),Z5666,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3324,(R (R Z6392 u47 47) u111 111),Z3324,Z3324⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4942 u90 90),(R Z7778 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5380 u90 90),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u76 Z2287 76),Z5810,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3609,(R (R Z6636 u99 99) u104 104),Z3609,Z3609⟩⟩,⟨⟨Z460,(R (R Z5079 u84 84) u90 90),Z460,Z460⟩,⟨(R (R Z1603 u87 87) u93 93),Z5478,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6052,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3882,(R Z6842 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z653,(R Z5158 u84 84),Z653,Z653⟩,⟨Z1827,(R (R Z5573 u93 93) u117 117),Z1827,Z1827⟩,⟨(R u121 Z2953 121),Z6212,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4286 u90 90),Z7059,(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4644,Z7501,(R u65 Z26 65)⟩,⟨(R u52 Z986 52),(R Z5326 u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5696,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3376,(R Z6454 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z295,(R Z4968 u93 93),(R (R Z7841 u47 47) u111 111),Z295⟩,⟨Z1372,(R (R Z5399 u90 90) u117 117),Z1372,Z1372⟩,⟨(R u126 Z2388 126),Z5854,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3691,(R Z6688 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z518 u12 12),(R Z5101 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5512 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2680 52),(R (R Z6092 u47 47) u111 111),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z4100,(R (R (R Z6866 u47 47) u99 99) u111 111),Z4100,Z4100⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5183 u84 84) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5590,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u57 Z3019 57),(R Z6254 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4352,(R Z7173 u80 80),Z4352,Z4352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4712 u117 117),(R (R Z7613 u99 99) u104 104),(R u1 Z42 1)⟩,⟨Z1105,(R Z5342 u90 90),Z1105,Z1105⟩,⟨(R Z2210 u47 47),Z5738,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3430,Z6510,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z331 71),Z4997,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1427,(R Z5416 u90 90),Z1427,Z1427⟩,⟨(R u57 Z2509 57),(R Z5972 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3739,(R (R Z6761 u47 47) u111 111),Z3739,Z3739⟩⟩,⟨⟨(R u76 Z586 76),(R Z5119 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1749,(R (R Z5528 u93 93) u117 117),Z1749,Z1749⟩,⟨Z2833,Z6134,Z2833,Z2833⟩,⟨(R Z4154 u84 84),Z6918,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨(R u1 Z827 1),(R Z5202 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1928,(R Z5613 u117 117),Z1928,Z1928⟩,⟨(R u121 Z3057 121),(R Z6302 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4396 u93 93),(R (R Z7252 u28 28) u104 104),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4916 u84 84),(R (R Z7727 u47 47) u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5359 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,Z5769,Z2254,Z2254⟩,⟨Z3505,(R Z6556 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z387,(R Z5061 u84 84),Z387,Z387⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5434,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2611 u118 118),(R Z6010 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3835,(R (R Z6803 u47 47) u111 111),Z3835,Z3835⟩⟩,⟨⟨Z615,(R Z5135 u84 84),Z615,Z615⟩,⟨Z1773,(R (R Z5555 u93 93) u117 117),Z1773,Z1773⟩,⟨(R u52 Z2897 52),(R Z6176 u80 80),(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨Z4232,(R Z6992 u28 28),Z4232,Z4232⟩⟩,⟨⟨Z885,(R Z5229 u93 93),Z885,Z885⟩,⟨(R u7 Z1990 7),Z5635,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R (R Z6340 u47 47) u80 80) u111 111),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩,⟨Z4464,(R (R Z7297 u28 28) u80 80),Z4464,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4584,(R Z7457 u80 80),(R u1 Z14 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z5302,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u121 Z2115 121),Z5673,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3337,(R Z6410 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4946 u90 90),Z7783,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5385 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5820,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3620,(R (R (R Z6644 u47 47) u99 99) u111 111),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5083 u84 84) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u30 Z1608 30),Z5482,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u52 Z2668 52),(R Z6062 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨(R Z3911 u90 90),(R Z6849 u99 99),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩,⟨⟨Z663,(R Z5166 u84 84),Z663,Z663⟩,⟨Z1831,(R (R Z5577 u93 93) u117 117),Z1831,Z1831⟩,⟨(R u121 Z2957 121),(R (R Z6222 u47 47) u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4300 u90 90) u117 117),(R Z7069 u80 80),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4666,(R (R (R Z7528 u28 28) u47 47) u111 111),(R u65 Z30 65)⟩,⟨Z1046,(R (R Z5330 u90 90) u93 93),Z1046,Z1046⟩,⟨Z2173,Z5701,Z2173,Z2173⟩,⟨Z3385,(R Z6468 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z306 7),(R Z4972 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1378,(R Z5403 u90 90),Z1378,Z1378⟩,⟨(R u126 Z2394 126),(R Z5864 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3710,Z6713,Z3710,Z3710⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5105 u84 84) u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1704 65),(R Z5516 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2684 52),Z6108,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z4118,(R Z6874 u104 104),Z4118,Z4118⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5187 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1876,(R Z5594 u117 117),Z1876,Z1876⟩,⟨(R u57 Z3029 57),Z6262,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4364,(R (R Z7185 u47 47) u111 111),Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4728,(R (R Z7631 u47 47) u111 111),(R u65 Z64 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5346 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2238 u111 111),Z5752,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3447,Z6518,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z337 7),Z5022,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1450 30),(R Z5420 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u121 Z2535 121),Z5982,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3760,(R (R Z6776 u47 47) u111 111),Z3760,Z3760⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5123 u84 84) u117 117),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1754,(R Z5534 u93 93),Z1754,Z1754⟩,⟨Z2842,(R Z6142 u99 99),Z2842,Z2842⟩,⟨(R Z4170 u84 84),Z6923,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5206 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5617,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3069,(R (R Z6310 u28 28) u80 80),Z3069,Z3069⟩,⟨(R (R Z4406 u93 93) u117 117),(R Z7260 u104 104),(R (R Z4406 u93 93) u117 117),(R (R Z4406 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R Z4923 u93 93),(R (R Z7736 u28 28) u104 104),Z141⟩,⟨Z1195,(R Z5363 u90 90),Z1195,Z1195⟩,⟨(R u76 Z2272 76),Z5774,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3522,(R Z6576 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z415 65),(R Z5067 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,Z5438,Z1560,Z1560⟩,⟨(R u52 Z2618 52),(R (R Z6018 u47 47) u111 111),(R u52 Z2618 52),(R u52 Z2618 52)⟩,⟨Z3854,Z6809,Z3854,Z3854⟩⟩,⟨⟨Z623,(R Z5141 u84 84),Z623,Z623⟩,⟨Z1789,(R Z5560 u93 93),Z1789,Z1789⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6184,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R Z4256 u90 90),(R (R Z7017 u99 99) u104 104),(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5234 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z2024 u99 99) u104 104) u111 111),Z5642,(R (R (R Z2024 u99 99) u104 104) u111 111),(R (R (R Z2024 u99 99) u104 104) u111 111)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6358,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨Z4482,Z7320,Z4482,Z4482⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4598,(R (R (R (R Z7471 u47 47) u80 80) u99 99) u111 111),(R u1 Z18 1)⟩,⟨Z971,(R Z5315 u90 90),Z971,Z971⟩,⟨(R u121 Z2123 121),Z5681,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3352,(R Z6424 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z269,(R Z4950 u90 90),(R (R Z7798 u99 99) u104 104),Z269⟩,⟨(R u30 Z1305 30),(R Z5389 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2345 u111 111),Z5831,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3647,Z6658,Z3647,Z3647⟩⟩,⟨⟨Z484,(R (R Z5087 u84 84) u90 90),Z484,Z484⟩,⟨(R (R Z1654 u94 94) u128 128),Z5493,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u52 Z2672 52),Z6072,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨(R Z4060 u90 90),Z6855,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5172 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u52 Z1835 52),(R (R Z5581 u93 93) u117 117),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u121 Z2961 121),(R Z6236 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4310 u90 90),(R (R Z7075 u80 80) u99 99),(R Z4310 u90 90),(R Z4310 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4684,(R Z7583 u104 104),(R u65 Z34 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5334 u90 90) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2185,Z5705,Z2185,Z2185⟩,⟨Z3412,(R (R Z6482 u47 47) u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z318 71),(R Z4976 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1386,(R (R Z5408 u90 90) u117 117),Z1386,Z1386⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5871 u117 117),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3716,(R (R Z6728 u47 47) u111 111),Z3716,Z3716⟩⟩,⟨⟨Z535,(R (R Z5109 u84 84) u93 93),Z535,Z535⟩,⟨Z1724,(R Z5520 u93 93),Z1724,Z1724⟩,⟨(R (R Z2740 u54 54) u61 61),Z6116,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4128 u84 84) u90 90),Z6888,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨Z774,(R Z5193 u90 90),Z774,Z774⟩,⟨Z1897,Z5601,Z1897,Z1897⟩,⟨(R u57 Z3033 57),(R Z6276 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4374 u93 93),(R (R Z7224 u47 47) u111 111),(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4905 u84 84) u90 90),Z7674,(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z5350 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z5756,Z2242,Z2242⟩,⟨Z3472,(R Z6538 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z341 7),Z5042,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5424 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2548 121),(R Z5990 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3782,(R (R Z6788 u80 80) u104 104),Z3782,Z3782⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5127 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1759,(R Z5542 u93 93),Z1759,Z1759⟩,⟨Z2868,(R Z6150 u104 104),Z2868,Z2868⟩,⟨(R Z4182 u84 84),(R Z6932 u80 80),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨(R u65 Z854 65),Z5216,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5625,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6318 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,⟨(R Z4416 u93 93),(R (R (R Z7275 u47 47) u99 99) u111 111),(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4931,(R (R Z7741 u28 28) u99 99),(R Z165 u12 12)⟩,⟨Z1206,(R Z5370 u90 90),Z1206,Z1206⟩,⟨(R u76 Z2278 76),Z5793,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3548,Z6588,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z424 65),(R Z5071 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1578,Z5452,Z1578,Z1578⟩,⟨Z2625,Z6032,Z2625,Z2625⟩,⟨Z3861,(R (R Z6815 u47 47) u111 111),Z3861,Z3861⟩⟩,⟨⟨Z632,(R Z5146 u84 84),Z632,Z632⟩,⟨Z1819,(R Z5564 u93 93),Z1819,Z1819⟩,⟨(R u57 Z2945 57),Z6192,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4264 u90 90),Z7037,(R Z4264 u90 90),(R Z4264 u90 90)⟩⟩,⟨⟨Z917,Z5245,Z917,Z917⟩,⟨Z2042,(R Z5649 u117 117),Z2042,Z2042⟩,⟨(R (R Z3260 u111 111) u128 128),Z6366,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,⟨Z4496,(R (R Z7367 u47 47) u111 111),Z4496,Z4496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4618,Z7490,(R u65 Z22 65)⟩,⟨(R u52 Z977 52),(R Z5322 u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2131,Z5691,Z2131,Z2131⟩,⟨Z3359,(R (R Z6438 u47 47) u111 111),Z3359,Z3359⟩⟩,⟨⟨Z288,Z4960,(R (R Z7823 u99 99) u104 104),Z288⟩,⟨(R Z1363 u28 28),(R Z5395 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2380 126),Z5841,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3672,(R Z6674 u104 104),Z3672,Z3672⟩⟩,⟨⟨Z512,(R Z5091 u84 84),Z512,Z512⟩,⟨Z1659,Z5508,Z1659,Z1659⟩,⟨(R u52 Z2676 52),(R Z6084 u104 104),(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z4076,(R (R Z6860 u47 47) u111 111),Z4076,Z4076⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5178 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1859,(R Z5585 u93 93),Z1859,Z1859⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6244,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4330,(R (R (R Z7155 u47 47) u99 99) u111 111),Z4330,Z4330⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4702,(R Z7598 u99 99),(R u1 Z38 1)⟩,⟨Z1079,(R (R Z5338 u90 90) u93 93),Z1079,Z1079⟩,⟨Z2189,Z5715,Z2189,Z2189⟩,⟨Z3424,Z6500,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z324 71),Z4981,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1391,(R (R Z5412 u90 90) u117 117),Z1391,Z1391⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),Z5958,(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3733,(R Z6743 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5113 u84 84) u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1740,(R Z5524 u93 93),Z1740,Z1740⟩,⟨Z2827,Z6124,Z2827,Z2827⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z6894 u99 99),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨Z811,(R Z5198 u90 90),Z811,Z811⟩,⟨(R Z1922 u117 117),Z5607,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3047 121),(R Z6294 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4386 u93 93),(R Z7243 u104 104),(R Z4386 u93 93),(R Z4386 u93 93)⟩⟩⟩,⟨⟨⟨Z88,(R Z4909 u84 84),(R Z7714 u99 99),Z88⟩,⟨(R u7 Z1141 7),(R Z5355 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2247,Z5762,Z2247,Z2247⟩,⟨Z3498,(R Z6548 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z361 71),Z5049,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5429 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6000,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3823,Z6795,Z3823,Z3823⟩⟩,⟨⟨Z605,(R Z5131 u84 84),Z605,Z605⟩,⟨Z1763,(R Z5548 u93 93),Z1763,Z1763⟩,⟨(R (R Z2877 u87 87) u117 117),(R (R Z6160 u47 47) u111 111),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨(R Z4190 u90 90),(R Z6937 u80 80),(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩,⟨⟨Z875,(R Z5225 u93 93),Z875,Z875⟩,⟨Z1977,Z5629,Z1977,Z1977⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6330 u80 80) u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨Z4434,(R (R Z7287 u47 47) u111 111),Z4434,Z4434⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4937 u90 90),(R (R (R (R Z7760 u28 28) u47 47) u104 104) u111 111),(R Z190 u84 84)⟩,⟨Z1224,(R Z5376 u90 90),Z1224,Z1224⟩,⟨(R u76 Z2283 76),Z5799,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3570,Z6614,Z3570,Z3570⟩⟩,⟨⟨Z436,(R (R Z5075 u84 84) u90 90),Z436,Z436⟩,⟨Z1589,Z5463,Z1589,Z1589⟩,⟨Z2657,(R Z6042 u80 80),Z2657,Z2657⟩,⟨Z3868,(R (R Z6826 u47 47) u111 111),Z3868,Z3868⟩⟩,⟨⟨(R Z649 u93 93),(R Z5152 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1823,(R Z5569 u93 93),Z1823,Z1823⟩,⟨(R u121 Z2949 121),Z6200,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4276 u90 90),Z7054,(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩,⟨⟨Z935,Z5256,Z935,Z935⟩,⟨Z2055,Z5658,Z2055,Z2055⟩,⟨Z3320,Z6380,Z3320,Z3320⟩,⟨Z4510,(R Z7388 u104 104),Z4510,Z4510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4566,(R Z7430 u80 80),(R u1 Z6 1)⟩,⟨Z943,Z5298,Z943,Z943⟩,⟨(R u57 Z2095 57),Z5667,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z6400,Z3326,Z3326⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4943 u90 90),(R (R (R Z7779 u47 47) u99 99) u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R Z5381 u90 90),Z1235,Z1235⟩,⟨(R u76 Z2288 76),Z5814,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3610,(R Z6638 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5080 u84 84) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1604 u87 87),Z5479,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6056,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3883,(R (R Z6843 u28 28) u104 104),Z3883,Z3883⟩⟩,⟨⟨Z654,(R Z5160 u84 84),Z654,Z654⟩,⟨(R u52 Z1828 52),(R Z5574 u93 93),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2954 121),(R Z6214 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4288 u90 90),(R Z7061 u99 99),(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4646,(R Z7517 u104 104),(R u65 Z27 65)⟩,⟨(R u52 Z989 52),(R (R Z5327 u90 90) u93 93),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5698 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3380,(R Z6456 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z296,(R Z4969 u93 93),(R (R (R Z7847 u47 47) u104 104) u111 111),Z296⟩,⟨Z1373,(R Z5400 u90 90),Z1373,Z1373⟩,⟨(R u126 Z2390 126),Z5855,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3696,(R (R Z6690 u47 47) u111 111),Z3696,Z3696⟩⟩,⟨⟨Z519,(R (R Z5102 u84 84) u93 93),Z519,Z519⟩,⟨(R u65 Z1694 65),(R Z5513 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2681 52),Z6100,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z4104,(R Z6868 u99 99),Z4104,Z4104⟩⟩,⟨⟨(R u7 Z716 7),(R Z5184 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5591,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u57 Z3020 57),(R Z6256 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4356 u117 117),(R Z7181 u99 99),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4716 u117 117),(R (R (R Z7615 u47 47) u99 99) u111 111),(R u1 Z44 1)⟩,⟨Z1108,(R Z5343 u90 90),Z1108,Z1108⟩,⟨(R Z2212 u47 47),Z5741,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3441,Z6512,Z3441,Z3441⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5000,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u76 Z1430 76),(R Z5417 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2512 57),Z5974,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3756,(R Z6764 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z587 76),(R Z5120 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1750,(R Z5529 u93 93),Z1750,Z1750⟩,⟨Z2836,Z6136,Z2836,Z2836⟩,⟨(R Z4162 u84 84),Z6919,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5203 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,Z5614,Z1931,Z1931⟩,⟨(R u121 Z3058 121),(R Z6304 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4400 u93 93),(R (R (R Z7254 u28 28) u47 47) u111 111),(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4918 u84 84),(R Z7733 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5360 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,Z5771,Z2256,Z2256⟩,⟨Z3517,(R (R (R Z6558 u28 28) u47 47) u111 111),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z389 1),(R Z5063 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,Z5435,Z1553,Z1553⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6012 u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3837,Z6806,Z3837,Z3837⟩⟩,⟨⟨Z618,(R Z5136 u84 84),Z618,Z618⟩,⟨Z1779,(R Z5556 u93 93),Z1779,Z1779⟩,⟨(R (R Z2902 u54 54) u64 64),Z6178,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4244,(R Z6993 u28 28),Z4244,Z4244⟩⟩,⟨⟨Z887,(R Z5230 u93 93),Z887,Z887⟩,⟨(R u7 Z1993 7),Z5636,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3211,(R Z6348 u80 80),Z3211,Z3211⟩,⟨Z4466,(R Z7298 u80 80),Z4466,Z4466⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4586,(R (R (R Z7458 u47 47) u80 80) u111 111),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),Z5305,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2117 121),Z5675,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,(R Z6412 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4947 u90 90),(R Z7787 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5386 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5823,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3642,(R Z6652 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1614,Z5487,Z1614,Z1614⟩,⟨(R u52 Z2669 52),(R Z6064 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3967,Z6850,Z3967,Z3967⟩⟩,⟨⟨(R u30 Z664 30),(R Z5167 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u52 Z1832 52),(R Z5578 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u121 Z2958 121),(R (R Z6224 u47 47) u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4304 u90 90),(R Z7070 u80 80),(R Z4304 u90 90),(R Z4304 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4668,(R (R Z7547 u99 99) u104 104),(R u65 Z31 65)⟩,⟨Z1047,(R (R Z5331 u90 90) u93 93),Z1047,Z1047⟩,⟨Z2177,(R Z5702 u117 117),Z2177,Z2177⟩,⟨Z3386,Z6472,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z314 7),(R Z4973 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1379,(R Z5405 u90 90),Z1379,Z1379⟩,⟨Z2396,Z5866,Z2396,Z2396⟩,⟨Z3712,Z6715,Z3712,Z3712⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5106 u84 84) u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1706 u99 99),(R (R Z5517 u93 93) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u52 Z2685 52),(R Z6110 u80 80),(R u52 Z2685 52),(R u52 Z2685 52)⟩,⟨(R Z4123 u84 84),(R (R Z6878 u47 47) u111 111),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5189 u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,Z5595,Z1879,Z1879⟩,⟨(R u57 Z3030 57),Z6264,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4366,(R Z7190 u80 80),Z4366,Z4366⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4730,(R Z7643 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5347 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2239 u99 99),Z5753,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3469,(R (R Z6524 u47 47) u111 111),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z338 7),Z5027,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 Z1455 30),(R Z5421 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u121 Z2541 121),Z5984,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3762,(R Z6779 u80 80),Z3762,Z3762⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5124 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1755,(R Z5539 u93 93),Z1755,Z1755⟩,⟨Z2856,(R Z6144 u99 99),Z2856,Z2856⟩,⟨(R Z4172 u84 84),(R Z6925 u99 99),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5207 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1955,Z5618,Z1955,Z1955⟩,⟨Z3071,(R (R Z6312 u28 28) u80 80),Z3071,Z3071⟩,⟨(R (R Z4408 u93 93) u117 117),Z7261,(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4924,(R Z7737 u28 28),(R Z162 u12 12)⟩,⟨Z1197,(R Z5365 u90 90),Z1197,Z1197⟩,⟨(R u76 Z2275 76),Z5777,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3545,Z6580,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z418 65),(R Z5068 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1566,(R Z5439 u117 117),Z1566,Z1566⟩,⟨(R u52 Z2619 52),(R (R Z6020 u47 47) u111 111),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3858,(R Z6811 u99 99),Z3858,Z3858⟩⟩,⟨⟨Z625,(R Z5142 u84 84),Z625,Z625⟩,⟨Z1790,(R Z5561 u93 93),Z1790,Z1790⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z6186,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,⟨(R (R Z4258 u90 90) u93 93),(R Z7022 u104 104),(R (R Z4258 u90 90) u93 93),(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5236,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2035,Z5644,Z2035,Z2035⟩,⟨Z3255,Z6360,Z3255,Z3255⟩,⟨Z4486,(R (R Z7329 u47 47) u111 111),Z4486,Z4486⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4602,(R (R Z7474 u80 80) u104 104),(R u65 Z19 65)⟩,⟨Z973,(R Z5317 u90 90),Z973,Z973⟩,⟨(R u121 Z2125 121),Z5682,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3353,Z6428,Z3353,Z3353⟩⟩,⟨⟨Z270,(R Z4951 u90 90),(R Z7799 u99 99),Z270⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5391 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2346,(R Z5832 u117 117),Z2346,Z2346⟩,⟨Z3649,Z6660,Z3649,Z3649⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5088 u84 84) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5498,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u52 Z2673 52),(R Z6074 u99 99),(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨(R Z4066 u93 93),(R Z6856 u99 99),(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5173 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1836,(R (R Z5582 u93 93) u117 117),Z1836,Z1836⟩,⟨(R u121 Z2962 121),Z6238,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4314 u93 93),(R Z7078 u80 80),(R Z4314 u93 93),(R Z4314 u93 93)⟩⟩⟩,⟨⟨⟨Z35,Z4688,(R Z7588 u28 28),Z35⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5335 u90 90) u93 93),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2186,Z5706,Z2186,Z2186⟩,⟨Z3413,(R (R Z6484 u47 47) u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z319 71),(R Z4977 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1388,(R Z5409 u90 90),Z1388,Z1388⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5872,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3718,Z6732,Z3718,Z3718⟩⟩,⟨⟨Z545,(R (R Z5110 u84 84) u93 93),Z545,Z545⟩,⟨Z1726,(R Z5521 u93 93),Z1726,Z1726⟩,⟨(R (R Z2744 u54 54) u61 61),Z6118,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4130 u84 84),Z6889,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5194 u90 90) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1919,Z5602,Z1919,Z1919⟩,⟨(R u57 Z3034 57),Z6278,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4376 u93 93),(R Z7231 u99 99),(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4906 u84 84),(R Z7678 u104 104),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R Z5351 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,Z5758,Z2243,Z2243⟩,⟨Z3475,(R Z6540 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z342 7),Z5045,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5425 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2556 u117 117),(R Z5992 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3803,(R (R (R Z6790 u47 47) u80 80) u111 111),Z3803,Z3803⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5128 u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1760,(R Z5544 u93 93),Z1760,Z1760⟩,⟨(R (R Z2873 u87 87) u117 117),(R Z6152 u104 104),(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,⟨(R Z4184 u84 84),(R Z6933 u80 80),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨(R u65 Z856 65),Z5217,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5626,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6324 u80 80) u99 99),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,⟨(R Z4418 u93 93),(R Z7278 u104 104),(R Z4418 u93 93),(R Z4418 u93 93)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4932,(R (R Z7743 u28 28) u104 104),(R Z166 u12 12)⟩,⟨Z1207,(R Z5371 u90 90),Z1207,Z1207⟩,⟨Z2279,Z5795,Z2279,Z2279⟩,⟨Z3550,(R (R Z6592 u47 47) u111 111),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z428 65),(R Z5072 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1579,Z5453,Z1579,Z1579⟩,⟨Z2629,Z6034,Z2629,Z2629⟩,⟨Z3863,Z6817,Z3863,Z3863⟩⟩,⟨⟨Z638,(R Z5148 u84 84),Z638,Z638⟩,⟨Z1820,(R Z5565 u93 93),Z1820,Z1820⟩,⟨(R u57 Z2946 57),(R Z6194 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4266 u90 90),(R Z7046 u99 99),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩,⟨⟨Z922,Z5246,Z922,Z922⟩,⟨Z2044,Z5651,Z2044,Z2044⟩,⟨Z3317,Z6368,Z3317,Z3317⟩,⟨Z4504,(R (R Z7378 u99 99) u104 104),Z4504,Z4504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4630,(R Z7491 u28 28),(R u65 Z23 65)⟩,⟨(R u52 Z980 52),(R (R Z5323 u90 90) u117 117),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2136,Z5693,Z2136,Z2136⟩,⟨Z3372,(R (R Z6440 u47 47) u111 111),Z3372,Z3372⟩⟩,⟨⟨Z290,Z4964,(R (R (R Z7827 u47 47) u99 99) u111 111),Z290⟩,⟨(R Z1364 u28 28),(R Z5396 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2382 126),Z5844,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3675,(R Z6676 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R Z514 u12 12),(R Z5092 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5509 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2677 52),Z6086,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z4082,(R Z6863 u99 99),Z4082,Z4082⟩⟩,⟨⟨Z705,(R Z5180 u84 84),Z705,Z705⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z5586 u93 93),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6246,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4334,(R Z7158 u104 104),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4704,(R (R Z7602 u47 47) u111 111),(R u1 Z39 1)⟩,⟨Z1082,(R (R Z5339 u90 90) u93 93),Z1082,Z1082⟩,⟨Z2198,Z5723,Z2198,Z2198⟩,⟨Z3425,Z6502,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z326 71),Z4986,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1392,(R (R Z5413 u90 90) u117 117),Z1392,Z1392⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),Z5960,(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3735,(R Z6757 u99 99),Z3735,Z3735⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5114 u84 84) u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1741,(R Z5525 u93 93),Z1741,Z1741⟩,⟨Z2828,Z6126,Z2828,Z2828⟩,⟨(R Z4140 u84 84),Z6897,(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5199 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u117 117),Z5608,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3048 121),(R Z6296 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4388 u93 93),Z7244,(R Z4388 u93 93),(R Z4388 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4910 u84 84),(R Z7718 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5356 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2248,Z5763,Z2248,Z2248⟩,⟨Z3500,(R (R Z6550 u28 28) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5057 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5431,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2596,(R Z6002 u99 99),Z2596,Z2596⟩,⟨Z3829,(R Z6796 u28 28),Z3829,Z3829⟩⟩,⟨⟨Z606,(R Z5132 u84 84),Z606,Z606⟩,⟨Z1764,(R Z5549 u93 93),Z1764,Z1764⟩,⟨Z2878,Z6168,Z2878,Z2878⟩,⟨(R Z4192 u90 90),(R (R Z6939 u80 80) u99 99),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩,⟨⟨Z877,(R Z5226 u93 93),Z877,Z877⟩,⟨(R u7 Z1981 7),Z5631,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6332 u80 80) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4442,(R Z7293 u80 80),Z4442,Z4442⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4938 u90 90) u93 93),(R (R (R Z7763 u28 28) u47 47) u111 111),Z194⟩,⟨Z1228,(R Z5377 u90 90),Z1228,Z1228⟩,⟨(R u76 Z2284 76),Z5800,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3572,(R (R Z6620 u47 47) u111 111),Z3572,Z3572⟩⟩,⟨⟨Z440,(R (R Z5076 u84 84) u90 90),Z440,Z440⟩,⟨Z1598,Z5467,Z1598,Z1598⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6044 u80 80),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3875,(R Z6839 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R Z650 u93 93),(R Z5155 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u52 Z1824 52),(R Z5570 u93 93),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2950 121),Z6202,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4278 u90 90),Z7055,(R Z4278 u90 90),(R Z4278 u90 90)⟩⟩,⟨⟨Z938,Z5268,Z938,Z938⟩,⟨Z2056,Z5661,Z2056,Z2056⟩,⟨Z3321,(R Z6382 u104 104),Z3321,Z3321⟩,⟨Z4524,(R (R Z7392 u47 47) u111 111),Z4524,Z4524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27483 ok27483)
