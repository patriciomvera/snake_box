import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s32732 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 112159514787898) (lf 972886383511928902) (lf 548869)) (node (lf 95668988559498) (lf 8412634137495366893632) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465227) (lf 1130512369530224682) (lf 5436465227) (lf 5436465227)) (node (lf 131957436235982) (lf 7969687075554907602964) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112711552868493) (lf 1138794) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 8486529206778466173004) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907527) (lf 81365337014280) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056413) (lf 855780690384781334) (lf 2056413) (lf 2056413))) (node (node (lf 2214780949) (lf 100067101294636) (lf 2214780949) (lf 2214780949)) (node (lf 106115691389089) (lf 137999447662624) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241820749) (lf 909818389160312840) (lf 6241820749) (lf 6241820749)) (node (lf 3440955) (lf 855785095008075808) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 8486457137089800208438) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 138000520839190) (lf 127007486173379) (lf 127007486173379)) (node (lf 13134604253569890156580) (lf 7453151215494289850380) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3482023) (lf 792724799251415078) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 981894679258415176) (lf 8191246185913173721150) (lf 1335431)) (node (lf 3288719403) (lf 7896125307828606435400) (lf 3288719403) (lf 3288719403)) (node (lf 1071978770998051014) (lf 138001461477438) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248952497) (lf 792714903646765076) (lf 17248952497) (lf 17248952497))) (node (node (lf 1695889) (lf 7896026204447548293148) (lf 1695889) (lf 1695889)) (node (lf 105015777091763) (lf 123159530176596) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568553951430) (lf 87963077885960) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 909834881834975254) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 109962706092076) (lf 50031738724379) (lf 50031738724379)) (node (lf 6644359235) (lf 138001460477960) (lf 6644359235) (lf 6644359235)) (node (lf 53332690034767) (lf 96762392346632) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162439) (lf 7453376406470775062560) (lf 3162439) (lf 3162439))) (node (node (lf 1008911880453079184) (lf 131953610063926) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120437257) (lf 138001058578458) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 7010456379322219577356) (lf 16577781959) (lf 16577781959)) (node (lf 100064618266635) (lf 7969876236634862157862) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 4630618117) (lf 981901276328181844) (lf 8191327254005001420868) (lf 4630618117)) (node (lf 16040452267) (lf 963880278534307912) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 138001863278660) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 7969903248337021779988) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 7527172387765978988572) (lf 2214731785) (lf 2214731785)) (node (lf 34638576115739) (lf 125358687682646) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272279) (lf 792718200033984520) (lf 15101272279) (lf 15101272279)) (node (lf 3211543) (lf 828750302701420570) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736280084) (lf 1035922479409578028) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55531042021381) (lf 137998104821772) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690018337) (lf 999903577189629960) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424597) (lf 101166478606372) (lf 3424597) (lf 3424597))) (node (node (lf 6778363941) (lf 1008922871206674490) (lf 6778363941) (lf 6778363941)) (node (lf 99740291179273090748661770) (lf 1130514567882424352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084363) (lf 765688907835981836) (lf 61030211084363) (lf 61030211084363)) (node (lf 900814492802809900) (lf 8781505956480817807402) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 106507) (lf 14362001419) (lf 106507) (lf 106507)) (node (lf 132503030849709) (lf 8265096220299510841420) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112149942421) (lf 1130534363252768862) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248755897) (lf 93461307228182) (lf 17248755897) (lf 17248755897))) (node (node (lf 14161240211) (lf 8855392004271011168284) (lf 14161240211) (lf 14161240211)) (node (lf 11732417495893935505438) (lf 1035951066711900256) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066955) (lf 93461307228168) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 7453340374375221149722) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 7527172402059630149686) (lf 2214846487) (lf 2214846487)) (node (lf 7822338331541218279556) (lf 1130494775867523092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564941984) (lf 118753162035208) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391845) (lf 909831583300042788) (lf 3391845) (lf 3391845))) (node (node (lf 3288653833) (lf 123152416636986) (lf 3288653833) (lf 3288653833)) (node (lf 51132458688525) (lf 138004682096676) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693613) (lf 8781559983183671934988) (lf 7315693613) (lf 7315693613)) (node (lf 900819990092513334) (lf 7969885249331675054128) (lf 900819990092513334) (lf 900819990092513334))))) (node (node (node (node (lf 548875) (lf 1105978) (lf 999910180299456586) (lf 548875)) (node (lf 24741897609229) (lf 8855401031261475225664) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1130525563669954602) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317645164718) (lf 7453205263087864905748) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552966797) (lf 774704901707366428) (lf 112711552966797) (lf 112711552966797)) (node (lf 1458324) (lf 126457528238156) (lf 1458324) (lf 1458324)) (node (lf 103367511432038939215151174) (lf 747678904554258440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754267504860) (lf 107764488110102) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 5972959255) (lf 1026915279751823404) (lf 5972959255) (lf 5972959255)) (node (lf 141300197695665) (lf 138001460928574) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832853205) (lf 792726996127137800) (lf 14832853205) (lf 14832853205)) (node (lf 3211583) (lf 101165807829024) (lf 3211583) (lf 3211583))) (node (node (lf 6510092321) (lf 117659958689846) (lf 6510092321) (lf 6510092321)) (node (lf 8486430125394151096454) (lf 138001997414422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129757741859012) (lf 8781316788803793485836) (lf 129757741859012) (lf 129757741859012)) (node (lf 3252619) (lf 891813892429758502) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 1035937874518523976) (lf 972881979022901310) (lf 1597579)) (node (lf 3154468903) (lf 8486421118188385828936) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 16845832272) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 909828289731313684) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 864776894657544220) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925158) (lf 125358553464916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401685) (lf 96760244649992) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 108857020432406) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897477251082) (lf 8855355984270085161004) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 7852392456) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195735) (lf 107764488110088) (lf 123710025195735) (lf 123710025195735)) (node (lf 3342663) (lf 909815091028377632) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 12885426234) (lf 2885984291) (lf 2885984291)) (node (lf 12101460469257547055112) (lf 1130514567479771162) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131407143297191) (lf 6272613637970259607564) (lf 131407143297191) (lf 131407143297191)) (node (lf 85771235573788) (lf 8191264187117543702566) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 13221666949) (lf 116557561544788) (lf 8191264204709729747014) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 8486484168583169130568) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 1130514570432561222) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 747682203089190934) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 8265042150715703230492) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665754) (lf 131955757547606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 87963346403336) (lf 14564368585) (lf 14564368585)) (node (lf 3326231) (lf 7969714100451206758426) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 11543593004) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 1130500272888872972) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738600517664) (lf 107757508788232) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359063) (lf 1071950177184858148) (lf 3359063) (lf 3359063))) (node (node (lf 3691372583) (lf 1080980466318344250) (lf 3691372583) (lf 3691372583)) (node (lf 120410416455883) (lf 1130525562998865952) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 882806691430170636) (lf 61030076604459) (lf 61030076604459)) (node (lf 963864887586111532) (lf 891813893100847152) (lf 963864887586111532) (lf 963864887586111532)))) (node (node (node (lf 1155211) (lf 1080983766665396314) (lf 1155211) (lf 1155211)) (node (lf 132503030833297) (lf 8855392030659290234956) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330671253) (lf 720652908340805640) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007723) (lf 118753161674774) (lf 1007723) (lf 1007723))) (node (node (lf 10537312403) (lf 119857237147676) (lf 10537312403) (lf 10537312403)) (node (lf 105565935550638) (lf 15033253984) (lf 105565935550638) (lf 105565935550638)) (node (lf 9224371956933029675162) (lf 107756703219720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522857) (lf 792721498568949792) (lf 3522857) (lf 3522857))) (node (node (lf 4228112411) (lf 8855337975369133785142) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167501956) (lf 1130507970007253012) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181475939) (lf 1071975465952673800) (lf 7181475939) (lf 7181475939)) (node (lf 3539301) (lf 108857020432420) (lf 3539301) (lf 3539301))) (node (node (lf 162730942431240) (lf 126450951569466) (lf 162730942431240) (lf 162730942431240)) (node (lf 130305886871749) (lf 1130507971215212582) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177901) (lf 81366276554772) (lf 16175177901) (lf 16175177901)) (node (lf 954863185889493046) (lf 891817192172601406) (lf 954863185889493046) (lf 954863185889493046))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035933476472012864) (lf 999917876880851032) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 8486511185782886891584) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 1130511270421233712) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 792714901499183124) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046286980976582794) (lf 8412490002516081475612) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307680279) (lf 8265105231896812109908) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415303) (lf 882786895388639240) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248952545) (lf 118759604551702) (lf 17248952545) (lf 17248952545))) (node (node (lf 5972860937) (lf 7822284272944942678060) (lf 5972860937) (lf 5972860937)) (node (lf 1153027620231119008) (lf 16844505096) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101305037) (lf 93463857414152) (lf 15101305037) (lf 15101305037)) (node (lf 3375425) (lf 7453340377673756033056) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454623) (lf 8855446061760190873654) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 138003608223766) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 792710503452557324) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375485) (lf 999900283486847014) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7158066364012550996100) (lf 954875280517398604) (lf 891820483728162884) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 7896161336625625464904) (lf 7449468967) (lf 7449468967)) (node (lf 101553901283135817486237712) (lf 1130511271360757822) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 8191210134026410508308) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 85769020981276) (lf 1695903) (lf 1695903)) (node (lf 12953526455) (lf 1080980466318524500) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 108856348950536) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293453) (lf 972888576092618774) (lf 3293453) (lf 3293453))) (node (node (lf 981871590655615114) (lf 116559775957036) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161633475) (lf 138003608223752) (lf 14161633475) (lf 14161633475)) (node (lf 8265145767599913156766) (lf 118759604551688) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260747) (lf 999887084515360800) (lf 3260747) (lf 3260747))) (node (node (lf 3422904355) (lf 109958276907066) (lf 3422904355) (lf 3422904355)) (node (lf 14564270279) (lf 1130534358689366042) (lf 14564270279) (lf 14564270279)) (node (lf 1974503) (lf 101164465291276) (lf 1974503) (lf 1974503)) (node (lf 918820095219302428) (lf 828759099868315690) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 188423) (lf 1008923973335646294) (lf 8781650087062056714310) (lf 188423)) (node (lf 3288702993) (lf 8855464086054305038408) (lf 3288702993) (lf 3288702993)) (node (lf 8043744303020015894674) (lf 138002265931850) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 792721498568917014) (lf 2023639) (lf 2023639))) (node (node (lf 11879587985) (lf 7822338307344378200092) (lf 11879587985) (lf 11879587985)) (node (lf 4094124061) (lf 125358956118106) (lf 4094124061) (lf 4094124061)) (node (lf 52233044189211) (lf 855771894291628040) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277083) (lf 7231871359099246788634) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 981884780365168694) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377215173) (lf 1130512367516958732) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345490649) (lf 909835981346619400) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440987) (lf 909823886718533668) (lf 3440987) (lf 3440987))) (node (node (lf 127005338427555) (lf 14362001466) (lf 127005338427555) (lf 127005338427555)) (node (lf 927853687049044106) (lf 138000520839204) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194667) (lf 1071957875780075532) (lf 7584194667) (lf 7584194667)) (node (lf 1026915282369413164) (lf 999900284157935664) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1155085) (lf 1035951068658057312) (lf 1155085) (lf 1155085)) (node (lf 1080961229026328720) (lf 963882477557563468) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990909030104334484) (lf 792710503452475400) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007709) (lf 909818389160312854) (lf 1007709) (lf 1007709))) (node (node (lf 14295408773) (lf 1026906484061798428) (lf 14295408773) (lf 14295408773)) (node (lf 105015575691422) (lf 1080989262411546724) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810525) (lf 118753161674760) (lf 1810525) (lf 1810525)) (node (lf 3326251) (lf 6494001599448057430048) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 8265060179407863906358) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 137998642053140) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789603) (lf 666609713080860684) (lf 15369789603) (lf 15369789603)) (node (lf 3391851) (lf 1071975465952673828) (lf 3391851) (lf 3391851))) (node (node (lf 90067113590792198824411146) (lf 868410) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 137999850012710) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994217999302828) (lf 855765297221779476) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1026920779927552054) (lf 999903583229689918) (lf 1026920779927552054) (lf 1026920779927552054))))) (node (node (node (node (lf 1335429) (lf 954873081225707592) (lf 882809985938522174) (lf 1335429)) (node (lf 1062946280693907596) (lf 126456722931776) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 972874284790382640) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107185) (lf 7453232284685629177876) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187979) (lf 7084369465202851627036) (lf 1187979) (lf 1187979)) (node (lf 11437260579116744491030) (lf 8265123246295321624660) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999917878962176198) (lf 972858889278226440) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3195139) (lf 909831583300042774) (lf 3195139) (lf 3195139))) (node (node (lf 1261056276323008520) (lf 7527172396562072010796) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 4765294659) (lf 137999849668616) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 855780690384781320) (lf 14832738461) (lf 14832738461)) (node (lf 3506497) (lf 7305793446681575456800) (lf 3506497) (lf 3506497))) (node (node (lf 123708011454609) (lf 8855473083357955145782) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852103) (lf 1130494776270176282) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007367) (lf 76971182833676) (lf 15504007367) (lf 15504007367)) (node (lf 3473789) (lf 7969849215037097885734) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2483101701) (lf 112159515033676) (lf 7969903274725300846660) (lf 2483101701)) (node (lf 12819243183) (lf 954873079279550536) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1130522266477199422) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 7969876226739257507860) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 8043645193033766928412) (lf 1140957193) (lf 1140957193)) (node (lf 34638710399019) (lf 119861129461846) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709622509781) (lf 122052099096584) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244303) (lf 122052099571734) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 981879283881033772) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 1130484879725854732) (lf 46734412161093) (lf 46734412161093)) (node (lf 1004422578034032798) (lf 891817184522125320) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211601) (lf 891803990382395428) (lf 3211601) (lf 3211601))) (node (node (lf 15235080355) (lf 1008918473160097850) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 1130500274231050272) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175112393) (lf 7453232280287582666764) (lf 16175112393) (lf 16175112393)) (node (lf 1008892087766876188) (lf 101166478917674) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 1630343) (lf 1035945571368353878) (lf 1630343) (lf 1630343)) (node (lf 7583834161) (lf 13422641224) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400632852) (lf 138003205521488) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023641) (lf 909815090625380374) (lf 2023641) (lf 2023641))) (node (node (lf 10403094675) (lf 112160655638556) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 87966299193352) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178785) (lf 855785094605422618) (lf 3178785) (lf 3178785))) (node (node (lf 990878240020267148) (lf 1080963973643714614) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 1130534357749841932) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345441441) (lf 111056043720712) (lf 141302345441441) (lf 141302345441441)) (node (lf 3490145) (lf 108863999754276) (lf 3490145) (lf 3490145))) (node (node (lf 1035927981531652230) (lf 1080983764853276730) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 138001997414436) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 882782498147827724) (lf 7584194661) (lf 7584194661)) (node (lf 1080958477897957420) (lf 8781505959779352690736) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 81000834017446539126980612) (lf 1035953267681312868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 8412724216084984234060) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 891789696731021320) (lf 52232775720983) (lf 52232775720983)) (node (lf 761917) (lf 792726996127137814) (lf 761917) (lf 761917))) (node (node (lf 3691241495) (lf 10469851164) (lf 3691241495) (lf 3691241495)) (node (lf 1441187619047702576) (lf 131956831289446) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241869853) (lf 101166210138120) (lf 6241869853) (lf 6241869853)) (node (lf 3408183) (lf 7969741125347505913888) (lf 3408183) (lf 3408183))) (node (node (lf 12819095707) (lf 112162400469046) (lf 12819095707) (lf 12819095707)) (node (lf 118210990497987) (lf 137999446966294) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876069) (lf 828743704692031500) (lf 1876069) (lf 1876069)) (node (lf 3342703) (lf 8781415882289246978086) (lf 3342703) (lf 3342703))) (node (node (lf 783720904639398026) (lf 8043681241621995257920) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062970472097464460) (lf 1130500274902138922) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110620845065368920025317422) (lf 6272586620770541846548) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1080963975187660854) (lf 107764488208452) (lf 1080963975187660854) (lf 1080963975187660854)))))) (node (node (node (node (node (lf 548871) (lf 119856096297018) (lf 999907981276201030) (lf 548871)) (node (lf 1417261) (lf 112163071557696) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1130514568553513002) (lf 5436465223) (lf 5436465223)) (node (lf 131957436235950) (lf 6272613642368306118676) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 95118293049477) (lf 16107233392) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416606357) (lf 1026932872340865100) (lf 12416606357) (lf 12416606357)) (node (lf 52232641372183) (lf 693635708220506120) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105581) (lf 96762392346646) (lf 2105581) (lf 2105581))) (node (node (lf 1543675913) (lf 864785690750566444) (lf 1543675913) (lf 1543675913)) (node (lf 106115691323553) (lf 137999850315814) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241820701) (lf 91264834125832) (lf 6241820701) (lf 6241820701)) (node (lf 3473723) (lf 882806692772347936) (lf 3473723) (lf 3473723))) (node (node (lf 4362346525) (lf 954863183674900534) (lf 4362346525) (lf 4362346525)) (node (lf 127008023044291) (lf 16845832214) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134604257418382180388) (lf 666609716033650700) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3506545) (lf 7969786164642314584102) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597575) (lf 1008916276754251848) (lf 909831583702794302) (lf 1597575)) (node (lf 3288719399) (lf 8043699260418551283784) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192783) (lf 138001998348358) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837104) (lf 7969786154746709934100) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1302667) (lf 8043600157037493141532) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 8486529211176512684116) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 2416099336) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 107757508788246) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 7822338316140471222316) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 138001863180296) (lf 13356277955) (lf 13356277955)) (node (lf 52232909938767) (lf 972874282441244680) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211591) (lf 891800692518862880) (lf 3211591) (lf 3211591))) (node (node (lf 1008911880453062800) (lf 900825483422728250) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166948361) (lf 1130507970409906202) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 7453178237092054122508) (lf 16577781927) (lf 16577781927)) (node (lf 109960223064075) (lf 891803991053746214) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 4630683653) (lf 1008922873824018516) (lf 8781623064364780814404) (lf 4630683653)) (node (lf 12819226791) (lf 117661166649416) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 1130522266879852612) (lf 14295916739) (lf 14295916739)) (node (lf 1126035161941164210) (lf 8191264177221939052564) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3288473609) (lf 7822320292945868685340) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 126458199326806) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384969) (lf 101165404733448) (lf 14564384969) (lf 14564384969)) (node (lf 3227927) (lf 7010483408616565243930) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 8855473077860397006892) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926681079912863791333380) (lf 1130494775330652172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 1071961172301299720) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 855777391849848868) (lf 3473749) (lf 3473749))) (node (node (lf 1368103) (lf 1026937269984591930) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 137999447359520) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030211084331) (lf 7969759128750899150860) (lf 61030211084331) (lf 61030211084331)) (node (lf 918828891312324652) (lf 882798990822244394) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 221195) (lf 14362435670) (lf 221195) (lf 221195)) (node (lf 132504104607919) (lf 8412670172889455689804) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510599237829) (lf 666609712007053320) (lf 121510599237829) (lf 121510599237829)) (node (lf 1777849) (lf 96760244764694) (lf 1777849) (lf 1777849))) (node (node (lf 945853788618653843) (lf 116558702215196) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11732417495893667069982) (lf 8855473106447699329120) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245001371) (lf 96760244764680) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 909811792493494298) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 7822320307239519846454) (lf 4228128799) (lf 4228128799)) (node (lf 8412634141899923931268) (lf 1130496974890811412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564909216) (lf 122052099571720) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3424613) (lf 972881979022753828) (lf 3424613) (lf 3424613))) (node (node (lf 3288637449) (lf 1080987063388209210) (lf 3288637449) (lf 3288637449)) (node (lf 59928551710733) (lf 1130496976098770982) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 8191327223218675843084) (lf 7315497005) (lf 7315497005)) (node (lf 900819990360948790) (lf 972874282441506864) (lf 900819990360948790) (lf 900819990360948790))))) (node (node (node (node (lf 286739) (lf 1138746) (lf 118759604551760) (lf 286739)) (node (lf 26941055082509) (lf 117660629778496) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1130534359763107882) (lf 6375989323) (lf 6375989323)) (node (lf 131407076245678) (lf 720657309608706068) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 7084324429206577840156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1507476) (lf 1080976068272013388) (lf 1507476) (lf 1507476)) (node (lf 103367511432038939215151126) (lf 792714901499052040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105585) (lf 108863999754262) (lf 2105585) (lf 2105585))) (node (node (lf 5972877321) (lf 94565114003500) (lf 5972877321) (lf 5972877321)) (node (lf 141300197695649) (lf 138002266234954) (lf 141300197695649) (lf 141300197695649)) (node (lf 14832853197) (lf 101166478606344) (lf 14832853197) (lf 14832853197)) (node (lf 3277119) (lf 972878685319921696) (lf 3277119) (lf 3277119))) (node (node (lf 87046201075363972919820304) (lf 119858981978166) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8486466154191170060422) (lf 138002265882646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 693631310174011404) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 909828290939273254) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 109960491778120) (lf 999903577189777470) (lf 1335443)) (node (lf 4228243499) (lf 918844282260521032) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192777) (lf 138003206307928) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 101165002522644) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 900805692213379100) (lf 1433735) (lf 1433735)) (node (lf 1107989974287311026) (lf 1035944469642133588) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 53332287348809) (lf 12348211208) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 972886377069330454) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897410068490) (lf 7896161321232462676012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 8255045640) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195727) (lf 108863999754248) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408201) (lf 7969903254934091546656) (lf 3408201) (lf 3408201))) (node (node (lf 2886000675) (lf 918844280247222330) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039078920) (lf 137999044706330) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 135805189808295) (lf 7010483400919983849484) (lf 135805189808295) (lf 135805189808295)) (node (lf 864776899690758172) (lf 972868784883367974) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 107762072780933) (lf 14228217940) (lf 8781560015069509140550) (lf 107762072780933)) (node (lf 1450033) (lf 119860189937736) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 138001997496390) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 101165404733462) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 8486403079600620503068) (lf 5436219409) (lf 5436219409)) (node (lf 94905178115550791936065562) (lf 8412724223781565628506) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272265) (lf 747685501624123400) (lf 15101272265) (lf 15101272265)) (node (lf 3522841) (lf 882790193923653658) (lf 3522841) (lf 3522841))) (node (node (lf 88521223348365) (lf 131952938975276) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 138001058463756) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944727638820388896) (lf 972885277557686280) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424599) (lf 101166881308708) (lf 3424599) (lf 3424599))) (node (node (lf 6912598055) (lf 14227767354) (lf 6912598055) (lf 6912598055)) (node (lf 120410282221763) (lf 1130534359092019232) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261609002) (lf 909828289194442764) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 981879282806915079) (lf 909828291610361904) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 1269899) (lf 14630838362) (lf 1269899) (lf 1269899)) (node (lf 132504104607889) (lf 116561923440716) (lf 132504104607889) (lf 132504104607889)) (node (lf 990910679573217476) (lf 76968229961736) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1007707) (lf 792724797103849494) (lf 1007707) (lf 1007707))) (node (node (lf 14295408787) (lf 8412724189696705167388) (lf 14295408787) (lf 14295408787)) (node (lf 105565935550622) (lf 131956428636256) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224371956933029609626) (lf 108856349065224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195179) (lf 101165807468576) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 109963377180726) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1130511268542185492) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 666609712141336588) (lf 7181492323) (lf 7181492323)) (node (lf 3359079) (lf 972886377069330468) (lf 3359079) (lf 3359079))) (node (node (lf 1400875) (lf 1080990361923141690) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1130511269750145062) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 747678904554274836) (lf 15906676941) (lf 15906676941)) (node (lf 963870384875814966) (lf 909831590682116158) (lf 963870384875814966) (lf 963870384875814966))))) (node (node (node (node (lf 1106053) (lf 12886007872) (lf 1071975470918910040) (lf 1106053)) (node (lf 130304007577741) (lf 123158187999296) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 1130512369932877872) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662171696) (lf 909808493555646484) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7527046286980775231620) (lf 774704904928591900) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307581975) (lf 8412679184486756958292) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 891794094777597960) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248952513) (lf 122058139484182) (lf 17248952513) (lf 17248952513))) (node (node (lf 5972959241) (lf 7896071249239915102252) (lf 5972959241) (lf 5972959241)) (node (lf 1153027620231053472) (lf 137999044263944) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101304989) (lf 972870983906312200) (lf 15101304989) (lf 15101304989)) (node (lf 3408193) (lf 855771895499833376) (lf 3408193) (lf 3408193))) (node (node (lf 106113677893777) (lf 123157516910646) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453701) (lf 138004682096662) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219142) (lf 101164465176588) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391869) (lf 1071957877524906022) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1089541) (lf 963882479772155980) (lf 7969885260326791331908) (lf 1089541)) (node (lf 7449600047) (lf 8043735289215570313288) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298487312) (lf 1130512370872401982) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 7305793440084505690132) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 10469457948) (lf 1695919) (lf 1695919)) (node (lf 1515703) (lf 14227947604) (lf 1515703) (lf 1515703)) (node (lf 6510288981) (lf 111055640641544) (lf 6510288981) (lf 6510288981)) (node (lf 3326221) (lf 999910174259494934) (lf 3326221) (lf 3326221))) (node (node (lf 981870491076804746) (lf 8043744281021662281772) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8338874188302428700867) (lf 138004682096648) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926708973726) (lf 122058139484168) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293515) (lf 8191327234213792120864) (lf 3293515) (lf 3293515))) (node (node (lf 6644129827) (lf 1080973869248479290) (lf 6644129827) (lf 6644129827)) (node (lf 14564270277) (lf 137999446999072) (lf 14564270277) (lf 14564270277)) (node (lf 16175128777) (lf 855760899175383052) (lf 16175128777) (lf 16175128777)) (node (lf 954848892238331932) (lf 7010555475006696325162) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 319495) (lf 1008923970718318603) (lf 999910174259544138) (lf 319495)) (node (lf 7583703085) (lf 125357748158536) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 1130522267282505802) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 101165807435798) (lf 2023607) (lf 2023607))) (node (node (lf 1204243) (lf 8043699236229295472668) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 126458467762266) (lf 4362575917) (lf 4362575917)) (node (lf 51133398212635) (lf 882793492458504200) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375389) (lf 7305658335394219212826) (lf 3375389) (lf 3375389))) (node (node (lf 720662262378037388) (lf 1008906378532044854) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111478853765) (lf 1130514566540247052) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025179297) (lf 108857020432392) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277151) (lf 972874282441244708) (lf 3277151) (lf 3277151))) (node (node (lf 819750800901554310) (lf 1008926169741606970) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981897982156300426) (lf 16845832228) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742821) (lf 7453340366678639755276) (lf 7315742821) (lf 7315742821)) (node (lf 1035922481624170540) (lf 1071957878195994672) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 42334217805837) (lf 123154631311456) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564880016) (lf 117661435084876) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 990910679573102740) (lf 101164465094664) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 958557) (lf 91264834125846) (lf 958557) (lf 958557))) (node (node (lf 954848892909928580) (lf 125354795368476) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 15301689444) (lf 1581121) (lf 1581121)) (node (lf 6510321755) (lf 122052099211272) (lf 6510321755) (lf 6510321755)) (node (lf 3522861) (lf 828753601639006240) (lf 3522861) (lf 3522861))) (node (node (lf 10805829787) (lf 8412634131997808754742) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 1130525562193559572) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 6124985642184786214924) (lf 15504007363) (lf 15504007363)) (node (lf 3457387) (lf 828755801064947750) (lf 3457387) (lf 3457387))) (node (node (lf 90068884478223274941366282) (lf 16107044922) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464516) (lf 1130522264866586662) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 909808493555531796) (lf 1957999) (lf 1957999)) (node (lf 1035927978913873974) (lf 1071961177267748926) (lf 1035927978913873974) (lf 1035927978913873974))))) (node (node (node (node (lf 1597573) (lf 954873081494143048) (lf 7969876249829001691198) (lf 1597573)) (node (lf 129753983303820) (lf 12885770304) (lf 129753983303820) (lf 129753983303820)) (node (lf 14966972615) (lf 1130522265537675312) (lf 14966972615) (lf 14966972615)) (node (lf 16175194289) (lf 747678907372978196) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187975) (lf 7379517370382741323804) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 119860995244116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568621101266) (lf 999880487445102600) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3219847) (lf 972881979022753814) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 7822320301741961707564) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 138000118136840) (lf 5033730115) (lf 5033730115)) (node (lf 8265136760400524181660) (lf 882802288551657480) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3522881) (lf 882793493264105504) (lf 3522881) (lf 3522881))) (node (node (lf 864779649745649808) (lf 126456051843126) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453641) (lf 765696606900404250) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007335) (lf 972854491231731724) (lf 15504007335) (lf 15504007335)) (node (lf 3506557) (lf 8781505954281794551846) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630585349) (lf 13691347020) (lf 972885277557784644) (lf 4630585349)) (node (lf 16040468655) (lf 8855392028460266979400) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1130525565012131902) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 891794095449096212) (lf 2056371) (lf 2056371))) (node (node (lf 2214731789) (lf 8412580074508629049372) (lf 2214731789) (lf 2214731789)) (node (lf 34638710399003) (lf 123159664394326) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311441764553) (lf 130849265860616) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260687) (lf 999917870841004054) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 119858310889516) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 137998104707084) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 909831583300042760) (lf 1843297) (lf 1843297)) (node (lf 3342673) (lf 909818389160312868) (lf 3342673) (lf 3342673))) (node (node (lf 12013887651) (lf 1080976068271767610) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 138001058627616) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876169) (lf 828755799320117260) (lf 1876169) (lf 1876169)) (node (lf 85771235967004) (lf 999900283755282474) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 73733) (lf 117657073172566) (lf 73733) (lf 73733)) (node (lf 7583703057) (lf 131954818023496) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726246480931749908) (lf 138003608223824) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023609) (lf 972865486348091414) (lf 2023609) (lf 2023609))) (node (node (lf 12013707411) (lf 7896161312436369653788) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244535) (lf 1026943867457142880) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357961290) (lf 972865486348091400) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277089) (lf 909828290133966874) (lf 3277089) (lf 3277089))) (node (node (lf 990879889489035404) (lf 12214288438) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311429) (lf 137998641578004) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564942040) (lf 972888576092618760) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3514795) (lf 111063023042596) (lf 3514795) (lf 3514795))) (node (node (lf 8486322024707295297670) (lf 14630469690) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 138002265882660) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 8781532961585907662860) (lf 7584194637) (lf 7584194637)) (node (lf 11543863340) (lf 882802289357127728) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 81000834017453136398098442) (lf 1080990363466727526) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1499315) (lf 8486511192379956658252) (lf 1499315) (lf 1499315)) (node (lf 48934106488855) (lf 909804095508938760) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020074998952721350716) (lf 101166478606358) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 5838725143) (lf 131951865233436) (lf 5838725143) (lf 5838725143)) (node (lf 1441187619047702560) (lf 16107044970) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510321749) (lf 855775192826560520) (lf 6510321749) (lf 6510321749)) (node (lf 3424567) (lf 8191102054232423186464) (lf 3424567) (lf 3424567))) (node (node (lf 14966579355) (lf 8043735279319965663286) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 16844619798) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930162274341) (lf 7010429357724455305228) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375473) (lf 828759099599880230) (lf 3375473) (lf 3375473))) (node (node (lf 783720904639398026) (lf 8412616123096857378880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854107422429315212) (lf 138001058709546) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666798638) (lf 7010456383720266088468) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 12214919222) (lf 999906881764573252) (lf 12214919222) (lf 12214919222)))))) (node (node (node (node (node (lf 155659) (lf 123154631229498) (lf 1071965575314260038) (lf 155659)) (node (lf 26941055131685) (lf 7896161332227578953792) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 138000118448170) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317645164718) (lf 828750302298767380) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112710479093893) (lf 16107266160) (lf 112710479093893) (lf 112710479093893)) (node (lf 1507506) (lf 8855464088253328293964) (lf 1507506) (lf 1507506)) (node (lf 65427317907479) (lf 720657306387382280) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105565) (lf 972874282441244694) (lf 2105565) (lf 2105565))) (node (node (lf 5972877333) (lf 918828887084318764) (lf 5972877333) (lf 5972877333)) (node (lf 141300197744817) (lf 138000118751274) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241755165) (lf 972868784883023880) (lf 6241755165) (lf 6241755165)) (node (lf 3506491) (lf 891813892027105312) (lf 3506491) (lf 3506491))) (node (node (lf 6509830173) (lf 8855392018564662329398) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 138001460477974) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789637) (lf 7969660049559096819724) (lf 15369789637) (lf 15369789637)) (node (lf 3359091) (lf 855785095410728998) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204363) (lf 1008916277022687304) (lf 7969903271426765963326) (lf 1204363)) (node (lf 4228259887) (lf 8265060189303468556360) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 138002266783818) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 855785094202769428) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 8412535038512355262492) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 1026937270387376212) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 91262015422472) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 972885277557686294) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 8412634126500250615852) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 138001997414408) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 999895880608120840) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227975) (lf 7969885240535582031904) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 981890277923356730) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 1130511268944838682) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 693631313797922828) (lf 15503777959) (lf 15503777959)) (node (lf 774704907143184412) (lf 7969885243834116915238) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 10000375941) (lf 1008922874092453972) (lf 909835981749305414) (lf 10000375941)) (node (lf 16040452263) (lf 8265123239698251857992) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1130525565414785092) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 972858889278717972) (lf 958565) (lf 958565))) (node (node (lf 5435957257) (lf 7896107269240841109532) (lf 5435957257) (lf 5435957257)) (node (lf 32439015923739) (lf 1080981565830152278) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622493385) (lf 882790193923571720) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277079) (lf 7231844337501482516506) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 126455380754476) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111478853827) (lf 765688910319009804) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332287299617) (lf 891820483057057800) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490133) (lf 909820588183601188) (lf 3490133) (lf 3490133))) (node (node (lf 3691307043) (lf 1035944469373550650) (lf 3691307043) (lf 3691307043)) (node (lf 99740291233317385788735498) (lf 972865488697360416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 7010555458514021908492) (lf 61030076801099) (lf 61030076801099)) (node (lf 954857688331354156) (lf 7969876238833885413418) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 352267) (lf 1008926172627337306) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 8486457149184428113996) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237781) (lf 76967290437640) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753998905528) (lf 12348325910) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 1220629) (lf 8855401011470265925660) (lf 1220629) (lf 1220629)) (node (lf 11732412989545260630046) (lf 126458870415456) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410684874907) (lf 12348325896) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375401) (lf 8191264180520473935898) (lf 3375401) (lf 3375401))) (node (node (lf 6375612447) (lf 8043681236124437119030) (lf 6375612447) (lf 6375612447)) (node (lf 8412670170696942895236) (lf 1130500273425743892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214430691488) (lf 130849266335752) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3457381) (lf 1071961172301299748) (lf 3457381) (lf 3457381))) (node (node (lf 162730942447652) (lf 15033172026) (lf 162730942447652) (lf 162730942447652)) (node (lf 44535388872717) (lf 1130500274633703462) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 693635708220522516) (lf 16175177957) (lf 16175177957)) (node (lf 918834388870463542) (lf 8191327243009885143088) (lf 918834388870463542) (lf 918834388870463542))))) (node (node (node (node (lf 548883) (lf 900825487650652224) (lf 122058139484240) (lf 548883)) (node (lf 90673421238059478307651620) (lf 119859653066816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731147) (lf 138001058758704) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 7969714097152671875092) (lf 1974385) (lf 1974385))) (node (node (lf 7526974222789667537028) (lf 7379472334386467536924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 13691076684) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 101165002031112) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105569) (lf 111063023042582) (lf 2105569) (lf 2105569))) (node (node (lf 2214764553) (lf 11543199788) (lf 2214764553) (lf 2214764553)) (node (lf 141300197630113) (lf 137998104625160) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832853149) (lf 882798990016725000) (lf 14832853149) (lf 14832853149)) (node (lf 3309887) (lf 999900283084193824) (lf 3309887) (lf 3309887))) (node (node (lf 106113677910173) (lf 8486511180285328752694) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486466157489772093574) (lf 16844980246) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61029808365639) (lf 76968230043660) (lf 61029808365639) (lf 61029808365639)) (node (lf 3187075) (lf 101166210482214) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 1080973870792310856) (lf 8191327250706466537534) (lf 1597587)) (node (lf 7449468971) (lf 8855355999663247949896) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192721) (lf 138003608961118) (lf 62128917192721) (lf 62128917192721)) (node (lf 111830139851395718072385586) (lf 7453340371076686266388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695879) (lf 981870486714007580) (lf 1695879) (lf 1695879)) (node (lf 1107986675685277862) (lf 8855473099850629562452) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510288983) (lf 104457765568520) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 999907975236206614) (lf 3244301) (lf 3244301))) (node (node (lf 711654513434574986) (lf 954857686116761644) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161600707) (lf 16844980232) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099727) (lf 111063023042568) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457353) (lf 8191264183819008819232) (lf 3457353) (lf 3457353))) (node (node (lf 3422871587) (lf 981894675969933370) (lf 3422871587) (lf 3422871587)) (node (lf 119310502125765) (lf 1130522264061280282) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870067985174806694) (lf 720652911562194956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 900805696441352220) (lf 8191327237512327004198) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 1105927) (lf 981902375571374166) (lf 972886377069412422) (lf 1105927)) (node (lf 4362477615) (lf 123158724870216) (lf 4362477615) (lf 4362477615)) (node (lf 14698569923) (lf 1130525565549002822) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 909811792090447894) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 900805694495195164) (lf 10805715085) (lf 10805715085)) (node (lf 4362575931) (lf 8486511200076538052698) (lf 4362575931) (lf 4362575931)) (node (lf 1008925627905638600) (lf 792721498568917000) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3162395) (lf 909811792090529818) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682645) (lf 900819985864540214) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182403) (lf 1130507969470382092) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212121) (lf 999906875724562440) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359067) (lf 855780690384781348) (lf 3359067) (lf 3359067))) (node (node (lf 6912663591) (lf 981902372551442490) (lf 6912663591) (lf 6912663591)) (node (lf 981897982156300482) (lf 137999849668644) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 109412288167125515646877738) (lf 101164465651724) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 981879286095626284) (lf 101166881570864) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1400971) (lf 14630871130) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 8265105227498765598796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990910679573217428) (lf 747674506507681800) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1007675) (lf 101166210138134) (lf 1007675) (lf 1007675))) (node (node (lf 10537312389) (lf 8486511165991677591580) (lf 10537312389) (lf 10537312389)) (node (lf 105565935485086) (lf 1035953265735155812) (lf 105565935485086) (lf 105565935485086)) (node (lf 9224362949183415074970) (lf 111055640756232) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260715) (lf 891800691847495712) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 7822338321638029361206) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 1130512368053829652) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023779) (lf 5682263784414951669772) (lf 15504023779) (lf 15504023779)) (node (lf 3408231) (lf 118753162035236) (lf 3408231) (lf 3408231))) (node (node (lf 58827831877675) (lf 15435874362) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849485) (lf 1130512369261789222) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676909) (lf 792714901499068436) (lf 15906676909) (lf 15906676909)) (node (lf 1008906381149601846) (lf 104465953325118) (lf 1008906381149601846) (lf 1008906381149601846))))) (node (node (node (node (lf 1138821) (lf 12886040640) (lf 1071978769453793374) (lf 1138821)) (node (lf 96768634470540) (lf 125357211287616) (lf 96768634470540) (lf 96768634470540)) (node (lf 13893198023) (lf 1130514568956166192) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792661942320) (lf 81369229459476) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 253969) (lf 94568469331996) (lf 253969) (lf 253969)) (node (lf 65425170161703) (lf 963886875604074580) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068487) (lf 909808493555515400) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248821441) (lf 130854232637462) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261056276323024916) (lf 8486367059599694495788) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1153027619828400288) (lf 137999446966280) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832804045) (lf 1071950177184858120) (lf 14832804045) (lf 14832804045)) (node (lf 3440961) (lf 7969849211738563002400) (lf 3440961) (lf 3440961))) (node (node (lf 123705863938193) (lf 8855464076158700388406) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964805) (lf 1130491477735243802) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219110) (lf 882782497342144524) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3416479) (lf 7305766428382346068006) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 981896878281670732) (lf 8191246189211708604484) (lf 872488965)) (node (lf 11879702699) (lf 8265096218100487585864) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298454544) (lf 1130514569895690302) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 7453367392674450538516) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 7379562406379015110684) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953526455) (lf 131955623329876) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 5368889352) (lf 5973385289) (lf 5973385289)) (node (lf 3162383) (lf 1071967769371164694) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 8855401020266358947884) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 666609718516678668) (lf 1613893) (lf 1613893)) (node (lf 1008928926708908190) (lf 130854232637448) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342667) (lf 8781650066171335786528) (lf 3342667) (lf 3342667))) (node (node (lf 11476983971) (lf 13422362682) (lf 11476983971) (lf 11476983971)) (node (lf 118760746303684) (lf 1130494776672829472) (lf 118760746303684) (lf 118760746303684)) (node (lf 1892553) (lf 972854491231846412) (lf 1892553) (lf 1892553)) (node (lf 963856091493089308) (lf 7969786166841337839658) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 581639) (lf 1008923973604081750) (lf 999917870841004112) (lf 581639)) (node (lf 62126769446957) (lf 126457259802696) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 1130525565817438282) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 855771894291628054) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 8265060165114212745244) (lf 1812111379) (lf 1812111379)) (node (lf 4362575901) (lf 1080983764853407834) (lf 4362575901) (lf 4362575901)) (node (lf 52232909905947) (lf 891800691847462920) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440925) (lf 7453232287984164061210) (lf 3440925) (lf 3440925))) (node (node (lf 990879889489084564) (lf 1026920777309962294) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571875973) (lf 137998105182220) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345490593) (lf 972886377069330440) (lf 141302345490593) (lf 141302345490593)) (node (lf 3318163) (lf 104465953177636) (lf 3318163) (lf 3318163))) (node (node (lf 1035923583015338118) (lf 1035947767908483130) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981896882577490058) (lf 138001460477988) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742797) (lf 7969849200743446724620) (lf 7315742797) (lf 7315742797)) (node (lf 94567328989228) (lf 7453340386469849055280) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 80999653353768227677749252) (lf 15033491552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080969475564863632) (lf 8265123241897275113548) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1761367) (lf 855760899175186440) (lf 1761367) (lf 1761367)) (node (lf 893021) (lf 972868784883023894) (lf 893021) (lf 893021))) (node (node (lf 3691175955) (lf 126454307012636) (lf 3691175955) (lf 3691175955)) (node (lf 35738356260913) (lf 131956697071716) (lf 35738356260913) (lf 35738356260913)) (node (lf 6241869909) (lf 130849265975304) (lf 6241869909) (lf 6241869909)) (node (lf 3309873) (lf 7305658338692754096160) (lf 3309873) (lf 3309873))) (node (node (lf 12819112095) (lf 8486421108292781178934) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768226848774) (lf 1130534358286712852) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007331) (lf 6272559594774731063308) (lf 15504007331) (lf 15504007331)) (node (lf 3285391) (lf 7010528451209908797478) (lf 3285391) (lf 3285391))) (node (node (lf 90068884532267570048622602) (lf 7822320312737077985344) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990904631520952460) (lf 1130525563401519142) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929895) (lf 972858889278242836) (lf 62129856929895) (lf 62129856929895)) (node (lf 1035927979182309430) (lf 891820490707484740) (lf 1035927979182309430) (lf 1035927979182309430))))) (node (node (node (node (lf 1138823) (lf 963880280480464968) (lf 891817185193279550) (lf 1138823)) (node (lf 129754184654988) (lf 131954281152576) (lf 129754184654988) (lf 129754184654988)) (node (lf 16040714439) (lf 1130525564072607792) (lf 16040714439) (lf 16040714439)) (node (lf 141303419363505) (lf 7969741118750436147220) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1302673) (lf 7527091322972686172188) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 8412724220483030745172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108004270019068102) (lf 1071938082556772360) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3252619) (lf 999903577189629974) (lf 3252619) (lf 3252619))) (node (node (lf 32437539397651) (lf 7896107278036934131756) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033746499) (lf 138000520839176) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 891809487940616200) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 7969876233336327274528) (lf 3547567) (lf 3547567))) (node (node (lf 1008894837821505680) (lf 1080963973644107830) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964745) (lf 1130496975293464602) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 6125012663782550487052) (lf 16040911047) (lf 16040911047)) (node (lf 3539325) (lf 7305793449980110340134) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1409392645) (lf 963886877550231636) (lf 999906875724660804) (lf 1409392645)) (node (lf 11745452199) (lf 116561655005256) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1130534361105285182) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7969885233938512265236) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 8486367050803601473564) (lf 3288473613) (lf 3288473613)) (node (lf 33539064422427) (lf 1026938369899003990) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 720660604922314760) (lf 14564384981) (lf 14564384981)) (node (lf 3293455) (lf 6125039693076896153626) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 123156845821996) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 1130488178260787212) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690051153) (lf 104458973855752) (lf 53332690051153) (lf 53332690051153)) (node (lf 3375445) (lf 91264834125860) (lf 3375445) (lf 3375445))) (node (node (lf 15235113123) (lf 13690830906) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 1130507970812559392) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974473) (lf 7231889365801174908940) (lf 1974473) (lf 1974473)) (node (lf 1080949681804935196) (lf 1071957877793341482) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 139273) (lf 1080981567373705302) (lf 139273) (lf 139273)) (node (lf 91882494649641645491191824) (lf 7896161338824648720460) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 102762974726248130400518164) (lf 138004682096720) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105561) (lf 999887084514967574) (lf 2105561) (lf 2105561))) (node (node (lf 14161191059) (lf 8265096193911231774748) (lf 14161191059) (lf 14161191059)) (node (lf 34638576148527) (lf 8855464099248444571744) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608357357961242) (lf 999887084514967560) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211559) (lf 101165405175834) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 7379562420672666271798) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 1130488178797658132) (lf 125908377182341) (lf 125908377182341)) (node (lf 1013431976714764448) (lf 999910174259494920) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3539297) (lf 118759604551716) (lf 3539297) (lf 3539297))) (node (node (lf 3288653861) (lf 1026943867054456890) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921869) (lf 16844980260) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 7969885229540465754124) (lf 7584194605) (lf 7584194605)) (node (lf 100064886734902) (lf 7969876242132420296752) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 95118293082253) (lf 15435874315) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466531) (lf 1008918473831350348) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 76971182751752) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105595) (lf 999892582073188374) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 7822239236948668891180) (lf 5838921751) (lf 5838921751)) (node (lf 1441187618913386528) (lf 16845283350) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321741) (lf 882796790993436680) (lf 6510321741) (lf 6510321741)) (node (lf 3359035) (lf 828759099197227040) (lf 3359035) (lf 3359035))) (node (node (lf 14966841503) (lf 8265096208204882935862) (lf 14966841503) (lf 14966841503)) (node (lf 127008023060679) (lf 137999849668630) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134604257418382426180) (lf 7231790286609372577804) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408241) (lf 7305703377987562766374) (lf 3408241) (lf 3408241))) (node (node (lf 95669055742090) (lf 8855337980866691924032) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062970472097415308) (lf 1130507971483648042) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503521126143398363182) (lf 7453178241490100633620) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 12214951990) (lf 1071964475802632260) (lf 12214951990) (lf 12214951990)))))) (node (node (node (node (node (lf 286731) (lf 9329000506) (lf 111063023091786) (lf 286731)) (node (lf 26941055131661) (lf 116561118134336) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1130522265135022122) (lf 7449747535) (lf 7449747535)) (node (lf 131957436039342) (lf 7010483405318030360596) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 112711552835717) (lf 6715389547731715719196) (lf 112711552835717) (lf 112711552835717)) (node (lf 12349489300) (lf 125358016593996) (lf 12349489300) (lf 12349489300)) (node (lf 65426780905495) (lf 81366276538376) (lf 65426780905495) (lf 65426780905495)) (node (lf 1941725) (lf 104465953177622) (lf 1941725) (lf 1941725))) (node (node (lf 2214780937) (lf 981879282807029804) (lf 2214780937) (lf 2214780937)) (node (lf 106115288670369) (lf 138000521404464) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305051) (lf 999890383049900040) (lf 15101305051) (lf 15101305051)) (node (lf 3522875) (lf 909828290536620064) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293661) (lf 116560447045686) (lf 53330676293661) (lf 53330676293661)) (node (lf 7896134315035445444742) (lf 138001863180310) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676933) (lf 8191020978444014092300) (lf 15906676933) (lf 15906676933)) (node (lf 3473779) (lf 882806693175001126) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335435) (lf 1026930675263766600) (lf 8191264200311683235902) (lf 1335435)) (node (lf 7449485359) (lf 8412634141893413404744) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 12348989520) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007699) (lf 891813891221798932) (lf 1007699) (lf 1007699))) (node (node (lf 1695883) (lf 100066027552796) (lf 1695883) (lf 1695883)) (node (lf 105015642841255) (lf 8855464092651374805076) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603593) (lf 93461307113480) (lf 48934106603593) (lf 48934106603593)) (node (lf 3383707) (lf 909835981346619414) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 918828889097732140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 138002265882632) (lf 14161584323) (lf 14161584323)) (node (lf 12913148743045081579550) (lf 104465953177608) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260743) (lf 8191246169420499304480) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 105560230330426) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095364) (lf 1130512368456482842) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 127008828350631) (lf 7969687071156861091852) (lf 127008828350631) (lf 127008828350631)) (node (lf 819740903416971292) (lf 909818389563260966) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 13221601413) (lf 1035944471588290644) (lf 7969903275824812474438) (lf 13221601413)) (node (lf 16040583343) (lf 8412697192288196706376) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 1130534361507938372) (lf 14698602707) (lf 14698602707)) (node (lf 958549) (lf 720660604922314774) (lf 958549) (lf 958549))) (node (node (lf 3288604689) (lf 8043681221830785957916) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550665770) (lf 14362165334) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272277) (lf 909811792090447880) (lf 15101272277) (lf 15101272277)) (node (lf 3293463) (lf 720660608143589402) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682651) (lf 1080958476085968940) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907571876035) (lf 1130496974353940492) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738600517712) (lf 909834881834975240) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3539285) (lf 972870983906312228) (lf 3539285) (lf 3539285))) (node (node (lf 6912532515) (lf 116555346772026) (lf 6912532515) (lf 6912532515)) (node (lf 113813212455107) (lf 1130522264463933472) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076801067) (lf 7969786150348663422988) (lf 61030076801067) (lf 61030076801067)) (node (lf 963864887317676076) (lf 855785096081817648) (lf 963864887317676076) (lf 963864887317676076)))) (node (node (node (lf 614411) (lf 119856096428122) (lf 614411) (lf 614411)) (node (lf 132504104607917) (lf 954875278302806092) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307415701) (lf 693631310173929480) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056315) (lf 5369004054) (lf 2056315) (lf 2056315))) (node (node (lf 5704491029) (lf 117658213859356) (lf 5704491029) (lf 5704491029)) (node (lf 864796144030826654) (lf 1080987063388291168) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029675210) (lf 104457765683208) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408169) (lf 747685501624156192) (lf 3408169) (lf 3408169))) (node (node (lf 2080595991) (lf 8265042165009354391606) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 138001058529300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040483) (lf 999917870841004040) (lf 6913040483) (lf 6913040483)) (node (lf 3506533) (lf 107757508788260) (lf 3506533) (lf 3506533))) (node (node (lf 162730271342600) (lf 15301640250) (lf 162730271342600) (lf 162730271342600)) (node (lf 121509793849541) (lf 138001058676774) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177933) (lf 720657306387398676) (lf 16175177933) (lf 16175177933)) (node (lf 954863185621057590) (lf 882809992917844030) (lf 954863185621057590) (lf 954863185621057590))))) (node (node (node (node (lf 548899) (lf 963875882433953856) (lf 130854232637520) (lf 548899)) (node (lf 97318390292621) (lf 8412724209487914467392) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1130507971886301232) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946257) (lf 765693303332306964) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7527046280383705464964) (lf 8043555121041219354652) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638307680295) (lf 131955086458956) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610110881991) (lf 855765297221763080) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105537) (lf 12348686358) (lf 2105537) (lf 2105537))) (node (node (lf 5972959253) (lf 7379562415175108132908) (lf 5972959253) (lf 5972959253)) (node (lf 1153027620231119024) (lf 137998641561608) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305045) (lf 909820588183601160) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 1071957877122252832) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954589) (lf 1008906379203444790) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466157489704943750) (lf 138003205521430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65428391780423) (lf 765688905285681164) (lf 65428391780423) (lf 65428391780423)) (node (lf 3219847) (lf 972878685722574886) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 13422878792) (lf 8781623061066245931070) (lf 1597603)) (node (lf 4228243495) (lf 112163608428616) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 138004682702958) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 7969849205141493235732) (lf 2056439) (lf 2056439))) (node (node (lf 1433759) (lf 1026906483658801180) (lf 1433759) (lf 1433759)) (node (lf 1107989974220161190) (lf 126458065109076) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973401673) (lf 107756703105032) (lf 5973401673) (lf 5973401673)) (node (lf 3260685) (lf 111056043720726) (lf 3260685) (lf 3260685))) (node (node (lf 8043492070650799079562) (lf 8855392013067104190508) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 138003205521416) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708973774) (lf 12348686344) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195211) (lf 972865486348484640) (lf 3195211) (lf 3195211))) (node (node (lf 6644097059) (lf 1035937872303685690) (lf 6644097059) (lf 6644097059)) (node (lf 13490512069) (lf 1130525562596212762) (lf 13490512069) (lf 13490512069)) (node (lf 1892581) (lf 7969714092754625363980) (lf 1892581) (lf 1892581)) (node (lf 900805696709787676) (lf 8781623047872106397734) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 73735) (lf 981902375839809622) (lf 999907975236288582) (lf 73735)) (node (lf 4362477613) (lf 1026930673317609544) (lf 4362477613) (lf 4362477613)) (node (lf 14698569875) (lf 1130534361642156102) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 747685501624123414) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 109961632350236) (lf 11879456909) (lf 11879456909)) (node (lf 4094124077) (lf 123159932829786) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 101165807435784) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682637) (lf 954863182198292534) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747322053) (lf 1130511268005314572) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025212065) (lf 1071964470836232200) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391835) (lf 891809487940616228) (lf 3391835) (lf 3391835))) (node (node (lf 88859811120685952352403462) (lf 1080981565829988410) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 138000118136868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 999900281742016524) (lf 1941613) (lf 1941613)) (node (lf 1008900883859898412) (lf 972878686393663536) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 1663115) (lf 1026943869403299936) (lf 1663115) (lf 1663115)) (node (lf 1080969475564880044) (lf 8486466156383682871372) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 972894631594852500) (lf 765688905285599240) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056411) (lf 855775192826560534) (lf 2056411) (lf 2056411))) (node (node (lf 14295474325) (lf 123155772080156) (lf 14295474325) (lf 14295474325)) (node (lf 864796144030826654) (lf 126459138850916) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956382669815962) (lf 5369004040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309867) (lf 972865486348124192) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 7896125297933001785398) (lf 6375596055) (lf 6375596055)) (node (lf 56630687883331) (lf 1130514567077117972) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789635) (lf 5903624713299868942348) (lf 15369789635) (lf 15369789635)) (node (lf 3457383) (lf 999917870841004068) (lf 3457383) (lf 3457383))) (node (node (lf 58827831894059) (lf 131948912394298) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793800333) (lf 1130514568285077542) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 101165002047508) (lf 15906480301) (lf 15906480301)) (node (lf 1026920779659116598) (lf 972881985465417790) (lf 1026920779659116598) (lf 1026920779659116598))))) (node (node (node (node (lf 1204357) (lf 918844284475113544) (lf 7305793463174249873470) (lf 1204357)) (node (lf 129754184655018) (lf 8855473088855513284672) (lf 129754184655018) (lf 129754184655018)) (node (lf 14966972619) (lf 138000521101360) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792527724592) (lf 828753600833699860) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 81605370723245044590002182) (lf 819740897981153308) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 65425170161687) (lf 117661971955796) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076798002144061571270) (lf 81369229328392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 891817184522125334) (lf 3187075) (lf 3187075))) (node (node (lf 1261056275651919880) (lf 105564659515436) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1597507) (lf 16844619784) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 101166881308680) (lf 14832803997) (lf 14832803997)) (node (lf 3473729) (lf 8191210140623480274976) (lf 3473729) (lf 3473729))) (node (node (lf 123708011454621) (lf 125356540198966) (lf 123708011454621) (lf 123708011454621)) (node (lf 40136939708425) (lf 137999044345882) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400238163494748198) (lf 909804095509020684) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3441021) (lf 7453340380972290916390) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1409359877) (lf 1008918476045942860) (lf 909834882237677636) (lf 1409359877)) (node (lf 11879702695) (lf 8412670170690432434248) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 138001460625470) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 882786896194338836) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 7896071240443822080028) (lf 1187857) (lf 1187857)) (node (lf 1581241) (lf 981902373625217110) (lf 1581241) (lf 1581241)) (node (lf 6510288969) (lf 118753161560072) (lf 6510288969) (lf 6510288969)) (node (lf 3211535) (lf 118753162035222) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 117659287601196) (lf 1286173) (lf 1286173)) (node (lf 55531042021443) (lf 666609718919331852) (lf 55531042021443) (lf 55531042021443)) (node (lf 1008928926440472734) (lf 882809985133166600) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178833) (lf 101166210138148) (lf 3178833) (lf 3178833))) (node (node (lf 12013854883) (lf 954875276826345530) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1130496975696117792) (lf 1663051) (lf 1663051)) (node (lf 1974501) (lf 828753600296828940) (lf 1974501) (lf 1974501)) (node (lf 981870490002604060) (lf 891813892698193962) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1368199) (lf 1035945571099918422) (lf 1368199) (lf 1368199)) (node (lf 4362477585) (lf 1080973869248757832) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632900) (lf 1130534361910591562) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577650871) (lf 882793492458504214) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 918820093004709916) (lf 1812127763) (lf 1812127763)) (node (lf 4094009373) (lf 14630600794) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 909815090625380360) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 828755800259641370) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489084556) (lf 100062672142390) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377247941) (lf 1130525561656688652) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890961569) (lf 999907975236206600) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408225) (lf 107764488110116) (lf 3408225) (lf 3408225))) (node (node (lf 1035927981061849222) (lf 119853881704506) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 138001863180324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742765) (lf 7453367388276404027404) (lf 7315742765) (lf 7315742765)) (node (lf 1080958477629521964) (lf 7969849220534656024624) (lf 1080958477629521964) (lf 1080958477629521964)))) (node (node (node (lf 81000833945388945089052676) (lf 15033524320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 119860458373196) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 882782497342062600) (lf 52232775721031) (lf 52232775721031)) (node (lf 892989) (lf 999890383049900054) (lf 892989) (lf 892989))) (node (node (lf 5838659603) (lf 1080949679992946716) (lf 5838659603) (lf 5838659603)) (node (lf 35738356162593) (lf 15435907174) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241869901) (lf 792724797103849480) (lf 6241869901) (lf 6241869901)) (node (lf 3359031) (lf 7453232291282698944544) (lf 3359031) (lf 3359031))) (node (node (lf 14966595743) (lf 8855355989767643299894) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 137999044263958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1035953273856082082) (lf 6493920523659648335884) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309935) (lf 7453250308979743342630) (lf 3309935) (lf 3309935))) (node (node (lf 90068884532267569981440010) (lf 7896107289032050409536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062962225558880396) (lf 1130534359494672422) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856929871) (lf 6125012668180596998164) (lf 62129856929871) (lf 62129856929871)) (node (lf 100064887128118) (lf 909834889216999492) (lf 100064887128118) (lf 100064887128118))))) (node (node (node (node (lf 1204359) (lf 963880280748900424) (lf 7969885257028256448574) (lf 1204359)) (node (lf 1433647) (lf 7822338331533634011208) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1130534360165761072) (lf 16040845519) (lf 16040845519)) (node (lf 16175177905) (lf 6494019607249497178132) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433745) (lf 7822239228152575868956) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503480342) (lf 8486511196778003169364) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108007568621101254) (lf 84664140349448) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3285391) (lf 891820483057057814) (lf 3285391) (lf 3285391))) (node (node (lf 50029725442067) (lf 8412616112101741101100) (lf 50029725442067) (lf 50029725442067)) (node (lf 5570617411) (lf 16845832200) (lf 5570617411) (lf 5570617411)) (node (lf 53332690034775) (lf 909823886718533640) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178821) (lf 8191237162221244547104) (lf 3178821) (lf 3178821))) (node (node (lf 1008911880453079196) (lf 12214681654) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933703852101) (lf 1130500273828397082) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 6272586616372495335436) (lf 16040911015) (lf 16040911015)) (node (lf 3383707) (lf 882796791798988838) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 963886877818667092) (lf 1071964470836330564) (lf 2483134469)) (node (lf 12819226795) (lf 8265105225299742343240) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 1130512371275055172) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 909808493958610964) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 105563585773596) (lf 5435957261) (lf 5435957261)) (node (lf 34638576115755) (lf 8855464093750886432854) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709622509769) (lf 747682203089190920) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326223) (lf 6272613645666841002010) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 125355869110316) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 1130491476795719692) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 972881979022753800) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 972868784883023908) (lf 3391829) (lf 3391829))) (node (node (lf 1017911383730471075) (lf 963886874261880890) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 99739700883462732043010058) (lf 1130512368859136032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131956832239816) (lf 7453250294686092181516) (lf 131956832239816) (lf 131956832239816)) (node (lf 10470121500) (lf 7969849217236121141290) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 598025) (lf 14362402902) (lf 598025) (lf 598025)) (node (lf 106114751783085) (lf 8043735291414593568844) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785941) (lf 1130534362850115672) (lf 121510330785941) (lf 121510330785941)) (node (lf 2105529) (lf 91262015537174) (lf 2105529) (lf 2105529))) (node (node (lf 12013756563) (lf 954848890023739420) (lf 12013756563) (lf 12013756563)) (node (lf 96111964126363120197550110) (lf 125359358771296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584816600607743361050) (lf 91262015537160) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227943) (lf 999900282681540634) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 105565330604086) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167502018) (lf 1130491477332590612) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191840) (lf 1071967769371164680) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375461) (lf 130854232637476) (lf 3375461) (lf 3375461))) (node (node (lf 2617548809) (lf 1035951066443415610) (lf 2617548809) (lf 2617548809)) (node (lf 42336231399437) (lf 138003608223780) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 909804095912099852) (lf 7315693645) (lf 7315693645)) (node (lf 864791193073483830) (lf 891809488611885104) (lf 864791193073483830) (lf 864791193073483830)))) (node (node (node (lf 112710479126669) (lf 1106026) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466515) (lf 123158993305676) (lf 1466515) (lf 1466515)) (node (lf 52232641470487) (lf 972854491231649800) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056429) (lf 101166881308694) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546408279781031942) (lf 8855256905078282829868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389105) (lf 137999045009434) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321693) (lf 891803990382395400) (lf 6510321693) (lf 6510321693)) (node (lf 3391803) (lf 7969786161343779700768) (lf 3391803) (lf 3391803))) (node (node (lf 999903581619609754) (lf 8412670160794827784246) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 118211393151171) (lf 138000118136854) (lf 118211393151171) (lf 118211393151171)) (node (lf 13134604257418382426148) (lf 7305577262904345001996) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3457393) (lf 7453277330577507614758) (lf 3457393) (lf 3457393))) (node (node (lf 94569476931722) (lf 109964048269376) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 1130511270018580522) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 693635711844433940) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 109960491499578) (lf 108863999836230) (lf 109960491499578) (lf 109960491499578)))))))
set_option maxRecDepth 524288 in
private def p32732 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44660658bf0a0bf18b433d905f0f09445e2fa8ad68dbb1b7488ac78f0dd5444e0cb8314a223025c03b910f8d6a1e34354510d808e023a885c40d08223122351c729012e1a8c35f469d8d3a442635c8096a20f1e24392510580a601545f651038296066a4f5c1ed13d5440633e863b0c5e0ab418a82e8a1ff0c742418376a1fb00ac1004c0d851a303417450fba1b22ee2606c301181943e6337840d0822223e60a909118251a6e8488c4c8007000c87190d30d2e1a6c4478bfaa1db101c6024b4b81a6035c3708b9c911f223c34b80030d36438c8768b4a84bb097404b50ed840e24e633f867d0c4630a4308894a911f1a5c0018c0d0d37438c869824300ae1a0433782a512660bc40e980a3016205740be8179005e06940ab83d721da1a6c5dc8b9f16922f445fc8c1d182a04ec26b8209111d1a6e02890f912721a6c1028207168124e6028893917b543e634081570cde2d1c5e78b9d176e300c604820b0276135c44750ed8146434c8768b7e8deb1e2436146a18d861e2435c425d8d7a097435086f4a1ef43d45d7816f16ed43d60b3816b172143c62e48b8aa1af018c0328b9c985f2e7c0b38b80963f01a40a590c48007000c12180570c7630bc0e947cb890603fa001c67f048601a487582170d2e19bc00c802b005e1b8458f809d016205740be8175011e022c1eb83d9026e1f2c01586e1034a19fc12190eb042e019411690f100a2000c49c8b9f183a305406b841309ae17241e190d7024d43ce3ba86d09273078c1028b270d3708b4032866f081a172449c81f30dd61a6c35b8097018e2e5426b8bc880072f445cb8bb317be2f6c06b80c700052c7e12182f1054a2f4c60681e3163d43c633f824321d6085c87690ef85e20a945c150ed80561b84017866f016205f41eb8b8116f62ddc5c58b91040a172426b89388f971f2c5bf4c2f854a0a125ebcbd7162e0e5c5ec47cb976e2fe45ce8c091806031c113806301ae000e20984d700051a5e33f87cb0d2e01a48728243185e085c875c1b5040130be87290e7185d43a62c58376a1cf0bfc15282e8a1cb2f845fb81df166543660a290ce8d2f1a5c05190d88d2f1f2c33f8697043543663e590e30472436417650cd8f1e1b3a34bcb590f96438c86d8bcb0176433411c8061040619bc1008be1005600bc01f86e1176204ec03a86a90d2e1b3487282ed016205f41eb8c611726315c06b84d7024d43963e590d921c719fc10e50e183c22fda836c3d90cde42441f58c4f188e317402a840306320e4c86e8c61082e14d429c853b08ea41b286fc78d0e414376201805502d6025c35a86b90d2e1a7439b8725085e147c1b847318d9e1a7e3c786b68007049c36786d10d361a7c35b8731012e000c1df50db82ea08e418182ec8f971f2c61750d78da21dd439850cb812e432c36c50cf8cde01ac09850c7a18e04ec0348b58a17f18ec3178057055a42fa864c09d04d924ce0ba830105d91b860bc90b88d8b1b143ba86e08f97433c86482b10f96434c60582ed013a09b449950cf8f96434c6058239126543263e590d318160ba417f8933983e08145f047cb8f96432461782b112660bc2864c7cb12660bb23e5d0d70f9524ce121823917ee307c0ee8be08f9719bc3e687cb219e434c60586390c5e02740be817902ea31845c98bb101ae432462b9091189e12842418932a1af19bc31c862f02fa05e46308b931762135c62b909121ae313a86cc2ff185d435e2508483126d434e03690d28dc71a8437147718f2a1dc286ac6e3012e1a8435e50d3847e07f2867d0cf1762059c5c950d186020ba2867d0cd17960574337806b0262050c5ba8b9302062cca866c1611725432e3c686b4a1932ec45e590c72186018c33784d71272241c0f781270d9e1a6c35b809701923172863c137027204ec5ba8b59218b011404550c38cde103c20590c1989e424462b50bf815202ac17850bd83c62f8285dc09d0eff027c17846a58d4a1dfa85cc66f05d701ac09a42e985d602bc17450b7869e42d628a846aa16712f433250b1836e06e4321414182420502857c6530566199238cc6530d1e0ad433247118e320bea353c6a70e2142ae21f84bd215542b621f8517215703bc23650a98e221bde3cf86f6a14f02cc29b50a58a161a2236ac6d50e831e2c3a050a39a4e342c1618cc28e9b1e7c3a650a181a209b284fc73d0e931e7c3a4509d84d6098c05a509b805600b42bb50998a3201fc0ca815683f308fc0fc5097847a07ea84ac647094e10e422b50938d0a14440cf819d02ea0c3a848c06f082a0cac1eb508f8b32190a846c09d014214d2845c0a101620672844c059071219541c350878e4e42163ba86c4a107016420a9081871216862cc85a10c8541fe05380ad006141f633d87630f161e5a83dc059082a0e1a83cc41f0169114606e8450a0ef14441fc507582ee14c2839c4010865068e28883fc833f068c04e819ea0e317bc344506f81a20c1c139506d86e210bc835c7210f1a1cda24fc23b0c11126624f86330931153e59384d7166114ce0bb819b033a1a542a786888a5f14cc058852ea0d3190414250678cf60be43c987950e2541962f7863920c71464344506189b619ec3a6905f8f3e1e423b0c7950ec141762f7905b8a221a22222c443088a00c282cc66d04f20b6c16682c6a0af13cc335851f087a136a0f2c1cd03c9) (ReplayFast.packedGroup 6 0x47262c581d4a38705ec5c891a702f22e148d88b7d230a2dfc115817316f203040ae804f00ca025c35d87750e16470c5c082f705c5471e2a18434a38b0b8c30682f304e5470e0bd8b91234e05e45c291b116fa46145bf822b02e62de4060815d009e019404b86bb0eea1c2c08d89390162027405780a30cde19fc8e08b930b920b8c5c582f307a60f5c136802d0436022409951c1816202bc8dfc59f0c152f460ef8bd0a37b104c86151b98cde262a8d8c17303be05ec8d881790c7618bc0e182af237146ee5e09091177d46e65d986810cfa2f7c5ee85610a86264a8dbc6bb236b1dd438551b3818203145e151b182f246a414991af83be2f528d6c2f32357080c13651a983be2dea8d3c66f0816103c5c59091171146960838bbca297102c202840f2295468e60782931701446611c91188d3f004404b869f0d311bbe3aa86eea343186c301519ba3362ec28cfc3d717b546763c7870905c9466e1618c0aa3330b0c17251978e1e1ca28cac2ff2327186c139420f80d2083c0fe51918476463e30d8606a31b443c04b518ba2b22f928c4c6b7012d1cc616180970e6204925e7d185179d461e5fc82c3181d46160368bc6a30718ec14250eb820643aa8c0c2c302492d9e0818b66a2ff0b0c0f8517b8a3e2b7a8bac17922cb08e4176413180d61a04337823704da02740678131217203640ad51638222042c5ad515d85a6093c17e493996ba01ac337863b127205cc09881430511432e11a820092730b7486582b112711bfe3ca86fea2b71dd437650f780d619bc0988681217203640ad807121ed24e65ae82dd0c7618bc49c82aaa1ef43dc5ad90eb821a2de2865cb5d05ba01ac337863b0c5e19fc865915b021a041c5ad916521d62e028adc06b0cde18ec317867f17722de40818b5f22ae43ae0a480d9055e04d411b809d21d6086c13650cb83c62ecc0838b7a96bb2c4c8ba8b1316ba456c5ae82dd0c7618bc5d6c2b105552d765d6916300b601745d1805f009e432c5ae8b7722ba041c11b8b9501a209cc136860d040645ec0d0819b0a76154c09b814b17562ebc59e8405086a018403a873b22fb1c3c359517b96ee05b43178639014605dc8758baf173a435c115917b174e12842418ac6a2f7015c33790911752102c04b86b70d7a1e3c3aa86eb0eee07cc0d281d50b1616a42ff8bb0a2c7436c5ca810716ed2eb68b18baca2ef2e648b7c1df172d1ac637787550d61458e0858b76a19703948b74bc7836a08f41004949872e2e9243fc23703a50b768b7916313e219bc8bb806b0292036409990b9026e050c057815d02f60b744a4810700be267c43f862f0c7203f41498ac714b22ed4250837d03b1252633f8b0d133e0a4c58c90eb162e2c6c10d820912910b768bd8bc716762de45c88b1100c202ec027805f05ba2b1c52c84bf15d2150c5c642dd8dfa267c33782dd15ae147c29190cb031545ee8bc8b7902262c428bcc10b02122c525e3cb8f178e041c5975177a2c61bf48af8b771626041c5d08b95060e45d65cf917383c62e5a8b8c2ff05d145be31d8288a26f44dc5f2516b8b4a07623a7c7950e9d458e8b58a1b110218ec8b1828901ca45bc5d1830122ca2e540838b12a2df19bc06c915702662e140a18bbd020e2c828b1c63b22c630828b6c25905f145ae4cf82f305d230845c28ba30c5e18e48b5851d01fa2b1c331849aa2d701ac3378c3b02f604d406c8b6902062c828b4c6bd012d459e0728286a2cb2ddc8ab8b5a8e7f1e5439f5163850e455c5d0516187ae30d237ec2f30dfa27c24f7c61113dd457e37e89a6a2bb2e645d1863b0c5e2ddc15782930dfa255a8adc2ff17411bf64cf82db14351a9e17c86a70df9452e8938c34a26730d42068c3ca20301ac880511982f20bc2880c1ff03fa00ac05790b8829301ac33780d9029204ca58fc0cd163d43de083810316be436459c4939a2ae0a1a370cb9d0b922ea212ec25d0d2e4464125893884bb446412e8be703ba2f4a2a7c54f162509761239101223242fc869859f0c06182c0ea860d07fe107c01586e121ae43dc17682f3170601445fd8c290442032c12e5101848e4464869824b0cfa02c40ae817902fa05d430590d7062a44042d482e9051a245c6118c2d081e093412b8b831742120c898c0d70d412d2e110822317c51f2e0288c0918022d2c0b787caa23344f488c82a52265446689e824b226e452c12389332246434c86b866f05d20bc417980b102fa182c303860d0b3e2df45f1911917ea0144110825d081e102c898514b849644dc1238179229545660f18bcca2af03643705155813a028c8625153a2a6455459c81391679455609f813b16b9454e5af8b95027a2cfa8a8c6030c1618341ff825ca297452c1785123a2462ddc0af8b78a29f2edc0b08b7ea29b025c34f86eaa2970ac41765149a12231428a3c66f180642446005145835616440e751438f121b7a8a0cb7f16c6040c58d513f818602f4586513d83ba078458b513b8416081c5e751398cde2c9c8488b24a26f000c89951358b922fba899cbcd03c62c62898cbef21222fb2897c40717e11a8602880970d4203fa896c0cb012d44ae3cf86fca25302c417851278cde44968488c4a818f031c0618b14a24705840b38b94a24318ec317817512660ab4178511f97de1644624511d8f1e1aaa88dc66f17322ea42c89091174d)) (q (ReplayFast.packedGroup 6 0x1c9435b878f0dd60e5c18c83730b1607540ec81a5051a07c48d682dea42300640ea520f97222dcc5ab80d7027a0492906c6390a3a18bc1b584a10cde276c4e884d7240f120c5c551d78a42461487591d1927247363708bb0a38317241e251bb8a4246148cfc10716fd45ce0ae817716fe302424184d70a4d45be11591d0a2971ae43c48725062e00bc027839723920dca876d20b218710442018c5ca17b0f5c6014bcf979a30ec0ba8bc89773439c61645c5a1ce2e0a14bc521052e171460791c1000517162909185052e2fe48758b9f058602c4057866f0b8a304c8488c150b52307c4a4c5c913e11bf616b905e877b08ac161800d001e04ac1de81f68b8b43ac14b8b9f0a4246145fc82c30b8a2ee40838b808bef00bc0e945c586d618bc31c8177170212848e18c1c852f14848e085f721d614848c290d7009e19bc0019205229617dc85e82f5052d121616189a885eb10342e24297a1d614848c290d7000648140ae804f012e1aec3ba870b052e0b8417a81e3179d0bd687582c322e50a5e2909185000648142fb90eb21ae057405880a3009e19bc8cf829717622f2c8cd81771726318406b90c3012e1adc35c878f0f121b3c392812b09ae315c84883d7189e0c5c192848306e20e5c6234297809e43ac29085f700064614902919f05ea435c0ae80b1014619bc37e84850b8617242e385c5012e1ae43c48725052e45bc5d4909107ae2ddc5d38317064a120c4a483708b8b19bc8dd8413240d0a5e161866f13b617dc8758521230a435c0ae804f0c5e199c31c80970d6e1ae435d878f0f121dd436787250e160b9414685c521da05dc14b80d7024a13e414884d5087a475c62a50eda30a19fc5d98217040a243214bc521239a2e2a148c2970522417a2e2c0b1014619bc31b867f0c8a2c2c4f383d307ae17061a58588890b435c0ae866f0c5e199c31c8bb7173a2c148768177012e2dfc60486b70d721aec06b878f0f121dd436786c30ea611fc60191472122120c25080ff05b6274223fc0d709ae17142e0812b024e149429382c109fe121423f905e8dfb435c0ae866f16ba1bf4146920d176e43b40bb8b7f1812035c350848315ae135c8a3520d858627c2903c41102ee1a6a8f8d09118a9467e8c290d70cde452e5e68ba3187a2ff461d8b8501ae47c4874c15d2296025c35c87890e4a19bc61a90e921220a34619916189061a828afc521230a2ff487590d70162028c027866f007206a400881f3062e17248b045f7a42209649068521016202bc30380030cfa0604189921104a6461490290eb0cfe483c2fb8bb11816085c90345f78a4202c405780a9014619bc0f185f703a62f3c8af802f0b92467a2fbd0eb0a42461486b815d009e17dc04b86bb0eea1c2c14682e28bef17dc50d5213849e2872908c521016202bc9068607000619f40c08313143a0bdc907c1e317a9483633e867f2416188a885d10b189e102462b520ba3821482904c6b5012d481e17b82c3120548168f2822517f9480e2ce8c12a40347b45cf51ff873610d28fec2c313a547ee8fd823104662fa28fdcbf7045e30f28fccbf703be2f828f4d1e917e91a6e34d8c54a3ef2e640f08b9ea3eb077c5a051cb8b22472a14ac59117e10a3e14a828f20bd47ce2e489d6a3e3135c8f7c5c915ad148629091a9a3522df28f6c0b1015e463a8f5c0af014606940d5820116fd46ee337840d082246ea8dbd1b7012d479e2e48bfc979b05dc0be8bbc8a4314845e68107015e077c5ea9121176514865e681070c7618bc16c82af0a42479c8f4c1df17bd479e0bb81df1765478e0d582c32373080c0f8516f975e05dc5ca4521852608bc8b782d921d614740bf91b902ba19bc317863900c6035c26b895b0242229c0c789930a3e14844c486a1094203148a44bcd820e43ac05880af014619bc31d862f0c722e645da912102ee0abc5f48bf5179a478426b8bef21220f5c5f684a1005e120c1008be3058627428f0c66f23720b6c4ed51df8cde28325e6c107176a05dc5fa80af22422fa431d862f055e43ac5cc866f0c722f345f182c312b6276c26b8bef01fa475e84884a113a12f360838bb502ee2fd405790eb173202c4051866f040200bc1eb8bcd17de135c5068be7060e475a8ecc1df17a5475623a853b0a5d46c62c5860aa34f048447c516fa2de43ae0b991b1234e47648d3817302f602c4057918523be214c8ea90ea90a71a04337862f0cfa18e40328067176e300c8a39091090612842b08c050a86214a875d185234e05cc8758107176d43ae8d3817302f20574051804f0cde47848758107177a478c5af822b006a036404b81330d6a04dc3c686a900ea08245d951e58456088460751e3967e05245af51e182e646ca8efd1a702e605ec8eec1071791476e05880af081210346268c610b5316a430551d9820e2ed28ebc1e317c947562098405081e430c8e9c60b0b52312a8e8c23318152f5e05880a3009e19bc5ed909107ae2f6418b832509062f5c1b850e9816202bc05480a30cde30d484883d7186600bc18b848321d2076a8e7c1071781470e24189d0a34f46c408d893902e605ec0bc815d009e2df45bc8b851722461406091a716fe019411580970d721e2439291c3051a47345c585c923822e4a8e6c0b1015e02a4051804f0cde42441eb8b89005e0c5c19281db170e162c8e5c39706e5) (ReplayFast.packedGroup 6 0x13544f882e105ca170c2e382d50521457e1618948a2972e4426b8b8a96b7318426b8b868bef46142e282c30cde313426b8c4905ca0f5c14685f685eb047429080b1015e19bc8a5817d17762d6c86090910b52457c08382f4a2bf2e4c2068b8aa1d3461460085a922bd2eee5dd822b045a30cc2d48c3c977746145fe8c010b5245ba5adcb5b229605f408e90eb0a42461486b815d016202bc027866f012e1adc3c786cf0dd643a484885a923762eec092800b01ae07dc8788b929777452c8dd817d05862eec5de50e99712300461980d723012d6e5ad920b21d20bd617a8bcaa1d304748cf8407081a449c874519f970e100462e515fa28e10346054b5ba29605f4290918524162d6c5e6d16f241d2d6e8a5920b024204dc08e90eb0a42461486b815d013a028c027866f012e1adc3c786cf0dd61cbc8dd915321222d6c5e58bcd17820ef42e483c103ea0f64039820301222cfa5adc121026e43ac290918521ae04e409d810724522d6a8a9c137177e04e409d8b6d16a245548dc8bd8a297452c8ee8b90a29719bc26b90c1212243b65e090e9820e2e2a860c11d177e041c5c44bdf816202bc3378bdf237a31348ed91f097bf16a4626840518952e1e33790c0969f19bc6198c3b2122135c61a45c5a28e135c604411da1d614848c290d702ba013c90590ed023a2ec45ce9153045a025a08ec66f0b8a04744ed8b4f22961714876920b21d614848c290d702ba013c5c3919f012d2f3e06b8b7e970f2e1c2e2cb4f24160dac29091850cde18bc31c818102ea05dc5e78bfd187a43a45c284a1090630d42e484d7156d047608e8b4f21da482c8758521230a435c0ae804f22be171404b921906d619bc3178639094205fc5ef86968b8b2d3c14b90eb0a42461486b815d0d6e1e3c367812701ae17145c2515f969e43b490590eb0a42461486b815d009e457c04b919f243305f4907cbfd045a30f28cfc521230a43ac0bf8697045a45ce8cf8bb6a2bf2d3c5c3914b82fa2f345ddc10717092e1e14b852121d605fc8738bbb020e43b429080b1015e02a4051866f1722135c5c583d722960c945c350e9a1d614848c290d721da05740278b4f241630f45fe822d012e02c405780a9014619bc5afc3d722960c94618411d969e482c1b590eb0a42461486b804f0cde18bc31c8121023a2d7c0c0817502ee2f3c5c284a117fa30f4241822d156e17248744bdf845a2f565bf8c091707120c55c4b5f96be0a5c2908b7ba1ce2eec0838b8296bf04dc5a790ed241643ac290918521ae05740278bfd187a2ef411681390276025c5b48b4d0d6e45543c78bd504061a64375915e969f43b490590eb0a42461486b815d009e45bc04b86b70d721aec3c787890eea1b3c37587250ea6454c5af817717ae2d3c5ef81252432002c06a80d703e22d6c1018b1f16f6082459d4bdf82ee14848c280b10146013c33782c322e630145bf8c0918060e6c24183d7062e0dc25ebc66f13b60b0c5bf8c090906149a5a7c13721d614848c290d721da0574027920b22de025c8a98b5f02ee1ae43c487250d6e1e3c37586cf024248645a78bdf241e487410181f117ae06a45bd521d8162027405186810cde19fc04580910036011c1eb83f2a41f18e4317836b0942483c8e18b3aa35b0a341724bdf8c7218bc1b584a100e204f490791c316b52d3e05480af013a057429090eb230a435c14b90ed241645bc027809722a62d7c0bb9219235a1ae43c487250d6e1e3c37580b101461a04337867f244a487c914922117ae080c8aa8b4f243a0fe25ebd0eb0a42461486b81f103ea06a45f08bdf0b922f5a912c0af0a420a5c90590eb230a435c876815d009e45bc04b915316be027433f8071043648940c8826ca44b43ac290918521ae43b40ae804f241645bc04b915316be1aec3ba870b033e0bcc17052198c7218bc1b584a116fe470c6045153a1da482c29090eb016202bc05480a30cde475c1eb914b064a2e925afc521230a454c5af90eb0a42461486b90ed02ba013c905916f012e1adc3c786eb0d9e0b0c092800d0016035c0f8820324320e6c5c651bb8a4246148a9d1bb176d2dae1ec83d296bf43ac290918521ae43b40ae804f241645bc04b86b70f1e1bac3678297013a02bc05480a3026e2d7c912915324560b0c8d6812b001603540f88b6b0406011c045522b976e04e45b1522596be04dc8758521230a435c876815d009e482c8b780970d6e1e3c37586cf013a028c91582c302564894006800b243e07c4101808b24320e6c5aa522b826e43ac290918521ae43b40ae804f241645bc04b86b50f1a1cdc04e80a3180a2edc1cd813b168e011404683d9030a10ba913c3d9085d2d7e290918521d6435c905916f21da057402780970d6e1e3c3758121244a04dc913922b16f2040c5af522b8272041c5ad5227a1d614848c290d72452041c59f8bb7244e2eca914cb7f16762dec913d155237306a48dc522582762edc5d981a9041207c2911c54313c94886058809d014619bc1e9808d16a6135c5ab521f8a424614905916f21da0a5c87590d702ba027405780a9009201145a391ad169d487619283d6a437120482f5219a1d614848c290d721da0574027920b22de025c35d87750e161ae43c48725052e027405780a906e6485e2c5921583b209b414682f305bd46b602780970d761dd438586b90f12))) (q (q (ReplayFast.packedGroup 6 0x30740f08bf4a3b7182c2c5807f18aa47c461d91db23d2470e200804f063a470a8f8c60b0b1610040628063009e08ac04b86b70d721e3c3c486cf0dd61c941de91d723d3167462651d7809e470e1cd8372a21b01fc8e1401d80fe315462d80a70142107462691d7187646cc60490f5023a0bb41cd807f18aa0c7420080c5003a018c02791db06e6162c301860d221a088460e91dd85fe30b2886c401012e1ad435b878d0f1e1cdc375910ca3b7315420080c500c6013c39287890d72025c1108c1d21b62f24083914aa3af01fc20e8c4d07360c7405080a70802031400e8063009e05a48d98c090456025c35a86b70d721e343c787890e6e1bac39283730b16180c306910d88620f641dd83db07ba07d46228b5704064432608c04f081e1a746084b49818602e45a44c11809e1c941b9839717d6078460850bd87a60f5c1ec8317233d01fe03f82450476087c05980a509ae19bc040909107a60f5c1ec8317217944ce0b58063009e0314202919f012e30fc35a83a10f1a42fe39b8430919b2fc4402c1e1182d02068e48c1480ff01fc00e811d0d0219bc33f88cd2266181c305880500de42441e983d700460c9405a83fd0102033c2d991db136a0e6c620c39718812016899860b0c0e007403f84d7023a1a0433e8c3518a20bb48eb90db217e15845e085431009475e60a859f239307845f750bfa13a0bfc85f5133803a135c20e8419241a3122466c4d7023a19bc46686070c1644cc03783d323760f5c1ec8c0517fa451c011831705da42748cf8bf90b3e2d2a899c11d186a300c176806d178e07f45f7826703c23052466c0a708321484601407f823a1a04337867f00fe08ac466806f212210641e983d70c160f640118317064a44cc05a48cd80fe08ac26b816b003a018c027914b18a2035c0628405012e1ad435b86b90f1a1e3c3c487370d9e1bac39286df024a2334303860b0c1a162c5a98c490b522fbc14981ab039d23366288405014e02b4050841d18920e6c49988cd03e101fe26b866f21d601fc037841900460f5a899c3fd019e167c85ed0bd21bb2fb4862c1e1182542f68cf8bdd97ba077c5f84b53880a0314027839b086a147c1ba4933809e069400781ab06e647245f748cd826e1a0433f8203119a022c048804707e52336340867f07f22d4c03989bc852f04dc05080a7027204ec5b790c516a501fe26b90eb237644cc8a3401d803a01fc12391d7187501fe5c891d71876041c5e489331859007600e80630cde0a5c037841907a60f5c1ec831700fe087c1238c3721ba2d3a03fc67f052e01bc337841907a61a041eb832507fa0c5c01183d92376424400e811d0c0e182c05a80cd0102033c03f85b322e6476c4668bdd186e42f460b51db969e2f6460990bd840a097214bc01d09ae452c61a8247020e2f044998c24803b135c33782c3052e008400e8023015602b410090bca3af0b0c60491c380da46ce5e391e8919b04841cd919f03de233214bc4d7058646cc2e2806d178e0a5c8ddc06d04820804017866f08320f5a8d9c2c3226546961208c04a267135c08e86810cde19fc875806f08320f4c1eb83d9005e0c5c19283fd2266467c60282410401467e03190dd818a0e6c86e5133843e089405a8201019e2fe2875cc03218301b4290cbc7052f2fbc148c1df17b50476875811d018a2eac14b866f13b60a440ba811d018a14841618c368a43148408e80c517bf46146024297852e0474062912718a20a4426b811d018a05dc62d4bd598c2120c5c94bcf8c7218bc1b584a10cde2f5214bc639052205dc317836b094205d408e80c50a4246146028b8d186e0b0c8e18c5a852346cc08ec52121d602c4057866f023a0a445d390910b52475a148c11d21d614848c290d702ba02c4057804f05220a5c0ba817717762f7c04b86b70d761e3c3ba86cf0dd61cbc3a991330b524304093919f179d4306337913321224694860915301ae04ac16191b9a3de30d2860cb93218230f28d2c66f0cce2c145fe914716fe302460580d702562b5c168847ea2672e246008c332183035c1e1c2c302550a5e148811d21d614848c290d702ba02c4057804f0cde0a5c0be8bbb24160f0c86090912376467c367878f0d6e44cc04b519f824e04a406b82c317090f0e905829702fa0a4408e866f23760f0c8cf90912267431c899519f989e442c5adc407224d0f0e8dd920b015e02c4290811d052e05f45dd829121d6461486b815d013a013c33780970d6e1e3c36786eb0e5e2d6c1e1909122a6035c09582c32349454e5c28b8b077a47021e1cc330586454a14bc521230a0f0c90580af016204745dd8697045a0a5c2fbd0e717f50f0e9058521052e04745ef829121d6461486b815d009e025c5bd86bb0eea1d4c35b878f0e5e1bac36790d702ba19bc1e18129024e00342fb82c3186630f484891c1186917de35d87750ea62edc60485250a8630121e1c15d013a028c33781370bee2d6c8c08c33177a424409c813b186a2da45a685c9008a0f0c1ec808ca30319bc863c2c313b52d6e5e58c3d218e0b0c101812b001607c22fbcbb71812061429242f58d7e025a148c11d21d614848c290d702ba02c405780a90146013c33782f502ea05dc5a78bbb0b8a2f7c16180970d6e1aec3c787750d9e1c2c90585f721222d6c8a5829101ae0492148c2c30cce13e48af8c551616) (ReplayFast.packedGroup 6 0x8e486e8c110b2244da3c3c01d0d3a013c5a78be9239630c22e2c06f0cde02cc1eb8325062e0f4c1ec821f0c5e424431b85ad237a05ac031804f0586171404b80c5224e317414a89ec8b8b087c31786370b5a05ac35d87750e16171417289ed13e217d489981cd17e1171635d87750e1618bc31b85ad0b8a2fda190c78706422f8606080c3018a30dc60b8b07a1b62f0a190c521003a1e1c34e822d0c5e19bc03f90910c6e16b48de816b00c6013c04b86b90f121b7c8ed90dd17c246f4031816b0d3a08b402780970d7a1d543bb86b90f121c9435a878d0e6e134426a8667241e16445a989ed0bfe07842e882c5057a2c1c190520fa26e2fa28edc01d237a018c0b585210f0e1a74116804f012e1ae43c486df0d6a1e3439b862f0cde01fc84886370b5a1a0433e920f23b627b44f885f524362efe61990db177e1584911521b873616448e38be921b62ed28edc06302d608b4027809709a2135409082c5057a476c905521998660bb417f8c22a41f2f8462551db8d6a1e3436c811d23b62026619880921b6150c5df520b823a41b65f4906d05d9476e35e87550eee1ae43c486df0e4a08b408e804f0cce06ac2c891f1039e2c2485ec28d05e12f86116811d009e2fc461b81ab0b220bc414681ce901330cc17690db05e6062c5df4787803a18bc337807f212218dc2d6852102d6018c161822b17c227b440480c50f0d20264f8862f0cde424431b85ad13da17d44f9867d0cfe188c8de804f012e1ad435d878d0eea1cdc38582e505c20bcc337880900de0474340867f217a0f4c1eb80b522d70c9406783fca17b18bc33790910c6e16b44f691bd014245ac2c890bd17e145ae0e68beca17b27c42fa811d0b220e6c21a91c70a7606845da4be197c2031462e4be197ee08ac317866f212218dc2d691bd009e025c35d87750e1617164f681cd05c9148600e85210b8a46145fe800321b645ca2e2c5210b8a2f8411f8235187b2fa40f08c0e97c3171400e85210d3a01fc08e8be1187a47ec113823105da2f94836c2ff17cd30f6337806f040200bc1ea83d903fa080c31790910c6e16b48de816b00c6013c04b86b50f1a1aa48fa906d07d6083c8ed478797e21644625469d8d2e30f22e2c5210cde01fc848801d237a05ac031804f18162f8c5fe82310b8a2f8434e90bc8b8b00746058be30462171403f806f0cde02cc1e983d707b20c5c3c350bd8d860474178828d0f962dfa290c07f00de19bc29080b3043e0f4c1eb83d9062e45ac8c290bca2d701fc037866f0a4202cc1eb802f22d608d490581fea41b030c0628c16a4170074317866f00fe424431b85ad00de0f5c19283d3233e476e340867d0cfe0ff4311808923b604844f889ed0bea27ca8cfcbf703c2307a8b5c07f00de19bc29080b307ae0c5c1e983d9043e42f62e28787a33e3012290c07f003a2f8429091850b8a46148b7806f09a2135426b866f180a0b0405090bc85834614602839b237a018c0b5804f22de025c35d87750e161ad43c68737181619f433f82c105c6188c8b58bf885c746148b782e105e626d413985b305c50b068c28c05073646f4031816b009e45bc04b86bd0eaa1ddc35d87750e161ae43c487250d6a1e3439b8c0b160a199c33e867f05820aec8f8858b0b1a163c31687870f021dcc171862317f2184457d84310baa1732171c05700de19bc0ec81d5051a00bc17183d505e60f64139860d086147c62ff85fd0ba20c825f0c0c3017203146028c17041e2d52290c01d05b247ec317866f00fe424431b85ad00de46f40b58063009e19f433f80970d6a1e34354852117c207f41008203005e0f541ec91f1024227c44f685f513e6188c107906d23eb00d403c51f187b2080c02780970d6a1e34354862f0c6e16b433e867f00f641b410780890c46476e47d88f9239f17d447a506da3ea2d0a5f0c01d237a018c0b582d923f6013c04b86bd0eaa1ddc35c87890e4a18bc337807f212218dc2d684d109aa199c2e28b0517c6164457b89ed0bfa0b0415d85d1180a0c86027839b23ae0dd4190921a8a4301bc031811d0cde302c0fe8201040600bc1ea8be107b241b401c807916b10a3e62b86370c5e473a03fc01d09ae46f40b58063009e3144062807f043e025c35d87750e160a3c6018521186a090c11c80808a43135c6288c570cfa19fc1618521046e476a290c4d70a42315a8e7c5ad188b447c4f6428f814a2f1c11a808080ff135c62880c5003a315c26884d5237a05ac031811d009e01fc8608c03045a025c35b86bb0f1e1dd4375870b051e015c6228c350006436c8e7914a988b314462b867d0cfe0b0c40580b5188a03448edc623182a45ae30889f2988b3144340867d0ac2488c5e0428f823a2fbc1478c35221a0bb2147cbef035608b4585816b00c6199c16181f103ee0b8417285d705a6171c147407f89ae3144062801d18ae46f40b58063023a013c056842106d601fc601822d012e1aec3ba870b188a2d3c17882ed221a2fbc1528c24a21b078461282ff1829311626b8c57045a05ac16182e5051a45ac290c2c302d608b417284d717de0a4c8a5407f814e135c290401d8cde01fc00e806f212210641e983d7189a0f6418b8325188a0e5c62d910d08060314303860b0c1a162c218906b23ad007603f801d221b08ec12291e8803b01fc62d801d221a302487a91daa3d3)) (q (ReplayFast.packedGroup 6 0x1bac36786b50f1a1cdc161801d077a47548c5823b18b9475608e804f0cde0e6c5f58371077611d40fb85390356107c5fb518b823a013c33790c30a7211d41bb858b0c163172861c41f18b92fae027866f07360dc48ea842e900b05a400e8063100a0edc5f5918b2376430c5adcb5b170d462e1db9147080630125f5c66f023a105c29c847500de0f5c1928317005e424416c804f23162f1c8dd820123f608d404b86b90f121c948cf90dd009e0dc41bb83970b222faa8c5c66f023a105c29a853b00de0f5c192831707a60f641db914717fe462c1cb87210f1a1cdc2178c04900b47744028407081a3142402d1dd046605a400e8063023a013c33780970d6a1ae435d878d0f121dd439b87250e1620148c28c031836300420d8b7f0a72123c8e2c10b180d306e8c2804f0cde0c748c58c1b180a2fe4308839b086a47541b8518b823a013c337853908ea0dc41cd8c04983708dc18e918500ae08cc027866f014230141cd91c306e2162c23a852f0a76076421a828d238920168ee823302d200748ed811f100a007460d8bf3823a19bc5f6841b16fa14e4247810b17e5306e08e866f231602cc29c90c5091e078460d810b1701462e036811d0d0219bc33e867f03fa0804010821d218a106c29c8535016a123c0668564900b08cc0b482e18102018c8c5804f012e1ae43c487250b22470c402411f80da018c0278097003a047411a820f03fa08041018021034a047c5ed82e118912f6e340866f0cfa106c29c8535016a123c5a0c0d10ac90b8635b878f0d321ad43c686a900c6013c5ec8b5100720b8208fc063009e025c35b878f0d321ad43c686a9168200e40ef8bef16860c7408f4b418d6e1e3c34c86b50f1a1aa4031804f17b62d0418e8035023f047c03a51db8466018c0b4804f012e1ae43c48725023a19bc6018be323e2300420d91db16fd47c62c891c31809477600e8b092359476e29c80d7052611d435051cb873631728d6cc0b00da2f1c8fc4b09883e2c248d2c245237d2c2620f83b917722c246088b4f22672f8c0f08bf898232efc624840118952efe204840318a12ee6112822f17c92c2608e83b902d2018c02780970d721e243928b0921ba19bc20f853908ea05a40318b4f17c60c845bf4b4f848216743054b098cde047420f853908ea013c875831d06ee0dc42c5839b234a182a1dcc41f23210c8606b807f85261a8200ec01d00fe0c845a784d118760ee458444d19772018c0b482c309a12ee60628c5a89a331842688c1d18b62d4e33e867f0c22188c4f944d18cde42442688c61189a1044116804f012e1ad43c686b90f121c9436f8b5300ae1aec3ba870b0e6e08dc62d8bb923ae162c8d681d8977308dc037866f062e0f5c05082e296a731841168c4d009e2fd40d58591039e0a4c5c84b4f80fe0c845a78c0889a319bc84884d118992d3e03791b289a30e6c62d4321803a01fc6308c550642030406180b9179230745ab90db1876083c26845218b5a16444f4420f846a083a190c01d00fe31541908c3b0a422c265fa8bb90005148603f83b98772047411c91dd05d90c8600e807f18c20c848c284d1a2be3022190c01d00fe3184206806302d2013c11980970d6e1e3c3758bf5064230242e482c3035607da190c07f17ea0074630840d00c605a40278233012e0c841dcc1e118390c8603686b70f1e1a6435a878d0d5201fc031804f046a083c0fe820116ae080c0d2803505c347d403a83b9023f047c008407f803a01fc290832105c2134406080c5186e2c1c00144d18a42007403f832105c21a7411691bd02d6018c02780970d6a1ae435e878d0f121d5439b87250eee13440018c0f169e30dc2fdc6110db217ea268c01d237a018c0b5852100fe0c84170869d045a013c04b86b90f121c9435a878d0e6e1344580866f21221a0433e89f1177e1b66037804f0cde0e6c26a85f5161113561cd806f009e19bc8e544d180c605ac11684d109aa048416282bd0db22c0661b8809a1ce30a236cc237009e025c35a878d0db219bc848811d1012013c04b86b50f1a1cdc35c87890e4a08dc037866f07362c042c7858d0c1e2c2621a84310a3e0f641b8831707a9183e31786670cfa17d43078a5920be191c5848ab321ce13243324b018736013c04b86b50f1a1b6435c87890e4a1af43aa87770cce1e1c8f8837505e62c2428f818b21b62c02170c16b00c60b0c5a98237241a2d4c11b822b237a013c04b91330d6a1ae435d878d0f121dd439b87250e160b825a9c05d045607ac8de804f012e1ad435c86bb0f1a1e243ba87370e4a1c2c5a9913305c30b848ed867d0cfe188c6088c16a3b727c4337909100de46f4027867d0cfe188c4f985f50c22304c1cd91cba3ae0dd418b851f244e0f52899d1bd0456013c04b86bb0eea1c2c33e867f183e188c1708c1184b227ca5a9d1bd009e025c35e87550eee1aec3ba870b00ae304417282e1051a0bcc5a9867f0bfa183413980cf043609ba608d1bd009e025c35d87750e16015c3379091189e317417282e1051a0bcc3c38b538b1607623c3c04f012e1ae43c487250d6a1e3439b806f0cde475c5a983170c1a0f5c2e2c0a104e50c86290807f003a0c842e287870186031461b8239182d1e1e00e807f0a420c842e2869d00de19bc05983d7064a0c5c10f9091237a05ac031804f012e1ae43c487250f0e) (q (ReplayFast.packedGroup 6 0x1ad435c878d0f121cdc392842f06e20dd41ec8317079a447a26cc39b0362047c8c8869d082219bc00e811d0a6a14ec29c847500c6013c18e83710e421c943c687890e6e1ae421783bb13e20af60918097043e08c4905411f8362007420d841f023e30cc15e8c130006134e0f08bec857b047405981b1003a106c90c811f8362007420f811f186e0af460b8003058b07845f842bd823a02cc0d8811f186e0bb417f8c28823f06c400e841f0d3a105c33e867f023e0af431182c5000630d460785c90c222bea162c01d083e0af440241b38d721e2439286b50f1a1cdc1cd804f0cde0c748e183710b2211d45f2852f0c2206ca15ec1b1003a105c49982bd186a439c61242bd857a06c400e841f0d3a252408f42bd803a105c0d882bd186a436c87642bd87fe018c0d8801d083e1a7408f822d009e048c04b86b90f121c9435a878d0e6e0af41628933073619bc26c84d3063a470c1b8858d0b1e11d4297853b0c1e10d2499c1b1003a047c20b80b3023a24cc4f48c3505da0bfc61249e9803a107c317841b0c6e16b40d8869d016604742e489e90b2241b2499c1b1003a107c34e811f045a105c1ff80b300c604740278123012e1ae43c487250dbe482c0d585912386073c85e8c34823f007420f81b1023e24cc8c2800317f924ce00e841f023e20160d8869d082e106c1ff86370c5e16b417081230d5b27b42c88b5317c90b8617085f7844e08c45f2452183c22f8a08fc1b1023e46142fb8bfc823f06c400e841f0d3a105c20d83ff00c6013c31b862f0b5a148462286ad023e083c5fe8be321b608c48f8914f0d45047e0d88b4d023e436c0af8b3e8d5b1a0433f807107ba0fe44de4521836200741ff80b300c6047409181210d5a148408f820f17fa0bb417f8bfa823f06c400e841f0d3a105c1ff8b47023e2d0a356c1b1003a107c34e841707fe300c5f7811f8462047a290c035063a0f7403b86ad0d561e243c787250e722faa0d8c01d023a06c405b80c30172031460b8b5b05862d540348521100a2efc893893292af0a4c2e489569267201416c863b0c5e31445c68bf1055e0a4c8c889570b923172402c41b1895148600e81b1018202e40628b5500d2030c60b8b5b058602dc08e866f0c6e18bc1b588050a6a2efc8c8852118ba16b41e98bc317e20fac2a9859112660ed44d74bbf80ae08dc05a4805803a105c4024521a322314462e85c90a412d6e5aa820f180920160d880c50172030c00e90c318a2305c5aa820f22be3012290c36b0c6e18bc2908bf0836300740d883b7082e20145df8b5b224e310620391a5170d2d6e337801d082e42445f68b5b232243125adc3b716b52efe402801d0362105c208840318ba469420b9191119924ce1ce839718852016337801d023a06c420b85350a7614e423a806f07ae0c9418b83d307b24244402822b02d2018c02780970d6a1ae43c687890e6e1c944998c3f224e2c2e1d0842e834701bc33783d7064a008c1e9867f046e02d406781a29267013c5f58c4106e106c640282c303620ffc5df893318922c2c2d48c57080e31422d4c2450b512c2e5c582d90c7618bc5f782af134f0a4c4ad4933803a06c45df84010cde04741ff85391896123c5c6810b18b10a5e17b89a68363201400e811d0cde06c414b915f1892106c5c58539091e042c629429783622014115801d023a19bc0fa853908ea1bf48d28bf3052e0c7c5c546fd8cde04740fa8539189e2e4c247810b18bd17ce11b918e852f19bc00e811d03ea14d429d853908ea2014115806302d2013c04b86b70f1e1bac35a878d0e6e0b0c5f981ab03ee0eec18f8b93052e0c84300860d20e62e32190c1e124050a5e11d8296863f05a40318320852f07d416c811d0c7618bc8c78c4f00b22f6c1578b9305261f720fac41b083e313a0d8c8050456018c0b4804f012e1ae43c487250d6e1e3c161801d0a3a047433786672316457c58581b10a7211d414781f506e10a3e1cd8c5083eb1bac3678063001a003c18f812503ee07c427c82d70b8641820d8c8050456018c0b4804f012e1adc3c786eb2316457c0d880570be61ae43c48725058602cc628839b126607c410181f516a630520fac39b014202cc02b806302d2013c04b86bb0eea1c2c35c87890e4a1adc3c786cf0d6a1e3439b81f5242e475a0fac0a10166018c0068125026e0a5c1388bc10c1a422c0d9c53b086906c68c585f306d62014115806302d2013c04b86b70f1e1cbc37586cf05860a3c2f9862f06d618dc2d682c3045605a4031866709b2134c1de85c9078207dc4f481f50bc6002c0d581b30362163c0928b030df9462e00e91d52316315c8e5c41f2349462e402822b00c605a402780970d721e2439286b70f1e1bac367801d023a19bc1de918b0166091429c847523960dc28ead1dd01022014115806302d2013c04b86b90f121c9435b878f0dd61b3c35a878d0e6e0b0c00e83bd23aa23328eec8050456018c0b4804f012e1ad43c68737003a047433791dd046e462c62b841f0c0e14d43068c510a7647fa8c5c057100a08ac0318169009e025c35c87890e4a1adc3c786eb0d9e1ad43c687370586007408e866f077a462c1cd91c317d60dc42c583d907760f7423a9211100e07d429c82030142107c0478b58a3bb00748ee83b918ad4776402822b00c605a402780970d721e2439286b70f1e) (ReplayFast.packedGroup 6 0x5a440291fb012e1adc35d878f0eea1b3c397875312664244566837b1602431c340866f0cfe2c0c2928425077e29dc8a3820f07f12c0e62a8c09077e083c1ee8b56960306cc027801d100a0ffc031816923f6025c1de89330d6e1e3c36786bb0eea1d4c3379091159a0dec1c886bd0eaa1ddc35c87890dbe02b4340867d062e0034007812b160211d41c5858b039e077c16d8bd323be17f4183842b0ac22b3a580c16907fe0c7c2938b90877b1adc3c786eb0d9e05a40318b87235a0ef45804acd82d20ffc031866f0cce2c0c5fa8bef17ee276c56b82bb08fe2df21bdc66f003a2b345808ad714960dec56985f5160f16f456c4b018d6e1e3c39786cf02d20ffc05080a7003a018c5c391ad077e0b0c1ec83db07ba04a46238b59026e011c0464acd8d6e1e3c367816901420074031811d001a049c0ef813717a626c44f4c307033526c6340866f0cfa15845d98185159d24ce1b78bec900b05a41ff80b3014e018c20c841d18922fb411780970d6a1adc3c6878f0d521b3c375872f100a0efc00083bd1802083c0fe8b51040601e2402c22f0142029c03183d907b60f7461f8b51041e011c60091e3011d0dbe0ef8bd88367007433786370c5e0dac0d991910b5a0dbc5f486ad0d390dbe0d9919123f60e6c201801d00c60474027866f02d2025c35c86bb0f121dd43928753052a2014068836f00de0f5c01180b5046a2f5a1b7c6b90f121c9435b878f0e5e18bc1b586370b5a100c00e806306de475c499911f0b220efc4a4d1c107ba2f8c1078b429267100c00e862f06d618dc2d6836f0d6e1e3c397839b00c619bc6308c57235a11dc1df82c318be0f6c4d683b3188d0dbe337836f15a52016027840307360dac8c886b90f121c9414a86b70f1e1cbc36786b50f1a1cdc0b4862f0c6e16b400e866f1266201403783d307ae0f6418b8431222e475a402c67d0d0215841cd840306d60074031880523ae447c2c883c517ea2ed42fa91c6926719f43408561003a19bc6308bcb235a150c8fe4805803a018c337800d063a0dbc0938bc1030a2b3214ac36b06e20dd418b831d0c1e447c62b41b386d6007433786370c5e06cc61d8be902d60a5434e87298b5a1ab62c88ad2852b02cc201801d00c6013c20c8c35063a0a540d891c2852b1c8c392878f0f121cbc35c83bf012e0f741148b4d041e2ff20d9c40306d6018c0278169036647ec2108097052a018c0b4804f012e1aec3ba8753014e00745eb91b3090646a214ac6b90f121c9435b878f0d9e1ad43c6873702d20284053839b08060074031811d009e19bc1b88375062e00341ea812b024e0f641618137085e46b429d81850b2206745da41b382d2100c031804f052a06cc04b822f17ea120c5be4295883205a405980a70736100c031804f051e025c115822f21d62f8c18e820f03fa0dc45a182030e520f748be91f4851f013c35b86b90f1e1e243678725023e0dc20d9c4190166100c35b86b90f1e1e243678725023e475c0d8c58b2341047e0b4801d00c6003418e812b058643aa00ec1b117c2047c499801d0d5a090c8df8002803b0a3c0d9866f003a047408f85350a7206c414a86810cfa20146254933851e23343568721823a1c82402c48f0ac90a3e08f828f234a201400186ac900b06c408f801d0cde047429c853503660a3c8d2869d080e461423a80630d0219f411b86ad05e2436c146858d0aca123c6008b89045a44c2147c1b30cde007408e811f0a6a14e423a81b10d0219f4147869d080e1ab439085f721ba123c2b2880503c22fca402c063023630bc5c080d7181a1a82390c63b0c5e08e417682f10d7f0bfc15646ad83660074337811d023e14e40d883cd9866123c5c2810b18710a3e08f919103660a3c15ec2470c1616742699202851f06c461e41b3823e06c414781b3057a46940018c36857b06cc14788cc83670a3c337801d023a047c29a853b0a7211d40d88063009e100c1cd81b3230a0af434e800317fa303c1168611086a1cec38786bf012e048c5a942bd848a0af20d9c39b08060a3c337801d023a047c29a853b0a7211d40d88063009e136434e85f70d5a048c04b81b307991ab6317836b0c6e16b435644d98736013c15e824718790a3e0d8828f09b22c022c6c11b224513661478237023a19bc00e811f0a6a068c8c2853b0a7211d40d88063009e100c1cd82bd0d3a136461a8c0321b60bc41168bc1051a057c8988b8a89b306c4027811f003a19bc08e853908ea14d429d828f046e0e6c15e869d0806018c340867d063a0dc439087250f1a1e2439b86b9085e0f741dd84d9012e048c40389b1177e12fc5a044d9a30a08b45a38881019e2efa15ec4030c0e182c306858b0b190a3e08f81b1003a018c02791910d3a104415e84d9051e1c943c486b9012e057c14a8b0717790a5686d8c36851f10441b5866f023a14e423a804f052a0c5c18e860f223e0a3c1ba460f8cde163e03783d689b308c45f84295882219bc08e853908ea013c14a8376857b06c408f91910d3a1044337801d023a14d429d853908ea018c027839b09b20f3415e85910b1e2fa411690db012e057c5da42bd809e047c00e866f023a14e423a85350a7606c41b591910d3a0e6c26c83cd082218bc31b85ad00c60af44f6458f86d619bc88f859100de0f5c5f1802f219516361ba906b08690f36208836b0cde))))) (q (q (q (ReplayFast.packedGroup 6 0x1e243928809078a44345f743c580c6013c04b86b90f121c9435b878f0e5e007418e91c3078a162c4ebd15103da0dba404c04f182a0c741b8880389062e0237ec58d0002018c37e880304464562401c0010be51bf605980a7023a0bb4179913303fa080c20c804f012e1ae43c487250be645442c581e123862fba2f9cbd117c9163620c80b3000230f4268c39b00020074031804f0cde2ee404b811f0b16180c0d9c5bd1495068e00087291879000608e800100ae461411b81b307fe16342f990e923a646f4268869d081a068a268d1bd003a047433784d10586312c4018bda8be716341ff8409081e068e3378c5b18a2068c29a458d87fe19bc2018407080226c45c385350b52068c624447f98ba0b0620e8c4a836706cc000880905810f0e20f8c5a858306cc61b801d0cde431c0d98bdf000106ce0d9816902ce163486d8b84836706cc59f800083670b04000823700ae007408e866f078611fc8d285f30d3a30ec619909117b606cc61a45f3846e461402b801d023a19bc26885390a6a1bf40d185f30586275c40185c917b631222f9cc01091e47145bf44d18cde31346048c6121220b0c8f98c5488ff018c02782c1000208dc1e18bbb012e461400e866f16862d0423f43c3858200048c2801d00c60474027866f07362d342f98bcd012e1adc3c7872f07862ff434e8c3b100a14d40d18c3487871ae43c487250d6e1e3c39786cf0002461400e8063023a013c33784d10a7214d423a81a306e22c0c00683c289a300740318c61181213444028c548be717cc0004b4d8582000411b918500ae0074031804f0cde2d0c5e680970d6e1e3c3978b4117fa1a744028c3500de2d7a5a0c2c1000208dc02b801d023a19bc5a086bb0eea1d4c0009185003a19bc4ed85250586150c5db4b43800208dc160918e9683034443680b4858300041608b3fa1b62dea582c41d1845201618e91c0877b0dc4006831d01fe2e2a1b7c66f13b50b06160836f02d2275420d8c3286df0b04000918506de007433783bd08ff2ff4619869d212246e21dec001230a0dbc5e68063009e025c35d87750ea61adc3c786cf0582007433783bd08fe431c604841b180111fe8c280630cde199c4ed8ad705860aec8a38b0508fe2dfa160c2c102d2059c5c242c1800246141b78bcd003a018c027809705821adc3c7872f167e30ec34e8417186a0c744024b3f800246141b78bcd00c6013c04b86bb0eea1c2c35c87890e4a1adc3c786eb0d9e0b04050823700ae007459f82c30256003400591d703e2162c1019214967f4614604841716071aec3ba870b0d721e2439286b50f1a1cdc8c291ad1836300a160c36f003a0b0428e836b0cde18bc31c84a117062e12160c063009e025c1b5851d0842028400e866f218e1aec3ba8753076e000411b801d0a4e149423e853d05810dbe0009185003a19bc20f841d13aa0dbc4f4cc33218e30024eac16902d630ea1b7c36f000246145fd8c210e5300748c0436f8832107c0508001046e4614031804f06de1ca404b89d5060e464a4eacbbd04562eda394c36f00020e6c11b811d0d6a047c3c6858b0e6e180c30684350a761ca418381a08e532ef45e48b7909060a3a1b7c001230a0074031804f0d0219f40c0856106de025c3948543187608ac60447298cde2b3a1b7c001073608dc35a878d0e6e047c2c586030c1a471c0838b90823f1ae43c487250d6e1e3c36791c323ae047c61a4001800208e408e82ed05fe0dbc5f343cd8a862b3a1b7c11d000208e417682ff23b106ce337806d23ce219a000cbdd06de06cc5f48001003a047433789d50a72464434e83cd0cde18dc317836b0e51275600e80630836107c20b8c330d3a30d42c8831d238620144a4c72312671e3c39741b383660dbe1ff8403080e10048c88b86836705a4000801d00c6047402786810cde19f40d985390a6a11d48c891fb012e1adc35c878f0f121b3c375872f0e4a0a441b786fd17e60164848848f063e454c2b291db01a201b411a80b486df19bc08e853908ea46440318169009e025c35c87890e4a0a44499429580de0f4a148c04f07360a520d9c16900020074031804f0836107c20b91fb012e1ad435b86b90f1a1e3c3c487370e5e1c940d98bed17de2fdc18e894917d506ce317841f0c6e106c2d6841706de018c0b4804f012e1adc3c786cf003a19bc0d982c30256275406b8591172506ce0318169009e025c35c87890e4a46b42c891c3052100060d989b1000246bc5f449b18cde1014200869a800305a400081b3003a018c08e804f0cde46448fd80970d761dd43a98b3f00b226c45fa89db10da1494161854317c62ed411a80d1016926c60318169009e025c02f866f003a26c4863866f2122016435d87750ea61adc3c7872f02d20074031811d16061494525853f13d208d48608b01077e10a456c49e9a28e301c1df83ad07b62ffa4d8c6b70f1e1b3c0b4801d00c60474006812703be04dc5e989b101a227a259fc66f0c6e18bc62785ad15a6276c56b886b0bea0b0c56c8c01046a2c0603681fd159b09a405a437b81a20672000c1b3003a018c027866f014e02cc1ff837b187630cc0b59091083a30d48fd869d012e1ad435b878d0f1e1aa4397880500022b348f78bfc959b083c0fe8b4d04060f7403c4805a3820efc5fe83dd041e2d321bdc3ff03660074031804f0cde) (ReplayFast.packedGroup 6 0x2022290c001083e07bc20c83ff014e163411d811d0cde20ec5f785211752315411780650be520ee20f81ef07fe029c11d811d0cde20ec09a802b040221a4115822f17c521a62c6823b101120ee000841f03de0ffc2c6823b173208bc404c1b100150f161e2880380021f2e5c28ba30cde01ac08e872f826a03640818b688d3701ac8678135003e036434d80b48dfb0eec41d43c58b1a0f148c8458d8002047406080b9018a2f0c5aa90d917550f16000841f03de107420c83ff014e1634115823b023a19bc37e83c5175604d45c680d90e53040c5b846fd80021b3e08e866f174e04d45c480d90d87040c5b643c58002047433783c5175204d45c580d90d5b040c5b7469d8002107c0f7841907fe029c08e866f078a2ea462a8bef0be704d45c580d3052645822c6c58d230a17ca34dc0cf01a2056a2f9c001173a2dfc337806b023a04d406c85a982062d8a2c6d1910be608ec0538419083e10742c684d90a4207bc11785a88be702e40628b5a8b53019c1ff823b009e025c35c87890e4a0f141e181b121fe2e3226cc001023a19bc5d384d918011636000811d0cde2e6426c8be28a43000408e866f1752300c26cd0fd02690f160008939077600720f7c16d02e22e4200ec0670736013c00580970b161ad4301878d0c1a42fa005c04f00ce1a8c8e1400180ba000400e83c500161a5c00181ef03c244ba162cc1508163072005c001001600741ff8c17234a0b12268c2f713490b068f091de857b19bc34d428fa292312a0f7d0f9183d0076000801d078a0a3c00181ee851f0f1400e800b023a091c17882bd04420a3c146806317e246945c682c10786035c0b39160878b002c61b872905790ef623a8538857b002c5ef82bc85c344d45fb42bd80162fc4147c1e1003b002c0008c168017000400e866f0c7618bc00583ff0806101c20089b1170e310415e811f05c2424461a8bef051e2c22170c40309a50a3e1578b8b03470b0c1498950823f19bc447400b8002068c0058003023e07be0f09136823f00040d1800b000617ca005c0010cfa19fc0d18623003a07bc0f881a305c246145e68063009e007408f80010cfa19fc31181ef051e05a404b86b70f1e1bac367811b00150a3e337869d18662ff43089091051d002e605919b00150b860f7801d0346000433e867f0c460b820f7c001003a1b0c000806d178e17ca0d1c11f023a068c12382f103de46941528b0483df00041de81ef05790ef6609841d0b520af20d1c11f003a19bc0d19185234a10744f441a3823e068c1e2801d0cde431c000811f034607bc2908b4f21b907be20e84d28347000400e866f182610745a7858c823f000400e866f0c6e18bc33e867f06d6047c31181a3000643942d681f10d5a2f920d1c0010cfa19fc08f8623003a07bc8c286c3034605a40f8869c8347047c0f79185179a0074000867d0cfe188c36181a30736018c027866f012e1ad435b878d0f1e1cdc39783bd0d3a2ff4308880510d210c45b58c34877b047c0f79185179a018c02780970d6e1e3c37586cf003a000433e867f0c461b0c1de82c300150ef633783bc83df000408f801d0cfa19fc31181ef05c343840f8c61105c107be1b5862f0c6e16b43378be50d5a307a08fc1a307360074337811f048e181c30585b31495047e00081a3234a0474337811f02d2275429c853508ea14ec26c411f87360004031804f023e479404b86b70f1e1b3c37581ef03e20b0c1e2c1e117d107c600e866f135a16f400541ef80c6013c00091e5012e1adc3c786cf03d600748c3812b01ae2e0208fc00103de047c5dc822317d1047e0f781a300c6013c04b8521237609048d8811e83df00046078bf92376090426841a380020074337867d0cfe068c8c281ef0006188c36181f102d2275434e8bfd082e1844147cc350b922b520f8c01d0002068c8c281ef000619f433f86230d862f34031804f0cde025c35b878f0d9e1bac1e2800b05860a3c34e400b803a018c337812b13b2002c12981f08d8719bc2c6d18713b50f1633e867f0c4619bc5fc83bd98160a3e3088ad883df107c87a8419083e068c8c280b307360dac000801d023a013c337862f0c720a3c17682f105e60a3415284a10b1a0ef411085f7156e07bc4e643bd87360004031804f012e1ae43c487250d860ef42fb8c2d078a481a2fbc803183916361b58c0918062dfc18e87cb09061b248cb8370851f106420f81a3014202cc05680a70736000400e8063009e0a3c8f280970d6a1adc08f878d0f1e162c39b86cf0c064844306843508620f642c68c5518760f741618b57025204dc046458d87360074337853f0e5230e461a83db0b1a30c2147c419083e068c8c2839b00020074031804f0cde2ff46048bf91806089418e80970d6e0a3c3c784770e5e301c1df83db17fe16361d98a4a8347000400e867d0cfe163431181a302d21a7417086110be50b863378ad8834700042c685f70166018c08e804f012e0b8435c87890dbe068c17890e5051a451489b41a3800216342fb81a305c117de2fb90e485c3000405980a70b1a44cc100802f00c6013c04b86b50f1a1cdc2f986fd05c2438237ec39b0cde0f541ec84310c22467a2c6c001083e16340b591e88b1b107c00091e900021bf40f5858d169608a45f2458d8dfa0474059858d05da0bcc20c839b0002018c02780970d72)) (q (ReplayFast.packedGroup 6 0x78404042c58c5e18e41c4838f0762126a040c07f182a304c8d18b81058a019c350832108ea0e3a01bc01d234a00741b583c3086a01fc21083c5048200dc0404435823a19bc317863902da058c0f78b790a7214d42a9849c8843047406080c321f62d2201bc31d0812019c5dc866f00d6047409a80d9009e025c35b878f0d3244cc01b83d396fa040c5b040378cde01ac08e813501b2034c02781ab002200dc0f08b64878b19bc035811d026a007c867860b016a162c05b83c50a6a065487b43c5977207bc0408409001623321e1c01d234a01fc0fac00123ed007603f811d0cde029c20e801d026a036429e807f0166029c337811d003a04d401580ad03ea0ae62cf81d4852347949028bf883eb01fc4668081063a0ffc03f8bb90002107c0f7858d009e02cc053866f023a007409a802b040203648a08065012e1ae43c487250c7618bc15789390736149c34e83710b1647844eb85f6803b000420f81ef0b1a10741ff80a10166029c08e804f173e2ea45d58baf174e0894033801d00160e6c04b83d907b60f742c586b5174a2cf4301878d008e023c3068737040610d48e391510a762e5417981a080ff000408e866f00fe2e8c5c2806b0e5d01fe1e1811d0d0219bc33f807f03ea461411b82e3051e01bc1e983d722d62efa0fac07f0002047433781f5052201bc84883d7174e00b409a4291878601fc08e852105c608d4337806b023a04d406c829109aa19bc035811d026a036400089390b922022148c66f00d6047409a80d906dd07d603f866f023a07d429c853506d618bc31c8521093a154c87b41f58c5e0f0c31b836b0b5a47ec03f8001023a013c33781ef03ea0edc03783d7005a0c5c19290b9174a2ec488d839708220dcc43e87250f121ae42c6809683eb18bc1e1863706d616b48fd807f000224e408e863b0c72442c148847d05c60abc250823503ea01941e285c9223e315415c8b8a878b19bc035811d026a034c0f78b9317aa2fdc14986a1018202e4292429187860dac885800103de47ec03f8939023a013c337863b0c5e0314210806b026a0b8c15780d9046a07d41e28065012e1ae43c4872505220dbc24190f0884303141b5910b00022ec45cc8ba90b22002a171c6810cde1a6a147c00123a101fe1e18001127219bc03f842103de0b8c8c2916f090211fc60285c9051d1206056918508fa19bc053811d026a00ac069842107fe21fc146858d18b62e34602848300ca1a8223ec00117550b8e000807f084202cc05383c3023a19bc1718bab026a00ac06c8201224a1202210c0b3014e000449c811d0cde430c20b8bab18a204d42e4802b04023012171c62f078618dc1b585ad00fe18e462e8bf118b616445c684a10573120c56141f58c5e18dc1b585ad08fa0b8a03fc0b3015a029c1e1811d0cde01fc0fa81ef09b246148b782b9026a00ac06c81d50b86169421044d980fe07d40f783c323f6171a0fac0b3015a029c0008939023a07d45ed841709b2172462445c78166029c08e866f057204d401580d9040212042e1d0910a7b1b0c5c44481800224e48a0836f0b92135215cc0c507fe02cc05380011272013c3378ba7176242443708ba9041e07f40338b97167a080c04b803907ba443c03c407f816602b405383c3000224e408e866f057204d401580d9040245bc03d81d50b1601fc20b84810a4f03141ff800b09ab1ab45c5407f8c7618bc1e182b900f602b433780a7023a04d4015836b0166075443f82ab0b1608048b7802d073603141ff804f03de10841ea83d900fe2f3c03280970d6a1e3439b84310c1a41bc87b407f86d610840f780b3014e19bc08e82b9026a00ac100916f01b203141ff804f00fe019404b86b50d721e343c487370e4a13545c8810316e501fe05980a70cde047415c8135005608048b780c507fe07bc31c862f06d612842108c0922e62dfc183848310c21e1a03dc0b3014e19bc08e81350056080406c8001127218ec31782af00f6105c03f848182da2e4c5c582e18b922dfa03fd16f000224e403f847d05c216441b7cb93057f040c5ba407f86d618bc31b85ad018a0ffc0058bef057e2e2a03dc63b0c5e0abc1b586370b5a02cc053866f023a04d4015820122de034c01690cf026e0e6c06283ff000224e402781ef08420f541ec83c500fe2f3c03280970d6a1e343548737086210bc2a1836f03da01ec24085f50a4b2f2c86c8b58890319bc56943c586d618bc31b85ad18c22fd45c88591057d01fe8b7839b018a000449c804f078a11f403280970d6a1ae43c687890e6e1c9421786d90a3e2e4c03f8bf688fb302c2c88be2878b0dac31786370b5a45bc062804f05c601941e242e397c62dfc15fc29313350ae61cd80c507fe028405980011272013c3338aff176208cc290918521ae2e7437085c70b86105c0f78baf012e1ad435c86bb0f1a1e243ba87370e4a1c2c3a986d905c6149429382b9057e14f4240847d20bd14860009176878b025c35a86b90f1a1e2439b872509a90f0e401823b231e0f14337862f0c72107c20e86cf0a420f0c2f98b8c8d9f000420e80a70d9d148620f841d08320f14337862f0c72148462a8b8b0be712845c145218a42461420f81ef07fe02b4053858d0476047433785f3026a00ac06c81d50b16002c11588098b522dfa2f9c521230a000420f81ef07fe163411d8b9d0456) (ReplayFast.packedGroup 6 0x25e0008b2100fe025c8c2867d062604740008b1d16222c5417b813102022c3a098c00116362c7433f8149161a08641038916812f0c8403fc1a5046e461402b811d00d60004337863b0c5e01fc0b990d901a207bc867813505c6050c01583ff10fe0754155830704da167c2d28203179a2c945938b11165a2c34587805500ce05b405f803d07ba07d203fc1ef023a046c31d862f00fe0aac04b407f823a046c03f809785ba06948c28001164e2c6c15f85c9166501fe0d2811d00022c9c15f8b330002461458d85c9081a08ac5888051162a058c033807f012e1adc3c786eb056204c410181f303522c5a0d2c11d034a18ec31782af00022c840b990cf0286436408d82dd0c760a1c18382c100021a0433f8b19164e2c4414983bb07f225e20d2c1ef023a18ec31782af034906c6028805316f9069608d82dd00d600043378b19164e2c545888053045e019c0b1829303462ccc20685c9163644041078203162e2c3405d803f03ea0eec4c541a380ce014c000823b165a01fc20080970d721e2436f81a3039e06940d582011635068e11d81b0823b0a440f7829705860f0c147811d230a0004337867f163a0ee40d183cd134a093c10b8906879b00048e5854e834704741e6801903450ee60008b1d164e19f433f8b330c460ee20d1d185034603340348001163a015c337867f048a2c5c10b82050116241c0c690790a9d0f3612282b980ae0ae20d1c001163a2c9c340866f0cfe086458682071216241c1fc81a287870f0c14b8001164e457c59943c3823a0afe11b859f23410a5e08e9185006d0a3e0f7867d057e0c4c08e9185051e30545e08c0305ee1212147c11d057e19f4189918500022c7414791cb052d0afe0f780c3023a0afc8c280011666457c58d42bf823a08dc15f841f231d0afe15f83c318690f168a681f6857f04748c28001057e2c6a1e1cbbd1876135c33e86810cde30dc2b083cc8773000458d8b2d058617244f7436f883616b214bc00116662c6c58a85c905860a5a08ec11d06430c5c000913d16310c5e0008b1c85c31aec04b428f800219bc58d8b1d162a153c16184d083e3100489641a38776241208ec1a3014602bc0ae81f117462ea45cc806700a608bc147811d1762083c0fe840d172e2cf4101803f05c207d405f8baa85c30f745d5428f849648020f8c1ef00022c9c0d180af014607c40fe8203041e0b84031815d051d07c631d862f055e07c4170d1ed03450b1603f8096857f0b0c33e86810ac20004337854f16622cb458a854313a507c600081f116350af60008b328347068c148c0011625068e0d181ef80022c820d1c06303de068c036823503fa080c107816900022c9c147c0011666103458c8053051d07be0008b1303460a4420e800103de2c82148c06d046a08040108b010c0d07be03181ef034601b411a81fd0406083c8828c1100022c9c147c00116322cb458b8b0d045e00fc1ee80bf03eb463403c41ef83ea2e8c1dc81ee83eb0ee44ea41a38002068c08e8037164218ec31782af058607d45f789a7171507d631d862f055e07c6161800116322c444ab8b32834700045898037077218ec31782af000219bc58c8b111642153c0d1411f8ab6068208ed1cd16b9030e0008b2680ff000458a80c9165900de0008b1a803b08ec8c94001803a00dc03f800103ea000a000c11f023a0074000807f806e01bc08e866f0a4204d401683d7016601fa01bc01d006e030c8ab801d023a090c17882a516ce007408e824321dd047e08e801d21b643da061c01d006e0474000c24305e20a940008ba080f745d435f9118806f000449c807b003a148403f823f048e00dc34b91330b92472203fc11d003a448487b407b8e42007600087cb00fe19bc00e909100f6461414881f5018607bc20b8434818719bc848806f076e000408e804f0c5e19f433f8639051e2e1c08f8ba7228e030c09a8065005a0f5c1ea83ff082e0f6404b8c4b0c460af425086b50c2207c43c68ac90e6e147c219428f8cde01bc08e804f051e04d4210802d01b20f5c1ea83ff082e0f64162836f057e025c032806116fe30245a390d910a50afe35a878d0e6e0afc3948b8c857f0e6c3088430851f000408e804f0cde2e7c5bb90d71762030c20880970d6a1ae435e878d0f121d5439b87250eee0a3c3078317064a2e941cb837108ea120c29c8bae851f00045d88411173e030c33e867f082e2eac3118baf0bf607c20fac419234901ee03f866f003a42441db807b09a6047a03dc07f003a0a3c337909100de047431d862f0c7207d409a82af005a0f5c03d8417171a2fc462d84a10526120c4c4428f8002047420c860f005a42e48fb401d803a0b848c2828f0cde01ac08e813501b2135400e82e1230a0a3c337806b023a04d406c80011272461415f42e180fe07d4337806b023a04d406c82c503c24562162cb8102062d9215fc0810b52172415f408185c22e4a01bcc1517f2172460f401d803a469400e807f023a19bc0fa806b026a036401b816d03de10d429c848f22c62e3a01bc07f03ea01ac08e866f026a03641e9801d0cde047401b853908ea01fc0fa806b084204d40698bb903c230548d18b8100ce1a842008c16806f01fc00e803703ea01ac08e866f026a007c016808117da1674162408180fe007401b81f500d60474210866f026a007c069802d1772))) (q (q (ReplayFast.packedGroup 6 0x3574429c4050f0d20ee0ae817502ee34ec4298d5c8f1f1e3c6e945339a0214cc77b81071ce11d8e197832d0c8514ce68087631f163e9c68083c31daa013c41d8e19060e14cc430c23902ea0bb2299c5331b720c1c0688f971e7605a411581a90d620f1409b8405033605dc7d44533860e03445f78b1f0296200c109853303363e5c79d8fa902ba3e9c0d48853880a0f1241dc1031ce11cc6032822b0e610f16032822b05860f12098c1311fd520261948360900b0c34344480382ea440a3e5c0c91ab11e7e18486888da334ec3688c948f3b077c7a2479b84f60a123ccc41b041d1e5e1818f068f2b0ebc1c447938c36377c2038de08f23077c766478f8d623d823c4c7891b951e366cb86e11be51e2e85482f88f131b8471447878f0e46223c2c78504d91e1e13691150f0b080c0f947819b461ac47664779860e3b6a3bbc23b0c3609c23bac16902be3c423b9c0af03351dbe1798307026213b23b5c5e70d111d9628a8688824b0b0c0b481248ec703147d3475b8bd2086a3a2c17d0e891d6607980db05091d5625d843f216d1d4e18c83708e970ca41b24745848e41e239dc41b070d1ac610486b080eb00d405c80748e6b0f9403b46e986ca17ac83b43c387863dfc3748d1e8e5f027c04e82ec8e5b44ac2924729805e0d8a392c48301fd1c8635b90be8e0f091c30446d787fe101420184071aba35446af817d00b21c1a1e1c6d707851c76191820e8e370a34350470f82ce042c8c48e41080a154c721470d86320dca385c6b50b191c2619183af06c91c1e12380b48df70c8c1b246b1807e06a403ac0750d6207ca379c58d0d6a0bea194c329064e190a375c24705dd1ba60ef8f508dc304f436846df8a7a1a642a346db87620e32171c04502960b8a36cc1f7222a1c2236bc1dd03c233b20f8c1f103ed1b4606a81a2857f05c415f41f580c207d2367c0592101002e204800a8d9b0cac84141a38456068a365c06522fd1b1e0628b0a8d87019c402431f845e0c7a35fc5192125153e000854e8007000c89b45cd8cd217322e5c6690b95136e33584da8b0319142c0412580c6049203cc06100f107ce03281f2824f018c093412b80c604aa1b9c05506e501d603080748783019c1e0437180aa0dc21bbc05506ed0dd602a83748253018c09441cf80a6073a07fc05101fd0efe03383be80ef018403b445d8c8e117222dc64708b51166323845883ef01940fb42c78cda0b1a26fc66b09bd137633584dc859719b416542c98cda0b2222bc64708ad160e32285828afb19142be457f8c8a15fa35ec78b0e951aee3c586fa8d731e2c3b145278f2a149a35bc78d24111ad638e871a8d5b1c7438346ab8e3a1bca34ec71d0dd11a6e38e86ca8d331d6c3ac46978eb61d1233ec75b0dad19ee3c087728ccf1e043b7462d8f021cb22fdc7810ec913be3cf84ee8bef1e7c3b545f38e1e1de22e3c70f0e75170e3aa87768b531dd436d40118f1e00422c6c79d0cf514f63cd867a8a4f1e4c33d45258f2219ea291c7990cf514863cb867a89df1e1431640118d320042276c2c302d208ac16f44eb80ae21fa274c5172155139e32890b289b301b484b41f980da07e21e7c06f079d024e0348092811f01a404741d380ae074a1e8c06f07a10f5603783d483b7015c0ed41d780ae075a0eac05703a9076602b81d8840301b410041fb80da07ea0fec06d03f907fe03681fe89ab19bc27444d38cde13aa268c66f09d9121633784e6871301641c4408d80d20232045c069011502460348090825f01ac097412d80d604b2099c06b0265120633784ee871701641c5438d80b20e321c3c059070d01ee1db807a88ff01b4865447d800244e221ac32b20f510ce0008b308843000459743f380022cb21f1c00116490f860008b2287af000458c43d380022c421e6c00116190f0e68081e31e750b8e0668069011a022c0ce82e303350ee634a905a871f17bc10b41a380ca05a416181a302490b8e34a905c858b17bc1f941b180c606c215fc2bf01fe1b1c0a482e4857f148c8db82e4852f018c09b814b024a03546f9428f8aa6067a107c059071d07c68ce86ea836304ac0d1c1a303ed069629a8537088e13b20d1d15b0da105263aa870c826b3f2c0f08d2c82633e2c040c2931d1901ee03f863b0c5e01ec03f808122e2460a05ec66f15ae469c4f840bb8e1e1cd2040d183051a01fc86d823900ce0bfc176912302fa020405d828d017a01fc11c82ff05da05f404e90db224606c4033800116322cc458d840b045206ac136820303e61bac3c786b7058902f6040807f04720bfc176817d21b6448c03380bd0177083c869820300022c4c58a854f162e2c3406b803f027602ec03a8127023b1aa43c686cc817b01fc11c82ff05da436c89180a300022c6458d82290b92068c599408180fe08e417f82ed02fa02c486d9123036219bc5be8b7716f247ac5c8914b081602f40408ad6817b01fc11c82ff05da05f45bb914b15fa436c5bc824b05b21a043378667041e055c59d813b017a22e445688d3059a0f8c1f090668103019c5bf80810452182c5c6858b019243540e740bd8d0219fc1fc409780c202f4105803f00e901fe03f811d0002025c5938b2100ce05cc8678143026e43640008b1d162244fc5868b0f044a01440b6803d026201d4355878f0d6e07c459641318002080c10391011635) (ReplayFast.packedGroup 6 0x1bc035850916312c8658d8854963b10e425484589637140c32680fd0952039c245909f08b12c6622084d0962f1a1c0ab472d8e5a0a4c6f28e47027e362a396c06900d63af46fb813f1b390b2e336806d00d60b2c5cd872c962b17a410c47038cf61c0a589c5230bf615f2588c06900da01ac6cf8ebf027e37e240ac8150ff92c3e10c8b0d814a02641394aff8c7e0a2257ec06900d62bfc57e8e07027a36aa37fc6ff0df1205616d881495ff2bfc7614b0b80de01ac584c44709a12c163288664960704fc09c8da48abb15742904b018ef2115a57fcdfb027e368257ec139027635ea56ac13d1b5d2b3611e81b503a906f6023808e837706ec0de864293df1d3c4f4c7570a9127662a985368f2b0c8c3ca49d78b220dd23cec3d10b1e142c3ce49d58a8215146b149d393a614fc2a28f1e93a741042a18f1c939b03444d8c17501690fa628883e90d1126b606889a782ee02d24d2c41d0719255e11a81fa92a33f1411a8fdc927317644294495889212541978642920f0cfc19c8826920b0f741ed8d7c8c4b36140858d6a853f016424c42998532189414f4077806a0f7403b48d3874a0e8475246af8d5e01da466c6990a7922e612181d2915b32ec2e48cb2911f106c1c64789882a1e2213ac213019e023a137c275013e09ba43fc311029a1a2243ec5190112056a434c23905e1218620f849e90a7159c2bf483b8872129422c48058d1e1a22401c68d0a1e1a223e5c50f08d51e7622384d48f270364096434f869e11ca3c8c441216d1e3e220846a8f1b131c3b7478986560e221b4c68b0d110d7e1af801b06d11e1e29186a50c2d1e1631f85888ef31a5c29e47758d1a1a223b7c509088211b2314c73f0ec215f431484568ed710fc23746ed8d22159236cc43f08d91b4e3a087008da31a540cb83108b5319f429e45638ea215763a084588a9b1a4c34445338ae215bc018452d888212121e2c2611599063e0ca818f01690f0e0778288860b44ac36942f78d2a1a22172c069019a02d216fc50b09a10afe19183ad070d07de88e872283e3089417b916902920b7a0d8c52d088e12120d1c5ef07f5062e050809f0c0d057e2b186850ab902de11c826d04e20c143b5409581be04b203cc0d902e6050c0964075817e01041f2807880bb017403a8f7681030344387910280eb1e74687405d80ea017466380750f96335c04080750a660f0c6968095016e0c1c6598d59017e31ec401815e8103335c03a8533078634b404a8cb3010205d40afc229035634ec161829303e102061839165016e06ac183819b026e1b4203ac53302be1e4403a815f0a6602041e1417f82fa14da040c2290356014c0328081047205fc04e815d02fa068c0838e8d10d2062a0d1c23900ca0b94783818ba2d20bfc3c2417f810208e40c5810702fe3a320c5c2391e0e05fe17f82ec825304a4202840f208904a682984032091020604081b10eea000411481ab00a61de40bf82c3078a07dc37690f30b52068c08981071d623abc3b78e8d08063a9c2478129013a02bc8c9412985e60c240c5852f099e04a40c289e0831714ec2a6818b0d1204dc09d8d97042645520d1c1ab04520b0c0fb86ed236a068c72c41b18eea08a40d5805300ca1de416183c50db221a406b8107052606c415f8f2c8db306ac1148779058607dc37690f30eea014c1e283ff0db21e1c089810703063ac475781290806133c753848f0a711e1e0d5822905860ffc7948e590806035c0858f2103623cac2478781899e14e23bccf11020e3a6236cc2290356014c16183c503ee0ffc37690f3236a13b41498e591d5e044c2018eb11d4e123c29c8537099e1534095812909a2034c09b813b088203cc0228d9685cb3ca42028f2c8103020472c810d1be5020608181071c1101d60af8533078601d477180811bfa08a43bc86d91dc205d417246d98ef208a417280d1015e05dc77284051c9a08a40d5805300ca05b43c342e581a2066c09b814b0f0102060818e4c80eb0f0c299815f0102436c36c80d1045206ac029806500ea02bc0ae817705ca408c42990268f0b1bbc3c242e5845206ac02982c3078a07dc37691b510d2068e14982e480eb0344114819b026e052c3c780d1045206ac0298169078a068c06b876f047609b4139820300ea1e4a3b7ceaf080e3ad236cc22903560c1c36c8fea8e1f0c1c0688b1f02960114109808d0eb21454402429780d20562040d0db0e1e06ac7f587890e1e3fac0688297035608a416181f70dda46d40b482f301020b7a387c30710c208a40d5805310761c3c71681031d311c3e18382c303ee44543c6806502061dbc71f81370e1e067a41dc30701a20a5c0ef8f60852f08a40d58053058605a41e281f70dda43cc41d829702ee21a675784051d650a5e14b819a9077040c0ef8e128edf035c08181a31c59057e29983c30ede335c0af8cc68daf145c344415f9a5a356441d8d3b0452057c067886882bf08a40af86d710d331ec09d887c8daf0bfc11c82290356014c03280690dae1e1a41dccb3035608a416181f70dda46d406b82930346060c276476f8786034429982290356014c4348cc71ab220ec3b7819b026e052c63d887d8d6233b23b7c3031a761b6616186d90edd21a61e185331a5a331c1838d5901a208a40d5805300ca325441d819b034204dc36882391966059c0828d5b0aa6)) (q (ReplayFast.packedGroup 6 0xbc4187824b0c25196657e805c8263017457e868f00ba2c5415b81310faa16fa098c2b70262029440580a300da01ac42c80fd1cf6392c16182f11d0d04c602e8afd039a0adc02e80a5004e074c098805d162a029c0528605056e202c374802703a6028c014806d0ca2083c17886590f2e220437e85f51ef11e5e7378f9b1f2a3e642fa847b10b51bf603582c31f1e218c724847b1da504c658a80a7014a18140e6868f00de01b433285bf098604c47b98e6d1f26172459946e9962a221236fcf731f1617247c941358bea1fda098ce8d1f1634b40988135020e1e5a269ce7f1ef60a4c7e3405d90161ff402e87db164e1efc15b84d302422cbc036806b1dad151e03780690052005437483f489a70adc34a8b5310da141c5aa806f00d6134c26888631096147421b8b1a87f3140c0738b1c859707047ab405d856e01a401480150d1e0b2c02e86df0dfa1ec45828b0b0faa128c1fc83610a8e21144128865106e13d421d833908ae372439e874d09b61cb61ee8ff88a8f0adc34787b10faa0b2c02e86df0dfa00a400a8b0507f20d842a382cf0f8a1f045ab87c28a8f0adc34787b10faa0b2c02e86df0dfa00a400a8b0507f20d842518b0b0cda2cb42a387a516ae1f0c592872d10691e963e088210f4a1cb621d872c8a8f1f1440d884110621e9421284f30a8e1d5c61385268f6f0cf43dac05f1a511ece0e085828f630adc34782cb00ba1b7c37e866d165a1f2442a883f059e1e9425984fb0c8e01a4035872d16b210ec0c0884f0a1a055a3d2c5cf20c62d32396c4fb0c8e01a40358b590a7a060434b815301ca116237ec68f014e028c034806d00d62c6428b84e702ae1f242988dcf1dbe3eec16182071fe20c0c7e846df80ba0b2c15b868f0dbe2c6427386fd0f691b7e02e82cb0d1e19b415b872d0f4a1ee43da82cf160a1f5425187b309f6191c3d287bb0dbe1ebc03780690052005421584250f7a1ec42db85e706ca0fda396c7d10ffa02940518099004a00540ce80f305e21cb237ec0a7014601ac42785311071017616582b700de01a4014801500d6147402e8b191616134c43b87c910aa1ed441f850b0fb20d84419881f00e60ce42128dd880bb0b2c15b86fd0f6e219c34787d100de01ac036805d004a005426b87cd109303cc14547cd8146026403584e710aa2d1c3da47b78d1e028c04c806d00d61edc3e684e70f9221543da819d03da04840c28ebe8f9b2d240f680a30132009400a819d01e62cf23dbc68f0146026401280150f9a213c273819d01e61eda37ec8490a320adc3e887fd014a028c03782f10262220437e886c90931a3c5968689164221225a2c5670c8a417a590c2b7014a028c30f82f1061d212634782b7014a028c04c82f104e20c3a3eac4c316090b2e16588490a3a1f5443bc06f00d61434269487390e636641ed8d9490e70f741ef8ea2909321243fe43f98a320fe2424c475056e029c05280a305e214dc036806b1dbe3fc416180fd1cf90b2e23a82b7014e028c03582cb0a621f5476f886d02421efa41cc1211dbd1f5643b851f10d91f4605287cf804e074a165c4750d1e1ff433682b700de01ac58c88390cca128c16584d309a2147421b864107f221243e787a50f8a1f0c3e884fb05a2191c3ea84290dbd2126347866507f201a403687d910921ecc4228831103601cc2128b631b8121261fc8b4d059e19b442484fb16b90fe6037806907f20ecc1fa43f980de01a4014801507f20d941fa43f980de01a42f583f8909311d459087b885970adc58c806900520054036850b0fb20d8416588250f9e1ee44228837067201cc6de81ed10e51f6634780a5014602642de819d0fa709c418a47d188ea029c0528029002a009c3e287c30fb216dc2d885bd0fa20d9c0e987d3041e1f0419f81cd06da3e72165c50b09e22c643fe866d05961e943e287c305a2191c3ea853d0d2e039c41d42cb8a1613c415b868f08ea20e433284a3163209e4336806900da0b3c5a682cb168a19045ae87b3109201cc0f68dba96bb191c3bc8b5c8597142c5a682cf09e22c6433688310c8e14f434b82cb10752d16035806f090214742858b4d059e13c415b868f0cca2c64336806900da2d7c3d9807316c22d145b1c1ed10912d86251818516b12d7e2858b4d09e20adc323853d0d2e20ec5a5c0e5051520e605380a300de01ac319853709010b2e33682cf09e2191c2858b4d0a7a1a643d8883903da2d2c1654b5da2ce20ea5adc641050d2c2e34782b7014a028c04c8b0b0a1a0bc40ce831096b323342a44b57884a0ce47fc4b5589822c125a9cb1910d92d4634b84568f77175c3dd4b4f8a320fe25a6c5e316492d2e037806b01ca04e414385490c8214742404b498f4a04843d280a3013201ac3e78b47833a061476047d58baa1f52588c06900da086a57ec06900da17b410d472d96222bf4161872c962b01a40368267162908663438218968701a4035851701de0562593c06900d62c9a5a0c50f09721b6259fc5fd0b87170c8b4472d80d201ac3968afc96632cc410482051b892cf658887be9677029c051806f00d62c2c29b84d2966703f442d4b319b66081c7a64b2f83da22023dbc7b710ce07b4588c06d16222cbc09d813d1c052cbe588806900da35d409c8da8965b0294051806f05e201fa593c513032e055a592c5d710712c8e21d84589633) (q (ReplayFast.packedGroup 6 0xee3f5866300ae33e43f58011099212f401d87e100b6207201dc7eb002212f4331803500b200ec21580f700b61fe42d887f306da34aa02dc0fd00b503de42e85b110b5016e3f58663195500ee3f6848910a100463f58663006a008c009803b0fea016c07b83650022208c42181c710dd00463f580f7099a11d401a86630fea072c2c585b100221f8407ac42b0ff10046011801306ca016402681c5195634a469580f508060c641c983750f4620644138723068200420e5c02300260d9402c87e70fde072c0e68d291a560e4c41441cb8fc2071e19e8d2881ef00d43fa87eb0cc6130c2de85b50766216c3f38b25109610b421187ef09121e843f981cb038e01346558d2901f603dc1a083370d3d122607e8caa80b700d401d87f50fd6198c251805b099a16f42da885b0fce2c9421c87ef03c2077c2ec87e50fe6192449c875f0ec21d243be84890b22184a3f2c0fd1cc9016e01a803b0fea1fac33184a30046004c26183650fca208c40c88270fc21e8c062804d039a07240e2805b03be20a42d8882d0846176442283371cca03e407a869e908b13ec7448629020e27a23f2c059023b0e6c1d08ff480771fac3318035023a11d426188450076015c1eb868f0046004c7c383650fca0d8201dc0c50152026c02c8057074200ec7368f89020e040c20183191de6385c1b8819d02961c8c09b8db7223a1cd2422c05719f114c601180130b0e0d9208ec7eb0cc6015c67c8845015a02a429884cf0fd613341d980570cc600d473680c50152026c02b810702063e1c02d8ef31c2e06740a1814b026e3b3c6db873501ae059c08e8126908317b434447eb90822164054809b03422cbc3f58ebb020e3cca597c7eb10b2359a42bc05907363aac0838f24909f10e422b47eb8fd6210615b884e8fd72cbc42081e10226042c3f542ad8ca60acc15647eb8152026c0d080ab1cba394442b82730b7a1faa420cb2f006a02a404d805910820acc0d08b33196232841cc8545101a16d44254b338152026c0d08b2f0156042466e885719921fac0ee85bd04e63332597c0a90136015c0d08b2f194a04246654b2f80ae042c0898e4e965b096417e47f58b5e16dc3fa884b08562c963fc81cd10f52c8602c805719fe2c6e79c81e31ef92196328886490f3016402b8399074a33fa42ac0571a063cf40f18f80894b215425284b11039215641184a710a11fd62d785bb0fe91f7e3ef82590ff11fbe3f781cd10f1211e0ee81df1a451fae4338865108d00d63f58857006a02b405480590a6e215429a4b159cd233c40838eee9617321c0828ca2920f32a40828c8a910b015c68288819cea041c77c487780ae21dc65281111bd521de02b810b020a3222438c05719be042c72f486790ce214425b881c90cf12b4257882290cb0164431c43f0939211e42384b50966208a423c843096e20623f3c847039a1f9a42bc0ad0152194429b47eb806a41543f58eb890971fb40e688708fd701643f5847b209d1fae01a80590932218c428886510ae359c3f5880f0152026c0c481a119b91fae65c82b50fd60424425830119b9215e01a886310ca016424c8867056a1fac02f81cd103a16d442b4867806a016424c8851101e219c054809b0312068472e4867806a016424c880f10a202a404d81a10312042c799486580ae3eb4683810b1ced218e01a88592019216e42b81cd0fd5216605680a900b214dc29a865110ab111c24e484f815a02a404d884110aa042c0898e93109e394a42ac841015a02a404d90111d22041c785884f83421a3c5828536908302b4054809b108206843478b050a6e34ca420cccf0fb734c40848caa806b213c01a88408d5f06943578c8d020232aa357cccf034b0694083810d1bdd069670281031ca502e60e786c501fd00d601a86630fb500d605680a90a6a19bc2678537097a026c02c8023002606840ce81370a1a0adc42a8e2b0296050c0d2885906ca34bc7ff8e8f1b9a3b747fc80350172035c0b38397024e206487989070d5d216634780ad00461f941e848559a5e040c747484f815a02a426185371081212e65c82931a812116054809b00ae341c73b81071f223bec15b81a09083198c806483fa006164480a48398fda06243ef480d90460624406483790a2062440748358d12145c28c83609067143434448318152026c0ce881b81de0a2a405c0591d1634ac0838f048ffb33940ee8d168fef07840ef8f4a8feb1f840e688288fe317b43f4c78505091f9600f80130bd61a2428c8848855b015c13d82ac8fb73a3c69781071e111f660ef8f588fa3016469587cd83c23f223e4c63d0c8206fa06ac0bf02d604f426b8735023a03523e2c51708d51f0e83f83888f7f10741c447bd816202840d043eb87d60c941e740d581aa04f409347bba162074a3dcc203040e07ec68845f989ae04aa2e1c229039d096e0b680fe84a3019c2e481ab04a207cc37891150be6462412d85f884a3094c12885c30bf11bf60c786fc8f63015c0ea8027016919662ef86588f4b0cf43cbc5690af91bf628985608dd31e242504659867615f20abc68702ae0554022808e826b09fc075828882630adc02e86e90d1e04c43fa86590fe204d42b385d900d201b42be821b0bde0a143f2863506760cfc33287e309921fa209ac05d0dd204c432c87f10bb21fd409a868f0ec21df415b80a50146) (ReplayFast.packedGroup 6 0x16402b811f025e0e847d1812f0742047c02c87c6825f047c01c803b00b2198c7fa411f87360e5c3d680398076198c01c403f8a3e217a01cc03b00b200e42338c8d1c4e0e6c7154039872200e401d91830a6219743444039a3060e4401d80590d0a118c01f8039066e389a01fd18308c61a1419b8c8c8073460c34383910046004c01d846306c21a14285812f07ce00e428e805907363a3c8038edd0906135c142884d0c8218d4250403b807600e402c81af023e157c0e2803f019303240b041c58a3a047c2af829f07220714252839d073211dc1ca883d08d235220e2c057038a0e6c34f455f8152026c0a6819c823f007c00985130a1e03ca01dc03900ae00ec08f855f0f42348c68281dd19e11e8628e829f0722219c32f855a8abf01643f081610abe0e940f08fde8abf01640b081e11fc10c26241885e835f01640d783091c7a0e9471d4309873a0e6c72241af80b21e84649403b8076047e02c87eb023e0e741cd900a823f40041d28ffe807700e401d83090c42154201dc51d0076157c1c8851d053e047c0d78867038b147414f8cdb1ac232dc2a1848310a106be1cd839d1e5e041c75b411f8722147414f8059007e219c42b904c807f147414f805919aa35544ea8cb108f2214201dc0a901360c1c08f4039872202ac01d8011035e00fc00081c500720e6c1cb839d0fde1fcc81d900b0aca41bc01a86888fdf1fbc81d47f3807e00e40d787e1873a0e6c02b8fab03c23f8a01cc03b002206bc01f81c500b2058401c83a50f8f077c7b4403982c20164000839101560134011801320023aac82683a1018a40cc3f785651ed600e419b8689006a161c837836310ca3f841ec83e90bde0fc411190471bba10043e347b98496078459041c58d2a1a440e287b900b215447ef83a51fc11ee6348869507360e742a88fe2838b015c0e2839b073a07847d541c583c2058201fc1af002200ec1c88059038a1f843f587b91aaa05846a9839f1a8a33ac01f86950d2215443d9403f80b233ac3f78cb11aa602ac02680230026159419b8689006a161c837836310ca34741ec83e907e217bc06582231aa231e4200803f0f8f082c3e381f48f731fac0e287e1072202ac02b87b91a0a35841c98d4b0fde33c43fa85650d1200d483787f28f8f03ec3e347f580ae341434a86910aa21fce0ee8d228f731fac0e287e10722015c1cc83951a0632d46a4847b19de1ee434a86910aa2077469047b98fde02ac01180130042159419b8689006a161c837836310ca34841f885ef0f8e1ee463e43378046004c19b47ef8046004c23487ed8a220d823f5c0591a5634c41cc8d2e8fcf17a434447e1815a02a402c86390c5e19bc24e85388d5f1fac18b43eb90ba203c12a87c6838b01646b38d570732358a0d7c1af002200ec1c8802300261f841f584331ac60e4c6a6846706c21fb435786950d2207142a8c0ab013609ca1f5c03b002206bc3f083910aa21f9c1c980230026198c8c183eb1a511fb623385308fd702b402b80230c1e01ee03d80c28fcf06bc3318d2e8fcb35641ef8c7c8fc306bc3e847df89ea2c8a3e8c0590cc634aa3d9c1dd1a3906be0088059035e0e841cb904f1d52154c0838f22835f00ec0d780108f5b015c3d1cf9f03be3d9a1f5c467066f0d941b085eb0d5d06be000839100b2008c00f8013035e119c1b2836101e617ac83185590aa20cdc0838ead07363ae219bcf3107363c9a0d7c059035e0e6c81a8e9f0aa60cda0d7d03d1d46154c0838f1a8193077c064416180b2015c7d288791f4503267b583a51ed100ee01d805900be324a01dc05f0076004426087a08077326c00880571912320464680ad009a1e8c6428c970076100c064885f06da1eb40d7816100c2019c0318c63192a320c27183ea835f015c64480ab013608c41178223193a323c8ca8c8a82c305848b486e3035d1eb602b8c89034e321a0d7c0fd039d06b60d781ad09dd1e8e2a987a199320e6464b47498ad2174c2bf46eb8c7a18c424e46af803e004c83180f28d47159c2be469f9eda077c7d544898a2a1b62216c0a901360682211c1df1c290efe74481071e050d061cb8ff8866f041c78c41cb8bde02241fe41c7863a0efa097c0a9003e418c09741c580ae341c67981dd1a4903e607c8c8518c604ec64140f981f231a409e8cbc81f304fc09c8c66806b008c00985e70b0e0d8a008c0a9013600d43f580110cc603e40e281a1038e0e6c1c98d2908ce1aba0e3c663101507161c880ab0136016402b8023002607146958f89023a0d942db82730fa107161c880ab0136015c011801307360e4c67c8d2906ca16dc13987fc834b047469540f581ea1fb207cc2ad0152004404d81a10fd6198c05580f9098616f42da8273034a20e43ef8efc834b015c0d2880f102203f40e68e6c834b02a404d81a100ae069441b818901fa212c73641a580ae3bcc72980fd10b503e60548011013606843f58663006a016402b804d0f4620343f08f051de6333c72984030526031407c80fd1e021bac78782310d46275a07bc5e10f65016e133831480230ab4008403b80b200ec1cd83a11c6500ee02c8c9307263242008c7eb0cc600d4008803b00b60e6c1d080591d163fd408184671c4d016e01d87eb0022132425e86630fc2207407e80f701de016a07bc8230152026c0ce87ad030a394a02dc8310349)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a5a5c1c9f701fa25722e6c1eb076e17325c0c09f013a0bba5bfcf411ebe17247ad4b7d86460e2a5bdc66915652de625f85648b2717d42c94b77856e0c425bac68d099615925b9c0a10a712dc63318e8896df1a4c84e831496db195432186318ae618c2326c34908e1122e21e864d01fa147c2454b6b8c9a2aea5b4c33f067a28b226ec697055d122e24584dc83cb1da434e81e493d3174c19e84b513d12d9e159828492732b3c27a8aa087cf02141f346b98d7224e25a6cb4d15d52d9627d84f315352d8e25e86d896c314643cb4b5f867a29aa4f7c4f3095a27bc82b4b5d82063a123cbc5e706d11d76334907d0f2d1af634d875c8b2b15ac32585f5039a1652245c6bd09152b562588ad492ff25fc07e8a9296b31d8c1074b57867e27a25aac49b093a106c29a4b53896e12b45184a3f896a12a451f4b51814214da466c259121d1e0e466858c8d331a643c1415582aa011c0ac477b8bee1dea5a6c5f515c9298620b83d094bf062417e48d591aa297a0aac15502b203340474361803200bc1b04a5f94c213f42798a5e94c3298427b8a989697287c27e8a3490f319a443c4b499f1e34c40f08fce968f15ac2fa85ca967b03bc28b8471166719041444b2f965e40ac2a28f16965f150429f8f12964b3c54814854320590a5e0358296925302cc05082708bbb05540ac80cd034117562ee85d50bae174449445e58bca0da2591c5710ada1f0a545c43f097a11aa4a3c11b09bd21e63358ad68ea319ac43c45dd8bba2a2c2f189468bbb176c2ee89268d7b1af43a84b218a3e262258dc05f02312c0602483628e2319f43884af1953613dc53546038bd2180a56ac33d13d327a43cb4a75867a1b2c4f4cb510ecd276619f833d1455275e2b8858893ab13d42808a76939b1ae438a4879887621e2314c33f0c51235627a850109f629d2468c5110ab5216e42d8766919b1ad48ae48798c8e2c02437c7470d360462433c0fd0e8e1a6c08a486590ca219c46884fd11b9219e27f850514c1219628084fb0a06235242fc24b042d217600d808c90b71a5c22e47798ef2117242cc32b082a0f422bfd07d0afd215e123862290a7193c2d64851830a22ea426c0b105dd20be01a882e9097008c056858e88b7116c422c6970ecd210e20c8241040200bc2c7483d8d2e116a41dc42b027d20e67e68efd0a863f4241bc4510c851c8606587208ac31a442b04835815e0682418c5f5155d164e1b68592905b0cf484a48298b5a16d41c348278996156a411c36d1c7920761ad8588903305cc05a460384ce180a408c5d90b191fb612c87868f4b08d4139473585263e4a398c1690e610b8e33f82e28e3708ac8cc400b818a002a0a0c2d10281151e28885468bf305ac2fc46cb8ba61e92361c0bf0e691abe11c89cc886705dc4ec422384561b2a0e5c4090d8504be0db87ec818f14640e5405b8d26016a061c4fb1075008601080ab0402007c05490b921ae0f4c14880d700b20f8c011866f015a163c06184090d5e015c1eb8223025e10cc29c847502ce01fc89080c70e360bc2252c59b0949203e3468b54901b0a541e88441064a11c2405c41f048202d23fec7fd19da07847a847fd83ba077c68f47f98836123c15f47f5897611aa3f9c1c10bc2214a3f7c23703b11d860e085e103ce214c373c7610dcd1fb615181d68c5718ac22b47eb860e157a3f0c41f02fa14d22e1c1ab0b851f6647382d113a11f463e887d90bb6176454147d98fa22bc42ef8a8a8fa317442ea85d3150903d607a8ad51d911f1e287846c8f7f29542fa8a588f73295419d8a888f5b110426a47a1817e101c0fa414189f20502318c5750061180e349862289cb16743df44d9836a1362070c0e109ca0baa0d7cb1b03c206ba300c26d0bd209ca2afc0d10336068413682730aab144c2a7c6910fcd14c630080b30c05129631886370c7a42c4216c23703a905860ce82f7033503262ef857c806b032401a8161085a0e741cd8eb6885b32dc1cc8cb487d7077465143e78a32056a19bc51508e10c2e0ee8ce88613051404642af89ea10ec22b41c583ba332a01ac03502c3198c0b0413f919a152a01cc2ff05dd00d601c8103006903d609f81391b4d00d601a81050071035629b8d66806b032401a8d4b0726358201ec5eb20c500d601c810119b6015c682842102c203941c880a90136008c0098d61007a06740d0830b060234fc14988350722015c3438531006a11b407a86330c820aba01ec391007203940b0810119b6108405680a901aa00f4185855b0d1214c43b786d90a7100f61c880d5019200e407281610202336c6b0840300ae341405580a9013601340118013033604dc0e28683007614c401a85871a4611b436c83630446032c83283d907e20fac63f80fb00c200f488841c5819210843448555053e0c246b34161969600e208fd015201217247dd40c9823e032402c80570fb23e22064c11f066e0714183805907c602ac8378621019210b42ab8160819301640644337823e0cdc02b80591dea077c7764337823e043401c41c58f72016459081af83be3d3a0b0c03b0d11047e01c805919621f440828d5481ab008c009850f0fd9010e02180d48077187c8374039823e00e402c803b1a5634a41c98d2e8077198c01d412f8a3a02b405480590046007c31c862f0cde0f4c30790b90942120c2a7884c823f) (ReplayFast.packedGroup 6 0x41c6b74cd7820e35aa66ac4071b05332e0968d6c998f019411591088c0f107c3034cbd813e02843044cbb85fe35e2198c41706610a961528d78997307746b84cb38806360a658c0cb1b05327627190909937078c6b841578bce055a64acc951a960e6c81d4c9587260e5c6b04c9391e62aa44f386d515a1324650c89ed05b6266a645c997142a0b6c4f34491892212343214c89922e240416d890c990f3c2c667810b1ca5320e2b3859698fb042c08881131bcd081663e8209040a364263ecd8d040e398a1dfc3bf1a5131e64828e3698e331c471f83df1b0531c61f283db1b011e861f287a08e731ce449983c098df2b3410d400d801a0dc246dcef30ac739b40838cf889b710ec2b184da918b31bc46d84b5118931be25784a9118531ae4c389cb05b6281a634c9d113120b6c5054c6793fe0b5416688aa985319b44da49198bbe2462446c2d305aa223240ac019005e0d921fdc5eb07f50eee21d80e708b101ce0f6806f00d201b403580731b7e367c1dd8121100d03d607a8c28898b131437643fb8a2a0d5c1fd475b80d201b43ad47dd902a1f72630c209040e384262fc66f0a0e1a2262ec5ef20c52d9e0818e24852f09ec5b3415380d201ac0a980a301320684289829698b3316462e8c6b040a31c262ec2070412338a62dc50709a122b64568ca698b331bc670820b1a110d3e264834e983f17a41b442df805a113416f8c1f0909315e47484ff159d315610d80cf819e0232629c5d90c253146294855a989f138c83a471fa1be1c7a589c56716251d762e9875c90bf05cc1bd42f9859a0b6c82c82f903d6217a03ec07d0439313612c8c4b85b6312633682cd20cd311e1218c4583a606dc1424c4383821d22270c2430f750cc619884e10b1d0836167820c86fb0df424e4b91972240ea153c6430b5a42c4153472980321ca2153c243054e074a620c045012530fe2758c3d84fa0a1261dc51506ae11aa5f9c41f17e50f3e22383ce98730e9c39582ae8537073414d4b9d973a0fc42f681bc986f013c61b492f84b224ba61bc05100aa32c261ac21104dd30ce5d9832500fd30be024846a88e3145c23847f5887e1fd2120c24104012dd632581cd16e91a9e82c82db0d4d30b632385030a4d30a66c28e0102763832612c5c910551f3e3e780b49847091c30347db8fb6044c0838e909843308408981071d0930866118ca897ff30840898bfe984704246914c2199e2042465148ed80520d8a00bc01711d90b2613c82c8983f05ec09648ed805a0d8a080c1011af122f6476818911792cbe3468564964b2cbc5924c1d836a08f40e94c1b882a0cac10748b78312061445b4c17982e284c0c288be982f06240c188ee982b08ec2e2849e982717a410b4c11848a076230bc24b0c2d303e28180e708b921be437845c981b190431a849a981703bc3b742b185621e6a604c66f214904fe336818505a204fa603c173025930162f385ef04dd1cce3778732980742c40eb4c0188120c741b8472582de1c923d6c5090f591cae39f872a97ff041c7344bfd9d0e120c7f44bfb9fe616447f440ad815a02ac2f48604853709e414d4bf9a0fa03225fbccf90b2234aa14fc4c3053d2dd613c82db0535209e0dd82008e371444413416982d21c6a0d1c089034520762888b748f1f17bc40e43f78a121e3a0f8c16303e10fd61fb868707e9097e132825f016917fe2f985fe97eb096483346d589f210ec07384590daa05025f9c23b13592fc605780b10c0d0fee034806f07f52fbe24e8bb109352e5603580690132028c5ca4b978c6618d407141b18a1a06c23a8c4f50ea106c65cb84d1036205ec05a4b4b969613ec2808a2497db0f5403f4beb813e20d25f4c17305d52f967c281df1a4d2f8e2248332879b086c10e8261040108360f6820c84bb0c5c12e83cc97c319b433489f097bf0d342218470974b2e94550850114fd2f1e0378bc697bb3d8c7eb820b1ba92f6e5ed8fb51b8e08247a94bdb97b608141058dc297b736d41038f4697b33dbc6f1820b1fc9152e27d854a84db0264052826c97af03440d04bcf81662f3a5eac24f03d12f4e05790c897a30b344864bcf814209b212ed0d322760972361c0410d852f3602f8d4a97970f945174bc982f20baa5e3c32500612f0e305824722512ef65de8e0d1932041c6fa4bc1839a29525decbbb196e043472d4bbb8202040c66d4bb983c23f725dbc23f04012ed62e481f29767183c03f43cf86620f3a5b9c09d16e5182e123860a9763106c1c44ba3974638ba4d4c2cf05a626a2435c32317411fde4358ce50fee3cda5b2cfd71ec608147df493996ca24e25d7c0e900612e8613e827f006121ae4358ba084a308c41284ba9831213f45d44bab9fda15147804ba9884a152a5d3c135051209f40184ba589f613f4535486b83c6077467c403f90ea00fc435472d8e5a3fda5d1ce9b020634fa5a9c4b316a52e867bd87f71a2d2e7e7c78d3103be3d725cec14f0d112d3e0448b4e81bb144c3ba40db81b603743214b9b99560a4c6934b9982ee14da0d1c51903452e5e2868484972b06840a94b9393420b6c4f94b918cc63fe25c7c4b120752e36044821a971712d45254a05940a12d45c54a05940a12bc4fa4af193aa2bc25c5c4a913ed008e009802300b20d9c1da4b89830215925c3c33d0eb92e165c284b50952290a5c2ca3d095e)) (q (ReplayFast.packedGroup 6 0x58c11591690dde088c66540fb81662ce4344862104e6038e3cf8d78801b003400340d380b202d40148388801b360c2c58acd1aea05a40718d89046e1ec40698d7f18c600346c382b50c3e03ec6378bce81f70ac43f740e38c3614c2069c2370176360a065c40307261c3205dc0cb063d019e068803999ae35ba007c2450b3e1ec2004c2a31af100160338d7f19660014003c6a71ae5001600480051ad6090c6bd816d000d00160028d87001208f46ba82451b1201940da82371aee32c46b58051048635ec0b682f50176003c05980d3005605a41de8904801f003c6b680671afe133c27181cb1b0100260048d8300ce35fc6b580d30056318c1cd81b70b160dd4393908503a60a3412d84008013360c0028d87001e35b40338d7f1ad606d4015847508f6361407d8c63020e35bc2a980091b0200e40054009882e313a002c02b000a35cc0048243078200146b98d6b02de019c6bf8483036a034c2d386a100ca052201cc58b03a900266bd80671afe034c6b580390e4a1b248cb86f5000a35cc0b7848300a206d42d386a1198e002201cc0051ae60a346b5816f0056075c00381d2800b35ac0028293007235ea002c0671afe038c6c485911ad605bc24181b501a6169c00286a0807332e46bb80671afe038c6c48591020205a414680391af104060338d7f1ad6034c11a82391aea35ec14986c50e49038e65c8d771ad605bc0338d7f090606d406981690476169c08086a101c60a341498d6f1af60c0c1734101805601941008d7481c732e46bb85a71ad605bc0338d7f090606d406986a102020a3414981711af5003e0928d730ea6003c6c48d6b003e00940b4823b0b4e2ed40078d891ad6059c03180671afe01440da83ff0832107c17a8d811b0e360c8cb831d090606e41b8400f824a35cc3a9800f024a35cc6b582391af60a4c2d380e2801f169c0928d730ea635ac0928d7301c635e41498d7b001e0592071c0671afe10446b58167036a018c02891690dc604946b985910921003e0338d7f082204946b98591023635ac0b3806300a206d40698b35166e0a3414080e3086e169c8b482f50d421b8c8cb84871972073c00781a7035a0dcc372805f03d10496015812b024a32c42168d76824b046c09581f100560a3c11e8243046e35d46bd8d770e720492147c12b036d07c60338d7f003e0094015816907fe10442078d891b0e09140ed80b50502038c227844b16e504ae015812b04860a940e9412b8b4e162c6bd859f0256019c6bf8d890822046c5cb8d6b02ce018c0da80d300561a8423d8d8503e235dc27582810cc60aaa0f8c58b1af6167c6c4812b00ce35fc2088125029346146ba412580ce35fc6b5806302ce034c0da86a108f636142418d8700a245a40a49189219a049416184ed026e07c4179828f1add04ae0338d7f1b1210446b5816700c601440da80d3005a00ac0b4828d167e35dc65881d3183a462417a80b31aea43348cb82c30256133c2c78d81063a17e41bb83bd1b0d019e6b58067063635cc6bc82931af6318c14681690c4a32e401c8d768c4b08e40f08d7686371694631802d063632ec1c4431b80ce0a346b5802b0166076c6b982931af635e48688cde80cf35ac0da80d3005a0c6c1ff841b082a361c6c08d8302de019c36d86a108ea11e46c2862507620e2a312cc630b4a181218dcd83005a33541c3831b1b0e1894631431b8db600b466a83890b160e1c22584751ad606d40698b3902de10143508063000a35b46b980df06351896247862499ab318c65dc3b10c491b1636285c2976b337405a4b3f846e00ac1e049058d421ce614681d68b57163c1e8850b09a9169e36d8d828923073c0d38d708637169c2d58642836f00ac0ea41b5836a087c01581d3036a06dc6c4823308010ae607f9087180106e61cd8c62836f06d410f802b057106d66b982291aea087c01582008197032c59c81b7037212443128c62819700bc1078c1b01960e2c1ff841b1b0236246c386a71ae606d46ba85c907620ebc6c28c631afa241429f831b0e721b1a170cd7b02da35aa0b8c24702cb05a401c400d801a05c40b28d7b1ade32ec11c81691672157a006c39b0db6104402a822d00ca0b8417a9085232e2ed459f85911ae61fbc1468d6b090600343924b3f80ca08b420880550db60bd48cb839b167d2ed602a86db05ea465c1cd858b167f2cfc6b54861845a2ed215ac58b10c235cc11b87ef04e60ad46bc48618b1616444308d8882d305a463147539ae207746bb416982d218163028d728db7031463146a798c618160ef8d708bfb0e4c3a945f3859a1a9a200c2a51af50c7e2d281d482d3318c0b48d891ae2078c2008d7682d3189466b8d6f19aa013c0b9817702ea35ac6b68d871af605a46bc8d730c0a3384119806302ba02c417a831f0be611d424185fd1afe162c36d4169820e35bc6bc805102d233860628d82967f120c1ba416982ea35ec11981771b0e104c0b98d6d00c6057405782e105ea46d42f986050bfa162c0ec8acd051a05a46ba4605815e18348378d770c22360a200c0b1015e186c2cf8604801300246ba83770b162b321e0c28d03a5032e20e820e8173100418d83c0800f162c6c1823d1aea019411b8d77048a3624028821f0196101c3088b3e800b001400380b88e4318443904251881a094266fcd6f020e318a66ecc6301a2) (ReplayFast.packedGroup 6 0x20bc40980a90136015c43a81a1031207142de855091db3334728810b1dfd234602b88d102163d4c0ef8f8291a3015c73181df1cd522a662c8bdb021601c2445cca1020a3212355c0ef0d55222602b81e303ba34123edc7db1d39220e04485ef043921ce2f680dc90d7177c2b38bf888e303bc5ad84708ff70ab43fd485790ae3d623fdc82f015616f404d8273102602a402b82ef11061fec12c84d290af16447af48298a1e156a413c1e31a0920663ed8e9a898b143c262480b847e1b5a3bdc0b305e11c7e38f89ab085226ca38fc425085626ea309c5950ef6184a355c51708e504f68c28214827304e409e813b1c1504e600281391b590d0e215833d18710c662e48fca841b01ac40c40cb8d560832020c3e500820e4c18c80cb0e3e0d0a403d213129502e62e480b88fb71f6c2418479203d1f6e810847b20591a0e23b8e8a889f1a0c2b2444d889e113401842fb90e60bec6cb83e51d5d1ec6283868d18a11e7e2b281770ab517f634684c10ab508a6230845083e706ac11481f289b32d9c69342a989b2434c15441f78bfa07dc03a479180da202a3c5c17901291b6e36d88b28f0b147c52147798a0a14044614721880e1c823b9cc610009071e0e3894918011d76280833f10b60322253c47708f23a5a1d3c4a7212a1cac1d347538bbe2d1232cc5670cb11d2e17085ac8e73061425986d48dff0b6c3c58b748dcb1b9437f8b748e4f19143ae411b897a046a392c32317611c4638881408e470054476471b991e042c6f8470d82123202176c2ed0472215a36dc6db117d1c0e21f87ca8deb0b6c37946ef84e60852372c2db05911b8e47184ff15411b6e16d88a6845f12d42598a24845708bc1158f728db3349c7aa81e303be3f1c3f78f8485430a8417446d78c6a18ec32088268baf04b426840df81be04ca2d3c5df0b4d0eee27a83ba82a70adc0a944db89ea136a16fc3cb05bd08362eb820c838f10240e340b987b602e22fec4030bf91b262f78c088c9b1454326425da1c609721a7c515069d1b161338c128d4f1a3438d452d8a1214b211ec14b047906c622381b0879b17a41e646a18ba62d5a34cc4fb15a919de327882884a3014c1284629820a2eea312c51116f118862b78b228a7f14fc7f64309819a0c2230ec48d0d9d04ae0958c95073a0e641ca8d48825704ac30e83a3073e354a30ed031074a3512095c12b206506960d28ffe8c33143c263868d0ab5185e34888d0885b1a3c2164605848607621ffc4bd07fd18062f486d68537192c14d45f98a2e1fd22e5c4c90f2116ce3318f0882cb05dc0b245a98fe627348ae455d8c8e15722d3c5010c5106d632381b48b4719dc30b83148b3f0b545fa412b825641320a4c6930291152656c812111f5081e7de8dd1040e3f4a299cf0f1d2a041c69a44ed8c8a191c51b420596a628fc51a84af152101c603882051b1d138e5d58fee894b08e41388491813a21a2243c24303b5112e2c385be885b0adc208430582420b440c182db02820c141644411850a18d4332440f8c72117c34444018ace03221ffc43f0db211ac0248363064612721e0c6130d3215221dec68f056e1f521bbcf371eaa0a4c732437596d228ec19d8a6886e7041c0848c7e86e3187430c868886b3174c5c343378d1e2dda18ec59f18210c6e18d888b059a222218dc2d3059e22a2183c05910d505ee3238778825b04b4099817b09090bfe6a483dd1a8d0bee4398ea080e301c41028e61041639e2170c763070d0ad600c802b01e50aae04f8772854b03b40748630854701243a54091819a0242147c2db13fd038e0f680e28503172c38182c684b714cc060424585a216a40a0423d819a0236022808c845b1d8c1c541018d0e04043c282888447305c0cf8f0a83e32e845d98642838b07c40e28ccd03be3bc20e2c1e3038907c67748cc903c23b9a0abc5e902ad07a628a879683ab179c348905a839f2e8414440c9867e03220e5c359066d06e60c182fb0d6a14142c641b58a0606d20dbc503118d06d6073855c835b01bc20b89a68353147c4f741718d060c3a0b7c51f159105a656f85d915d50596845853682c707b41b68fb68293099c187412b992a0e846aa4125891e106c0bf41238fb6321a08dc43f187504061a6835d08d22e9a07dc27f01d20a22071c5d1168d03062f68588817710e419f850108ad019e0788288807317bc5a7400f998a3b440ef8eca801b091c4d840079c9604ec6c94005800e35dc63180670009002e2c5837480130c8c1c34005800a001e64d8c62800b35dc0028d830d4e35cc11b85a5017500160028c6302d2001c6ba806d177e1812003cd7f001a360c01c80071ae600246b540079afe00346318d83000e36048e18723126600140b4800f177e3624035822d0b92072c6b6800b0246201a01cc0071b0235fc6318d83073600140b480391ae608dc3d8800f177e09cc2d98c251b1100e60068c6323861c8c88a81ab0452002c00e8d8905c2218411c91aa8013100c63186db009e35e417f8d7b05c20a4c66391430b85001e002816900de2efc00340059672001434380390d4e35cc2528c6f0182168c59980090c85030660e821a8073318c5e78d79060e00e2002c0b3167200141388bcf0c3e038a002c3ff0166318c027800502d2080c07d861f0c0208446ba8d7100ca06a46bc906f05fe35bc0ad8d7b0182))) (q (q (ReplayFast.packedGroup 6 0xe2c196846a839719040e546e5859a1b92193c4c10f6108a6193822885bf142c16f447f843a11fc10d42458cda091209fc4ff027d0ffe32883fe844f089c39048bb819a2e72350c5010d411a662e986988b9b2bf4080425b95fa096a0d0c6490341068e10685cd034522c645d818911d5224e024875885af224c16b82cf1161224e48582d1112525b619e833b12da03f452e4a3b8caa18fc51d85928c9b1904141864c94c70ca41b3c04906cd294619e896c947f0cf419d89b6809702140254985932213ec4c24a3b870616b251bcae909f62aca4bdcaa909f62b7a369c3070da5228e62b84f309f223ba44fc89f0a0613d4451489f92f613e444f464d8c9a072a4d8c3831361072e13e877f0396164a484c0fd1529237e221877e915f238458e88e481130cd40444891912222bc16b890891230b3c16888908c0f181c25048d7951e140455a437d8caa0df2282c50511be140446b45058a0614145334a3389761daa43bc30f062206341e447798ef221dc53c4a2585ae24324f7c85909311e2e3c58179139b1e4c14349bd92f214044c3497d94060b6c4de4971939a25c4280897c931f263c27d8982939b13f427d896c9377284c27d8a0693670c440be84a09363112424e49ad8c8212724d4c285051603b42c9403f807e0a224d3c9a917a2245a08ac09f0339001e00381148e9309f43a4408b8036022a4a4c33f1405227644e896d0a0a227a44ec5030a0222724a3c8cf0a0a28ba499c4ff119d24662f787648a9315244f9490f869a09f43bf490597e20bc2481c50309f623ba2ebc5070bad23463d2815e81b7036c07948c3878611aa226c44d090922360f68fbc9097212c53d8501153d113e343844e84bb097403f46578cae2fba444c1831179221628f8ae490fb426c06d484b89f613f4532431b8636212c16882d7120521ee3b68a8090ef140454e487584f62eb2438c09d16a1215633784410c85097603d825c879b0064144804507991dfe078877e90970b5418d482f985e11b23bfc0eb006106d621c81b48ef313f427d8a62855b0ab441788c285730ae43bc8a1e8e0705d43bf819c897312e4381482f855a13fc51a48138a2215923e3c1c10195022628c8088836f06dc40988c287730ee43e38a509027140c27c8a32851f1ff44ae87fd051e268a3fec9b505b625aa3fdce9b1a7e041c78a47eb837607fa0f2c1e50fe51f9620d82e08faf01c40858c588917048424547cf8d0e08723e3c3b90ba2293a3d2c0a10162066a3c8c10703be3baa3b8c4d7038d1db63b683db8ee20f741ed8dc88ee33fdc1f28dca8027004c3f283db07ca31ea3b6cdcd200e0f7c7fc41f783ee056206ac51701a91d2e6108efe8c7b18f4320874a853f028c057829e8e930ad4144474583821fcc12781e48dfb060c2d4401180221e42226c0110899073e00881ce84b7004412d41ad802206b2318c0110c611b4e0088b6c854b00441524101802204020f8c01103e10036008800c8d8300443e7425f8022097a357c01117e506c600881b08b7300445e3459380222e822b5c011174d157e0088b6e8a9b00444d6444580221aba1e2c01107890b9600882e4831f00440c743eb80221d121e4c011213902d600880b48063004401843c3802211121ddc7710ed90bf616a818305f906e616a81b88773174c2ec8a5685ff223445a82d7121d0b262f089188573140c28088c0855b140c27d88c8853f004405886fc84d317bc4024261866a031a044c089034605641db8946836f13d40db424d82420eec36982c88197032c3a4420d8bde2e32065c0cb0ed102ee0648845017507de5f4815a815705cc0a1819a8153120c0fb403f802203b45d7402180220224441826104d2146443e8159041a00e41e483cd00562fa200fc0d10f49004e17f8c768023004c054802100220adc156828b085a131c3ac801f10d21b42008c0110a3a20bc14f824d0042004c145842d050a13243208759015601e40a6803e81570084126868f01560c5212bc2d10369093615b8020834315ac2c941678bd60ee2093d0011f1e1644809401f8042007c00980f301ff1a5488940d581de0f0c320846c815b3dbc6b381df1f5902ae01080a90f3621a4188409b999e34cc2a18d2e812f120c06a403f89aa00fa02cc5e70a99015e14486410f8d00d612c8c5280431fec331802080472d747114021806a1fec01080ab0152015c67888890046348a02bc0570ff6008405580a903c22344011c7eb0045015e01a8021015602a402b88851e7e157c4448f82806b008405580a90b72157c01a88d103c2078c4384035815616e401080a90abe015c01a8ca9009b0fac6524035815616e401080a910ea157c04d819b0296050c09b881300b2015c026803519ee33fc65f8c6d10e2095c126806302ce025c35486b70806215201ac0ab0b72008405488750abe026c0cd8143026e1fec02c80ad03ba3474660847b006a0a3414990d11a3100d606b816700b2347401a80ff05721b043fe90cd024e133c42540ad815616e401080a90abe026c0cd81a1105e204c6718259049e016467580210b7a16d406e87d710f602b42c88cf490eb008405580a910ee21d42af890703ba2c2a43ac1110216077c6f446ed8222042c6f645b98046015c2a8c1c51842044c0848bff098b07746524023834220bc2a885b90dda131428880228343) (ReplayFast.packedGroup 6 0x5ac347864f022a0cdc187816501a206740b988750f5a292c4678a4d12d626d4451848a822b0adc0b5864f23061a3c3c582b10e061af438c8315022a30fc051863d02c6190c3ea8a4c82d714c452d87bf14860ac415b8e9503320cdc845816502d5066635e871902d740541c68483200904fe050908b0fa5047e15b84c718560b5a032c42d0d1e0adc032811f0c9e460c09f816b066e0c3c84580d1033a028c0578bf102c609c443a8c3f10a610d415f828b08ca1c3c838876d14e505ae09f82b70ba21a3c334878b05621af43d68abb11461f64248413f823e0ac415b85af0ba20efc07e8997114e264c09f895a823f1a3c15b811f066e0c3c068819d015e05ac138411f856e0ac4347870302d60b72032c11f00ca2b2208fc68f056e0cdc187816501a206740b987ad02de152476f4065856e01948c182b1056e1e2c327868f0d7a1c643d68c23022a028c0b1877b086a0b84405811f02df05bc575411590d20bc408a831480cb0adc032816b88b216fa032c2b1056e434c38c838d00c904fe2158645027d059e31f833282c718fc2b985750efe0a1a032c16301fa39ec745836d00c9058e4ac899902c623fa032c9eb1285001e5c28841000e290c158884f000e28f421c85d100ca226c4a680e70ab9019634a82b7000e059c2d7864f147a10e48c180fd1956019482e8a2f0d42294a032c04f0d2a0adc33282b10a760a1416e864104fe06640c885570aa61fac60388051d1e3a4c73d8e4b0be21014062816b00ca0f6421787370d6e087c11082f104e21eec2694167800e213c15b82b10a621efc3a48d3503ae3e4c0ef8f5e81c7258c07e8a30800f0adc158884f0d2a038c003864f0b5e19940b38ac10776239a0b3d1830ba21a54334843902ce41741df80fd113a27a44aa82571149059e21c85d10d2a19a414282dd0c8209fc2ab8553180e13541df80fd113e27a44484007909e1a5407182b7056214c42df8749074e075c16e81ff03220f148c18167000e216c1d588e6800f001c07e81a1112e221c8e7888c800f001c8e78e9481c70adc158869501c616bc8c187b520ba1d1a3dac35f077e25fc4b687b48e8f1d1c4df8a931256224e12987c68e8f0efc07e898681c716fc3a383a701c62a5a448c8a5112206d2071c0fd01c51d1e29888311d291a6e07e8e6d000e0734465400787f2039c3a38def0d363104003485b9142216c4b743ab80be0eac67c81cd14dd06861fc87430cce06844ba885b80be0eaa1ddc50301ce1b2a071c981129e23f40d083bb01c5213e52d8695156a213c472850301ce017c42d86cb157d216e15b8749074e24d40ff89cf03da342a365c33d10b61b2a427c8fb156a140c1fc80e70e8e1a6c58d8181056e0ac421c8a7500be32ac07e8995074e0b72420c2b7099a1a3c20847d58c8218ec31f880b054e10d4240811f0f0a292a0b7c16f15b11dee83482a6823b04741c98d288e3302cc89446bd82fa1dec0bf458380d201bc1fa43598c8a0d62213ca1b0b06109a126c2d10499160e2a582b70d1e1f542c187191d22267c07e8ac68b072bec47c82b70d1e1f5426485bb15662a040738ac7087215744f840bd81fa02f22aec5030cda0b442ae44279436109c2a5c4a3085914163b68a2a884f02dc50d43ab8a06109c1d540b795f602dc52c44a581fa39b205bc0b715d20adc215805f1a5d12462158491062a092c6138786892306042158c27107511663f884670b990e9e3f882f791260a2a08cc42b030a017c073854b0d7a046205bc0b708590b5e15b868f0cca193c319850f0f96045e2258688816f0adc40784c7056202dc4ce8ab111ee2b1452b89ad0a0610e407e84590e8e1a6c02f8116817b3a5474786111cfd02de15b880f098e0ac405b80bd05ae299c4c18a391212109c74742dd862a129418842d7816e14c415b880f017a131c28282dd05ee0ac434783a70aae154c0c891831082175416b8be1078a0a14145864101ca13542ae843b08722ada1d3cac70a661efc02f8cab01fa267a17bca83157a293c458842706720e9a16ec5790b7d02f615885110b7e17ac17b80bd05b902de15b880f098e0ac405b8983147224241dfc05f195502de2d784c7016e14143e883bf1506293c478842700be0eaa1dfc2b70b5e131c05b835f0a0a27645b883bf13b216bc263835f101e154c5c88ffb1a52124453884271481124642784830e863fd42fd85a50b06077c7c343bf93b20efa05bc511056e02dc0c0855303220a14320809509aa23e44f886d515ad02de15b82b10d1e0c54188918320e2124405b4a9d8a1e132c21f865115160ebc24e4a9581ce1cae2b3875c87570ce407383ab0e5611724e6c8e309f22a6a3c7c1c1049e032a157c06d00d22c3a044c7df055e039404445c18bde0a243c7863f0b811e3e57e8289039e18fc3c743c5812a273203ec75b078a01f405a4201813e08024dbcd2d1a6a1724685435589fa26da1a3cafd0fe20a141a383550b25030657f80c08117022c1fa45cd8b9a2bf4033828917be0d742c9434b8696164a0e5c1cb050d153e33785070a9d2a062ec8af294f7093c49a491384a6244a53cc883003e0832534c47116860d344d44a65869a164a507c1e11f8d1b5e36b8216935b039c47b490b8c6a26b2458caed06da293a428c2ab05c9019e09a825b018218fc03347b19162060c4288a0e8e43)) (q (ReplayFast.packedGroup 6 0x19042d885e71812022c038830f0d7e0c6408a86e88117001c328868f050a19042d881310bce3024135876500ca1d1c848808a810f0834038400f856e001c34784e705ee0adc00780530bd61fa2007c5bf056e0a140298007056e088413484f10d1e1b242f786510b5e2c1425184e70c8209dc31f80df0aba0c4c12b80870516086c07281eb07ea0edc421885306d6003c16c8703023205044f28185116505060a0817b049a0614474424d8fbe10ec26d87430e7a150c352874d2256137c16385a30a9105ee0c288e2828305040bd88c9148a09344b3417b82f60b4416387010e8211743ef833d159505ee3db88ea828328d454c88dd0242017c66141198946324c2d98141139626d408c89e48283324c322887907560ddc08c8a5b0282233a08cc42b067a1524762400f856e0a2c07280070d1e2c1425184e7066e06040078c931db215240bd82bb1396279408c88b285770eac1bb842b067a40620a0c2d1058e1c14356867d0b1a05042ec8a46801f003c0bdca3d149a26d45258739119d003e649800f139627cc4ed834313c9003e43c8377067a003c2a482bb0bb205ea1bbc645156a2a6c1bb88e2875723bc55086d5159d0dde2ec82448627001c328868f0c7e139c06d828a84431a3c189822105b90c6606683f483930c6436f41158bce1a4c3f0862280cb098c349854b0791014e158854d022a001c34782b7160a123c273828b0eb2006c2728765071216bc2d28427000e0adc145868f09ce1d6402282f710ca092c0298303027613b4032837703920eac0ef8b9a875736dc5e58f8683933a3c7f682931f1904ee02f83bf1a4e33e414983aa80a7001c15b87650d1e139c1458759002a0c4c12f815d0406011401982f7066e05e402981c91986026c6398ccf027623220e4c8db03be1e447324065985225a44b0889b129a01942ed82d10f0d01964b4806512c1014e1ed805f11b614cc6948c731a5e014c0e487a087b7017c1d5cd2918e634bc1f2809486270eac16e420d90d20cda08ac2b7000e1a3c273854d0e920c4c30387f7056e001c34784e705ee16fc3f8811505161d240ff83130ef61a3c273875900360f44022811d0a0a066436f83db0419181e142863f0c821a3c27387490ca205c421382850c82194411d86068ef71a3c3bb80d105b9153615b879b056e001c32885b10d26139c2a68267050a0174320827f0eca1d1c00d88488ecb1c6484583368e8f098c34983c90712152a2a6c071085e0adc349830f02ea0bc2183c257060d152e4d9854d09410a9e153854a8d8b0a0c15146bda1221272350c2370f751a6e58a81df1101124681483a120350a1e32a908f093908362488960834331c463c8e34832f11ac3438588800f001c15b842d032e0684266828704190a7e0be829e841b0adc36880ff04722c9c15889a9005e2edc1069119213209c20d0cb43034211c20cbc2b705160ac400380ed0d360adc36880ff032e0a1431d80dd04ea446458b469b800e0adc216881b0999157e75b88d3196d121e06a835e86e7366c1b98dae850f16dc2af8007050e0adc12b85b10d3613341af836501fe1b445b0802f064a01ec15884868d370adc40d42878abe0a1c00345738a2e14641af42878d260adc33285b70c5e18d45b082870ac303bc1af455f885a15cc00382b708e213340cb8b270da20ac42b0817d0e32157a2b9c0070a2e144c4204313862610bc0e943fb8b4a04aa003c2b7000d01962148966800f0a2c00383fb00ca001c1428641098e1f2a2aecc3f09c20c3a071c0e319f1134e29c855a80cb0194216800705160a1431d869305621194402861f084f088403843fb88ce10b21e1d0b507f60f0a032c00705e6019421343d59f1e042c73643698b2235a2153c2a71a060e8c7cf42a7874a0e7c67e4191869202b20b8c68f10a60a9c275830e81c73e241cd8f8c8083352c6b08d55008231fa04aca5112e501c615b868f0629001e216855d0e9207fc2b982b1000e128c26682b70b62155c0c8855306d20a1414582f703ae025417185e70c3e19043ac817109aa006c26983d50d422484038876d01c6258434d8a208d430bdc08e431389d622e41894573856e15ca334c669108e33c40f08f528cd33e0c4138f3e8c07012406d457580920d922b9c2b1000e1a4c18a8311050a0a2c17b861f0c761d64344801b008a10b416c84a3099a16c426985110a0e0f5408e876d135623044b08a1f049a288a2aec749000e1b141208602804715740f080228abb38740818e7486d313342ab82850c760da22a5c54b1a0901ce41588170ffe1f043d780731041152e7d083a11f55082679b8db704123dca269c71907190c6618c81e1136d0c667d883191fa512460e68a28816f3fc474982931f21001e2168007094602da1fec3fd05291166016801b01e510be04f80af03390f166de8dd70b92376a1ddc38702550eae06883a7833a02bc1384393848e24121a4ca4b0f0a29321a0cd131ad217246ad42d79a1a353c2e48d4684af012414542218e060c3a0e5c3f307c20e4c1f141a5833234d41d08ffc823b069408e83411a5d068623383490395066680790070b923ee209fc5eb0ec9047e144864108dd01962a58064822b02cc09f4065823e019408a416b8f7e296a08ac11f02d60454521416b856e1a3c0c58bf1033a0cdc18a8163856221a208ac11f056e) (q (ReplayFast.packedGroup 6 0x40ba033c0070506019c07780e901da196c33185b704b608b4049c12b124205ac137853105d20a3c8178fd9049e2812033c6630cbe0b1c141865b0b6e08b4298812b02d6024c03383c7040a075c6b48f7103be3eba049c5b7000e248404982b5040a075c1f54093800e09bc0b58531033e03c409f83f7012614bc1a48bd904163cd2163c0070d1a16dc1fe8459056a0e2c09582c70bda417410042c78d1a109c32d82c6884f2c7c4098c40858f2484003826f02d614c415a81d70d1a109c2838b2f02fa0aac5c081fb058e0a3c598442788b211443f582e9051e2cc47e043fd87ee086a1f5c26f0cd10da60e2805f02122ffc2628c208417044c0848bff1842082c63240418d3634146aa8369008104060808472835f06bc7a743e7977a281463e88c50306222a1edc25914f50f260cf8bbc87031a7c6b0436f883e0dba09cc1391d8e04e45818dfe801f0e0400743c78bda275a1e2c88f18360e2c1968484878719bc62e43c18b4e1d5c5d443bf96c20d7a002c0050ee6082c70f43ab8ace19142be8b130ece189c41e439788562e3a19bc33716bd0e560dd80ca86ff24f427d89308043039401043778c7631721b9c3650aea0f9a02ec5e100b90d9e50982d511dd0d6e0dd8201840211fa1a5c4ad06950d5e1ab83c285a30b4438841b5895206d21a5c4ff09150d0e17988888677177c2ec8a8e866f0cfc19d8a3c866702840c5863c863316e42264201808a080218ac43f069a195a189c4fd0f0d0c1e1d9855a8607073455742f798d20a3c1b68c908403080406542dd9dde3be40ef8cda807f18fc2b78571007d0b3e60b81c485970b2c51288b285970b3c168889485932f947aa42c79ef23d240ef8d1485773ecc7a181dd1ee90ac62cc86ea84030804046429f80da01a404c80a50ddd0a6e05883d084d70ca413541f38dba07ca0d7c1af0f6633fa13bc345039d06f60de8b3c80fb17a403e426b86ce0a2202ec1c100b909a661e81d683ef1a8c0fb875e84cf0e44003426585b6167a131c33f10d508362ef85d912ed07de37b829a82430484372415583ee08340aa424589f2091212bc6b90a41086e287821b105109360818ea48487086c2ad423f8ee6383a110c577106d059e07580f100620ca40b3421b96e605f210cc9030dc507264e6850303910836023808e841313ec4ee420793c613ec4e441f98a0227020f5c50f02f9032619f845b0191076e0ed8113021232b20edccd1021639520e4c4f511d106860d0801302060bea0d8c4670325069605981da83332034296419786e62c54105874a82f70d240bd419388b215d20bec79f033615920bdce311e2e04346a0416781e2230a02dc17b02ce016a0bdd0171a6e0e7480d417186ba29920b3c3a3072a34e20b1c35b0695055e3b1907f16b1023e0fb808f013a0baa0a7c0b31099050606f84fb169a28da09dc64102cd04663378832822b279450982db132503fe10d81510d11037e55a88311565034e1648a270bc6247a065cc55042d022e8128fbf0b9240ba043d0291a7e0e6c80f40718c7e1904487819680cb124469f405d8c8a15fa02dcd3f072e407a02cd17b15a1003e1e38332801b1d8c24e40078562003c00382b70da21a5414f80ff02c61b42003c2b72306003c15b800700ba016c00685ed0fe22bf4834828b050a26a41918635100a053402c405b8d261f9c133805b0292053c10c818d047e0bc2006c05d001a01b40348215056e001c007805d0d1e3174274835f001a021c03280990146029c05286c100d20c0c038408780de01a43b6881680e30d7c09d4065801a028c043400d801e001c274805d0d1e31741af82b70ca226a4017802d003611242df8631070605c45f1841900ca06340c9800d04be0c3a032c65100e20cdc13283eb0941017603285b7056e0a2c02e800f056e01944d4801b0d1e00f404583150326023c017830f03f2001c2d790690ca2300c0a688050b0e1c6438380cb023a216406f40cb82d6081c490408b856e0a2c032892900ba003c15b89a9005e255c347803d000e2c1425185af20d219446018a69093e032c0c0818d01020c0c0a1887f0b0e022c42c80d302d6141436f8b7f03be34d2069c11501a61b7c5bf819903be428c38f4115822a2d340d241158eda29f2045c5d50496128428e811d169605ac0458a4c81970adc34782dc80cb019406582b70d260c3c18a800f031a0bc412187f681bf0724069c76d1519032e15b828500ca017400782b7000e16fc3478071061e064c6238719001a28ec00d89a8812b136474340658496017400782b7000e206c14582851352039407686410c6a09f44ab80df0d26098c13586a100ca0c1c1bf83830656034c43b81b1031a05f43058179181a055c2519063011e0254490850516fe0704529409591aa0254065893f022a0f14365872d124504564a0892d0e56249a065c2cb15e60f143968a86812b0254065876d1249032e19d833d12450256065887b012a073410440958eda0252065ca3f06760cf40e080cb14cd019634980650e32187c43f40df856e003c14286350c820a2c076805d000e1a842df877b1475022e1e08a5a80b30cdc250817d010d003e15b800f101e001a007c2b72306003a029c6810cde19fc03f8c3307f9003e15b879b00a60adc007805900b61c0c0a44059800e016434784e705ee001c328868f050a) (ReplayFast.packedGroup 6 0x74407f802f00760a3c174868707a21594102808b14b100763278643000e019c17088530666007201ec015000e00f404c80a30336198c01380a503a602642d8829f04e619a41b4806902e21f0201ec663002a0a0c327865f007a04d407886310c86215401f80730c9e04d40788631000e16c432188df08c2103c047819f088604ac04385a506d1023e61a812b0b4a1f22039c0150506197c01e864f026a03c4318864310aa00fc09a80f10c62190c221845f08c2001c039403f800e00fc1a4852f033e0a3c1748196807f117c0038242807b197c00a82830b5e193c15184590b62001c01e8205007e021e09585a5070e19a4033c0b30b8900fe102819f18520a3c63384ed055a0ba478a8f63007e406c69f87b103c6082a01ec5af0c9e019c01e407d91523222033c2a308b2001c03380738486156c29583ba80cf116428384510b4204aa01ec7490b62001c14782e9007a1444838826f124207fc409842705562cc40e982ba807b16c40038c67007e13b41478c290e92039415c803d0d12173c29e90670d2e096445781b9145900fe61489fb13fa27d445a89f70bb206d201ec2b909da30a434387d10402419c1278920802b001c00a82e900fe0edc0f782f708f900563318014804b029404c826d0eb609ca00ac03f000e00940a98b4300520e2c00a829f0b7e00f40494015807e001c01281531686028c0528015004e075c05380290b6e01f41b2826d0cd2081404780d2804b00fc0518007014a0b9c04c806900d6066c0128663177a076c63e80f90f4e1ea416d87aa804b198c141803f000e009c00a80251632021c14f865f0b7e0d5c03980670201021e01f8007004a026406585b7010d032e34581ea810f001c01f8025163206443f1881f10421ffc412834b0f5d009604c80a30336009400a80f30cc60f9a020c28f05d2059a01fc007010e1a2c01f80cb00822d8459e80ef0c02145c06a81350e52131c0aa851701de04fc0ad81bd008e21c418c413f8f7a10cc0cc40418cc604fc0658041010e00fc0c88007033e086e0bd8bbc83230a0c078810103d20d8c32d832882f70ba40c884af18d104fe00380870d16032c28784c702a2010401f812b0f3e05f4050865b027e1e34269413f850603c419481d506c5032e0208087007e032c5b0835f027e08142668007025604041c682830f7a2ef209fc03f010e032c5b0835f0082198c047c5550a262d843458007020209fc141808f0255032e065817b099a001c09f417b8cc6032c0208087007e001c0ea835f06da054644788d10719032e3318041007e064c14181008083010400382e9051e198c056c1911745010606580870d1601043f3817b0aaa14340a88205099a14bc1a480e9015905ee06580410506021c01f865b0cc605ec3a481d7000e0a3c0cf82e9023105ee3a484590a9e088208cc1db0d3634fa065c007010e1a2c02087e70a2e032c2348463051e0ba40bd40cb8196198c08f40cb8082021c34587e70a2e24642f480f10196103c32d835a808300fc043804102322d84331848682330464020803f010e086c1af8663000e075409f421b8232001c174828f0cc605ea0c8c71b02220414656417b8ede001c02b8167833e14bc0bd41198082021c01f811916c2158208cc041050600fc04381b1032611a40f487290cb6059a020c663010e1a2c0208b3d03220a24097821b040a046210dc0dd0c3e2e14334419180822cf4043868b1242086c1028119000e30743f78605051e2d9208cc0070cd2187c5e98bcf023214dc0c8421b810e010459e80d38a26001c06e89210d16187c3cf8b2f05c60a3c1748b8517b90106003803f0082047c27682e9051e0bfc6148087051204bc069819f040a0ab474d8f631f32406c78a8b8303ba1ec4105c57b20cd034e27681d501a60ae400383e705fe30a415590a1043619a448d84a9123901060038921050600fc043868b0cb608b4105874903ae0b1c0cf820500821e5c285852f06923ccc7b781c10f610106102819f188205c430d8b1503820102163c74903ae075462080d3057213b400382ff1852086c0b8861f17a62f3c0af8c5f0a71086e0c082ab214219a43c18a0484172484345800703d20fdc620821b033e14bc1a4820b183a1fbc454420b82e2187c5e982ed051e065e0ed902c82e307141058196822f2f5c05780ce81d330743f7821481b71a3482e40cf81a209ca043c5bf007f16dc33180cf010e035401f80db0bda21cc144865f040a09f423f88bb1779036e0678087007e001c13780d5089603741448205025e19a2067c08701aa00fc01ec0490506196c32f803d1011021e3318086818308143344087807e2df400380c101b617b42e685c10e9211fc02380cf010d036e003803f0182036c1378b7d010f0b1c1748b85010e1b6c6488c6b18d2039c41140db82e20a22060c03f0cbe0124033865b0b0a036a033c469022d00fe33185b7000e019c06080e90cbe00fc144803d0b1209fc343826f011e04ac163408f911e0e341c583c50ab602c400d808f0bb903a633180e886db0ba41b641018256196c11640e980ce0404074436d80b61b6c6488c6b18d20db407384b51c790b1e29882e902d60a3c12dcfd91eca078c6a140ed97b63222074c0070b6e197c144863f0b121a1c07480ed027f08141e440ed8ab6223c09540e98a620ba40b5828f170a))))) (q (q (q (ReplayFast.packedGroup 6 0x13c03080cb06f6057417a82330eee3e4a08cc6c7086214ec30683a680db3e14035806d00de3b3c7b983f505862002080c407080a3e4c3578f9081ff18fc31a84670c0503b607e88988197158c77980d10fed03061d08cf88073030407f8039146e07b4065824f0be5030606089ba819703b406580c1137628dc07f8039049e080c060826f03da194c13d82b305523ec2065c0cb127103fe4f284fb1395032e3378ba50bce086434590628183032c06080070b760adc00385b51096029401c86710ce61de414b85670fe625c4134875f04f2192c0e684ef01fe0404280843914d9040607f84a5152103fe27d84fd094a2972060c2b7052e032c2788219127219bc40285eb16c200e400385b5018204040aa898f027e03ce12981c103c9030610c80070b6a09a427889390cde20142f58b61007219d433c81ed01e603044c2856904f214c40a08e950e6a0a02079c039112613c449c866f100a17ac4bd40cb927219bc10c803909e220140658b610bd6081c08c80f3000e0a5c2da80ff18861d7c2fb85950269055656d84fb154904fe57084fb155504d64e284fb13bd04664e384fb13c1040655884fb15cd03fe4a784fb12a503ce10489c2818716d4003403986fe24e410c8ba509e22cec3378c5d00720f2c06140ed930e13ec4c940d384c215f2065c0cb03f226e2065c4fb06a9030e32f89a881832a9c27d8adc814b0ef4003407d9fe23fa423b8fee807f1a442ad803f0b7a16c4857800713fe144c467850712d6292c52a8121136900fe34888290c2e16dc1c8835f007e04aa02bc057103100fe01f84e50ca2112424d407b80fa0102002c005047d00de267852e805b00dc016809900fd00b6337801b005a00bc84885b9039500de01780a514b600dc18e84eb057a0c5c30883f2806f00b401783d700f60e4c1208bf103de00dc85c82910586253414983d280f70f5c8c1866f0c6e18bc016802f057a05ac2c585ad06d60cac23e807f00f60ba45db8bc906020c5c01b912304a102962d8896b005e075c5e083d68133001c17440978566003a04ac90b0511024e24e8499088e4232048c8bd06860614508408f808e11fa045cd2d010f34cc26b8cc280b30164560407389261b3a034c5d904ad01962e986450e4e148c19a867b0345016e174807e80970ba404a403f8b3a269201ec7bd197a20d43044025815e009201dcbbd18fa00ec314810f194100ee63e870d1909005600a82830cc6197c32d800f056e0ba407285bd0b7616d401e803f007601046488c8b18d231ac08a85670c9212a4061801d162a1d2c3a181c303b2078c33380af016632dc04b85968083076c3fd403b82961ef45ac803b18ba2e64020403f8b6a16ec2de803d0a26159428981370296012c01f404185d201043348c1d17b6322440c893680830ba402084a918d6015e25387da80830ba40208c691d02042c68c403f872200fc53183af07b20fa429880570cd20ba460e81d917b6087c644902901163efc69f8f631baa0314358405780ae1f5c3f58229099e019460e84a900b5019629882e901be31ac12d405b85d201046348fd5038e06ba02bc53105d2322449b84a901be24444978fd88097144c62e8a63007f0ed42ad841b16b100f6137806718ba2d6401dca630769009604e8272803b154433440158cc6196c00785bb0b6a0adc15a8459002a15dc3014015802a0ba415a81d7003a067c36d8c6918d604540c284a905b900760cf8118802b11641da879911a2083a007c663000e003c174807f076e0f4c0f7847d084211ec634400f802a16bc01d800f0cc60352007c01d00760a243208007002a193c32f8663001e15cc243868906ee30141f887eb004a0a3c15080ac801f001c33180150b620074144827d00ae16940078205007e0a84153855f00ca0a4c08a8c8b18d231ac21c8699067a0e5c4ce400f800e007401d8289002a197c33180dd007a144c02b859d0b4a18fc32081530c9e0a8402d804b06ee30142c987eb001e09240c7856480b7144c21a8b2f0ab61e7c0ca841b0a720e1c05a8c5b00360c240bd805b046a19a202dc1a102f6017c1a08a8c807f0a3c01f82a11ec634fc27581df1f31015e0038663003a0a2401e82a100b6322c635817b067a352c1268e388077198c01d404187b6244c504403d85d200f201dc0070076067c00e83e7000e067c3b7821b008100ee01d801d00ae1904003865f002a16bc32780690b4a13843dd82ab10260d7c095803c80d3001c01d801d0c7e190432f80150b5e16c432782a100d200f43f580730d0e17c42d8881302fa156c3d2818b16e60b7c33b4073800e09bc02b86890a220f9c048802480d3015c13f827d0b5e16c4327800701b60d7c01e863f0c8204ac21a85d704861a1c23f806902be0dbc5b9885d070d01a615580cf0dad00f614780ac80770074144402585d205ec07680ac803b198c00a803d01de0a0c32785af0cbe0a8c00e802507f6009407785af018203bc32782a30a2604ac3f2855a804b16bc0778007004a30742cd803b040a00fe14782e91fae3d8c0f18d3e8077193c32180ef0546037401d85131026156c0a5833107e900ee28985b1165e052c10a85f0804b19a40778b84803b00f40778007002a193c14185af054616c403382e1025600f400a8007004a0a9432f85b104de317403380ef0506007460e84eb063a) (ReplayFast.packedGroup 6 0x1741c88ad10c8a030456c85d904ce28340108a9b01a6025c0bd84e9005a23a4451819f182e2b3c16a8bc51075034e02f8ad104ce28340608ad900422a6c12c805d1a62019426384bd022e2b3c297809a818316c405fc05f017e2b44569805d07220a5c4c581cd000e283402a8021001e2a6c3288663087e10846018d04817f0e4400385b715b22b4c50682971316014456b406581c6348a02ec4a307222e2c25b84af15362b3c55c842d097228340168ad10b6e16bc56c8ad304b2276c16686ff027e262a016c80f09722d04346886d0af202fc159843f0ca2218c32681450282016a010c1c914960cf40aa806500ba0bcc0e0893b005a2b3c25880d300be0f040c48a77004221ba016c29714960cf42298579005a29dc1af81b3157216c40608ad28367292c2608b8b179900b606d82e90c760b0401683cd06ca30c20aac05d08a615e40e48a4b067a06cc0aa88e91496017c3319183077e34a20e4c5bd00b906ce02e833d02aa06cc3a185fb0b02159c2d88ad28367128c19e8c0e82ab1a2c2d890af15a6262c2b381cd0b021da434e805f03cd034e02e88e905aa019456b83590365019622981c90072017457885e70b7a2e2c348906323060554210405d90f22b6412c85d900ba07e4474405d95b22b5c2b4825903da176422982f300ba19e401c868d13b61f1c49d905d01a61da435a916d052e0b0202ecad70ad207b40ff806500ba24ea0ffc2cd13b507e616a8c2d0e260bf20f6cad904b227542ec8645052e262c62589da83d70a3406181e9039a2b4a0f4c2b7018601520f2c1891541069616981a483a3191440841cb8a8a40320e3c1ff037b09f414441b995c607344c8409d813a12ec0dac43f075e194424e409d89760fdc25c843f013a06e42de8025036906e625d842c813b1fd434385f90eaa28cc21f84b909760fdc10e808d013a06d63288b54835f022403041a58ace01720d1c65513610046008873a834330743f78216833b176c2ef8994833710fc3b5849d02c31c9424d40138cd20584009822f143d06661c5838d005e06920cbc6050fde0c3a0c8c8ef11ce147c47440238046241c69140238dda008a009c2fb0216004a0c6c567019103b645b818501d9062e52d8253119905ee25e84c9012d05c633682cd0de905b616a870b05f905ae78e8cd30216395a0aac2b30b7a130400741458ca20a0c19482a3160207a40aa82870b7d032e06581450f49059e2788b8880a317440284161896e12d455041558c6610fc0a4c0970cc9051e26380d48287131c6054003a2e2000a065c1730195050619584150c1e1b3209fc351062904de3228262826b19b4132400d88920032064c50101910466337802d17d90406214831280072f0c00140ff9c56198c72240e38cc6345a06bc0c305d207c2065c14510a10306280882d108a196205fc50f07fd02c6073818310dd02ae055840b0826412a055d049081a4142054ca0f1a4d02260ef885680ef10ec04440759342266c2fa899e80db14443ba40639a6a07847e9406197ee34d202ac269001501462fa82590c25013e02386fa8093399467281071dd5010e1818986807f133c2c740118b6a1e62005cf8d0016158c7798e6d00222f9c67c83d50206156470b823d20ba2c7a005c03f1f12158c77980cb0086067473681771f22120c0b98ecf00c605d47c2815d2116067c217840300aa00445f38cf901c603140818e17047a2c7c38783d902923dec11382251f26442430491070015010e00885631de6052c0218e16807f00442b18ef317ce33e401f80431c2e08f40a58b1f0bde013c1ea804907da1a242ac8007033d013e67c83b107a9012658f8045029608f416284650eb1010e0218cf8807f00442b18ef301962f9c01f8e170087040c736403f864608f40a583ef07e2058405883d5075a0afc07f861c8023158c779803f1f0e39b400880a3016205d467c83d50206385c024846700860c8c1d682bf0aea42241c4848d0ada07c2021c03f1f0e33e41ea8e6d0ac63bcc00881731d9e05dc7c880b11b6e3e24071848300863e2c19283b30f3a290a021c3dd0ee1004600883d519f100463fb8e6d00a236dc05f85631de6032c5f38cf90206385c86d8f850022066c5eb80ab026e05342a985591d9e1a247c880d7008500462b18ef3007e3e1c3fb8e6d19f2040c70b90db08ce012400886d10eb100463fb85631de60c3473680cb007e3e1c67c81031c2e436c7c2816d00a236dc05f8be7033a04dc0a1887f1d9e035c0088f91008710143988f73046a08440fe4011817e018406587f91f12100c3988f73046a00440d68f931f1608cc8c68076807f03046db83e5066a158c77987f7007e436c036403f8ac63bcc0808cf9009e0f9405f90db007e080c03a86b30b8e1b1c218853b0c1a045c021837b02ee3e4473683d501523e241d880068087158c779830d040601d43548f8502022f9c0c6825f023208ac11982111f261a2443f86af0832051c70b8f911f16010c76741199f0a02fc030813e807f158c77990db1f0a040467c804f07ca02fc03080cb007e04dc36186a90d66171c218860d028100fe2b18ef321b63e140808cf9009e0f9405f80610196046439b85c7026a00fc0a0c271043e04fa01fc101017e01845f3803f1f2608cc09fc6b702da39b201fc6af06e2155c01f41358ac63bcc86d8f8519f2)) (q (ReplayFast.packedGroup 6 0xa5c003880f00f631ac17b805f1a562df40cc838d1a521fdc09b80670b6e322a03dc007052e0ba436c40479a4e3d540f18fc6800b31ac36d8c8901ce0012022c1e5140d006e3428411008a04ac28a808d0a2e011c2de845f00363104216826f0cb61a04287819f0b6a003c14b828301d603c45ac8157029e06ec03d408d823e011628b850f08d210b40cf803a8037006c022842d0d0e0abc234800f04ee025a022c46b0d0a003c02280970821011623590b50f8a11bc3408685001e16d4053808d01420112053c5bd08d61a142da868108de003c21687cf00ce0116095820f065e1044141865b0c85006e007842d003620bc05385b506a611bc02287cf0b7a019c107812a814f20bc023c5170a1e1a140078149085a196c02340a390360276007809680e301c40d6408f8322090a00bc1ff0322005a038c0af214d01be27a803903da075200bc017005101ae33184210b6a0f8c11f83f2808f067c0914031910a2b0a014c20914c2008200bc0d9025a0a6c3c9400f8ca212f42168297087e13a4431800f002e2a7402c809d0b7a067c122826f18060b3a00bc00f097a1944431843f02c212f42168297001e194400b88630f12016c07580f109d200a421f8a8b216a1a1c34284e7050616fc3b186cf04aa2f3c0d9400f897a194400b8863087e0df40d18385001e2a2c342868109ce0a0c367400f897a0a5c328801710c60e1421f837d01d603c4014842d08d20ba461986d300d601bc051849b03ce003c407401789d200a432884bd085a2d045b1876b0912067c34384f103fe0cd405388630e46005c3948071070600c40998047011e03d418d88f90e4e23ca053c4bd036a1daa038c4bd0ca2066a014c651097a16bc014876b10c61e541ae834d014e15aa014c5af023616ec32884bd085a0a5c21f80f101d6218c12286210c8609f403880290f8503d607a80f9044204e212acb11072a00c2126c24d200d07ce21d80c882ff07e410281f3097e27bc0bf4251882e085a126d00d09ae3b72122c85900b5090e0ff817e848306440ff846c80070ea4001423f8732000a119c39b000508be1ce8002845b0e8400142298746000a02fc05f0005089e25a8002844b10ac0014221874a000a10ec4ab0005086e25880028433133c28d4217899e0a52105c4cf05d504ce267813280431354010420989a20082103c4810041081629480208403143401041ff8a1200820fcc507004107ce223802083db19bc0104073892a01ca00ac2b30029023e00c808e83d70b3437f41e78a6e2c2429a407789ea01da034c64500d107461b9835e8393077c65541b7884a000a0d9c623083a04aa0c8c4410041062e0c5894304b224520c5c24f04a6285a029c0a100a505fe242802082530ce400140ab82521024055417b81ce0fe42548866825704ac1da800282df0f0c01040598b7a1324216817b0d4e0a5c3aa834f01de172c2dd80e50042062c0bf819100b205bc28f8c170c8a176412289d082ff0ba40cf817f0db631a40c284ad1e6505fe0cf817e83170ba40cf8115008105fe60b8f1682f70d3c07784c9085a172c28a87550a5e2dcc346817c82db0cdc001411d823a000a0a2c4b7000504de19e800281a707045ea400f852e003c0bd84b901a62d02080c1cd03d1034e04b865f0289012e1cf800381a6233c00389ff000604dc2d88a5b0b5e294c025868d0202460c34484f118520302001c007052e0a3c0038297012e0404025865109820c9c0b68803000e034c633804b064e000c61481b7147a191c0bf89a3135e22ac2d785b103060ee4379417f800e034c63381b300960c9c0bf818b01ce233a0d9c0070096034c1938003185229244fc88c70b5e16c40c18a530286296a0c5c0d3000e27fc18288ce82ff034c14b800712ba226c4b2818301ce0b420b6c6390d7a016a069c297000e012c08080dd051e0ba40f7404b852e001c4ff81370b62012c0b68a530c8a25ac52d82590bb2312c4da404b81a60bcc01c87fd009505b62d7813681a7293409b88cf01a616bc52940d3830e034c27f8c29028616c452d4143965a1ad40e8404b89d203bc04b804a826f2954001c00713fe05fc14b896b02da29640a1858b020230a40e6805100aa296c04b85b70d1613a40018a5320c628f409b8a2e82ff001c4ff82cd136905b6467816d01a70b54069416d94b205b40a1810118520a5c4b5817f14a619142e985270a4a1c4c895800713fe0be44da417f800e16dc4da8a5b13fe0964166817e82db05b42db8a5b01a6248412a82d3136a05fe37f829712d505b60a18a5301a630a40d289208287162c14b896b039a0a5c00384f10202015404b80030d121dd43308039149a42b4499400380060a3c0f7410182da19fc3438c1f14b6001c080825913fd04060b685ed000e0a5c147867f0d0e307c52d8a530c8a17bc2e780d3145e26d41668c49020213dc28089470042050c51e416d800e27fc4908a5902da294c3c789b482db1a1c33f85e514b6001c137818b052e0a3c17485af0a621efc7ec4101985228bc0808a4c82ab19ac27c8526827f07cc2e140538e5e014a071c80704a6096448b40d3800e27fa060c5d90c8a09640b640bf984223b202eca151292281a016c14f02fd008614b802d004216d4525402d93162b4c0f58a0d0042292c4ed82db059a2dd435d871522da2c1a010c0bf0b5e) (q (ReplayFast.packedGroup 6 0x22e00186630701022600186631ac101ee1138145154100460ff819108d60d1400785b50022306c047401780f6021c03f824103fe0644235834500b2005a043c00f00f901fe00784c900fb025c001407b81de090426480a280e3000c0078059012d018e0048003052e026404b811500be003c550866300c3089c69f405b8036003c5be8720809300243d281770f01010e0ce820d12e5002e0048297130e002c23a8a0705aa000c04b85b501fa010c02382990d761c548b685bd1569011e0048c6a808b0aac067403380be00c664686631931002e005803909f200b454b400b80162aa414b8009152e16ec2db8a0705aa0264635803104b245b438b86a5006613042d780df0a6218546a18221205d00ce0048aa1008a067c1128f12806316dc55a400b8012281c018800b15422a5c016866b018100c60058aa1152e01ec159802d0012281c4c38ab50b622abc09089ca805b130434681f9040a156a010c0090ca218e40f6805b048a094424b400b80160024503818705aa2dec0a1400b8012281c0c3853b0012000c1598ab50b7a067c04c805f18d63342004c2b700071e6c00140079a8634643088d3c8007000c010803305d20bc405280c303d205d4561899b01fa07240244003806600b42da8033188a018c02385b10132000c6938007001601847f380a900ce3fb4004803080c7011c04c80030066003c0308fe70592074c2d7881480c3026400180d91a4d011e00180990db1008600180210132162c36c402180420294174858b006600b60ec8003059100862c580330006018c030842d0b7a0084304814f083e107403e402180c210b4031800300f6011c010802d08362e647f78f010226349a010c06300c2011c2c5800300423fbc74384791fe1008601981d90016306c216807b029e0bbc107817902ea0cb41038021202240247868113010d0086010808a808f10b4019858b03b2002c001807b17f600b402340618066162c0ec807107620184019858b03b20224005407180c600cc2c5800300e216f4304841f083a2ff47f840718b7a00cc2c5807e80c701c4031407fa2521822038c5bd0b1614c2031c0330b160764005800300f601c403f808d1fe63a540928062811b002c2c883b11d16018e030810700c501fe019858b03b2002c001807b085a00b455d8bfb08362e64271407180f601c41d88abb00fe02340e59010811b15042a1900a80ff16f4019858b03b2002c001807f1fe214fc7f7407f885a00cc5c082ef04e605d441c81e1199d01c6019858b03b2002c03d883f1576018403185431ffe1644807406380062fec0318f0521b61f32031c5911e1e436c03140478016049c41f84790d0500ce0198239008e10b404c8c470016091c03183b101d600cc02380a50186026411c82470b7a2b0c4cd80bd15f1011e1748033800600cc0058237008d00ce00181c3059100c61198fe880430734018400380f60b64001868f014a030c188830f0302034414b8033076e306c038802100fe022c046823b03d220fc04d408d80f6000c05280c30d1e0b641888181052e00cc1db830f01a201c4010807f0136022c60d808d03d1026e56181a91319023641f861b08321822045cb21132501fe03d8003014a1a3c16c8311061e0344019807100420a5c0618197016e0404018402180061a3c16c831100fe08041428641004201e4145407f80061a3c16c8311061e01ec003842d10be422c01984c905160a1422c86410b5501560e680748067000c34782d9061e0c44052807b00aa059442f803320d2081a019c0030d1e0b64187807f00aa001c21684c900f6023410c8689062210bc06885bd04e20a2c3ac80330426084410183b1014a059484580c3093e02ac14b8c3707660dec0ae885f032e07a4115808b049a1db406281f503be36c2046c003000e10b434782d9062201fc187828b0e1e0ecc1fa40558006001c21683b10006030c14b8131000e10b44d48285076604ea001c297000601542dd805e80ab000c04687f1068e0a1457e816300a9023600185b704de32240538d1680ab000c2db807b022a023469740038006206c02a805f00f6045436d819f030a333a001c07b022a01540018c69043a133402f8d30811b06dc1128a8e8007015402f8c8b00aa003c635813700f6045410d8003192216c48c18d311a5219741af808d18ba02ba046c08d0229000e02a9183191601ec08a858b0b7e1a2c001800f160a31ac09b805f1a520d7c2f39063011b1b6c0d8819f030a039c64240038b160154645807b022a000c046805f16fa0e34447809b08e2422a001cc690c92045410e858b05ee159c01c8c6b026e10e422b87430bf618b433385810006077c641405580f604540788c69001e31ac25985b5192201540e687dd04d2130c2de807b01ea305409383791352088a07ac5b504d2130c5a440f18b6a324403d8115095a015413485bd0b6a2e7c3fb83b1182a06ba075c5910f9a2fda034c7f30ed21ad43468b2d02ce01a206cc22d1fd901ee346807b09961042057c26f191632240e08f4b014f094c909407b8d1a001c14b918300f6193c2d78665098e029c6358c8b00be04dc6728d2903820d7c82e8c88814f0a5c346807b0c9e199426385af000e0ba416480470b4a13ac40a811c80f70a5c00382e9101e01ec26380d502a21b64046c297000e0bdc02f8d2a80f7) (ReplayFast.packedGroup 6 0x4742568f331d76062406a80ec80871324592401180220454035801100860452008c00f0022015c0358aba80af003c0218aba8023015c0088043898e001428780910ab6010c007807d0012024a02bc06b0023003c0088037806e005a008c00f00fa01fc4f2866d018a015c008843d01aa264c0918279001e018c4c985bb0b6a01645b58adf15ca29fc051875280d7024428784c70ac9018622780dc809f017c113809d1a7d012602f80608037011c2598114801300241a983450036030c09081ce8037002400d8241001e1a3418381470091000e04b8002807f1b140014015802a000a014c12f0005008e868800280270a0c0014009810e0d14230800900b2006c03c80288013035400780c300921862002c5b5010e000c00285b50b5e16c4331858b06be027c09585a50012008c027803f00d602f4837812700ce111411a8203043e21640098d371a1a0b5c09f8293195d004e110903f1f8640dc0d588610b921034009406b9a3608847ed404f9f3e088467e403f801216d42d7800506be0784185402b852e0262011c0030012198c2da85af000a0d7c09585a51a963e845dc80030b6216d400285af06be027c0048663208604ac2d28fa1046240ec203858b049602f48378951040606ac42c903910c21724009c5ff0de1002600186630b6a16bc002835f025616942d8809f01360024009822d1a4634146b480bd20de08d41018d1310b206ac6ad80b90e662182009c0090b6a017c04440098b5e16d4002804b001211540674005800616d42d7866300e2001431c863b08420fcc035804b0b4a05041f0804f04b9001600180710b6a16c432f866300560a5c03e80990186041c02280ff034600b428885470f3e036c05a82e500260ac40e981fb0eea000c16585b50b62198c32785cf007e0fd419a86030142008c0028fd704423462015c00300e216d42d78073052e197c62e85b1017a198c32786c5010a01f404c8153038e16942ce83850492063c01580ac8047002407280bd011e008a042c09500f901ce00186630b6a04ac0668383070a160c0658073029602140e74073800614640ac83f5050601cc3ce40cb8006198c095864f02e6032c1fa80e1193a126a04dc09b04b20dd45428129154d028605082270ea103362da807c80d701ac00140c7818e30cc62e40a389e613dc53f40a181b2093c497409f8b3a024e00186630255022e5448a8f0bea2a3202dc02510d1002e00588e2805f016c0178221047e34e202dcd3d203a08bc814402f9a7e08cc80f4027825a25e2009c027014200bc1c48013000601f432d865f001e024c4098361025500ae08a8047043619a2013c297005e028402d8387001e004c013849302be42ec2d788150276010409989d30229009e013802b003218c432780a1005e42ec0f84013805e02840458387001e004c0ca8748802700bc050808b070e033406883890b4a16bc0078815004e00ac00c86312112027c14b85930186035c0df8013018e07f2009c00f079e004a045c07d01161944049408b814204ac04388150b0e0d84066802f20ee00fc016807c80b704ac01780190b5e205403883628013002402d808b013b198c001405b8006198c004805b0146000c1f9809d0d1a025c09c812b05061d8c5d883890ab6057c0a68106827304e42db86c4812f194404b41398d8a112c2c280dd0c05028e001809d0c9e16bc00183f30d8a16bc09585a501460a5c09c408b810e0024045413b818a04e481d9019008e086c08a4139818a04cc81482291a7904ce023813701f9033e0b68aa88137026c06c40a38f46352204dc1370252033a048c65f0005022e02f807b1ac1010e20d801b001e083c38e844308d5002602184c90036003c004809b00b6000c14180d500060fcc6818cef03ba196c32f85bd0b6a34843448067008a127c5ac844f19b235946a985910121010e004809b1a062ca459583f30b76000c14b80c519de34f40ee80470cbe16f42da808b1a4212cc05e80f9022a073482e80b30086256c4d089bd059a1fb2004c05b0136028c2da82970fdd0016004800480a7002402941318012062a096c00912f90246004809080bb002402e412780122c32092c00917d503b600480ec8197002406541178012045a033c00900cd00f6004803c804b0024012412380120d9a090c0091729047e0048a78822b002408a411d801231a208dc00902f9042e00489a6820f00243d2401f8012007a080c0090db503fe00482aa81fb002464540f98012324207ac009191103c60048c1481df002460b40eb8012280a071c009117d037e0048a0a81b3002450340cf80122802062c00905d1030e004819e817b002413740b78012245a059c00912bd02be0048a1c8157002450a40a98012286a053c009143102960048a128147348404485bd0b6a023c5668215071e08f465a810919b1026e051809b0006198c0528fe302163a0a052c2970b6a1fbc045810b1ce5026e001866303be026a051c00303c6198c04dcf6d0216399a02dc05b0b6a385414b81bd03ae386c0ef8c96811f0024071408398ba056c344808304e9016e07f805b1c7608bc64b405b8012026c0018663192e028c047805b016638540f181df1c42386c033831f0b6e2052051c5a51c36108c64b409b81fe38dc1148c96811f03fc114822f1c6e1e5471d404580120112046c00b11c1)))) (q (q (ReplayFast.packedGroup 6 0x251457b889313d9004e00980a680130014577800d014e024c004811309522b9456185130022004e16689ec802317f4102866b09ea050a006c0050006024c32380a715de0a5c4cd88f50a0616f457c85d9026a27b2004c0030b6a12cc0494007800616f4003853b052e004400480030022001c259809900e600342da8d19005e096404a400d80060a5c00685bd00b500360088297000e14ec00480030b7a0044003853b022e076a003c003002216f40068297000e016c08b8014800f0a5c06280030022128c2da85bd001a0a5c00381150032010401780c3110604c2003c0030b7a003400981170b6a00f414b8125000d004e0018297002216f4006801300b6005608a81da8027000c00884a30b6a00540068297004200740848605022a3342003c1d9000600342de82970b6a01cc08a8cfb000e06e2006c003002a0034009801f0146008600182970022128c01086510b6a3284087801d0c0a300c6568437004e011a00fc0150026003400180230b6a32b465480290099004e001800d0b7a0a5c05e805b00ce004c02280c7000616f405e8045052e007c00884a30b6a1fbc078802500ce016c010802d01ba085c10980fb0416329465688ad193e329c6518c65034e1b840184013800616f414b805b001a004425185b5014600840168013195a0a5c02381010876039c013c005052e03e407e818d004d004e00180050b7a02f401680250ca2144c06e808310fa084c1058b16801b000c0028651052e004425185b502120414006802b002600c600280030b7a02f414b8045008e03e407e8567023e00c2015c003002216d4006802b005204141908005000616f414b85b501f203f42b38033006e03d40e08ce280670014001829701fa011c06d8031804e032421d817e8053001414b81c303ae00a407c80fd01721d840a5813d01e900ae00180050212194414b84a30027028c01d91790026034c02380fd004e0cfc0b5400d8006004408485bd052e16d4006802b005e181401181c4805f000c2de802b00320a5c00884a30b6a01040568ce703ba33ec0eb80cb029604f4047402b80060a5c2da805b01e21fbc6a1805519f5003600180050b7a194414b8011094616d4062804103de02b4009800d0056006405e8067004a03c406d80811a860f440698c75011634ec1ef8d368057000c67381ef052e16d409881dd01b633ec11e80e880470a5c0114019852e00442518d19004602fa00ac297018a00442518015008e12a408e401583de00540564011813a000c2de80030b6a0044078802e8023000c0158d050032355400885b51ad21644053402f8cd200ae0018011052e16d43028c111a7e35a407c801700ae02ba00cc003000a004414b85b500561fbc0eb86051a4600642de8d3f013e00dc6a5805d0bde0682015c003002216d40538d0500220a5c02c4011800616f400840178b7a000a008c0030b6a004469f82970c0a016c3344011852e000c2da801701f2096469180f10fde35a468285f5039a267a002c5bb00070a5c018860d013a00ac023822700be000c2d7800501f2096400880650fde015468240038062183400185be800b16bc14b802b01f200c4306805f008e089c04e8531015217d46b44003813a0a5c0158047044e108402f800300fa00142d781a301ae025c01f80d10066039c080402b805607bc018860d013a017c0248d3f013201ec12c8d19017a019c06d8d3d005e012c69b809b0b5e1e52018c02b052e013c04c80df0132018c2db829701ae089c02f8097013601bc08080cd01ce00c2037c09116c1013e03785b1009e01bc0028297002e022404280768113027414b8017005601ec02f8d3e810b027414b802b0232018203bc063011901be042804f852e0224027801700c5013e2db8297009e04dc0378062809f00ac14b80fd009d01be02f822700ee03d403780b1020202d4048c09d084102260158297008e01fc0f785e70142002a042c09101b201fc2db8297008e0214043806d011203542ef81f681b300ac14b80d901bf005c02740d9852e16dc04d806301ae017c1138097813a352a048c29701f200ac04880950b6e017c04b809b0f7234da048c29701f2018e015804e8037024403140098012006a063c091018d01ee004807a807f002401f40d7801204ca037c00900dd0236004808c8107024404140d5801205b202ec00900b900e60048038802b002400a40d3801209aa068c00903a1033e00488d6819b00240c940cb80121d2205cc0090569011e0048046816b024462e40a381221892050c09120c5027e0048708813700241af40998012036204bc009154502560048aac812700245574089801229aa043c009130d02160048aa880ff002455a406d8012272a029c0910bde2074353806d0a22041c07f817705ca014c08d4065844e019203cc18302f5019602f806501e235a203bc0f70dce034a01bc037002d01ce14b80c480530014014828880e3002406c82591569002e004800a80d7002406c84a901bd018e3a7873f00ee05ba02cc1cd0165015e2fa80a880870024550864700720a5c4c98169189900de12980f4802f2e4c057401180be0192007c6510935002614b80110a76005c007807f00fa002435580c2802f004400b800f0a7600da00bc087099200440628b2500860044007811d0a3e005a021c087018a004400784c90086) (ReplayFast.packedGroup 4 0x2cc07180f301ce02dc06581d7001e12cc03580a500a600b40f980ea801f0a5c05980f3016e0734071809d00162a5407580db01de030c77c400d800a002414b8007000200340078015013202cc32581cd01e602dc05a80eb00ba140439584010b4e040c3b386f90d2e18ac14e40158c1a027412c8015017a306400d81c105a60694034803880370a5c48081eb121900563068297016a005404389790b4e1df403a8034802b096402881eb13e1003e14b80010226044400a84a9001e26240358051158d00563068297013201c404381eb00d9003e002860d0966003c052801180862792007c09d0ace0a5c06e800f0192004407580b30bde03cc05b40118a26004400a85ef0215005614b897900a22a32007c43708760814007400d800600242b38297000e00040068015002e01fc4d0874509660444254894b15d62b2405a817f003307cc54740158026000a006c003001a004e2de80ae801b00242b380070002004c0068181021a005c001807f15d61d7440e8a8e801b002414b8007000216a400b86451342252c05a833b019e0032009c645052e14ec0c480390b52005c4d0894b016a0cec006c17113e500260038009002e2be2004c00d014e000412c809d0012004c00a8713165a297c572818100c100560028aef001a024c2d38a890036)) (q (ReplayFast.packedGroup 3 0x2bac02980190059006e04e800b0eba3be454780db0185005600180150e8a16f44a5401580060a5c008c5bd1341003e0068009052e001c000800f04b2004400a88a70dfa240200ac7450035004600480070002003400782970196075c12c809d0bb2002c2b38645052e004400a801d152a100419f80bb11ce1d9c26e802c803b000c029800b003a236403c8978802b027414b803901de030c77c8bc5039a03044534011800a0964306809d0bb2002c3228007022212cc254801500220076001805311b229cc16a82fd005a055438940158016159c280833f01920eac21d82d5024600b4473400f800602740058567052e) (q (ReplayFast.packedGroup 1 0x6001800f0026000c0078009001a0a5c06581d70022000c00a8567039a00042de88fa8003000c00580070002039c0c1817b002e2b2404e801b0966) (ReplayFast.packedGroup 0 0x30b6a000c0048001000a0a5c4cb80ab0b7a2bd412c81eb13cd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32732 : (runProg 6 (evenMask 217) (s32732,get4 s32732 0) p32732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h68 h75 h76 h82 h84 h90 h93 h94 h104 h116 h117 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s32732 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4380 u93 93),(R Z7750 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5602,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z6468,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7064,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z289,(R (R (R Z4720 u63 63) u117 117) u127 127),Z289,Z289⟩,⟨(R u121 Z1277 121),Z5738,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2206,(R (R Z6731 u68 68) u75 75),Z2206,Z2206⟩,⟨(R u126 Z3198 126),(R Z7239 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5221 u63 63) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1638,Z5894,Z1638,Z1638⟩,⟨(R u62 Z2365 62),(R Z6812 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3593,(R Z7444 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z758,Z5468,Z758,Z758⟩,⟨Z1803,(R Z6192 u75 75),Z1803,Z1803⟩,⟨(R Z2584 u52 52),Z6895,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3830,(R Z7583 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4484,Z7779,(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),Z5654,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2024 u104 104),(R Z6536 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u116 Z2922 116),(R Z7123 u104 104),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4957,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1368,(R (R Z5773 u63 63) u127 127),Z1368,Z1368⟩,⟨(R Z2241 u75 75),(R (R Z6749 u68 68) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3326,(R Z7266 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z609,(R (R Z5257 u63 63) u127 127),Z609,Z609⟩,⟨(R u1 Z1675 1),(R Z5996 u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2403,(R (R Z6834 u68 68) u104 104),Z2403,Z2403⟩,⟨Z3642,Z7468,Z3642,Z3642⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5507 u63 63) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1831,(R Z6256 u28 28),Z1831,Z1831⟩,⟨(R u116 Z2647 116),Z6923,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3915,Z7608,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4560,Z7812,(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),(R Z5676 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z6612 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),Z7159,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4991,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1459,(R (R Z5806 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u124 Z2274 124),(R Z6768 u68 68),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3424,(R Z7297 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z675,(R Z5303 u117 117),Z675,Z675⟩,⟨Z1732,(R Z6048 u82 82),Z1732,Z1732⟩,⟨Z2461,(R Z6853 u68 68),Z2461,Z2461⟩,⟨Z3710,(R (R Z7502 u28 28) u82 82),Z3710,Z3710⟩⟩,⟨⟨(R u20 Z877 20),(R Z5544 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1894,Z6328,Z1894,Z1894⟩,⟨Z2722,(R Z6977 u104 104),Z2722,Z2722⟩,⟨Z4208,Z7659,Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4619 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1212,Z5710,Z1212,Z1212⟩,⟨Z2171,Z6708,Z2171,Z2171⟩,⟨(R u124 Z3116 124),(R (R Z7203 u75 75) u82 82),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u65 Z431 65),Z5018,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1577 u63 63),(R Z5843 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2332,(R (R Z6794 u68 68) u82 82),Z2332,Z2332⟩,⟨Z3503,Z7364,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),Z5443,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1760,Z6120,Z1760,Z1760⟩,⟨(R Z2504 u104 104),(R (R Z6874 u68 68) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3776,(R Z7533 u82 82),Z3776,Z3776⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z5568 u93 93) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1933,(R Z6400 u82 82),Z1933,Z1933⟩,⟨(R u62 Z2790 62),Z7026,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4322,Z7714,Z4322,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7756 u28 28),(R u1 Z14 1)⟩,⟨Z1082,Z5622,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6484,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u127 127),Z7076,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z293,(R Z4923 u93 93),Z293,Z293⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5746 u63 63) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2210,(R Z6735 u68 68),Z2210,Z2210⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z7249 u28 28) u75 75),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u12 Z553 12),(R Z5229 u93 93),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1650,Z5918,Z1650,Z1650⟩,⟨(R u126 Z2380 126),(R Z6818 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3608,(R (R Z7448 u28 28) u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5480 u63 63) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1814,(R Z6208 u75 75),Z1814,Z1814⟩,⟨(R (R Z2611 u82 82) u122 122),Z6900,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3854,(R Z7590 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4494,(R Z7787 u104 104),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),Z5658,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,(R (R Z6552 u28 28) u104 104),Z2044,Z2044⟩,⟨(R u57 Z2945 57),(R Z7131 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4966 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1389,(R (R Z5778 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u12 Z2246 12),(R (R Z6753 u68 68) u75 75),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3372,(R (R Z7273 u75 75) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z623,Z5265,Z623,Z623⟩,⟨(R u65 Z1695 65),(R (R Z6009 u68 68) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2428,(R (R Z6840 u28 28) u68 68),Z2428,Z2428⟩,⟨Z3651,(R Z7474 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1842 u52 52),Z6272,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2658,Z6934,Z2658,Z2658⟩,⟨(R Z4068 u93 93),Z7620,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4576 u117 117),Z7820,(R u65 Z70 65)⟩,⟨Z1177,Z5682,Z1177,Z1177⟩,⟨(R u121 Z2123 121),Z6632,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),(R Z7175 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4995,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1470,(R (R Z5815 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u124 Z2282 124),(R (R Z6779 u68 68) u82 82),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3430,Z7303,Z3430,Z3430⟩⟩,⟨⟨Z683,(R (R (R Z5309 u63 63) u117 117) u127 127),Z683,Z683⟩,⟨Z1743,Z6060,Z1743,Z1743⟩,⟨(R Z2477 u64 64),(R (R Z6858 u68 68) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3716,(R Z7511 u82 82),Z3716,Z3716⟩⟩,⟨⟨(R u20 Z922 20),(R Z5548 u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1899,Z6340,Z1899,Z1899⟩,⟨Z2735,(R Z6993 u28 28),Z2735,Z2735⟩,⟨Z4220,(R Z7690 u28 28),Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4640,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1224,Z5714,Z1224,Z1224⟩,⟨Z2180,(R Z6716 u68 68),Z2180,Z2180⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7211 u75 75) u82 82),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z5035 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2344,(R (R Z6798 u68 68) u82 82),Z2344,Z2344⟩,⟨Z3515,(R Z7400 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z719 7),Z5451,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1764,Z6136,Z1764,Z1764⟩,⟨(R u57 Z2512 57),(R Z6880 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3783,(R (R Z7547 u82 82) u104 104),Z3783,Z3783⟩⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5577 u93 93) u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1956,Z6416,Z1956,Z1956⟩,⟨(R u126 Z2813 126),(R (R Z7039 u75 75) u82 82),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4332,(R Z7734 u28 28),Z4332,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4450,(R Z7763 u28 28),(R u1 Z18 1)⟩,⟨Z1106,Z5633,Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z6504,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,(R Z7084 u82 82),Z2888,Z2888⟩⟩,⟨⟨Z297,Z4931,Z297,Z297⟩,⟨Z1353,Z5754,Z1353,Z1353⟩,⟨Z2223,(R Z6740 u68 68),Z2223,Z2223⟩,⟨(R u126 Z3304 126),(R (R Z7253 u28 28) u75 75),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u12 Z561 12),Z5237,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1655 u94 94),(R (R Z5964 u68 68) u75 75),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2388 126),(R (R Z6824 u68 68) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3614,Z7455,Z3614,Z3614⟩⟩,⟨⟨Z794,Z5491,Z794,Z794⟩,⟨Z1818,(R Z6224 u75 75),Z1818,Z1818⟩,⟨Z2632,(R Z6906 u75 75),Z2632,Z2632⟩,⟨Z3873,(R Z7594 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4516,(R Z7798 u104 104),(R u65 Z34 65)⟩,⟨(R u7 Z1148 7),Z5663,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2053,Z6572,Z2053,Z2053⟩,⟨(R u121 Z2955 121),Z7142,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4975 u93 93) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1421 90),(R Z5783 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2253,(R (R Z6757 u68 68) u75 75),Z2253,Z2253⟩,⟨Z3378,(R Z7279 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5276 u63 63) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1703 65),(R Z6020 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2449,(R (R Z6844 u28 28) u68 68),Z2449,Z2449⟩,⟨Z3666,(R Z7480 u104 104),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5528 u93 93) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 Z1852 116),Z6292,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u124 (R u116 Z2697 116) 124),(R (R Z6949 u28 28) u82 82),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,⟨Z4080,(R Z7633 u28 28),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4594,Z7831,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1194 20),Z5695,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2131,(R Z6656 u104 104),Z2131,Z2131⟩,⟨(R u124 (R u121 Z3047 121) 124),(R Z7191 u75 75),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u71 Z368 71),Z5002,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1510 62),(R (R Z5827 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2299,(R Z6784 u68 68),Z2299,Z2299⟩,⟨Z3446,Z7324,Z3446,Z3446⟩⟩,⟨⟨Z696,(R Z5423 u93 93),Z696,Z696⟩,⟨Z1752,Z6076,Z1752,Z1752⟩,⟨Z2486,(R Z6863 u68 68),Z2486,Z2486⟩,⟨Z3737,(R Z7516 u82 82),Z3737,Z3737⟩⟩,⟨⟨Z956,(R (R (R Z5558 u63 63) u93 93) u127 127),Z956,Z956⟩,⟨(R Z1920 u117 117),(R Z6360 u82 82),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2774 62),(R Z7000 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z4232,(R Z7694 u28 28),Z4232,Z4232⟩⟩⟩,⟨⟨⟨Z247,Z4654,Z247,Z247⟩,⟨(R Z1231 u84 84),(R Z5721 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2187 u122 122),(R Z6720 u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3182 62),(R Z7221 u75 75),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u90 Z486 90),(R Z5043 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5857 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2348,(R (R Z6802 u68 68) u82 82),Z2348,Z2348⟩,⟨Z3525,Z7412,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),Z5457,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,(R Z6152 u104 104),Z1787,Z1787⟩,⟨(R u121 Z2542 121),(R Z6887 u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3803,(R Z7563 u82 82),Z3803,Z3803⟩⟩,⟨⟨Z1044,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1044,Z1044⟩,⟨Z1969,(R Z6432 u104 104),Z1969,Z1969⟩,⟨(R Z2821 u117 117),(R Z7044 u75 75),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4348,(R Z7738 u28 28),Z4348,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4474,(R Z7771 u104 104),(R u65 Z22 65)⟩,⟨(R Z1126 u94 94),(R (R Z5646 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),Z6519,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2908,Z7101,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z318 71),Z4953,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1362 u28 28),Z5761,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2237 u75 75),(R Z6744 u68 68),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3319,(R Z7259 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5247,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u1 Z1663 1),(R Z5980 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),(R Z6830 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3618,Z7461,Z3618,Z3618⟩⟩,⟨⟨Z804,Z5500,Z804,Z804⟩,⟨Z1823,Z6244,Z1823,Z1823⟩,⟨(R u116 Z2642 116),(R (R Z6912 u75 75) u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3877,Z7601,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4540 u117 117),Z7804,(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),(R Z5668 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6588,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),Z7148,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4983,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1449,(R (R Z5795 u63 63) u127 127),Z1449,Z1449⟩,⟨Z2269,(R (R Z6761 u68 68) u75 75),Z2269,Z2269⟩,⟨Z3385,(R (R Z7284 u75 75) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z653,(R Z5288 u117 117),Z653,Z653⟩,⟨Z1723,Z6032,Z1723,Z1723⟩,⟨(R Z2453 u127 127),(R Z6849 u68 68),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3690,(R Z7494 u82 82),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z853 65),(R Z5535 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,Z6308,Z1876,Z1876⟩,⟨(R u116 Z2704 116),Z6965,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z4096,(R (R Z7647 u28 28) u104 104),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4604,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z1200 20),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2159,(R Z6676 u104 104),Z2159,Z2159⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z7196 u75 75),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5011 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R (R Z5836 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2313,(R (R Z6788 u68 68) u104 104),Z2313,Z2313⟩,⟨Z3469,(R Z7353 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z703 u94 94),(R Z5428 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1756,Z6100,Z1756,Z1756⟩,⟨Z2499,(R (R Z6869 u68 68) u104 104),Z2499,Z2499⟩,⟨Z3762,(R (R Z7524 u28 28) u82 82),Z3762,Z3762⟩⟩,⟨⟨(R Z968 u84 84),(R Z5563 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,(R Z6376 u82 82),Z1924,Z1924⟩,⟨(R u62 Z2783 62),(R Z7011 u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z4244,Z7704,Z4244,Z4244⟩⟩⟩,⟨⟨⟨Z270,Z4674,Z270,Z270⟩,⟨(R u57 Z1248 57),Z5732,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R Z6724 u68 68),Z2196,Z2196⟩,⟨(R u62 Z3193 62),(R Z7227 u75 75),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u12 Z499 12),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5867 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2358 62),(R (R Z6808 u28 28) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3574,Z7419,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5463 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1793,(R Z6176 u75 75),Z1793,Z1793⟩,⟨Z2560,(R Z6891 u28 28),Z2560,Z2560⟩,⟨Z3825,Z7577,Z3825,Z3825⟩⟩,⟨⟨(R Z1070 u93 93),Z5590,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1974 u104 104),Z6452,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2848,Z7056,Z2848,Z2848⟩,⟨Z4358,(R (R Z7743 u28 28) u104 104),Z4358,Z4358⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4392 u93 93),(R Z7751 u28 28),(R u1 Z11 1)⟩,⟨Z1076,(R (R Z5607 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6472,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7070,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4726 u63 63) u127 127),Z290,Z290⟩,⟨(R u90 Z1317 90),(R Z5739 u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2207,(R Z6732 u68 68),Z2207,Z2207⟩,⟨(R u126 Z3201 126),(R (R Z7243 u75 75) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z5222 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1640,Z5902,Z1640,Z1640⟩,⟨(R u62 Z2367 62),(R (R Z6813 u68 68) u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3594,(R Z7445 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u12 Z770 12),(R Z5469 u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1805,(R (R Z6196 u28 28) u75 75),Z1805,Z1805⟩,⟨(R Z2586 u52 52),(R Z6896 u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3831,Z7584,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4486,(R Z7782 u104 104),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),Z5655,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2038,(R Z6544 u28 28),Z2038,Z2038⟩,⟨(R Z2928 u104 104),Z7124,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z324 71),Z4958,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,Z5774,Z1369,Z1369⟩,⟨Z2242,(R (R (R Z6750 u68 68) u75 75) u82 82),Z2242,Z2242⟩,⟨Z3328,(R (R Z7267 u75 75) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z615,Z5258,Z615,Z615⟩,⟨(R u65 Z1689 65),(R Z6000 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2412,(R Z6835 u68 68),Z2412,Z2412⟩,⟨Z3644,(R Z7469 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z810 u76 76),(R Z5509 u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1833,Z6260,Z1833,Z1833⟩,⟨(R u116 Z2648 116),Z6926,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3927,(R Z7613 u104 104),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4562,Z7814,(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),(R (R Z5679 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z6616,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7160,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z4992,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,(R (R Z5810 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u124 Z2276 124),(R (R Z6769 u28 28) u68 68),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3425,Z7298,Z3425,Z3425⟩⟩,⟨⟨Z679,Z5304,Z679,Z679⟩,⟨Z1735,Z6052,Z1735,Z1735⟩,⟨Z2463,(R Z6855 u68 68),Z2463,Z2463⟩,⟨Z3712,(R Z7503 u82 82),Z3712,Z3712⟩⟩,⟨⟨Z917,(R Z5545 u93 93),Z917,Z917⟩,⟨Z1895,(R Z6332 u104 104),Z1895,Z1895⟩,⟨Z2723,Z6978,Z2723,Z2723⟩,⟨Z4212,(R Z7662 u104 104),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4620 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1217,Z5711,Z1217,Z1217⟩,⟨Z2173,(R Z6713 u68 68),Z2173,Z2173⟩,⟨(R u124 (R u116 Z3117 116) 124),(R (R Z7204 u75 75) u82 82),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z5020 u63 63) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1578 u63 63),Z5844,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2336,(R (R Z6795 u68 68) u82 82),Z2336,Z2336⟩,⟨Z3505,(R Z7383 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),Z5444,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1761,Z6124,Z1761,Z1761⟩,⟨(R Z2505 u104 104),(R (R Z6875 u68 68) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3778,(R Z7535 u82 82),Z3778,Z3778⟩⟩,⟨⟨(R u20 Z982 20),(R Z5569 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1934,Z6404,Z1934,Z1934⟩,⟨(R u62 Z2792 62),Z7031,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z4324,(R Z7723 u104 104),Z4324,Z4324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4420 u63 63) u93 93) u127 127),(R (R Z7759 u28 28) u104 104),(R u1 Z15 1)⟩,⟨Z1088,(R (R Z5624 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6492,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7077 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z294,Z4924,Z294,Z294⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5747 u117 117),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2212,(R Z6737 u68 68),Z2212,Z2212⟩,⟨(R u126 (R u124 Z3301 124) 126),(R (R Z7250 u28 28) u75 75),(R u126 (R u124 Z3301 124) 126),(R u126 (R u124 Z3301 124) 126)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5231 u93 93) u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1651,Z5930,Z1651,Z1651⟩,⟨(R u126 Z2382 126),(R (R Z6819 u28 28) u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3610,(R Z7449 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z782,(R (R Z5487 u63 63) u127 127),Z782,Z782⟩,⟨Z1815,(R Z6212 u75 75),Z1815,Z1815⟩,⟨Z2613,(R Z6901 u75 75),Z2613,Z2613⟩,⟨Z3861,(R Z7591 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4500 u117 117),(R Z7788 u104 104),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R Z5659 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2047,(R Z6556 u28 28),Z2047,Z2047⟩,⟨(R u57 Z2947 57),(R (R Z7132 u28 28) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4967 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1390 u75 75),(R Z5779 u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2247,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2247,Z2247⟩,⟨Z3373,(R Z7274 u75 75),Z3373,Z3373⟩⟩,⟨⟨Z625,Z5268,Z625,Z625⟩,⟨(R u65 Z1698 65),(R (R Z6011 u68 68) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2429,(R (R Z6841 u28 28) u68 68),Z2429,Z2429⟩,⟨Z3653,Z7475,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z823 1),(R Z5521 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1844 u52 52),(R Z6276 u104 104),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2659,Z6937,Z2659,Z2659⟩,⟨Z4072,(R Z7623 u104 104),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4588 u63 63) u127 127),Z7822,(R (R Z87 u68 68) u82 82)⟩,⟨Z1182,(R (R Z5686 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z6636 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),(R (R Z7178 u28 28) u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4997,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1472,Z5817,Z1472,Z1472⟩,⟨(R u124 Z2285 124),(R Z6780 u68 68),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3439,(R Z7312 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z689,(R (R Z5311 u63 63) u127 127),Z689,Z689⟩,⟨Z1744,(R Z6064 u28 28),Z1744,Z1744⟩,⟨(R Z2480 u64 64),(R Z6859 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3719,(R (R Z7512 u28 28) u82 82),Z3719,Z3719⟩⟩,⟨⟨(R u20 Z924 20),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1902,Z6348,Z1902,Z1902⟩,⟨Z2741,(R Z6995 u28 28),Z2741,Z2741⟩,⟨Z4221,(R Z7691 u28 28),Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4646 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1228,(R (R Z5716 u63 63) u127 127),Z1228,Z1228⟩,⟨(R Z2183 u122 122),(R (R Z6717 u68 68) u82 82),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7216 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),Z5036,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5851 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2345,(R (R Z6799 u68 68) u82 82),Z2345,Z2345⟩,⟨Z3519,(R (R Z7401 u28 28) u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5453 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z6140,Z1765,Z1765⟩,⟨(R u57 Z2518 57),(R Z6884 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3784,(R Z7548 u82 82),Z3784,Z3784⟩⟩,⟨⟨Z1023,(R Z5578 u93 93),Z1023,Z1023⟩,⟨Z1957,Z6420,Z1957,Z1957⟩,⟨(R u126 Z2815 126),(R Z7040 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4334,(R Z7735 u28 28),Z4334,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4466 u63 63) u127 127),(R Z7765 u28 28),(R u65 Z19 65)⟩,⟨Z1118,(R (R Z5637 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z6508,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7089 u82 82),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z298,(R Z4933 u117 117),Z298,Z298⟩,⟨Z1358,Z5755,Z1358,Z1358⟩,⟨Z2226,(R Z6741 u68 68),Z2226,Z2226⟩,⟨(R u126 Z3305 126),(R (R Z7254 u28 28) u75 75),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u12 Z564 12),Z5238,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1656 u94 94),(R Z5968 u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2390 126),(R Z6825 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3615,(R Z7456 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z798,(R (R Z5493 u63 63) u127 127),Z798,Z798⟩,⟨Z1819,(R Z6232 u75 75),Z1819,Z1819⟩,⟨(R Z2634 u52 52),(R (R Z6907 u28 28) u75 75),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3874,(R Z7596 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z35,Z4520,Z7799,Z35⟩,⟨(R u7 Z1149 7),Z5664,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2054,Z6576,Z2054,Z2054⟩,⟨(R u121 Z2956 121),Z7145,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u124 (R u90 Z1424 90) 124),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R u12 Z2255 12),(R (R Z6758 u68 68) u75 75),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3380,(R Z7280 u75 75),Z3380,Z3380⟩⟩,⟨⟨(R Z650 u93 93),Z5277,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1706,(R Z6028 u68 68),Z1706,Z1706⟩,⟨(R Z2450 u127 127),(R (R Z6845 u28 28) u68 68),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3668,Z7483,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z830 1),(R Z5529 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u116 Z1858 116),(R Z6296 u82 82),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2698 116),(R Z6950 u82 82),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z4084,Z7634,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4595,(R Z7834 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z1195 20),(R (R Z5697 u63 63) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2136,Z6660,Z2136,Z2136⟩,⟨(R u124 (R u121 Z3048 121) 124),(R (R Z7192 u28 28) u75 75),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z387,Z5004,Z387,Z387⟩,⟨(R u62 Z1515 62),(R (R Z5831 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2304,(R Z6785 u68 68),Z2304,Z2304⟩,⟨Z3451,Z7325,Z3451,Z3451⟩⟩,⟨⟨(R Z699 u94 94),(R Z5424 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1753,Z6080,Z1753,Z1753⟩,⟨Z2487,(R (R Z6864 u68 68) u104 104),Z2487,Z2487⟩,⟨Z3754,(R Z7518 u82 82),Z3754,Z3754⟩⟩,⟨⟨(R Z964 u84 84),(R Z5559 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1921 u117 117),(R (R Z6364 u28 28) u82 82),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2777 62),Z7003,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z4236,(R Z7696 u28 28),Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z267,(R Z4660 u117 117),Z267,Z267⟩,⟨(R Z1233 u84 84),(R (R Z5724 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2188 u122 122),(R (R Z6721 u28 28) u68 68),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 Z3189 62),(R (R Z7222 u75 75) u104 104),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5046 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1606,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨(R u62 Z2351 62),(R (R Z6803 u68 68) u82 82),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3534,(R Z7413 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z733 71),Z5458,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,Z6160,Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z6888,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3806,(R Z7568 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z1046,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1046,Z1046⟩,⟨(R Z1971 u104 104),Z6436,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2825,(R Z7047 u75 75),Z2825,Z2825⟩,⟨Z4350,(R Z7740 u28 28),Z4350,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4476,Z7772,(R u65 Z23 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u71 Z2021 71),Z6520,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2911 116),(R Z7102 u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4954,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R (R Z5767 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2238 u75 75),(R Z6745 u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3320,(R Z7261 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z599,Z5248,Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z5984 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2396,(R Z6831 u68 68),Z2396,Z2396⟩,⟨Z3619,(R Z7463 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5502 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1825,Z6245,Z1825,Z1825⟩,⟨(R u116 Z2643 116),(R Z6913 u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3878,Z7604,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4552 u63 63) u127 127),(R Z7808 u104 104),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),Z5669,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z6592,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),(R Z7153 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4985,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1450,(R (R Z5801 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2270,(R (R Z6763 u68 68) u75 75),Z2270,Z2270⟩,⟨Z3386,(R Z7287 u75 75),Z3386,Z3386⟩⟩,⟨⟨Z654,(R (R Z5291 u63 63) u127 127),Z654,Z654⟩,⟨Z1724,(R Z6036 u75 75),Z1724,Z1724⟩,⟨Z2454,(R Z6850 u68 68),Z2454,Z2454⟩,⟨Z3696,(R Z7495 u82 82),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z854 65),(R Z5539 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R Z6312 u28 28),Z1879,Z1879⟩,⟨(R u124 (R u116 Z2706 116) 124),(R Z6972 u28 28),(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩,⟨(R Z4108 u117 117),(R Z7649 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4608 u117 117),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u20 Z1201 20),(R (R Z5706 u63 63) u127 127),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2161,(R Z6680 u104 104),Z2161,Z2161⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z7198 u75 75),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u65 Z421 65),Z5012,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1554,(R Z5839 u117 117),Z1554,Z1554⟩,⟨Z2316,(R Z6789 u68 68),Z2316,Z2316⟩,⟨Z3472,(R Z7356 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1757,(R Z6104 u75 75),Z1757,Z1757⟩,⟨(R Z2501 u104 104),(R Z6870 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3763,(R (R Z7525 u28 28) u82 82),Z3763,Z3763⟩⟩,⟨⟨Z969,(R (R (R Z5565 u63 63) u93 93) u127 127),Z969,Z969⟩,⟨Z1925,(R Z6380 u82 82),Z1925,Z1925⟩,⟨(R u62 Z2786 62),Z7015,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨(R (R Z4252 u63 63) u127 127),(R Z7707 u104 104),(R (R Z4252 u63 63) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z271,Z4698,Z271,Z271⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5733,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2198,(R Z6725 u68 68),Z2198,Z2198⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z7228 u28 28) u75 75),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5055 u63 63) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2360 62),(R Z6809 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3575,Z7420,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z746 71),Z5465,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,(R (R Z6180 u75 75) u82 82),Z1797,Z1797⟩,⟨Z2579,Z6892,Z2579,Z2579⟩,⟨Z3826,(R Z7578 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R Z1072 u117 117),Z5592,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1975,(R Z6456 u28 28),Z1975,Z1975⟩,⟨(R Z2849 u63 63),Z7059,(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨(R (R Z4366 u63 63) u127 127),(R Z7745 u28 28),(R (R Z4366 u63 63) u127 127),(R (R Z4366 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4396 u93 93),(R Z7753 u28 28),(R u1 Z12 1)⟩,⟨Z1077,Z5608,Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z6476 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2874 u117 117),(R Z7072 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z291,(R (R Z4728 u63 63) u127 127),Z291,Z291⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5740,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2208,(R Z6733 u68 68),Z2208,Z2208⟩,⟨(R u126 Z3202 126),(R Z7244 u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5224 u93 93),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1641,Z5906,Z1641,Z1641⟩,⟨(R u62 Z2368 62),(R Z6814 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3595,(R Z7446 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u12 Z771 12),Z5470,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1808,(R Z6200 u75 75),Z1808,Z1808⟩,⟨(R u116 Z2589 116),Z6897,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3833,(R Z7588 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4488,Z7783,(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),Z5656,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,(R Z6548 u28 28),Z2041,Z2041⟩,⟨(R u57 Z2941 57),(R Z7128 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4960,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R Z5775 u117 117),Z1372,Z1372⟩,⟨Z2243,(R (R Z6751 u68 68) u75 75),Z2243,Z2243⟩,⟨Z3335,(R Z7268 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z620,Z5262,Z620,Z620⟩,⟨(R u65 Z1692 65),(R Z6004 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2425 u63 63),(R Z6836 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3645,Z7470,Z3645,Z3645⟩⟩,⟨⟨Z811,(R Z5513 u93 93),Z811,Z811⟩,⟨Z1836,Z6264,Z1836,Z1836⟩,⟨(R u116 Z2649 116),(R Z6927 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z4056,Z7614,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4564,(R Z7818 u104 104),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),Z5680,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z6620,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7163 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4993,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1464,(R Z5811 u117 117),Z1464,Z1464⟩,⟨Z2279,(R Z6771 u68 68),Z2279,Z2279⟩,⟨Z3427,Z7299,Z3427,Z3427⟩⟩,⟨⟨Z680,(R (R Z5306 u63 63) u127 127),Z680,Z680⟩,⟨Z1740,Z6053,Z1740,Z1740⟩,⟨Z2472,(R Z6856 u68 68),Z2472,Z2472⟩,⟨Z3713,(R Z7506 u82 82),Z3713,Z3713⟩⟩,⟨⟨(R u20 Z919 20),(R Z5546 u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1897,Z6335,Z1897,Z1897⟩,⟨Z2731,Z6983,Z2731,Z2731⟩,⟨Z4216,Z7663,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4624,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,Z5712,Z1222,Z1222⟩,⟨Z2175,(R (R Z6714 u68 68) u75 75),Z2175,Z2175⟩,⟨(R u124 (R Z3120 u122 122) 124),(R (R (R Z7205 u28 28) u75 75) u82 82),(R u124 (R Z3120 u122 122) 124),(R u124 (R Z3120 u122 122) 124)⟩⟩,⟨⟨Z440,Z5026,Z440,Z440⟩,⟨(R Z1579 u63 63),(R (R Z5846 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2339,(R (R (R Z6796 u28 28) u68 68) u82 82),Z2339,Z2339⟩,⟨Z3508,Z7385,Z3508,Z3508⟩⟩,⟨⟨(R u7 Z714 7),Z5446,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1762,Z6128,Z1762,Z1762⟩,⟨(R Z2506 u104 104),(R (R Z6877 u68 68) u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3780,(R Z7538 u82 82),Z3780,Z3780⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R Z5571 u63 63) u93 93) u127 127),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1937,Z6408,Z1937,Z1937⟩,⟨(R u126 Z2809 126),(R Z7037 u75 75),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4328,Z7727,Z4328,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4422,(R (R Z7760 u28 28) u104 104),(R u1 Z16 1)⟩,⟨Z1098,(R (R Z5631 u63 63) u127 127),Z1098,Z1098⟩,⟨(R u7 Z1993 7),(R Z6496 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,Z7078,Z2878,Z2878⟩⟩,⟨⟨Z295,Z4925,Z295,Z295⟩,⟨Z1341,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1341,Z1341⟩,⟨Z2217,(R (R Z6738 u28 28) u68 68),Z2217,Z2217⟩,⟨(R u126 (R u124 Z3302 124) 126),(R (R Z7251 u28 28) u75 75),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1652,(R Z5956 u68 68),Z1652,Z1652⟩,⟨(R u126 Z2384 126),(R Z6821 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3611,(R Z7450 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z787,Z5489,Z787,Z787⟩,⟨Z1816,(R (R Z6216 u75 75) u104 104),Z1816,Z1816⟩,⟨Z2625,(R (R Z6903 u75 75) u82 82),Z2625,Z2625⟩,⟨Z3866,(R (R Z7592 u28 28) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4502,Z7791,(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),Z5660,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2050,(R Z6560 u28 28),Z2050,Z2050⟩,⟨(R u57 Z2948 57),Z7139,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4971 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1391 u75 75),Z5780,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u12 Z2249 12),(R (R Z6755 u68 68) u75 75),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3375,(R Z7275 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R Z646 u93 93),(R Z5273 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1700 65),(R (R Z6012 u68 68) u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2438,(R (R Z6842 u28 28) u68 68),Z2438,Z2438⟩,⟨Z3656,Z7476,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z825 1),(R Z5524 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1846,Z6280,Z1846,Z1846⟩,⟨Z2665,(R Z6941 u104 104),Z2665,Z2665⟩,⟨Z4074,Z7627,Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z88,Z4590,(R Z7823 u104 104),Z88⟩,⟨(R u20 Z1187 20),(R (R Z5692 u63 63) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2126 121),Z6644,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),(R Z7182 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4998 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1504 62),Z5818,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2290 u76 76),(R Z6782 u68 68),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3441,(R Z7314 u82 82),Z3441,Z3441⟩⟩,⟨⟨Z691,(R Z5419 u93 93),Z691,Z691⟩,⟨Z1746,Z6068,Z1746,Z1746⟩,⟨Z2481,(R Z6860 u68 68),Z2481,Z2481⟩,⟨Z3733,(R Z7513 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R u20 Z926 20),(R Z5551 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1918 u117 117),(R Z6352 u82 82),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2744,(R (R Z6996 u28 28) u104 104),Z2744,Z2744⟩,⟨Z4224,(R (R Z7692 u28 28) u104 104),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4648 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),Z5718,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2185 u122 122),(R Z6718 u68 68),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7217 u28 28) u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),Z5037,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5853 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2346,(R (R Z6800 u68 68) u82 82),Z2346,Z2346⟩,⟨Z3522,(R Z7404 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),Z5454,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,Z6144,Z1773,Z1773⟩,⟨(R u121 Z2535 121),Z6885,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3786,(R (R Z7557 u82 82) u104 104),Z3786,Z3786⟩⟩,⟨⟨Z1032,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1032,Z1032⟩,⟨Z1959,Z6424,Z1959,Z1959⟩,⟨(R u126 Z2816 126),(R Z7042 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4342,(R (R Z7736 u28 28) u104 104),Z4342,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4468 u63 63) u127 127),(R Z7767 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5642 u63 63) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u71 Z2016 71),Z6512,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z7090 u82 82) u104 104),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4936 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1359,(R Z5757 u117 117),Z1359,Z1359⟩,⟨Z2232,(R Z6742 u68 68),Z2232,Z2232⟩,⟨(R u126 Z3306 126),(R (R Z7256 u28 28) u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5242,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1658 u94 94),(R Z5972 u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2391 126),(R Z6828 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3616,Z7457,Z3616,Z3616⟩⟩,⟨⟨Z799,Z5496,Z799,Z799⟩,⟨Z1820,Z6236,Z1820,Z1820⟩,⟨(R Z2635 u52 52),(R Z6909 u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3875,Z7598,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4524,Z7800,(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z5665,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2055,Z6580,Z2055,Z2055⟩,⟨(R u121 Z2957 121),Z7146,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4979,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u124 Z1427 124),(R (R Z5787 u63 63) u127 127),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u12 Z2257 12),(R (R (R Z6759 u68 68) u75 75) u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3382,(R Z7282 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R Z651 u93 93),Z5282,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1712,Z6029,Z1712,Z1712⟩,⟨(R Z2451 u127 127),(R (R Z6847 u28 28) u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3670,Z7487,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6300,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u124 (R u116 Z2700 116) 124),(R Z6955 u82 82),(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩,⟨Z4088,Z7639,Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4596,(R Z7843 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1197,(R (R Z5701 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2151,Z6664,Z2151,Z2151⟩,⟨(R u121 Z3058 121),(R Z7193 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),Z5005,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1516 62),(R Z5832 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2308,(R Z6786 u68 68),Z2308,Z2308⟩,⟨Z3454,Z7326,Z3454,Z3454⟩⟩,⟨⟨(R Z701 u94 94),(R Z5425 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1754,(R Z6084 u104 104),Z1754,Z1754⟩,⟨Z2490,(R Z6865 u68 68),Z2490,Z2490⟩,⟨Z3756,(R (R Z7522 u28 28) u82 82),Z3756,Z3756⟩⟩,⟨⟨(R Z966 u84 84),(R Z5561 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1922 u117 117),(R Z6368 u82 82),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2780 62),Z7005,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R Z4240 u117 117),Z7699,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4670 u63 63) u127 127),Z268,Z268⟩,⟨(R Z1234 u84 84),Z5725,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2189,(R Z6722 u68 68),Z2189,Z2189⟩,⟨(R u62 Z3191 62),(R Z7223 u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z5050 u63 63) u127 127),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1608,(R (R Z5861 u63 63) u127 127),Z1608,Z1608⟩,⟨(R u62 Z2354 62),(R (R Z6805 u68 68) u82 82),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3550,Z7416,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z739 71),Z5459,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1790,Z6168,Z1790,Z1790⟩,⟨(R u121 Z2548 121),Z6889,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3823,Z7569,Z3823,Z3823⟩⟩,⟨⟨Z1047,Z5588,Z1047,Z1047⟩,⟨(R Z1972 u104 104),Z6440,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2826,(R Z7049 u75 75),Z2826,Z2826⟩,⟨Z4352,(R Z7741 u28 28),Z4352,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4478,(R Z7777 u104 104),(R u65 Z24 65)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5651 u63 63) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u71 Z2022 71),Z6524,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2913,Z7103,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z320 71),Z4955,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),Z5768,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2239 u75 75),(R Z6747 u68 68),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3322,(R Z7262 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z605,Z5249,Z605,Z605⟩,⟨(R u1 Z1672 1),(R Z5988 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,(R Z6832 u68 68),Z2401,Z2401⟩,⟨Z3620,Z7464,Z3620,Z3620⟩⟩,⟨⟨(R Z806 u76 76),(R Z5503 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1827,Z6248,Z1827,Z1827⟩,⟨(R u116 Z2645 116),Z6919,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3879,Z7605,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4554,(R Z7809 u104 104),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),(R (R Z5671 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z6600,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z7154,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4986,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1455,(R Z5803 u117 117),Z1455,Z1455⟩,⟨(R u124 Z2271 124),(R Z6764 u68 68),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3388,Z7294,Z3388,Z3388⟩⟩,⟨⟨Z657,(R (R Z5297 u63 63) u127 127),Z657,Z657⟩,⟨Z1726,Z6040,Z1726,Z1726⟩,⟨Z2456,(R (R Z6851 u68 68) u104 104),Z2456,Z2456⟩,⟨Z3707,(R (R Z7496 u82 82) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z6316,Z1888,Z1888⟩,⟨(R u124 (R u116 Z2709 116) 124),Z6974,(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩,⟨Z4112,(R Z7651 u28 28),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4610,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1206,Z5708,Z1206,Z1206⟩,⟨Z2162,(R Z6688 u104 104),Z2162,Z2162⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z7199 u75 75),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R u65 Z422 65),Z5014,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1564,Z5840,Z1564,Z1564⟩,⟨Z2318,(R Z6790 u68 68),Z2318,Z2318⟩,⟨Z3500,(R (R Z7357 u28 28) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z705,Z5431,Z705,Z705⟩,⟨Z1758,Z6108,Z1758,Z1758⟩,⟨(R Z2502 u104 104),(R Z6871 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3764,(R (R Z7527 u28 28) u82 82),Z3764,Z3764⟩⟩,⟨⟨(R u20 Z971 20),(R Z5566 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1928,(R (R Z6384 u82 82) u104 104),Z1928,Z1928⟩,⟨(R u62 Z2787 62),Z7018,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨(R Z4316 u93 93),Z7708,(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4707 u63 63) u127 127),Z287,Z287⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5734 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2200,(R (R Z6726 u68 68) u104 104),Z2200,Z2200⟩,⟨(R u126 Z3195 126),(R Z7235 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z503 12),Z5212,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5886 u75 75),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2362 62),(R Z6810 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3589,(R Z7434 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z751 71),Z5466,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1799,(R Z6184 u75 75),Z1799,Z1799⟩,⟨(R Z2581 u52 52),Z6893,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3827,Z7581,Z3827,Z3827⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5595,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1976 u104 104),Z6460,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2850 u63 63),Z7062,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R (R Z4368 u63 63) u127 127),(R Z7747 u28 28),(R (R Z4368 u63 63) u127 127),(R (R Z4368 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4408 u93 93) u117 117),(R (R Z7754 u28 28) u104 104),(R u1 Z13 1)⟩,⟨Z1079,(R (R Z5616 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6480,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7073,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z292,Z4922,Z292,Z292⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5742 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2209,(R (R Z6734 u68 68) u82 82),Z2209,Z2209⟩,⟨(R u126 Z3207 126),(R (R Z7248 u28 28) u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z5227 u93 93),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1649,Z5910,Z1649,Z1649⟩,⟨(R u126 Z2377 126),(R Z6815 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3596,(R Z7447 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z774,(R (R Z5472 u63 63) u127 127),Z774,Z774⟩,⟨Z1813,(R Z6204 u75 75),Z1813,Z1813⟩,⟨(R u116 Z2598 116),Z6898,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3839,(R Z7589 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4490,Z7784,(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),Z5657,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,(R (R Z6549 u28 28) u104 104),Z2042,Z2042⟩,⟨(R u57 Z2943 57),(R Z7130 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4965 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1378,Z5776,Z1378,Z1378⟩,⟨Z2244,(R (R Z6752 u68 68) u75 75),Z2244,Z2244⟩,⟨Z3341,(R Z7272 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z621,(R Z5264 u117 117),Z621,Z621⟩,⟨(R u65 Z1694 65),(R Z6008 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2427 u63 63),(R (R Z6839 u28 28) u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3647,Z7471,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5517 u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u52 52),Z6268,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2655,Z6928,Z2655,Z2655⟩,⟨Z4064,(R Z7618 u104 104),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4570,Z7819,(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),Z5681,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),Z6628,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7173 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4994,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1469,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1469,Z1469⟩,⟨(R u124 Z2280 124),(R Z6773 u68 68),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3428,(R Z7302 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z682,(R Z5307 u117 117),Z682,Z682⟩,⟨Z1741,Z6056,Z1741,Z1741⟩,⟨(R Z2475 u64 64),(R Z6857 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3715,(R Z7508 u82 82),Z3715,Z3715⟩⟩,⟨⟨(R u20 Z921 20),(R (R Z5547 u93 93) u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1898,Z6336,Z1898,Z1898⟩,⟨Z2732,Z6988,Z2732,Z2732⟩,⟨Z4218,(R Z7688 u28 28),Z4218,Z4218⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4636 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,(R Z5713 u117 117),Z1223,Z1223⟩,⟨Z2177,(R Z6715 u68 68),Z2177,Z2177⟩,⟨Z3124,(R (R (R Z7210 u75 75) u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5028 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1600 u93 93),(R Z5847 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2342,(R (R Z6797 u68 68) u82 82),Z2342,Z2342⟩,⟨Z3509,(R Z7398 u82 82),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z716 7),Z5447,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,(R Z6132 u28 28),Z1763,Z1763⟩,⟨(R u57 Z2509 57),(R Z6878 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3782,(R (R Z7541 u82 82) u104 104),Z3782,Z3782⟩⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1955,(R Z6412 u28 28),Z1955,Z1955⟩,⟨(R u126 Z2812 126),(R Z7038 u75 75),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4330,(R Z7733 u28 28),Z4330,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4434,(R (R Z7762 u28 28) u104 104),(R u1 Z17 1)⟩,⟨Z1105,Z5632,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6500,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2881,(R Z7083 u82 82),Z2881,Z2881⟩⟩,⟨⟨Z296,Z4929,Z296,Z296⟩,⟨Z1352,(R (R Z5751 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2220,(R Z6739 u68 68),Z2220,Z2220⟩,⟨(R u126 (R u124 Z3303 124) 126),(R (R (R Z7252 u28 28) u75 75) u104 104),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩,⟨⟨(R u12 Z559 12),Z5235,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1654 u94 94),(R Z5960 u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2386 126),(R Z6823 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,(R Z7452 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z788,(R Z5490 u117 117),Z788,Z788⟩,⟨Z1817,(R Z6220 u75 75),Z1817,Z1817⟩,⟨Z2630,(R Z6905 u75 75),Z2630,Z2630⟩,⟨Z3868,(R Z7593 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4510 u63 63) u127 127),Z7793,(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R (R Z5662 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,(R Z6568 u28 28),Z2052,Z2052⟩,⟨(R u121 Z2954 121),Z7141,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4973 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1393 u75 75),(R (R Z5782 u63 63) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u12 Z2251 12),(R (R Z6756 u68 68) u75 75),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3376,(R (R Z7278 u75 75) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z647,Z5274,Z647,Z647⟩,⟨(R u65 Z1701 65),(R Z6016 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2448 u127 127),(R (R (R Z6843 u28 28) u68 68) u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3663,(R Z7479 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z827 1),(R Z5527 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1847 116),Z6284,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u124 (R u116 Z2694 116) 124),Z6942,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,⟨Z4076,Z7629,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4592,(R Z7824 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1193 20),(R Z5694 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2128 121),Z6652,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z7189 u75 75),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5001 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1509 62),(R (R Z5822 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2295,(R (R Z6783 u28 28) u68 68),Z2295,Z2295⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z693,(R Z5421 u93 93),Z693,Z693⟩,⟨Z1749,Z6072,Z1749,Z1749⟩,⟨Z2484,(R Z6862 u68 68),Z2484,Z2484⟩,⟨Z3735,(R Z7515 u82 82),Z3735,Z3735⟩⟩,⟨⟨Z943,(R Z5556 u93 93),Z943,Z943⟩,⟨Z1919,(R Z6356 u82 82),Z1919,Z1919⟩,⟨Z2772,(R Z6998 u28 28),Z2772,Z2772⟩,⟨Z4228,(R Z7693 u28 28),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4650,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1230 u84 84),Z5720,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2186 u122 122),(R Z6719 u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7218 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z5041 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1604 u127 127),(R (R Z5856 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2347,(R (R (R Z6801 u68 68) u82 82) u104 104),Z2347,Z2347⟩,⟨Z3524,(R Z7407 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),Z5455,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1779,Z6148,Z1779,Z1779⟩,⟨(R u121 Z2541 121),Z6886,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3789,(R Z7561 u82 82),Z3789,Z3789⟩⟩,⟨⟨Z1038,(R (R Z5581 u93 93) u117 117),Z1038,Z1038⟩,⟨Z1968,Z6428,Z1968,Z1968⟩,⟨(R u126 Z2818 126),(R (R Z7043 u28 28) u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4346,(R Z7737 u28 28),Z4346,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4472,Z7769,(R u65 Z21 65)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5644,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u71 Z2018 71),(R Z6516 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7097 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4952 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1360,(R (R Z5760 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2236,(R (R Z6743 u68 68) u104 104),Z2236,Z2236⟩,⟨Z3318,(R Z7258 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5246 u63 63) u127 127),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1659,(R (R Z5976 u68 68) u82 82),Z1659,Z1659⟩,⟨(R u126 Z2393 126),(R (R Z6829 u28 28) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3617,Z7458,Z3617,Z3617⟩⟩,⟨⟨Z800,(R (R Z5498 u63 63) u127 127),Z800,Z800⟩,⟨Z1822,(R Z6240 u82 82),Z1822,Z1822⟩,⟨(R Z2637 u52 52),(R Z6911 u75 75),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3876,Z7599,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4528,(R Z7803 u104 104),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z5666,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z6584 u104 104),Z2083,Z2083⟩,⟨(R u121 Z2958 121),(R Z7147 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,Z4982,Z334,Z334⟩,⟨(R u124 (R u90 Z1433 90) 124),(R Z5792 u117 117),(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R u12 Z2260 12),(R (R Z6760 u68 68) u75 75),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3384,(R (R Z7283 u75 75) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R Z5284 u63 63) u127 127),Z652,Z652⟩,⟨Z1720,Z6031,Z1720,Z1720⟩,⟨(R Z2452 u127 127),(R Z6848 u68 68),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3689,(R (R Z7491 u28 28) u82 82),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z851 65),(R Z5532 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6304,Z1871,Z1871⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z6961 u28 28),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,⟨Z4092,(R Z7645 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4602,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z1199 20),(R Z5702 u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2157,Z6672,Z2157,Z2157⟩,⟨(R u121 Z3060 121),(R Z7194 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5008 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1520 62),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2310,(R Z6787 u68 68),Z2310,Z2310⟩,⟨Z3456,(R Z7333 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5427 u93 93) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1755,Z6092,Z1755,Z1755⟩,⟨Z2493,(R Z6866 u68 68),Z2493,Z2493⟩,⟨Z3759,(R (R Z7523 u28 28) u82 82),Z3759,Z3759⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5562 u93 93) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1923 u117 117),(R Z6372 u82 82),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2781 62),Z7010,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z4242,Z7701,Z4242,Z4242⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4672 u63 63) u127 127),Z269,Z269⟩,⟨Z1235,(R (R Z5731 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2194,(R Z6723 u68 68),Z2194,Z2194⟩,⟨(R u62 Z3192 62),(R Z7224 u75 75),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u12 Z497 12),(R Z5051 u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1614,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1614,Z1614⟩,⟨(R u62 Z2356 62),(R Z6807 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3572,Z7417,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z740 71),Z5461,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R Z6172 u75 75),Z1791,Z1791⟩,⟨(R Z2556 u117 117),Z6890,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3824,Z7572,Z3824,Z3824⟩⟩,⟨⟨Z1049,Z5589,Z1049,Z1049⟩,⟨(R Z1973 u104 104),Z6448,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2828,Z7055,Z2828,Z2828⟩,⟨(R Z4356 u117 117),(R Z7742 u28 28),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4480,Z7778,(R u65 Z25 65)⟩,⟨Z1129,Z5653,Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6532,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2917 116),Z7107,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4956,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1366 u28 28),Z5769,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2240 u75 75),(R (R Z6748 u68 68) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3324,(R Z7265 u75 75),Z3324,Z3324⟩⟩,⟨⟨Z606,Z5252,Z606,Z606⟩,⟨(R u1 Z1674 1),(R (R Z5992 u28 28) u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2402,(R Z6833 u68 68),Z2402,Z2402⟩,⟨Z3632,Z7465,Z3632,Z3632⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1829,Z6252,Z1829,Z1829⟩,⟨(R u116 Z2646 116),Z6920,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3881,(R Z7607 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4556,(R Z7811 u104 104),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),Z5673,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),Z6604,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),(R Z7158 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4990 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1458,Z5804,Z1458,Z1458⟩,⟨Z2273,(R Z6766 u68 68),Z2273,Z2273⟩,⟨Z3390,Z7295,Z3390,Z3390⟩⟩,⟨⟨Z663,(R (R Z5302 u63 63) u127 127),Z663,Z663⟩,⟨Z1729,Z6044,Z1729,Z1729⟩,⟨Z2459,(R Z6852 u68 68),Z2459,Z2459⟩,⟨Z3708,(R Z7497 u82 82),Z3708,Z3708⟩⟩,⟨⟨(R Z859 u82 82),(R Z5542 u93 93),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1893,Z6324,Z1893,Z1893⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6976,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨(R (R Z4120 u63 63) u127 127),Z7656,(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4618 u63 63) u127 127),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1210,Z5709,Z1210,Z1210⟩,⟨Z2169,Z6700,Z2169,Z2169⟩,⟨(R u124 (R u116 Z3115 116) 124),(R (R Z7202 u75 75) u82 82),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5017 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1574,(R (R Z5842 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2320,(R (R Z6793 u68 68) u82 82),Z2320,Z2320⟩,⟨Z3501,(R Z7359 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5442 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1759,Z6112,Z1759,Z1759⟩,⟨Z2503,(R Z6873 u68 68),Z2503,Z2503⟩,⟨Z3775,(R (R Z7530 u28 28) u82 82),Z3775,Z3775⟩⟩,⟨⟨(R u20 Z973 20),(R Z5567 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1931,(R Z6392 u82 82),Z1931,Z1931⟩,⟨(R u62 Z2789 62),(R Z7022 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z4318,(R Z7713 u104 104),Z4318,Z4318⟩⟩⟩,⟨⟨⟨Z288,(R (R (R Z4718 u63 63) u117 117) u127 127),Z288,Z288⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5737 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2202,(R Z6727 u68 68),Z2202,Z2202⟩,⟨(R u126 Z3197 126),(R (R Z7238 u28 28) u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z519,Z5219,Z519,Z519⟩,⟨Z1637,Z5890,Z1637,Z1637⟩,⟨(R u62 Z2364 62),(R Z6811 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3591,Z7440,Z3591,Z3591⟩⟩,⟨⟨(R Z754 u75 75),Z5467,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1802,(R Z6188 u75 75),Z1802,Z1802⟩,⟨(R Z2582 u52 52),Z6894,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3829,Z7582,Z3829,Z3829⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5597 u63 63) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,Z6464,Z1977,Z1977⟩,⟨(R Z2851 u63 63),(R Z7063 u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z4376 u93 93),(R (R Z7749 u28 28) u104 104),(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32732 ok32732)
