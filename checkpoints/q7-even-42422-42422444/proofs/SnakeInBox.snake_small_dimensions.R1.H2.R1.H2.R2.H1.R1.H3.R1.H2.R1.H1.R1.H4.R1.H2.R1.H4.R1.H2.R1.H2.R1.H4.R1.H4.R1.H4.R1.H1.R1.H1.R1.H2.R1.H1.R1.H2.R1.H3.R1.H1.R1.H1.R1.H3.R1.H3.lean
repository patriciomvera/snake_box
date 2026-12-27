import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s31464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 11611185315) (lf 900814488306286632) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 116561923440716) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355929156955920744490) (lf 101165808025632) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 109960357789828) (lf 1138746) (lf 109960357789828) (lf 109960357789828)) (node (lf 130304007577741) (lf 1117019159478976552) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 720650711867850760) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712130791) (lf 7231979452087373643814) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 954857684640038936) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 963870381587251254) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775720983) (lf 6272568601973985820684) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326223) (lf 7674728344649111994430) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230797) (lf 1026906483658653724) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691389089) (lf 1117004865827602490) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826911) (lf 8191102048734865047574) (lf 1826911) (lf 1826911)) (lf 3211591))) (node (node (node (lf 1138823) (lf 105557411430407) (lf 1138823) (lf 1138823)) (node (lf 127005338427555) (lf 1026920777309929512) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933703852041) (lf 117661971955796) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960551) (lf 999887085186564128) (lf 7449960551) (lf 7449960551))) (node (node (lf 81000834017446539126980612) (lf 1117002667811340360) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 11543199788) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 747672309632122888) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315055288) (lf 792726999885283370) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14295474323) (lf 116553870163992) (lf 14295474323) (lf 14295474323)) (node (lf 7010591510958326464662) (lf 7896107283534492270646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917878962176150) (lf 8191102043237306908684) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244321) (lf 972888576092618822) (lf 3244321) (lf 3244321))) (node (node (lf 6375858207) (lf 7379517370382741323804) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 7822320312737077985344) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 7969876227838769135638) (lf 1876069) (lf 1876069)) (lf 3375445))) (node (node (node (lf 9463472261) (lf 117656804573224) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 12885426216) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893214411) (lf 1026938369899003990) (lf 13893214411) (lf 13893214411)) (node (lf 140753462198448) (lf 792723701350400036) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1433745) (lf 868359) (lf 1433745) (lf 1433745)) (node (lf 35737416605713) (lf 7896107278036934131756) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933395) (lf 909828288926007304) (lf 5704933395) (lf 5704933395)) (node (lf 210014103650366) (lf 855780693203468336) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 84023517546408279848181766) (lf 13422362648) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11584825526706189451290) (lf 117659958689846) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691900403601495457864) (lf 7231979437793722482700) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3391789)) (node (node (lf 35736342732817) (lf 7379562406379015110684) (lf 35736342732817) (lf 35736342732817)) (node (lf 97926681079912863791333380) (lf 9150548936441364922432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 7010510430214329516058) (lf 61029942616135) (lf 61029942616135)) (lf 3375461))) (node (node (node (lf 1237127) (lf 11543863340) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 112157300195368) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 7969624018563054534664) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859763) (lf 972867686445547556) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 1026906483658555416) (lf 5435957261) (lf 5435957261)) (node (lf 3691405331) (lf 117659287601196) (lf 3691405331) (lf 3691405331)) (node (lf 12544308438262711230546) (lf 8781532959386884407304) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 3211529) (lf 972885284000301124) (lf 3211529) (lf 3211529))) (node (node (lf 1261056276323049480) (lf 15301640216) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 96111964126363120197550110) (lf 12885426234) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14161633435) (lf 828750302432985110) (lf 14161633435) (lf 14161633435)) (lf 3506491)) (node (node (lf 11208532131) (lf 9150503880653881835548) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 8412670170690432434248) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 738678306798600224) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)))) (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 11543085096) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874311) (lf 9150539935839179931724) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742797) (lf 882793492593016864) (lf 7315742797) (lf 7315742797))) (node (node (lf 106507) (lf 900825487650652224) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 7379517379178834346028) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 6125057697579801018376) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 7969876236634862157862) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 1035922479140667416) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091763) (lf 100062672142390) (lf 105015777091763) (lf 105015777091763)) (node (lf 47834326425623) (lf 8781325796003048243212) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277079) (lf 972881979022819390) (lf 3277079) (lf 3277079))) (node (node (lf 14832345229) (lf 7084324429206577840156) (lf 14832345229) (lf 14832345229)) (node (lf 106115288670369) (lf 1117009263874179130) (lf 106115288670369) (lf 106115288670369)) (node (lf 122609909481630) (lf 7010555464011580047382) (lf 122609909481630) (lf 122609909481630)) (lf 3342663))) (node (node (node (lf 1335435) (lf 117656804573208) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 105557411708968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 126458065109076) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503516619794991923246) (lf 828753601907441700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552835717) (lf 112157300195339) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 1116987273641410604) (lf 12819243183) (lf 12819243183)) (node (lf 1513254010252492816) (lf 8781397851398063046664) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 893021) (lf 7231979454286396899370) (lf 893021) (lf 893021))) (node (node (lf 1745053) (lf 7114014744) (lf 1745053) (lf 1745053)) (node (lf 9076653869361651826838) (lf 9150485880549023481910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 765688907164893196) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227941) (lf 118754235842630) (lf 3227941) (lf 3227941))) (node (node (lf 14966595743) (lf 100066027552796) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 9150485886046581620800) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280612) (lf 82470351978518) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490133))) (node (node (node (lf 1155205) (lf 1138728) (lf 1155205) (lf 1155205)) (node (lf 10920940892388331913224) (lf 918844280247222312) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1679437) (lf 15301689444) (lf 1679437) (lf 1679437)) (node (lf 140753327751344) (lf 7231979450987862016036) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1695883) (lf 16644104312) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681310224) (lf 900814490588217388) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916739) (lf 101164197412872) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 96764003139632) (lf 3187075) (lf 3187075))) (node (node (lf 118209782145171) (lf 963882476215304216) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 125356540198966) (lf 4094124061) (lf 4094124061)) (node (lf 136903762043093) (lf 8781505939988143390732) (lf 136903762043093) (lf 136903762043093)) (lf 3211569)) (node (node (lf 106113677910173) (lf 105563585773596) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571876035) (lf 136352327729216) (lf 125907571876035) (lf 125907571876035)) (node (lf 65427854647335) (lf 8191120065332397817882) (lf 65427854647335) (lf 65427854647335)) (lf 3506533))) (node (node (node (lf 40133852274697) (lf 864791193341919286) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 116555346772008) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 7010438362724686807048) (lf 121510062301381) (lf 121510062301381)) (node (lf 958565) (lf 7010555472807673069606) (lf 958565) (lf 958565))) (node (node (lf 3288604689) (lf 105557411561496) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 11543593004) (lf 1466531) (lf 1466531)) (node (lf 119311307530437) (lf 74773770584072) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326217) (lf 122058139484230) (lf 3326217) (lf 3326217))) (node (node (lf 10671595675) (lf 1035953265466703896) (lf 10671595675) (lf 10671595675)) (node (lf 105565935550638) (lf 1116998268757737530) (lf 105565935550638) (lf 105565935550638)) (node (lf 120960373571738) (lf 720658410730946582) (lf 120960373571738) (lf 120960373571738)) (lf 3375425)) (node (node (lf 11476983971) (lf 954848890023739420) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 117661166649416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500754985) (lf 7674593220167616217120) (lf 66527500754985) (lf 66527500754985)) (lf 3539315)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1116987273641295912) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 126457528238156) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315497005) (lf 936836688792567840) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155211) (lf 12885426187) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 8412535047308448284716) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 738665110377365512) (lf 6375989319) (lf 6375989319)) (node (lf 13872496543863466164312) (lf 91266445000742) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269907) (lf 864791188308672536) (lf 1269907) (lf 1269907)) (node (lf 135802505339063) (lf 7822284278442500816950) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511405016791359471638) (lf 7010456379322219577356) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3522841) (lf 8191327250706466537534) (lf 3522841) (lf 3522841))) (node (node (lf 2214846487) (lf 7895981168451274506268) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 15435874362) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778806307) (lf 999900282413105174) (lf 6778806307) (lf 6778806307)) (lf 3342667))) (node (node (node (lf 1597603) (lf 126452897726488) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 475176) (lf 22542605918217) (lf 22542605918217)) (node (lf 972891882211803272) (lf 1026937270387376212) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040960209) (lf 8781397866791225835556) (lf 16040960209) (lf 16040960209))) (node (node (lf 7527046280383705464964) (lf 116555346771979) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 7896071249239915102252) (lf 16040452267) (lf 16040452267)) (node (lf 14027448521) (lf 7010555456314998652936) (lf 14027448521) (lf 14027448521)) (node (lf 2105581) (lf 855785096081817648) (lf 2105581) (lf 2105581))) (node (node (lf 30238247673875) (lf 954868679756480536) (lf 30238247673875) (lf 30238247673875)) (node (lf 136902151184567) (lf 8412634131997808754742) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106603545) (lf 7010555458514021908492) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309863) (lf 972891875701358672) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 900805692213379100) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 918839884214009920) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 972859989864153110) (lf 125909316706469) (lf 125909316706469)) (lf 3178841))) (node (node (node (lf 1613957) (lf 819749699509993516) (lf 1613957) (lf 1613957)) (node (lf 90067113590792198824411146) (lf 1026930672914726952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 16643981418) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 855774096133701668) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 136348770959466) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 8412634126500250615852) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 7674701293364533772296) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 104465953243198) (lf 3318163) (lf 3318163))) (node (node (lf 963870385950048390) (lf 1117004865827602456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 8486529194683838267446) (lf 1564735) (lf 1564735)) (node (lf 119311374647496) (lf 1071933684510670860) (lf 119311374647496) (lf 119311374647496)) (lf 3408183)) (node (node (lf 105563922088092) (lf 9150449837458353291292) (lf 105563922088092) (lf 105563922088092)) (node (lf 117111747322053) (lf 9150620994035402981440) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526567) (lf 855768596293861402) (lf 131407143526567) (lf 131407143526567)) (lf 3424615))) (node (node (node (lf 79791760533807327459983364) (lf 12214919222) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238057828838834188) (lf 15301640232) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 8191029983444245594120) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 882806693175001126) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 327704) (lf 10805715085) (lf 10805715085)) (node (lf 12416606373) (lf 9150611975841031946284) (lf 12416606373) (lf 12416606373)) (node (lf 121510599237829) (lf 8191291192222633558024) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260685) (lf 972891881070067792) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 819740897712603164) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 13422362682) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241820701) (lf 7010501420816051503126) (lf 6241820701) (lf 6241820701)) (lf 3506497)) (node (node (lf 15235113123) (lf 125354795368476) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 126457259802696) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139051561) (lf 7969759139746015428640) (lf 57731139051561) (lf 57731139051561)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 1105931) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 918834384642424872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745221) (lf 1026932872340865100) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676941) (lf 936836690403262496) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 963880280480464968) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 900814488306401324) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 6494001586253917896712) (lf 14966989007) (lf 14966989007)) (node (lf 136905775325369) (lf 972868785957175334) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013723795) (lf 1035927976698888216) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 8486367065097252634678) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415255) (lf 738667311682322444) (lf 135804250415255) (lf 135804250415255)) (node (lf 3391773) (lf 107759119417412) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 774704904928591900) (lf 4228112411) (lf 4228112411)) (node (lf 1153027619828400288) (lf 125351439925306) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15369789603) (lf 7969849206241004863510) (lf 15369789603) (lf 15369789603)) (lf 3244369))) (node (node (node (lf 4630585349) (lf 94567328481320) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 136347495383080) (lf 57727112241161) (lf 57727112241161)) (node (lf 972891882211803272) (lf 125358687682646) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040730801) (lf 765702103586127908) (lf 16040730801) (lf 16040730801))) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 864785693569187884) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 8781442887394336833544) (lf 14027399313) (lf 14027399313)) (node (lf 7449862207) (lf 7231979457584931782704) (lf 7449862207) (lf 7449862207))) (node (node (lf 47832446984211) (lf 1035933474257109016) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638576050203) (lf 116560447045686) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 909828289194442764) (lf 66526426865737) (lf 66526426865737)) (lf 3522857)) (node (node (lf 1318945) (lf 1026906483658801180) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 8486457142587358347328) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909249589412) (lf 7010483408616565243930) (lf 125909249589412) (lf 125909249589412)) (lf 3277151))) (node (node (node (lf 188423) (lf 900814492802809900) (lf 188423) (lf 188423)) (node (lf 95669055742090) (lf 963882476215304232) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724082885) (lf 720652914045222924) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 1071946878650204196) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 900805692213133336) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 7896161321232462676012) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133264076883) (lf 882780298453483528) (lf 51133264076883) (lf 51133264076883)) (node (lf 3514795) (lf 104465953521726) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233367) (lf 116555346771992) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356211759) (lf 900825483422728250) (lf 35738356211759) (lf 35738356211759)) (node (lf 136354006204616) (lf 5903651740395191353366) (lf 136354006204616) (lf 136354006204616)) (lf 3359035)) (node (node (lf 1335331) (lf 112160655638556) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 8412634141893413404744) (lf 117111478853765) (lf 117111478853765)) (node (lf 130857387704486) (lf 6125057710773940551712) (lf 130857387704486) (lf 130857387704486)) (lf 3441003))) (node (node (node (lf 110510650499205) (lf 105557411708939) (lf 110510650499205) (lf 110510650499205)) (node (lf 95119232770189) (lf 1035953265466703912) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 6493974564656153624584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974935) (lf 972878685722574886) (lf 974935) (lf 974935))) (node (node (lf 11879456905) (lf 94561892663320) (lf 11879456905) (lf 11879456905)) (node (lf 12349489316) (lf 864791188308705334) (lf 12349489316) (lf 12349489316)) (node (lf 990910679573217476) (lf 999873891047030792) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3211535) (lf 118759604682840) (lf 3211535) (lf 3211535))) (node (node (lf 10478164998020038606860) (lf 918820090991149084) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702560) (lf 13690830906) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1810589) (lf 828753600967917590) (lf 1810589) (lf 1810589)) (lf 3195205)) (node (node (lf 24741763391493) (lf 1026906484061798428) (lf 24741763391493) (lf 24741763391493)) (node (lf 98531217821735768226848774) (lf 1026930673317609544) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 882806692772347936) (lf 61030076604459) (lf 61030076604459)) (lf 3539321))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 918828887084204072) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 8412670172889455689804) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355938164155175485482) (lf 7231979448788838760480) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 109960827576454) (lf 125351036928011) (lf 109960827576454) (lf 109960827576454)) (node (lf 130303739076749) (lf 136347495776296) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 8191075019440519381000) (lf 5436465227) (lf 5436465227)) (node (lf 16712130775) (lf 855775193363628070) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674638256168252833928) (lf 963864884028997656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578646) (lf 12214288438) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106488855) (lf 6493929530858903093260) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 7969876249829001691198) (lf 3162391) (lf 3162391))) (node (node (lf 10805813389) (lf 1035913683047612444) (lf 10805813389) (lf 10805813389)) (node (lf 141300197744825) (lf 14227767354) (lf 141300197744825) (lf 141300197744825)) (node (lf 1576312102153994270) (lf 747680008495218710) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3227975))) (node (node (node (lf 1204359) (lf 105562444922904) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 1035927976698888232) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 963886875604074580) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960495) (lf 1071944679627227168) (lf 7449960495) (lf 7449960495))) (node (node (lf 95118293082253) (lf 13691314252) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 1026915279751823404) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 7969741112153366380552) (lf 1712209) (lf 1712209)) (node (lf 136905708208312) (lf 855785095679164458) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1745043) (lf 117653516009496) (lf 1745043) (lf 1745043)) (node (lf 9076653869361651925158) (lf 109963377180726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 747674510937079820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277089) (lf 972891874627551302) (lf 3277089) (lf 3277089))) (node (node (lf 10805829787) (lf 7527091322972686172188) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 109964048269376) (lf 5033746499) (lf 5033746499)) (node (lf 59930430971973) (lf 936831191234428950) (lf 59930430971973) (lf 59930430971973)) (lf 3391829))) (node (node (node (lf 1122437) (lf 327687) (lf 1122437) (lf 1122437)) (node (lf 10920940892388331929636) (lf 1026926274868150312) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13758980291) (lf 9150611998930776129622) (lf 13758980291) (lf 13758980291)) (node (lf 130857723101360) (lf 8781442902787499622436) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1695889) (lf 1106026) (lf 1695889) (lf 1695889)) (node (lf 35737416572945) (lf 109962706092076) (lf 35737416572945) (lf 35737416572945)) (node (lf 12470386349580669698066) (lf 936849886690279432) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 2105593) (lf 7969876242132420296752) (lf 2105593) (lf 2105593))) (node (node (lf 84023517546408279781031942) (lf 1035937872303685656) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834533905444192282) (lf 8412679167994082541622) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12691760790363645214744) (lf 855760899712466956) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3457325)) (node (node (lf 87045020344130017658339344) (lf 7527136358968959959068) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 97926681115941660810297348) (lf 125357211287616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616103) (lf 8191102050933888303130) (lf 61029942616103) (lf 61029942616103)) (lf 3391845))) (node (node (node (lf 1368199) (lf 1116987274916986924) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 14227767336) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 630578721601978376) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 1071946878650482724) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 1116978477548142616) (lf 2214731785) (lf 2214731785)) (node (lf 3959840803) (lf 9150548925446248644652) (lf 3959840803) (lf 3959840803)) (node (lf 12544308436063486623812) (lf 936823494653034504) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3227913) (lf 107764488405060) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 15435874328) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 1026926274868150330) (lf 106115691372719) (lf 106115691372719)) (node (lf 122060556353738) (lf 7010483406417541988374) (lf 122060556353738) (lf 122060556353738)) (lf 3522875)) (node (node (lf 11476967587) (lf 116558702215196) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167502018) (lf 8486457146985404858440) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498697) (lf 8781388857392947822624) (lf 57731273498697) (lf 57731273498697)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 1026915279751708712) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 117661435084876) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 7674728328156437577760) (lf 7315742765) (lf 7315742765))) (node (node (lf 221195) (lf 954868683447631936) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 7527091331768779194412) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 6493992579054663139336) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 936839987327451174) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 94565113888792) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957911) (lf 1116992771199549494) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907527) (lf 6051225687487578062860) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293463) (lf 999903577189695550) (lf 3293463) (lf 3293463))) (node (node (lf 990879889489084556) (lf 7379472334386467536924) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197695665) (lf 14362001466) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 855785094336987158) (lf 1859683) (lf 1859683)) (lf 3162443))) (node (node (node (lf 1597579) (lf 1105944) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 109955995090984) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 14227947604) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911055) (lf 7010510435711887654948) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552966797) (lf 963886877550231636) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 7379562415175108132908) (lf 16040468655) (lf 16040468655)) (node (lf 1513254010118275088) (lf 828755799051681800) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 892989) (lf 855777392386883626) (lf 892989) (lf 892989))) (node (node (lf 1745029) (lf 136347495383064) (lf 1745029) (lf 1745029)) (node (lf 9076653868811560468630) (lf 7822338321638029361206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 7969759128750899150860) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 122052770775110) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 8412535038512355262492) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 112163071557696) (lf 14161633475) (lf 14161633475)) (node (lf 107598678058756990325784612) (lf 7969930271034297679894) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3539285))) (node (node (node (lf 11074117765) (lf 126452897726504) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 954873077803057192) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 136354743648356) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 855774093852000292) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 16643981323) (lf 1302663) (lf 1302663)) (node (lf 11215908654132547092496) (lf 9150485875051465343020) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14295916691) (lf 1071957875511640072) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 972874283515314224) (lf 3195139) (lf 3195139))) (node (node (lf 118209782210711) (lf 13690830872) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 126456051843126) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043081) (lf 7969876222341210996748) (lf 136903762043081) (lf 136903762043081)) (lf 3244337)) (node (node (lf 106113677893777) (lf 8412580074508629049372) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289283) (lf 8486529200181396406336) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 765696606027989018) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301))) (node (node (node (lf 40134926016521) (lf 918834384642424843) (lf 40134926016521) (lf 40134926016521)) (node (lf 90671650296583557193433100) (lf 14362001448) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323589) (lf 7231799291609604079624) (lf 130306155323589) (lf 130306155323589)) (node (lf 958549) (lf 7969786164642314584102) (lf 958549) (lf 958549))) (node (node (lf 5436088337) (lf 109955994943512) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 136350985551916) (lf 1466515) (lf 1466515)) (node (lf 14564368595) (lf 1071931485487415304) (lf 14564368595) (lf 14564368595)) (node (lf 3178765) (lf 12348883014) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 125351439925272) (lf 10537361555) (lf 10537361555)) (node (lf 105565935550622) (lf 918844280247222330) (lf 105565935550622) (lf 105565935550622)) (node (lf 122059885199514) (lf 6125057705276382412822) (lf 122059885199514) (lf 122059885199514)) (lf 3408193)) (node (node (lf 12013854883) (lf 9150539909450900865052) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 8412679177889687191624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273269289) (lf 8191102054232423186464) (lf 57731273269289) (lf 57731273269289)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 100059450884136) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933703852101) (lf 13691076684) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941733) (lf 972865486348402720) (lf 1941733) (lf 1941733))) (node (node (lf 1269899) (lf 1116998270033264704) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 819749697295401004) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 7969732104954111623176) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 7969930279830390702118) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1466515) (lf 900819985864507416) (lf 1466515) (lf 1466515)) (node (lf 101717107859607) (lf 7896071254737473241142) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 6051252709085342334988) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162395) (lf 972881980096708670) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 94568469331996) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231119024) (lf 868410) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181492323) (lf 101165136936982) (lf 7181492323) (lf 7181492323)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 10470088732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 125351036928040) (lf 57727112241189) (lf 57727112241189)) (node (lf 114362699776136) (lf 9150611997831264501844) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040960177) (lf 6494019616045590200356) (lf 16040960177) (lf 16040960177))) (node (node (lf 7527046286980976582794) (lf 14362402902) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 105564659515436) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 7231916385199915925512) (lf 14027432137) (lf 14027432137)) (node (lf 2105565) (lf 101166881488944) (lf 2105565) (lf 2105565))) (node (node (lf 30238650343447) (lf 963875879145439256) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711688377) (lf 8486421108292781178934) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882121) (lf 7969786150348663422988) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408169) (lf 999917871512141912) (lf 3408169) (lf 3408169))) (node (node (lf 14966579351) (lf 918820090991296540) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021443) (lf 7896161332227578953792) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307497435301) (lf 999881587628425238) (lf 130307497435301) (lf 130307497435301)) (lf 3342681))) (node (node (node (lf 13221798021) (lf 94561892663307) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1035937872303685672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 1035953265735155812) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 7969876235535350530084) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 774704900767711256) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 8486421102795223040044) (lf 12953460909) (lf 12953460909)) (node (lf 1728707) (lf 7969849198544423469064) (lf 1728707) (lf 1728707)) (node (lf 3326211) (lf 936853188446388286) (lf 3326211) (lf 3326211))) (node (node (lf 963870386419851398) (lf 14227767320) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738356244535) (lf 1026920777712959542) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354006221012) (lf 936825695286984716) (lf 136354006221012) (lf 136354006221012)) (lf 3424567)) (node (node (lf 864779649745649808) (lf 7822320292945868685340) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840344261) (lf 1116998268758081600) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941351) (lf 7453340374375221149722) (lf 135805726941351) (lf 135805726941351)) (lf 3457383))) (node (node (node (lf 79791760605864921497911300) (lf 12214255627) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90673421238059478307602444) (lf 15435874344) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 675614717875765256) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147479) (lf 101166210400294) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 125351036780568) (lf 11879456909) (lf 11879456909)) (node (lf 1515699) (lf 1035922479409578028) (lf 1515699) (lf 1515699)) (node (lf 14832836821) (lf 936823496263729160) (lf 14832836821) (lf 14832836821)) (node (lf 3293453) (lf 999913478834339920) (lf 3293453) (lf 3293453))) (node (node (lf 51129505521677) (lf 85765799608348) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581121) (lf 1026930672914726970) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 738672809240461334) (lf 6241755165) (lf 6241755165)) (lf 3522881)) (node (node (lf 8338730055520019054755) (lf 126454307012636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 13422641224) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500509225) (lf 7969786161343779700768) (lf 66527500509225) (lf 66527500509225)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 9060024344) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 954863182198259752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 9150611993433217990732) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 8191327234213792120864) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217805837) (lf 13422878792) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 918828887084318764) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 828753600028393480) (lf 16040730831) (lf 16040730831)) (node (lf 141303956054201) (lf 1071947978162110502) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161207443) (lf 1116992771199516696) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 864791191127326774) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 6272640659568023879692) (lf 122609976631447) (lf 122609976631447)) (node (lf 3490077) (lf 7969930296323065118788) (lf 3490077) (lf 3490077))) (node (node (lf 6375596059) (lf 9150359765465805717532) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1117018059967332410) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 8191210135125922136086) (lf 15504007363) (lf 15504007363)) (lf 3260753))) (node (node (node (lf 2483134469) (lf 100064618266664) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 900825483422728232) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 126458199326806) (lf 1663051) (lf 1663051)) (node (lf 15906513073) (lf 828759099465662500) (lf 15906513073) (lf 15906513073))) (node (node (lf 1187979) (lf 15301959780) (lf 1187979) (lf 1187979)) (node (lf 35737416622125) (lf 9150449846254446313516) (lf 35737416622125) (lf 35737416622125)) (node (lf 941365585509941392) (lf 855785093397463048) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 210014640652382) (lf 855780690921766960) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 47832447049751) (lf 105560230330392) (lf 47832447049751) (lf 47832447049751)) (node (lf 11584834534455804051498) (lf 8412670160794827784246) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 48933972287513) (lf 936849886958714892) (lf 48933972287513) (lf 48933972287513)) (lf 3260715)) (node (node (lf 35736342749213) (lf 1035913683047759900) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042086981) (lf 954868681233039424) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062975421309026468) (lf 6272631660065350516762) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3318163))) (node (node (node (lf 319495) (lf 11543085063) (lf 319495) (lf 319495)) (node (lf 94569476931722) (lf 13690830888) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301387) (lf 91267317694502) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023635) (lf 7969930278730879074340) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 954848888546885656) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 116559775957036) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 7674728314962298044424) (lf 51132995625029) (lf 51132995625029)) (node (lf 3547567) (lf 1071961177267748926) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 1117009263874179096) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592311) (lf 918839882200645690) (lf 4362592311) (lf 4362592311)) (node (lf 14832787611) (lf 6125012669280108625942) (lf 14832787611) (lf 14832787611)) (lf 3391803)) (node (node (lf 2617548835) (lf 8412634117704157593628) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 8486421118188385828936) (lf 125907571875973) (lf 125907571875973)) (node (lf 135255434215590) (lf 828752502127362080) (lf 135255434215590) (lf 135255434215590)) (lf 3457387))) (node (node (node (lf 79174032212100) (lf 112159514787898) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125901) (lf 125351439925288) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 828750301493461000) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974903) (lf 999900283486847014) (lf 974903) (lf 974903))) (node (node (lf 14026940553) (lf 864785690750451736) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 900819985864540214) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1071931485487693832) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 122058139566174) (lf 3244303) (lf 3244303))) (node (node (lf 10478164998020239958028) (lf 954848888546983964) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1441187619047604256) (lf 1026932871938015290) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832804045) (lf 7010510428015306260502) (lf 14832804045) (lf 14832804045)) (lf 3227973)) (node (node (lf 55528357437477) (lf 819749693805658152) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 9150611991234194735176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164705535475786) (lf 101165807747104) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 954857684640038952) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 8486457149184428113996) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 7969849211738563002400) (lf 1941613) (lf 1941613))) (node (node (lf 109960827576452) (lf 7114014731) (lf 109960827576452) (lf 109960827576452)) (node (lf 792728653582860428) (lf 819749694074175532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 720650714149552136) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 7674701309857208188966) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 11543085080) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 1026920777309962294) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641470535) (lf 7231799293808627335180) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211543) (lf 882809987549134910) (lf 3211543) (lf 3211543))) (node (node (lf 14832378013) (lf 6715389547731715719196) (lf 14832378013) (lf 14832378013)) (node (lf 106115691323553) (lf 1026937269984591930) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967038159) (lf 6494019608349008805910) (lf 14967038159) (lf 14967038159)) (lf 3260743))) (node (node (node (lf 1597575) (lf 109960223064088) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 100062672109608) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 9150548947436481200212) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927759) (lf 6272640672762163413028) (lf 7449927759) (lf 7449927759))) (node (node (lf 112710479126669) (lf 13691347020) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 1035922479140782124) (lf 11879702699) (lf 11879702699)) (node (lf 12396576851988690042896) (lf 8191102041038283653128) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140754200232120) (lf 972878685991010346) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1286277) (lf 475160) (lf 1286277) (lf 1286277)) (node (lf 9076653869361651925142) (lf 8412616117599299239990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270019068054) (lf 828755799320117260) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326241) (lf 114356189265990) (lf 3326241) (lf 3326241))) (node (node (lf 10805829783) (lf 7822239228152575868956) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 8412616123096857378880) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 972859988790263830) (lf 57731139018789) (lf 57731139018789)) (lf 3424597))) (node (node (node (lf 11074084997) (lf 1105960) (lf 11074084997) (lf 11074084997)) (node (lf 10920940888539839889416) (lf 1035933474257109032) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13893198019) (lf 1117010363385987158) (lf 13893198019) (lf 13893198019)) (node (lf 1153052362329948336) (lf 855785095276511268) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1302667) (lf 868363) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 8412616112101741101100) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430150867) (lf 972878683709308936) (lf 14430150867) (lf 14430150867)) (node (lf 17249018049) (lf 936845484885590064) (lf 17249018049) (lf 17249018049))) (node (node (lf 100615985488019) (lf 109958276907032) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575931) (lf 963870382929657910) (lf 4362575931) (lf 4362575931)) (node (lf 103972048106303450790821912) (lf 7453340366678639755276) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3522861)) (node (node (lf 10625473221738958618640) (lf 7822284264148849655836) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 112713432342723) (lf 126456722931776) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273252903) (lf 828755800259641370) (lf 57731273252903) (lf 57731273252903)) (lf 3424613))) (node (node (node (lf 1122313) (lf 100059450884107) (lf 1122313) (lf 1122313)) (node (lf 59926672416811) (lf 1026937269984591912) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793849485) (lf 6124994647185017716744) (lf 121509793849485) (lf 121509793849485)) (node (lf 135255098540210) (lf 828755801064947750) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288473609) (lf 94560953106456) (lf 3288473609) (lf 3288473609)) (node (lf 3959840787) (lf 125355869110316) (lf 3959840787) (lf 3959840787)) (node (lf 12544308438262509879364) (lf 972852292208869384) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3260681) (lf 114361557975110) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 868376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372703) (lf 1035933474257109050) (lf 106115691372703) (lf 106115691372703)) (node (lf 122060556353690) (lf 7674566193072293806102) (lf 122060556353690) (lf 122060556353690)) (lf 3309887)) (node (node (lf 12013838499) (lf 8412670146501176623132) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 954873079279550536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498665) (lf 6494001599448057430048) (lf 57731273498665) (lf 57731273498665)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 15369281669) (lf 1035922479140667432) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745223) (lf 9150548943038434689100) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693645) (lf 7969876233336327274528) (lf 7315693645) (lf 7315693645))) (node (node (lf 352267) (lf 963875879145439243) (lf 352267) (lf 352267)) (node (lf 1062946280693858444) (lf 7822239236948668891180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 828752500516749320) (lf 6375989323) (lf 6375989323)) (node (lf 1117028512710705334) (lf 972868784883286054) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5570256915) (lf 1116987273641295896) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091751) (lf 7379562420672666271798) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 6272586616372495335436) (lf 52232641372183) (lf 52232641372183)) (node (lf 3408153) (lf 104460584534078) (lf 3408153) (lf 3408153))) (node (node (lf 1302559) (lf 7527046286976412385308) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 1117010363385823290) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 101165136658454) (lf 6913040483) (lf 6913040483)) (lf 3195211))) (node (node (node (lf 1335443) (lf 196619) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 112155286781992) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311039013001) (lf 136353669906516) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911023) (lf 7969741127546529169444) (lf 16040911023) (lf 16040911023))) (node (node (lf 6346382602072256233604) (lf 14228185172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 7527136367765052981292) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 7969759126551875895304) (lf 114912858317001) (lf 114912858317001)) (node (lf 761917) (lf 7674701312056231444522) (lf 761917) (lf 761917))) (node (node (lf 116558702723204) (lf 900825483422728216) (lf 116558702723204) (lf 116558702723204)) (node (lf 12953526455) (lf 7896125297933001785398) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 8191120057635816423436) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211559) (lf 130849266532422) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 9150404801462079504412) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 8412634137495366893632) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076771388835266596) (lf 936831192845123606) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 136348770959400) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 963880277192015912) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 15435907174) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 7674701308757696561188) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 16644137080) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 7822338316140471222316) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761491) (lf 7231979435594699227144) (lf 1761491) (lf 1761491)) (node (lf 3227907) (lf 1071953475720249392) (lf 3227907) (lf 3227907))) (node (node (lf 819742003734659206) (lf 1026932871938015256) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575901) (lf 12214681654) (lf 4362575901) (lf 4362575901)) (node (lf 136903762026697) (lf 972854491232124940) (lf 136903762026697) (lf 136903762026697)) (lf 3309873)) (node (node (lf 864779649745649808) (lf 8486367050803601473564) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311491) (lf 1026926275271098432) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214755541699262988326) (lf 8781415875692177211418) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359079))) (node (node (node (lf 40134926082057) (lf 963870384875814966) (lf 40134926082057) (lf 40134926082057)) (node (lf 90673421238059478307651620) (lf 117654858416168) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 675614715594063880) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 792724800862027814) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 112155286634520) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 8486529189186280128556) (lf 12282388643) (lf 12282388643)) (node (lf 121510330785989) (lf 7969903241739952013320) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195149) (lf 130854232637510) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 1117018059967332376) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935485086) (lf 954873077803057210) (lf 105565935485086) (lf 105565935485086)) (node (lf 1810525) (lf 6272631657866327261206) (lf 1810525) (lf 1810525)) (lf 3440961)) (node (node (lf 15235080355) (lf 117658213859356) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167501956) (lf 963880278534307912) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500738633) (lf 747685506053357600) (lf 66527500738633) (lf 66527500738633)) (lf 3375481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 864791188308672552) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 136353133035596) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941709) (lf 999887084515278880) (lf 1941709) (lf 1941709))) (node (node (lf 1400971) (lf 918844284206678088) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 9150404810258172526636) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 738665112659066888) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 936839988938145830) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1728659) (lf 12214255640) (lf 1728659) (lf 1728659)) (node (lf 135802102669479) (lf 105565330604086) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653084887) (lf 7010501415318493364236) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195163) (lf 936856480001867844) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 8412490002516081475612) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231119008) (lf 16643981370) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504023779) (lf 7231979443291280621590) (lf 15504023779) (lf 15504023779)) (lf 3178833))) (node (node (node (lf 872488965) (lf 10469212171) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 126450682773544) (lf 26940786663433) (lf 26940786663433)) (node (lf 118760746287240) (lf 9150621005030519259220) (lf 118760746287240) (lf 118760746287240)) (node (lf 17248936145) (lf 7010528450110397169700) (lf 17248936145) (lf 17248936145))) (node (node (lf 7527046286980775231620) (lf 1035945571099918422) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 8412580083304722071596) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 7969786148149640167432) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941725) (lf 972878686393663536) (lf 1941725) (lf 1941725))) (node (node (lf 47830836387863) (lf 12885426200) (lf 47830836387863) (lf 47830836387863)) (node (lf 136352328261814) (lf 9150503894947532996662) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106505241) (lf 792710507210866700) (lf 48934106505241) (lf 48934106505241)) (node (lf 3424553) (lf 1071975465952804952) (lf 3424553) (lf 3424553))) (node (node (lf 14966841503) (lf 954848888547131420) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 116561118134336) (lf 46734412161093) (lf 46734412161093)) (node (lf 129757741859012) (lf 1071939182069088278) (lf 129757741859012) (lf 129757741859012)) (lf 3211615))) (node (node (node (lf 1105927) (lf 864785690750451723) (lf 1105927) (lf 1105927)) (node (lf 96218878664867) (lf 1117002666804314152) (lf 96218878664867) (lf 96218878664867)) (node (lf 51132458639373) (lf 9150621013826612281444) (lf 51132458639373) (lf 51132458639373)) (node (lf 679987) (lf 936838887815823396) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 85765799510040) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 918828889097732140) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 8191210127429340741640) (lf 1728659) (lf 1728659)) (node (lf 3350935) (lf 972881985465417790) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551422750854) (lf 1026937269984591896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738356244527) (lf 9150611981338590085174) (lf 35738356244527) (lf 35738356244527)) (node (lf 1117012018962530504) (lf 972854492306014220) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3473719)) (node (node (lf 105563922088080) (lf 109961632350236) (lf 105563922088080) (lf 105563922088080)) (node (lf 112713432342661) (lf 7896125307828606435400) (lf 112713432342661) (lf 112713432342661)) (node (lf 135255904018658) (lf 999883785980395546) (lf 135255904018658) (lf 135255904018658)) (lf 3359083))) (node (node (node (lf 79791760605869319544422404) (lf 12214951990) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390292645) (lf 868392) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 6051252706886319079432) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 909828290939273254) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 7113867288) (lf 14026940557) (lf 14026940557)) (node (lf 1466533) (lf 9150620983040286703660) (lf 1466533) (lf 1466533)) (node (lf 14564368581) (lf 8191327221019652587528) (lf 14564368581) (lf 14564368581)) (node (lf 3326221) (lf 114361558171728) (lf 3326221) (lf 3326221))) (node (node (lf 10478164998020239958042) (lf 864776894657396764) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738356162593) (lf 109958276907066) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810645) (lf 8781388851895389683734) (lf 1810645) (lf 1810645)) (lf 3547567)) (node (node (lf 1351717) (lf 10469851164) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 136352864600136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084331) (lf 792721502327144480) (lf 61030211084331) (lf 61030211084331)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 94567328481304) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 963870381587218472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 1035940071595622476) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 972865487422292000) (lf 15906480301) (lf 15906480301))) (node (node (lf 80999653353768227677749252) (lf 1026930675263766600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 954857684640153644) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 7010510420318724866056) (lf 14966972619) (lf 14966972619)) (node (lf 140754200477912) (lf 7010555475006696325162) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12013756563) (lf 105557411708952) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 9150449851752004452406) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 828753600296828940) (lf 135804653068439) (lf 135804653068439)) (node (lf 3522845) (lf 936856481612562500) (lf 3522845) (lf 3522845))) (node (node (lf 4228112407) (lf 819740897981153308) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 1117019159478976570) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 855766399552307222) (lf 15504007331) (lf 15504007331)) (lf 3342673))) (node (node (node (lf 4630618117) (lf 3892641803) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 918839882200645672) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175202411205714526218) (lf 14362165334) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17248690353) (lf 7010555471708161441828) (lf 17248690353) (lf 17248690353))) (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (node (lf 35737416622121) (lf 7527172396562072010796) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 882806691161735176) (lf 1728595) (lf 1728595)) (node (lf 210014640652350) (lf 7674701315354766327856) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84022336846697872777953286) (lf 1116998268757737496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11584834534455804051482) (lf 8486457137089800208438) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526426865689) (lf 972878683977744396) (lf 66526426865689) (lf 66526426865689)) (lf 3309867)) (node (node (lf 35736342749209) (lf 85769020981276) (lf 35736342749209) (lf 35736342749209)) (node (lf 55531042021381) (lf 9150539929242110165056) (lf 55531042021381) (lf 55531042021381)) (node (lf 129757741613220) (lf 6493992588950267789338) (lf 129757741613220) (lf 129757741613220)) (lf 3342687))) (node (node (node (lf 581639) (lf 11543830572) (lf 581639) (lf 581639)) (node (lf 95668988559498) (lf 1026932871938015272) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724082829) (lf 104465953628222) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 936838889426518052) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 963856087935844376) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 954857686116761644) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076869) (lf 7969876220142187741192) (lf 51133264076869) (lf 51133264076869)) (node (lf 3383707) (lf 107764488126532) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233353) (lf 14362001432) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576148527) (lf 954868679756480570) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832722075) (lf 7010456384819777716246) (lf 14832722075) (lf 14832722075)) (lf 3440955)) (node (node (lf 2885984291) (lf 8486421093999130017820) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 9150503904843137646664) (lf 125908377247941) (lf 125908377247941)) (node (lf 135255904018598) (lf 7674584212968361459744) (lf 135255904018598) (lf 135255904018598)) (lf 3285391))) (node (node (node (lf 900799099506311300) (lf 117653516009483) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 1117018059967332392) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 7010483398720960593928) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798647) (lf 101166210678822) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879587985) (lf 900814488306286616) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 918834384642457654) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587207) (lf 6051207673089068548108) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260687) (lf 130854232637544) (lf 3260687) (lf 3260687))) (node (node (lf 10805813403) (lf 963856087935942684) (lf 10805813403) (lf 10805813403)) (node (lf 1441187618913386528) (lf 1035940071326974010) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832803997) (lf 747680006213517334) (lf 14832803997) (lf 14832803997)) (lf 3342661)) (node (node (lf 10773096719422698307588) (lf 94561892663336) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1646665) (lf 9150620998433449492552) (lf 1646665) (lf 1646665)) (node (lf 13355938164705535475754) (lf 936849888300892192) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 963864884028997672) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 954875278302806092) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742821) (lf 855771897110446112) (lf 7315742821) (lf 7315742821))) (node (node (lf 1138699) (lf 136348770959418) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907620) (lf 7084369473998944649260) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376005711) (lf 8781370829800298774536) (lf 6376005711) (lf 6376005711)) (node (lf 16577781975) (lf 855775195645329446) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 1026915279751708696) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 1035927976698921014) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232641470487) (lf 7674521151578461880332) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227927) (lf 8781532989073698357310) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682637) (lf 774704901707366428) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197744801) (lf 116555346772026) (lf 141300197744801) (lf 141300197744801)) (node (lf 14967038111) (lf 765694407004733462) (lf 14967038111) (lf 14967038111)) (lf 3293511))) (node (node (node (lf 1204363) (lf 117653515730951) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 1116992771199516712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013061) (lf 125358553464916) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927727) (lf 6494001601647080685604) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552868493) (lf 1026932874287022156) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 94565114003500) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 747672311913824264) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958557) (lf 101166479114282) (lf 958557) (lf 958557))) (node (node (lf 14295474309) (lf 125351036928024) (lf 14295474309) (lf 14295474309)) (node (lf 9076626847213796245654) (lf 900819988146356278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568621101206) (lf 7010528436916257636364) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3195173) (lf 999917870841004102) (lf 3195173) (lf 3195173))) (node (node (lf 12819112095) (lf 7896026204447548293148) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 900825485704495168) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 999881586957139990) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473749))) (node (node (node (lf 13221568645) (lf 327691) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331929608) (lf 105560230330408) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 927853687049044106) (lf 126459138850916) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140753461969072) (lf 101166076461092) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1433739) (lf 1138794) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 8486403088396713525292) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1745107) (lf 999900281473581064) (lf 1745107) (lf 1745107)) (node (lf 2105537) (lf 972874282441424944) (lf 2105537) (lf 2105537))) (node (node (lf 118208171532435) (lf 1117002666804314136) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124077) (lf 9150548930943806783542) (lf 4094124077) (lf 4094124077)) (node (lf 119311441764553) (lf 855760901994168332) (lf 119311441764553) (lf 119311441764553)) (lf 3178801)) (node (node (lf 10625612834976808763408) (lf 7896071240443822080028) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 117111478853827) (lf 12885770304) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 7010528444612839030810) (lf 61029808136231) (lf 61029808136231)) (lf 3457381))) (node (node (node (lf 22541666164741) (lf 864791188308672523) (lf 22541666164741) (lf 22541666164741)) (node (lf 24741897609229) (lf 1035944469373550632) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 828744803935240200) (lf 130305886871693) (lf 130305886871693)) (node (lf 991349) (lf 828759099599880230) (lf 991349) (lf 991349))) (node (node (lf 5435957257) (lf 3892641816) (lf 5435957257) (lf 5435957257)) (node (lf 1499315) (lf 126455380754476) (lf 1499315) (lf 1499315)) (node (lf 12544308438262711230532) (lf 999873890375745544) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3293449) (lf 118759604551750) (lf 3293449) (lf 3293449))) (node (node (lf 10404098780955983101962) (lf 16643981336) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 864796144030826654) (lf 105560230330426) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122060556288154) (lf 8191075027137100775446) (lf 122060556288154) (lf 122060556288154)) (lf 3350935)) (node (node (lf 15235063971) (lf 8486457122796149047324) (lf 15235063971) (lf 15235063971)) (node (lf 8412634141899923931268) (lf 9150539933640156676168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 828753601639006240) (lf 66527500755017) (lf 66527500755017)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 94565113888808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 125358016593996) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693613) (lf 882793494874718240) (lf 7315693613) (lf 7315693613))) (node (node (lf 614411) (lf 12886007872) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 7010501413119470108680) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 999890383050162214) (lf 2039929) (lf 2039929))) (node (node (lf 1237139) (lf 100059450884120) (lf 1237139) (lf 1237139)) (node (lf 105015777091735) (lf 7527136373262611120182) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 828747003226963980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3490073) (lf 936853183077679166) (lf 3490073) (lf 3490073))) (node (node (lf 2214846491) (lf 7822194192156302082076) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 15301640250) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 972878684648833046) (lf 7181475939) (lf 7181475939)) (lf 3244363))) (node (node (node (lf 1597587) (lf 1138712) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 116553870164008) (lf 26940786663461) (lf 26940786663461)) (node (lf 118761216090308) (lf 8486529211176512684116) (lf 118761216090308) (lf 118761216090308)) (node (lf 131407076245678) (lf 747687705076613156) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7526974222789667537028) (lf 14228217940) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 7822284272944942678060) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 828759097586614280) (lf 14027448525) (lf 14027448525)) (node (lf 1711431637323710524) (lf 909820590197129258) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1237015) (lf 918839882200645656) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 112162400469046) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 765688909446594572) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 972888577166475338) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 864776894657544220) (lf 14966579355) (lf 14966579355)) (node (lf 1017928978064244931) (lf 8486421113790339317824) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 107598678076773038304034852) (lf 8191327228716233981974) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424599))) (node (node (node (lf 1351813) (lf 819749693805658123) (lf 1351813) (lf 1351813)) (node (lf 58827831861283) (lf 13422362664) (lf 58827831861283) (lf 58827831861283)) (node (lf 51132458688581) (lf 136354877866086) (lf 51132458688581) (lf 51132458688581)) (node (lf 974899) (lf 7969849213937586257956) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 1117019160485757030) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 112161729380396) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 855758700689211400) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 882809992917844030) (lf 3260675) (lf 3260675))) (node (node (lf 963857191810515078) (lf 1035940071326973976) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094009373) (lf 136351656640566) (lf 4094009373) (lf 4094009373)) (node (lf 1117012018962530504) (lf 999876089399001100) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3359031)) (node (node (lf 88521290514576) (lf 864776897476165660) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377182403) (lf 1035933474525855808) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118569510) (lf 909828290133966874) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3408231))) (node (node (node (lf 79790579942186610048679940) (lf 12214255623) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90673421238059478307651596) (lf 1117010363385823272) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 7969669054559328321544) (lf 121510062301325) (lf 121510062301325)) (node (lf 991351) (lf 855785095410728998) (lf 991351) (lf 991351))) (node (node (lf 9731940489) (lf 116553870016536) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 1026915280154820652) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 7969930263337716285448) (lf 14295916741) (lf 14295916741)) (node (lf 3244301) (lf 111063023288394) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 774704900767809564) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 963880277192015930) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241820749) (lf 6493992586751244533782) (lf 6241820749) (lf 6241820749)) (lf 3473729)) (node (node (lf 12013887651) (lf 9150548916650155622428) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 125357748158536) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500738601) (lf 7010528447911373914144) (lf 66527500738601) (lf 66527500738601)) (lf 3408249)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 900819985864507432) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 8486529206778466173004) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941677) (lf 87967910117408) (lf 1941677) (lf 1941677))) (node (node (lf 1663115) (lf 954873081225707592) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 864785690750566444) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 8781388844198808289288) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988130267224) (lf 8191327237512327004198) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10403111059) (lf 1026920777309929496) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669463) (lf 8412580088802280210486) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881943) (lf 7969732107153134878732) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277083) (lf 972885277557702724) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 8486276978811053899804) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231053472) (lf 1035953265466703930) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15369789635) (lf 855766397270605846) (lf 15369789635) (lf 15369789635)) (lf 3211601))) (node (node (node (lf 2483101701) (lf 10470121500) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 7114014760) (lf 57727649128487) (lf 57727649128487)) (node (lf 118761216090248) (lf 1117009263874359380) (lf 118761216090248) (lf 118761216090248)) (node (lf 17248936113) (lf 7969759141945038684196) (lf 17248936113) (lf 17248936113))) (node (node (lf 647185) (lf 15301927012) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 8486367059599694495788) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 792708308187611144) (lf 14027432081) (lf 14027432081)) (node (lf 17181802716) (lf 101166881767472) (lf 17181802716) (lf 17181802716))) (node (node (lf 47832447000599) (lf 1026926274868150296) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576115739) (lf 7896161326730020814902) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426882073) (lf 855785093665898508) (lf 66526426882073) (lf 66526426882073)) (lf 3457321)) (node (node (lf 8191210140627843104918) (lf 10469457948) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505183301) (lf 8412670166292385923136) (lf 55530505183301) (lf 55530505183301)) (node (lf 129757741858980) (lf 6125039693076896153626) (lf 129757741858980) (lf 129757741858980)) (lf 3244383))) (node (node (node (lf 73735) (lf 900814492534374444) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 954875276826345512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114897932) (lf 1117018059967381604) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13651122103079349665842) (lf 972867685371658276) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7600842271574581133446) (lf 864776894657298456) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 9150503889449974857772) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 855758702970912776) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 999903583229689918) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 1035944469373550616) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592315) (lf 9150620988537844842550) (lf 4362592315) (lf 4362592315)) (node (lf 136354006221000) (lf 8781650055176219508748) (lf 136354006221000) (lf 136354006221000)) (lf 3522871)) (node (node (lf 105563922071696) (lf 900805694495195164) (lf 105563922071696) (lf 105563922071696)) (node (lf 125908377215173) (lf 112163608428616) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 8781650062872800903194) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391851))) (node (node (node (lf 79791760605869320014209030) (lf 1035927978913873974) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130304007577771) (lf 16643981352) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 6125039683181291503624) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974951) (lf 936849888703545382) (lf 974951) (lf 974951))) (node (node (lf 10805715081) (lf 136347495235608) (lf 10805715081) (lf 10805715081)) (node (lf 1515685) (lf 1116987273641803820) (lf 1515685) (lf 1515685)) (node (lf 14832804037) (lf 972852293282758664) (lf 14832804037) (lf 14832804037)) (node (lf 3162383) (lf 999917876880851032) (lf 3162383) (lf 3162383))) (node (node (lf 85837127663781805736280076) (lf 900805692213231644) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1441187619047702576) (lf 1117002666804314170) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810637) (lf 6272640665065582018582) (lf 1810637) (lf 1810637)) (lf 3178821)) (node (node (lf 55528357404707) (lf 136349911810076) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217785703672605851654) (lf 8486529204579442917448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801067) (lf 855785095008075808) (lf 61030076801067) (lf 61030076801067)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 100064618266648) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 12214255656) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333810761) (lf 1117004865827848268) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 8781623044573571514400) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 1035937874518523976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 963864884029112364) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 7231871349203642138632) (lf 16040714443) (lf 16040714443)) (node (lf 140754200477880) (lf 7969786166841337839658) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1286291) (lf 109955995090968) (lf 1286291) (lf 1286291)) (node (lf 135802505322647) (lf 7822320307239519846454) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568621101266) (lf 7010510422517748121612) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3178785) (lf 972885278631592004) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 7084369465202851627036) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 7527172407557188288576) (lf 5033730115) (lf 5033730115)) (node (lf 1035953273856082082) (lf 7674728322658879438870) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342675))) (node (node (node (lf 4630814725) (lf 109960223064104) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 954868679756480552) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 136353804124246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140753462198480) (lf 7969786163542802956324) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1302673) (lf 15435874315) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 7822320301741961707564) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 101164197134344) (lf 5839167571) (lf 5839167571)) (node (lf 210014640521278) (lf 7969849220534656024624) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 84023517438318590189256710) (lf 918844280247222296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584834534455803985946) (lf 9150539923744552026166) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526426767385) (lf 101164465848332) (lf 66526426767385) (lf 66526426767385)) (lf 3326251)) (node (node (lf 35736342732825) (lf 1116978477548388380) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926090784102505085681668) (lf 117660629778496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 828753601236353050) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 1122439) (lf 11543085067) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 1035940071326973992) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 972881980969123902) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 8781587017975575740452) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 10469212184) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 9150539918246993887276) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726248130400632900) (lf 882780300735184904) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3178761) (lf 936856486981271620) (lf 3178761) (lf 3178761))) (node (node (lf 1261056276323049494) (lf 117654858416152) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 4228341815) (lf 963875879145439290) (lf 4228341815) (lf 4228341815)) (node (lf 14966939803) (lf 6125039690877872898070) (lf 14966939803) (lf 14966939803)) (lf 3473723)) (node (node (lf 2886000675) (lf 918820093004709916) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 116561655005256) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 7969732118148251156512) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342703))) (node (node (node (lf 900799099506311300) (lf 1105978) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577765) (lf 126450951569448) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 7231844327605877866504) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986667575) (lf 1071957877524906022) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027071633) (lf 918828887084204056) (lf 14027071633) (lf 14027071633)) (node (lf 11437260579116744491030) (lf 954863182198292534) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232775721031) (lf 6124994649384040972300) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293455) (lf 882809985267433534) (lf 3293455) (lf 3293455))) (node (node (lf 10537361549) (lf 10469310492) (lf 10537361549) (lf 10537361549)) (node (lf 106115691389105) (lf 112157300195386) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832738461) (lf 7969741119849947774998) (lf 14832738461) (lf 14832738461)) (lf 3162439)) (node (node (lf 88255274378863047984037892) (lf 864785690750451752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 1117002666804592712) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164705535279146) (lf 972878685319921696) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p31464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee020805f00f542260228f649fdb3fb450a50878932035a842d0190141420e4ce835b135d4206030900a810b011c0424fef80c23fba83fc77f0dbd1be605c878d0df141f6333836aa0f71e043c6c7fd0f191e0e16a80d68df703f40e746f781721bdc37d87fb0fd61b7c3c1807100120fd283cc0f300c60a9c06b5077882e129283ac035014141c683880b8a0e7406404e50718df640a403947018e0202e2837c4f50aa141b627a8558a0d7015c0ab813ea0d340a43cc50678dee02e2832cfe104351f9640187e50cad3fb61ab8a128e970d5c581473186b62c020e3c6e30fd61c840e3470ba0521d2a003c15701c608d414980068593015c01c841d00e104f61ba82c8800f015c09e87bb0e62086400780071fd904f602b86e70e1604f27fac0b91fea071a7fcc35f10f11b2e00a80b91ff21b2a39ec7bb0e793ff604a8ffca0c70aac317427583c609d2830c0610366145c0a7477b8fd61dea3c4c7670f11406680c80b8a0bf1be405c4ffb867202e47fd81649eb7121c05c84a91eb61bda820c095208109d604a827504b5417602b80db013a01c482dd0290ddd094619c82509f9f018c7e7505985520db27dcc6671f71415e1a582bf06f941561a2905386ae0dda828c19f033a3edc19e904f90221d6e401875aa09b1f7439d504b835a0acc1b64f4580be010c7a2503780be40da824c79d0ece1bd2379c73d0f761bca823c0f304fa0b6280ec09101e609f480e50458fe21db2821c0fd03a941060f482ad04b940fe1538226a07b1a4c81dc6af0fde200c40047378fc21cda81cc0bf0196402a36cc6d90f513f3e1538fce9f7319bc3494759a05e1d644078fb88fe31fcc3f846ff8dfe02e23d1c8030f4540de07c900aa06b2d9c1af835716353eae1bb8fab0eb140ce0d68370a06317847a5502f85ba0d7c19e4fd781e23f5a816c49b01ad405e07790169fc701840d88fe28e5f1fac397502b8e4240a63f586e2861f01840d8830f1fdd01ee077807aa04f055c0e1474d80b202e43a68142a04b203c3ac502381fe0752810c0d306e101f6021807c8ddb1ff43764fdb9fb60b1a80fc80d0d7d3d3e3338fb7101b1abc7a7880c9fd316a432b8fe90f81407602580aca01f016c807501b831e05c405c809f20331bdc3fd86eaa02f024402080ac8dab1e2405c86d50e01405637d80b8a0271fac3c150118e621eec3c3500f83be086a806c3a30a1a0fea09ec06f000a04f23a4c09d058a1bb43fe8748a017010c03d5009812e125c06b47078fd61c1a3a6c7070fd61bea368c6d10e993f5e04881831fad1c0e3fd87029fe301647f8500780b200dc07181571fb301bc05c8fd90dbd3fae3ee87168e3f1dfc38f472b9fd61caa802c1970279400e1598326a003013c7be47158ffa1c527ffc289051a02541578ffd83c609723bfc7fb0efd1b2605c86f70d921e542524ffb8e2a3fe63fe86f89fef069c154838506d93fd67ec871e9fe702fc16c4ff181721bdc364871f03893fbe087814c9fdb04f403787031fd71fec36f4fe9901e1f8a7efc0951fbd3f9e36887309fcb20443ebc8030fad3f8e187814c9fc31cc405c86d10dfd3f7e15782589fbb10ac0404fdb81721d1c7ecc7fb0ded3f5e02480ac9fab02fc7e9c0c106e13f4603182b31f9f0784113408180be02027e6c3330d3d3f2e197869e9f93018c15981e104513f1e33786bd1e821a427abc0471ead3d1607b807a86d719bc7a2436986d603441b44fc581a60db27e1c3d10eaf15ec27c46db8db61d5a7e0c5490d413efe0f581ed0cc902962bf80a49f7b08441804fbb8a9a1a7236cc6d90fed3ee63b483788dbb1fb436e880d1f6f19bc35f4f919f221d6236bc7f10dae1db41bb4fb5836a3e7c1b64fb38d0a1b0c19786a09f631a1436283310d413ebe361869c9f5b07940194fab8dba1da27d4c7690dba20347d24fa783c6012c1074fa58cf61afa7d1c37906063e863b4874f901e1d3a7cfc0d50b111a5633386949f3b18547cdc5770d6d3e6609b83029f2f15fc7cac6150d6d1f9e3f386568f4b1fcc3d2470f8db21c3a7c9c04f041d3e4640787ec9f1f1b5c3a983028f5b203c3d64f8b9f1619927c6c2d705a2035a7c5c02d005e167a052c1cb014a062a7c4c2ad04ad3e1e2bd861907ba11da7c2c5b50d6a13e27c1c67b06b60c027c0c01b005e0f926a5cd4b04d23b0a7bfc09503c60abc12b4f7d80be03e403d4f7b94ae30242f78c0299df3dec677840919c93dee7bb8cf3081a338a7bcc0c301a6073a7bbc41f080e33a203ec05f01ee01f2000c009000a000424284070a060fd409f8f758f0a1c263ee87089ee7032406780329ee31abc3e287f3100907960f281e70cc93dbe31f864905563db625080d69ed7196432f85229ed31b143524f678d021a8a7b2c0f71ec7017c03d41d7821e04b20e8c1d7017e07427b0c0d103a53d7e02f80f900fd3d76252877f1eb71fec3ca45278a4e196c2904f598352073a7abc05f01f610a403e4f558d5e0ddc40088030ed53d4e106820500653d462bf86b69e9f203c3ff4f4d856209627a5c6670d2616a47a4c7ef0f87200c3e14f478d5e1d0c3f088069e8b1a4c7a1c6bd1e831fb479fc80f10193cf633386730a6e1a5279dc65f0cb6176c2ea82b5044d132e33386750d29132626484cb00653ce616e83531e6f0d1419d4243842e090a348c6670d21) (ReplayFast.packedGroup 6 0xacc113447188e2185c058517b80a600ca8bcc59b22ef1a243325175892617041fb5173872a45c60c286b6a2df0d7c2658f410d7d45b61548370a2d73cfc35d5169936a0d345ae51678b1a16a23b3c7670f813fa62c68fe8a2cb1b1435b51638d861a7a8b0c4cd0ac9457e088816ca2bb0b4c1cc515b89f2456632f85b4a2af131c7e15155898e13e289ec3452279454e30b86b6a2a3450c27343ed8c2619221f1c3e3003e0fb28a7c6c30d6d453607a80b0a29701342319149874a0f928a3c69d0cb216da8a2c6610b75450e3d48800a217181c88551418f461f0c2d3865109bd44fe30986b6a27b0d5c19f513b841216da89cc68b0a5144de3458324a26b1f8c3ea8600a267197c2db85b500a60e9c1f2513187ba16ea897c5810ac944b638d8800a257165c2da4f8587ae3e12894c5990065449e3d487f70d2944963d284e0a24719bc34a5121855e0db288fc7790f2d447636386b6a23716642cb8032a233131c2b14783859e1e0a88bd04506f144563f884caa22715b435b511185a6192281dd03b0d21443e2a68faea21b078c12b510b811e02347f351098fe21f62883c7f10d293f9e2c786008f0f0b741af83428017016c3c390131fce4054005821aa20b024407880d6814b15fc05280d70122062a881c5770ad1440602680aea1ff1bb43c05087835203fc843476580720394120841d00e50d8614a83750dfe1d941b050fd807210141fb90fba0fe01c287cc1ab022e05b287bc61d08fd43d6029820f006204a41f5411d823a05b2879c1ab029943c608881a302fa05b2877c0e1007a114c05050ed8c661ada875c42d010543a60da8588a1cf00dc03950e58b3e1992871c0d103a943867eb818300920a048704ffb811a0a6c7fd446f88de061c05750e1a14a43740e850df88ea0f9286ec38f0d6d40461c586b68e571cac10c421da022087286dc2e705f143663638394a1af05c40e150d5890e1e2a869c035082e114c03890d1a0b6027a867c42100e21ba43ce84a8a19b06cc0a650cb82e20712864c2ab05b1431e24486c8a18b0124056463b8c7a18ec35b50c385b2430606a84baa17f15ec35b50bd8c2e0a2a85dc1b51ed942e6096811305f142de2a384c51f8542d61ce83f4a13b06c4030909ca16711d41f450b18ade1aba857c21b00260fda856c31f063219927b6c2b71ed9404680883f8a157114c04f473b8e761c8c0e250a981f63d8a367c13f0e121b3a853c0c1017e0db2852c0f5031211bc05750a380620f9a850c1e5041d42160d3836ca0ef40a40395075873a0fda835c1b11fdd07360d381cca0cf12cc32450659ee216b232bc6db0cad417607a846d0161414607f81cea0371abc3b9837888eb0ea41d386648507012c1418475016140360cd878aa00f1b0c3524749852608bc06f803b04d21d227f8c329029d3dde07f84ba86531a2c191432186421974194480fa0220fda405c19b1fe11d26044874890130224842480780b64192402c0dd2035200e0cb90508fff06448034251811a09423fec0e720ed1fee24384a8827b0a5409e47f3891a40323f5c08920b91f9e0c8906a800f064400347e1811241d23efc4211eed01ce02b807280df015c037407580ae01d2038c05700e101de02b80768b5719a42d545ad8cd216b20b2c08b02c9086602d8218814302240504253811a094a0b3c08b02cd0fde02e83f6813b022404e443f811e10fa1fac05d07e90fee02e83fa87f301741fc421d80b6087210dc05b0435050e02c8142827f016409f414180b2050221ec08f0879027e044809e89c719ac27144e78cd6139a272c66b09c9138633584e08d27199c34946978cce1a5a26fc66b09bd16be33485ae8b4f19a42d345a98cd216a23edc7f30fcd1f463f987d08f5f1fcc3d747538fe61d4a39ac7f30e691f163f987c48f7f200c3ff474190061d0238cc8030e311b363f586cc8e531fac394478b8ff6419a3bac7fb0f151dce3ba87728ec71dd43b147458eea1d1239cc7750e711c763ba871c8e231dd438847a98f7e1ea238dc7bf0e351f563f087da8fa71f843e947938fc21e4a3e3c7e10f8d1b4e40786d28f9b203c3ea4767901e1f32261c76709851f763b387de8f7b1d9c3de47b38ece1eca3cec7670f391df63b3877c8f731f743dc47238fba1c8a3bcc7fd0ef11c9e3fe87268d5f202c357480190121aba3ffc8010d5d1fa63ff86ae8fc7201c357479f900a1aba32bc7e90cad1b4e3f1865689871e7c26140158da60052367c6cf00291b363668014a00b041c02c9004a07f018c81f4fbb8d023eea7e0c6831f813e2604a8f88816b024405a40b1812202c2113c063044d111e04b84468457018c115422980c608a2116c0630459097604a825c84af025412b4259812a096212dc09504b50536030814c82a701840a9415580c20552041c05f010502be04880ae815b024405640b3812202ca0a8c06102a1053e030814e80ff017c03f416d812605b284fc6811f5d3d7e0228f5ea13b0adc816509b82ba07123a1c7e10e8542660d28feea12f187414350958a961a0c34e5093821e018481c814c8dc71b8c3f58721038941362c487bb899a15a238bd04d0e2d1d963dd87648f231d9c3c847138ff61c4a848c08901be09a401d809ca11f00bc1f5508d822200ca805c05f2015422e0f0820e9e9b02547a646fd856218ba05cc6fd0171)) (q (ReplayFast.packedGroup 6 0x36463bc83be9b03319c03080631b02032c05e81d51ace05746c84dad80c601846c08d919bd6206a678c06300c231c46c0851510da0cc484f8cc790e222f410b8844903f206c916881e98e3227c281851518ce056c40d80631d1e08e47954c6780c2017c67a8c710a06339a44fc0610a2a149c459486d8a2a225c030852700c63bdc7748d911cf6140c7d786810d0a22d443682171081225e06780cb00c216243418877899a14923d9c0cf019602f403087b3112e056c0ae8d9110ee358244bc7b3019e032c05e80611dee363c0ab8dff10ef075436291ad0b111ece06780cb017a017c3d981d50d8a46b42c48cc68f671ecc030805f107733140ac8c668a2b20ac41d851510ed1ece02f8c7a8a2b033c06585890a92145467891630d3636cc7ce8063004a005c1f28e211b5a38647088e0b1bd248bc2e28897113e48843d94dad80c2055c6d6889a9c43017c6798ce319b6100c44d4db3819e02f425d8da71f3533c606780cb0b12145405e81d519ab0ccc8b14877819602f46d9923d105620ec43b8db30d36017c66a8cf11b4e385627986b69b6721dc41d80cf017a3bcc25d8da70d8642fa6d3c0cf017a185425d4877907615443419163107620ac02f80cf017a008c00b869b10ee335467884bb1f2e04b266accd502ae48a47108e15082220fa66ac0611b66369c208889a90ef032c05e923c907720ac2a5887706660cbc06580cf0b123294066836f10e2335441d884499ab018402f8c7105fa335241dcca500c220ec6f5c2391b6521de41580cb019e152c2c48ca5247248ec43b8845042e21c243bc0cb019e1624030887723b622d241dc0cb017a055c19981d524520cbc41d4ca5819602f4031806100be32946c081571cf637ac91ec33303a948ee3409162a4730334065806300c20c8434291d906d948de1ad8fa5246b0ddc919c773102d48c61178cb6a45f382c20e8e189b5b368c2088daca45b085c418522b88d21ada63ccc77046e31e26f2c23904823792914c06300be37ac64182391c41489e2bc86b69077206c42081371075489611a82311c75451630d8209228a0be2911c06300c20b9c193522180c6487e2ca85da9d67017c65f82351d654876372878508160fd40048070a4370a4c00552198526201a7d1c19703323e8a90bc65f0cc607ca90ac39d08020fd283bc2a104351cfe25290770f310106020873e9fbb011c7ee4df59bea08d46f6521381a6030c0ea521181860304317520f852e037c80a520d9f7e089a905c3ad0cc9191e02883e707d613d421b46438c861ac432347dd82fe457a39fc0ef00fd18a6129873f0fba18a2904d1170d2d481e3d2876ca40b127c1d68446a4071fbc3e185a6a40319c434851ff898a47f63458664a3f7010c04051f9877247de2c785a688af0d3c22b51f58d6a47ce0c58049016145262ca85b48f2716dc2da80532291115e308809b0fc61e4c22b51f18d16147a8f7c61d01560a228f6c3c907b600ca847c01b211d47ae307834b03f60afc13950fb86b643ea8f4c04d0169479e64d8e7123cb101473951e38c42172a8f0ce651cea17e473f51df842e39f28eec68123b136f63d087ad0a1d367e2b88dbc9a0f16dc33082f89a0b07ec2d7444b9b3e341c2258d049b3f11342288d9ea3b704dc6c851d98d8a1a7a8ebc1cf072936ee8e38dbb0af238928eac57f08f9474e3df88618fde1a5a052c0a5238621828e8c091012a46f630d91bca387024404a82d32385473e35a8288814b029444051cd8d0e14928e5c52f2365472674e82691a4d0dae333835f06d546ce883879e90eb099c1308d30814b46ac19988cd014a21d2712c0c9018a025c04991b30b12159a685cd1504c638f245dc58f0b5122961b8839690eb471c6dd40a5817600647b180c70052089c06480c50042024c71288a50afe029417b838907020e3435b861910ea212445d81fb1a1544563cf87f1224538967128611068e199c09488af105e21d429e91150f3d38962b78129115d342e04a8d0b1c4a0ce47158c8f046a38f2712ce351ada0bf471251c7812e024c2ba91c69f3319fc7cc4dbd897e14c42704dbb804e00640964d0b812202540498d0b1b76098c6de51c7898e15a28e2c03500dd470e30b8288a3831f543af51bf8fc61f1c2d351bd84120a2a8ddc303236a1a4a8dcc80d0d7946761a3919ca36f19d48db4f8f9f1e204a8dbc3030d2a46d636d87f8a367025c04987baa36300d4038905b0fc146be1a2867505ba0d4c7d151ad8d061a828d5c027018a0532892d1250f3d450e8a184dea077199c81d51a9855a07a411451a7883a08fc2d28a5089db03f48d281e1207e1a24153820f05b2184c2ca85b5070a0b9c86e8665064a13b40c281d6a34b0a9c8cc51a3809a02c28d0ca6514ae0edc525519f8c1618843df881123214676305824d0fd2409419d519b83de07c4332519983c208a28cbc0fd07120b628cac2411cf905060ad8140a32706b40b651918cee1af28c7c1a701ad463607e918b8352035a8c4c02f22f2132409651878bce3cd474c85c71e5146167a48692a1f70d2c1bc48a780c2149a44ec58f0b59225602990b28f671ecc44a83b9114d1ece1dd83b511391e4687d83f48c9f1ecc37443078f22005217fc2ff0c9e0c1a8c1c035089a027a378cfeb0de2027a0b2c197020e05928c0c2a905b145fe83484a6a2fb) (ReplayFast.packedGroup 6 0x3b142808c6e8e9336cc0308f231d8e3694243823505260bdc91787491c2620643ff405589c6403c3f98c610b02229c778806300c201542088ecb1d3232d46d840558b02229c77883fd019e02f425d806300c201547638da51d1a3ba4072819f046a0a4c22c846d1e423534047848d1fb609a46334c618fe6403c2718581114e018c0308c611dce363c73c8eb5196b1434637c235108131862718581114e018c030840f1b1a39cc759850110811fce80784e30b02229c1fe8d8107fa033c05e84bb00c6018402f8055196a33946378ca30922067c67b84030b8a08dc66e845908da33b463087f301be486a20cc40d08323362778c3fd1b01225e44b90bf081e102c77850bf9dce1084772500f80be18ec67a922d1e2f33bc6744cf580be32946778cf5080e33ca774cee91e2e109478c4ee9883648e276fc4050822103c78f4ca5881e329274bc581114e018402f8c6f0a1a22ca72bc581114e018402f8ce518da14044594cf580be33bc67b4ca588161044798480783be201a638c299201d319e17b8e56919f1b747dc489780be32fc6628407198520ce674840119bd172627a802309ea009400b83e90c320f92271d2231066172445e85151192179c27183fd00c6017c74b8ca719be171c1ff855919f633cc27990be8b9320cc27192230a2a23241fe806300be176474b85590aae13cc9188cdf07fe42fc67944e39066138c2058411081e172476f88bc8b93018c2e48e9889c7138c28a88c900be225c45e85e7119e33da44bc0cf01963ba4459858918cd172628a88c90b92171c2eec69122d61fb2271c8330a2a232402f88ad0a7217742718cdd080633da271c0630a2a2324456853900be1774651806118de33d441983fd004a005c1d883e5112e33bc34b87ef0fda1e8c79f84e3097a193428488b30a4a1a2c91086be912f112402f845919da018c02f8ca319ee32942e288bc8bbb145446488ad0a7220cc1fe8063004a005c2058411112e0fa41f286191dbe3cc445e84690bba461a44bc411080a3c7a419c5151192017c6388833115a14e444b8ce51e2e48e620e8f289067488c41951db86ae21fa419d1db09e631c402f8cd9105648e445b83b7114618544195239905613cc02f861310673a3c88e8c81111e06fc0948832a463179c2f688bd1c3222da8edc05f23b6233c67251db98e20ff406780bd119e3c5c20b8f23097615ec8aa4749819602f40e781d502de060c1b987491a993a5e1fe906c98e3145446483fd18e222b429c906d0a2a23247948e970bce22f2638c515119231c427a83dd116e17b479488cf8a2a233a638c3fd019e02f4012801709760f9427a8db323b614cc4598c710d161a1c66351db87fa033c05e84bb004a005c1f284f51b66017c6728ee71d170bdc8ed922e9b67018c7468db31d1548be72b84211ca948b6916842108463ca2916cf23084a3c92914c7a309cd488e415806d1089488617e8870a3b708c442248cf905614fc464484b8c3e018c2e085d9119e17cc42550fd8806336a85fcda70bb9338667d840319c13ede2c786070b513cae2ca85b69e4f15ec0114efb8cbe19642924ef7a462329a011c023002e3d44096480581162012779c58d0b4d3ba63438c709dbf0ff406780bd080a103c78f8f311e6612ec2248459194a3cba74bc0cf01963c9c2c4868710ed3a3e88e8e8e994b0e8c24580cf019616fc2c484fb194a0fea2eec6350d6d17662ee86590bb13a3e06580bd03a936de0c88db69c43101476f4e198d0e48826f5c66f0d7536f627d85889b5b18740558480912f0ff444b4ca5a0f610f2648c3571f6d320e1d1843c912f14542ac48318aea1ada3d9cce7197d145641887b30a2a20ac44b854b0a92226c06580bd03aa320c6528c911089329602f8cbf08123322648c023002e04b402f80250d360bdc6488ce907fe337c7cb83e49923018c02f8409192208cc65048979b5a225c3d9852b0a2a128c02f8ca51136153421988ad076222cc33f84bf1b7a138a6d6c82b194a04dc4594ca59c1621c244bc0cb0a2a033c2c4889699070184211840b1b52055c70b486d80da17ac1f98ce890630ccc65286c50d3e1a0443688311dd2018c6418e7a9acf184c2da4d0587821de43704cf98c1e3412678c3b30d95339e20584171db9329636283330d3e1a044368ee9194a22f4641c5c51df50cc6342833123b1225e02f88971e56108c67348978816102467c481f8d0633523d9cc830a2a128c02f881f112e359c3d9806319e23a5a6b3c7b300be225c67a4c838f66145444b805f19ea102c7934829897e137a40fc437107d1ece0318e0b19061b1419986a1235a1ecc44b86811052207c6338dad0a063a3a641cc830a2a1084251805f1bd6359c0ad84371049382e342832f2445359e06580bd03aa018444b8d669bd705744154c838a2a128c030805f190631b420384371135320e41580cb017a075428a84a300be0564641886d086e206a6f4c39d21f936ce031805f080e10846504daf913614b4459489f845e08c465a42c78e160b1a40dc82b1b0231c444f4515903621b428a8877819e032c03088770b11360641588b30a6a226a638c061098a149244fc8ad0a76226a436c0cf01961a0c2c4481b90da0ccc28a8c7100c236bc44f8c67019602f40ea8e1b02ae018c74b881b19e308e47994c718a2a227c6388cf11b01))) (q (q (ReplayFast.packedGroup 6 0x4872960c6c30c5a176495fc2a70c814af6344859d0cc94ae632f865b25714aee2f68a3aa573088c2ef52b789f24ad61d89184a5673d243484a198bde2862958c575098e13e41d292af80a20f9a956c66722294aae3438664a553181c3058994a513181c94452a793ee15cc60a4fa99f520de2952cbab0ae62722951c57312fd4a86607857313e14a7e1ad8f54a53b0afc7aa4fe58c4249b47f29190a4eb184c93a529b8c161efa67ac61719e94a66917851ea30b181c8c291f6a157181c93685e121554a5e30787bea52b18341dd9142a5271f143b652918c4219dc35d528f87764502946c1fb1e954a2e2598daca513182c55a5257893e18fa3e4d2570f914a1e2ec859d207d4a162b787e2a5070b6432150318b1a19c481851298b7a16dc1ef9128a503187c93b5063a0c6192293fc689064d49f62a8869ca4f71a0c7d751438cd6450a388c7ab0e2205827c4c5ed1f1149e6259863ea49f19c492752778572190a905c3ab241549d6361863ea4e73cac2ec864319de3f3a938c1f51e5549be2978c3895a3181c568526d8b2618842fd526b82020b62934c7c51c29499e933860f0c1a2b52933caef0c223062568c60b0c122b42932d26513c615cc60052658ade15c44ec5263809602ba4f5c9eb0ae63022930c35b06f1497e3048607181d497630486071835496e07a80aea4b33d2434b52578f52139a92ad14110c1494e24b8446a4a30264146524f8bc21a4a926c6870ba9492e2178047086d492638c876aa48f3dc42d452458be6179c53c5243837e2582920c121006522763e2889ca11b025c27c83a5211948fe1a990fc9143002c45048898016222291ec35b21f948e61579231835a0db225ac4b501ad48be32f85d4a45b133c0194fe78c0e3f9a911c67b06b61af2910c6870a3d4876341851ea4371ea43e45219875a0e942da520f83e2078c2db50d3a1a6204a901c53917e548061e99148a3f31fbc34951df8b2a45aa896d12d02f5461e11785caa2df1a0c2a5851ea2d71a042ea4ca589a219923efcca50fbd3f1e4e88fc7139945a6268814922713f1e3108fc6a2bb181c5e146dd8dba1a5288fc5930c42180a87ed117099543ce25983d30865434e3f88fb899eb0b4c67a50bf8f7e1fbc7dc493992660fcc49c50aba2124802852c58f213719bc7a550778fde1a42833c6211721403e1af902f209e1af239fc0e70e7d115e2b984569ff719ec8b74df583323fea6d5c0e71b5522d62f088b49bcb039c90e4d0b9bca37d243ac8751a153f8e044920e9fb717a48ef4ee981c6426a70ac6071c29384e2518e129b5f02446d7481b8a56206a455c03b115531be2088c6e9dbf3b7c7744f898c0e47e2238c0f508e13db607090aa9e4f06a42c44f238c2a419a790c0e121a5094614d82508ff703ac3fd413d81d204f23f5c0350fd536b62bf8dac9e2f1b1c8ae4ef1834a053a44ec60711393bbe1ad8fa49dbb045c879446f81e211ba3f0c0db0fc1119e02490a484f7119c13d8edd0162007400f825701aa111a76ec0c10186095c01884469d8f128415880d68db31b6479e4ec583c2089a759c54709f13a5e2f281fb0c1e459a749c2a704591bde37b8003001a1e42747c1e104553a3606d809f20b601ca745c6610bb5396e07a80b2938b45a41a283491389395e7778efd0bf23a9a70ac3bb1139236e46d88d90a72238a709c40b00a933be34485950ba932966528cee8fbf329467987df19ed3296652922c9b670eec1dc8a489b5f017c0778f6c9b5710842544da78086075a6d2c98d132a0eec4c74da3898e15926c6c1af22bd360633284751a9b167401945dd8cde177267ac6c70c8933ae0f48f8899c300fc20a85a5078132ce08b8fe29943043c185814c993f01340564c6b8826114c0708485073a31ac7ae921498d7104c229803d01c214c41df911f094920262988537185904d61ce848508a600f487788090dde04d480983f498cf18342d348b58ce216349018692912f14bc459484b8c1a3d2a394c5c720ed07fe377872903fd1d2635d8f410d291b5e36b869689c7101478e43fb833e143409f4055912e105c20e8f2480471bb404e401788a2027a005c3fd019e02f42718055002e488c67a84bb1b4e002c02f8ce900c63284633863519d6170c03185d91179002e1fe8da7019e02f425d806300c2017c2488d4d193e31ac66f8749033e14342e28c7f001632cc31e86390046176467088b50a92212a005c5c5046e0a4c074800b07f6003400992189a9b0ff406780bd0976369c031805f0806329c6a6863518cd3536031805f0bb233842e388bc99eb005c911805f1a9a33d466c4d4d98de337c1ff8cf299eb338c20a8ce899db018c65ac6870bb531be20490fc98cf38540114c6185fa001a455c2690141225e78a84231e31210630991488e931d24747481983b608623ffc24d1e711726030865f0cb214a200bc3fd004a005c3ff83e500aa172436185588fff13d402a47f38fe632fc20d8edc8fe7103c2008cbc80ab015435a83fd0fe6033c05e84bb0d663c9a3f9c05509c6225c3f98e571d1636ca3f9c581114e0ff402f87f31b5e103c20384ff080222ac27b8cda8fe71604453806300c23a5c2058e931b560bdc2868e5b046221023a4c0cb017a06140e7405589c6403c02a874919ea017c78b4749912e16044538061194a36cc3a484211b46) (ReplayFast.packedGroup 6 0x41748d180bd01e6190c30f93ab0cca4bac3368aeb0d2a1fb479f874b1565414e34493a70cc93fb630982091e552c769be8b1c9e634ed412f8091009a417491282051e6203cc16c80b1019a0f349d64b7596ea448c5fa4b75a5061fbc3fc87410ee609cc3058ba720a62dd2798d3b504be0244026905d244a16c41028129229615640fa83b100820264321861f24224e740588449079a1f7c79892d7270e206c5fa92830cde3fb435e922315f70d5c57d4fed8cce204440987410fe23ee497092031fda4a6a40dc2e7194a1a2c40d8f529e633cc4941c34706962d62912c613275e02f406680cf0c5e4a0a798cbf50082026433787490d2a16043f787ed0e821e8c79f86bd03423cc49708fed09be12f49b84fed8d5209cc5d182bf149d3cc67978cf71e623a64765808f0906015c072829f0d912c269cf8fec8bbb2c242ee4caf995e32349128e2882370c9c08d8664a76b0134020939920ba4ed407980b107ba4eea57acaf50be64eda9ddc55927614ee62048423197d32963458ca4a76f179c50653b58c264e6482e8643009a024442b93af242202c41e693b3823e3d4a57acaf50bd628429d8c7df15854ebe2db85970b324eb608f8032a7570ba41758032a74f0bb49d3505d809a41729cac5190a2619929b1d36325bd32be9ca8caea753126c25d53a785de00ca9d2c49909754e661049398a74718bc32153a19d82335c11a8e86a73f0d6c1af8a28907f002c41f539d856a08a2971d2e317bd3d0e3378f42973b15e42b481690b12128424c86428d831aec3608677173a0d5c5e847498cde1d229cdc64d09bd4e660949398963b2da41af8b1ca7330134055861307ca4e5e2cb85b6a5bf4b7c6164b1b86ae0d1435f904f067d17762ee88cf16360d7c9cb4b1b9636188458c539796ce18845b24b099f72233c3f6835706b63cfc5849291160d4e5611d822f193543f61a9834521f94e4e907825c927b2ecc49e539199923adc11a8e7ca71f1a2c26882ef0cc94e361af8b608e971d2c35e538b84120a323a5d2230e954e269be8ed4a3ab02ac8ea473186ae1cc29c3cbc9270b2ed429c8ba296af19dc5ab53839daa3ad41ba8dfea703488c5a04f3786ae3cda657ce67244a32ba37bc05d0ded4de6028937907c94dfe5ae835f16214df61ad835716154dee2bc81690ad14de61738474a6ef052c89c53758ea6204a9b9c113022a19929a8c66f26a1434e8698e67047232ba87bc57f21ed4dc62bc8562a6df21142f488bca6db232442288711fb622f29b5c579229d3e0e10b8f82a6d30464292536794ee085c62740a38146062a9b2c4d50ac9434e11b82411935308e8698dea927b24f45de4bb3976614bc5d9853d12652f063378669230a137485f495f984614bc29e895e97672ecc29b8930927b2f04298893ca6c74d8c29c853d11f94d8e55f853f12014d869018be50a7e25629afc34b203d240e9af852f0a7a240a9afcad90a6e2402611cc230a6e256256fc6870bad243656f8ae30a6224329aec525219a147a9adc43724963d8a42bc00b10ad1806125843b0c0117ee2c785faa6b304dc6c751158c0e19a488a53578d12175a9aac3b111692f761dd8bdc9a97352c7295353866a0be29a8c6790cf62d1a9a7c333072948ce91986bc97bb0ee45ee534d92c214dc61c534b86960afc94f53498d8e3e341cc53478d0e19946a6c59b1a994d1695e8032a68714f447853418cea4a3299fc05307ce4cf6018820ea6771a1c6c0532d8c0e07ec996528d8b1e181c94646dd8cde1b7292cd2590b514c0e1a593029e93181c7a4528d8bde4a3299cc36f056e0acc2ec53378c2a120299ac7410ed54cce82484a48eeb1dd437553318bde286a45dc1fb11761a5a997c5e10bde29ca996c5ef1e91499e33492669e931a4445dcf4911754cae29e852f12b94ca63d184e0a64f0d6c1bb532581721ee42c1478f857e298a366c6cd091e1e3c21e53238d06152c7d74fcb8d861a147e553218afe4c7298fc54b0d454c7630a914ea637163c2fe53199ee247da25ac2170b9512b625684b4a4d3152484f5267a4d21e7a568cad124cd4c5e324900108652fa615a920c8a5b14b45f4853112814c5606185889e873d0c34a531381a612ea988c4cf1ea54c3e08d8150a61b1dac82b530b899e0eba984c4cf0cc914b6296853b12b94c1e34f86a50d061542982d1ed0b690b061ed85b885770b0415d80b8a6070afc91b530183c2176a97fc49d088d4bf62ca924ca5f71fb434952f9856a089a97bc5950b71472e33991caa5eb1a242ed52f38c263caa978c6130b7949c63099270a5df4bbc308860915b94bbe603860b15994bb600e803107c94bae2ca9176a5d3160494852e7a5ce18243058acea5cf304c3088ae8a5c34b842f385e914954b7e96f8966a5cb14e4971c53d12814b865f185f314cd2cf633a867116794b7e29d8bf4a5bb0afc1bb52db888211da96cc49d0b1120960058824a5af4b6c96c92d6a5b73084616853317bd4b66297853917d14b5e5fa852d187d46ce33391b2a5ab4b5429b853f17d14b564a0853312b94b4e33a867316254b460ea818aa59f0a9412b52cd874a111a57bcaf70c12182c56b4af795ee184460f52cb83960e5a964c613229d48d691a86bca40318649005017a02e10ca963c3ad0b694876262921ca58b187c32052c393f2183c4cc521d8a92)) (q (ReplayFast.packedGroup 6 0xa32968d19b04b937962428de4a1ef02ac87b45fb8c0e17ea94bc6072635489e3618f22a3ef181c8fb51318c3244c26d7c1b51b5d22ae06f88aaa31315e49f442038c36080a8aac57522a93e8e0878ef0901f00c48c4413580b204d2405c18f1f450d860c9836088f7022c405447988f61ad423c47298b8e203c39447e7882e00e4038479182ae379420587090fce00440028790a41f19a494b51a38cd21efa899c0511f033e04096502d81fe40b288bd1170d254486155918ca0c7418c31f4e378126024471b447f8122025c23f50e38126025c2b44ce59dbe33746728cf6a187052477d4f318292149275ac149064d32969d38ca49d3f0d4c1bb4d818c56493269ec597079e16d2699c6610cb20c922e9c5d30cc9243e1ab890e98bf06d41b64b9d97be15bc5eb44e9892e12ea05ec4e9017a08245ce4c45a242069c0d6818a8407166410185b697a741042eb8bd18c5a09725dec0c121c52e76309828b241e206a5bfc599279d2bde34593089073398467b82311d311916908864490370a2c14682cf04b91da68ce8c44817b04a405e92df0c262bdc79584e9244e15e405e88410b2a081402992d7270e468c3378b7f079a20e49e2847d06ae12dc54181b9276a1da479f86bd0c3e2b7c96b820503aa0314068881b044d2a0e0c5811f15052dfe34386131e56081442080530b2a0f94899924d0bb618b41138b5785ce45e257bc129017a4b7c05e8579244e13a49c392e11f721fbc3fc875b0ee62bdc0dc93b527892bde0c5816326c64b949b08b8315eb093489e4ac7849a09b240ec6110ade4a7205ec12901792036308860b16fd0bc6308860b176102f605e88a1244e15e42748613101a2104795820d040a4f2c178883908fa207457542f1841a16544508af710ae3e04899879307ca00ac57593710b02156456382e705e20da49c48bc8958f4bac6c0836917924df43368c5f26bd203605e88a10af213a4309880d158e4fc423f4ac7901a02f445085790c2616d42de91330b2e16641068d33023e15a4541c0930065203605e88a1244e15e4274861315d620341ef8a83040a4f2c41c847d103b156431d82f710392a0e9d7809527ea2bd2406d227017a2bac45085790c262bdc42b8ac7226634f42d893710ad216040d78559101a0d2c5de8b9d27520da49be8c5f15062d5a5dec58105724f348618f5f246e16243ef93a9165120365e98bbd17a22da4948866b068e203269ed39727e52bd62ac8d16958f3e0404b83a51ea64fca42cc1a7214e075242bcc2d0ade305240ecea51d6a098c69e40bd89d2156405e881d27960bdc8fd8ef91d4a3ad469e8cc504c6090450448398c264fc43c985971a6520763098f2b0b6e165c2cc81250ab22bd408f91fb10ae2b1c0198cf7103a20e403688589c6f02ec06292d09a67111c08f8f729a57025c9e34af59a5616da563caf5158e3cc2695c59904b6345e68b8e9f1a66099c71f4d179a2e09841348d2a9a2f345c1318e36a7ef0d6c1ab8a84a7df0d5c19e53eda74e47f25bac7bb0ace177624c8588817b15e491384e90c264f3405e93ef0d6e18ec2ee863724e517767f993f508fa44cc05e93cd224619bc3f68f3f27ee165c9b885810b121afc9d485dd16ea3bbc1ab93ec96eb2dd41af8b14a7ef4ecc9f953f58176031c16c53f38b7a04941f253ef8c264fbc9f8d3f10b2e0f342da53f1812e047c7a99128817b02f406682d8a7df111c2cb8792a7db284c2f48b06a7d7196c2ed53e982d64d929f3c2a504b147f626691fca79b03549e653e5808e02029f1c2f71df14f862ac83351da94f7e05f93128e971d2c9eed2110c814f6e0d5814ea7b33ac469b82691c894b86970853927af2fc42f48a4e9fe703447f953d5a14e4602861c1012185432690890c8a7a70d6c59753d180a616d29e7c6130b6d4f3606182d89edb00f47b652278d8e184c91353cb83c6096a9e4c2f707314f1e1d28032a78b2dc429c8b82a78701441f253c194c6085c61453bf85a60a32274c4e903124cea9dec6c705a60a1c1cb82af04b94cee309911c89d304a42745311864e0c8c0d8814ea5bb4ea46529310a5b30d2c96e4b578d7e3e945ab512b998a3ad411a8e7890ef0acc114483fa5b215a2274d12b09d2184c41f852b25ae16f426684e90122184c2da86590a3e21dc9d9483fa2564cec2748613107e16f2444c2b70c5d001e70e8cf71d9636c40038e98907f024441f888927652dd65b285e716b120fe0fa809101324ecc42b800b107e0afc5ba4a839022205c3df87730c164b7454153bb81e64ede9088642a3a7199c8e953b5868a0d5c1bc512b89d2184c8954ff185ce3fc29d8c345205d4ea617391fca73f0d1c8175399888611da7f8cff106414e0e2ac8526a3e315648f8533b89d24a6e3099283841216f2672c40319c949062bc84d502d6480c912d2ff0ad1480e2bc93710aca111c0b58f72a29705a42b24f3195ea2802563c5e9158d1d2e32493a90c8113a679886131e56013404884e904be1d2c8a591a38016226a8a5c0911e62452c30993b31e55452e83684e904be417479886131e5601340208091004a00bc1e683a70fbe468c07880f3214e452c96b82f727062e8a8a5c6870a4a4cec28f82e721991d2e1ee83cf234602f4102924089d313a49cc905d00824ec2274cf310b2a0134048852b0ab20f741e784e92732) (q (ReplayFast.packedGroup 6 0x3ec0414afb86b62bea64cce2f047a08fc1198c98991308dc64449cd975e026c4e6546d97460d341a289b0a3d705cc8f5546b8c1a2af2a34c34b069a262a583c357160d519e20583ff19bd51962b885731809518e26292aaa8c3199c7aa545f897e14bc270545b8c32517a79cc4cb1f223ce2457c4b328b520de41b8571115d517e2bd83dd08fd51761eb8eb2a17b024404a90bc95071abc3b993b48043471c01080910056009c00c8029025a15e4541545b812e02441e98478a8b3185493c545786664772a2ac65d0cc21752a29cdf702ae362a02ac41100a9389e11c8241047e389aa28c24d110d513e06380c506d93a2e32e8e8aa80f1e24a03544d899a15aa894c6192251512e32e82f8a89318642da54478c2e453aa22c6090ae61efaa21c9b70ae22e0aa20c02f09a6440ca1fd3970ac54ace95991f6a87b17b4a09543b8ae626daa1cc28b01e602ba919c35724664ed2a1bc3bb23ed50d68008398a8671dfc3d8507fa0fe225aa18c4c30029086e149821aa85f41fc03a542d8efe1ddaa15cf5d112d50a62369100a84f16348df47e781ce1f9a98cc60726312dbe1af8b6ea22f19d488b54258a7a258aa11c74f0fd1508625c8648a05b18b4816541f8c5a1902a0ec689065512d633e84b4a83749847498640a8330d147aa5369a6d24d720f5c2b31fa2089c0f582f8a82f07ec7db411b86460c9c0d8811b23fe053a6c6d1031b1a158a563c347158d428e00e90a2a82b012405a51b586960dda890c2e905f13bde2bd83dd09f1329665280329cab1284890482b86be19d42f4882b236a3ee2415c21710552f3e55b8bcf049a2d92717ce2f1dee3252717ce2f046a08c47204e2f9c5e08ec7364c6d80ae016402e8c6c8e171c2c72c84891ca91c2e24284931cbd01be037823b0e15504e7c4853925651cb602884f88e4f0d7c16e833a83fb1cb439381fca82318642de536582224d92759c4c51d65503e76885c51cdd503622183ae9b9702340458dcaa8172d941af8b189a0b00e41cf84511a0a502606d8072a80f064c07587009d6f0ac412e4e3b9e720d4c7d547af8f5e391c75b822f1cf91ebe3d7823d0466399a3d7ce3b046e38a2288c7530f5e0c0c32a8510a80b19ac2b887be83ff00ec13481ff115501be01b806ea807090403b5401806e01c241dc83b02ba055c6c753ff845a08a418a8fbea7fb00d404e53fb806a00ec64a53f9820e04fa9f9c10702cd070e0c8815703851c2e38582c49abb064c6ae406f847601ba8c9c16f23254fc61d1848b07ed4fa601a8070a7b7125c96653c78876158a19ec2dd06794e5e0d7816c9a1b06cc0a94b35811a022c686495192a2303409b8b34a7131df437a50eb81f643aa9c3c61b0b694df607581c483d307a41568226a6e33b1402280c11ec54dbe340868326db08b40688152a6c7045c9ed5361809e422a9afc40709494ce61d292fe860b016402d8304a63f1ac414352e98c2e0a1a948c10f02a1498615a822c858f03941638072a3f31a0c98f51db8b36176a35dc6710c421aea838c65f0aca15a41d692fe8e231c442734fcd869a49827c7c9050a7a2b6a486c90312191ed62c181670e2a1ed27b8cb8f06be2d2240ac7d310293cb630f8cf4855f0abc1b84e0b89a214926dac3490f7d368e33383490ae642fa6bfc32d21b535f61698d7b8d8e0e5a663c4b30c2a1e0c8f78dad01560f5414681e3006531960298d2a983f14bc9b191229193171c2e18eea918719ec7c78fa4917b315c3068c1e916f03b425348b380ae41c2456c6370c660ac424f825d00623e6c22348a7890a140c90a489b812a0ab406b489789160e8c1fa488f832a3ba21c3c3870d6d21fe2ba8da290e339e417e8ed4908b1dec1e047298926076c394482b85ba0c0228ac61f0e91070e07181c3205601c21b7c3d71acd033e7b88c66800b001409f40cd8cc2196419340cb908a033c4648e0b019e2324005889b264622cc36180cb00c2017c438887f111e033434f882b026e0dbc663933906b6367411c8c6886df018c030805f18ca360c11f82f71ad5033643f888f10e2033c464800b11364c8c4598515019a032c03180610d020dbc663835b1d0614346bd487f90e2033c464800b11364c8c45986c30a2a018c030882b026e225c7dd910f198e21fc27f8d7c912f033c464800b11364c8c4598871105604dc36188ad0a623f3443fc0cf1192018c0308681198e35e434c8d7e90bb0b741a983008b93181c3e187d722ce4a5c0fa824b050d033e44b88bd0ce24dbc8fc87c3112e22f49b780cf0b9222dc74b885d10fe160461188cf0c3e228c8ed888e9147185c36382d30c8121fe30b8897117a16349b786710d261fd43e9868f00c621fc663936d066a172c36382d3258921fe03084cd22711726067889726de22f433886930fda3cfc3d1800b1136017c87988a30b92359c1d883d7115a15bc4538581119e133443f93a910e121fe1af887e914f229c29584e68b93172497488c2819f225c9b788bd0ce21a4c3f68f3f019e033403088b3118618bc31092911b6a14347964e1989d6199244bc05f00164d8444d85ef26be22dc4568e190b2a359c879889711660ec445191230ade4d8e3f787a310514d8603185d90c3e41f41a8936110e20dac43f536180c6018434492f50cc20caa9afc5ef116e4c6e309930987ae4522970c6170c6e) (ReplayFast.packedGroup 6 0x4682a19c5770901150e24884ff07ea50cc2a1502b8836223c815949ca99f123421e522d822a48b2a66c5fd23820cea9a2c2e716ae4d12a65c61710614e1e88d9386a4b7012492d54c981e2531e02480aea98b13542698f529bdf4eac3324b138e622c4a36ad47309261b5214ec29d054637ba378c03d01ba05c43788166a3eb185c8fa54c3805a006c10754c1808a0202a5fc349236552e66ef85a51c1938c688d85b89c5f15ec98e4ca999523a6c731823119f532a67178ca9047e38c2888c6c70c2e4442633c3bb18cd0b062ca82c0a84b1acc2405413809e35fa996c2e705f244dc103814900654cae0df83790ee615cc3575209837e48228c5c59b0ba944be173859525ba4bca896c1f524b135862b89124901320246b0853d184138e6a128c289a6b025c24e918a9a5f38e469a8d1904c234ba7dec6b1072535864048c3e998f259c995895298b3196c331832490770344114480785a60e4a3d6c1a3039d19b662c912c8bef018ca5842998532201a287c83b1ac10d0e2628ef683ef186c2dd413b9f7a1762099c12903ee04ec99681f7027619b429784bf22461fb479f87ad02663e94287835f297104ce09d852f22461fbc3d181f70266331c340858106860d7c05e920116f215bca2f43438af2196c2b28163027614bc89187ed0e9e07dc7a1861f0686176410894b905fd0d0e2978f4322461fbc3ad84bf0cce19b416e92770fca0d0c2fb8964998f2e3c93b896082771a1c09d8b8a8e2f3a6417e8db08b23187c451413b83ee19b416e835f02761d4440883010d7a0844150c61f0bb104ee34381f7026630e43ad8fed15c20d1c393824d187904ce343866d02661fbc34985ef14d619b434a852f14c504e618185011f4904ce0fb816f0cce1a1c336875b0f4644bca098cc705ba0d7c099852f097e448c8db8f430fca1fb409d81390b1e16443a7830105421c5c356945e8e2f1c9c81782530e2e059a099c1f7198e1a1c89794130eb61a1c57081f706be0b740b7932b12ba46dc36e8f43026604c424a861f0f6a40bc1a288a3177d331e34381f7225e504c3d18b8b07662a8425f85791c4a1a1c99591230fda1eb40fb80cb0cda196c5bc8925026e2e4c287943d0b02047c5b88563229611042218cc6a97304dc492541398424cb65c1895324ef0d7c16e81370a6e46da897c75b03ee44bc6158b832397093416e835f068e0cea897d1cb265a483c2b6852f0eb607dc336865b24ee4e7c1af8163225e1b72996c52f068e19b493bca31265a2e4a8e5c1f70d0e472c1a38b8aa3971d6c3438c3d17160934393486f8bde29aa366c61f24ee0dda1dec35b25b107de3438689168252e47dc87ef0f46472c5a48129167207dc1d9c52f296907de34491cb169252e4a098fb90fde1a1c5a086670cda2ce425f8b4d230a0ecc1de8a8f0fae1f0c4378873169a163c7db8b030fca07dc12682e51fce1b3494b54138d12472c5a494b91f721fbc3d18687168219b40948b390a5e52d45978b4d2826461459183b1251552ee1a88f42a3971a0405e94b91f721fbc3d186890d0e2d0432c9201165e472c0948b38a9731a243408659297252ec5a4836f017952ee34494baa9731a243438b410cb22ce429791230fde1e8c8e58b2f297252f65a494bb8bde287aa5cc681296f480405e51cb897e14bc333856f09be0ec41dd8b490b6a181430d91cb151e0d1c58154b5897e0eec2b784dea9670d2c90751d593ee15c4616518f8c3a4752823c6610cb20c8a0d0c48703421e2a750c2b7231d3906079804b016240742bf911d208d243e487835b06be247271cce391d42099c7204e3984d2098c71c514d88ba453400f9252a1ab03ac86a54b183c245eaa57c039082e5212676cefb19d952b68099074a95707a47e7828aa953102ca4254a79f7e08a29edc0471ec542be1498485081217149ed879920261cbc85742ab893e0aaca485075890a0ffc83a54a5883a23aaa51c38506cd528622385770ac9174e2e885d2a0d341a49ed4f5b832a3d6a95cc2ed25724af2a4fc48905464052a4ec0e302ba01c2a4dc79d0ff552661ff90b49c770d1471d54978d6a1922a4ac50d07f1524e07388b2a923017c07c80d6a91f05bc0b6548d83260a543c5548b811a0a6c80a5489893616228bdc47522f5521e0d9814ea90b039c03953db81da12a2314c29d0c51201e0468806a5cb11649ed51f58c2a47d296fd2df25c74b8c972853f12a5520e17c9481809e04b2a3fc4c50a5151f629e8c26a8f7090411d8e60970b2edc1ab8b84a817502c58b835f16c5502e1ad835716092c1ea05835b160d4fde9fb8a8706be2a5a6b0cdff18f6056c6b0538d9c4e4e3458a502781c6409a6b7c45f2021340e6b7826704c2340a6b7ccfd04c635ba7c7cf8f15d551e69d39136a29715e48a554778afe11da719d4771c660a5471a547785220a6c71e5475806207b49e783eaa8e70e748ba4407890a101c25451b181b646c2867c0e7219d4e4600883f49c8f32347238e7d04623322646d391047208cc64653919c5208fc64d4d0ba1a64e42487c90f122131e66858c79190951c617b869e9c5f08cc11c8c969bb30d341a289b698ef32644784c7598ee376411c8c7498ef08fc1198c76990f388c11f8c869c4f0d5c1ad8b02993329040df897e9917389406b4c899c5e32647138c891c5e32647138c8aa8df))))) (q (q (q (ReplayFast.packedGroup 6 0x384e709946719d12676542834f1339456e1eb854d0d3a1ac4359915a994f085c2f58ca6aa7717941214f858cb2196c2a68f84aa7320ac54755378b3207842db542d80be436a3a2c1fb0e8a2b1a1f2c3e907ca1864795405f80be530287fc453007a0ffc1ce9075285a0f02824d0ff20e93c4604994b087f3124c1fc4f0b8d16149477d866315ed331e334866b18650286241844d094a41240504ca58d1e202257bcaf7194920264048cc69e133c2c28685011e113c2e78585031e2152c6332937189aa134c019405fa6e23f2c02f43ab87562d5a02fd371008a3d8c060919901f602eca5881e100be54dc21782e70ba613249168552aa6f01147b180fb2002190aa58c04500be3d5c6dd900126e23d8c06091990d120b9ca5893730ba2190aa9ac52f14d554ce1ad834d2035008e01187809b7312242544db7821e40e40a74d5f84ba0a226aec4732201356e6ad818f032e357a6adcdb71ab535666ac8197032206746dc4d599ab2063c0cc8d629ab335746ac503d8cce40f2a98c49f088d43fe87f90eea01b3dac56f4ec7812a3b1a602c08b201904760d6811c97b72f6c60283b9182d3d062658f4124453bf602383ea91933bf44648e7c93d727ac2b8856f13c136962b88da4aa5f0d3c54e50d98362069486c8ff29eeb3dd4939542f880a50baa96c08d05224052a95c4fb2a534b545fa542fa16a00e4a174d29811a0224694507b990641ec44b5527837e48ca105c61b0416080c8f647c98ade0eec3e48c669b2f13fc2808d96993f197433085d688ef11f464f847695af2b5c60d861115e12b5e307860d15ad5496307860d159d226644c8378aa47092c19f53198cd24c623acc3530eb154862f48a40aa3f19c42f48692a8f30d5c982c379257741147dc420b841616d25d2d2bb0bde17cc5d252bba576290a105d11b041616f2841c2032609400e06393a720053ea61ad8fa8933f420c1ab899ea0071a2c8019478933f0d7c4cf51c581b64712a8ed51b06ae510a8c8cf3f2321546e5da85711391546629e8c00aa2f3d8c21a551592c2181c4b25513984e181c6154bb9977218845dd4a379466181c51b54e7a9ce448a8aed15d178d54460df89b685370a7c14d8e64aa1f2f1c4fa81bf12c954362138efaaa170d5c36e55098a2e43e48b055078cba198c9684bd38cc21974331919b17a550fea1f8568aa0b0d7c7d254eb8af63e52865c18f21954a3e306928ea99303fca7551e38cee478a815c039205552260da9488a15f08dc857549589225252203c0eb080d519e2049466a883110ca20536f8d0a4dba563c60b158d409e0c89026a8070394a0154998352075245bc489116d49060169240a7d7197c9f55195846a4652641c48b190551ce36394caa8531214a4c54098c3a3e6a8c5c68723153e9e13c8fa68557025c1555079812241e29f4c0db27d14ba616992e8a3b700d4a04489b8d0e476a031c06311354efe30b93bea4f3185493c51198aea44629dec18329912cd60448b34901f03d4a14402b8056203a5e0c607178137ae30b93bc8d8337ac360413587fe04d29fec6171035499e3069266a7f31a042eb436181d20d82920c01b24814fbe1a293eea73315dc9cc52bd85da4af293cc6c324f149162f692449f5b013c7d650cb81ba432a939c19727f1390613e8e409f83098c9fe404d809a0e9423183e685630ac48864c31880651ca3d9c4b10c2618ac93941278f663b92090c12702423532350c6c50d4129a653485ef186132862a48ca11f81540e34185490d3954061a994f0a9ff1d4c18054fd8fd2409419e54fb88d24042a7cc229234a16642db54218d8e0b5c3099420a9ef078c75b51df8afa3aca15ac68123be487c79582b51d894a4e74b929320ad53d611181f2a9e7194c18054f185ba3e62892c66b22494a663439298a9df06fc9da528f8ade4a3a6b0c66b1ac142fe33390bea9db163425a54eb89363a829acc53726b11b662b886d928bd53a61a7879ea9cf41149da54e58bd6085c74848078d8e201aa29d453197507f611781db04d200ec0fe54e38c0e183c55c51e38b26478a8a5c58722953d1e1a7809b0ae63d1c13954e18cd219ac5f04d6d87a6359a296c52d17be254c29a8c209a0735b46818d00a9bf165495554dd8a4a043c9ae54db864a0c9c15994a6a9af15b498e538986d23b5296ecde71af2055c64d4ced865e436a350c33305f219743504ca1898a13e402883e7005e0ea428f85250366053465091fe91430b9c96e48999f420c02412c2dd0fc91b563e884b48c6712142534309807a0efc9c4809e8207017436a406183661622012cf8d1af5002e15b81b506e2128487481b50af2062c31981110016535c04984a1056e1b1c9a486b7061218bc08191fc801718cc0da82b700160cc41b8400b80be00942bc82b706a212842c0911d0c62184c30a862f0c8e10cc00580611142209436e852b0a6e33b444c4633856e317a081cd4d008618c431981028f2312143c854d983220712a6bd0bb012615e40c550ed8c6e43b2a08c66105de0bb48f68d66a69f1b149a749af87a650424c3c9af13120d144c349af86960d1c4d751a1869e0d345595151869e0d245544db38cd645426c2cdb3234229726b6c0991a0635b41348d84a9ab0074016812c9ec303047b051a1a34236cc1da8a50a9a7049408f8d4ca9a301448594db39b66) (ReplayFast.packedGroup 6 0x2b7c70d82230ba22bdc34785590a4e0c4c0928e1f83a24e0c6ff4e1b8d1e38148f84adfa36e2b7c9f086298d1e15640e893831bfe387c70d830d0c514f86111918b245b36ec9d64adf8d1e2b7c32f855924594e0e63b85ef0be62fba9abca310bde2e3a955d443146e4ab2927c65f0a5146de6dd852b236e1314173857523fa1cb40918d4ca47f462c6dd812b024635349ab8032a45b1a2428f51b78a7229965f785ef149d14e62f985ed0a7229928d7c6b50d6619027e9cb850bda2db2702c65f25e936d631585d898e318447a34bdf824600ca5eac2bf20a92e7625f8d6096af4fac5ab4b738a6e14bc4aa4b6b824a534c9ab94b095330b9c6dd812529a61edc4ebc22325e926c630f8f4293173534a58491fa6e24d1246dc10f064d22662b889f090070d34a0247b7a45a4aaa397c11102590f2e26483ca8c531ae4702452382622fd2150c1a703bf3f4c0e741318262199c29186c71646077c1508b7106922fbca39833d0c5255f43f446298c0a3e6ca3542a1826227520efcb230a461b1c09881df11b6247c5f7850705ba0d7c33a86670c521d443f788110602493c35e821105422fc2314c47b1b6a55d43068bd683bf2c8c33a85230262448c3f787ed0eb61d3c39787b706be0b747fd83491e8646dc180902f0e4e058c5f781df0a0f55dc5ef41df83be04bc24a85810cea199ca5f847b0c1a181c314858d104a12f428385650aee4e0c5ea47b78262148c591872f22461fbc3d18b7316da15c440187b71531200e1a7920e8f6f15c436384e7077650245b5472fa2461fbc4d8835f1e86187c451875b2a7e262c393824d13ad148e0988afb28da148c59187b716e22e8c5f789d50e5e06fc4a047b7a8da448c5b8833d0fd9148e96f85228e5f0b7433a8379260a3ea491991af11321dac2f085ef092a1404401875b0b061c9c3db872f18e1148e57d836927c104c609492df02622c8c5b88bef0af215641af8f4305ba46dc0978ffb0b02448c3f78b9d0cea199c5f9858f0c4220945f884bd0266148a5cec7a30d8e454c35b8615173a11ecabc8abe88f70d1c907413182522c8c57d8b71247e2e8c0b792df05ba132c7fd8f4129ce46dc23d87ef092a065493b81310eb61ed49f7523f868a2e8a23dc2dd09963fec7a094e7236e1fbc3fc84950eb61dcc39393ef20aa0a4423d4f99815615fc0c548c3826e0b741af88c31f310cf61af8f3f204a0cf47d248c38ea2230c3ad833d8b0248fc19e47599f521d642c0923f82c621fa23dc0e908f540361af82dd0cde3d04265923f0fde1fb43fc8ffb032a1d6c3a78773092a1c9c180905501d20a6246dc9d30a7a236a48fcb6d0a7a247a586c67b0f7e407c3a888110b020c0418186bd042204bc30f900c95f72bec5868afb06be2d626cccd9919a6055c702557fa336096a8dfc669237d2fde2f48bf6aafb53ac958557b8c3e093494b553b898a4d1a958c9d50ae62f5a65bccb706ea32126edc1570462376a44ec89d0eb94a4e958911897f72fec5ac834b1531177e32f85de8f9703cc059473983f63a5c15f87cb0e7254ea763c1bf2525032e0658ec69e17032c7854f1181963c42a58c0cb29614dc6065937095ef032c57b4fad81963eb2105c0cb0415400e0659002a107032c841412181960482a64c0cb299138c60658e30a823032ca08512f819644baa62c0cb29894e1e06593869a6b032c69a532d81964cb2916c0cb245935360658d4ca68f032c9a354d38196534a6f7c0cb1bdd4d160659344804b032c0125009819640228bdc0cb22f531960658c649d43032c75050538196414a88dc0cb2235322e0658c8aa05b032c8164e55819639529d7c0cb275d34ae0658d2aa7db032c9f653b381964eca450c0cb11414eae06593aaa74f032c9d344ad819612b29a4c0cb269144a60659128a11b032c84651ed819647b2015c0cb00554636065918c8f07032c3c1510581964412843c0cb210d42ee06590ba9f1b032c7c64f6f81963dba7a9c0cb1ea5035e06580d68067032c01944c98196132279dc0cb1e7512d63e784b4a8d30d340df837ca6570d3499551078ce614bc88349c1a8d227041a78aaaa8d7183ca35557995962af41d98ac0aaef15c44ea5575a8122b0aab9d1430c9a46ca83bd28f20ed218629e8860aae319d48d9556f8c1e181c564556d8c3a02ac145556b8cea40f2ab4d3bf1ffa0a22ab3c5ef0bc2294a430d28f10c12fee1a3834515552f9e1a3903c97bb2f9c5ee8bfaaacb15d4838521b98ce486ca5a43cb87961d5a379c03b04ce077404e86f304a14eb6065812527594d5e1119356aac7043c0a743bf873a0efa394c39d0e51449625f9124aac3082430d8d06aabf1b1c1f6555d8d8e53aaaadc4bf104955668b68394aaaf1c246f255559cde32ec11c8ed887070e0c35b55538c2a447210ac2dd042a0d7418055518ce240f2aa7c573207955360c28f16aa971534aa4c333200d551e2f28ef2aa8b1dcc96c554398ea378464282311bd9550619586630a493c2624283f49b373c246cd4e138156187414640cf8c1a1634067487190e2363a651c23b194531567848d988147072c0514a81868e0d244cd4a7d94fa2a0462a85f117f92a062f585e517f529f652a8a7d0bc62a02271ce1319e6138c7924be98cc2197433185db17d25152a9fc3470692262aa9ec0d506e1519e2f685f31465)) (q (ReplayFast.packedGroup 6 0x3042a73d2e7255953263d187bf09ce4bba95fc229273a4afa9a1ce390bd24d0ca5d50478b3208a482353bba7764402a5dcc290bd2298aa48c0611f0236eca08861322921a24979859507b60814a5845d78d1218b411285d6a1e70f4c2598613286601ec87940ad815a40749db532d865a043c9964f318d163cc2a41c9f3037e258a7c0cf81265e4f5aa39c2f725e151b69318288a8cf048c7a9437f8d8e0d441bf92c51e854fae33093eaa83b307c4be5159a9824f942de4e1b864608a49ce82d11c353bde1ee91591ded4fae32c932ca7c33d4c2cb88a093a7274c2f9897aa70716645ef4f5f9eae3d7caaf53779e2e36ec45191112992201a996c327265a0c928d2c877273a469470d5357854e4ffa997c5f30bce29ca996d53710ed3e0603086131b761a2442092f30b2a014c7c08d3d0bb6088c28a4f818d1e018405e884125e64cb40298f80a65b018442092f300a616543448dbb079a176c111937300654c56234913ea5eb053c1924b7396e630e2965c34b069a26524eec56f13b949be55a834716c52d9655b834716c9493e6dd86170f061922521cbcb0bd2290a922c031003e083a91fc5e10bde183452f4c038ae6300a030c06122974cbc8a58a70a45f21fc24e91f0a45b15bc61351fd982e17a452e51f3a546297a8a5c5e9188d05a60e4857902d247ca816c4cd22953f4e71c85e90bc251f44794fbd83920e525fbd2452ace49145fb8a509c371b1c7de86409457386c515406180c240b41b2832d100e3f4a8f8c4c70aea4456a1f81110ad140b603091151fa636ec451902d065a3c5a8dbc6c70c3e18ac3168f431f1a035c1a892caa35f558c193511580c244447e9508d85ae19227e9cdbb1afe504ca6193611a9a4bd27b9c6c71b763e34a0f80d69dfb3e341cb4e8b8ade296a5c2c0bf26292a661b28363028929a64d886428a7318542bd83d10a7101860308a6905ce1a244c34a6980c236ec3144987898e1992314c59d0c5121be53585ef1871174633386bd1022205c3df877306ee45722adc97f0bde27c229cc43300f612021ecc3d9008610e228ac4c920a50db61a69444828b12c425c80d680f301e453185ef184d01e6937852f10dd018629c868900f2160403084b10c5636d424e8643257217542cd855b0a56030c9e684b108fa3dcc7b184330762423c8c78a6880c301e42c086890d1e051440480610cc214542ea40618d1e05142a98061044614e43448dbb130e1a3c0a2855310120184111822500f2160429c86891b7612cc25c80d7035e2b7c28a85d50ba235341b682d88ba346bc83885d4828b0b9c8fe8539028a01842ad852b0ba2190c03c82250b022e1405f8ff308fa3d8c2198a99076229a25c2c5d10c86156c29585811b76524421983b100a2353408f8a698dba547489187ef0f46139c53489c5222a2e120a2c53900c2089403c8dbb0972161c06b406180f2051487482e70d12018419541458a7236ec2ec92f51d1618b42c380d70972051462f941c836f191c21941459b76052428b924b1a9901e629c86890d1e01e42a98145096218ac6da855b0ba9051634780790aa614e43448dbb036e0b9c0a28223130f156c92594b088fb00741b641458d1e01e40a285390aa606dc17392f50c5a197c2cd8437085e492c03d8efd1ec6185407c86490d6611f4a509363246250720a2c68905ce06dc03c8dbb0bae190c32f859b028a50741549231236d05162ce95631fe605141b68d4c8ab7174421b924b1efa190a0dbc2e70a7212e4259868f00f2154c3448dbb130e42341118adf036e19948f88fd2836f14e425984b9211a261c6dd822501ae48b4318863504460b9c344830d062652c4332801f24a6156c0db85670af207422adc55b0d6d47c600f91f0a45b1a242ea51f1874e545a846c98725e93f4e9d69482930f36ec03c8539096612e42cd92530b3a197c3478553130e08942e88adf1a9a0db416c91af0ac52b7e00d908f2a2d261e03c85390966166c92982e70d1e20242ec861f130e52eca0e49878cbe4d8c2b54749a342261a1b6c207063701249fe40798a721a246dd807901aa034c2588d810c5636d41b686430b3a166c9278749279901e629c8adf0d1201e42e8831a974b01ec2194b5786962a8218dc31b23f901e6344831b044608948b48dbb23164934019865f249e4ddc18980d7097201e421985f721b50c6e331831b0a512b7e29c91691b76176497a862d0cbe35349bb80d7097201e402884328e930c4c996402b803e00aa29cc53915be4b545ab85810a2a1d225abcadf0d1e155c29c84c710fe44642ba92bd0e5a42323a4c5d904461a246dd85d50c53166c5ef453995be0b9c314862b0a72187c5d287490b023d0c1a88b570ba612f489187ef0f460d5c7e991f12a3a13828f8c6290c3e2b7c29c8f4305ce18ac3a4858106a22d5c11185d309a648b25abc2e70d124fac5ab832b26c646dea50856a8c532b7c31485810a722e94a8593568c532b7c29c85d90c521a246dd8e1fa9a617525efc12b17bd2fae2c48be1835e15a2526c9730bde26e2525c5f30bda29c229cc539149617bc5f5852f17c1292e526852f14952b7e56f861f236e2e947a1835728ce2dc270dc5ed14652b7e91f8ade95ef0d344c34adfa36e2b7c2c08515236e17641118689245e462c3478dbb0ab2473418993ad1c3d2b7e8db8dbb05ce) (ReplayFast.packedGroup 6 0x4ab47a7861f0a5601e42c0929884cb538c9448bcc827309947a381df0ba225c433a80610cce1d244cf8a4d06d246cc3df8eb105ba14ac3a8881106022c3409c823712f9174603081df04ca3d1c15c8749133e29349f3836928c23a8c4e7824d1311099613285d103be1d245e9806106d204c477292ab1d46286c9618ad10966455c321852b136127fe12689fe8ba3077c03083690e920ae43378ee514ca187c2e84a6583be4f9c7518a1b0e923fcc9e682b904ca04c476d8a652586181456884b30af60f44240901d20f2327c17c4a658cce40349258f550c1e17d45cc4a1b94ca284a132ca1b03be1d245e98264a5c7199c3378ee523712f4e9e58bd305f10996772806106d24aac5958eb11d460b74971826514c14b8e3378667236614ac5868078a55740349258eb1057e28c2532ca65049a2df2772c0611dca2c22925ca290bde2d8a50dd3e703be01841b481d124962cac1af8ea31bee31dc2f792431435492e0ef87491fe6018488382e905d640fc0a68c9f18de187c9255107a20e0be2925c06125563d0c772c5ef2815077e0ef8ee503be25c47a3924b149a4b0e33392a9867a1fa2925c1df12e23d1c77286752366237c29e89e29e8f4aa49614ee5949a53a41a385ef132925c603089710bde26aa0efd24b03bd298650485ef15c9077e0ef8ee52aba3d1c59541df94c21b1c1c98399034e01840ef4a619dca5574595806114c24b8c7a3cad1024619d48d9812b05e6199c3f4833d1b7654ec60ccb8b0a6e2492530c2b903ea2b4433387e90fc61d0c530833d201929863338f4704da2de41268a610bde3062971cbe905f13b96772924b869e0d248065107a9865202806c9fd0bde2a8a772cb2b0d8e04c47728ad109663c8ca2c82d70c3e30747c8cf4300c20d7c51b85ef1ee13b9659586751dc93d7e9ae865f26023cea772c061236614ac03c868729ba535479d44398aa610e2637c52b00f21a1c77d85da983b14ac9ad4b2b80c252f2509c061142617bc5824a1980c2286459849a5983a2cac2b989a4983b15c42b789a292f725ec2b8953497f31a1c90f4beda2ae226644c8c2697cb455c5d7cf5f14c52ad655a8ba18bde27fa5bec061152217bc4fd4b1fa4962fa4217847507d52bce0309331167529960308b530bde2892098ca6502624f5a569c57313e529fe308860915e5288660e8a2116652996098932e94432b4c5d7910716f9283653f8a23141a28d48838a448bdb51b41434131826228842f68a64958355bc562860b17f12afe1e78a4b85d22f7a206c40d199d17b62f68fed1495015602a8c6f19b210546714a6da772330c2088ee494b33b9c2088cc4945703d49314457940e25f422b8a588bdb17b40988a218c2634f49798dbb28cd286e55a8bcd049a2d8a4e9cab5179a472c5b149c1869e2ad22f6c9c10bda17cc51084cb1f2228aa4e0c53f0bda25824d0c6191f3504c60988fed02621a3c03089a1224e4b5a4d0c131134229b434780bd0b7e274c33786950ff21dcc50d89c10be62f9250dc061143617cc5d08b1f157e28be15f9326943728fc50d900d145d29b609880610d1e449c96b806102622684893884107621a3c05e8a6d0d5a27042f98be5283929b60308131224e19bc42083b10d1e02f453686950be61fbc28395810f4620a4560860b17d9449e9799113840a21046dd85950d0e2fa433284d122f529b63478131017a3d7c42083b12b0619bc8938a6c9ebf15c44bf4a6daae620a4503860b14d92f961a7834d13fd2dbe58486bc96db3f3c2ec49a18262184c03086670d8e3d7c5b789a1163e2afc5f28b6d05ba0d7c889919c96df3fb409849a1a5c60184098861325e61b1c102941f1ebe21041d8868f017a560c35b856d0bb2187c4d08c1f16de3d0a4d0cb271512182c4d055858ae226a27afd5830d8e04c497988410d1e184c0308f5f040a507c363854f0d6e561423487deab0b1b1c2ec87df0c5618b431c8f7727be2292a0fcfcf283e089aac1cdbb02621a1c979884100a61654030820517d252c2a74c349068e25ba098c0610d1e53a4098557d868a0d2c55154e98be655f45384a2b941629ec8e58a2aa20f093479c49a18cce2c7c5448b21134215c488394e8ab03141c8d9557d80c21a3c2f68130964b1a3c0984a2180c228842f98b24a90f043ca435579879a5122a08d1a9282155de9b9812caaeb0afca3042f185e22b3c3048ab8a867184c1e994329f030f3c7c05567899213e2aafd3710ac54f1e608856f1851295e9368581278d25ee52b857312f554d62b78978a717186c9c554918b2e4e0a841c61b2105411e32c86610cbe536c087814f01a206c4823541184520a9c14353bb8aa610da996d53514c53e062ca83e10a292a66a86864280c301843098f8115320dbc2cc90f39b7634f45ef4b7fa9062f1254cc0611f02184c6dd8b7f041a081470d802f275a0184a488f8116fe08243478a99268643cca9f91a58e92539a70dcdbb26592dfe6dd80610c263e042de83db275e43cc5bf94911c364ff492d93ba9c371a3c0308f8129222a643378dbb0c2616f41ed93af21e64d0ca9f874925ce46ca54cc6131b765084a09832d1afe08148d28e1b0aa62a64996d1ed223616d254ccdbb021e4d6c54c83209c3735fc102832d282650846dd94110c261a2c9968e1b1ec647b454c8432aa7f52ec745856f0bd2))) (q (q (ReplayFast.packedGroup 6 0x3b942ad82b91e86187c2ec864303d21a522e8c1e9044e0804143455b8ab617441a4834d24951a5614382890966498a2e8cee500f2018433786950ff21dcc55a837722ba1742599c02500c21a3c5998fed2ac2270419a4b339666452a4e0cdbb1382228a599c02502620184347868717d22ccc19a82f929aa081c79d812d29ba043c29585290b023b9436e4b338c2e0b4c45191110c5a12cc23e80af2ad12cae0308ee527112c3625c908c954b2d941a58345154902b605691b295f355f493749e5961a279255acb532a363a7ca214a1980c246cc32686750ce22cf450c929516a1009655a80250c2604c46dd8125275e081470d802f27652bce48a853d167129fe33082e905d629168f68d66948726bc6b68597276517865218a330bc228d2521c5ef0bd22e5a512d22d181d2886972843494373e341c949e5980627924f3d46513cd2706317888901a22caa4ddd2cb1382272a4d8c615096615ec5e94997948617842f78a448a43184c1b78d3d2705009655a8131004a127e1b785990c2643ca23bc477132e0d245524477869e0d1c4dd437f95ca182c62440ad94fe2882012c37f0e9201840128131015a3f4c23b852124ca4b9c7a79521178911de030837f004a4e343a4866f0262199c259926525ce1efc3b588110d7a11dc2f48bc525b22b9a23bca730c4229d2056c37f0e92009409880ad093e1484932802500c24ab417889b108ee17a453f8b328a4350cc02589ae893f0dfc09884b324ca469223bc667141a2c24512919f13f502b61bf874900c219bc0568af3143502b61bf8749026212cc9328ad12559012e02580ac88af51f44b0437f86fe00949a1437f8d8e0094098868f156a184ca10837f0c7e418c06984a1093e4d6c2a9915f28990dfe09884b1094611dc55a8613004a2be4a1092650cce36ec1bf8b2b28e60ec497284270a4252ec60f8c3b0bd2115a290c4cd0b0e15ac87c852096571b1c0e78efc95f3508430986c71b76341c10682051c3600bc088811515f218fc83184a1093e15aa57cc6c70962494c2b58f59269206d41ca4ab5804a452a526c02f003e04b2509c1ad22bd11de01286c7026218542598f230c7e418c16b861f093e11dc2b68a13135e0f4c80e847894273d0c5098ab51655284e509835f149a0d3c8064ab59f224ab2532c68f00c20cd209cc34716c1009609c812900492986343854713131314a6e4025804a4bcc0988841079204e49008dbb24823d4a012c025027201846dd8ab500f1244630a8eda8767262448843718ade2c3a110cb2f0ade2ce2012c3b30262009477283710966448c3f787f90eb61dcc1108a6125b21b367458a6286e30ecc0128ee50d5a3d0c89187ef0ff21d6c3b986cd044301849258a61162a472c5e34025827204c4030868f1b760dc457c8553004a12c49ad402580c204e453283b315f236ec1b881690ada035c2c4862d0bb2088415980251e7643c42b24af9827201846dd8ab58d0e13345f494d30cc929961d9856d2aa5274e1a388fa9207198c9b447b385f204949d543b387663d1c03087b325ce274c8938bb3265a240c1a58a6493a72ad42e847b387663d1c09c81311b761ecc5688b2b0cea1a548d987ef1ef61d6c92589d3068e2e8256fc1b50362149a1d9c139026236ec1d987b390824bcc1e493b2876704e47a3813100c21a3c6dd837115be0ecc3d9855326b51ece030813102721a1c3d982f715f12db65b6864295f301845f48dbb15f2534c8db924c95f31a1c6dd94d3024a40e43db85db28ea10ca56fc0610a5601e457c868729863d7a1d9ca6116fa2b7c50986750d2a1fbc3d18f47068e2de45c58b8307662e3a5bec13900c204c42588dbb06e21a1c3d98b7d183a18c470f4c1d8d8e3dcc1bf81c9072d2df631c92870ba9284e5be834714252b7e6dd806102720dc47a38ad10262199c3df87ef15be2cac60e957086e3030405f80c303960dc40124adf80c212e459586750d2a14ac03c8687202e2b7c7af501780c212e457cc68715be4d7432f8f3b0bb60074a3a9516950b2be41a5834515092be657c8347150d286e8d98a1b04c93d3e33387e91e7e19bc9c6946125021af27a3cf47026248047a78ab59ef6492c1a38ab49ef70d2c1a2900c9e9f3d1c09892010ba22984305860f18913d1e30a81391db71b1c7a84be5935215cc5974b53ab0a2ce209cc1390ada04c45a9931b1db618542598bd387a2405c2404b53827204c45a9920124c92d4e09c868f17a625ec2f78b5297a704e45e9813109662f942958af297db187c7728f4295e71ab4a8d89b115e52f960988be50bde2fb2579c0612b0a2bca5e9c13102722f4c98d955d1db74a842f78ea3a546296a5e9c13917632a4c9324b53961a3dec2b989e4961b15c42b789da95271b1c7ce47b39b762fa417c94c3009e422c6a685da82731ecc3a481390f660184893813124024c6c03094e7265a240c5d992e714cb4e34aba47b3827204c498d920125e621041ed83c90f66111c30994211ee6018410286c7283e2fe42ec82050c2603440988e1b0d1e045408886c7284236ec2a9935b0ad618e484393c8943726c44be92ac92e325c455749b189961fe43b98f4125024c9a4c4c93b11f6472c48e497d92fa2a443038a9292fb182c3078b5292e32d748e58bba83bf2d6c8e58bb08273077c030868f066a04e22e8cee525c6) (ReplayFast.packedGroup 6 0x47dc1d8868f089215fc30a847f12e21ecc7c48523078a077a51fc0790d1e0cd433a81290b1e181c34887ef0f861f5c7db91f703ea0ec49a9860105b60ba49fe807b030628f449a83690cea1a443f6874f147e2db483b835f16b528fe18083031bb632ea51eca3f20ee28f2846c24d0c424a5a844c601161d077e0ef8615096651dc21d85fb1fce18845e75079868a0d2c54d424f955a0d1c5ad410d89961fb43a787ef0eb619d433382dd27623ce41278825060a0434a1849038cba240a493c9070ffe249a80bd46f080a33227e0d1d10c363f02806c60b0c122a2a7ecca91251e2a2a7e9c1f5076218027e0c125275d3e468e8820b823e082a7bdc34d069626127b9c1bf12953d7e898945b29213d3e4068aa69b7334f40bd4db5824604ac6da4bf793e2490c5e14a7d97ee29f2076c0ed1b713d1e06d8fc09c4f03ac713479181c61e427a1cee522512bde1b98af69e7715dca204efd81fe526277bc02f24813b962cb9578998f199c6634edb80ae3f62650c6831941144633f85108f6b066c3da413581c204d2153c2a729f13a7e074948c9d17065486a4d8d8aee3632037c0e500dd389e242935e9c3f15bc9334db5a3a24e1a6c0d3b30f651806ab6860121ed34f6a87860713e2490c8ae4c9f9dc63bac1ff8ef495b32b645469359120126d64da83492a5d26d64da8347131d314e629834f068e26f2637c3491309314e55383491331271e1a5834511f1247648e8aaf068e2d7248ec34b068a2a7246ac91d069a0d1446a49919322271c29b8c1d91ae0d3c47d4ab1a34227224e3cab1069e271a59ec3451725247646b834912392c064e4834916c12a5e58086910fda1d3c3f78a850e921ab42c7812918a62a5c1a38b5d183a2d7a54bc667167a2ac4aad8a9698a71d2458081290d221fb43a787ef150a1ab41a58345167a2a7c60ec4bf26512ae660e8ab9068e2d9a60ec34b068a2a9a499c53f126526461a5834d11a614dc4c84c078c3216da601cc0313860d3c5564c0386960d344c6492392462ae41a789ce92470d2c1a689988a5f2e0c297853d12452c06339867525a60d145804bd397a62d9c1a489ce97db196c2ef4bd3869a0d144de4bd1837e3f325d9cf0d19ae10147824ba1a3e2111c069915f245d2df64048ef887d711d402883ea926714cc49941df83be2ab25b6ce2726fd2d962ab8ef8804302ec06281d50041136e333858f230a136c3694b63aad62d225a9cbc7187a54045c94b3d955e2a7456c950112012cae1268b82963f0d7ca784a1980f20ec41e88a1917ca4a8433a918514f727d42b98c1294cb01e485f4a198cce1e7c81e87c50c9619cc33a85a716852626343898893fb10d4854842e93cf53a44b9834f13f927768449434932b26544dc834f154526561a383491329265e4cb89b9069a2d8a4e0c907068e249a4cbc3450692272a269c24b242d0f162cd83c509a650320b4c0bf02d125365fc92f925f923862c0922090df18847a042c1841a0b0237ec6191ded18ae614857113e517a64f3946513b917862f089e90ade277a2f0c5710ae6301a2eac9810ae629722e8cb310ae626aa1eacb430a6e245a098c8e10ae6253203cc079025200941ea8b65026200941ea84b9096227041ea8b530049156e1eb92f087ab01e409480610262009403c83d50ba218b4888855b0402089c30b93090baa3b941b485e12002074465d8df71cde08e463b45e180c200941ea9111163d175603c802502620f54888855b040201842e8862d044e185c984868f066a074477283691d6239bc6fb823718ed174688880610d1e190c16785d116da4d4a1eac0790252009409884b90966185c03083d50c7211f405794ab0bb11746331865d241a327a1eac4b90966185c2f681e908fa02bc146820105132f442ec407980f204c41448025096636b41ea83c5222201843478dbb27564d4c099c201275901e601280790ba2444459e89970bc20d14099953f1fa628622e8c079004a04c425885d111461bf497482092295174603c953f004a2cf47e989970bc20d1450c8133a47e47f43048a7b0bd2314a03cc025026201843478079096218ac8888b6d28aa4d4a03cc289004a3fb403c91110ab608040308dbb026640fc595889b275904ce0128079222204c47f68ee50c86187c4378f4280f300947f682890c2e04c40308dbb097201e416988a326ee3dcc31681c90ba235f484e8c6f183901e601282890262156c100820700f212e46dd80d70c5a4eb48c58dbb0b1246246a681330ba901e60128fed0ab60804772806106d2299403080d1044e14ac03c8c6f0d0e06cc79d851e94cb0184012820101a2089c144868f1b7629949d68ed51136154a58fc68f0669156e030868f17d24d4a144c0250c2e04c42ad84b905aa190c58f80a7051a53dc1444b1f8262156c25c802505aa030c06086430c5e444459e8bed10df14ac03080790d0e2c7a2adc025026221bc2ad84b116cb44445a9cb3d2295156e098802510de12c48888b3d00c203546da82270b3a36042ad4b3d80c21a3c5994ab5a4be3122437c02502620184347886f156a2cce19a956090df2ccc4378b2b80c21a3c19a80790aa62caa437cb33004a01e4451861f00c23d0c4378f710bde23c45189277143d2ad66dd820b0036080c30b82d31146444425980af0d2b3adc144455b80f2018401286170262)) (q (ReplayFast.packedGroup 6 0x14ac57092d51322182c50c915483bb005429f8537021a19d403c86670d261fbc5d18bbf216e04a45d58ab1288a2722086c68f03ba043419a8304821b0af408681dd002a01e446f84570c0e24d41a6956b0ae2254a15ec68f057a08248e88db5079e0f849d59352857b04340ee8675002a14ac03c8935042a131446f834d057a5454ab542bd8ada4adc4b04253a88a252a10ac52b269a077e8c283b122a9043600a853d03ba04345da853d13c60d340df807906b6445a086c0150a7e14dc0ee867500f2199c08681bd0d261fbc0ef82091ebe08545eb836d13a9077e33a86930ff21dcc0ef8bd113a9077e33a81df171642dc92f956b0ada4a8495a8eb2821b005429f853703ba19d403c8bbf021a2e8a10ac3d71b69043685b92a5175618240864213929214cc49f420b91ba14cc46c41dd83ba19d403c86930fde1f5c34780150a5604a4404820b08ae181c2c791851e960ec40fa860112960eec4a9420b8412240c9a941dd83ba01e400a81bd002a14f40948b8283bb005403c81dd02524e1441189310cea3ee43f787d70426082c49b42138c0e163c8c28f4b07760ec40fa8601125d077634780150a5604a449e93850a7a222c0ee820b176d077633a80790d261fbc333858f16ba4dfc412836b119e12f44708bb8837b19d434987ed0e9e0d1416e83530606056488b4015802a2d3400a80790cea1a443fc8773037a24ec47a81dd12164b641a9892883bb00540de893b11ea0774494950f21f9077612f80790cea1a443fc87730fda1d3c3f7875b02de24a41a282dd06a64ec487e885d1e7208541bb880b0426094c161873a837b0dc400a81dd00f219d434887f90ee61fb43a78f3f14ea23144608eef1e824c9c91e8495057a0b0c0de932509f62d4a1e6c60d18250dc600a8b3d03bb2f1c00ac015122a01e41e686970ff21dcc00a81dd143e0dc415f92d928d2267a1b8c079002a0dc40ee83cd1ef626149fb920883bb0dc400a868f066a287c34781dd0c1625f43048a8b099602f20eec0790d1e07740948a8523a602f4265822083bb01e409481dd0f922d220eec0790d2e1fbc3e1885115222a342c7925923ee3f647c481f50762185459281dd0f651f2630588ba86e301e41e68371002a1a3c19a81d11c0206fc4d443cd802a2c521b8c68f166601e41b8801502520f343038b48879b2d2434b87ef0fae1f0c2c7925923ee07d41d886010442474c1a28aff251e2bf21b8c0150d1e0cd403c88690d2e1f243f78b170f4604a48a28d8116220ec41e6837109cd1f262c786070d2e49643f781f50f861f5c09491f716220ec43e490888f0706fc87d44c38b2a518a16ac137140d02b62ac935c802b0b543478335002a02b41828079098619d4348834d0ff21dcc3c1886f145e2412437c6750d221fe43b98bd08f0719d434887f90ee631dc7e644c3815a0b543478335002a0c1403c86750d221fe43b9886f00f219d434887f90ee631dc87d896e85ab01e43478335002a02b4261830505a90e8610b91e285ab1a3c19a82d5074224d433a869114821fd439b8ab30c160d3c5d1806d0f064a948e947839ebe0f740fa8841048a085c5e243a18d1e1d241d083dd1082267c7e344c38d1e0cd400a80ad060a01e4261868f066a19d434887f90ee61fbc0e88e0118ee1e0c43781bf120a254c305880290df0ef44c9478398ee1a3c19a855b26363a3c7ed9482898700543478335015a0c1403c81d11c0231dc26189c90cea1a443f78ab115662ed430594048987156c98d89b1041a3a3c05a8fdb1a7e273455b4305a3a208248a282f9157e0c121d0d2a5138618248e940ad802a1a3c05e868f066a00542658129166619d418d93cb040a01e477c8ea70aa625347478e7d0742130c7ed80ac89973b944578d80815b2a949e380ac898721bc50643a1979e085c4ff8a288637184c34783351a0d0c16a6a831b21710b562ac8ef8821336b4695918e802b0054347833500f20da4a058ed8802b19d403c8607002a042416a8f490e9255ac18283a128850c1630382d500f20054084868f0cea3d240fa87492ad600841d083051e76292c9a943a189961fe43b987ed0e9e19d41a990fd10ba0ddc1178c76860b50ec51681fb15350b56084867500f21a443f787c31f6e2acc0fd8a4083bf0d344db4109802a19d4347833500f21a443f787c31f6e07d417c82e905d64ff404880490066042479d80ae821b2c0481e41098c2e030416a9507050d005634780790cea077c7a481f526a6197433187832afe4acc26587ef0cce163c16d87e507420bac19a83b102521f0c00a84fb021215fc30a847f0f6604347c4852303bb12cc9cc410d89961fbc3eb910b00f219d49598f49007e163c0868b82821319d495984cb0fde199c2c787e507421fb4303810920ee136c83c956a8213132c3f787d7221619d49598f49007e163c303891d2ad6043436681fb1539005603c86752566132c3f786670b1e1f941d087ed0e9e0c143eb910b0eb63d2401f86070d1e0cd42a98151152e363c752956b0212077426d801515b2130c3ff813712411e0e34780790cea3d240fa93530cc20cd495983b10252132c3f787d70c2e42f43d98ef90aa64c2c21d84451fce40b41258783050d077e33a868f066a01e43488a3f0fde1f0c3ad87d71f6e04a40ef8a3d03f62abc83b8aac83bf01e47db81f50252) (q (ReplayFast.packedGroup 6 0x13dc89f48a5804a22942ab9154914b3da49bb802523b2196427a8d67248a38bc5d0488b9ef23dda3f9d52925aa222a3c1ce7902b635e2276c7f30f050fb6a4988b301b634ea1c4cd6b1aee099c67f4385870a170c2e28eec870b39cc2e08e7e84a71b1ca6080831afe030405f82d701ee22920efce73081639da012d1fb004a077c36382530712184c1f683850b790e2636381df1afe535447d8025044e094c64492d70aaa148c47481df11f635fc29186c707120f8c30a922a8713077c47d855525ae339216ac9fb05aa2392129c1df004a0e2412986131a0d089e4578226804b1b1c0ef8d7f29aa227c47d92d70aaa37ac12d80250a4623f412984ed11d3192430a83e31b0a23fa276c1df29aa37ac01288e907c613b4aa948e983be23ec2aa92d71afe53546f5802509d1094e0ef88fb1afe23a2012c1df11f6155496b8d7f0d8e184c2de93cf227e165c2b693c3252211a43ef825317ea0094480ce1d19ee055c6d848e9a5ae155429188e90fbd23fe78f8f1b08463372474c63b11d2339247ec8390be200945cd8c5715e225b4126806d195923ee199944b23b1227e81f917d072d08d647d889f192608d471f48fb9cd6328c71648d980a255da437c051149a0fa2276c469226511be02883e883bf530417b81de88b70cb42914385a27e414423493de83bf11bc2a8954903be0e1430988d8870b077c437845b08de1544aa492d70d8e19241c288d9041a13b419088710fbe2ca40128ef891b3441c173845e83bf11bc2a8954925ae077c3098615220e0f8c46c41df88b603fc437846f0aa2552496b86c70d6e414406881a727be44341c9846911f60834a2484ed1a6621c46728a1703be2c9a47dd2d7220e236617384e888df116c36382d322220804103915308de22bc12e91ce8fff1974883445f8fbe148a129c947004a251446c88fd128e0d3c129445b8d8e0bdc02793c910de3c5c17a812d022a0e547bf8551260e143c47d8fd108be116c3ef88eb1286251c7ed891288b70b5c346845a88bf1b1c17b839505ea013c09681151e2e441c47d913f108244cc22f87fe91f73c5c88386c7227e4bac8238d670aee44ca274cce50a45116e80392d70c76116c6728a4f03be2fca22dc46921bd077e31d863908b6395c8f0823903bd116e22d84e891d311a41f148e7809e07943328fad0b2e083a470c0dd1fe9237622d925291af4cf41f448c19f9e3f441c948bba97e0d3c47c48af818203440e747ff942636ec3ff94c50ad521be94882e70f91138e173868906460d941738689235d015602a84e290673b7c41940a5865a0292411ca6d10dd049e09388231c42330a445c9670a6a30fa437ccc91dea102c7754869826e29ba3c1c7831dc121464b38825826e2d3a411cce707fe32f2405c0d520411ffe0da953d21d11f2617c804f03ad1e0e66284051dcd1cee09b8d788dfb0eec1a945f9a2364e9c8ff45a7931e15cc566456996f615cc4dc4533898e04341d285688a5f3cec9d344dda2f2353482944cb9c2655b415292d087ab2eac1dd8bb4876724d429e8bb486e330ac2b889f486db30ac2b78c1286a71f0c3d185a70ca213921a1c09501220a2a182c36b0bea1c9a15ec58f230a3f4c7db42538c16474a098c131068a2d5a10ac57528b9084e3048a9a83bf330466585f9195507762b78ace837b039c03841399dca3d4c7a1413182722aca086c4c7244a21fa00ac10d169a04344b28015021a04c433a80790d261fe43b9950f1f9a27d2098c10d178d005600a853d021a04a4615410d821a2454086801515e606f400a810d0a5601e40988b1503ba0d0c4d48be5165e0d3430481de83bb14dc5a04131837a005429f8537021a14ac03c8b1503ba2d244d481310c0e0d342b681dfa07a19c44c48b4a83bb14fc29b852b134e2c840ee857322ae2cb20eec34d07aa181c85f41bd802a04340948af282632d245a08b230c0e29847599355169504360de810d0cea01e40ee86930fde1fb43fc875b1e7e1dcc0ef813104261ffc48792d911cd084e911861f0c424bf44844131802a04340de81dd0cea01e434987ef0eb61f0c09882130696182cab584dd0609084e03c8907138e2f02098c10d026206f40ee867500f21a4c3f7875b12021ffc49041df83ba19d403c86930fde1d6c098810d002a1a3c48687ff0a5d07760de810d00f23ee43f7875b076506f603c81dd002a04c429e81bd1705077600a853d0262043433a80790d261fbc3ad89708263043433a80150a5601e433381dd026204a415e82150d261fbc0ef834304a6237a105c60b0c1223fa0efc67500f21a4c3f782150a56199c0ef820b288a1bf410941df8a56077a15ec129026207740868675002a01e447d88d7183a182c29582bd0686553c49742bd8a5624cc49681df87ae4552098c1dd021a19d400a852b00f20af434987ef0f861d6c0ef84c5025204c43ab83b1060b47dc4934131842a19d403c8ad1026255aa10ac34d0696234a0efc01500f219d410a413183be04c215ec1dd021a23ec49b934111d10776086801500f214dc29f82bd03ba06f403c852b17160d0c9738b7107ae51748ef856d15ee55aa15ec015025219d403c81dd0d261fe43b9853f0a6e043415e830515861e0c4ea430580f242dc568830513764a845b143058cea1a4c3f7918507623acc2b694b32ad60d344c942bd802a) (ReplayFast.packedGroup 6 0x239a489cbb3122633342088efe922710742018cce921304acab3431d8aaa0c7247fc55925be3c4a129cc7b04a637e2133cea91c92099c6a048fd868e0d2c5b448f7a78e18841b648e795520d1455d45c3986e188461a45c18b86170474148dd9a8e3c3c2298f0491af0a2c0c486b6849f41e4127489f8cf61af4a7f88128e632c4c1af873116bd222e1a6899a907f51ac5ec8611158920cea1c82868f671ecc61983b50772306a3d9c3b7077230223b4c60f184d1d2ea2888628c532e343b48ae2898719a4335895488bf15942b586b511ba495ca50445b869e0d2c4e84399837e2f221c5c1591b150e062d290fe863b4b5c76a4253880a37ea0d6c6610cc62afc18741878cd2491a08dcb99068e2bba056c83f0ac901be6648e0102ae364a012c253015a046c0128fcb01790096037811b015a06b46bf9413030e00920d6c6c72a9a454a012c6c7023602b408f80250d160b9ca098d7f00de06b48d6908b11ce0abe2898326835b02b4012868b28260b9c08d806f0252047c6bf92df0ab2422c4738e051115061e014820e815b046c03780ad0d8e454c1698f17100e061c8e781c9055d04ce09987b2815b046c0378025015a06b405e40ad823601bc01280ad063a049446b81ad0ab21d2a18ec129023502b608d806f004a04a417c811f0cc619748ec80ac85432a048a889be82372a4c08d806f004a06b634191d882371b1c037802502360b4c16b81ad1afe504c173868b054215643e48efb2aed0a8634582e7098a048c0f288e7041e032430984c30976418a0d6c11b05ae1b1c03781ad01a6475c0d680d322da046a0d6c11b1b7606b4037802505420b4c16882d701ae436436383950ab2463429342a1804a0b446dd82d701ae156456f41ad82361b1c03781ad01a63de4aac41ad823601bc16982d105ae36ec06b90d9004a0a8436381ad072a463429388fd09e644fc22d41ad82360b4416b8dbb01ae06b40da887e8543046c16b93df039e046c9ef86c700de556208dc6c700de0e4c1cc81a7004a073c05d811b0ab213141508d7f28260b9c34591ff03ca048c27986292236167c8a9924482371b1c03783930732069c0e780bb004a0a846bf941305ce1a2c878838103ae0c74ab2811a87031a2c19381e11e150a86363806f07260a841cc406f80de24440378381066602f21c0c06f09d201bc419833303ef04a42ac406f80de0ccc196802503ee0e0422f88ff07163e1c30c8559113d0e2e037838b03ee23dc1c048ff88c235ba47bd4eb10dd117e23594fa870307dc037838b13420e0222dc0550a450e0641981f700de0e2c199838083ef07dc22f845b00de0ccc47b85b3202213c42ac48f788be07dc22d806f071623da47ec4f5226523de9e7913f0b2e13c49e1445f85ee4bc422dc1f708b613d41f1445b88be0154199845a88bf01bc0fb83330c7613cc2ac41f785ee117c19680250c2607da44fc2f703ef07dc2db445f80de0ccc196883307c613dc31d845e913707ec565483386660cb43a5c2fd0a451a864ed89df131a27849a089a28b731984474406f85ee01ba20cc05311ad0e06a75855885fb339476f84191065095e359874a83ef197c32c94dc80df1b1c03740a5805e0fa2037cf9d014a0ccc196802505e61b1c03788af1ef23ddc0fb85590256048c17e84c504ad0bf6a9d822c84af4e8c343889b1a9a37ba0fbc6c700de4ef41969099115e0e0419981f725be53548998227046a0bf49c582571a2e282217ec2351b0a3c0c6d08e8905fa287a0fbc6c700de3de47bb88af03ed0c3e27c86b50b7507de0958123004a0bcc052953b274501be196839700de3f54a63406f866601bc2ac812b02460094262906d072e0bcc0529347113e23f453e8397277e32245048fdf1a5d01be1cb830f06660cb401283730d424b7ca6a9133044e08d42dc8049016a097c0378d851df607da037cda119ba3a24761806f1c1916e619992df046a44cc187802506e623dc6c28efb0b7123de6d08cdd1d123b0c7068d4b00df394c149815700dd23a630985ba8d4304ac35080b524b64442350c12b024600942628397061e0bcc0528333065a4d1c3508efb279d227e15993fe8d4329f41cb84c5061e4efc2ba84f90706428c30282270a4e322447f87df274a030412b8d2f141100968fd802485ab16548234025804a138caa482d489d304a41f142d5804a13a40948025017a0b543638f9507c513a616a80250afa15fc05e83e285ab0b5401284e38252154216ac02505aa552409492d726ee13a405e8ce50a46552496b936109c6222a274c0252a9204a496b80bd1afe13a216ac32d004a552405e812925ae13a2012d1fb004a0bdc3504025804a1a84196812302a223dc36383330aae1fcca7588e9121244fc35b915323d2089c22f86310c76176453e82d4844f089c44f4909804a13dc47bc6a10666155c8aa802491d31b1ca7588e9214521a647b8869144d241e30985990b7523fe5248a0114aa25dc2b98717869e42fa003cf130e2e001a16acd551d96398467b8db104d251ec16a48fd825638c2350d1fb0d4122963f98ef8911729f477c41df83be326a350c025114a35fc17c8dbb0d8e53ac47e84f5157e13dc35085230fbe18ec445839891fb229417c80251afe198433188fd0d4213e43f986b50b7613a247ec8fb0aad229601286c729d64ddc452933f11d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d24333866f0d221fbc33994c8846b4bc411a81ad05821a3c89983df025a04542ac8f30846b06b46bf868f058244cc1ef94d50e5e04b412d81150aee15940568b8501a208a411a42c1858204ac09188e9238e446a160c3cf1ebe2e82159c123223506b66dd868f016a00544d78024816b02d40d68079002a19bc16d8fb90fda1d3c15982e912e60bac160835f06d60b7434388cf133a0c0430f8581025e08442ef852885d73ee43f787c305d626d41818a9b251e14f447c4303869e33e41dd89b285d73ee43f787c3004a298423b8e9715410ba63378ad1207a263c5f2866f207a15b47dc87ef0eb60d7c81788cf02c616048b042b39f721fb4337899505662b4481e42db93ce0b6c03c820a85b70094354856d12f6175475983b114c222d48f942b38ad2279419e85d0844f5494175420b8cde3ee481e87ef05d6483c3068a02835b02d418d81ad044e082c03c82b325ce0b0485f89a5105617a2160c973105611da159c66f00f21a4c3fa87d30fde02d418d81ad044e082c333821324ca1efc4b98c53074211da113c0250d0e1654160957684273d3c4068212841725ec4f380790cde199c34990bf0fde4bc497783b1299214f410541ad804a13141eb81230a8e298418781ad0cb20aca05ac2e9044e0c7405a82a1198e2b5c4f588010f520e2416d82a1198e2b5c4f588010f521abc36d93510b4e246c1af8303125e254440494b50c510e264df8b89171a367c495431d844e0ba456b82a1063a19a4625431da54e1fa45ca833d169d089e1748389016a089c1b48335163a29fc18e4389816a198455f88e885d7282c3088a5c85d30e241748ad10cde0bac1cb85e1121a4a344af45e18bc249948d945e18bde26d483b86a0872f2b444bd89e700f240f2175c99513ca2dcc95642e985d22fa405a42e9816a0e2400a82e905d6054411582f30cde1b1c1cb85e10d5a25cc4ca89e708ee40c410b89ff03f635e445d813710562a7a2f0c66f0bc23a8c5f292a1131e0cf42f792fa8bc340f48d9934d0bde234a1cbc60510610e2605a831b044f29fc01240b5844e0e5c32689eb0542006c05a810f0bc2043c00d80b5005a096c979822b071229da339c56d133519361cb822700364d4c326908f004a154c4fe464d80f219bc363913f25e215b41d888090d221fbc3d184e7136a4bbc32643978246089e4348227072e27ac150941502a24bcc2f0cad7115e202466386af0bc21b6c2d345e1a24a36cc3398c428b4f256c6128b1f167d0e5e11388690cde04b49a98025058201e41cb85e112f627948c2928d1b4a169a1cbc0790d261fbc568903d136a26544f386fd0d41089ea0a886902a2131c2ba894725e60e5c4618025223a1b1c5d08031074a089c2ec8631086640e40b680ac918722bc56b82a106d20cd458e8d371b1631744a888c3013615cc9548a949187238c46189ac872f251c2ba812b10d24d4c012911d0d8e2e8403c8031074a089c2ec861f0c6243b483e843306a23d941cb498fa8762de2457cb0b137e24ac5cd8b8d15522e0451c813703f6026c67e48698d1a263c45783eb10d2009409680430aa610d2434c68d131e0da40a8812d29aa0cd4021822b002a2c747228e6f1976362c1188868915f1a344c79353147e0092159c12b26a6446c01283d70b761ac433282b30992485c12c93e71fbe22ba51fd4d523da4bc251ec2bf1d3928be08f82e704024eb48bd83ab21ed239603c813111ca474a503c475145127ee574860715c907ce88d81f3296125be0f6911b018e08a247ac09127f9082e10588f491cb554471c46d98d6641c211ac55305b2402c11a426193f62baa11ac80903a208d463b86d91bbe37c41308df28db328144b78a0711ca1b645084a2d8ba64e72469c8d314ed1ece3d98ee084db0d2c136933525b128a60f290e4860f0e8c1838c82917b497445e49e18a7a24924cec67505ba46ea4b9c99d068e31ba3d2c345069a25ca339c9e118491936333879f20761e9432686730cea138459b4a27a38e249c8aa46a18d420d3c1a48a9a943307ec0c3491b968e26b46cf891a941b0b4c30b8025041250849c58d5d0b7912d62f284b48b9308ac7479120896b163c2e484b48a6f14dc46f40cf8776033a500c2f904022f7a29bc53713d9214610289d087132bac5a78c4f10a20e224ffd34d03f627ee482853715c1234e535853711e122ee45d88d293ef3a647308839045e40dc76542b39d2608b415988ae93df37846b98157192927861dd8c0c8713085c1c449db820212ea4e8d11b148922be457839692cb30f429b8964939b30b41dd8c14938704aca9d49b99a9a3862428c851187d26164c28bc893633bac7719017193d269e15c9250831748c4842818a934719ac5db499ba22a111c97f80d322be15923d9c7b317b926463349064931f2e8490591f0930b0d341a289be92fb00dca544971879e2f7a1e5c12b07962f7a4b6c55316f92426091812b006611d448449558c96061a2e5c58d0b95251e2638575025244524a2c56f170505d60df8174928706fc4c948c3918627ba49ec2b92589222e08387b487330e644fb445b88b6222c55d49338cd2509a445c45b111524c62b79294925f2e6c4b68b5529e2310a144d041051124b6298834d173924a6494815d02b231a2494cc7d02b6358a493c3c717bd24860ab8d9c91fb13d443748e791fa) (ReplayFast.packedGroup 6 0xf8c27145079612244a274c397125e47ec43784e285fb47ec17e44e38aa20bf21cbc025066a1b0c1cb91530af247ec2718025125e21bc49e44e3804a0cd436194cb072f138c4978025066a0e5c99084e8872f138c028892f004a0cd4437812309ee38bc851883f04560e5c528897711d6285c51d8a490cd20d6c9954397804a4f946448ff3279a16241cb44e3804a0cd4283892f09c62b0c01285511c5e20fc958895517462fbc4ea8bf11d8e2502283c507025247ec012892f1279141e497802523f62b0c8aa94d5045614b4283895b14a2183c4aa495b83a220e463a8bf70bca2fc24aaca5112ee285c51d8c770cd254ca49ec52d0aa224f2052c01b0149254650f813714d5251e359869c927b0da457d8f131e06393c8d38cd2925f51cc8378025066a1b0c30982f7228d24ae06090c0923727540df8ba29127015c02e8cbe910f0bbc7c548639ce6124473d484d80c241f23a5d3f5012a2134449888710c61d2c1ab8a3c8e971d2c4684389809e08141c488a0921b15347d843898cbe165c34593a7071200ca471c68b11c5240e30986c709660f4c98b89ae86370c6c8aa48f98246270a45ac689116923be9bb936091db1a2c173832311da23bc78b8617030a0e1a477cd7f2826083c92281e727d923b6173868b064e00943e48547216e0c0a457c3211f460e5243bc68510ee1524351487786621a14457483b85ce21dc41d820121b5236e8a18651237d15c656d8571132521de173887705ce436c092811f21164c4243bd4d5107720ec43b88db262120ee19283231076558a0a5c36502960c82474c8ed077623ba472c51321591456016801b005e4e3c28a855091c70bbc75a48d3829606a462c913891870d947de40cf8cd215bc06741dd83ba2b6a1dbc5a117b60eec1db40ad8aea02b2419d19b106502b626380ac917719a47f448b5a4fe043c98848af85ce009c062944f25e9222e08f810890d30344069862e8f6f15bc5da46958416005233ac3350265082e03c833d0252082c295868f0d2a02d40fa8809101a2bcc306867520623d2c4348e390b16080410391c312061eda34ac6c7004a2004579869506d5082e19e8129067a244405a81f50cde1a443f787c30f463edc615820b182521a629585a10d1e02d4a6188091c721a1c266935c90970bdc28744ad81ae12b496d480daa32252a400c9e117051f2e3078a18867b0cf400a47a99e1a171c74346db9e5a0daa19eca9306791a5630f9458867b005419e86950de118b699990ee867b01e419e86f103ea1684568862d0db6089a316c6f103ea429453d433d80f218b43d4833d0d1e074419a88d506d22c049c683452a2237da19ec6f103ea18341138be51f721fb419e943a8f5318b430686f103ea49943d4462d8c5a1f2a34ac2d30c2e080488888a314561a52316c2d30c2e1bc4100860d03ea19bc818884b0b1e313488888a3145618b46af47cb8de218340fa866f1096163c53d8c53217d1b6e37881f50cde1b6c7a5834f0b1e2b523d4c2270cde1a4c3f787c30b5e0eec4e246fda2ce46443e046f1835a113c3148c0e8d43181435587ed0ff23cfc3b986bd127a0dda314c629035a113c05a92a100f21a82314c0790c52113c0d686ab0c0a1aa43048ad113f23ee43f787f912d61c643b981bf28d2269c0bd46a1932e42fa314c0b5035a2f0c227c44f1bb218a216dc2db103518a622780b5160113961dd84e4889f02d422786a10c52018485f92a5131e51e47b989d88db719bc4ef8979251a2632350c44f0c0e304a227c6db0c520b9c30680610d42471c3378fb9098e1fbc3eb8a7b230a048c095844f09ba49b456946db8c1a18a40309265217d1a86314860d0ce7018485f464d8ae6089a314c0b5002917e64d48349160517a60fd85e8876f0edc5f145e9813634622f0c5e529d914ce2ba8532821b15d408645df85ce240a176c59d05d917561048fc08ba33e148ad447b8cc63c42081c403020511de0758f5a8793063c37840b580f202d416986c70c2e19049df861f20fa0d449de8d7c844f255481e420b8ade0eec9cd9076816b35fc03c80b5079211dc36681ad0416089c1a38a3088ef0f2436681ad1416082c1a38a32879336ec23b85d107921744337928d06da3ee43f785d10cde4a3423d8b8687933ee43f787c319f21d6c1dd83c902de17542ef822112962de41b58ffb24ee4e7c1af899d092a222a2efcfb90fde11ec5bc45d58a7a252a2e8cadb0d1e3e3c3379077159d11de2e881ad144a11dc56890bf068e2dea23bc1ad0c2211dc85f45d1835a2b92113c1ad044e280c5028fb90fde0d4e1dd856f06a5169e1dd85ae816b1a3c6dd8129016915a6a0383f488ef0d1c5c740b38f96396c9db80b287931a3c05a43b3a38e131c82943979a56557a1c4c14929b5028607080a085b7012416d431d81aa3f1218dc4c51e620f841e785f8860747c48aa83a517410bb617694f485d74fac2db42e981f20a320d6c1ad23a20b040d6847d05d23d7c09694d527fa186c2de811508c63632174c1ad0c3611f410193fd05b720cca6380c104b90b069e782358b2e16649d641ad835a049408f93cf1b76446a0d6d2f325e208d40d68d7f05821a3c03c83db07a60b6c29593cf101204b40878f6b0b023ee461187ed11ee3cfc1d988e51922084a16dc23500f206b46bf82c107a64f3c32f83c90762)) (q (ReplayFast.packedGroup 6 0xf7e1ef856d24ca186488e43df85da0dc400a91d486e3535c93242eda4ca15b498e91d500c23ee43fc877305da15c4a218bb12a362f545d742ed87be22641b8858f24ca15b498e91d500c21854354866f061646140fa83b105da14bc054828d0c764cda176c3df113249942b6931d23aa01847dc87ed1e7e1fd43e987ef0fae163c35482ed0c56478c31086bb0422134c2fe42ed805a163c2b686a904460bb41258fe70bfa10ec30f8bed287d14be93288370ada4c748ea80611f721fb479f87ef0fae19bc30a93710d7618ac2978d4d0d6e1b1c46e85812a3a1afa46ec56d26c91aee2b686a914ae1aea297d265106e14bc34494b087bf499441b837111ba18ac42085951dca080c1ef937120a52376932856d263a475489f86c70c42547442648758d0a49f241dd2bb17a91e4e64b8de31cb2397c3c88d74860f0174047830686534e9c1944775804a3e4450646fd86ae09b237ac32f0d0a009440f91dd121a20ea274c4e918a91b661cf8451299e1dd404f45dba52236a2005cdaf0015171601283688abb009400a45338cf60c049ba8fa489ab08240d6449d8c0e2fca1f0c6210c0e1bf21c5c32f00a90e061af94cc85671a047e582b2861701e484d42b38d86015434f429397520d5c5bb425d8c26486412e82932a62190a149c61324320acc149855d088e1adc363820927990ace3098097279e16f418583e105650c2e12e8613279e481431f86c72432111c2cc85bd052615842af93c3018616f41ed92032202206c9e642938526184c90c865f25fe1b6422f42938c264864a98829285b326a404d8a8e8527184c90c8d6704ba025c31f84470d661b1c06a80c3093a14cc2b2879309aa420c16c425d8c260972133c0250669097692992e5258d08be9d0822f048208e4734422f996208dc64e421b97fa18845ff41fd9ace165c9298432826b184c361906281031a2caa0405b81d209a484881bf058900ee0fe803b01d201ec02d8f051a8e402c07d8f0f11ba097472888ab0dea3c343ce863280b700ec02d8237047a07f407482b90436020403d900b01f608bc17b8d151c9238ac22983131c9604d431991a90f3216fca56422f9c9a017c742405b80b6086607d900a80b708bc10d805b04323c3a117c1fd094608bc21791fa845f016c01d84a314ee14ac15c8a688433018453b41fd9fba00ec10d808100b609740fe806114ee08f411b826683fb3f7401d821b05f6020403d8e511a8e0c2c0ed822f03fa0a4c10c430b92e63a1a133c8eb1c55097617b8080843b043c0ecc4751f5900ee10d82fb010200ec12e804727ca3d5c7b183fd017603e41338ebd1d823aec18583170626121423a8e690b8a043c6db803309f6076410e823305ee38f212ed037007601ec6988eb91d7e402c07d8ebd18d63aea01dc07b21d63f748fd83fd0076400402f8ebd1a623ae47608ebb1cd203ac24285c5122500ee8fd803b206e38f201dd0eb007640dc75e403b87fa3f7404090eb043601ec1c090371a623ae475d803b0b4a114c1ce90ff078216fc2e2877b1cd21bbc18991a904ba43ba1c0d0371d810a16358942484cf3afc0ac8d8884bb21d48e481348437020402d8335037240dc6bd408180f634dc06e808121d63b4c03d8d371fba3b3c22991fb00860ff47b18ed91da20304242839d0c661e64809877b07ee33842df940f23323912040ced502b2362c81c8fef210203e407d8eb11da63b4476c90af285a39ba02dc08100b6086c8fd91f91b6d016e040900b01f63b4c03d805b01f24f6469b8e451fba3b3c87784530dde1dec76c8ed1073a338202dc08100f64004022805f29823d8c1fe80fb23f22e147698eb11a6e39bc76b808900b5086e1c58ed4810325ec040821b1fba427a10dc841213e01147b180fb018602fc02f86810d36176c32f924f2141016e02d829308ed0206197898d010225ec10d8fdd25ee43ac34085bf00f6402c81b80c1050a176c2ce825d04cd0a1697b85bf00f607a4133c285026a099c5728a090b4a08f475c426790ea099c7568eab0702349a4c6d09f12f523ae72788eb02b20c4c6b8421b92f616fc03d8d471ca240dc760826904363a1c4b9898d1e1925ce789897302b20c4c6ce498d80f6351c8758fdd1e1e4124782421b83b607f4117821a826b393471a8e4b1a2a35c47248e3310ea04d2475c8eb1c9d02060a9854b0106020405f801b029925ee805903712f3030406180fb274525ce789815d02b2335c8498d9c92d70d2c94e495f8362558a4adc061044d056e0ac815b1909138e2718403083a32024aac3d3017924f63359284925f1b1c8a944558cd218443e187410f7e33e422a82728d0f1a1ca6e49298a3614740f2491388a63d7483a48eb82b205746b89093191d1a8e34186a281bf037ca96483f8d864c1a319c3ff0c651246381877f0a1a12449c883fa82a705440a9801b017e3d8a34cc9291b3113a66cb8d9a872f0bcc7288ec10476335a179c2f3196208fc71e426d857e09b2179c23d0482323a02acdbb05e6009419a80550d020e5c2a88123025626e2271ce09082231fa1cbc025066a427c02acdbb05ee138c09491fb00aa009419a84e90d32138c17984f309d6199471793df22be41c202ac4e9072e24bc47e805489d313a401284e3066a24bc71793df0bba4a4a274c7df072d138e1cb8025066a24bc274932123f6) (ReplayFast.packedGroup 6 0xa5c07d8c9b00ae03d468e8035011203fc6f380d90836527436f81691cf612540ca878a82d3036408080fb01ea347407f8de700b639c464d8035083652740b486e10dda399c06082211b7e05c47a3809d1cca097c88642218dc21bb436f805b1ce20404733829701f6326c02b80f51a3a00d404480ff1bce03641108e9f0f1639bc0c88d79022e09b4228818a84db464c04f4221891e062e2af8e7482d31b9c36886e10dda40a473382971936015c6578e2911564244134845102e20b1473a8dbf03763f8c2af84951cf5016e0808e67052e03ec64d805701ea347401a808901fe379c06c8e730926016c73c840f293a1b7c37086e71d3e1e2c37686d11cde06540c781911cf636fc6bc81691c52424413481bb195e0b120b4c117017643349b1868b0632042e494917a80b739cc24981011cce0a5c07d8c9b01ea347401a808901fe036405f805b0216465476d956325b9042e07f8de7032a2e1473d405b81fe379c02d8195032239ec28b8d7880b739cc24981011cce0a5c07d8c9b00ae03d468e8035011203fc6f380d9017e02ec82f878b0dda1d1c0858edb25ba042402d85130a32052471481e505ea45ea085c0fb193604048ca8e6682133fbc96e40a3aa6e4be2031c7951b5500fe01f810b05f6028c00a816905da4c845e4403f80c600fc0c5824d021638ec15f810902160bec051801514ed042608481688317042c17d80a3002a05a4176932118a1018e176810b05f6028c00a8062821708840c5810b05da05a42b6931d296e2d3c34a8b488443042c0b4803f160608841ab856d143e0afc98e8b4f2a3e41148da42218216028c58a418b9696042e7e582ed02d200fc085806104da2e542b6822114ee062c1268c50821705a4176856d021608867128a430179042e0858221014600fc5c98c5110762f1a110c0a3007e0884136866f1f724a343fc8bc3171e1dcc5ea426d81462e541ab8bc8844300fc1108b95049a062a110c0a3007e19bc7dc928d0ff255145e1418b814600fc3548bc9189607ec136410b85da00fc051816f0d5a29dc5188a4106ae3ee4a3c8571109a1fbc3fc8495032a1d6c3b988471086415453a82bb049a2bd47f58f370216059a0b4c0a30a5e1b340b48857007e0afc0c5822100c23ee43fc877320aa134a0c5c16910ae028c30c4169807e1b342b6816903f64b245124169807e028c29786cd057e0db42698ac70e861dbc82a40a382d2028c347803f0ada4cec512820b00c2062c3f787c30d9a505c1b6416992220bb2051c0a31526215a051c0a30ada042499d833323ba4f1c40f82ed007e097c08f8169029e1b343538a250dea163474b82210b921f0416e867d042e1b4c156856f097e302a156c9530e763082084d32105d9028e1768063972a4c84269403f85da00fc03181090146009419690db2826080412ac4b3111507767ff8392814704241ef803f0d5a07741058b4f0cf631442c78b9506be09540518163205e1d8c40b85910d7909561ef8b4f06be0b7433d86a70d5a09540b1902f0eba1f6c26c8c2c84ab14ac1ef856d0d52202426687bb0d0e10ec7f28c4e81470f7c5a7856d1c4a0bb40318109007e3e6405181c921320ab415e80d5059a41348f7825508864eb215ecd35210e463a0eec03f05da018c08485d507be15b43568c4b169201e433784570d221fbc3ad81dd171d0ab601f82ed0392072c03181090c3a0f7c2b6856722c23d44220855321ba0e1c1c680d710e20ab48f741dd8c3a1c9c817824b02c647bc86e8f98821300fc363837080c700fc0ee856d288e215c03182ed0ada1aa471284d51afe504c51281f50402047c818891f278d018e10584d5144900fe1ef803f0586018c084852f10ae0bb42b684d31dee38941ab907d0c3e23dc23e92b9123d062e7dc88568213018c1ef801510ad018e1ef803f05ca062c34a82ed0ada1ab45e488cd169e2e5458e82dd22a6047c53b83690676081c100803302124dc4221863d096612bc25b937b23de018c03f822e83170f7c01f82bd119a31445ca8bc905ca0bb405582c30ada0d5c08f847d06ee55b470993fd054a18ec01881f1206e062c47f93ed27750dde0fa820107c2247c627433baada384c12582b91f560cea15ec3df007e0b9417682c30d520ddc3378fb90fde1f0c3eb82bd178d0dde1ef803f05ca0bb4161856d0d52132c440811f146220041bb8553078a07d410382012062247c5c844cb87be00fc35682ed05860b8a1e2d153015655b470992e10c7627dc092888b257246a21bbc68b099a4ea42c5912d09950b8e7dc947906ae1fbc3fc81b90eb61dcc7cc82e306ed0b9617685d505861ab45e18c4b171e115c7dc947906ae1fbc0dc86d70eb63e64171c2b902c6548c8f742c385da01e42ea8c4b05da01e442b8dbb0ada0b0c8a982e7023e29dc2f28c4f0d120b8c103820113150b8e34482e701564b845b542c380f20bb442b85d51b7629dc2f285f1189e148c1e28674807f0f7c57582ed03ba2a8455986ad06ae19bc2fe8619151e213403084951f724c143f787ed0ff2065457487c30ee6282442f885b15b6188c310837715ce0b0ca5b8ae509b646147db82e505c600fc678461985f600522fec3df15d62a845598357002a15c603088ce8a5f1edc5d544d3928a2de21efc56d0d86511c1b8c2ed1f2e0772176c2ed07be226419e837123a9))) (q (q (ReplayFast.packedGroup 6 0x39dc06c80ef01e603c464d8e671bce0dd40c980f51cf203b4001806281eb068473940ed82ba071ca4e400b80b639dc00580a1890a39ca005c0f51a3a002c73c80a1193603c46f3815d00b639dc86780ed09f6045c73880f51a3a03c46f380a11936003402d8e77017600dc7148e730f2235e428e851b0439018e02b8e9f00c5045e07a81171a3903d60058e7900b639dc0c58e7101ea31ac73940f5827a02ec061800d018203d46f3918d1cce028464d80df02d1062e09e80bb0186003406080f51bce463473380a11936037c0c58169a362097c134826302d238a20c5c13d0176030c00680c101ea379c8c680a11936002c02d8e77017e1e0cab1810f0a3a146c23a8fad056239ca09ec00d00b639dc22482bc81eb028464d8035001639e400680df00b639dca4e815d0dc21b9437486ed0e461e748658dbf01ea11340c540f581be016c73b80d9013e129424180f4814339cc0778d1d001639e4006805b1cee0284738813d0892113499c8e74827b016c73b848501ee379c0058e79001a037c05f8e270f321e5c809878d0dda03ec00483f509f6140c15640fb81de347407b826d1bcd028607b8de701de347406f805b1cee0364229803d1c4e1e643cb90130ef61bb445383bf013e35e426b816f1b4d002e0068e73027a347405080fb1ce2016c07c864300b639dc229839d090a017406f800b1b7e157c73a907b09f62e12005c03d00b639dc22980f71bce03e473380df01b205c440283c906120a5408284d71cde002c021812c81f73f74050c13d1a3a016c73b8e73090a003406180c10176326c07d8de7231a399c17680a0863f030c02d8e7701b218cc3cc90131e4e13eca1442b19cce38a4158905b11550bb6224800d027a347402d8e77057b113473a8453267239c207dcd1d1936016c73b848501be03640dc80fb05761c843cc84a521961134148c18b1b7d09b606c809f190603d2110c48508a6129a09ec00d01be03bc07980f11936399c15d813d280639f209ec05b1cee003473980ef193603c46f381a101e6399c06186e70da2342c09e90e91cdd068627d85170f2235e208bc0ef193639cc0798e6700b639dc24280df1cfa41a43b240ed970a0032050c0df00b639dc06c917f0599003673d8e73001a347408b8de701ee03f407680a11ce903b607b8c9b006a03f473380ed00b639dc24380df01b20684252873f0f2e32bc37687e104be098c16241a180b639dc061844908a64b34738414da0520b3208bc08900ba016c73b80df08ee03b402d8e77090e053464d80f91cce0a4473282210f2e1e3437681171cea0e8c226843c822f016c73b8117115653dc71441178892114c08b414d81da016c73b848701be036407d8799094a112422684531cea045e73883a52a6103ee01a80650372037c02d8e77017e02ec809902927d2527496e81091cf2043cab184fb0d16144c784839b1f5a436a076ce7f01da399c07e8de700ba037c02d8e7701f61fec3cc862701be02fc80983f9292a13ec15640fb9bce022402d8e7701be11da076c08900ba016c73b848701be036405f82b9052e03b423b87990f2e1e546f390290dda1e2c0d08c0501ee0ac40cf8e6f1b7e326c0508d79006a39d408b826d08a605349b18e71063e13340f28c64801b39cc73d800d1cf639d404780f11bce03cc733805d00b639dc06f80fb1cca0a4423b40fb81e603bc02d8e7701f60ac413c93ca8563326c657897d1c51003600680fb8dd21e7407d400d80b639dc24380df01b2003425440fb81be016c73b848701f500360788de701de326c02e805b1cee121c06f80d90f321e5480982b11d160af4602800d25ba36fc1fa84fb26c50ac60798e6701860a5c1488e7f1cca0ac422380311d6d0ac60798e670522399414b8e7f01de326c02d8e77014e118c1588e71195e52ba172c1711b7d0b368ca91da857b015c3cc879520523a2c00180708443037c02d8e7701f7036425440a1993600d4733805b1cee121c06f80c1089a028439f825f04c605a465740f5859a39d206fc3fd00b639dc0ef8e7307fe4f94738405b820203d407d8e671a3a326c06f805b232a471202dc0fb0442016a0b4d10d1cc9016e0b480fb00b6288415e42cd82e20b0a162c2b11cc9016e73a8e730dbe1dfc02d8e7f27e216fc90842bd81f6326c0808e67232a293a0b4c05b1cfe03fc6f38169032a064c0c88e7b1cde35e428b948882d339cc37287230dbe1c0c06f805b1cfe03ec64d805701fe379c07a8d1d0202399c06c80bf02d2122c4318e75057a13ec28b8d7924e60b0e2af8dbe857b52242af8e6f1b7e0dd486b41698dbe1dfc0448e9f1cde05a427d94891cf61244156d5631af105a61fa90b5112e0e6c7388e7508b254c206fc0fb1936015c07a8d1d006a022407f8de70202399c05f80bb02ba4b740848e792ac6043c27d85171ce6218c73d8195055a05a436f90290efe3a7c06f90b507ea39bc7328e71073623940f8805100650ab607d8221993639cc2088e7c82d303648ca807280b703ec64d80f51a3a00d407f80d900b605a473c82ad1cf6479c110807105774b7428b9486844339cc24982ad1cf60404733829701f6326c02b80f51a3a022407f8de701b21b7c110878b031e36fa156c05b1ce2040473380fb1936015c07a8d1d01fe379c24a81951fc640a43b28e7c82d3016c73881011cce) (ReplayFast.packedGroup 6 0x69c6df8e7b1cde022c87093bd1cce112422e80e5052a39d41cf848d0df2533a009c00f1bce002c01181cf034e074400988071fad008e009800f0306379a00cc02503a1004e68e800f1bce016c0d181a91cf639cc04b84a303be008c6bc850d010639d40098e7119361e0c27a8051034e39bc00c80d30126026c062c18521d9026e0968a4d022a528204bc0131ce2025600593da8107113483d405b804635e400c8d1d001e379c02d80831cf21e0c64d807d1cfa0ff404a8e6f0552528a04ace730a0636ec062805901c202240ce80951cf6395473f8385293e404c1fc40959ce6038404982ab1cea1134a1540938d7239fa041c019001e379c8218019001e379c1c780231af2002c0098e711fba326c7fb8e6f033a016468e80e1039e05bc0be91731b7e041c0418e7b090e37d473282a504ee0962041c0e10112002c73984851bea399415280cb1a6a39fc73a82a32032460a02dc00f1bce3fdc1904023801e379c7d1800f1bce06947f780131ce200640078de71b76008c1d383a92751008e0288ff70651006600580131ce24f6c64d8019084639f200cc01902de347400580131ce24f6c64d80351cce008c7148caf2122416ca424023803205bc68e800b002639c49ed8c9b1cce016c73a8097074a0b3437086ed1e8e008c732405b803205bc68e800b002639c49ed8c9b006a1134241800c8047078c9d640199cfa002c0098e7127b6326c7338d1d01c2003c6f390d30032108c16689770dce1ba4368879d1eb239ec24384a7013607441b982ca80330ff47338d1d0112128c0078de70016326c86980351eb2218c0e7818d034e0fb414a8e6e801b038400640138016004c1fe84170106326a009cd1d08a60ec4251800f1bce004c00c805b1fee008a02dc00f1bce031422980e100b6097c316405b801e379c062845301c2024c0b7805a8127003c6f380c51936114c07084a70f321e7481491db001e379c7fb8e6f1936015c04486fb031a1c0414d93cb1c8d008e7378093012a025c6df8e6508f20ce443d40198026326c7338d1d029a114c37787990fc222ac45b825f04c638a41628e7e80273474229803d0046006400d80451c5239f42d280ef1cce1ebc45581ff0dde004c42240ef9ce6114c01e800f1bce0e7487f83c1070a1ddc72a877f1cf650a428684fb1de235e2062c489090e39fc72a8e7a801f002c007805da016326a011c00b1ec5003e02e80650372057473c82bb1cf64b747398863004603bc00787c909ae13d473891e7007206c47378dbf0116065408780e300ae0be40fa80c5203a436413a8d1d04be0a6c0b89072818b0e7401c808b032a038c02b80651cce0a5474f901511661ddc80990d3077e0f0c1fa83f70c1a13ec282850b02a222ec17d833706c1003e0d880d1018a39ec0ca810f01c605bc17c812901da144c28c81d9001d03b60a885530d0a0c8a007c06523ce39c47378dbf10c639cc02b84fb0a2614640768d1d25a2003a077c02300ca06e40ae8e790576218c02e8e7b032a4b7408780e300ae04240a7868b09f6144c9ca80f11a3a0244024911b012239cc17c81e51f4e428413e917b1cca399c73891e701de54b2078c10f029e4e54289868b1b7e39ec071803502e20be46dd81e51f5a45ec1d68e710db239d2011c0650372057473c82bb10c6017496e810f01c606ac3ee8d1d291e4d8c2898edd021e019401a84fb0d16024c73982f903ca013c9f0917b214239c48f3825f004642d202ec2e700b903be80990b480bb017468e806503724b74071810920d63b740688dbf02e236fc73782f51c521bcca838e6481db39bc01a80891cf6015c36c90b51cea404ca4590151cca0a541518e67115a39fa02ec6610cba01940dc815d1cf20aec73d819525ba043c07180570016012402e81b1035636fc173929101da02bc17a9577226213d42a3921d23ce148a076c8631ce613ec0458e6f009202440b78189001e07bc019839b01da0fd48099015052a0a8c73390ed1cfd03b600583fd03be479c2369312801f39cc0458e65053637d4a4586ff0022003c809873d04a20fd412f81df20ba479a02ec2e702110036999809e8017002c006405ba6663db2023d49b0e49002e5c2805b1cee13ec0238e710016017464d87e70dbe1dfca148e728017002c02ece73008e39c40778d1d007a016c73b845309f650a43c0878d0dda03ea005c0471ce2002c02d8e771ce6121402e81190a2e433473c831918d639bc0788d1c80bb011c738805b1cee39cc06180bf01824b748828d1d08a60c7a023c05b1cee028427d800b00b639dc023805d1cf2145c7398d7901da3f7464d80f51bca379c38492731b7e04740e5885881db3f7400580bf01820aec089805109ea04b40e582e706cd0176023852b00161974331852500161974331831902324d72023c0c3018202ec73780f11a3a011c6f380f7231a399c14a805d0332037e8788dbe80bb326c01a80890016037c06c88b305ea32ba023ce6f037203b464d80f9008e0e4402e8fdd1cf101760768c9b01f2399c1ba8295032603c468e808909f6002c06f805b1cee02fc05d811702b235e47f78e73274e01741cd8568822f022441088e081db064c0788d1d011213ec06f805b1cee036402b803501ea39e40ae80ed293a1b7c37287030f161c8c1ac90cb1dd205046df816f21f235e2078c0df00b6)) (q (ReplayFast.packedGroup 6 0x40a43c6949d28020024714843f203a09e48f08e672176018c7374077993639dc6f380471cf6020c1fe816f012a01dc68e409581d6003c9f486e10dca1bb4391918321960a4203bc16f1936000c73c8e77001e05fc6df818f26fa1c8c7398de509f60252023c0031cf239dc041800b013605bc03b8d792102326c04e80471bcd027603b8d79013616040be818522c23e8a023c3fd008e223a03bc0031cf214040978581001e01da04dc0031cf2160401a8e7100a2004c00781d71af2140403bc52712b9015e009800f0e5e0b9446f4035800639e473b808307fa003c00580771cf6121c02b8de7006a35e48408c9b0fce40ac374816f0f3a02e43fe4035832a121c280858301d6003c3dc87bd0f361c94252803529b1015e005809d00ee39ec0018e791cee026c6bc8501001e015c739409b80160694840809a80ef01dc6f38f45001601dc6f381a91cee026e64d809b039d01de1d880030106002c03b8d79210210c203bc0770196326a03bce7701d6020c1fe800f0fce1b9437487230f3a53640b780b9095500d60b780b8800739dc00580350006017202bcf752851000e0018de700ae01da05cc00b0892114ca638d1c80ef003c73887e70dd21e74075808307fa002c03b8d1d298e11242554077801e1f9c374879d01d60ff41108e7280af003c0018e710fce1b943918de701d605bc7908d1d02fe36fc0c781c48007379c07580830026003c2158c9b1ce6015c0b780031af2043c8308e7b032a23c40e28e470e460bd46f284fb12be03b2001c0831ce612142158893193603ac1fe800f001606443c884fb0a1a39ec07086e527d201c403b8d1d0006342c72380b905060a3c72040e1832205bc0078feb0e464fcc8138dbf06e604440d78fb51fe2243c7374057810639cc242842b112601446f380eb07fa004c005812d0e5e041408a810f1b7e356c04580571fd6059c0b88d1d2202118c88140579936003c00586e501720a3c9f480771a3a342c72390c50502390201ace7701060ff4009800f0016015c73880510856326c73980351eb204b40eb8e7b020a35e4286955707f500d66dd8e771936039c007816f0306347401a93e90dc21bb404f9183089239d41d28d810c8d015e02b8f451935015e007800b00ae039c3f386df0e06026c7ac81cf1cf606940d181a7090e35e46df8e6f200a30141ae89248137003c0b78183013502766df817d0f59020e009883f0105026e7908d1c810b47d48a740838106004c2ac40839cf2004c96f86a31cf2004c29640198e3e225a009c00f002639dc00c8e79010625040058413084239c40428c9a812b13fc2818e7b290e35e2041c019002610dc00c8013012a10ba00cc0131cee135c00584f51ce20274041844900ba026c007803900321f9a04ec0131cee13d4738809b001e250204dc3ff1ce5020e04184f51ce2004c73b800f0016151c4a484531a3a04a4a63408389ea39c40098e7709ae003c27d808307fa39cc1ce809d0196326c01c809b0fcd032e005900a813b13d4738800b08a634749de8049298e379c0b7817f1b7e02747b18c9a813b063c075800f0dc61f9a041ce7309ea39c427980131cee0ffc041409b9b221b82041c00f001624fc2ab84531a3a0124a2380b08027003c0058013010639c404d8e75073e02749d280cb21d6479c4a040cb9cf639cc26b800f1cf210042a1409d8106455404d84eb09e6151c06591188137026c73c800f0026002c24b84bb1cfa153403c89668137020c295915481074b940418e7d0852326c1fe8e7309ea39e427b84ef09ae39d404d8e7b013a13ec065cbe10bb9027600788970f121ba4a01809c81370e8c00785428107004c00584f50976126c73e90070bb20e1403c8c4e80b749cc6df4023a0fe4fa2009d4eb0892004c6f380231cf245547ab846d07a2116464d8d1d1cea00d4739840f0746122ca4e86df0efe0fd4361952a8047135c87584f5193639c48f280e30072003c03880199ce61b843bc83be80271ac42bd844909ae003c00983fd07a242dc738847f1f4635e48ab842d193639f47398039077e1ddc3be877f09221ba46188e7b280639fc72a8e66802715ec0098459003213bc2b140198d8e3bf2009d46f1936003c738863b1cfa342ca52400f801e379c02d8c9b00321e0c0d29099021e3fc40078de700b6326c00c800b0f0606940e7817d030a075484c80131cee0d8c8048b748033008c68e805b1936036c02b8089002639dc0078de70016020c0e78f59031a069c0d28e7b1cde35e400c83fd084e39cc4318e710a1a0e741fa9013202a0a8c14a8e7f012f18e47334019801e379c00c808380b6326c73e8083082239ca041c08302de025c04d409d8c76399a04dce7f1cfa36ec02d80131cee003c6f385d9070a294c6858ff71cde1ae473d8efd05a2421a04bc0231a3a016c64d803501b6004c73b800f1bce18e424d8e671eee0b3422490d08107008c68e805b193600d40098e77001e379c00583fd084e36ec25880830c723a847338d0b1cde0a54163825f0127098c1348e65279638a2041c0131cee12cc7388e731cfa0ff40b780231a3a016c64d803501b639fc61887810f121bb4374809f013a476c228825f191a39d40fe924524a5016e0078f451bcd008e0078de70306003c6f3800b039e01ec64d8057002639dc4078e71001e379c0c681a30352) (q (ReplayFast.packedGroup 6 0x298c0118c270c1e07ec00c8c2d041601244ad40198046309c5318043176a515c19980251852458c2f28685003200d459c402380862ed43638613008e0cc459c94572782506c011404780862ed4616804700c2016e0128057865a004c4b64047808e30b43378043176a00fc01292011802184403c903d00930d1c5c1404794c630b459c8c2910562e0a021c78f00862ce45c18e3b049a30aa021c043185501160df895280870d2c01f860b1f962994616403d868a2e0a01cc34b057e0d6c91a403594c6196434093c100721da401a40399ada30043088a63278200d662d803f00464d2c5da40238666000200cc6810d86506c30b8ceb15b630ac35a8b39264630844a9813700322cac6c340199dba34349878564802f182c12682dd0701004e0098bf9001636ec1c440139b76004c2ca800b03c222844a6401380163a3c8cc80c70711002e00592f1279e4bcc30983db0026005c00c8e4705d605244b74019802e004c9e7859925e64bc4005801919124e741898a988033004c99181ad25e6313c9e7865f00164d5c00c80c70192234431786211951006697993cf0cbe4d5c00b9323035a313c00592f107b6004c32c8661223605241958019111232a43108c5080334c8c00592f125e64f3c32f93570cc2005c32c814906560d440d68c4f0cee156c01f8013076245a48618581094214ac35f8ca9102248a42e14017a79e196432f92f107b6184c00b94210d8e36ec00c911b01a612c47b7810f0a51006600b800b00264f3c2cc92f30456322433082d31b764b3c16886c728424bc430983db0cb2418c06b950d028e07ca00bc00b00264f3c2cc92f30456391c9918334802706b49918a76801f003c0098cfb0476398a009c241047a325a007cecd197208fc721400b801e4bc49e783db08563bec005810f2235002e0078613004e002a008d40f1db1003e02f8bf9008a3d8c8008978801716f42db83db27b602ec88d400989422222001c6b70d86153a000c00f0016020c1fe8001000639c4004801102de004c224845d1a3a00f400b8c9b21d6420473c8e731af2140c00c809f0dde1bac383849124e60b0c73d40198106000400783fd002205bc00984490012117468e80031ce200f400b8c9b1ce643ac73c800b210235e428180b701ba48546f3878502fa1c2402d4017a7d2036c86840138002002400880031ce2020c009800f0032379c0c280171e8a10d200bc63b21d607f46858016803339f400080191a3a00440b780031ce2020c1fe800f1ce60e740118e7921d6326c9f487eb0dbe097c3bf91751cfe18e40498e668047000c04180090022002c739816f001e14ac21a9007210235e428181910046149c2af8dbf24e61c1438a93f28047004c4044019802200040018e710092119c0c1817f08e2379c35b863b1b7e063c73e86351cce022c73f80e9052e040c739401180120004005801108ba531a008c00b00ba34740088083001e01940018e710002002400984b303fa005e47488f28023020c1fe800f27d21b7c73e877f00ca00040018e711a1618e473f8c311ce500260018e7101060ff4009800b1cea00240879081193639f4008812d0092013c00b8d1c8023000c738800b0012420464d80391cea020c1fe800f02de004468e93e901b6114486840118012004473c810f20c20004233817f0acd004600580092102000c2958435010500266bc8e75000639c404183fd1cfa002473c80110092010c0278d1d1936005e7148e470b4a3412004c0031ce2000404183fd001e43ac64d8e730916005c0118897285e34743c28d0b1c8e1c24004901c802f00040418e73091643ac64d8e7d00b2023c0018e7107fa13ec2868e7b0932005c0b780191e4e379a00cc499007239cc6dd8059001e002c071819103860b246f486df070a1c4c3c59489051e39bc06b8355035e05946df40178002020c739848b000639c48758c9b007239f404783fd0016006436f877f27e20e14a448e6f1eb2379c74f8096802335e40088d791cea000c738808307fa003c73988970f021e14376870924e636fc01a816f02fa05fc6f38d1d007a037400b4035801e020c1fe8e73112e1e1438492731b7e004c39740199936003c03a93e91a16391c80e8d1c8007000404183fd001e109c2148e79193639cc0018d790a064b9473a8023112e34743c2880f0e1200260bf805a800700049728083000236ec0018de71ce610a464d84271cf20ff40078e75003206ac01a816f02fe002468e8e7b004612646de40358356003c4078d1d004613ec27f85dd1cf50066009810f00a204b40058083000236ec0018de71b7e063c7398e75091610a464d80e3084e39e41fe800f02de002473d84990366035c1478dbd0ded002627f8019111d000e08790991f461a2c17390db08ea13347d64001808e39ec01a8e711cee003c00480031af202840004003821e42647d1882f0d160b9c08590da8003000c73c80010023140c7394001801239cc000819701bd00060018e791cee020c1fe800f0002004436f8057037a326a02bcf450013000c73c8e7701060ff4007800b1bce00248408e731af2140c242819100221e5420340118efe1c0c1fa8011027d002673b8de7008e39ec01a8e7100a2000c73c808307fa326c03b800900ae3472004c0eb001e002c04890c5298e11242318e75011e120c25287990f2e) (ReplayFast.packedGroup 6 0xfa0bac129007d05ce64488f082e3082417c41698a9215341c54167920a250c55941658cd2268a0acca9104162a520a8c34b0c1e1d048f591a2829b18341a9414780c21a4a0a0c4c71f860c0a09fc2010519025e3058096827b1564799412f83a231dc08ec4e301b904661c485951141045e26281e5121100e633d80388227069c469410b8ade1392084c59d13ad041e8e3803e82070ff44d840fb899e149207cc3450eb103ce1a6817481e3083442840ef8f06326a075d3b51f42540200bc347002d03960308fb881c30ae432040df855e4282041d367169d016e0708b6101d62e5402d8b8f041635fc0fa8a310bde039202dc0eb172a03845b080df1102020c030852100b5020e0758b95035a081406f80ef172225345c5920116f22c0c0838aa10cce249460c8f3d026e1fc404189b702524a442a980791b61020e1a7808281df03ac5ca8a31160606b410285bf042e08ac17b800081d703845b08a3128ae0ccc5c883311606172401e40e19462037c1b980eb160603bc5c780f1172a1b0c99180e117162de430680f31722427c7dd852b1726249400c94b50206163c09b83bb0f4e1e843e3874f0b5a08cc9c682fe81e728c40708b7901be4c8c5c585bf0b1a17940798019243614c449240f181d60dcc34780fa81df03ac1b980fb020e2a840778a31057e0dcc09880f101d62c0c07c80de820f037c30d82090baa080c4d782da81f3174400c866b253d03c6075837301be00fc2e880fa81d728c41b98fcb172a01847dc87ef0ff21d043b980eb171e06b426a81f5154204c415f905701de42fc139803f02e6044a077c60b172503ae5188fcb172a01847dc87f90ee61fdc38787ef0f46037c49280ef03ea07ec55080eb136e113ca8894690476058440090b7183103ae49280df0252006401f880110c203ac27340ef9f962e5403080e59f7203943f740eb87624a2c5bc40df946203ac5ca80df278a2dc40778b910bce19c434887f90ee603e401281ad04122d8455080bd124a544482b40ef81be03ac5ca803f003203e444088410762307c5c58025225e03ea075c0df01f21b0c0758b9125e603b4077887481d72dc408385bf01d628c449280f90c262dc403680f122b203bc64a40eb81d607d407c8881058103ae0fa80f90c2603ac0128b611462037c01f801916e204241d8892500da544438840eb81be00640758b70821316f407c41078bd628c206fc109172a2dc451885f3020e042c5c886710d221fd439b80f9004a13540d68b61154207d415f80df0491042e0858109172a03e444081ad05ce083410284c925d5042e084802501f5042607c86131f960ad40794107820e2e545b889250a6a03dc5c5410796e214fc49240f996e22e3c51885f1124a042c07c8109003214ec0708b79251e041c5c94109821203ca085cb7114622494036802516c22e3c2f88b950a7e1a5c3fb810b0e1e04a4a888160822704a44db410b8cde2e3c00c943d172503e60128b6114622dc419780f9025224940e8951100da47ec63d40f9865e2dc45188b8f0be200641dc8ee30d0a0b9ca6840f58e9e1f02079c92516061b0c5c880f5171e540c5c5813714621794079954b01f103ce5c58b9116062dc41f980f281eb1b0c5c88b030c261744a818b7117160fcc518941b29c9038634a8b950d8603845b8861502162d84a0480f482171b0c5188b0328ae0ccc5c8941b007903d65508b0326462e2c33f92790c3e00e451840e194621a545ca83fd02162a840fd80e1056649a407a410b8d2a2e543619408821349a415941078f9e2c0c0818b910cfa085c83385ca82071a545ca858f0032427c29580f524362dc49918b8a81f700545ca40f98ba22e3c2a68a311606427c8878b91042e17949c683691d0e4dbc6ce40f78a9249ea07ad09f00320ee44929457146201b42f8938d06d23c147ee8cd681e704dc2ed40f1972224945188b8b0c262dc48ac886c81df1b0c341869f065e4c8c5b88a31124a01b4a608b0301da2e447478ca681db184c15a40eb8a762492070cb03172217ac07080e58f863edc5c940e18bd6085c399824501bf01b449240dd9c2e383c2028c8481b7209461f40cb8b1e2642064c4490c5102e609486f0816f17843b38ef2814318841d088152445027e0df8710813b4f442db409ba4d618fa04bc24d0df9025630590be812719dc91a40918b2e16ea041c5730c221e7a03bc077084a103c7864077881a335a03ac3851191018e09c83e880bf3b247488da91c2e3c346308ce880bb03cc3224047807e1c343d184e7003100f610b80008047513c3a54019807a2ce402393c10032008c19980498b920002023c02328ae006600c8adb0c2e008c3618b39176a011c3b588112446187c32082b920aa2e0a023cbb5008e309c334803f17060d14a8987be808f006456d820900461b0c00c8adb0c2e2ce479593c12836008c00c8adb0c2e1b0c8a392f1176a298c2ea89531fba278c0e881bf18ea37b2022ccd71242381a01ecfcb004700f46138c2d00461a5201ecc2d0032135456d403586ae2132011cc2d006a2ed400c8adb004601845c1803d28f200fc85f801915b6183460082e3008a278a01ac0351706006456d82d30c2e1b1c1a489e300870cb478b818303b900d66168061007e42fc616806100b6544a011c4d5184d005e2c98621002d00660218bb5007e))))) (q (q (q (ReplayFast.packedGroup 6 0x44f4361913f0ebe22e43ea910b1189037607d885f00b6041406e88bf011602240468347067e1d7c3a187d5118a182c885827124e222e2082c0d9024205fc08240dd824205fc09080d901ba022404681051a4e0da42b08d25196644e2082c149020a050a0a4c35b1ff1050e433835710c90416044808d065e349206ec0fb020a0364090817f0112023469485c71a3603748258d2681bb022404680dd0a1a4d8c68040d9824203ec0448ceb1e9a48e412c80d102d61584abf86830d0a1a040aa88bf02fe03640a186b91a3e171c6a141439a923544684850d0e61048607d81211e9a03ec0908ceb0116096c0f893f9117e050c0828fdf19d6022c0a485c70d7237020a4cfdf01161ae46e841439bae370c2e38dd48243022c0468dc9024202340458dcd0d72371c7e58368824303ec30f81058116023c046889100b6217c462913d0c1647042ff40fb8af2511a06ec88d06ae21f206ccd211aae171c6a740cd909e19ec58d40c990f22194981883c807b232c19994570662172442388bf007a21ca056cfcb189e02b409481d100c22dfc70040ad82521b1c47788af06ca284c056407f82823be2013c027005e2804a61404f868a016a023c07f02520334064820b01ca1fbc3e1806100fe013c307825f0b421bc40fa90310b5e0ec4012832d05ce4d844f9804711690336064820b00fe013c307825f0b4203346bf8025065a0b9c0fa9361216e40c445a89f281930324066c12900fd0326337804f019225d494689ce8193013c4bf833d01ca1fe43b9866f009e2f5494689bc80ff01fc05fc34700b501fe34a8061007e183c85f404f82de0cf402781fb03ea05bc030834f1afe31dc520947900b5013e0b7833d00c20d3c307825f0b42089c03f82e7009e00941969361213600fc2b6833d20620184325858f0d261fbc3e185af07623acc45a8c4c80ff0cf40308d7f1f721fbc3fc87c30ee63edc53a80bf178d013e1a7860f067a01841139031248a3ee401f860f0fde1fe43e187730b52162c03f80bf009e2f1205fc15120ad01fe01f8a73009f013c1d94073819207d4039833d0c1a018403f80bf069e193205fc07f019207d4039833d00c225fc4e4834b057e039422a87ee80ff01cc4c9833d0c1a03240fa85730e92256a039cae50c22112495089bb019207d433386af0f7e1dcc3f78073139626041de80e5135501ce3338c7117860afc538404d866a07447008037067a2fda020cdbb008208044938046808304a42a390b7001213140208073298e02fc7f7804d066a1a0c292404d80122984908804d19e901ce02080090252151c85b84c500fe1a0c34e86b100e5013609480470a8e0024262880f0bbe013417c812326ba1a0c03fd3bf066901362a38201144d01062a385df05f1002600482e7020a0104023868b098a07942a38a07239a05248e3917a808f151c8aa404182520104004810501b20b9c01291ff0b1601340e881f514fa011c700404d85ee0022023c03717ee34f4185404185ce471c47c4009825200242a382e7098a010427c872d078e47fc02381210b3a23d2023d0b7020a0b9c34584c523fe185c03f4041801242dc34584c50d6a01ca004c61702560d0c34584c5001201047df8bde8083013434582e7065647fc066800906861314292947f09e606d435b838317be466c82c931e80130b9c8ff804d0082050c08280d90d16166c07d947f0a5613cc2c0815d019a0cac1a88383001204a402381d114fa388c6f08e0f1bda037470b95430e51057617391ff0b3600c4a0841438d16131427a8524824313148ff84dd0242006a026c343020a0b9c34584c50292050c028847507ce00cc8cd956d051601348f8414382521a2c26280730af654243ab41179236550a039c07305b5041617391ff0c3608241a1949081b3036417385490d160cbc6768877022d03662a4868b128d01fe2cf8a2900e70074419404180820ba403f401b82921a2c00d8e0a808f1b7401bc39912cd006e0ae85470d1613440a485290316152c6bf800b007e109c29582ef005a0ec40c6832b003600dc51680470d56181432182b91fe6206c04c801909ce1eac3b9871d06fa05ec4e44047807e011c6d98018808f26140238996806f00fc5fb8d3d006e2614023c9c500c2495201bc03f255a36cc616401b82ba151c00d8027005e134401681490d160bbc29484270856062c0c6832b0222002c847818f04520a246bf81d11ab200fc29583fd020a0ec427d85850aee1eec9f68a2d1916118c230858b01b22cd440d8749006e2fdc69e8c7702ce07ec4c84037889231b417d8047006e01cc643829d218e359470884930e9901ce63687930e16377414e86c8806f0bec478815f02c2050c38486e500e6476c01b8d12831f0894443418d9afe06d462f9059056e190a0c5c15d084e1a2c26881490a520bbc017801b05ee400c4719137002646642e981b52142190c37d8f1720b10576017818b024611ba0adc90102b605720c5c01b09a20524177802f0d16062c80188e329be529a0c5c1490d16382c197906c831316342f287ca830707a4749828682bb31cc0ae8d688217319c328810a8187030406184b905ae4e8a0becab524be0f320a0c14100f21a3c652817d12ca4d3409484d50a6e0984305871682fb259465281290c0e050403c90bf0a6e0d2460c414182ea14ac34787f30282) (ReplayFast.packedGroup 6 0x1a40128003149e33b403f92f317de018e037806280ff000c52791fb191233b401290c9195201fc10d4069a3f633b486d8003149e0094186808117522b2c15f829300d2018c5f7861325e60a9a040c00300ff06b45f7806f808e2b0a034c2f31d81018e44d8ba917fe2b2c04b8b7680a325040e8891b1c0100b60fb93e302524b7a003c2e705f233b40038021800625041738ced05f2293c01280090252155c3f981d113ee0c4c0ad40078006250452780250ab24b7c67b89f728f60c4c1868ecb02b623fc07e81d503521ae409e40038006001c17e400380060cbc00380250aae1564094800903a20bdc8fd811d006e06b40164003800e0094028812709da00841299023242607447bb81130c2a04a40c2800280430084094800700a213b47e5855880a71a2c173908b01bd0086003805109da436c01280531f96155c010811880a7009463b800717ee17c40814051a982436a003c00700a21a2402980630626487a031c5950d120b9c97582e708ea13bc46c8dbb1b01014e028868905ce04246dd805280a301449f2800705ce3f2c0318a7d00d204a4859868b062e25b2034c00727ca3f2c03188fd05ce01a43458317114901a643793e511fa1f7c23a92af08b247c2031c10f00a202f4836812d0fbe13bc1ee93df029e1a2c28f93a501760c6a029c47517be5342016c037004f059c0238bf6800f001c344805305ce009c094812508ea0f92013cdbb00a2001c02982e725e621bc09184ef09b9001e00384f5000e0374013400780a6009c19793e505ce00943ef8007289e0c44186802d29a24f3c972865f046a01449bc872f220500b64c38129004a513c32f83a900a2048c5ef919b22360ea4407802527ca29f4957846b051607440ad93d502e5001e9f287df00a6009c19782e705f6018c19580810cb2001c01e93e518da00b496b8dbb00de4eb41d293cf14fa3a6441c8f131e5233dc6d88e611e5e0a7c4788069033a20642458fe080df21bc6039132805b04a46dd93e5004a25c41e58a7d0de2259c0e8815a800f00a4018802d02524f3c27b93e5004a29f40e8863b000d018e01382e7062a018c1148029006207b44c3802c80c7009c18a805127ca1f7c17380c701a2087c23a93ad17be00cc8af90df011a0454881405385ee009e173802500a61a2493f83250446513c17c85f700c6009c05285b10a2a3d9a031c2230d124f9417385f7004e029408c92d70aaa296477c402785ce3e040134053a7ca0b9c012806f064a44dc19086852896014c8cc81e11046031c06080d501f6422c031802f275a3d842ab850f12ce018403f406f85ce01bc34283271f9233b2037c2e705f20b9c7e483270d164f944118025289e429c18e80fb27aa342c478806f040a018c01793ad039a143c27a855480df009453e841900de04a40e640fba7ca05c453e8eeb1992103c5b24063827212ea016c02d003a018c97640dd865e156206cce8f0305032636289dd11f502de3038621016d0276101861327263adc1678640811f05a491d408d88b24f0a045cc4714e2085c5a440898cf6403a043c66b216101de2bc892e80bf0d2c0c4400782b6001c02f894100ee103c65b8938807b021c01e808906e60054064808b011a022401e8373011e0052043c03d01120dcc00a808701160234047c0e50fde1d6c06c4087807a02241b98015010e1f643f880e4810f00f40448373002a037445f808b011a021c04780e5020a1fba047c03d01120dcc00a859525e6175c01e8079011e02347fe825d1d5d021e01e808906e6005406e88bf010e185407d858b0c96194c0a387ef0eb60444979809d1dca531482941118112023479b888281f700f40448373002a037445f808f011a180c30f80fb02221fbc07241118112022c04681058eb644f444140fb807a02241b98cef00290376047808d223d022601e808900f23ee2044c8910fde1f0c3d187d701122a4c45c910b007a082c6bf81f528260184454860d021603748b388b1041e22fc26392bc811300f43f7808900c20094a0984d51afe081404389d102224f2c6e54089807a13543ad874100b600f401281ad03ea022407d884e8113022c044808d068e0d04138826b05ba184415c886b0d8e3c8a07dc08b011a1e1a06ec03d00c2021c045808f28260cb41738d7f040207d48b385a9117e162c344866501ba11ec6e740dd8d124dcc1d5803281930394884910a807b032401e88908193037442f884701920d340458089011a0afc07d810504de1aa40bb871b0ee2415a07dc0fb019104163a1876f20ad03ee0df882c8193032441a40dd807a224402d808b011a44f43b0871b068a232c064808b01121b0c41a91530ada05e206cd13d11090326465803d01b20cbc064808b011e022469c817f1b9d036602d80c911220da4045808f01120d5c6e9817f1a890336302914e819303ec04580d90b020414064885510f2219c1a3902f209e5412064c10506d2037406c855f0b0203ec0458089019a03241ab8d1104f64daa066c08b011a0334429410581ba03642af8685010e022c044811f065e0b9c6768d0f24163d4c7d340dd81b2157c045808d01ba04141978dc4820b21e4045808d06d2219c1af8dc681bb023404580d90abe2cd407d808700b60d5c3618dc7214e06d48a681d523ea3dba06cc08b0112023409080d901ba34b40c0889100b6)) (q (ReplayFast.packedGroup 6 0x3437890bd02de02ac07287ef0f461d6c0308125023e00fc00c814d28be203427084e7097a1954260934500b630441ea950b27de00d431287b4803740dc03d828c801b009c04d800d003e00c408282551499003634a802700c203943f787c3001a3edc0fa87d70c0e163c8fb83b10c02026c08294d5008e187440d80a90066045403d80a70d1e12cc6c6843b08ca3f9c1259097059e4d9425685870871003604d8695008e1a3c013806101ca1fb479f800d0036041401f80990fe2199c5498bd30f3e00fc07287ef0e32009c2d0810313e9006e04d8105004e187434a80470d1e018407287ed1e7e0034a6a881b003615dc03940ab80a2009a039c61d0966120200dc027040e07d407287f90ee61fbc3d187c300c20ec400d85ab0b5e050432886a900a2137c4f48959170e53bc5dd400d82660cb409282f71c263df4039956d0156187440d90410afe3114709816f07fa0bec22490ed09664ae4057800d0912121c36040af9aa633cc74a93fb04623a32006c0af27f60032057cd4718c6348c14f80e7017501ce70980ab0afe05bc1fe844921da12cc68c8e631cba4fec0574047804e03943f787c300c218741a181f51f6e231a00dc01b0259009e02380270416168404d807300c22a9c0858add025204144cc8ad11b462b52085c027041601cc07287ef0f461f0c030810b15262b52039c027041603943f787c300c23edc0fa8d7e804f009c0238129022601cc2d08667007e27ec3df41138fde039434a4027867a018403985a1008e2acc02d802728f101ce08980e50fde018404d80730d5a1aac3a4891d029a093c08c853d023a450455283b10c2a12cca3b843b21562ae208ec073123a046429e8749022603943f78061029a093c2bf87a30d5a049408f84e1097a438c9a2411980b6271c4e9411382262a12039c5a1013604140948072822f18342d3411385f61a52088c3b500b90416259853882071aac0288db881fb0b9c19688b4807700ec6fb40558006015207dc3b900b903b630695328097184c4d784b324020f4c0258285262d03862e785cd0d7253ca04ac079068e0252021c2d30d8e185c02140df89662e9499b407380e6300a06ec49f000502ee0ed82310e56439a057c489001902761a28a82812f259c02e800323f601b458e83691975017e0df8d9f240e3f3202ec003004a2e8c04e89d5164602bc02f834d06e6025c159805d0ed6250448d8fcc813b025c04e936a80bb025c017926929c20172057c0af012e00bc56040af80be3fb424e8bee80bf017c5f840a18cd2183c4b5405f80062c8c5f98621012e017c527802f17de179404e84b501420b4c5d140a58c1a46e202fc097005e293c0528bef015e017c0018a890bca028456440af804a02bc5f78aab014a293c5fd8188815f00bc04b40a58ada02748a7809681471a7435286830715027604e80970d6a511a04ec6b5012e4c74527809d004a2fbc3348bfb0c0a3f2c57d8369014a1f8c05187c7015e006405d82bf157a2b24a1b823d1c2902ee5558b9f174e07ec70a40af812e1ad498e80250d62328409489410716246c0e88df6814b05d495840a3813a2fbc334802517f618147aa86af15562e9c3a28b58813b1ad49648096813700940018014812f000c2ae80971596000c29180811665025e0128003149e2ea459483bd0ed61d6c5bb91cb17fd017601f87be805f1b0c4d08fcb01da00bc361805d013649d42508097212a162204dc05d1f9603b401786c30bba126484a809680bb3f2c076802f00ba1b0c30980d1036a06a49a7886900d1025e09a86c30c2612ec4ed93dc805f026c3618613013a174419988fb19aa36ec10680f10cb600bc6c0872f012d0276012809b9f961b0c309809d013601749e686c30c2603b405280af228e028c98a89da815f1b0c04d805d27ea029410282f712e21a942139306814b03b404d805d219249d2051c6c30c2616f421390628137184c361809b228e0bdc352409b8d8644fc30986c30c823f2c051864921d6026c2a5881f0a924c1c05282b50936184c057846904ad02be52788890a0d029617b8c888137184c36186411f96028c32490eb013600ae0158c8881371b0c30986490136109c04ec5bd0b6a1964a38409ba1d615440948025149e13c4097405d8c3644ec361861b0b2a027404d91d104120b04941805d2379026e361809d0c364a0c8a984732379025e22f92190ad50176407805d220102362f68eb7003a02bc09f40818d8e186c3ba86b680ff038494f406f8b821ea2034c09b0c81018e1e7809080a30cb49bb403d807a1b3a016c03d2649008601e86ca800f16546b383db0d12165408490db0b664dcc70d40038042001c001802d00063f2c5fa402d80c2009417b805080570bdc685402180063f2c05e8bef00c604a4003802d14fa01846dd81f725be1a24173889505ee28bc3d940078006293c0348ced23f600ac30b8021025202f42ac92df14fa27dc00391a91e6a0a1c31b88d6804301a430b802b23f633b40018a4f004a01bca08820329aa29f4010406f9282074408b402b80d2185c1a180031fda2fbc17391fb19da436c4a08a4f004a01fc0e8891b2a8600ac189822317be11bc2ac92df00dd01fe6768003149e04a42ac92df00fe088c4fb806117e901fe03486170686047c092891e80df52e40ad40638006293c012806280d3) (ReplayFast.packedGroup 6 0x24619a81d1006e37e46fd811f023601048758c7a80830cd40e880371bf900c6004802301ee099c17c8031001246ac55f40318b7200248d58029098a13e4a4893948053002426286b509ee13cc0188029061e02442cc91ab17bd00a601180f7005100c607b802309e63bec27b86b50b7613cc2be82f7004a47ec0e8813280530bdc01280970085008e24f802301ee0104094809b01ee003401480f70082010c0fd8034805303dc0948081001a02e42c681050082026409681868047151c4c4800981ba1a2c00484c5025604e48508d7f001a002409484c50d1604ac09c80a9098a002434580030256048c09c81050132009c0119345017219a409480810fd21f343cf87c501563acc1d89547005242340184139a14233b2057c04f00a102ae05c80ab015e010a055c0ab0aea00642bb8047017204b406740af8bca15b42bf857d00b6011c3068051015e0d1449941338a1e02ea076c89d2395023e04680ed0d02023c7d741098176074419a84f50a1d023627780ed011a36ec493810925ca12c427b8a6117d6158a046c08d024b003406dc1070085023602180ed26360f7449593df25e63d5c6dd8125011a04cc2ec863901b504ce0768dbb03c23e0476240db817a036c63c412581da4c6c01240ed81da02e409283d7001a04b62f28042824b03b405c810b008503b6092812d084e552409980ed178a179452040ed8cd212cc09481350bca296c7518c7701da25fa09ac669182227cc5698b7f01d904ce0178961025a109caa481250d86540c0178c39025f04dc17d8bc314e2022c1ad82ff0ea61db41de94cb15c904b6096812f003e29ca097c02f14e104b6017810b020e311a092cfcb024a00bc5a485e5143d049e50e85e5168504965a58fb30a9a000a038c3fd00e101ce1fe807280c30ff4030405d87de0172090c3f100b9047e1ff805c823b102402e411b880a017208cc40b00b9045e20b805c80d701ac02e411588460172089c41100b9043620f805c80db01b402e410b8bd60172083c5f100b9040e20a805c81ff100c02e40f9883a0172073c53b00b902de2f280b681cb00bc05e40ada3a2008a01ec05900790206040803f020a02b4012800300a200cc01b80f881b7009401b40d38cd62d445768bcb182e0d2c1ad881c811b03fc0a280bd03a501de01280770d8e185c58688a305a63c8c046400d801a312a05fc00d01b5025e0068096817700344b34083801a020a01bc00d006d008e00680228173003462740b5801a22f2057c00d139902b60068b94815700344c240a9801a116a053c00d11cd026e00682a08133003456b4095801a2c72040c00d254d01e600688cc80e700342a04061801a151202bc00d187d01460068bc8808f003460a4043801a29da01ac00d15d500ce0068b4e8063003451c4029801a2842013c00d18a1007e2f1805c802b08e4662400d804e007c00a800d01360cb41b7801305a9009e00f8129001a007c2ae81ad004e1a3c6dd821523e2081417a8bdf0d1a482a013c00d003e4c6c2ae401f801a1354018800d004e007c019866f013606b48898141240201e434987ef0f4600fc956860504264bbc8a483b1005220a45a24033801a007c2ca8027007e01e40188fb9217e1fbc3ad855d1ada084c182900c8063016c00f802700f20d1c54780299f721fb43a7866f06be0dac16e861f0275007e00f8027002a003426a89110061007e013803f002a003400f80810cde016c9738029189a0254573402980f22f9ca9c4027802a003403c868f00ae026a00ac015001a135401386b30ada00a4019867309aa04c2019c01501ca0bc433786a106ae084a014c4d5013615fc0254027801a135404d8029009600a400684d50136009c3a484d5002a4b9c3394027820e009a014ce37001a06b404d811f01e1003604d800d006600a408286f1248a0434019800d020a00a437894c3272e003488c80330052003408286f1248a530c22380d302d900360148035006600fc0068079132a42fa01ac033001a0dfa019c033001a3122019c00d005227c403c8fb90ff21dcc3f7866700b60d24a228c0f0066026c006866713e20d24a228c0f096601445e19055250200d2019c079001a157400a8b4909661b6a014c029001a01e4019804300b62f0c1a282e302fa011c0ba91d2808f00340948456806701dc00a40298052005436380330c0a3e6c5684033805200540198911016900ce01480150d8e36ec347800d00f2007c094803f08ae42fc891811b0fea1f4c01982f729a6230465a896c806700343478033068e05644158aec80672c141d08b96805304a401980e50fde1a3c006801f0cce00fc22b87bf15f227043638d7f28260cb408f9361041e230c4ee8ff1005223b42a9814f22563fdc425403381ca1fe43b9801f001a181456880330afe011c88e8264808f00345ea8ae480672e643058aa28063012c2ae401f8136003400f8a4114e2212426a8a09069629d43058a65004f148401f401f8d8e026c0068a710102240c5048a5b227e18442b680bf14c9003600f84c70d2a00c4306801f001a009c2d0806101ca00243f787c305ce04a437881f50b52459c2c5803322ee02b2019c01f0252003417b86f0806300c47dc87ef0f86003400f8c131f6e07d405c403180c21a5200fc69500c203943f787c3003e07d400c81171f6e0034609401f804e))) (q (q (ReplayFast.packedGroup 6 0x2d6990800281674b0400140afa2de000a056d227000502ae84a800281533eec00140a7a13e000a051cfaf0005026e2a5800281331a7400140978d0a000a04ac683000502463408002811b153400140858d86000a041c025179902060128bbe80f300945d54077804a2eb203ac02506d101c60128bc280c700940e84061804a24da02bc02512690156012893a80a700945e34051804a2d9a026c025148d012e0128b16809300945594047804a2c52021c69b0005010617b8000807b4c8c0014015804a005201dc0710c9e0182010c021024200f201bc00300121534018c055000100b6017802d000600940048bbf0a9a004c2e8810500621b0c887909f0cb613e48a983b104ca4a940198035006e04bc49b4037804a19a4aa380b70f8e248c3f14035804a2f12019c025148100c60018025020a2c3c50a85d1162e00042a680130d86427c58c91530bca0bdc05985e9150d00b60168033006206fc48a40338006153400980cc8063000c012834d0a9a004c08286c3213e454c0598be5165e074416c866c805b000c1a6854d005a3ea491b81bf11e24c0c01280030572000417b8167213e185c00d80d9191100b600180250b0200242a680130ba2041443f8163005a00c4950896117ee03cc9248fcc8063058c1ad834d0cd200c4019860d012d00ce4a581bf01d6016a018c573129606fc075898e805b30e46058573000619a4066867b06b60d34a99929f237206ec0df81c1052e1254413802c805f3f2c0014027a41e4c32012c00306660002011c003045a483432f916a802f03e407f8ce28017002c08a8103023a3362005c00b19be047c67440119e4a046c679400b822e046478c400180063f2c001801700460004017923b200e458c2a6865d1016002c6dd80c326ee035c8839033034e15e4042400b86d2000600b8025045a00040058031004a004453940238016171476885c5001647ec65d81131db1004600b85bf045a01d400b85bf045a002c00885bf002e202c31740178006008c15b81eb004e515c00b807514e5005e01181eb004e0aa400b8d0a804f0da4011c00301aa0344063800b0d86009c01888f10046286c5de40319db2084411982372aaa39148008eb0804f00042e48025a476000a011c00b007600c200bc0c90005002e00b8003002a1b141a883950392002c6dd8393004a00bc9908f8d05a2051422280c9036d002e0058017800600540129549000e15348ec87ff26ee0052005c579000600543628351072a43c40018015002e207c0058566802f000c00380150d8a0d441ca81c91b76009400b9321028a23ec06490f50865005e0018015002e19748ec401780060054362835107260e5417c827f030a459200ac0031f964e32009c0030d66028c35a86b3002619241ec8f7d086d004e00186b30d4a002402a821909ee10d2006d40b0bca2c22003c02f0007000c00a8007093e03740098009066a1fcc00b4003800e04a402d8003008e003433480630026014404080368007000c00381050249000e0098007020a0024001809506d2015476c40178026001c00485570081004e0038025020a127c0098d7f025201dc9228ba0802701dc01280070012004c24f93510095005609480068027001c0128105004e01dc24f81290102003433480b50136131c6dd81230b1e04ac5d08d4d078e0ebc21d9135006a093402d400b81a23e7a003c017000e002c40480231afe002c05d92910aa602fc6c740078086005c01186c7000e230400080130016154c4ee801512d9004e0058808800f002c404800b004600fc03b8019006a010c02b8007097e00349b084e10f4e1f1c74b80fd0171001e0118025001601e43638613040a03c4003810f257e02ec2a989dd12da0054077400b9b76002c011802500ee004c6bf941305ce4d843458f9302960c8c0f3836300a632d40a280c326b5004e009800b004601dc36388c1000200cc8838be9010500ce01186c7118200cca698cb48067008c36388c101060002009c2f917d200ca005c023004a002c00991130067020c02440178032005c011832d0176015c0198077006a00fc335804d00b60d1ca118b1e810f07ec0764017804601dc1968027006a016c019801706be472c33d82dd01721d743af87530faa0c041088bf90bb255ec006404b801a02e401a805b0066020c021835f05ba0c0407a8e968047016c048804b001a008c00c404b96661754046804b0005008e0438091007e013401183b101f60144023866b096636b401bc0370139008e05780270cd600fc02687bf00464c643b5809900a1021e013805101221124046800d009a0d1449e80870f8e1dcc70f94370133415411e8042811b185c0464097a9fa016a048c0910cd60062048c0a7007e016c02687bf0ed600d40218bd500a1023610182090baa0b6a026c04d008e018e3048026809b01340068607004d0136013860b009a018c0258003166600d2025c3d32536012a031c0e50afe255406f404d80ee0094488804a8083074401b8dfe8053041c98c40238196009a004c02301ee00a400680db01ee00a40118009004a04a402640319fde514a014c02301ee00242628029006202f403184f505ee00940e880371c0237fc046810d0081018e05e84f9004a0242018c1290062008c07b800900c647ec012810880c7184c031802301ee241c01280ad17bd) (ReplayFast.packedGroup 6 0x56000800d8066026c002c007007e00bc4788009001629c450f8a6b2446017c408897f2966005c50440038006028c04b80a700ea030c6694003800e028c04b8cf70006003466940038146025c03a4001800200bc06d8007001200cc00180fb00d6018430a80450061000e0198007000647ec00280b500763334782806d020e0182002c033007e001c018806100aa035c0144001800647ec017801f00020014003803b002a03c49ef892b00de276c01088f1009a333470181571fde3652010c00323f600bc1cb8ec5045d001601780070c2a00fc01080450012009406480bf000a031c036809e804b001c004866b007e00bc01288f10f4a02e4005901b146e48cc33d8a1e804b001c004866b004200fc01880d7004a033406880fb020e236a012c03f2a2a406a00fc02f003e009406180070c2a01144b18031144628d44c1800b0cf6549a018c007000647ec036803100c6041c0668c7c804b00240178615004a032433b80230196011440b87a50ee602f41bc4031800647ec02140258216001c00191fb005e00640128f710086245a012c615005e03ec01280bf00da039c01f809f016a031a012c58d021600640118677005e1af40228811102617e43e187d10126461c2d5401f801200948fd802f000e00ec00f80c9001a02fc002806d19bd007e003803b0006007c085803101f63c12018c10b003200ec00191fb005e245c598806d0222333200fc0070076000c017804d00463c1c9308f051d02007c0454025805e030c0188025144628d452f80070cd6002c33d83450ade029453c4031805e030c00191fb009e00dc003806d006200ec02e8ccc809f00bc061800323f619ac003803b009e333403689691232253c005867b0c1a15bc039c05b068a46e2027c111009d01be04880ee800b001405b406b800a01da034c00501b900fe002803e80bb00141db4059800a130a028c085262d013e0028bda809b00146c24049810a506a022c0851ea100ee00283e2806f00144ab4031800a30ba016c005167500960028a6680430014295852d012a028a00cc023042e0d6c911889f1026194c36a4013800a0064298808080130064002c02f01b600240188009005a020404280a9011a30ec002805b16820d14010808902c621fc5c28036800b00b403a808d0026021400484d70132196c27c9291004a023c21480451e26367466b8e0700e6038c0c887b100761c0c002402d804a00b201bc00926b600c2016c075001200dc018929100922e14094900b005a1a6446f4049801200dc948807509d1002e042804f0046002c02486150c2e01344b48a7901a630bc00480ed18750136024800b009e008c334804d00a204a401689f280a301d401f802300b200d2026c6170099012630f8023009e002c024404d806217148fd8009018629cc00c80fb020e013466b8f05046210647284049988e016c01a8049010a20c2024c3450cd2021401f807f0c0e3132005c04f0c3e029c01b807500a201240058669007e016630b860506b619ec011861f00b6036404e94190fd2407ca7e82b901d21d3c81284950336190c42e87270432084411782988093014430f80a7006e013c00c805300b600cc00586150c2e01e402483bb010d002e042800b016601a2005c0850c820b3c0054051814e00dc0278f7100e200fc042861f1892016c00c82dd068a19ac8ce8ae50c2e190415c929f0bea38ea027cb49143e187c0118b4b01b6029c01b803f010a013c32082b9008e19a45a6805b0c0e5062027c03f0c2e011c0508a8e804700bc3108b4d004318842df82fb0042008c2e291fb0066085c08580e5009b3a1c7498e8f072d010e0368cd680470084310800701060134334858d042e179417d805101ca0b740114021808618843138a7506b619dc98183bd0e72085c15f876d0e6a1d4c3e88f8305fe0b7c1708059033e01bc121824701c207e4286804f00da01ac02e8020809f00f4027406f877a1db43a9821706b60bfc39c8007010a042c055804f026e2582027c0071881010e027806f06b60bec310807d010a185c021407d8c3e283c33482fb0b7e085c2f2807d0c0a185456a890b2656033c4cc812915b901f6042941b0c8218fc743810101a901be003862115de0d6c042861705f6010e2df941b00ea01ba011c2fb0cee0c043a887550fca1f4c25e85cd0046020428484bf09fa00449488db0804702bc2c08532800700bc2e24001805e000400180a700c6037c021800b0c6245c2005c0910045000e00080a70086037c0799197292e00bc00080a70016037c0799197000e3d1400080ad000602445f483eb0865002e00080a70006001c021807d0d6e18541f1800a81e700040538063008606148a940f181e203cc081811719ad03ce66880f91e1d03c67808ccd022a3c12077c49b0047008c2ec4011811a0062005c00b0021005e2bc80ba802303bc00b801081df336c78e81131e2902de05b80fb1ee101de00c80fb022201da012c12900c50036012800c81a7009406940ed804a04ba075c02502690396012903480d3009403440df804a2ef206ec02502c9000e0b4800281b700949c640d9804a04c206bc02511a90356012918081a3009469e40cd804a2fda065c02516dd03260128b08818f00944cf40c3804a2c1a05fc025121d02f60128c768177511c00140b9804a326205bc02516d9)) (q (ReplayFast.packedGroup 5 0x10ac01e802f004200940be801b01b21fa479f9381000e0004002817d014e0044335803f0a5619e425f893127a646e2002c001002e00f40068005003a002401780230052179401d8019168100360008005003a002401e800d0053001c00f400d801a005c0148021000a0074004803f005e179400c89a9165e0eec04f4005800200f40024017800e00bc6238b4b002e00840754017800e29cc01f8c47005e030c050801715cd00a6000803d0025006e00080030432185c028801a8043000c00090370159003e01e8000801b0194001c009000200ac0078025001a00bc014803d007200ac0018021001e00340338025005e00a401d802d169a26a4303892c805b12fc33c80290cd2003c053852b06b604dc02f922313ea2044409858f0f461f5c3f28511296a17ec16f82e1060d00ae0008021005e00a4334803d0012020433c84bf00850036000800d014d00a601080090002001c01e8a7100e2007e01b8c38801f0004003800f003e00f461d8009188e00d40178025169600ec02f89f2804b001c012401f92c6003e007801d803e23c2007c001000e00bc014803d003a003c2f28127009600dc016400f8002003c01e802f2522000c00e8023006200cc118802b008227ba015c01d0046018c0208185005643b46544033800200f474d8e6d0066360c0ab8ded018a018a019c02f252100c615c802a80530004003802f0cee000c01e801d005200240348081097e01c4013c58d004d00a610b802324460d6c00c8813102e09043a9877305fe055c1bd401d800200f40028032801f000401e802f004646a47498e8f045608b4930804926da02b400e80c1001e185c05889511a062822001c001007a000a00fc9630062015a001c003002714ac05380090026007c29888f10062258a00fc007002600bc29580a7187229ac61d80291681004e00980568007001c00080030136008400f800900d202040178679097e01c4021c04700a6163c013c0db00b60b7432b94f0803f000400180110002001c001809b004e30e40178001000e009c00f80030136002c01ccb410072488c5708811187a181c401801713d9009e0038021003e00dc017800b0076009c02189a9244620443d180bb296a15dc4ec4043800e008400f8037007e00bc005803b00c612fc1a681bf013e35842d18c84804f00fc0178043069a017c0df8027151d010e4d48039132500ee003802f002e00ec30789fa8077005c33c866b007e036c06c91b8806f001c017800b169200e402f8ae5002e27c2010c02100ad00c6003802f12c22454014c5e500310096017800a8043001c017800b00b200fc48a80bf2a2a19ec039401f8006) (q (ReplayFast.packedGroup 2 0x1c4023800f002602040a98137001a10b42158021001601e4a5a844b0f4e1f542fd8052801b001c0048005001a00bc0238057001e020425f867b00e2029c0138034802301ec001400d800a001c0344005800a029c00a8001000e00140538011007a003400f8960801b000c0008007000a029c008866b007e) (ReplayFast.packedGroup 0 0x40018007005e0024008800500ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31464 : (runProg 6 (evenMask 217) (s31464,get4 s31464 0) p31464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h74 h76 h84 h90 h93 h94 h99 h109 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z895 90),(R Z5061 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1820,(R (R Z5710 u48 48) u112 112),Z1820,Z1820⟩,⟨(R Z2744 u61 61),(R (R Z7451 u28 28) u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4396 u48 48) u93 93) u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1118,(R Z5185 u84 84),Z1118,Z1118⟩,⟨Z1976,(R Z6786 u99 99),Z1976,Z1976⟩,⟨(R u121 Z3046 121),Z7597,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4774 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R Z5422 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2196,Z6905,Z2196,Z2196⟩,⟨Z3390,Z7771,Z3390,Z3390⟩⟩,⟨⟨Z687,(R Z4915 u84 84),Z687,Z687⟩,⟨Z1638,(R Z5540 u93 93),Z1638,Z1638⟩,⟨Z2401,Z7224,Z2401,Z2401⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3997 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z956,(R Z5096 u84 84),Z956,Z956⟩,⟨Z1836,(R (R Z5754 u48 48) u112 112),Z1836,Z1836⟩,⟨(R u63 Z2836 63),(R Z7486 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z270,Z4506,Z270,Z270⟩,⟨(R u7 Z1148 7),(R (R (R Z5228 u48 48) u93 93) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z6811 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3120 u122 122),(R Z7641 u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4816 u76 76) u93 93),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1388,Z5445,Z1388,Z1388⟩,⟨(R Z2237 u99 99),Z6968,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3471,(R Z7819 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z725 7),Z4954,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),Z5588,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,Z7268,Z2560,Z2560⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4154 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R (R (R Z5120 u48 48) u84 84) u112 112),Z989,Z989⟩,⟨(R u109 Z1899 109),(R Z5803 u117 117),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z7520 u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4657 u48 48) u112 112) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1196,Z5249,Z1196,Z1196⟩,⟨(R u57 Z2093 57),(R Z6842 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7703 u116 116),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z518,(R (R (R Z4842 u48 48) u76 76) u112 112),Z518,Z518⟩,⟨(R Z1472 u61 61),(R (R Z5474 u48 48) u112 112),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2263 u48 48),Z7001,(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3528⟩,⟨⟨Z772,Z4979,Z772,Z772⟩,⟨Z1735,Z5623,Z1735,Z1735⟩,⟨Z2619,Z7323,Z2619,Z2619⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4228 u48 48) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R (R Z5144 u84 84) u117 117),Z1077,Z1077⟩,⟨Z1956,Z6727,Z1956,Z1956⟩,⟨(R u121 Z2962 121),(R Z7562 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4745 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1251 57),(R (R Z5278 u48 48) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2159 u10 10),Z6862,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3352,(R Z7744 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R (R Z4883 u48 48) u76 76) u112 112),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1574,(R (R (R Z5514 u48 48) u93 93) u112 112),Z1574,Z1574⟩,⟨(R u109 Z2339 109),(R Z7192 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3595⟩,⟨⟨(R u65 Z840 65),Z5010,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,Z5666,Z1758,Z1758⟩,⟨Z2668,(R Z7409 u116 116),Z2668,Z2668⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z908 90),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1824,Z5715,Z1824,Z1824⟩,⟨(R u62 Z2780 62),(R Z7461 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4422,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),Z5210,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),Z6793,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),Z7608,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4779 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1368,(R (R Z5427 u93 93) u117 117),Z1368,Z1368⟩,⟨Z2204,Z6916,Z2204,Z2204⟩,⟨Z3427,(R Z7778 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u74 Z696 74),Z4924,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1649,(R Z5549 u93 93),Z1649,Z1649⟩,⟨(R (R Z2452 u112 112) u127 127),Z7239,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4014 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R Z5102 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1857,(R (R Z5769 u48 48) u112 112),Z1857,Z1857⟩,⟨(R Z2848 u56 56),(R Z7491 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z292,(R Z4539 u117 117),Z292,Z292⟩,⟨(R u71 Z1163 71),(R Z5233 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6817,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u62 Z3191 62),Z7652,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1392,Z5452,Z1392,Z1392⟩,⟨(R Z2241 u99 99),(R Z6975 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3491,(R (R Z7828 u99 99) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4959 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),Z5596,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2582,(R (R Z7276 u99 99) u116 116),Z2582,Z2582⟩,Z3713⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z4164 u48 48) u84 84) u112 112),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z996 u28 28),(R Z5127 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1924,(R (R (R Z5839 u48 48) u112 112) u117 117),Z1924,Z1924⟩,⟨(R u120 (R Z2930 u116 116) 120),Z7531,(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4666 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u56 56),(R Z5254 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2117 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R (R Z7716 u99 99) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z535,(R Z4850 u76 76),Z535,Z535⟩,⟨(R u62 Z1510 62),(R (R Z5488 u48 48) u112 112),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2271,Z7008,Z2271,Z2271⟩,Z3546⟩,⟨⟨Z787,(R (R Z4984 u48 48) u112 112),Z787,Z787⟩,⟨Z1741,(R (R Z5636 u48 48) u112 112),Z1741,Z1741⟩,⟨Z2633,Z7340,Z2633,Z2633⟩,Z3782⟩⟩,⟨⟨⟨Z159,Z4320,Z159,Z159⟩,⟨Z1088,(R (R Z5153 u84 84) u117 117),Z1088,Z1088⟩,⟨Z1961,Z6755,Z1961,Z1961⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7579,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4755 u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5294 u48 48) u112 112) u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2164,(R (R Z6867 u99 99) u116 116),Z2164,Z2164⟩,⟨Z3359,(R (R Z7751 u28 28) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u109 Z629 109),(R Z4889 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5519 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7200 u116 116),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3614⟩,⟨⟨(R u65 Z849 65),(R Z5017 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,(R (R Z5673 u48 48) u112 112),Z1762,Z1762⟩,⟨Z2675,Z7418,Z2675,Z2675⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5071 u84 84),Z917,Z917⟩,⟨Z1828,(R (R Z5733 u48 48) u112 112),Z1828,Z1828⟩,⟨(R u62 Z2792 62),(R Z7469 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4443 u48 48) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z5216,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z6799 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3092 u64 64),(R (R Z7616 u99 99) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4800 u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1374,Z5433,Z1374,Z1374⟩,⟨Z2213,Z6923,Z2213,Z2213⟩,⟨Z3439,Z7791,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z710 7),Z4928,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1653 u94 94),(R (R (R Z5567 u48 48) u93 93) u112 112),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2516 57),(R Z7254 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4030 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,(R (R (R (R Z5108 u48 48) u84 84) u93 93) u112 112),Z973,Z973⟩,⟨(R Z1866 u99 99),(R Z5775 u117 117),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u120 Z2907 120),Z7500,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z296,(R Z4575 u117 117),Z296,Z296⟩,⟨(R u71 Z1171 71),Z5238,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2062 120),Z6830,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 Z3201 126),(R Z7688 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z496,(R Z4828 u76 76),Z496,Z496⟩,⟨Z1427,Z5458,Z1427,Z1427⟩,⟨Z2246,Z6983,Z2246,Z2246⟩,⟨Z3505,(R Z7844 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z4967 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R Z5604 u117 117),Z1712,Z1712⟩,⟨Z2596,(R Z7288 u116 116),Z2596,Z2596⟩,Z3725⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4196,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1044,(R Z5132 u84 84),Z1044,Z1044⟩,⟨Z1931,(R (R (R Z5848 u48 48) u112 112) u117 117),Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z7537 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4716 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),Z5262,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2125 121),Z6851,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,(R (R Z7734 u28 28) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R Z543 u76 76),(R Z4857 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1553,Z5494,Z1553,Z1553⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7021 u99 99),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3574⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z4989,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1749,Z5645,Z1749,Z1749⟩,⟨Z2652,(R Z7363 u99 99),Z2652,Z2652⟩,Z3787⟩⟩,⟨⟨⟨Z163,(R (R Z4342 u48 48) u112 112),Z163,Z163⟩,⟨Z1101,(R (R (R Z5172 u48 48) u84 84) u112 112),Z1101,Z1101⟩,⟨Z1966,Z6761,Z1966,Z1966⟩,⟨(R u57 Z3020 57),(R Z7589 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1316 90),Z5301,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2173,Z6875,Z2173,Z2173⟩,⟨Z3376,(R Z7759 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z4906 u84 84),Z654,Z654⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5525 u48 48) u93 93) u112 112),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2367 62),Z7206,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3618⟩,⟨⟨(R u65 Z856 65),(R (R Z5036 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,(R (R Z5688 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2682,Z7430,Z2682,Z2682⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3947 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,(R Z5091 u84 84),Z938,Z938⟩,⟨Z1832,(R Z5739 u117 117),Z1832,Z1832⟩,⟨(R u126 Z2815 126),(R Z7481 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z247,Z4478,Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5223 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z6807,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3107,(R Z7628 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z427 65),(R Z4808 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z5438,Z1379,Z1379⟩,⟨Z2225,(R Z6957 u116 116),Z2225,Z2225⟩,⟨Z3452,(R (R Z7801 u99 99) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),(R Z4933 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1658 u94 94),(R (R Z5573 u93 93) u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2542 121),Z7261,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R (R Z5113 u84 84) u93 93),Z980,Z980⟩,⟨(R Z1870 u116 116),(R (R Z5796 u48 48) u112 112),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 Z2914 120),(R Z7510 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4651 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5243 u117 117),Z1182,Z1182⟩,⟨(R u120 Z2075 120),Z6838,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u63 Z3231 63),Z7697,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z509,(R Z4833 u76 76),Z509,Z509⟩,⟨Z1461,(R (R Z5466 u48 48) u112 112),Z1461,Z1461⟩,⟨Z2256,(R Z6995 u28 28),Z2256,Z2256⟩,Z3515⟩,⟨⟨Z758,(R Z4973 u93 93),Z758,Z758⟩,⟨Z1726,Z5612,Z1726,Z1726⟩,⟨(R (R Z2610 u116 116) u122 122),Z7298,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4208,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5139 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1951,Z6041,Z1951,Z1951⟩,⟨(R u121 Z2955 121),(R Z7551 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4739 u76 76),Z334,Z334⟩,⟨(R Z1229 u84 84),Z5268,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2137,(R Z6856 u99 99),Z2137,Z2137⟩,⟨Z3337,(R (R Z7739 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z553,(R (R Z4864 u76 76) u117 117),Z553,Z553⟩,⟨Z1558,(R Z5509 u93 93),Z1558,Z1558⟩,⟨(R (R Z2294 u76 76) u112 112),Z7173,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3589⟩,⟨⟨Z811,(R (R Z5005 u48 48) u112 112),Z811,Z811⟩,⟨Z1753,Z5657,Z1753,Z1753⟩,⟨(R (R Z2662 u99 99) u116 116),Z7398,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3805⟩⟩,⟨⟨⟨Z180,(R Z4371 u93 93),Z180,Z180⟩,⟨Z1108,(R Z5178 u84 84),Z1108,Z1108⟩,⟨Z1972,Z6782,Z1972,Z1972⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7593 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4770 u76 76) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5418 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),(R Z6881 u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3384,(R (R Z7764 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z677 u10 10),(R Z4910 u84 84),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5535 u48 48) u93 93) u112 112),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7217 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3633⟩,⟨⟨Z876,(R Z5043 u117 117),Z876,Z876⟩,⟨Z1790,(R Z5694 u117 117),Z1790,Z1790⟩,⟨Z2735,(R Z7445 u28 28),Z2735,Z2735⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R Z5062 u84 84),Z897,Z897⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨(R Z2745 u61 61),Z7453,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4399 u93 93),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1121,(R (R Z5188 u84 84) u117 117),Z1121,Z1121⟩,⟨(R u7 Z1981 7),Z6790,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3047 121),(R Z7598 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z386,(R Z4775 u76 76),Z386,Z386⟩,⟨(R Z1364 u28 28),(R (R (R Z5424 u48 48) u93 93) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2198,Z6906,Z2198,Z2198⟩,⟨Z3422,Z7772,Z3422,Z3422⟩⟩,⟨⟨(R u74 Z689 74),(R Z4916 u84 84),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1639,(R (R (R Z5544 u48 48) u93 93) u112 112),Z1639,Z1639⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z7225 u116 116),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4000 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R Z5097 u84 84),Z958,Z958⟩,⟨Z1837,(R Z5757 u117 117),Z1837,Z1837⟩,⟨(R u63 Z2840 63),(R Z7488 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z287,(R (R Z4526 u48 48) u112 112),Z287,Z287⟩,⟨(R u7 Z1149 7),(R Z5229 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z6814,Z2030,Z2030⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7643 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4817 u76 76) u93 93),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1389,(R (R Z5447 u48 48) u112 112),Z1389,Z1389⟩,⟨Z2238,(R Z6969 u116 116),Z2238,Z2238⟩,⟨Z3472,(R Z7823 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z733 71),Z4955,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R (R Z5591 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2572,(R Z7273 u99 99),Z2572,Z2572⟩,Z3708⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z4161 u48 48) u84 84) u112 112),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z992 u28 28),(R Z5121 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u109 Z1902 109),Z5805,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u120 (R Z2927 u116 116) 120),Z7521,(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4658 u48 48) u112 112) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1199,(R (R Z5251 u48 48) u112 112),Z1199,Z1199⟩,⟨(R Z2105 u45 45),(R Z6843 u28 28),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7708,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z519,(R Z4844 u76 76),Z519,Z519⟩,⟨(R Z1473 u61 61),Z5475,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2264 u48 48),(R Z7002 u99 99),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3531⟩,⟨⟨Z779,Z4980,Z779,Z779⟩,⟨Z1736,(R (R Z5632 u48 48) u112 112),Z1736,Z1736⟩,⟨Z2620,Z7329,Z2620,Z2620⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4248,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R (R (R Z5150 u48 48) u84 84) u112 112),Z1079,Z1079⟩,⟨Z1957,(R Z6729 u116 116),Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z7566 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4749 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1253 57),Z5283,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2160 u10 10),(R Z6864 u99 99),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z3353,(R (R Z7746 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z599,(R (R (R Z4884 u48 48) u76 76) u112 112),Z599,Z599⟩,⟨Z1584,(R Z5515 u93 93),Z1584,Z1584⟩,⟨(R (R u109 Z2342 109) u125 125),Z7193,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3596⟩,⟨⟨(R u65 Z843 65),(R (R Z5014 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1759,Z5667,Z1759,Z1759⟩,⟨Z2669,Z7410,Z2669,Z2669⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5067 u84 84),Z909,Z909⟩,⟨Z1825,(R (R Z5718 u48 48) u112 112),Z1825,Z1825⟩,⟨(R u62 Z2781 62),Z7463,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4432,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),Z5211,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),Z6795,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3060 121),(R Z7613 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4780 u76 76) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1370,(R Z5429 u93 93),Z1370,Z1370⟩,⟨Z2206,Z6918,Z2206,Z2206⟩,⟨Z3428,(R Z7779 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R Z702 u94 94),Z4925,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1650,(R (R (R Z5552 u48 48) u93 93) u112 112),Z1650,Z1650⟩,⟨Z2507,(R Z7248 u28 28),Z2507,Z2507⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4022 u48 48) u76 76) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R Z5103 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1859,(R (R (R Z5770 u48 48) u112 112) u117 117),Z1859,Z1859⟩,⟨(R u120 Z2857 120),Z7492,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z293,Z4554,Z293,Z293⟩,⟨(R u71 Z1165 71),Z5235,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6819 u28 28),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u62 Z3192 62),(R Z7653 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4824 u76 76) u93 93),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1393,Z5454,Z1393,Z1393⟩,⟨Z2242,Z6978,Z2242,Z2242⟩,⟨Z3498,(R (R Z7830 u99 99) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),Z4960,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R (R Z5601 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2584,Z7283,Z2584,Z2584⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4170 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5128 u84 84),Z1023,Z1023⟩,⟨Z1925,(R (R Z5841 u48 48) u112 112),Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R Z7532 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4667 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1208 u56 56),Z5256,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u121 Z2119 121),(R Z6847 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,(R Z7728 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z538,(R (R (R Z4852 u48 48) u76 76) u112 112),Z538,Z538⟩,⟨(R u62 Z1515 62),(R (R Z5489 u48 48) u112 112),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2276,Z7012,Z2276,Z2276⟩,Z3547⟩,⟨⟨Z798,Z4985,Z798,Z798⟩,⟨Z1743,Z5638,Z1743,Z1743⟩,⟨Z2635,(R Z7341 u116 116),Z2635,Z2635⟩,Z3783⟩⟩,⟨⟨⟨Z160,Z4327,Z160,Z160⟩,⟨Z1097,(R (R (R Z5158 u48 48) u84 84) u112 112),Z1097,Z1097⟩,⟨Z1962,Z6756,Z1962,Z1962⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7584,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4756 u76 76) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5296 u48 48) u112 112),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u74 Z2166 74),(R Z6868 u99 99),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3372,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4890 u76 76) u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5521 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7202,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3615⟩,⟨⟨(R u65 Z851 65),Z5019,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z5674,Z1763,Z1763⟩,⟨Z2676,Z7420,Z2676,Z2676⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,(R (R Z5088 u84 84) u93 93),Z919,Z919⟩,⟨Z1829,(R (R (R Z5734 u48 48) u112 112) u117 117),Z1829,Z1829⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7470 u99 99),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4464,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5218 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6802,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7623,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4801 u76 76),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1375,Z5434,Z1375,Z1375⟩,⟨Z2219,Z6932,Z2219,Z2219⟩,⟨Z3441,(R Z7792 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4930 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u94 94),(R (R (R (R Z5568 u48 48) u93 93) u112 112) u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2518 57),(R (R Z7255 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4094 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z974,(R (R Z5109 u84 84) u93 93),Z974,Z974⟩,⟨(R (R Z1867 u99 99) u116 116),Z5777,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u120 Z2908 120),Z7501,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z297,(R (R Z4594 u48 48) u112 112),Z297,Z297⟩,⟨(R u71 Z1172 71),(R (R Z5240 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2068 120),Z6831,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 Z3202 126),(R (R Z7690 u28 28) u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z499,(R Z4829 u76 76),Z499,Z499⟩,⟨(R u90 Z1433 90),Z5459,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2250,Z6988,Z2250,Z2250⟩,⟨Z3509,(R Z7849 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z749 71),(R Z4968 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1720,Z5608,Z1720,Z1720⟩,⟨Z2605,(R Z7290 u116 116),Z2605,Z2605⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4199 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R Z5133 u84 84),Z1046,Z1046⟩,⟨Z1937,(R Z5853 u117 117),Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z7542,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4734 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1223 120),Z5263,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6852,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3327,(R Z7736 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4861 u48 48) u76 76) u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1554,(R Z5495 u117 117),Z1554,Z1554⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7029 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3575⟩,⟨⟨(R Z808 u112 112),Z4992,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1750,(R Z5648 u117 117),Z1750,Z1750⟩,⟨Z2657,Z7364,Z2657,Z2657⟩,Z3789⟩⟩,⟨⟨⟨Z164,(R (R Z4343 u48 48) u112 112),Z164,Z164⟩,⟨Z1102,(R (R (R Z5173 u48 48) u84 84) u112 112),Z1102,Z1102⟩,⟨Z1968,(R Z6762 u116 116),Z1968,Z1968⟩,⟨(R u57 Z3021 57),(R (R Z7590 u28 28) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4762 u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5303 u117 117),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u74 Z2175 74),(R Z6876 u116 116),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3378,(R Z7760 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z667,(R (R Z4907 u84 84) u93 93),Z667,Z667⟩,⟨Z1606,(R Z5526 u93 93),Z1606,Z1606⟩,⟨(R u62 Z2368 62),(R Z7213 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3619⟩,⟨⟨Z859,(R (R Z5037 u48 48) u112 112),Z859,Z859⟩,⟨Z1773,(R (R (R Z5689 u48 48) u112 112) u117 117),Z1773,Z1773⟩,⟨Z2686,Z7440,Z2686,Z2686⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3978 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R Z5092 u84 84),Z940,Z940⟩,⟨Z1833,Z5741,Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z7483,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z267,(R (R Z4486 u48 48) u112 112),Z267,Z267⟩,⟨(R u7 Z1143 7),(R Z5224 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R Z6808 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3116,(R Z7632 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z428 65),(R Z4811 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R Z5439 u117 117),Z1381,Z1381⟩,⟨Z2228,Z6959,Z2228,Z2228⟩,⟨Z3456,Z7808,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z720 7),Z4935,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5575 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z7262,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4130 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,(R Z5115 u84 84),Z982,Z982⟩,⟨Z1871,(R (R Z5797 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u120 Z2920 120),(R Z7512 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4652 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1184,Z5245,Z1184,Z1184⟩,⟨(R Z2078 u112 112),(R Z6839 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7698 u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4834 u76 76) u117 117),Z512,Z512⟩,⟨(R Z1469 u61 61),Z5467,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2257,(R Z6996 u28 28),Z2257,Z2257⟩,Z3522⟩,⟨⟨Z761,(R Z4974 u93 93),Z761,Z761⟩,⟨Z1729,(R Z5613 u117 117),Z1729,Z1729⟩,⟨(R Z2611 u122 122),Z7308,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4225 u48 48) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5141 u48 48) u84 84) u112 112),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1952,(R Z6441 u116 116),Z1952,Z1952⟩,⟨(R u121 Z2956 121),Z7557,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4741 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5270 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2141,Z6858,Z2141,Z2141⟩,⟨Z3339,(R Z7740 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z555,(R Z4866 u76 76),Z555,Z555⟩,⟨(R u63 Z1560 63),(R Z5510 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u109 Z2328 109),Z7175,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3591⟩,⟨⟨(R u1 Z814 1),Z5006,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,Z5658,Z1754,Z1754⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7401 u28 28),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4380 u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1112,(R (R Z5179 u84 84) u117 117),Z1112,Z1112⟩,⟨Z1973,(R Z6783 u28 28),Z1973,Z1973⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7594 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4771 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R Z5419 u93 93),Z1341,Z1341⟩,⟨Z2189,(R Z6883 u116 116),Z2189,Z2189⟩,⟨Z3385,(R (R Z7766 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z678 u10 10),(R Z4911 u84 84),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5536 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),Z7218,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3635⟩,⟨⟨Z877,(R Z5058 u84 84),Z877,Z877⟩,⟨Z1791,Z5696,Z1791,Z1791⟩,⟨(R Z2740 u61 61),(R (R Z7446 u28 28) u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z899 90),(R Z5063 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨Z2772,Z7457,Z2772,Z2772⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4407 u93 93) u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z5208 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1984 7),(R Z6791 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),Z7600,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R (R (R Z4777 u48 48) u76 76) u112 112),Z387,Z387⟩,⟨(R Z1365 u28 28),(R Z5425 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2200,Z6909,Z2200,Z2200⟩,⟨Z3424,(R Z7774 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u74 Z691 74),Z4922,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1640,(R Z5545 u93 93),Z1640,Z1640⟩,⟨(R u109 Z2438 109),Z7227,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4002 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R (R Z5098 u84 84) u117 117),Z961,Z961⟩,⟨Z1838,Z5759,Z1838,Z1838⟩,⟨(R u63 Z2842 63),Z7489,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z288,(R (R Z4528 u48 48) u112 112),Z288,Z288⟩,⟨(R u71 Z1158 71),(R Z5230 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2052 u48 48),Z6815,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7648 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1390,Z5448,Z1390,Z1390⟩,⟨(R Z2239 u99 99),(R Z6972 u28 28),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3475,(R (R Z7825 u99 99) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z736 71),Z4956,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z5592,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z7274 u99 99),Z2576,Z2576⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z994 u28 28),(R Z5122 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u109 Z1908 109),(R Z5812 u117 117),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u120 Z2928 120),(R Z7522 u28 28),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4659 u48 48) u112 112) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,Z5252,Z1203,Z1203⟩,⟨(R u121 Z2112 121),(R Z6844 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3303 126),(R Z7713 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z531,(R (R Z4845 u76 76) u117 117),Z531,Z531⟩,⟨(R u62 Z1504 62),(R Z5477 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2266,Z7003,Z2266,Z2266⟩,Z3534⟩,⟨⟨(R Z780 u48 48),Z4981,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1739,(R (R Z5633 u48 48) u112 112),Z1739,Z1739⟩,⟨Z2623,(R Z7333 u28 28),Z2623,Z2623⟩,Z3778⟩⟩,⟨⟨⟨Z141,(R Z4315 u93 93),Z141,Z141⟩,⟨Z1080,(R Z5151 u84 84),Z1080,Z1080⟩,⟨Z1959,Z6751,Z1959,Z1959⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7568 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4751 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),(R (R Z5292 u48 48) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2161 u10 10),(R Z6865 u99 99),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3355,(R (R Z7749 u28 28) u99 99),Z3355,Z3355⟩⟩,⟨⟨Z620,(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),Z620,Z620⟩,⟨Z1585,(R Z5516 u93 93),Z1585,Z1585⟩,⟨(R (R u109 Z2344 109) u125 125),Z7197,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3611⟩,⟨⟨(R u65 Z845 65),Z5015,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,(R Z5668 u117 117),Z1760,Z1760⟩,⟨Z2670,Z7412,Z2670,Z2670⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z910 90),(R Z5068 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1826,Z5723,Z1826,Z1826⟩,⟨(R u62 Z2789 62),Z7464,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4435,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),Z5212,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),(R Z6796 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3069 u127 127),(R Z7614 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4782 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1372,Z5431,Z1372,Z1372⟩,⟨Z2207,Z6920,Z2207,Z2207⟩,⟨Z3433,(R (R Z7780 u99 99) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z705,Z4926,Z705,Z705⟩,⟨Z1651,(R Z5557 u93 93),Z1651,Z1651⟩,⟨(R u57 Z2509 57),(R (R Z7250 u28 28) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4023 u48 48) u76 76) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R (R Z5104 u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1862,(R (R Z5772 u48 48) u112 112),Z1862,Z1862⟩,⟨(R u120 Z2858 120),Z7497,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z294,(R (R Z4562 u48 48) u112 112),Z294,Z294⟩,⟨(R u71 Z1167 71),Z5236,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,Z6825,Z2057,Z2057⟩,⟨(R u62 Z3193 62),Z7655,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4826 u76 76),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u90 Z1421 90),Z5455,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2244,Z6979,Z2244,Z2244⟩,⟨Z3500,(R (R Z7832 u99 99) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),Z4964,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5602,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2585,(R Z7285 u116 116),Z2585,Z2585⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4184 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R Z5129 u84 84),Z1032,Z1032⟩,⟨Z1928,(R (R (R Z5843 u48 48) u112 112) u117 117),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z7534,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4668 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z5258,Z1210,Z1210⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6848,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3321,(R Z7732 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z540 u76 76),(R Z4853 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1516 62),(R (R (R Z5490 u48 48) u112 112) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2282,(R Z7018 u99 99),Z2282,Z2282⟩,Z3550⟩,⟨⟨(R Z805 u76 76),Z4986,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1744,(R Z5639 u117 117),Z1744,Z1744⟩,⟨Z2637,Z7342,Z2637,Z2637⟩,Z3784⟩⟩,⟨⟨⟨Z161,Z4334,Z161,Z161⟩,⟨Z1098,(R (R Z5161 u84 84) u117 117),Z1098,Z1098⟩,⟨Z1963,(R Z6757 u99 99),Z1963,Z1963⟩,⟨Z3018,(R Z7586 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4757 u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z5298,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2167,Z6870,Z2167,Z2167⟩,⟨Z3373,(R (R Z7753 u28 28) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R Z646 u93 93),(R Z4892 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5522 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2348,Z7203,Z2348,Z2348⟩,Z3616⟩,⟨⟨(R u65 Z853 65),(R (R Z5022 u48 48) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1764,(R Z5676 u117 117),Z1764,Z1764⟩,⟨Z2680,(R Z7421 u116 116),Z2680,Z2680⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R Z5089 u84 84),Z922,Z922⟩,⟨Z1830,(R (R Z5736 u48 48) u112 112),Z1830,Z1830⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7471 u99 99),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4470,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z5220,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z6804 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7625 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z4806 u48 48) u76 76) u112 112),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1376,(R (R Z5436 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2221,Z6950,Z2221,Z2221⟩,⟨Z3443,(R Z7798 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),Z4931,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u94 94),(R (R (R Z5570 u48 48) u93 93) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2535 121),Z7257,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4095 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R (R Z5110 u84 84) u93 93),Z976,Z976⟩,⟨(R (R Z1868 u99 99) u116 116),Z5781,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u120 Z2912 120),Z7503,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z298,Z4602,Z298,Z298⟩,⟨(R u71 Z1174 71),Z5241,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,Z6835,Z2069,Z2069⟩,⟨(R u126 Z3207 126),(R Z7693 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z500,(R (R (R Z4831 u48 48) u76 76) u112 112),Z500,Z500⟩,⟨(R (R Z1445 u76 76) u84 84),Z5462,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2251,(R Z6990 u116 116),Z2251,Z2251⟩,⟨Z3510,(R Z7851 u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z751 71),(R Z4969 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R (R Z5610 u48 48) u112 112),Z1723,Z1723⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7292 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3752⟩⟩,⟨⟨⟨Z88,Z4203,Z88,Z88⟩,⟨Z1050,(R Z5136 u84 84),Z1050,Z1050⟩,⟨Z1942,Z5855,Z1942,Z1942⟩,⟨(R u57 Z2947 57),(R Z7547 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4737 u76 76) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R Z5264 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6853,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3328,(R Z7737 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z545,(R Z4862 u76 76),Z545,Z545⟩,⟨Z1555,Z5497,Z1555,Z1555⟩,⟨(R Z2292 u76 76),(R Z7032 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3577⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z4995 u48 48) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1751,Z5654,Z1751,Z1751⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7380 u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3801⟩⟩,⟨⟨⟨Z165,(R (R Z4344 u48 48) u112 112),Z165,Z165⟩,⟨Z1103,(R (R (R (R Z5174 u48 48) u84 84) u112 112) u117 117),Z1103,Z1103⟩,⟨Z1969,Z6779,Z1969,Z1969⟩,⟨(R u57 Z3022 57),(R Z7591 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5305,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u74 Z2177 74),Z6878,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3380,(R (R Z7761 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z675 u10 10),(R Z4908 u84 84),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1614,(R (R Z5528 u93 93) u117 117),Z1614,Z1614⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7214,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3620⟩,⟨⟨Z864,(R (R (R Z5038 u48 48) u112 112) u117 117),Z864,Z864⟩,⟨Z1787,(R (R Z5691 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2723,(R Z7442 u116 116),Z2723,Z2723⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3984 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R Z5093 u84 84),Z941,Z941⟩,⟨Z1834,(R Z5743 u117 117),Z1834,Z1834⟩,⟨(R u126 Z2818 126),(R Z7484 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z268,Z4490,Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5225 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z6809,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3118 u116 116) u122 122),Z7634,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4813 u76 76) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z5441,Z1384,Z1384⟩,⟨Z2234,(R Z6961 u28 28),Z2234,Z2234⟩,⟨Z3458,(R Z7810 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z722 7),(R Z4952 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5579 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z7263 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4135 u84 84) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z983,(R Z5116 u84 84),Z983,Z983⟩,⟨(R Z1893 u45 45),(R (R (R Z5798 u48 48) u112 112) u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u120 Z2924 120),Z7513,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4654 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1187,Z5247,Z1187,Z1187⟩,⟨Z2083,(R Z6840 u28 28),Z2083,Z2083⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7700,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z514,(R Z4836 u76 76),Z514,Z514⟩,⟨(R Z1470 u61 61),Z5468,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2258,(R Z6997 u28 28),Z2258,Z2258⟩,Z3524⟩,⟨⟨Z764,(R (R Z4975 u93 93) u117 117),Z764,Z764⟩,⟨Z1732,Z5615,Z1732,Z1732⟩,⟨(R (R Z2612 u116 116) u122 122),Z7309,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4226 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5142 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1954,(R Z6533 u28 28),Z1954,Z1954⟩,⟨(R u121 Z2957 121),(R Z7559 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4742 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5273 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2147,Z6859,Z2147,Z2147⟩,⟨Z3341,(R (R Z7741 u28 28) u99 99),Z3341,Z3341⟩⟩,⟨⟨Z564,(R (R (R Z4869 u48 48) u76 76) u112 112),Z564,Z564⟩,⟨Z1564,(R Z5511 u93 93),Z1564,Z1564⟩,⟨(R u109 Z2330 109),Z7179,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3593⟩,⟨⟨(R u1 Z817 1),Z5007,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z5661,Z1755,Z1755⟩,⟨(R (R Z2664 u99 99) u116 116),Z7406,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4387 u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1114,(R Z5181 u84 84),Z1114,Z1114⟩,⟨Z1974,Z6784,Z1974,Z1974⟩,⟨(R u57 Z3033 57),(R (R Z7595 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4772 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R Z5420 u93 93),Z1358,Z1358⟩,⟨Z2191,Z6903,Z2191,Z2191⟩,⟨Z3386,(R (R Z7768 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u74 Z679 74),(R Z4912 u84 84),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5537 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2393 126),(R Z7220 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3641⟩,⟨⟨(R Z885 u26 26),(R (R Z5059 u84 84) u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1818,Z5700,Z1818,Z1818⟩,⟨(R Z2741 u61 61),(R Z7448 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z907 90),(R Z5064 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1823,(R Z5713 u117 117),Z1823,Z1823⟩,⟨(R u62 Z2777 62),(R Z7459 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z194,(R Z4416 u93 93),Z194,Z194⟩,⟨(R Z1124 u94 94),Z5209,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1986 7),Z6792,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3058 121),(R Z7603 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4778 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R Z5426 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2202,Z6912,Z2202,Z2202⟩,⟨Z3425,Z7775,Z3425,Z3425⟩⟩,⟨⟨Z693,(R Z4923 u93 93),Z693,Z693⟩,⟨Z1642,(R (R Z5547 u93 93) u117 117),Z1642,Z1642⟩,⟨(R u109 Z2440 109),(R Z7236 u116 116),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4013 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z5100 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1855,(R (R Z5768 u48 48) u112 112),Z1855,Z1855⟩,⟨(R u63 Z2843 63),Z7490,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z289,Z4530,Z289,Z289⟩,⟨(R u71 Z1161 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u56 56),(R Z6816 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3189 62),(R (R Z7650 u28 28) u116 116),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4820 u76 76) u93 93),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1391,(R Z5450 u117 117),Z1391,Z1391⟩,⟨(R Z2240 u99 99),Z6973,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3489,(R Z7827 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z739 71),Z4957,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),(R Z5594 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,(R Z7275 u99 99),Z2581,Z2581⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4163 u48 48) u84 84) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z995 u28 28),(R (R Z5123 u84 84) u117 117),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1920 u117 117),(R (R Z5838 u48 48) u112 112),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R Z2929 u116 116) 120),(R (R Z7529 u28 28) u116 116),(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4660 u48 48) u112 112) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),Z5253,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6845 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7714 u99 99),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z532,(R Z4847 u76 76),Z532,Z532⟩,⟨(R u62 Z1509 62),Z5479,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2270,(R Z7007 u116 116),Z2270,Z2270⟩,Z3545⟩,⟨⟨(R Z783 u48 48),Z4982,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1740,(R (R (R Z5634 u48 48) u112 112) u117 117),Z1740,Z1740⟩,⟨Z2632,Z7334,Z2632,Z2632⟩,Z3780⟩⟩,⟨⟨⟨Z155,Z4319,Z155,Z155⟩,⟨Z1082,(R Z5152 u84 84),Z1082,Z1082⟩,⟨Z1960,(R Z6754 u28 28),Z1960,Z1960⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5293 u48 48) u112 112),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2162 u10 10),(R Z6866 u99 99),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3357,(R (R Z7750 u28 28) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4887 u48 48) u76 76) u112 112),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1600 u93 93),(R (R Z5517 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7199,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3613⟩,⟨⟨(R u65 Z847 65),Z5016,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1761,Z5670,Z1761,Z1761⟩,⟨Z2674,(R Z7413 u28 28),Z2674,Z2674⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R (R Z5069 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,(R (R Z5732 u48 48) u112 112),Z1827,Z1827⟩,⟨(R u62 Z2790 62),(R Z7466 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4442 u48 48) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z5215 u48 48) u112 112),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6797,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z7615 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4799 u76 76) u93 93),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1373,Z5432,Z1373,Z1373⟩,⟨Z2212,(R Z6922 u28 28),Z2212,Z2212⟩,⟨Z3437,(R Z7789 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z707 7),Z4927,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,(R (R (R Z5566 u48 48) u93 93) u112 112),Z1652,Z1652⟩,⟨(R u57 Z2512 57),(R Z7253 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4024 u48 48) u76 76) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,(R (R Z5105 u84 84) u93 93),Z971,Z971⟩,⟨(R (R Z1865 u99 99) u116 116),Z5774,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7499 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z295,(R (R Z4564 u48 48) u112 112),Z295,Z295⟩,⟨(R u71 Z1169 71),Z5237,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2059 120),(R Z6829 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7676 u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z493,(R Z4827 u76 76),Z493,Z493⟩,⟨(R u90 Z1424 90),(R (R Z5457 u48 48) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2245,(R Z6980 u116 116),Z2245,Z2245⟩,⟨Z3501,(R Z7838 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R Z4966 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1706 u99 99),Z5603,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2586,Z7287,Z2586,Z2586⟩,Z3719⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4195,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1041,(R (R (R Z5131 u48 48) u84 84) u112 112),Z1041,Z1041⟩,⟨Z1929,(R (R Z5845 u48 48) u112 112),Z1929,Z1929⟩,⟨(R u57 Z2941 57),Z7535,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4702,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),(R (R Z5261 u48 48) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2123 121),(R Z6849 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,(R Z7733 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z541 u76 76),(R Z4854 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 Z1520 62),(R (R Z5492 u48 48) u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2289 u112 112),(R Z7019 u99 99),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3572⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4987 u117 117),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1746,(R Z5643 u117 117),Z1746,Z1746⟩,⟨Z2638,(R Z7356 u28 28),Z2638,Z2638⟩,Z3786⟩⟩,⟨⟨⟨Z162,(R (R Z4341 u48 48) u112 112),Z162,Z162⟩,⟨Z1100,(R Z5163 u84 84),Z1100,Z1100⟩,⟨Z1965,Z6760,Z1965,Z1965⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7588 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4758 u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5299 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u74 Z2171 74),Z6874,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3375,(R (R Z7757 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z652,(R Z4904 u84 84),Z652,Z652⟩,⟨(R Z1604 u127 127),(R Z5523 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2365 62),Z7204,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3617⟩,⟨⟨(R u65 Z854 65),Z5027,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,(R (R Z5687 u48 48) u112 112),Z1768,Z1768⟩,⟨Z2681,Z7425,Z2681,Z2681⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R Z5090 u84 84),Z926,Z926⟩,⟨Z1831,Z5738,Z1831,Z1831⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7472 u99 99) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4474,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5222 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z6805,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7627,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4807 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1377,Z5437,Z1377,Z1377⟩,⟨Z2222,Z6955,Z2222,Z2222⟩,⟨Z3446,(R Z7799 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),Z4932,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1656 u94 94),(R Z5572 u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2541 121),(R Z7258 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4096 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z977,(R (R (R Z5111 u84 84) u93 93) u117 117),Z977,Z977⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5784 u117 117),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u120 Z2913 120),Z7508,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4650 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),Z5242,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2072 120),(R Z6837 u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z7695 u28 28) u116 116),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z503,(R Z4832 u76 76),Z503,Z503⟩,⟨Z1459,Z5464,Z1459,Z1459⟩,⟨Z2252,(R Z6992 u28 28),Z2252,Z2252⟩,Z3512⟩,⟨⟨Z754,(R (R (R Z4972 u48 48) u93 93) u112 112),Z754,Z754⟩,⟨Z1724,Z5611,Z1724,Z1724⟩,⟨(R (R Z2608 u116 116) u122 122),Z7294,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4206,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5138 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1950,(R Z5858 u117 117),Z1950,Z1950⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7548 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4738 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1228 120),Z5266,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2136,(R Z6854 u116 116),Z2136,Z2136⟩,⟨Z3333,(R Z7738 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z551,(R Z4863 u76 76),Z551,Z551⟩,⟨(R u63 Z1557 63),Z5501,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7035,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3579⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4998 u117 117),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1752,(R (R Z5656 u48 48) u112 112),Z1752,Z1752⟩,⟨(R Z2661 u116 116),Z7396,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3803⟩⟩,⟨⟨⟨Z166,Z4350,Z166,Z166⟩,⟨Z1106,(R (R (R Z5176 u48 48) u84 84) u112 112),Z1106,Z1106⟩,⟨Z1971,Z6780,Z1971,Z1971⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7592 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4766 u76 76) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5308 u117 117),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u74 Z2180 74),(R Z6879 u116 116),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3382,(R Z7763 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z676,(R Z4909 u84 84),Z676,Z676⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5530 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7215,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3632⟩,⟨⟨Z871,(R (R Z5040 u48 48) u112 112),Z871,Z871⟩,⟨Z1788,Z5693,Z1788,Z1788⟩,⟨Z2732,(R Z7444 u28 28),Z2732,Z2732⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3990 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R (R (R Z5095 u48 48) u84 84) u112 112),Z954,Z954⟩,⟨Z1835,(R Z5748 u117 117),Z1835,Z1835⟩,⟨Z2825,Z7485,Z2825,Z2825⟩⟩,⟨⟨Z269,Z4494,Z269,Z269⟩,⟨(R u7 Z1146 7),(R Z5226 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6810,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7639,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4814 u76 76) u93 93),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1386,Z5444,Z1386,Z1386⟩,⟨(R Z2236 u99 99),Z6962,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3469,(R Z7813 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),Z4953,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5587,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u117 117),Z7267,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4142 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R Z5117 u84 84),Z986,Z986⟩,⟨Z1894,(R (R Z5800 u48 48) u112 112),Z1894,Z1894⟩,⟨(R u120 (R Z2925 u116 116) 120),Z7518,(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4655 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,Z5248,Z1193,Z1193⟩,⟨(R u57 Z2086 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7701,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z515,(R Z4838 u76 76),Z515,Z515⟩,⟨(R Z1471 u61 61),Z5471,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2262,(R (R Z6999 u28 28) u116 116),Z2262,Z2262⟩,Z3525⟩,⟨⟨Z770,(R Z4977 u93 93),Z770,Z770⟩,⟨Z1734,(R (R Z5618 u48 48) u112 112),Z1734,Z1734⟩,⟨Z2613,(R Z7322 u28 28),Z2613,Z2613⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4227 u48 48) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5143 u84 84),Z1076,Z1076⟩,⟨Z1955,Z6585,Z1955,Z1955⟩,⟨(R u121 Z2961 121),Z7560,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4744 u48 48) u76 76) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1250 57),Z5275,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2157,(R Z6861 u116 116),Z2157,Z2157⟩,⟨Z3351,(R Z7743 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4872 u76 76) u117 117),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u63 Z1566 63),(R Z5512 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u109 Z2336 109),Z7189,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3594⟩,⟨⟨(R u1 Z823 1),(R Z5008 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R (R Z5665 u48 48) u112 112),Z1757,Z1757⟩,⟨(R Z2665 u99 99),Z7407,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3825⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4394 u48 48) u93 93) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1115,(R (R Z5183 u84 84) u117 117),Z1115,Z1115⟩,⟨Z1975,Z6785,Z1975,Z1975⟩,⟨(R u57 Z3034 57),(R Z7596 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4773 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1362 u28 28),(R Z5421 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2194,Z6904,Z2194,Z2194⟩,⟨Z3388,(R Z7769 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u74 Z683 74),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1637,(R (R Z5538 u93 93) u117 117),Z1637,Z1637⟩,⟨(R u126 Z2394 126),Z7223,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3642⟩,⟨⟨Z887,(R Z5060 u84 84),Z887,Z887⟩,⟨Z1819,(R Z5703 u117 117),Z1819,Z1819⟩,⟨(R Z2743 u61 61),(R Z7449 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31464 ok31464)
