import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s22802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043681236124437119030) (lf 57349) (lf 57349)) (node (lf 12550824099) (lf 8855491123045232099428) (lf 12550824099) (lf 12550824099)) (node (lf 827490) (lf 8191291221909447508030) (lf 827490) (lf 827490)) (lf 10469212184)) (node (node (lf 1812127763) (lf 1080966172667199546) (lf 1812127763) (lf 1812127763)) (node (lf 4362469408) (lf 7674512144379207122956) (lf 4362469408) (lf 4362469408)) (lf 62129856913457) (lf 126450683002904)) (node (node (lf 18143888236557) (lf 9150539933640156676168) (lf 18143888236557) (lf 18143888236557)) (node (lf 99739700883462732043010058) (lf 999900282278887444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1148553160883421374) (lf 131951865233436)) (node (node (lf 127005875298467) (lf 8855473099850629562452) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232775721031) (lf 855785095410728998) (lf 52232775721031) (lf 52232775721031)) (lf 3178833) (lf 900818886352961588))) (node (node (node (lf 872488965) (lf 1026920777310191670) (lf 872488965) (lf 872488965)) (node (lf 531458844581478422) (lf 5903624711100845686792) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 1108016365720846502) (lf 8781623070961850581072) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1035926877187244056)) (node (node (lf 46732801187861) (lf 8855473085556978401338) (lf 46732801187861) (lf 46732801187861)) (node (lf 15369674947) (lf 8781343810401557757964) (lf 15369674947) (lf 15369674947)) (lf 679987) (lf 1117019159478976536)) (node (node (lf 1319063) (lf 136352864600136) (lf 1319063) (lf 1319063)) (node (lf 14027432139) (lf 101165136936982) (lf 14027432139) (lf 14027432139)) (lf 3244301) (lf 100067101294636)) (node (node (lf 90068884478223274941366282) (lf 15435874390) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12691760790363645214744) (lf 855785095679164458) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3285391) (lf 8855392017465150701620))) (node (node (node (lf 352267) (lf 8634103147273783115830) (lf 352267) (lf 352267)) (node (lf 136901614297269) (lf 828753600028393480) (lf 136901614297269) (lf 136901614297269)) (lf 1925227) (lf 102260353220632)) (node (node (lf 10256777044238822162438) (lf 1080980466318344256) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 127007083520195) (lf 7305766414088694906892) (lf 127007083520195) (lf 127007083520195)) (lf 8523800631) (lf 819740898383806492)) (node (node (lf 1319068) (lf 116561923440716) (lf 1319068) (lf 1319068)) (node (lf 62127843418185) (lf 972862188887408666) (lf 62127843418185) (lf 62127843418185)) (lf 3277079) (lf 8486457131592242069548)) (node (node (lf 3221594124) (lf 128657491050586) (lf 3221594124) (lf 3221594124)) (node (lf 122610245001371) (lf 891817192172601406) (lf 122610245001371) (lf 122610245001371)) (lf 819754091852234763) (lf 126455917625396))) (node (node (node (lf 385035) (lf 1144016568389730362) (lf 385035) (lf 385035)) (node (lf 1564735) (lf 891787499989942280) (lf 1564735) (lf 1564735)) (lf 69826572574827) (lf 13422362648)) (node (node (lf 10404224881745549475850) (lf 16643981376) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 57730333745161) (lf 828747003763834900) (lf 57730333745161) (lf 57730333745161)) (lf 8121024600) (lf 1144000075715313692)) (node (node (lf 15369347235) (lf 9150666036628746534988) (lf 15369347235) (lf 15369347235)) (node (lf 14295916691) (lf 7305766425083811184672) (lf 14295916691) (lf 14295916691)) (lf 3309863) (lf 9150611975841031946284)) (node (node (lf 35737416605713) (lf 136354743648356) (lf 35737416605713) (lf 35737416605713)) (node (lf 7181492323) (lf 999913478834339920) (lf 7181492323) (lf 7181492323)) (lf 704523) (lf 8486340043499488362550)))) (node (node (node (node (lf 548869) (lf 9150485880549023481910) (lf 548869) (lf 548869)) (node (lf 434226) (lf 9372026978707803340900) (lf 434226) (lf 434226)) (node (lf 57731273482311) (lf 1071961172301643838) (lf 57731273482311) (lf 57731273482311)) (lf 1080949679992307736)) (node (node (lf 14161191059) (lf 8412697184591615311930) (lf 14161191059) (lf 14161191059)) (node (lf 1728707) (lf 8781316788803793485836) (lf 1728707) (lf 1728707)) (lf 62129789599792) (lf 1117012562409111576)) (node (node (lf 17594132414476) (lf 1035937872303800392) (lf 17594132414476) (lf 17594132414476)) (node (lf 129206375243971) (lf 828750302432985110) (lf 129206375243971) (lf 129206375243971)) (lf 17047683312) (lf 9150620974244193681436)) (node (node (lf 1368201) (lf 9150639019429028773972) (lf 1368201) (lf 1368201)) (node (lf 4353854987594686316566) (lf 972878685722574886) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3342673) (lf 900818887292551220))) (node (node (node (lf 188423) (lf 1144014369366655030) (lf 188423) (lf 188423)) (node (lf 135802505339063) (lf 5903633718300100444168) (lf 135802505339063) (lf 135802505339063)) (node (lf 62129454243941) (lf 1071975465952804952) (lf 62129454243941) (lf 62129454243941)) (lf 100059853537304)) (node (node (lf 117108525670547) (lf 9150666026733141884986) (lf 117108525670547) (lf 117108525670547)) (node (lf 15369674957) (lf 8191075021639542636556) (lf 15369674957) (lf 15369674957)) (lf 2023603) (lf 1144046255204073496)) (node (node (lf 1564827) (lf 9150611991234194735176) (lf 1564827) (lf 1564827)) (node (lf 114362968260748) (lf 8191210135125922136086) (lf 114362968260748) (lf 114362968260748)) (lf 3162383) (lf 102266124582956)) (node (node (lf 129205167038635) (lf 17046683734) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564360392) (lf 8191210146121038413866) (lf 14564360392) (lf 14564360392)) (lf 3187075) (lf 12080300084))) (node (node (node (lf 80999653353768227677749252) (lf 8855473083357955145782) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1531963) (lf 909828288926007304) (lf 1531963) (lf 1531963)) (lf 60480320782378) (lf 1080966172666970136)) (node (node (lf 13745439023113) (lf 125351037157440) (lf 13745439023113) (lf 13745439023113)) (node (lf 15436677319) (lf 8191210129628363997196) (lf 15436677319) (lf 15436677319)) (lf 17114800375) (lf 8412535038512355262492)) (node (node (lf 1368227) (lf 9150566957436944203852) (lf 1368227) (lf 1368227)) (node (lf 12396716465226540187664) (lf 828759099197227040) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3195163) (lf 11543429164)) (node (node (lf 96768634470540) (lf 8486529214475047567450) (lf 96768634470540) (lf 96768634470540)) (node (lf 122060489179290) (lf 999903583229689918) (lf 122060489179290) (lf 122060489179290)) (lf 1080962874132037643) (lf 139650057355316))) (node (node (node (lf 1140957193) (lf 9150485882748046737466) (lf 1140957193) (lf 1140957193)) (node (lf 34638576148527) (lf 8191327221019652587528) (lf 34638576148527) (lf 34638576148527)) (lf 69826438324271) (lf 1080973869248479256)) (node (node (lf 12550643867) (lf 1144039658134208576) (lf 12550643867) (lf 12550643867)) (node (lf 13490512009) (lf 7010483405318030360596) (lf 13490512009) (lf 13490512009)) (lf 136905708208312) (lf 9150503880653881835548)) (node (node (lf 1876149) (lf 1117009263874195540) (lf 1876149) (lf 1876149)) (node (lf 1744981) (lf 855771897110446112) (lf 1744981) (lf 1744981)) (lf 3309867) (lf 9372062976718496792620)) (node (node (lf 16107577516) (lf 136354877866086) (lf 16107577516) (lf 16107577516)) (node (lf 15772459235) (lf 118759604682840) (lf 15772459235) (lf 15772459235)) (lf 15704342539) (lf 918834384642506806)))) (node (node (node (node (lf 286739) (lf 954863182332723254) (lf 286739) (lf 286739)) (node (lf 12148170901) (lf 9150666050922397696102) (lf 12148170901) (lf 12148170901)) (node (lf 57731273252903) (lf 8191291226307494019142) (lf 57731273252903) (lf 57731273252903)) (lf 94563771711512)) (node (node (lf 12013756563) (lf 125356808634426) (lf 12013756563) (lf 12013756563)) (node (lf 15235342531) (lf 7453160222693544607756) (lf 15235342531) (lf 15235342531)) (lf 132507191877809) (lf 16107044888)) (node (node (lf 86322065875085) (lf 1144024264971305032) (lf 86322065875085) (lf 86322065875085)) (node (lf 128656552321218) (lf 828753600967917590) (lf 128656552321218) (lf 128656552321218)) (lf 3318163) (lf 7379508371979579588652)) (node (node (lf 1515697) (lf 9372062998708729348180) (lf 1515697) (lf 1515697)) (node (lf 48934106603545) (lf 7305766428382346068006) (lf 48934106603545) (lf 48934106603545)) (lf 3211615) (lf 8855337974269622157364))) (node (node (node (lf 9739988966106397196292) (lf 8855419040162426601526) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 135802505322647) (lf 675614717875765256) (lf 135802505322647) (lf 135802505322647)) (lf 62129454243913) (lf 12214255640)) (node (node (lf 116558702747794) (lf 13422362688) (lf 116558702747794) (lf 116558702747794)) (node (lf 125358554316994) (lf 7010528436916257636364) (lf 125358554316994) (lf 125358554316994)) (lf 135255098540210) (lf 9150359765465805717532)) (node (node (lf 1827007) (lf 9150620998433449492552) (lf 1827007) (lf 1827007)) (node (lf 7449747535) (lf 828750302701420570) (lf 7449747535) (lf 7449747535)) (lf 3293455) (lf 1116987273641459756)) (node (node (lf 128655344107691) (lf 1117019159478976598) (lf 128655344107691) (lf 128655344107691)) (node (lf 1794139) (lf 855785096081817648) (lf 1794139) (lf 1794139)) (lf 10469212171) (lf 1116991671688151092))) (node (node (node (lf 11544002701) (lf 9372062982216054931510) (lf 11544002701) (lf 11544002701)) (node (lf 34088820228122) (lf 101164197412872) (lf 34088820228122) (lf 34088820228122)) (lf 131407411765419) (lf 5771886616)) (node (node (lf 48929945346057) (lf 139646433148992) (lf 48929945346057) (lf 48929945346057)) (node (lf 57729796874311) (lf 7969903243938975268876) (lf 57729796874311) (lf 57729796874311)) (lf 17114783927) (lf 9371765730346996776988)) (node (node (lf 11476983971) (lf 131955086458956) (lf 11476983971) (lf 11476983971)) (node (lf 16107839692) (lf 8191147090228696973344) (lf 16107839692) (lf 16107839692)) (lf 3178785) (lf 8486484153190006341676)) (node (node (lf 7449485359) (lf 9371972930014716657754) (lf 7449485359) (lf 7449485359)) (node (lf 69825364451407) (lf 972886383511928902) (lf 69825364451407) (lf 69825364451407)) (lf 12214255627) (lf 9371981916323250487348))) (node (node (node (lf 3288473609) (lf 9371864826031473524794) (lf 3288473609) (lf 3288473609)) (node (lf 140200551866551) (lf 5903624713299868942348) (lf 140200551866551) (lf 140200551866551)) (lf 140203773485287) (lf 116554004594712)) (node (node (lf 120409073885339) (lf 1144042956669141056) (lf 120409073885339) (lf 120409073885339)) (node (lf 14564335817) (lf 7969759133148945661972) (lf 14564335817) (lf 14564335817)) (lf 69826908110910) (lf 9150539909450900865052)) (node (node (lf 10846928735012479320070) (lf 128657088397396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48384216547348) (lf 936836690403262496) (lf 48384216547348) (lf 48384216547348)) (lf 3162439) (lf 8043600170231632674868)) (node (node (lf 3959873587) (lf 139653681234026) (lf 3959873587) (lf 3959873587)) (node (lf 15504007363) (lf 130854232637544) (lf 15504007363) (lf 15504007363)) (lf 17046683659) (lf 12214337590)))) (node (node (node (node (lf 1335443) (lf 8855392018564662329398) (lf 1335443) (lf 1335443)) (node (lf 34638307581975) (lf 9372063010803357253738) (lf 34638307581975) (lf 34638307581975)) (node (lf 127008828350631) (lf 936859780147445834) (lf 127008828350631) (lf 127008828350631)) (lf 1144008871808172056)) (node (node (lf 46732801122323) (lf 139650460008506) (lf 46732801122323) (lf 46732801122323)) (node (lf 14295834819) (lf 7010456379322219577356) (lf 14295834819) (lf 14295834819)) (lf 974931) (lf 1080989262411497496)) (node (node (lf 87971467575436) (lf 125357748158536) (lf 87971467575436) (lf 87971467575436)) (node (lf 44535388921869) (lf 855785094336987158) (lf 44535388921869) (lf 44535388921869)) (lf 3260681) (lf 9371756731943835041836)) (node (node (lf 101166882275464) (lf 1080983764853276758) (lf 101166882275464) (lf 101166882275464)) (node (lf 66526426865737) (lf 8781505954281794551846) (lf 66526426865737) (lf 66526426865737)) (lf 3178857) (lf 9371864822732938641460))) (node (node (node (lf 9740205143287027277830) (lf 128655075131446) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 9076626847213796245654) (lf 7305631303900850290696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66527500738633) (lf 1080963973643681816)) (node (node (lf 47832447000599) (lf 1117004865827602496) (lf 47832447000599) (lf 47832447000599)) (node (lf 98530627489893313900199942) (lf 855785093665898508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121147479) (lf 8855247889082935050268)) (node (node (lf 35736342732817) (lf 9371999941716876279880) (lf 35736342732817) (lf 35736342732817)) (node (lf 6375989319) (lf 909828290133966874) (lf 6375989319) (lf 6375989319)) (lf 3227925) (lf 109962706092076)) (node (node (lf 26941055131661) (lf 1144046255204073558) (lf 26941055131661) (lf 26941055131661)) (node (lf 51683154018330) (lf 7969849220534656024624) (lf 51683154018330) (lf 51683154018330)) (lf 11543085067) (lf 8486484157588052852788))) (node (node (node (lf 112161730035853) (lf 12482773050) (lf 112161730035853) (lf 112161730035853)) (node (lf 104466155454634) (lf 7969849198544423469064) (lf 104466155454634) (lf 104466155454634)) (lf 130857655943338) (lf 136347495432216)) (node (node (lf 48930482233353) (lf 15301640256) (lf 48930482233353) (lf 48930482233353)) (node (lf 57729259986953) (lf 5903633724897170210836) (lf 57729259986953) (lf 57729259986953)) (lf 66528440295513) (lf 9371783744745506291740)) (node (node (lf 15235113123) (lf 8855464088253328293964) (lf 15235113123) (lf 15235113123)) (node (lf 6107603027) (lf 936849888300892192) (lf 6107603027) (lf 6107603027)) (lf 3162407) (lf 136350985551916)) (node (node (lf 7449468967) (lf 9150639022727563657306) (lf 7449468967) (lf 7449468967)) (node (lf 17047478490) (lf 936859785516154954) (lf 17047478490) (lf 17047478490)) (lf 1144016568389681163) (lf 837769592020877366))) (node (node (node (lf 5436219409) (lf 9150539925943575281722) (lf 5436219409) (lf 5436219409)) (node (lf 35738356162593) (lf 828743704692031500) (lf 35738356162593) (lf 35738356162593)) (lf 139654084813030) (lf 1080980466318344216)) (node (node (lf 120409073868947) (lf 112163608428616) (lf 120409073868947) (lf 120409073868947)) (node (lf 972891882211819656) (lf 891813891221798932) (lf 972891882211819656) (lf 972891882211819656)) (lf 17114718431) (lf 119857237147676)) (node (node (lf 88859811120685952352403462) (lf 8855464092651374805076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311307530389) (lf 8781650066171335786528) (lf 119311307530389) (lf 119311307530389)) (lf 3293511) (lf 7379535397975390371892)) (node (node (lf 12148170899) (lf 8634112179761805312100) (lf 12148170899) (lf 12148170899)) (node (lf 8634112179769926238370) (lf 891817186803892286) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 900805692213133336) (lf 1116992771199598646))))) (node (node (node (node (node (lf 90117) (lf 109963377180726) (lf 90117) (lf 90117)) (node (lf 12550824083) (lf 9150639028225121796196) (lf 12550824083) (lf 12550824083)) (node (lf 852069) (lf 8191327250706466537534) (lf 852069) (lf 852069)) (lf 1026906483658555416)) (node (node (lf 10134659219) (lf 1116994970223034426) (lf 10134659219) (lf 10134659219)) (node (lf 5033746499) (lf 7969660049559096819724) (lf 5033746499) (lf 5033746499)) (lf 62129856716849) (lf 131948912230424)) (node (node (lf 15944730714125) (lf 9371900862525073948744) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291179273090748661770) (lf 101165002719252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2089209) (lf 136349911810076)) (node (node (lf 126456052375714) (lf 9150621005030519259220) (lf 126456052375714) (lf 126456052375714)) (node (lf 52232775720983) (lf 891813892429758502) (lf 52232775720983) (lf 52232775720983)) (lf 3211601) (lf 981883680853590068))) (node (node (node (lf 1409359877) (lf 1035927976699150390) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091763) (lf 828743704423596040) (lf 105015777091763) (lf 105015777091763)) (node (lf 1071983720075411622) (lf 999913473465630800) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1080962874132037656)) (node (node (lf 83417800140907063963435012) (lf 9150620990736868098106) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 14295867593) (lf 828750301761896460) (lf 14295867593) (lf 14295867593)) (lf 64877763379250) (lf 1144040757645852696)) (node (node (lf 1564833) (lf 139651399532616) (lf 1564833) (lf 1564833)) (node (lf 114912724082829) (lf 1071957876451164182) (lf 114912724082829) (lf 114912724082829)) (lf 3260685) (lf 9150404810258172526636)) (node (node (lf 90068884532267569981440010) (lf 15704342614) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12691900403601495359512) (lf 972878685991010346) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3309935) (lf 9150539922645040398388))) (node (node (node (lf 614411) (lf 8855464076158700388406) (lf 614411) (lf 614411)) (node (lf 16711622839) (lf 828759097586614280) (lf 16711622839) (lf 16711622839)) (lf 61030076604459) (lf 12482723864)) (node (node (lf 12282159251) (lf 1117009263874179136) (lf 12282159251) (lf 12282159251)) (node (lf 13423403202) (lf 7453340366678639755276) (lf 13423403202) (lf 13423403202)) (lf 7986798679) (lf 7822239228152575868956)) (node (node (lf 1335331) (lf 13690912844) (lf 1335331) (lf 1335331)) (node (lf 12396576851988690042896) (lf 828753601639006240) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293463) (lf 8855392013067104190508)) (node (node (lf 11879686315) (lf 131956025983066) (lf 11879686315) (lf 11879686315)) (node (lf 120410684874907) (lf 909831590682116158) (lf 120410684874907) (lf 120410684874907)) (lf 12080021511) (lf 128654940913716))) (node (node (node (lf 647179) (lf 900822185827434554) (lf 647179) (lf 647179)) (node (lf 35738356244535) (lf 7969930263337716285448) (lf 35738356244535) (lf 35738356244535)) (lf 69826572574823) (lf 1026930672914726936)) (node (node (lf 10404368996933625331722) (lf 17046683712) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 468422745127460934) (lf 7010456383720266088468) (lf 468422745127460934) (lf 468422745127460934)) (lf 16712130777) (lf 900805693153017884)) (node (node (lf 15369412771) (lf 14227783764) (lf 15369412771) (lf 15369412771)) (node (lf 14698569923) (lf 7674701306558673305632) (lf 14698569923) (lf 14698569923)) (lf 3326247) (lf 8855473077860397006892)) (node (node (lf 62126769446957) (lf 139653278580836) (lf 62126769446957) (lf 62126769446957)) (node (lf 7181459523) (lf 114361558171728) (lf 7181459523) (lf 7181459523)) (lf 139646433148939) (lf 8633913996089433210934)))) (node (node (node (node (lf 155659) (lf 9371846809433940754486) (lf 155659) (lf 155659)) (node (lf 3557179412) (lf 9372063007504822370404) (lf 3557179412) (lf 3557179412)) (node (lf 61029942616135) (lf 7674755370644922777670) (lf 61029942616135) (lf 61029942616135)) (lf 1116978477548142616)) (node (node (lf 10403111059) (lf 8486484160886587736122) (lf 10403111059) (lf 10403111059)) (node (lf 1859779) (lf 5903633720499123699724) (lf 1859779) (lf 1859779)) (lf 62129386946608) (lf 15301640216)) (node (node (lf 17594132365324) (lf 1053952271081717832) (lf 17594132365324) (lf 17594132365324)) (node (lf 129207314784459) (lf 7010483406417541988374) (lf 129207314784459) (lf 129207314784459)) (lf 3187075) (lf 9150666010240467468316)) (node (node (lf 12416589991) (lf 9371999948313946046548) (lf 12416589991) (lf 12416589991)) (node (lf 1777753) (lf 999900283486847014) (lf 1777753) (lf 1777753)) (lf 3178841) (lf 8043681235024925491252))) (node (node (node (lf 319495) (lf 119858981978166) (lf 319495) (lf 319495)) (node (lf 135802102669463) (lf 828744803935240200) (lf 135802102669463) (lf 135802102669463)) (lf 66527500755045) (lf 900819985864507416)) (node (node (lf 117110136283283) (lf 9372062984415078187066) (lf 117110136283283) (lf 117110136283283)) (node (lf 116561924391106) (lf 828753600296828940) (lf 116561924391106) (lf 116561924391106)) (lf 1859795) (lf 1144050653250650136)) (node (node (lf 1826971) (lf 9371972920119112007752) (lf 1826971) (lf 1826971)) (node (lf 5436465227) (lf 891795196571336726) (lf 5436465227) (lf 5436465227)) (lf 3211535) (lf 9150422824656682041388)) (node (node (lf 129205167022243) (lf 1080989262411497558) (lf 129205167022243) (lf 129205167022243)) (node (lf 16644776148) (lf 8781505956480817807402) (lf 16644776148) (lf 16644776148)) (lf 3219847) (lf 1026919677798563892))) (node (node (node (lf 81000833945388945089052676) (lf 9150620988537844842550) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638576050203) (lf 936849886690279432) (lf 34638576050203) (lf 34638576050203)) (lf 58830449360938) (lf 1116994970222805016)) (node (node (lf 48929945346069) (lf 126450683002944) (lf 48929945346069) (lf 48929945346069)) (node (lf 15436669122) (lf 7453376395475658784780) (lf 15436669122) (lf 15436669122)) (lf 16712130791) (lf 8633895967397272535068)) (node (node (lf 1400995) (lf 125358016593996) (lf 1400995) (lf 1400995)) (node (lf 132505178579145) (lf 7010555469509138186272) (lf 132505178579145) (lf 132505178579145)) (lf 3244315) (lf 1116987273641639980)) (node (node (lf 3288719403) (lf 8634103167064992415834) (lf 3288719403) (lf 3288719403)) (node (lf 120410617757850) (lf 104465953521726) (lf 120410617757850) (lf 120410617757850)) (lf 1144013269854748683) (lf 9371972909123995729972))) (node (node (node (lf 3288473613) (lf 9371846811632964010042) (lf 3288473613) (lf 3288473613)) (node (lf 69823216705591) (lf 972852293282758664) (lf 69823216705591) (lf 69823216705591)) (lf 110620845065368920025317422) (lf 1117002666804314136)) (node (node (lf 14698127515) (lf 1117019159478976576) (lf 14698127515) (lf 14698127515)) (node (lf 119311039013063) (lf 7969714097152671875092) (lf 119311039013063) (lf 119311039013063)) (lf 2089087) (lf 116558702215196)) (node (node (lf 125356406571170) (lf 119860995244116) (lf 125356406571170) (lf 125356406571170)) (node (lf 48933972369429) (lf 8781505950983259668512) (lf 48933972369429) (lf 48933972369429)) (lf 3178801) (lf 7527091336166825705524)) (node (node (lf 1466419) (lf 139653412798566) (lf 1466419) (lf 1466419)) (node (lf 15369789635) (lf 1071975470918910040) (lf 15369789635) (lf 15369789635)) (lf 16107044875) (lf 954863182198341686)))) (node (node (node (node (lf 548883) (lf 116560447045686) (lf 548883) (lf 548883)) (node (lf 12416622741) (lf 9372026979807314968678) (lf 12416622741) (lf 12416622741)) (node (lf 61029808136231) (lf 936857581124190278) (lf 61029808136231) (lf 61029808136231)) (lf 11543085080)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (node (lf 14161633475) (lf 8781325796003048243212) (lf 14161633475) (lf 14161633475)) (lf 16174948529) (lf 16643981336)) (node (node (lf 88521223348365) (lf 119860189937736) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173263995074) (lf 7674593214670058078230) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3178761) (lf 810742496698466348)) (node (node (lf 1450121) (lf 14630469718) (lf 1450121) (lf 1450121)) (node (lf 66526426882121) (lf 7674701309857208188966) (lf 66526426882121) (lf 66526426882121)) (lf 3277151) (lf 9150485879449511854132))) (node (node (node (lf 79791760533807327459983364) (lf 9150566945342316298294) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7010591510958326464662) (lf 828747002958528520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66527500755017) (lf 1026920777309929496)) (node (node (lf 116560313360530) (lf 1117002666804314176) (lf 116560313360530) (lf 116560313360530)) (node (lf 125358554317000) (lf 7305676342096147333132) (lf 125358554317000) (lf 125358554317000)) (lf 2023543) (lf 6715425576528734748700)) (node (node (lf 999903581619568790) (lf 9371981927318366765128) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5302214727) (lf 7010483408616565243930) (lf 5302214727) (lf 5302214727)) (lf 3326223) (lf 1144008871808335916)) (node (node (lf 1053944578930204834) (lf 1144040757645852758) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 52232909840411) (lf 936849889374634032) (lf 52232909840411) (lf 52232909840411)) (lf 810742494416699403) (lf 1144013269855027252))) (node (node (node (lf 13691486349) (lf 900822184887844922) (lf 13691486349) (lf 13691486349)) (node (lf 32438948806682) (lf 1071957875511640072) (lf 32438948806682) (lf 32438948806682)) (lf 129207851638955) (lf 524312)) (node (node (lf 18143619751945) (lf 14630469696) (lf 18143619751945) (lf 18143619751945)) (node (lf 44535120453641) (lf 8191264172823892541452) (lf 44535120453641) (lf 44535120453641)) (lf 16577781943) (lf 837755296893321244)) (node (node (lf 12013854883) (lf 136353133035596) (lf 12013854883) (lf 12013854883)) (node (lf 16107839688) (lf 792721502327144480) (lf 16107839688) (lf 16107839688)) (lf 3211553) (lf 9150566939844758159404)) (node (node (lf 3154468903) (lf 8855473103149164445786) (lf 3154468903) (lf 3154468903)) (node (lf 1576312102422495310) (lf 999907981276201030) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 102260353220619) (lf 9372062981116543303732))) (node (node (node (lf 5435957257) (lf 954865381355978810) (lf 5435957257) (lf 5435957257)) (node (lf 17114325179) (lf 6124985642184786214924) (lf 17114325179) (lf 17114325179)) (lf 1144046262788374758) (lf 14227767320)) (node (node (lf 12550627475) (lf 1117024657037197376) (lf 12550627475) (lf 12550627475)) (node (lf 14027399305) (lf 828759098391920660) (lf 14027399305) (lf 14027399305)) (lf 69826907979838) (lf 10469687324)) (node (node (lf 10847144907794593103878) (lf 131955623329876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5704925204) (lf 8781587015776552484896) (lf 5704925204) (lf 5704925204)) (lf 3211591) (lf 100067638165556)) (node (node (lf 12282405043) (lf 136355548954736) (lf 12282405043) (lf 12282405043)) (node (lf 15504007331) (lf 7674737351848366751806) (lf 15504007331) (lf 15504007331)) (lf 1144039658134208523) (lf 1026920777310011446)))) (node (node (node (node (lf 1597587) (lf 9150539923744552026166) (lf 1597587) (lf 1597587)) (node (lf 279253416822489110) (lf 9372063014101892137072) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 135805726941383) (lf 8191327257303536304202) (lf 135805726941383) (lf 135805726941383)) (lf 819754091852234776)) (node (node (lf 29139004497941) (lf 8855464078357723643962) (lf 29139004497941) (lf 29139004497941)) (node (lf 15369576643) (lf 7453178237092054122508) (lf 15369576643) (lf 15369576643)) (lf 974899) (lf 1117018059967332376)) (node (node (lf 86321998758028) (lf 126457259802696) (lf 86321998758028) (lf 86321998758028)) (node (lf 5369339978) (lf 936849887629803542) (lf 5369339978) (lf 5369339978)) (lf 3293449) (lf 6863008545114027376684)) (node (node (lf 1400875) (lf 1117012562409111638) (lf 1400875) (lf 1400875)) (node (lf 48933972287513) (lf 7674755353052736733222) (lf 48933972287513) (lf 48933972287513)) (lf 3211625) (lf 954862082821095476))) (node (node (node (lf 1638537) (lf 131953610063926) (lf 1638537) (lf 1638537)) (node (lf 9076653869361651826838) (lf 7674566185375712411656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66528037642313) (lf 1116992771199516696)) (node (node (lf 10256632912558071889926) (lf 116554004594752) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 98531217785703672605851654) (lf 936849886958714892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147447) (lf 9150395794262824747036)) (node (node (lf 10625612834976674545680) (lf 9150666034429723279432) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 7449731143) (lf 936849887898239002) (lf 7449731143) (lf 7449731143)) (lf 3326229) (lf 9150485875051465343020)) (node (node (lf 3221594154) (lf 1144050653250650198) (lf 3221594154) (lf 3221594154)) (node (lf 50033282596890) (lf 7969930285327948841008) (lf 50033282596890) (lf 50033282596890)) (lf 1026915279751708683) (lf 8855419039062914973748))) (node (node (node (lf 139275) (lf 1026922976333267002) (lf 139275) (lf 139275)) (node (lf 104466155454618) (lf 7674737322161552801800) (lf 104466155454618) (lf 104466155454618)) (lf 129207784521898) (lf 139646432968728)) (node (node (lf 396334361072549908) (lf 15435874368) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 57730333810761) (lf 828744804740546580) (lf 57730333810761) (lf 57730333810761)) (lf 66528373178456) (lf 954848888547180572)) (node (node (lf 1417379) (lf 9150611993433217990732) (lf 1417379) (lf 1417379)) (node (lf 6107619411) (lf 972878685319921696) (lf 6107619411) (lf 6107619411)) (lf 3211559) (lf 139649520484396)) (node (node (lf 7449600047) (lf 126459138850916) (lf 7449600047) (lf 7449600047)) (node (lf 1859683) (lf 972888582535184458) (lf 1859683) (lf 1859683)) (lf 5771886603) (lf 8043618185729653817398))) (node (node (node (lf 1204243) (lf 9371900854828492554298) (lf 1204243) (lf 1204243)) (node (lf 4362584112) (lf 7010429357724455305228) (lf 4362584112) (lf 4362584112)) (lf 139654017663206) (lf 1117009263874179096)) (node (node (lf 981886983818403986) (lf 9150503904843137646664) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1663051) (lf 909828289731313684) (lf 1663051) (lf 1663051)) (lf 17114718399) (lf 125354795368476)) (node (node (lf 12282290339) (lf 9150611997831264501844) (lf 12282290339) (lf 12282290339)) (node (lf 14295916693) (lf 1071944679627227168) (lf 14295916693) (lf 14295916693)) (lf 3342663) (lf 837768492509249588)) (node (node (lf 12550856883) (lf 8855473108646722584676) (lf 12550856883) (lf 12550856883)) (node (lf 1876069) (lf 8781541996272953114686) (lf 1876069) (lf 1876069)) (lf 918820090991050776) (lf 1144014369366474806))))) (node (node (node (node (node (lf 155653) (lf 8486403093894271664182) (lf 155653) (lf 155653)) (node (lf 6863008549520194945170) (lf 9371999957110039068772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1876195) (lf 972881980096708670) (lf 1876195) (lf 1876195)) (lf 1035913683047514136)) (node (node (lf 10403094675) (lf 1144016568389910586) (lf 10403094675) (lf 10403094675)) (node (lf 1630403) (lf 8191020978444014092300) (lf 1630403) (lf 1630403)) (lf 62129454063665) (lf 136347495612440)) (node (node (lf 18143888187405) (lf 13422477384) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385788735498) (lf 891794097059708948) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2089201) (lf 139648446742556)) (node (node (lf 1450151) (lf 9371981933915436531796) (lf 1450151) (lf 1450151)) (node (lf 48934106488855) (lf 909828290939273254) (lf 48934106488855) (lf 48934106488855)) (lf 3244369) (lf 12080119860))) (node (node (node (lf 1409392645) (lf 1080963973643943990) (lf 1409392645) (lf 1409392645)) (node (lf 101717107957911) (lf 7969660047360073564168) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108012517094375590) (lf 999917871512141912) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1116991671687872536)) (node (node (lf 83418980732527781374738436) (lf 9371981919621785370682) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15369609417) (lf 7010483400919983849484) (lf 15369609417) (lf 15369609417)) (lf 2023651) (lf 1117021358502264856)) (node (node (lf 1826977) (lf 8486529204579442917448) (lf 1826977) (lf 1826977)) (node (lf 13758980237) (lf 7305766419586253045782) (lf 13758980237) (lf 13758980237)) (lf 3293453) (lf 9371765739143089799212)) (node (node (lf 102815948431523) (lf 16107044950) (lf 102815948431523) (lf 102815948431523)) (node (lf 136903762026697) (lf 999900283755282474) (lf 136903762026697) (lf 136903762026697)) (lf 3342703) (lf 9371900851529957670964))) (node (node (node (lf 1155085) (lf 9150611981338590085174) (lf 1155085) (lf 1155085)) (node (lf 16711622837) (lf 855785093397463048) (lf 16711622837) (lf 16711622837)) (lf 60480320979018) (lf 1035930175722176536)) (node (node (lf 12215050386) (lf 1144030862041055296) (lf 12215050386) (lf 12215050386)) (node (lf 126457260597442) (lf 7674701295563557027852) (lf 126457260597442) (lf 126457260597442)) (lf 7986798647) (lf 819740899860201500)) (node (node (lf 2886000675) (lf 1117004865827684428) (lf 2886000675) (lf 2886000675)) (node (lf 101553901283135817486237712) (lf 7010510433512864399392) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326231) (lf 9150539918246993887276)) (node (node (lf 97318390292621) (lf 136354072559706) (lf 97318390292621) (lf 97318390292621)) (node (lf 122060489244874) (lf 936853188446388286) (lf 122060489244874) (lf 122060489244874)) (lf 12080021515) (lf 131953475846196))) (node (node (node (lf 647215) (lf 8043681238323460374586) (lf 647215) (lf 647215)) (node (lf 69823350956091) (lf 8191291192222633558024) (lf 69823350956091) (lf 69823350956091)) (lf 69826438324327) (lf 1035937872303685656)) (node (node (lf 10404369013426299748362) (lf 1053967664244621376) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 14027399367) (lf 7969687075554907602964) (lf 14027399367) (lf 14027399367)) (lf 16712130745) (lf 9150485866255372320796)) (node (node (lf 1482925) (lf 1035944469373567060) (lf 1482925) (lf 1482925)) (node (lf 14698569875) (lf 7969849211738563002400) (lf 14698569875) (lf 14698569875)) (lf 3195179) (lf 9150620983040286703660)) (node (node (lf 11216124826914795126800) (lf 128658296356966) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7181459491) (lf 1071971072872398928) (lf 7181459491) (lf 7181459491)) (lf 14630469643) (lf 9150422830154240180278)))) (node (node (node (node (lf 286731) (lf 112162400469046) (lf 286731) (lf 286731)) (node (lf 434196) (lf 8855491124144743727206) (lf 434196) (lf 434196)) (node (lf 61029942616103) (lf 8781560015069509140550) (lf 61029942616103) (lf 61029942616103)) (lf 1144000075715018776)) (node (node (lf 12013723795) (lf 8855419042361449857082) (lf 12013723795) (lf 12013723795)) (node (lf 13624729795) (lf 6272568601973985820684) (lf 13624729795) (lf 13624729795)) (lf 16175194321) (lf 15435874328)) (node (node (lf 88521223397525) (lf 1080973869248593992) (lf 88521223397525) (lf 88521223397525)) (node (lf 129207314768067) (lf 7969714098252183502870) (lf 129207314768067) (lf 129207314768067)) (lf 3252619) (lf 9372062967922403770396)) (node (node (lf 11879637129) (lf 9150666041026793046100) (lf 11879637129) (lf 11879637129)) (node (lf 48934106603593) (lf 101166210678822) (lf 48934106603593) (lf 48934106603593)) (lf 3227993) (lf 109963242962996))) (node (node (node (lf 581639) (lf 8412697182392592056374) (lf 581639) (lf 581639)) (node (lf 105015642841255) (lf 7010438362724686807048) (lf 105015642841255) (lf 105015642841255)) (lf 57731273498697) (lf 954863182198259736)) (node (node (lf 117110136348821) (lf 109956934729792) (lf 117110136348821) (lf 117110136348821)) (node (lf 125358017413314) (lf 7010510422517748121612) (lf 125358017413314) (lf 125358017413314)) (lf 1859763) (lf 94568469331996)) (node (node (lf 1564823) (lf 8634112164368642523208) (lf 1564823) (lf 1564823)) (node (lf 5436465223) (lf 972859989864153110) (lf 5436465223) (lf 5436465223)) (lf 3244303) (lf 9371783753541599313964)) (node (node (lf 102266125508770) (lf 1117018059967332438) (lf 102266125508770) (lf 102266125508770)) (node (lf 16644776136) (lf 8191327239711350259754) (lf 16644776136) (lf 16644776136)) (lf 196615) (lf 1035926877187522612))) (node (node (node (lf 81000834017453136398098442) (lf 9371981917422762115126) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 34088820293674) (lf 972878683709308936) (lf 34088820293674) (lf 34088820293674)) (lf 131407411962059) (lf 1144016568389681176)) (node (node (lf 18143619768329) (lf 131948912230464) (lf 18143619768329) (lf 18143619768329)) (node (lf 1646665) (lf 8191246158425383026700) (lf 1646665) (lf 1646665)) (lf 16712130743) (lf 8855256896282189807644)) (node (node (lf 1466531) (lf 126457528238156) (lf 1466531) (lf 1466531)) (node (lf 131955422757064) (lf 7674638256163890004000) (lf 131955422757064) (lf 131955422757064)) (lf 3277083) (lf 119858310889516)) (node (node (lf 3288719399) (lf 8855464095949909688410) (lf 3288719399) (lf 3288719399)) (node (lf 1826911) (lf 1071961177267748926) (lf 1826911) (lf 1826911)) (lf 837769590141796363) (lf 8855473082258443518004))) (node (node (node (lf 5435957261) (lf 112162668904506) (lf 5435957261) (lf 5435957261)) (node (lf 11732696719070832541742) (lf 5534689831825006821388) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 110621361578709332299202606) (lf 13690830872)) (node (node (lf 102814874558611) (lf 1144040757645852736) (lf 102814874558611) (lf 102814874558611)) (node (lf 114912455614601) (lf 720657311219318804) (lf 114912455614601) (lf 114912455614601)) (lf 69826438225983) (lf 8486457122796149047324)) (node (node (lf 1368103) (lf 125358553464916) (lf 1368103) (lf 1368103)) (node (lf 5906276434) (lf 7674737335355692335136) (lf 5906276434) (lf 5906276434)) (lf 3309887) (lf 7822239241346715402292)) (node (node (lf 3691421747) (lf 131957099724906) (lf 3691421747) (lf 3691421747)) (node (lf 15369789603) (lf 122058139566174) (lf 15369789603) (lf 15369789603)) (lf 16643981319) (lf 100061330014262)))) (node (node (node (node (lf 548899) (lf 8412670160794827784246) (lf 548899) (lf 548899)) (node (lf 101167217918100) (lf 9372063008604333998182) (lf 101167217918100) (lf 101167217918100)) (node (lf 131407143526599) (lf 8191327255104513048646) (lf 131407143526599) (lf 131407143526599)) (lf 1026915279751708696)) (node (node (lf 7748434236364146507923) (lf 131953878499386) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235375299) (lf 6272586616372495335436) (lf 15235375299) (lf 15235375299)) (lf 132507124760752) (lf 17046683672)) (node (node (lf 720662262378037388) (lf 8486484168583169130568) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 128657491845314) (lf 828759098526138390) (lf 128657491845314) (lf 128657491845314)) (lf 3211529) (lf 8043591158634331406380)) (node (node (lf 1515657) (lf 1026940568519524438) (lf 1515657) (lf 1515657)) (node (lf 48934106505241) (lf 7969849215037097885734) (lf 48934106505241) (lf 48934106505241)) (lf 3318163) (lf 9371846808334429126708))) (node (node (node (lf 9740205138888510980100) (lf 125356540198966) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651925158) (lf 828750301493461000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66528037642341) (lf 1035927976698888216)) (node (node (lf 116560313417877) (lf 1144024264971190336) (lf 116560313417877) (lf 116560313417877)) (node (lf 1630279) (lf 8191120057635816423436) (lf 1630279) (lf 1630279)) (lf 8523817079) (lf 98966515908636)) (node (node (lf 1318945) (lf 8855491107652069310536) (lf 1318945) (lf 1318945)) (node (lf 6375989323) (lf 7969714100451206758426) (lf 6375989323) (lf 6375989323)) (lf 3178773) (lf 900814489246040108)) (node (node (lf 128655344099490) (lf 1117021358502264918) (lf 128655344099490) (lf 128655344099490)) (node (lf 51683154083914) (lf 972878686393663536) (lf 51683154083914) (lf 51683154083914)) (lf 900814488306286603) (lf 119858847760436))) (node (node (node (lf 13691617421) (lf 954865381221597242) (lf 13691617421) (lf 13691617421)) (node (lf 105015911211163) (lf 7305766411889671651336) (lf 105015911211163) (lf 105015911211163)) (lf 130857656139978) (lf 125351036977176)) (node (node (lf 48930482233365) (lf 1026940568519524416) (lf 48930482233365) (lf 48930482233365)) (node (lf 57730333745223) (lf 972854492306014220) (lf 57730333745223) (lf 57730333745223)) (lf 1144050661371723958) (lf 102265050841116)) (node (node (lf 15235080355) (lf 139651667968076) (lf 15235080355) (lf 15235080355)) (node (lf 1728595) (lf 8781442900588476366880) (lf 1728595) (lf 1728595)) (lf 3244321) (lf 125355869110316)) (node (node (lf 4228243499) (lf 9150621008329054142554) (lf 4228243499) (lf 4228243499)) (node (lf 1576329145188270158) (lf 108864000032838) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 1026922976333217803) (lf 837769590544482358))) (node (node (node (lf 3288604689) (lf 116560715481146) (lf 3288604689) (lf 3288604689)) (node (lf 17114325175) (lf 6272559594774731063308) (lf 17114325175) (lf 17114325175)) (lf 131957436268774) (lf 1026937269984591896)) (node (node (lf 14698111123) (lf 1144050653250650176) (lf 14698111123) (lf 14698111123)) (node (lf 14564270217) (lf 7969786154746709934100) (lf 14564270217) (lf 14564270217)) (lf 69826371108926) (lf 1080949679992782876)) (node (node (lf 10847144912192639614982) (lf 136353669906516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5906276372) (lf 972865487422292000) (lf 5906276372) (lf 5906276372)) (lf 3227975) (lf 8412535051706494795828)) (node (node (lf 12550840499) (lf 139654083887216) (lf 12550840499) (lf 12550840499)) (node (lf 15772442819) (lf 7969885257028256448574) (lf 15772442819) (lf 15772442819)) (lf 819740897712504856) (lf 1035927976698970166)))) (node (node (node (node (lf 1597603) (lf 9371900852629469298742) (lf 1597603) (lf 1597603)) (node (lf 531458844581576742) (lf 5460866824533992112136) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 135805726941351) (lf 8191327260602071187536) (lf 135805726941351) (lf 135805726941351)) (lf 954862082686615576)) (node (node (lf 46731190542357) (lf 9150611983537613340730) (lf 46731190542357) (lf 46731190542357)) (node (lf 14295867587) (lf 7969687071156861091852) (lf 14295867587) (lf 14295867587)) (lf 811091) (lf 1144039658134208536)) (node (node (lf 87971467526284) (lf 128656283091016) (lf 87971467526284) (lf 87971467526284)) (node (lf 5167988748) (lf 972878684648833046) (lf 5167988748) (lf 5167988748)) (lf 3326217) (lf 819749694476828716)) (node (node (lf 58827831877675) (lf 1144034160575987798) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426865689) (lf 8191327237512327004198) (lf 66526426865689) (lf 66526426865689)) (lf 3342697) (lf 116560312827956))) (node (node (node (lf 106507) (lf 136351656640566) (lf 106507) (lf 106507)) (node (lf 9076653868811560468630) (lf 7969714090555602108424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13282160193960349040712) (lf 1144014369366392856)) (node (node (lf 10256777027746147745798) (lf 14227767360) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 98531217821735768226848774) (lf 972878683977744396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523800679) (lf 9371756723147742019612)) (node (node (lf 1297054836503805968) (lf 9372026963314640552008) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7449862223) (lf 972878684917268506) (lf 7449862223) (lf 7449862223)) (lf 3162391) (lf 112161729380396)) (node (node (lf 26391299309580) (lf 125358956118106) (lf 26391299309580) (lf 26391299309580)) (node (lf 423388398255423514) (lf 972874283515314224) (lf 423388398255423514) (lf 423388398255423514)) (lf 1144008871808172043) (lf 9150566944242804670516))) (node (node (node (lf 647185) (lf 1035930175722225722) (lf 647185) (lf 647185)) (node (lf 104466155389082) (lf 7969885227341442498568) (lf 104466155389082) (lf 104466155389082)) (lf 1957999) (lf 954873077803057176)) (node (node (lf 1269787) (lf 15704342592) (lf 1269787) (lf 1269787)) (node (lf 48933703852041) (lf 7969669061156398088212) (lf 48933703852041) (lf 48933703852041)) (lf 8121139304) (lf 10469507100)) (node (node (lf 1482915) (lf 8855473095452583051340) (lf 1482915) (lf 1482915)) (node (lf 14698586323) (lf 999900283084193824) (lf 14698586323) (lf 14698586323)) (lf 3227943) (lf 8486529189186280128556)) (node (node (lf 1450033) (lf 128658162139236) (lf 1450033) (lf 1450033)) (node (lf 6913040483) (lf 999910180299456586) (lf 6913040483) (lf 6913040483)) (lf 524299) (lf 102266795671606))) (node (node (node (lf 1543675923) (lf 981886979388653626) (lf 1543675923) (lf 1543675923)) (node (lf 4362584096) (lf 7305577262904345001996) (lf 4362584096) (lf 4362584096)) (lf 1974385) (lf 704536)) (node (node (lf 1286173) (lf 954873077937373256) (lf 1286173) (lf 1286173)) (node (lf 58829040083011) (lf 936849887495585812) (lf 58829040083011) (lf 58829040083011)) (lf 17114587327) (lf 126454307012636)) (node (node (lf 15503515811) (lf 9371972926716181774420) (lf 15503515811) (lf 15503515811)) (node (lf 14564368533) (lf 828755801064947750) (lf 14564368533) (lf 14564368533)) (lf 3195211) (lf 102266661453876)) (node (node (lf 12282388643) (lf 9150621013826612281444) (lf 12282388643) (lf 12282388643)) (node (lf 6980149346) (lf 7969903271426765963326) (lf 6980149346) (lf 6980149346)) (lf 85767678558232) (lf 7822320307239519846454))))) (node (node (node (node (node (lf 286725) (lf 8855337975369133785142) (lf 286725) (lf 286725)) (node (lf 1482805) (lf 9150666049822886068324) (lf 1482805) (lf 1482805)) (node (lf 1892455) (lf 8781623061066245931070) (lf 1892455) (lf 1892455)) (lf 1053928081825431576)) (node (node (lf 12013707411) (lf 119859250413626) (lf 12013707411) (lf 12013707411)) (node (lf 1663171) (lf 666609717644263436) (lf 1663171) (lf 1663171)) (lf 62129789796400) (lf 14630469656)) (node (node (lf 17594132414484) (lf 1026930672914841672) (lf 17594132414484) (lf 17594132414484)) (node (lf 120410282221763) (lf 972858890352525332) (lf 120410282221763) (lf 120410282221763)) (lf 2040049) (lf 9150611967044938924060)) (node (node (lf 1515687) (lf 8855491114249139077204) (lf 1515687) (lf 1515687)) (node (lf 52232641372183) (lf 936849888703545382) (lf 52232641372183) (lf 52232641372183)) (lf 3260753) (lf 7822320306140008218676))) (node (node (node (lf 73735) (lf 1116992771199778870) (lf 73735) (lf 73735)) (node (lf 105015777091735) (lf 666607518621007880) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108016365720617126) (lf 8781650096957661364312) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 837769590141796376)) (node (node (lf 99516339626131) (lf 9150639005135377612858) (lf 99516339626131) (lf 99516339626131)) (node (lf 15369674953) (lf 7969714092754625363980) (lf 15369674953) (lf 15369674953)) (lf 2023635) (lf 1117024657037197336)) (node (node (lf 1269911) (lf 8855464086054305038408) (lf 1269911) (lf 1269911)) (node (lf 14027432077) (lf 7969849206241004863510) (lf 14027432077) (lf 14027432077)) (lf 3326221) (lf 837764092986343468)) (node (node (lf 129204227498147) (lf 16643981398) (lf 129204227498147) (lf 129204227498147)) (node (lf 136354006204616) (lf 7969849217236121141290) (lf 136354006204616) (lf 136354006204616)) (lf 3252619) (lf 981883680853770292))) (node (node (node (lf 42334217805837) (lf 9371972910223507357750) (lf 42334217805837) (lf 42334217805837)) (node (lf 136351858475188) (lf 891813890416492552) (lf 136351858475188) (lf 136351858475188)) (lf 60480320978986) (lf 1053944574500093976)) (node (node (lf 18143619768341) (lf 704576) (lf 18143619768341) (lf 18143619768341)) (node (lf 126457260597442) (lf 7969849200743446724620) (lf 126457260597442) (lf 126457260597442)) (lf 7986667575) (lf 100066027552796)) (node (node (lf 3422904355) (lf 119860458373196) (lf 3422904355) (lf 3422904355)) (node (lf 12396716465226540220432) (lf 747685506053357600) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3162395) (lf 981879282807259180)) (node (node (lf 11879686285) (lf 139652607492186) (lf 11879686285) (lf 11879686285)) (node (lf 122060489244826) (lf 972881985465417790) (lf 122060489244826) (lf 122060489244826)) (lf 1026919677798285323) (lf 136351522422836))) (node (node (node (lf 9961593105863934033926) (lf 109963645616186) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 69823350956087) (lf 936823496263729160) (lf 69823350956087) (lf 69823350956087)) (lf 69826438324303) (lf 1053952271081603096)) (node (node (lf 10537361555) (lf 1117018059967332416) (lf 10537361555) (lf 10537361555)) (node (lf 14564270279) (lf 828750302298767380) (lf 14564270279) (lf 14564270279)) (lf 16711884985) (lf 9371846795140289593372)) (node (node (lf 1876141) (lf 1080980466318360660) (lf 1876141) (lf 1876141)) (node (lf 981901281160872082) (lf 8191210140623480274976) (lf 981901281160872082) (lf 981901281160872082)) (lf 3244331) (lf 9150666019036560490540)) (node (node (lf 16174686381) (lf 131956831289446) (lf 16174686381) (lf 16174686381)) (node (lf 15504023779) (lf 999917876880851032) (lf 15504023779) (lf 15504023779)) (lf 15435874315) (lf 900819985864589366)))) (node (node (node (node (lf 548875) (lf 9150503894947532996662) (lf 548875) (lf 548875)) (node (lf 12416622771) (lf 9150639029324633423974) (lf 12416622771) (lf 12416622771)) (node (lf 65427989127239) (lf 7969930297422576746566) (lf 65427989127239) (lf 65427989127239)) (lf 819749693805658136)) (node (node (lf 14161207443) (lf 9150566947541339553850) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 7010438364923710062604) (lf 14161600707) (lf 14161600707)) (lf 16175194289) (lf 15704342552)) (node (node (lf 88521223397517) (lf 1117002666804428872) (lf 88521223397517) (lf 88521223397517)) (node (lf 119860459299010) (lf 720658410730946582) (lf 119860459299010) (lf 119860459299010)) (lf 3260675) (lf 6715425585324827770924)) (node (node (lf 12416508041) (lf 9372026969911710318676) (lf 12416508041) (lf 12416508041)) (node (lf 66526426882133) (lf 1071957877524906022) (lf 66526426882133) (lf 66526426882133)) (lf 3342681) (lf 8486403092794760036404))) (node (node (node (lf 1122313) (lf 8486484158687564480566) (lf 1122313) (lf 1122313)) (node (lf 135802505322663) (lf 7969669054559328321544) (lf 135802505322663) (lf 135802505322663)) (lf 66528037642343) (lf 100061329932312)) (node (node (lf 98966516703378) (lf 981894675969933376) (lf 98966516703378) (lf 98966516703378)) (node (lf 125358554284226) (lf 8191102043237306908684) (lf 125358554284226) (lf 125358554284226)) (lf 1728691) (lf 8412490002516081475612)) (node (node (lf 1826967) (lf 8855473093253559795784) (lf 1826967) (lf 1826967)) (node (lf 6376005711) (lf 8781650060673777647638) (lf 6376005711) (lf 6376005711)) (lf 3260687) (lf 11543248940)) (node (node (lf 128654404575394) (lf 1144039658134208598) (lf 128654404575394) (lf 128654404575394)) (node (lf 136354006204616) (lf 972870984980430890) (lf 136354006204616) (lf 136354006204616)) (lf 196619) (lf 1080962874132316212))) (node (node (node (lf 112711552966797) (lf 9150666024534118629430) (lf 112711552966797) (lf 112711552966797)) (node (lf 34088820293658) (lf 999900281473581064) (lf 34088820293658) (lf 34088820293658)) (lf 131407411962027) (lf 116553870213144)) (node (node (lf 48930482233367) (lf 136347495612480) (lf 48930482233367) (lf 48930482233367)) (node (lf 48933703852103) (lf 8781541968785162420236) (lf 48933703852103) (lf 48933703852103)) (lf 17114783975) (lf 9150404801462079504412)) (node (node (lf 1859747) (lf 128656551526476) (lf 1859747) (lf 1859747)) (node (lf 14027423944) (lf 7969786161343779700768) (lf 14027423944) (lf 14027423944)) (lf 3293467) (lf 8412697176895033917484)) (node (node (lf 4228259887) (lf 9150612001129799385178) (lf 4228259887) (lf 4228259887)) (node (lf 69825364451415) (lf 936857586492899398) (lf 69825364451415) (lf 69825364451415)) (lf 12214255623) (lf 9150620987438333214772))) (node (node (node (lf 2214731785) (lf 9150503897146556252218) (lf 2214731785) (lf 2214731785)) (node (lf 12819325111) (lf 5682263784414951669772) (lf 12819325111) (lf 12819325111)) (lf 132507192090855) (lf 1117004865827602456)) (node (node (lf 120407060603027) (lf 1117021358502264896) (lf 120407060603027) (lf 120407060603027)) (node (lf 119310502125705) (lf 828753600833699860) (lf 119310502125705) (lf 119310502125705)) (lf 69826908110942) (lf 8855392004271011168284)) (node (node (lf 56628540203047) (lf 126458065109076) (lf 56628540203047) (lf 56628540203047)) (node (lf 48384216547348) (lf 891800694129475616) (lf 48384216547348) (lf 48384216547348)) (lf 3350935) (lf 819754093999734836)) (node (node (lf 3959857203) (lf 136355146301546) (lf 3959857203) (lf 3959857203)) (node (lf 15772475619) (lf 1071978769453793374) (lf 15772475619) (lf 15772475619)) (lf 16643981323) (lf 981884780365217846)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486457137089800208438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499191) (lf 9150666053121420951658) (lf 1499191) (lf 1499191)) (node (lf 131407143526567) (lf 972886378143219782) (lf 131407143526567) (lf 131407143526567)) (lf 1116987273641295896)) (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (node (lf 13758963907) (lf 828747003226963980) (lf 13758963907) (lf 13758963907)) (lf 974947) (lf 1053967664244621336)) (node (node (lf 87971467575444) (lf 9150566955237920948296) (lf 87971467575444) (lf 87971467575444)) (node (lf 1679437) (lf 7674638250666331865110) (lf 1679437) (lf 1679437)) (lf 3227913) (lf 98967589650476)) (node (node (lf 12416589961) (lf 1035947767908483158) (lf 12416589961) (lf 12416589961)) (node (lf 66526426882073) (lf 855775195645329446) (lf 66526426882073) (lf 66526426882073)) (lf 3342687) (lf 112162266251316))) (node (node (node (lf 9740205143286557491204) (lf 126456051843126) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653869361651925142) (lf 7010483398720960593928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 62129454227529) (lf 1053942375476805656)) (node (node (lf 1237015) (lf 13690830912) (lf 1237015) (lf 1237015)) (node (lf 56630687899719) (lf 8781415867995595816972) (lf 56630687899719) (lf 56630687899719)) (lf 8121147495) (lf 8486313007608072929308)) (node (node (lf 35736342732825) (lf 9150639012831959007304) (lf 35736342732825) (lf 35736342732825)) (node (lf 7449731147) (lf 828753601236353050) (lf 7449731147) (lf 7449731147)) (lf 3195157) (lf 8043681230626878980140)) (node (node (lf 1417261) (lf 1117024657037197398) (lf 1417261) (lf 1417261)) (node (lf 51683154083866) (lf 1071957878195994672) (lf 51683154083866) (lf 51683154083866)) (lf 11543085063) (lf 8412697181293080428596))) (node (node (node (lf 112161730035853) (lf 102260353269818) (lf 112161730035853) (lf 112161730035853)) (node (lf 102816351084699) (lf 7674701293364533772296) (lf 102816351084699) (lf 102816351084699)) (lf 130857656139946) (lf 131948912050200)) (node (node (lf 48929945329673) (lf 1117012562409111616) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933166964745) (lf 8781650055176219508748) (lf 48933166964745) (lf 48933166964745)) (lf 2039929) (lf 9150422815860589019164)) (node (node (lf 12013887651) (lf 8486529206778466173004) (lf 12013887651) (lf 12013887651)) (node (lf 5839167571) (lf 855785095008075808) (lf 5839167571) (lf 5839167571)) (lf 3277089) (lf 128654404042796)) (node (node (lf 4228243495) (lf 8855491117547673960538) (lf 4228243495) (lf 4228243495)) (node (lf 17114587355) (lf 1071965575314260038) (lf 17114587355) (lf 17114587355)) (lf 1080966172666970123) (lf 7379535399074901999670))) (node (node (node (lf 5436088337) (lf 8855392020763685584954) (lf 5436088337) (lf 5436088337)) (node (lf 139650796044470) (lf 6493920523659648335884) (lf 139650796044470) (lf 139650796044470)) (lf 139654084813034) (lf 1035944469373550616)) (node (node (lf 14698373275) (lf 918844280918343752) (lf 14698373275) (lf 14698373275)) (node (lf 119311039013001) (lf 855785094202769428) (lf 119311039013001) (lf 119311039013001)) (lf 572022031244836926) (lf 1116978477548617756)) (node (node (lf 10847144912193109417990) (lf 139652204838996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564368595) (lf 999887085186564128) (lf 14564368595) (lf 14564368595)) (lf 3260743) (lf 9371765743541136310324)) (node (node (lf 12148170915) (lf 139654620758136) (lf 12148170915) (lf 12148170915)) (node (lf 15772442787) (lf 8191246185913173721150) (lf 15772442787) (lf 15772442787)) (lf 85766202163224) (lf 1053942375476887606)))) (node (node (node (node (lf 13020446866) (lf 12214517814) (lf 13020446866) (lf 13020446866)) (node (lf 531458844581576726) (lf 5534689829625983565832) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1108016365720846534) (lf 972891875701358672) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 12080021528)) (node (node (lf 46732801155093) (lf 9371972912422530613306) (lf 46732801155093) (lf 46732801155093)) (node (lf 15369609411) (lf 8191048000041778364428) (lf 15369609411) (lf 15369609411)) (lf 811059) (lf 1080990361923141656)) (node (node (lf 1319067) (lf 131954818023496) (lf 1319067) (lf 1319067)) (node (lf 5369339916) (lf 999900282413105174) (lf 5369339916) (lf 5369339916)) (lf 3195149) (lf 8043600165833586163756)) (node (node (lf 90067113590792198824411146) (lf 15301640278) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526426767385) (lf 972868785957175334) (lf 66526426767385) (lf 66526426767385)) (lf 3244399) (lf 8486457135990288580660))) (node (node (node (lf 221195) (lf 139650191573046) (lf 221195) (lf 221195)) (node (lf 12416639157) (lf 720650714149552136) (lf 12416639157) (lf 12416639157)) (lf 13282196222757368004680) (lf 102258876825624)) (node (node (lf 10256777044238889312262) (lf 1035944469373550656) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 98531217821735768159698950) (lf 999900281742016524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523800663) (lf 6863008536317934354460)) (node (node (lf 1297071879269580816) (lf 9372062992111659581512) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1712209) (lf 999900282681540634) (lf 1712209) (lf 1712209)) (lf 3227927) (lf 116559775957036)) (node (node (lf 3020242956) (lf 126458467762266) (lf 3020242956) (lf 3020242956)) (node (lf 122610245066955) (lf 8781623053369664536624) (lf 122610245066955) (lf 122610245066955)) (lf 819754091852234759) (lf 125356405981236))) (node (node (node (lf 90119) (lf 1116994970222854202) (lf 90119) (lf 90119)) (node (lf 102816283967642) (lf 8191246156226359771144) (lf 102816283967642) (lf 102816283967642)) (lf 62129856929895) (lf 109956934729752)) (node (node (lf 50031738724379) (lf 16107044928) (lf 50031738724379) (lf 50031738724379)) (node (lf 57729796874249) (lf 675621314945531924) (lf 57729796874249) (lf 57729796874249)) (lf 8121139288) (lf 1116978477548437532)) (node (node (lf 1876131) (lf 9150621000632472748108) (lf 1876131) (lf 1876131)) (node (lf 14295916739) (lf 101165808025632) (lf 14295916739) (lf 14295916739)) (lf 3260711) (lf 8855464070661142249516)) (node (node (lf 62126769446959) (lf 131956697071716) (lf 62126769446959) (lf 62126769446959)) (node (lf 7181475939) (lf 972891881070067792) (lf 7181475939) (lf 7181475939)) (lf 13690830859) (lf 8412553067204515938358))) (node (node (node (lf 1812111379) (lf 12482953274) (lf 1812111379) (lf 1812111379)) (node (lf 35738289045536) (lf 7453151215494289850380) (lf 35738289045536) (lf 35738289045536)) (lf 62129856913489) (lf 125351037157400)) (node (node (lf 18143888236565) (lf 116561655005256) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979623499) (lf 972878684514615316) (lf 58829979623499) (lf 58829979623499)) (lf 140203773386943) (lf 128653330300956)) (node (node (lf 15503646887) (lf 8634112170965712289876) (lf 15503646887) (lf 15503646887)) (node (lf 118761551708308) (lf 828759099599880230) (lf 118761551708308) (lf 118761551708308)) (lf 3293515) (lf 9371783757939645825076)) (node (node (lf 12282388627) (lf 9371981942711529554020) (lf 12282388627) (lf 12282388627)) (node (lf 6980149346) (lf 7969930293024530235454) (lf 6980149346) (lf 6980149346)) (lf 981870486713761816) (lf 900819986804178998))))))
set_option maxRecDepth 524288 in
private def p22802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x340b94d25850a0b9c161426d849609b2671c28305b2322615d8cc30069159e1f784548a67330c019441b843202ea112c2eb018a0894161441587ee338a148c415083612c20a2c14503a6092c0d185670aba08646444225844a08ac147c291051e12c2295c04103aa14ac29980150af60ae264cc04103aa3262295c04103aa092c2954c91992205ca664c219199215040b84d2399a60aaa690c32700a532be1ac83b482eb32bc0ba4d1f865e1672665cccb0095347624881e89a37145c0194d1987ba100268bc3b101c9345612580e09a2711e423b83ef08b5344666982ae9a1f05cc00a82ba9a1b0fa422d4caf995e0af2685c049014614e42904d098072333c1a144ff89fe11e2683c2850585341614282aa9a0707c41274d01870e030267fc15d003d33f622d83e907ee05aa67dc285059533e60a7816a99ef0064046821502d533d6653803899e7329c0184cf1864e0152677c50304ed334e1458289096133360f6820899570d0418d4c8b86b20db2630c37d075108ee0668cec846708cc254823a8b5305dc65782ba8b4f00ac645455980561562286c1cd0a19142e016850a833f01040cf430580860c122d2c1d719a50afe19a82be8b4700f4666400180f200022adc1d30ab5168616e8c60806b009c01a4031804e00c201bc027006d00ce013803281c300fc0704171805605c2071c03f01c5039601f80e4857700b415d4049807a0122181c04306050ae601682b8857b00b415e4175805605d20bcc02b02f105de0158176818300a406040bd805202f205fc029017d0c060218300809700f4025404d807a01320d1c041034516362d3858c8a73169c29c459d8b5232aa2b7c56f0b49165e2b7859c8b2b15bc2cb458f8ade163a2c4c56f0b11164e2ca85a28aaf16842c9450f8b42155a00bc50f002d32260158c8899db020405dc029017533ae14682c299d313142514ce781b204f2672c03f00fe03fc0704ce387ea007a670c0830189332601582191991145e28b85a70aaa04f266fc2eb06a5151e2d4854699bb01f406380ba99b7006c1584cd9810a007a66bc01d056114ae29581a28a5f12fc2784173805605ca033c52f00cd255e18c895699ab00ac10c85588da70d6c62546bf8d7e099c369413b84f204ea661c5710a2515ce2a485729953330c09f45598ab2019a644c1d3191116ae2b9857d8b5615f2294c02700ce14a42d48513006a001c645457580ce32a405e452d80ce14a429685a90b4e144c2ba803300120ae2669c03f19a5146e10c851a99a7020410c856a8a1b01c419c84110a1921f6125838710f914ce299806699a3009c06680bc860b110c1824ccf994e1612286c2d9004e1432655c52900cd322e64581728073009c01c4c95819a01bc0e6851a8ac3009c643451b804e146c2ca856102e200440038c948a37009c28d8543195515662ac81768ad316542b4457b8ade15ea2b6c56d0b2a153a64cc24b00ce32640704c5780ce0d2462b8528999b009c03480490066332e65385209993020405d419f8496067a663c041033d3316132827a998714fc2aa4cc18b1215bc29345258ad216542924cbf86b20e741b745318a62019a65ec0c7041532ee0f7820a997310ac26e4cb783e209ac1274cb583de093a2b2c1ef041106860d0852b80ce14ac2b2455d8b4e1572656c555194f169c28b456b8052019c65480c08a3f16ac28f41e58ad607922adc0410056051465681a10ab6328e2d585648ab3329c2ae4511805632b2285c5590ac2142c28885130af2328a659c52d00cd143603385290a5a142c28685130aea328e65180349963169c2ba4caf8ac216542bc4cad828a05ca15fc283070e0afa655c031000a02ea652cca500cd14fe2d3853e995314fc653c5a70a5932962978c590175328e00482ba8a7b16a429e4c878062019c64385128a9b16842a64ca185ca0ab2648cc910ab1327e2d485588a9316ac2a44c9d829606d22b8c5a90ae1326e0338c998a9214ae2d5852a992f019c294850b0aa204f22a0c5410b42157a64ac0bb0062324e29e8c918b52144a29bc5ab0a6d323e2888560991b0f7c2224c8b8ac2019c2888530991305140b8456b80ce15ac643c5a90a51321625a84f0990712f42784c81896a137263fc43b09b505560a98155096131f606f810698f712d42794c7983ba09ea63bc1f3042931d60a7801e98e713042794c718172087a637c093012212c2636c25b04ba08040d74c6b896231a600c801b07f1319e0ac81ae98cb1304133821c98c70e34531c35706d9297600d82aa829b05340a5825e92bf097c4aec14b035d256e1088087015d0006196848500012566146830e92af255c4ac8429086a257a4acc961085625724abc95b12b210bc4ab4a5b94b6298c1688a5c94b7318453382d514b5318616d82cf14c131662d08540829f05340a784b086cf02241b340018012000416882b918b20d1262fc4cb09d10d1e195834698bb0bd401d4c5b810602c262cc57118af16a42c04c4f850e313a62ac2e518a70a141624c5185e600ea627c321061d31360b1801e98970bfc1da4c4982a206b2623c2ff0891311617f83ba988712e4620c39709bd30fe4b9838f134930f625d84de98770d7c1b0801e9873137c61bc49b041130d60f1848a986707c4131824c986305440c14c2f903e0e4c4014c2d83c606ea615c34112a5) (q (ReplayFast.packedGroup 6 0x34ea74ec28d06213a6e1c786f29d3330f43b84e9782b6007a74ac4d509613a4e09b868a9d2330ec1bf82870152007a747c3cf07693a3625f83cf09e53a2e266824309d13a2661e88389d0f0a1c00f4e85873e1a2a741c2a3075938fe1518e3e9cfb39f448e4e81879e375266cc37f050e336273fc03b033138fe4f789dd123a38fc4f84e7d8726268a73dc465139139e609a827c9cef066c6944e75871e267a739c50713c139c64f884b51caa137a737c50713dd39b625082089cd71304734c26709e1399e059811a9ccb05fc2114e63803602ca730c4b50732137a72fc2711cbd26661ab89989cbf13442804e5d836a007418a4e5b885e13724b3c39312cd39662178c809caf0e6448e4e55871e268a729c26109e1394609382369c9f34c43d44c1398261372726c3cf134525fe4bf89868387070c0cc4e4b8996107a4bfc46312fd24be2308465125d3926230846513cd391e2308465130124c61b384b08b4324c42d04e45879e2682721c0a1013e17da720c287062938fe21c8c809c7b02240594e3b88be2612440c265110124d66d584db09721eca496c92d126938e61c78d369c6f02846ca4e35893a0db2719c463190538c604f80a10c0138be050820c9c5b099413e4e2b82a206d2714c36f0942082a0cfc337033d01260e7804899ef020c67b4e27885637da2b4c0730ad136060158d8099cf01bc67343d5865e0f52712c2f118c109b60ea826c9993075c6644d838676360a6bdc42b1af50ef61ad83bc860b0cdc18242bf805a0afa2d1c0210b45388e2148d6099bb00a466e4e2183ea0962633c44f18cd387e14383109c3b03c470dc3c7095e097a129c03f0082094a70cc0f11c11385e0fd82349b1b027c6c64e15886a1382709c4bf09dd14b62968003001e14ca708c4ad0849109e06684269b1712bc11c4c89992600ca59ac1f504b511d622884748a1732242854a9d953a362c59a4e0f898612e425f8a149c1b0f3c3694e0b886e10c421d89fc9bb3071c0f44c0f925a24cc22f8938925b118c230892c94cf134c52dc3e7083d24c64988a5a8b4324c453385a114d524c66ec8c0e924f10a421b8435126124964948927124938261ae83c69c0f12c46698e0587e6007a701c151035d38061fa830908a935ce0118d729bff05240c14dfd95e6064c5114dfb839e01e42428c569bf30e441cb89749bef12dc26e4df5821e014a6f9c46f084537c603a8574953b041407f8a9c9bdf129c257823c9bdb0e1c05e4deb8642313c6f4cd550555379e0e680710a3537960f182809bc70c940294de1833a30ca6efc46304ce320a6ebcdd706a537765118af905a62bf26edc5450b2a0f526ecc2d705b20b4c60f451183a61442609c49b0415303e60782dd05be305a607cc0f05c2304a213c1d70a35108e21384a50845375e24981989bab12d42774dd3861611526e8c26518f50c06141830086e30d5c1b84c89802a001c6444dcf897e13ca5e9c2d317a5373604f83749b9729340678a2a9b93031c5154dc79b8e03340698ada9b8f2b9c0648b089b8b05e42a080c09b87141c1a94dc1819a2d726dfca4f163e0324580459384ce31ca2bfc3e7084915a628c857705a60ae400480328a9f1144229841e8a17142c0b94525864a148e143830e860701fc08180e2833f0c0c23585930afd012612581b90092038400280110a4901262a7854d0ad2148c0cf8007009136f61d980e48a4b072c2924dbb8102030214ac295096136e615682b106fa0be2298c53108d511362268db7852a0c42085c047021536d625b84da9b6710d46404db189320dba6d7c4351b5b0ffc24b84dc9b5712d426d4da9893a10026d3c04f0391369614d801e9b47099c13e4c91992200d26d0c4c507c2128a6cfc1f104d636126cec43509b935961358d649b3711742784ae195ce2b840808a789b3310d46cbc4bb09b9364e0f68d929b2b07b41054d938136082a6c8c46d0a63164c2984c7187be0ffa263c4c718e136361ab839106dd338e1ef819d05fe112a574c0210666338a571cae915c52cce25d821e95d33634574810315492b8e5718b329b1f0d641b74ae395c6041454c4d8d81fe040453d4d8b82062a9a6c4cc930175361e2328c829b0b0674126415782ae05642584d8388260af26c0c1d7196507160e280549aff070c6bec14b035935ee21c8435125d249e21784330856249a6bcc43318522e7c2098c169aef0f7c2004d7583c609ea299c5330571088654180d114d9086e10d849b0441331e0108319009514960dc80490a4a331a679c08101c1148667985209ae701c40184d7180fa02045374575805215d26b7c4d3096135b619d840b057535ae12a81ac9ad3011c18f4d67888e09840cd82589acb06742308baa88cf0f4423384ee9ac7013c08e4d6187ba0ffa6afc46109e1357614682c49ab7127c2004d59864a355e14382aa9aab0d741bf43bd879e0ef26a9c26504a134ce01e80411a653546078811a9a9f12d469a4d4d879a13ba6a5c1ed04ce087a6a4c2890555351e0af801e9a8b06a412f444988c211226a1c3e908a9350618583c49a7f03c41e34d3d896a137a69dc36f0932137a69cc35d078934de25c84de9a6b0e2c26f4d3383c606f2698c38f09bd34be0d484569a5b06a412c425383de094a695c4b309bd34a61ef844a9a4f0d641dd4579805615e46588c8f1966) (ReplayFast.packedGroup 6 0xd6478d89551a7a0f961c7894287c739341db409988ce02644a040e1999a204a04cc46712e20a6c783814d01ba39b46224017802e119c79480990f46322c3de4099802e119c1f58f290132322c74c4099802e119c1f58f29187a1db200bc3eb1e3e119c00b80991e7a27bc2828ee88133119c4a08975102623fc4b5897109760bfc26f8ef109b9005e2338ef301fa092479e883d12a627dc2f785ed1e5e27144f78f4103da130425182ff063a3cac1f283e3004a0264070854d002d3cf679e8ccd1e4d3cf661e8c8b10553bce4a08975102625dc47f896b12e20bfc25d8ef309bd0fae78f83eb1e793d0e04f866a9e83254c79789c5188a27ba79ec1fb1e793cde79b8ee09e7f015408d4f3d88ce254c79789c513de3c6e78d8c449e770d646224f37803a0aaa1f5cf1f1e6e119c75e84d103f6352425883eb1e453cde79d84671e6e3ce279dc4671e3e3cec4bb894111fe25ac4b88d3d05fe3bc279dcc8112ed35be1f38d6e9e73248c4e3839919153cde7908d3c87db0fb41f58f069e6b0a7c0a68f06902f12ec25b88169e6707b425d821c9e6312dc3e84d87932226246c389829e5f2714796c35912e93cae1b989749e531f1c3c683990f393c9e409839910053c9678082589e433c8473b8f129e47052c7834f2192c625d41c988fe9e3f119c14f8f011e0e006405980e91e193c7614f815f1e0d3c4e490838d134d3bbe2178df6995712d425d84b71099119e150846702c63c1a233c2a9054e3bbc789850508ce1ed43cb87c30f8a32ac3c64f138552119c7894f1b81ba257a78cc3cf18953c5e1f0845f088d1dbe25d84b90edd3c5623b841e9e271ed43d487970f8638343e44935926a3c4630f83970f513c3e3da8797188a1f0a3d7c7af1886188a786c25b1e17048c08b478f88761e3a77ac78d08761f12233c4671ddf0d740788eef0795119e23385031de93c26780825a9deb0aa415384670a0a3bd47818ee91dff3c1477f4f079e02007c0768ee09e0b3c141cb839f12093c1633083930cf93c0e0748ede9dd33ba44e24f018402080c00f4eff9df2137a77acef513dd3bf626f8efb897612e43f64ef9897212ec40f4ef5923a25344d1446788ce38640788c6c9ddf0aa470f4ee993e6254c4908cab85fe32aa709c43b09c1359e1f084651ace320a674c4d302fe0f9c210446788ce27c44e382a9054e255449182ff06360d044fa850713ee26a44a6c4b919d1119e4a68ebf08ce270c23088d31c2639ac4154e13932612fc7298eec88cf0aa475f894d1c260aa42334e1388c211144a18c47879e384a222c46105fe311c77484450336098424e825d01ba3112233c95105fe119a75fc9c111ba268c25f83cf0b2613cc7778838929b141c4a689c505420a9c4898ef5137e3be473ecccd105525361548e7d0a0e3afc17f895305420a9c47c8ef5129a3be4666880c9deb10cc6404ebf8a0e3afc73a82a71a7a08240f68c2e9d7f141c77a8ebf05420a9c77c4ef585420a9c77c8eaf1de93be60fd83e709a612c461d81811def0b0c2124ef5929a246c69e8ef399023bc616d831a9cfb141c4f78d3d054e39f2636c13118d93bbe1308eec9d1f0ef44b14df18312108a65ec35b1d1d119e2f589c313ea237c75789e707ce3bbc41d81ed0982099c2c9821f1cd6119c13d820b04fa0f3c03e8cbd08d237c2777c1fb09a612c44d283551d1d3bb60fd8eeb81d2096a774c461088a125c278428183c60a0276fc1fb04e2096a75ec1fb04e20962733ce1d1d7a399a71fc4b909b931e666688388627141c70f8505062631e41548e3e9d9f11ec24a43138a0e0c4a545c0b915150c4e7678edf06253b9e2698ee587e612c276fcd771dbd3b8e1e789a69dbf31e476f82a913c1380e70182589dc306bc12f444b84ba066c2254edf9aee3b3c189850518f20aa44f182a3096a246474284de9dbb0a1c1564edb8872137276ccd3d09be3b5e25b89ea9dab33ac2114ed38cb6310c4684ed19b2a30f404b838b06fd3b3e63c835d01ee0f1a766c26704f53b2e0fd84cd09613ae675c827a93370d641ab899a9ab7356c1044ec988ca12f42774ec7879e267a759c17f1d653b160f582589d870e3c4d44ec1813e34ea75fc9f71d5e27a263ccc791c810c4e143831298f3141463c4ce98726137a646c1ed19d131e664688bd191a3b044b88c791c3d0a061408ebf038131e619082fb0412127c0f5844b088a066c22e8259092a098463c4ec1991a1e7275fc10504193af607883c7095e096c1928eb182460462754c1fb1d4f134c11c4e77871e0e644824c8d9c3e3a8464683071a8d39ce2698ea69cdf0f0c2584c8d991a39bc6468e729ceb333441e4c8d991a39d437f80f1078e12bc12d8123022e025c7544e75991a0bec73a8e9b1cee387273ac6fb01e20f1c2578e7504b6048c75881169ce735dc7394c8d9c3e38bc3e18c8d0a0e1f1c3b98c3d1c370e3c3d44c8d9d420c1c17d87bf1a5232340cd8e1b078607ec3e484650f82134c70284b09d77131465c4c6583da319275cc1dd09293ade22e8e6a852b0a4c14a4eb58a0e1f1a757c3e108ca1112733ceaf00aa03c47334eb389a6385a758c0971a7506fe02381be9d5f00640d74ead808e0c72755c1eb041136d62158db49d53395469d4ea782fe1092752c05303913a6e74d8ea389be12641b64ea186ca03e41e34e9f8142))) (q (ReplayFast.packedGroup 6 0x4747c1c119010a02ca767c34f1d9d214642888f49f03048c08a4f7f82523ac2707c01f01da3c224d9ce0f13653df63ce8f7b99161ed24dacd8513693de60ce8d529eef08ac2584dc9833a06ea6e3cdc7146a37245114f7588de115a7b9c3e908de3d9c22b8f7198923b527b7c13104b51c6e13382650e35093e132824e9e0703bc7814f6d891e355c6a14f6b829606ca7b4c1f504292b766ab8f66945f219c1cc8874944b28bc5758a25019a2b72586c07d017928be51e8a2f01a62c3251ec0c7019228f2149c293061d3d3e11c8ee9825a08d23f2c2090aca07b43f24ee39dc627122b6ce0f1dd109b603f8d150ada09b264acb7514d62ef45968c95173d1da67a787689a9713046a548519156098c4284f6787d23d9622d814b1e95253e1b280ef129d3d8e07583c69ec309944374f5f815203b47864f5d88de350a7accc4d1e8e3d627a0c4d3172a12c278dcf1b1e813d6e1ba89909eb3029c10a47d784ca1f5a7abc0230065067e221819e9e6322c41328f309eab3d2c0d94f539186099443c4f518472023c2584f4f943206744554f4d85a20b7c5234f4b835a116a7a4c0a7003d3d1e0fb81f9003d3d1665584de972b07f45ca4c29985230142768c24972b07fc00f450d97fa29645dc8b9517ea010c2864f4190be09ac3fc48a7914e11944514f3d97ca13b45e24f3b85d22f4279ccc3b003e02a41bf4f2b93ee3cac4bb4f3790f615943d24f35809e0ca2798c865079e218a3ecc26504ce1f62797c8e1117a0e644584f2b8732248a791cbc7176a09e45ad464d84c619324b5c963079e25aa78fc6871e3b0f3c33e452d805a14b242ac85504d61faa78dc26704ca1f9278cc0eb07953c4e132824c9e1f13347874087810e02242584f0f83fe08d2783c2651c653c0e1b283c69daf13746408ed6936712dc4d94ef989ba32047984ef387d2148c22d48bb91760e3c45d839d0ca122ee45d83970c9d3bb67898eec9de326343538391136d19c61cc86708c231cfc1c7839d0c2119c61cf86709ddb25a433d839512013bae07883ca9dd312f44d84a11885a28424ccc35913313b0e53189b49d33099c6ba4c7984e63baa1cdc42918e1005e63c80171d320e6c4f08ec1933e0e5c3454e9998f2005c1cd89e11a6e267a63cce9903ea35dc3e181fb18f13afe02a81189d573be426e4e0587e238121f5c3f307d53a66074895e9d1f12244b183970ce53a261cb86949ceb3b0c4bb4e57815a395a730cd371351395e0ae8cff18760dfc726c299075927c6269817f07e20b0421249c1987a268e69b882092a333041a144f781ba2542244c39d071e19f21cdc0170736141c4ef8489137a268c41a839b002e277478189e308c2267c77683cf097e098427b499d848226724d1c39b002e236428389df13ba140c73689e2873735dc1cd87c30912270466688391e0627c44d18eed04c23a321cdcd770736140c75f89f09c2f019c2ab83d29c0707ec7018e169c930524706ccd3003d349e4158267138d31b67248e4d13e926760568214928309846ba491d813e083247cc24509d122de25f84c110411d5e2308756891322dc2578488916f03c46368d3e8eaf0f7c223448981e2257a233c42d1ac1111604f8d9487db0a3c16543e38166045a1c6c38d120a0e44330401787c6005c078846718da22da1f1c017073703c40fa895e802f005c0b485030ead026604780c4802f0f8c00b81690f69005e00b82a508ce005c1f181690f3a0d6404c401787360fb400b81f512be03b414f8c4c87db0e6c00b81f508ce0fb44b8897712d6250417f8f3701ba3a3a1f6c39b088a12241f689ef1cae322a244c9131cc22712222cf3913ed0fb6233839b002e07d41f68f3701ba3cec730895287db23e479b80dd1e750e6e1f184670736141c14f83ed0f921f0c3c2879d0e2e1ed43e28f3501ba349c17d848887db3c8c0fa8e21076f04a412f439b87360f8c2338797128225544a381f506b23cdc4a180dd079e0eda1cdc3e308ce11141cd896312e225dc706896a87370e6c48989c1071a0fb21cdc359123a0db41c6c38d073619f248ec91d12463c6448243ed83ea0db41aa835707da12c426589971ace2672222c7c90f861ed422285070f890f8e10383e29ce300640594e6d88c239aa733c4bd121139560f1848687c71d5c28183e31d56257a726c45f13d50f8e07880dd08ce3c741f18e4d1caa399c4c98d8d0d0d399e1ac8c45076e397e1e789429cab255479d89c69c9b25ac4a08c4506b6258a1f1c971138227c41ac83e2891311840f18489067e0ca402281c09897118426084ee92a3025c08b4757802e03c478f875712be0a6c257894f86220f2a3abc0171e3e1d5a45bc0f11cce0f223abc46701e2355c6a483ca802f005c3e3801708ce1e7471c87a881333c3c06e895f0402080c6d240179e3e005c04c89c487d705f421240998132119c7a080dd1dbe39d204cc09913de0d644a989f71dc6312a04cc46712e9005e00b809887cb0e74760409988ce25ac71c8992802f3c7c00b809907d61d5c1ac83e5188a037476f8e391c990f961f2873d1d7a14140cd8951185a22da3abc94f0eae395474447578eae0d6476f8ebd01ba14140cd8d27076e27b41e688dd03c6397c0de845d063212221f5c3eb101a0e3c726cccd103d203661e85ed9a7a20fa1f2c80d07ca30f21f5c1fb1ce2) (q (ReplayFast.packedGroup 6 0x1f5a462c81d10f6098c4624885910a20a413188d09ccf12fc7334fc582fe0662572c23f18ed2a7654e8ae49f872d5c0668b189f83032457b4e11831236f62548e108ae7134c0bf8425095a08d215fc2bf0ae636f27dfc187084534c626783ef1a61081600e801b04093b962678ee49f7b0d8c7d04fbb803e03e4784461b803606a41018d0d04be03e41874487885e121a24fc61b0c5a02842fa4209893e08227dccc1f0d19330e6618c289f6f0e7434646bb8de2027c35d47b18f62027c34247cf8d42027c3e74fb59e3e1a5211ec4d304793ece1f784569f5b0fbc2388456983f307c34585050d22140c34984351f5a13727d8c27103f63b7c7d7c12704793eb625c867c9f57098c13d4fa9810e007a7d3c17f1f4711c41f78fa29f4b04b411c4fa3899e10827d0c3cb02560f127cfc1a504bd34c6238841e983f307c1f382a90ce60a7c1528f9f1cee30f44658630983f140c3498c1f0cfa12e469882a70ce5307e28286910cc2307c21d8f9e983f307c7cfc5030d25307e33685050d2219841a0834d09ae0eb43308c1f1f3b0b347824f6f82563dba7ccc01d1e493dd613581f1049939be737825e96630fbc7ba48ed91da2cc47cc4f9b810a02241e349b988de159a476c1051f3123364d886a10722260a42ec1d702ed16a620881d70b511fd6476885d04d61fd2440c8cd110226e2572ca8315ca04045754f99954603fc54b4b3182062cc26e5cdcb01b2033458e4f97810202f27cac087015d3e4e04080e29f230f042914f898762148a56fc0cd15bd3dce23b842082af055c0d64f5d855a3d6e00d80ae9e6310442854f2f804200ca795c2fb07893c9e020803f15293bb600d82ac9dd7007400d820519a532a665480ba9c4301dc09e4dc18242045a2d3c28d059515e62bc82bb001e00542d34dbb91c61c1409b86949b6f0c2c1e54cd799ae05aa6bcc0ad18ed16462558db707950f4e1e980e30a9216424cec1f3133935660bf84d31a770fbc2104d15861a0f12679c7030c02310c3794cbf871e34f2652cf090116007a64dc413081a2f5256ec02300fe03fc03780e315ba00ca631c383161930a619982830571309e1728d0682b306c40d6815908a93096228847698370fa422b4bad971208645e34ba387de34ba58fcb1f1b82293a5cec451062128be06480c7147d25ae25684a5047122c61c3850c911707c4131821c90fb06a47104569865a15a23f2c4511cb914ce0148ca48a1b03342b482d318b2334400980050a6509fe0af8da484db078c13f423186b2074e04e836e833f2bfc52680c9163903060b481670181051613284f08183074c154840502be074c631829f003e03041b280ef07960c2c0d981d302be0a7c00f836501de0f2c18583211ab23c0c1e6807b01fa067c4658ceb0289067e1e6807b058a051409880c308f62e7424a4145875e091c13b81451e5e3cac2c98f26828b2f7c59e8ba3157a2f445e3832d007e34540ea806d005a326a060cc63145e318c0af814503662eb40e9829f003e01ec1d780fd0182101c1ec88cb048e09dc59e8ba317ce2f1c68a854b0aba14445c48185031239045da8a4d17b6009c0388cf28183057c0e9829f003e0304047808d01863a52060c1d3053e0b1c1ec8c6302be05145d6801f00f60ebc07e80c1172a067c25383671e1608be11b81870479067e1ec83af012a025c0cf803b096208bc1148b8917d22c745f38bd1149a10441c382d91211067e0cf87e51eb5067e1d7815f03660f64720819f167a2e8c58e8be717a22f1c5ed83b310f9067e23d8195030e2e741ec83af062e11f4614819f02661434798896b1dc63c7c09a88b1086632fc716888a8183091c0608b1d17ce0e1c5e840c182be06cc1238277167a2e8c58e8bc71a2a152c29f80c10432060c5c44145975a057c63184411ee63d9c0d68f211aba074c190815f053e007c1d780fd07b205140478083011a12c474a822b0462085c59e8be917462f1c5f38bdf17a22bfc13682d11e6105160af81d3075e0a7c00f8d5d1ab205145ca8c1b06ce046a60dc321075e025404b803b0b42306c7ad8d3b1205306e69e8920828b091c13b8183167a2e8c5e38b1d028a2e22517cf291dda15945174bad82be074c14f80e7003d2e760c88f88833f067c5d681d51805067e5d68c15184e30945ce8c1b08220a0c0cf4cf3866a3262631c1d302be005c14f8c6306163bac1b2801e98c7005c0e9829f05520ebc1f4824902be03f47078f01003e03b47868083010e3c841ec8c631eba35647bf4c63858e135410b8229163a2cf45e88be719e60e1c2a5853f1b75074e0b381d29197134c0bf8ef6809301ac02448b1916235e445f8c6311953e36132877895d301a457441d383a60a8476780a91a8d3e260c282329edb12b425282369d9f015479f8d49823e047256ec5490a2915b625a856c883b107425849b384ca189a3f2c9b309bd074e3f28d0503a63e2456e8ece83a73e247b680550362074a682c3e702fe34147c741d3832606140c882ab1aae0a141d38f2117d22f445d18abd149a2f6c5c4833305b2104403481d30a151f9652e8d491f1210140af8205096212cc79087e51f193e3e26984248fcb34f43f287c69f1b137c4fb4f8982be3e241508f5e9f173c1469e4f5f9e023d7a7c4ca5d016603a479f4f279e4e20f27afcf5f003d3e1e23781b49f0b) (ReplayFast.packedGroup 6 0x32a2001c007150200c444f8a730022050c5388003143a05bc0158a7b025a04a40988a6d1ae22a1403380bf15060e0c2ba80bd03b215142c78595074632141ea40bf800602fa033c00f14fa033c0cb8a828057001c54080310022000c50e816f028629c40078a7d113e29cc01581d700ce143c0ba8a6d02f204fc0bb819785de00ea0bcc279199d05de2af8a8282eb227c5398007150200c40b781d719a905be0038a810062003c53e889f14e6010c01f806114fe29bc1468127025204ac5368a7b150a05e41c182c305de2a0a001c14314e2001c5408031113e29cc0b7803f0006002c5378127025229b453d80cd1912106a0b7c14314e2001c54080310022227c539852903ae073453d8cd100721464287827b027d050e0038a810062004444f8a730ad6047c0918a1d14de29ec01f81d70a5100c6039807718a90046203800f14fa004450e82e9001e0b2453e4011880e003c53e803100220b22018c89f14e6075c0b78a7b19a2109c11d401180222a0c1108a870a36000c0bb4011801e0b9c53e400f913e29cc0078a6d025a29ec0eb800715020484538807700222874169832d1f9e142a008c03b000e2a04196800f14da049c537803f113e29cc015812114e201dc0968a7b03ae019c2ab8cb3196204bc54282cd18ae11f417a8a8307020f5415e8d8309d6101c23c8a88801f001c540832d113e29cc0078a83006229c403b8011070e2a14098812b14f629bc6b881d7043200fc29980cd017f317450e4011800e2a040188a7100ee0cb444f8a73005602fc53d812914de00fc0a18011196632c458482bc8023227c53981cd14ee001c540803114e20cb403b850d0021050e44f8fcf14e502fe0038a81006229c41968077113e29cc0eb8fcf02f100c60038a81065a227c539856b023e04940918a1d14de2a1453d8073070e1692007c00715020cb444f8a73070a003c538856b023e048c50e8a6f14f601cc2d2400f870a001c54082cf065a227c539802b00ee033c01885450a7e15ec2c4858f05720af46c18fc90746003c65981cd090d00c6067889f14e602fc45281428023065c50e400795c22a1c44f8a73044a01bc5388121023e048c5368a6f14f60864008856f1992150c62c8007191e1464018840710b9004644f8a73002208940378a71024229b40928a85024629ec0ba8a7d00e229dc236822115120bac64341758432104416c83870b5200540ba42258022227c539822514fa104416c857903ae29ec66888a5084f324c01c4225913e29cc008842714fe010c53a8c9f0442334453d8cdf14da0b0c00d822514f1337e0eb82190ab2101c1644cd1824604b453880cd14d9327e2138a7f0086004428d8fd2990f12441a9451b913e29cc19b8a8505c2146a53ac42714fe010c44f8a73066e2a1400882cd05d62a0c110851b8072144c653853d1b0229ec096812914da0e0c6b880bc884f0b9467541778442227c539802b190e00fc5378127025205da032c3ef08a21082008c05d066e2a1419a8a7f00220b3466f401180ca2a2402e8337150a0ce453e80110a260cd453f80391bf6088219bc89f14e604bc098812514da109c53d406580ba019444f8a73067a0cdc542812f026205de28d8a7a8287086453d4011993e151c29e8065113e29cc67684070a2205cc0bb8a75028600446808a6d043229ec091813114e22a146688335070629fc67582eb15053406093812f14de2a1419a8a7f051a11440da83150492345a676c05d113e29cc6808a7b19da2a14097812514da109e2138a709a0304c45428ced866a169c53f4cdf86420d3a62aca710ad62872452c12d025204c45368d711bda2a12018c031006e01cc16c8a8118aa29f22b7c121023e29b46768a6e8477048c096812914e208ec53645638a8a15ec15e455f824229c453c80d9032a2872110ca83044203640908a7088db157c2368a868abf0cf419b8a85025e0882236c89f14e6076420688a514da08840668a71023e04940918a6f1ae22a1453d803f09da08640bb85590abe158c0398c590ade2a04680846d14fa11f466f48a583b20484538806f1b8a229219bc33b06620cdc53e8a8114fe37ee1758cea9b8b0b3416c8d0714f908ee11d8a6e8ad731745418a87007631441748a811bf629f20bcc02904323714659856b0aba00440bc4dc5801600346e24fd39a4a2a0a62bc32f18ad3f4628383ac9f9f10445434171802205c26fdcb09065a00b47e7800f024629ec6fd8cce9f9f2c241968fcf05720e140908a6c9f9f32c42c28b09065a3244667ca77032f065c53c4c9180f212141a44b0985a60b3c50e8c5d15052b866288a1c91db0c8470f48a5881a229466748e9832a29e2452c003001a324228dca6d0442146a44fc18714f1216e0588c768feb07c46c247f391da2b823f0c7f5114a098c42647df908e23a4131889e8e4f1c9c3f9826b10b51c9e13382650fbd1c963fa826704ca1f8238dc71b0e3a1c9c13587328e371c6c39282630e5919364d9864d0cb526ce4d9863c946b2d6c51a80d11611214678d88509f9b23443f88fcb84d6216256cc0d101ae036456c40bf870a02fa7e4c32d059e0d22667c1d90a51330603982dd0692333c019434599820d127e3c0f7166934ee2378d3a8ddb004c15c46b784be04a412c46058c0a1bb404f86b6936726cc31448d184ca099c3ee47d784ce)))) (q (q (ReplayFast.packedGroup 6 0x1414288462b8c56310c3ff4dfb98760dfa6fccf9b015d372e04a801e86030ecc1804d499a92046a494c9290cc60e5c4834dc5815a3da26e0ceeb055914462818dc1123214446764dc1956613844904d91824e37026c5c0ad15c90a3e102828e9b0704a47854d81808e2a9a288c435123d087e0f882630976222c61e8e39043e0e7428848b59a6225644fd44ff87d20c2c22d81ab181a0c2c1f4845b035613fc14f8fba89ff36dc07c830b04aa22d219bc30b066e11641f784fe9af70c2c09483c89a2b303468a801e8b2303e42c84d7188e22e8a6b6c91508e234c42b3cceb0acd35760d483d5095a1ada6a7c3ab05f115a662c85689a7f0cb415c4d1787620c3a5fbc05502292e666048b9908222fea594cbf716512eb65d68b1c9a1f374c2558d40964f2fdc5934d0b8356097a680c1a902620972676c921086e27ca39cc74907261ce266fc15708b533560f881ef0ee531d6043837b18e908865f68bd506722f545af8be3164208845284cd18df21bcc1e78704977f11fc2428bbe992332443da4b4996be12145a44a9b807a010c54d43bf877e0a4a2b1c56301792afe5ae8abf02022cfa626c4b91899067e2ab819e97ef2fdc1c3838317e92fde5fb83851805333e2588c0d86ca0d8c00f4331865a0cc41958c0c991f009406a8c8e968f2dec5b78413168d1a0e1cf83930d05332661f8ef099530b9c6ae4ca187ee069c22b4c9f9f82291264dc1a9039127b663689ec8d7f03e41b280948c4b1afc31286d899231f241e787a898433b1c4f14af5862634e2578cbf119362e32413c00315e206e457a46238ad6182405086228c5b18b4413863b071e18ba413c391073a209a316c62d10220e5c40d4bbb984212045dd4c8f80fe040c6854c8984ee2f12559cf05124116ae020803d15650c0618085ab1851321e0d48c1a98fb0d7c1b08cfe964b0e041c18b2498c712a4256842096e71f5c4354b55890209ea50fc0cf143d21ee0cd8b308f4705846d2477f8efe1b64050887a8d7f189435f46e1844a2fa235dc03f07660cd470b404982060122312cb550dc209ac3604035859a00d2305c60b0d76027404d87a28c1719ec30580a10c49126e13284f30936093a5aac26504c61b42576caed145e2c3a5a6cb55169a12045b94b55890a11fc5aa48dd83fe36923efc9e913de3b244fb46ff95ee2d5c0638b1883ab075c0ea8b7c8d1f237437f81370d1d1c9e11182768a831c9c3ef45119a0609347cb85410a21315604880fa989b12ec25a8828928f0d044a34b0980ee3f22570c3071f790c06199830095bb01a47974adb8196318a2b6c4eb0ad92a2601e8f268a5700b42954a8783fe3d42542c4cb084128f60658a3c950707f47734a819bfe066253fc2e5069d106e00d80c482e314fc2ae8171083529f61438325055929ee2538d8a94f313b46c84a778152381253ac285194129ce1318a6e94e333ec17c4a6f83e2131a536c4d11dbe07ec1388e50946b10dc61a4a2b91da34e20e9c35703a5288e445855b1865287604e810a94233f0c52241c1808e07024fdc4710acd09d6268827504690fce1f783f30369274615280c093670c2c7d08365016123fe23c84548cbb1974338c3930ce1197632e8397073a23f232ec65d071e197a1c6c38d11fe19cc1ca896292770df43cf41a180820682493c0f11dc124965a18b11019a2902474c13718f9082610483fe916b105422d48b1886e10d449f450d865a1432452c0d51c41227e0698adc90bb07fc0fe8da48db7026c04f86da8f3f398c157428f851e0b0a33bc019016118860538e048c0b181433b809d0142188233bc67701361e7a3d0c26304d622d2120c24118ed1bbe1b2836318991ae66dd814116b519367a384b08c7f1f643f645a99dc627da112c2251c1616a421c843313f516a67058a0707f6382c50845a5803a06b22cac9d11cf6272a2a7c9b9166225642a7457b899a13a22bcc46f174515d609b827c8adf12e425b89968ad715ac04e809f0d7115ae377809b0f41155e6fc8557073a258a2afcfb712dd155e6fc89a689132c6c57e80c91495067e244869281af067c2ab8adb01ae28aa2abc0d10196288a244c4890ce5151625384af046d14a601e81cb037207921dcc2ff0771121e6e58a34884f129c2138529090e34f41c5839706fe1514056868b1ab6187a243c4a70a52109c24387a9015a155a243c487094e3b4429445579a9e0dfa2a2c393054e19822a1c1ab1b4914ce5cf8219165914a625984df0a5212244b145298966137c1c78c430ce5146e1cb8d3c8a170bc41bf448789a6207c31883971a5511b67b78d3e884f133c4d48e8909a630f441f441d814e3cfa1eac1a908b50cde185845a862b02d46e342eb85ea3ce213cc9b30c9a099c135863e847704a47c04225924a35ec493893a844301bc4584197859a33aa0bcc1cd065a0b442088c910b0a32c42ae8d0e82ef0ba4683417585e20d3a0b7c2d91ad9050e22881b4817f146401c4067878e0c52018c417083900ae0ff808f1eed00461958342801f01bc06c80328007000c4748a1c800f0b3401d40038006001c540800f14fa0b747e94003800e2a040188003065e2a140088337143900460038a8100060cac53f800f14fa004454182ef19d5004644f8a73000e2a04001832f150a04c453d812f14da08640928a71025635c401880cf02f2) (q (ReplayFast.packedGroup 6 0x16e42db81e4887b04dc6b4866c863f3b3413d81bd84c62262080c02b037a17b426c810104fa20d44098075107e1f7441c87210b9e38e427984f11ef211a40ce86bb1a510c1619e8a78837b00ac13d81019f9a20fa02bc23d00560c7c02b87f1097610f426f830518e613c41e6845d092a28ac2be4057863e07740de84bb09be0a8c02b8101031610f41828c7309e20f3422e84231d3a34e42becfb5072e231a080c277028210f41828ab916ae040465b8858887b3f2c471431f8fe212ec45d84de837b1c743ea87f7033a06f402382a30fd10c1643087fb0e661fd447842fd83ea072e0e5812912bd072e0fa895d04b10706015823d0d920a9428282cd080e11f41fd843d0b32166c2be86c50f86070425d82a7044e137a0e0c76b0d6617042df870f0eee011c18f8ead038206fc03c82ff05fa0c140e58d1f1ba91b1611e86c90a0a0a9c01586cb199a1b0c3688cbf0d891b2e11e86c9054e33340158e2f10251b2628286c90d961dd438b87c30f921e146cf85930efa0f341898d3919211dd601587728d9733340158d5b10691b26364879d0d92333401588128d933a6c36484bb1c6e393a364c02b0eea1b246bb86ca8eeb00ac3c787c31aee1dd23c7c02b1d3e0e3c40f478789ae241239cc4b90976208a341c0470f1d0d560f68da106aa3b4232ec02b100a10bc403462b8a0a030211ec62b097608f432e84de8c5708f4015862a8cbb135c559423d847a10ec341823d087600ac1c4cc3d107508f611e816707110f967a68a4b05b22f3a11ec23d07ca0aa432e83930a0a135c060802b0e7230bc379889b1285197601584978a0a20321c4c389092d08f624b8393073e08f224bcc3d087200ac4d143e587ca05a432e849700561ff46668786892f125c32e843b005620644b38c3c913735a416d8c3c8f1f0274001465d9cee3a8a1f2c3e50a2210ec21c849712f238e44d544978a0a0f9632e8223805620320c0cd9f113500ae0158223054e060411183e502d23c1424b43e58a0a25921bbc40506ed00ae4b284d1044600ac1f48fa702ce057c0b48c43003607fc2588ccf011e08bc13881ad1a1a0c3c15283e50f1d310e1f48d048057088c0b4802a91bb049c117478f89ae310a015c4d7033e00ac26f83e5897212dc1f2449798721e3a015c22302d225941118ce908ba13440bf816707ce135c0af819f0f22237413f8f4f005608bc13884968f9b0c3c686477b810e02c2389c08f046d125e61c87c309be125c25c84470ef60674389479187ce15fc1428ef68cbf0a8432f478f8f2210bc3c747918f2210cc3e64dd19f02137a6cdc1fb1acd34166a38e871c1a0a240fd8cde998b3abc1e68f2a8cbf0f9c32f4c439e42137a4b2c22312ca0a9c62184d7033e3b6262bc77d04ca1e12621c9650446135c42e81691ade0d540cf836d1a7a30e43d2496583023c1469e896512451bf637e81370d19259621989ea86ef0ddc25848cb949a2bfc0698b5a8303088c26983e711960a840c08ef69197088c68282230d030f9c14f88ca87cb25943d683e50d012e4e63480868ceb19d44cf4223988614147638223085627ac21582231725308614c8f3897271a3469e839713412c4e27989f1984226f20acc15908b126be1ae8fa0929f30ec25841818302197a33fc35d0961197e61d8f408c3b026c66845ad82560f2a2c8c4ab14ee0dfa2accb1b019a292a28dcc0d07890ad60fd8e5104b504767a4811c847b197c21c867e844f386c30e83970f35088e62185050446089c7a18f111a79089e1118f430f91088e11188c7044e088c28d8652844f3b4c111c2231f16088c11389af08722442113c2231e0a34da111c4d713e213640cf8e61044619f41138261047a15d4379423d9b363e5a113c67d02fe134c11386f3026e38b47a8887e844f05fc2698f511f2e21fc22e8144844727c473084d7033e13641c582b5040e310c269817f1a7611f41cb8b9304c2088c113894f0c0208f4732835d1aaa0a8c2588591015d08f613083971cc2135c0cf81310c8609f41cb85af0b5a0b340bf8407042e04e411e8cc51ba213c434381d107060cf462b8a2b0ab22c4a4a7c94f1ccb3c7c63d4b9389a605fc69d82cd080e11f410b8e650c022e4c3218e8183f63c9a5c9c26504fa09942d785ad027233147d78dd109e2074434383cd067a315c5158559172539960bf84d31ea2253c3218f1f1ba1398674489a893e334f473042b593e2134c0bf82b5172a3e921c4c4391d090ad60bf89f109a62e5411a423d879e0d6c0bf8e8109e611741308e65047a0ad405b83889f5f0f3c6e84c439d8e10d44d2843518861a427cbc17f09a6399421084ab14ee0b9c1bf4f81934a0e5c3484f778156007a33ac397071e19d27a8c1fb1f5e096a7a1c4d303e63cbe11f8a8382fe3d3a4a7c35d15060a8c14c801f1e820fbc4a74f2784b6049c11e4f0b9aea1d52773c17f09a607cc7a74ee3810608e2763c99f18861a2a73dc95f1ed2385e04280b096e704dc6d147939e861e4a495c9051241244e1868454920b200c5598c3c9163244c1e78904901702b44054853809e04623f3c3cf18e51f5e3f387d710a610d4334851b1219214e3f387d70cc6146c483480b98fa0dfa3f3cc810a22202c6cb87d78a2224ac458893c8f431f5c3f387d70f42214a3ebcb7304c61f5c4054e0b85fe0d6c06f83ba8a23) (ReplayFast.packedGroup 6 0x28147a34a2f9abe27ba515cae1003d26164c28814943b118c278498d861a3e824b0c961131a287438549ab8e8626aa50cca191aee282a50dc19f142f0eac4dfc3d9137d2816184845a93ff27fc4f94a0190761a444f689a501722cba0dac45f036927fe4f08e2313d127e6711869a93bb0bd40cc49bf8b522f9a49ec9a3127926ae4ea8d8f1305268e5288b5f019a2c824c3c68b08521a324c2c985085227c24c2c22313d525f640a8b1f0d2122c60d688b092f31d9c50b88a9109e367c50d475f993e2c620c0c1810ebd210e41a889113ba1d546b289e28303210c5048181140118be583862f14d5259e57680d315bd01265de8b41175e3014583804915a925966498b0c929f148c47f494780360aba0dec0ad0379250e5178a308a6730142998c9491a30f643368fb518390afe5f38b1d17a22fac5ed82bf167919b634883410cd91b864688a408ccf1ff437046638cc6199a3fec943156519a633487fc8ccb3d1c33249439e0a209249ecfb517d924e640a8e5f128d24be5c480d1162124b6157828700360fd422d81ad01623da2482c7770cd523c6478840d08222f5a478cb8308162e3a15fc413057d23465c182d3170d22c623c84569137105422b486196ea29ac0668b2c90ab01a40378aa28c1b006c05845f58bea18346258608909b07d466748479162248a40bc0230042000a334cc0f102d198e3318668903b061c77b43e587ca207241cc37d037b0a740de48258d260e544d3482185520d3240eca5117c60b4c5ea46659eee0852331c6650736198a40bc92f127920564d289f5079e270a408cbd317c1201e62d8214900b38d41fe47fd925a24e226dcdb109b51fee7dc86948fef00c464046c987ce1b223f4cd831c1d0d6e1ad8c8c847b12e411e47e1802e21d234bc6970d311f5e09b86c68db704dc380464f9c861b6c3274679940227e46ef8a048c472e4c058456b8c4615ac33c47d598ae1f223e8c12719c204845fb47cb856e2f523c7c6fb1d2623623bbc4d70fad1436037850c8eeb0dec71e4529807e2a6a035c06b0a511dae16c8f308e87157c466464199c236421c7c875071e0e743204739862226ba399ccd305611c3e267870e8e4b1a74270471d918a234442a45ed8bda2062387ce05129d18be0648b2c873f0e4c1cf8d970c5d1b466cb88348d97134c797469d9b2e0d52175c0ab19fd09560188eaa847b00c426e4205977e2eea018c02b006208141aa8ea31a6e2042018c23d005600c421a8205104212e412a84de840b12ec26f803105d6081234bc6970caa39b434e46af9bca1aba175c2eb047b0a9c11e46c9899e333a2f6c987131e1d0c6cf8876806300c401585ec8c67381433f45ff818a33841b0837e8bdb20ec25d80311ba10c4e4ef842b13cd0bae26b819f1879095641083970c65081621a8ec0839312e425d8824836b11844ff415b894e0fac61d41019632034452240578056206421a88148063015c0b280310202015c11e802b09ae079c0b3850502b6091c0da81c900360bac54041c9847a015c3648100836b30ec1898c6905463a940da82031d2904ce13b8141026500c611e803105460402018c05702ca015c11e825503ce12542f681c90202141401584d702b630ec1238c4d00a6081401881990bf70a641754205840a34d479c45ed80ae079c12a849508ba08f428281010056056c62683130bda098426f84f11cc10c4e14c801e84ab08f402b810104aa056c61d850b01521b2212ac25500ae014c0f381c91d4a38ac613842284ab015c0b28057047a040412a815b05323d7a12ac02b09ae08f4080805703ce3a94365812302620c4c12382551c12014c282880d1cc217ec1cb86f3118e2dcc40f45fb9f6a2afc5ee85fb0bfe0bfc30346cb8bda1b2614c8e968d8b10ac2df46bf81d22cd235dc48d08450bb61768df0857f020415f46a385f20b0415840f781ee0f2a0e4c1e70392056c7c345ed803603cc78445bf8e4a1f8202bc50500ad126626f849906da205a26cc4b70e71015e11e8057054e13621aac631073a204a111ce45137d015e11e805704461aec2f686a305461b4435f842b140a0d543e542238bda1a8c0158057195608f400b822307160a8c36285bf0da21b2436580971aaa2c4a368c0ad1d9d1b2e3df8cbb11211b262158ccd0f811a8e02b86c90d46088a364c0570b6e34f2362c02b0a8210ac39246bf999a1f42351c6a3085625f41ce869c8d4726141ce86a28bdb00ac02b8cab0bda398426f46bb8056211c215884c8bdb08f426c82a700ae16fc2f6842b13ba119473588d88bdb236c13385cf8dfa09f22dfc02b106e10ac41a45b78abe10ac33a457d84061afa26cc4d7033e088e0158f4500af141402b810104460e2c405822300ae005c0158f110aca11a666687dc887b02b418fc215043f0a647a341c182ba0702080c5051d1e00ac69e84df187a126408041c19e9206f67a3821482030db440e4057838205a428280570e0a040426b8057005634f40cf86c70b263b3473583cd19a2077422e8a2b0929040636e805783820bf402b8101043e0c7c0ee843d1b7606f413e443d8b2639ac6d183cd08ba04dc24a8a2b1e3d087e02b802b043e234441f421f84fa04dc318410180ae08f40808407063e10f44bb821f113110f60ee84bb08fa164c13384f11b460cf422e81d100ea125419f834b087a))) (q (ReplayFast.packedGroup 6 0x12cc5d6809709be0dd2301c2770e362ff45ff8ac706321cf220bc63705f211e430184771afa105c22d463f81ee18f4405816905651506201854086eb0dd440d463d81ee0eb421e83aa8c6f03dc14381c08c4b1894442463590a213c2313c4510365189631f826b0fb2215a30cc98f1c76262a303c8e11cd620f2301c4231a3a06622fac46f05f917b66bb82f68837227450388e714163c1c4fe42f79d862622176c6d910e2011c39642bf9b3e280a136c883136a1d2a111cc2b1241087e6da85be83a7263467f4179819e09f2099c9bb1322074c386410182022f1a07bc21f01ee059415f813304da07d47b48e171ede257c12d850702d205947b48261044605740c180b103d205e46bd8cda82f3088c17684b30d2a05e431242ed93ba23e2136c133057e059413682150a0e106c0b4816502ba06cc0fc84ad095212bc13b827902820bb45158fa100b23a7478a86350d2e0bdc06e8d030c92191c1cd864485ef0f1c57183cd0bea181a176c27904ee0bdc1768626883712b425484af04ee09e40a08cdf1e8e2414186805918aa2b8c300426d826605940ae821f016209b40d9864304f20bdc7cd83cd0d2a31cc31842f784f209dc1ec8fb50c260bb45d4819d0c6d09b610f80b102660afc0b282230a0e09e431a827904ee0bb47cd83cd18e6196c6dd861904da1aa2176c14107b23ed45b38c731b75088e26583ef0ef504ce0b2821f02661ae409982ed057e05a40b28141043e09dc111821503f2141c06282f70dfd088e2838169016231a40448e170c1a08440b2815d0446333c25983c7079a0b2c13b82f7179611cc27981411b7627ac5b0840b16d50bde30186c111020e442f6422388e6338413b83d9083618f43608985140104ce17682bf01ee05a40b2815d043e04cc0fa8f690306385c7b7825b04be141c1308f690c1a0b2c058814103d211e417b88f909663a84111878f13e218945bb8b5116f212045044223828205e46dd89eb11e22d1a0bcc4f302f20f7411142f788f21a240f4819b1ed21834165809702820e2c17b86e90f1e276c5a38b4d13bd1ba637488f11ac11ba61ba89810e8230b445f4625916e2c4a0bcc3ff130a1892099c2ed057e05a40b2821f04ee04cc10a84af095212b447c850707163d1c3018cdf061a05e2099c2ed057e03dc10f85071c2e05a40b2815d026623e425288b08d83150471185be82f30f6420d4133871633843068277028207a4344813303060b2c17b83cd0c062f2c0bc8dbb0c4b13cc25f84c1097a208a301c6250a8216fc1ee83ff08522062176c2bf01ee05940a0821f0996317c28382ed0d82084470b895f0c051b0610a81f9018a371c0c482ef1b79180e0b2827702d20e2c0a08ce10ef60f6c3608a1103260bdc20086028d831894460887704d6099c42c42ed87de1dec10a81f91e8e03141608e111b8d0afe10f86c103ea3da40588f6f057e0bb22dbc5b709b90bb61d5819f17ce3a847da42bf8d8207d410f8f691c2e14240b2895f04be3dbc2fb824901ee05740a082ed03060eac0cf8e170c1a13541658fa9089e114c15f8b8885db11bc1d5848703260bb424a46c18f42087c360827904ee1ba2360c16504ee05a40a0821f0f4217e4243819f032606247918bad0fd61b040e987ec8e3b04dc47044db90a21c741ce862510a21b1438e809d09b5230644281d3118921de31f81d31025206644081d310ee230453988188f43087c1d546e9833e2f1a362c5410d8a214231ec277179615046b085be843f057407b821f042a18e614c8f768c6b18e431a8e330c791a260f48a808ccb2ff45d38443180d03ee33286e881ef059407b80fb0d121ae60fa8e7a8d1303ec07b86890f42085425484e904aa1ae23d0c0b102d2251a35ccf2104ee2f1c78d86b88d1303ec1d4460384ee05043c781810a821a245b440fb81ee0bf407d80f70282141c3d0821503d607e446880c50c051e8605580fb0f42141c07b8141125a031401d8486925b0954325863b03e2234612a82790c2e192c6c286a48f433f4407d466590de252447488b881f703dc17e803b01f5198e2a087a111a2100a20dcbcb130a2f2207dc15d0cca03dc07d801b02ba05a413b81410836121c13c866281f70574332801b187605a40a0892d06fa0a746e3805901f63a1c7d0496189960eb2496c41b0cc9198e4b08c5f0cc63a1c14e89af069a19b41ec892c92c30954349492d9f6a300207bc16501ed24160fa8f470b4a29e20bccb4b16c62d840bc8b4491a316fc216854081ef05a40ae80f71259182659889b908de3dc2301c03b1b8d17e667b80c481ef00ec07b850702ba199414e83f5187605a42fc81f50962135476e89b88bf303dc283815d0cca006c61d8141131a03142fc40f782ba19941fa8c3b02d2180c0fa84b1007630ec304830d01ed18260a0835303d218242658a808c13006c06287fd075a121c482829d11a1180e0b4803b131a006c06281410c060a746e3805901f5180e13b801b018a0fd40a0821112c212c41ec84b30bf2180c13c8fb516ce13cc6dd460389960f6458f8985134517e613b87fd075a121c13c8ab28bef049c096825a81f709e413b814101f6184c57185f70bf21824301866d14692ace1ec8fb518051a265a5848516c519be35286890c961a6c3378ce30c2d2a6e4cd836e92c30c344d747678ece25843534a79895a) (q (ReplayFast.packedGroup 6 0x225c41e87f502ca1d62032c16501ee091407986b900c909367e6854080cb03dc122806501e6192412689f7112e20f447089e113d20f7426084f1052e222a126cb310336225c41e8c3311c108ee395861714e61d2a109c69b108a227453989ac80cb084c07b824500ca0e2c405819e80cb01947a2421f9a4e234a032c0f30c922cc44dc8c491a560192109c0f7048a03cc13b86490426087c42886e90aea20f40f8824d03362cc414583dd098a087411d827d1b7613c414bc40d07fd08ee0a088f50fa213c42068b68843f087c655823b0d8a137211dccab04ee016411d84dd0856173c46d423b82821e3c55287550df6011c4a5421f8d2e26e410f846f16623124211895900ca12cc0a0827709be0e2c0cf8d5514ea0ba467084950d82077413d8652843f24ac304821f0dd2119c145421f995624ac76d85f709bd084e07b82450426192410f82a3052e03cc26d834b13ee08ec22e8eb911c10a5e109821f054615f210fc0f7048a1ff410f423b851612f431a421f81e603dc122892b043e2784109827710a20eb411d428b8d421bfc50a423b82822d9460287d1085a1bf210fc0f7048a24ac11d8f9d087203cc10980f7048a09dc10f83ad180908ee2fb89c0842719240798d7d166103ce0b2816901e6005c07980f703ea091410980ad101605743f4828b19a60a1c1c584b308aa117426f8606842703cc10980f30e36015411d86be842707d410986b703560a5c38d87e8842707d407b824505fa135468840f385fa03cc23d816901e607d435b844f0b6e084a2fbce85125116de0fa86b703560bf407b82450d55084e07b824501e6117430382fd0af903ce0b480f305fa03dc3248245042605740c884950b6e30ec28545b78afa1994374863d1a3223322beccab0b6e137a079c16901ee0914079825505fa15f449f8769116515f612a89f704aa1ba43ec8403085a1bc2079c64901ee07d42fb821302ba064424a857d0fda30ec627845507ea10540798dca8afb15f467f841512251fb61598e01055d1fae20a867e8fa3196438e86de85fb059417e46078c0e27da17ec7d105f906be0d786b68fb3095447047d18c9203dc4dc846f0fa207d40c88187092a108c1a582c1061e3dbc7508cfe8fa303dc324846f1372061c76a47a183363c5a3bdc93711f60bfc48b47698cd620245b986e48de31bc4350476387c2111a3a2c1371bc91d061cd88ee8e7b10ac640472d879a1174687471b842603da344c68909bd1bfe47586f18e122dcc42546ab98763a52099c1330d551ba63c788451416368c47346d9813a1d12360c6c101b2033c51646c1946e034458545758dae192c2ba885e8d73214434bc69710191aa61f784571892108234bc85104f20e5c31246899f023b0433cc4351d5519964c886f11036230c5b9867a87e30df41f846638d3625ec4e782310e0d196e4b38943144d192607b82450a1119161d6880a8c6f03d404a460391b23c2c4ef45f581ea0f1a26dc4db04f10fc630682ae86eb203c5398944857f1a946bb869a837b2fa45af80cf1641060628384d4820319cc657868681ef03dc08081c102ca005c0c08636837303c41b1830d079506060c080f703820a5c080816501ee03a435f81b582463afa0c0c0f7020237140c085070c0611e20c0c10102ca057428485f50306123c73f410181ee07040b2818107e20a6c28380f704ee06e41f881b5003a06cc324810104aa0afc1428645037a34641ba464584ee30245d58bfb0ed2191420784f08203095421e801b05820a1c2118189033e03141d581008c9306e40c081b504aa141c42843f182ca03dc0c08507018224ac0dc81b504aa214400e827703660a1c142828b07e20afc32481bd08ce0dd2324cc09085a19161ba88a287e3006c211841f12c2062441280c50203040433286a4836b05940da43758eca283c50a8d9f109506f645388aa836b006c00e81ad113506060dc80f706ea38041f88165053e06f414b86630c9206043348645086e10b45068763114221246cf8a12830306d40c0464984ee2f32322c619071a20120dac1b511ca19e442046198c32391c4bf43f186ea0a5c0dc83751c02095413b83f1125621441428423030a20941d68bb9180e301424089f287e30fc41428e4a86eb0a140b283750372191432d801b003a369413b81b30c9210046bb83dd13c9196e322801b003a0dd46d2828b04aa06e4725841f10a205942598979145e2862324c8430301191e206840b172119160dc863787ea0a1c22a41b981ee06e40e046038752317a0dcc28501ee06e43018507091a06f40e082970c6e24aa15fc89d1416211415f87608c7b36a41b6463780760ebc2d0460381ee070407b81b90c6e1424301847318be20e414b83a88c07070400e828b02ca3d2a2d2c1c107ea105e2d28a04837306e428381b902d218dc07b8375087a0ac4145841702ca132c2128c491a25150644c88e304c620fa20bc8ff08e50dd60b480f7056602b40b28ece8373059407b863d101618dc1ba84170a820154179815d02d2064c158863f04aa06cc428819f04ee180c5dc8ac703722e9a31fc3f51e95150607b863d06ea105c24682f8882f202c06082b286eb03dc31e880b0c6e18fc20b805505e605a40c482b10516067c13b83750a822ff45ff8c0512ae2b1a2a0c6c50a810dd607b880b04ee36f421287d1042a) (ReplayFast.packedGroup 6 0x141410ac0db0d490846175820f01f608447b4815d03ea05940d7821501ee0f64266850702d2201c11c8141031225f449e8985163e261a175c503042108560fa80ab187610542588ecb09920192108c0db041e03ec0fa816502d23da404b81410d2608441ec85a90c6a03cc5ae421180b21a4c53685f90c961a7a0e9c0f703e6133474583a5100e216c1ba8c7681f7074c07d8215041e03dc0f982eb080608440b48622880708542538fa105d60a1c1888fa085d7074c07d8215041e03dc0b281f302d20bac2be8cf706eb3e6c098823685d705a410a81d305d6129c7d0830d05610d9e09783c685d70d744c682ea863f25a44c182b7120108e607b81f3100e08e210ac20f01f603dc10a81d3063e05a4266862301f6083c07b831f03a60df4745431f81b6085407d816503a6016404b81690cde16a41ec81410c6a03cc3818aa913ee1d64023856d09e63d8445c4275899a1cca10ac16502d208540ae84c48217042c20d426387523a2a10ac0db041e03ec07b816503e6074c055841509b613342598059012e16a41ec814113ee1a4c31a80f315521d64279870304ca011c43741d3841e03ec0e941f782f622c20e9cc7701ed042e200849d07ba0dcc4c140fb8a0614140e980fb03ee07cc268821102d2042a108c739052a26ba0fbc50303ee036c108819f075605940a0809700b21a4c31a823b0cca0dd40798d80842303ec0fb81d30e7200740558e87135d07de281816503a6036c0a081f7033e0eac34280590d3107de1078d55063e0eb20e9c1f703a6134407d81f3042219dc3068367096205a41fc421183a607dc268820f03e609d40bd85ce83ef083c63b81d381f6140c10781650282036c34b823b02d219bc33280f306ea011c02c8aa281f703ec10880fb02ca074c0f9850304c5074e07d81f9095e074c28180db01f607cc0fb81650a0a06b420182a10f9903ee28180fb02d21414085c20f02ca036c31c865b100e05040cf83ab0d2603cc324848703c6064c5a740fb81f6083c0b280db042a025c05587eb0abe132431a823b0d26199408583748c53269c3e882b70df903ee10a809701f614140b4850302ca036c1c886390cb6388c4d540fb842a083c055855f0a0608540b280db012e18a431a80fb0d250e464d6869b0cc60e444bd465b8d061a9a10ac20f0429098e02c816901b60c4c32d89f304c619b635389f90d41196e33686588c2b206c4b48a7310f1083e30a823f00ca083c63c823f01b609140b480650a0a100e109865b08051a163428a630cf51aa61228e568d4b05a44ff461582ca08fc03285050c291a7e0a087310dbe1fe445c88cf0fa2011c545423b84761c8a07dc0fb0cca042e079810a8d3319b41ba866501e62a9c57580470db10dd61ba886e8d2f1b7c45c88cf10be235c70588ee8c7318e447946838e1604dc3b346798e1210a4383466d8e621b7c45c86831185098e13181370ccb1b3c37b8a730dad196e31e8657842610a445188eb1362212c53986a08c2b091406d861513e5192e079827d04c2096c06e81070e0518ee47988e70e8223aa30bc64b0c2e18ec32c8de10d49084e10988e68cab225c41e8a73134d18d631a87308c931d9471187608c2b238430a87588c7b22a435388f3109e29cc4db460f9aea098c079860e8c73239c71188ea84c709f46f2872b04c61c8a31ac6df11721f4408546298e621cac30b86b111d21d4a30ac69301e63792307c64b04c618ea06dc16501b50f5e1eb8f628c1319b433040db82d2036a19bc4d302fe34ea06dc0db00560cdc2018ec0866f0cdc06d460787f224c22fbc26f04b515d61378fc6898b336c1588e870c7d105e20a8417003d0e260948131078d036e189815d098a036c1c48575005631dc31c840309ae17da301c02b09b9173e0558e0c8b6f06e40e0457d82ba30340e945759d1e13122afc4d10a83105426dc4b11e9e05ec61d44d989a23b7c13888dc82af0c2c0ae8f4b095612946db8d41024e055c7b644c581b60cde01584e082af055c19b4389871208fc189449989b213721c4c23f01b70954032838904aa135c06d43ff9d06202a1c4c34b07fd07c60f8826316650d2e26784710d51036e032850501b50c4e282806481b7036c1a58dc5033e3da41c4819f1c2a0c4a1a5c0db069605744058e4d1ebd0d2e032834b052e06540fa84c5187e1262262c4c51c4e157c70a44c58cea180c130825b024e1a2c1d5811f14490d2e06d834b015a30fc1c4434b81b619e4189c0ad05fb19d44e040db80ca036c17e81f504c2096c7b4808504b206ac2628e1685170a747bb40db83ea0bf4130825b024e050412c81ab00ca0a2c1a589df01b6065414b84db0626196a26dce270d3d036e0fa826104b6037404b86910db63e0408380db0d9a02e437a434b83ea0bf4130825b04b206ac0cd86790516049c0a080650f1e0d2c0ca8297185a18543ae842f0cb50d2e04b80dd020e1aba145c8df024e23640a08065086a0d2c0ca865b05150d2e46c834b03ea0214262c70f07ff1364344434b9176385217ec2fd07fe0d2a23dc1370d590ffe1ff847b0db609f223dc43504fa365c3eb43ff8f1e09f21a5c34b0d2210d46ba8d970c1d0d2e34c8d750c290bf63f884bb0c06367446f4297830e3e8a145c6570caa3664314406582d20192079c1370e05019607b824501e6019412a885113de))))) (q (q (q (ReplayFast.packedGroup 6 0x2d441341b18362113c3138f54893b2e541bb4497899a0f9c0bf857f150e0a146a3443d899a07f40b5441d89a63d3a20dc0df1969105e03283930165100e543801e87ff0a8c1e4c4d303fa0eb414e8c3b003e0e4c1bf436782fe0f24093836707f313341fac4af1e9d0f5e1e4812700ca36441c9812107c5042e093810a879305fc1198a7b07110dd61ae8374873f317c0bf83ef1a4a3e3a1ccc29d1e710e4e0ff808306e10e460fd8d2c8447088c4f943759a8204ac6db437182fe3a9a1b7c1a51f3107f60fe817b1e9d0d660f38c9a83e70a7411d41c986b2072421c82a30f0d07260f981c886b3135c0cf849703910c4e0278f831ac50c160968bca85ef05ac0a58cfc83930bdc21a83fb03910bde1fd84e10d3a0a8c1cf877685d73c0c68a42bf997613dc65a423b8476383a14bc25b04060f8a145cbf908262e5a13acf811879089621a822484db080c74b42458352072c7808d2c848339ac3968592847f0f74646423b83563c9211cc45d174504e60328d5b027107d66668836827336b409c81f4844b333441d421585f6066c22d42138056084678884e0841f00ac6d641f9876225620fac4350f5d04e6215825500ca1dcc09c850500ca1f2209cc47d08821e1435a85c30b8a04e20f9cc811b2e141441f41399b46099c13d8139190a31ec0e8833d0a6107260e4868883b700ac64041d78ede13720e9cf5d06fd059610c816483970fd450241c180ca33e20b8c1db060905a62688fb082cb075c0b8415d9bf23552023c6bd008e1e620abc39909c104ce743851a8223134c0bf8790821704bc70441078536383a080c9230682255207bc7a907261e32053c0a70eb103ae2388c1a81b703bc20e40ab869a2f7a053c613072e1d22032c0a701ee07d436580650a06029c03284cf01ee07d408080ab0c4203ac0ae8cce8157059406d80a700ca133c08080eb015619dc04b80f703ea042c77080dd0e06041c38e86928217029c03284cf020203ac055867701ee0fbc42640ab81ee07d405380ab0c6503ae080809701b603ac05380f703ea019408080ab0e1e0dec772410181ee05940fa80651ed2029c14b81ca81f710dc40240f7814e03dc12284cb0a0601940f98a8281ef029c07b810101ee03ec0f980a702fe3a9c2678ee881f7036c05380fb183d0406773806481f720f44d3889714e6238207bc0f7047e019406d80fb095e07e435483d7044a067c4cd836c81f7036c053823f00ca03ec0cf816904260a5c2f640fb81b6029c11f8065099e31f40b484b104260f6c20040f7847e042c03240a7814e091407b81f501f613340808cd30381040608080a701f603dc266824503ea201c1378236820303ec053824501ee04cc7b440f7814e09140b480f7020203ec0b2899d0a0e1334572809702ba16940e0850309d211cc1c5823b022218641b8836f06b226642ca8e23132d04461ec8bf1130a2fba080c10101f6044409982eb014e13340f9824502d2098c0e981568267029c266824506fa13a2080c0a7048a05a407d816503e6141c26682eb0266083c0e98e8b07b2050440382f50472312449e8479130a116458f82fb0201083e09980fb04c6029a0d7c3a51d1504ce05380fb099a07cc122811101561502088c0a7048203ee053850300c9029e0538211047e31dc0b281f501ee085407d81c1002e3804184848d065204442fb40fb814e05940ae81f5035e084411f821501ee057463b828b033e036c282827481d7067c1ba40a7826603dc07d80db01d601940b2823f15ca025c053815d082e067c0e0820f047730341838f18841f2a6c201899081d7059407d80eb15ca029c26881f302ba3832075c0db0a0a03ac0b486170caa18ea075c0fb01ee05942d2823f01ee03ec282813301b616941d5863d033e08ec32081690cae083c04b80a7082a089454d830b1ba613e407583c8844b230c30a867a841f036c0ca81910c5e2ef40f18658826703dc1ff80fb844a03ec0b280db057e083c04b819f112e04cc20188e104ca0dbc1b884a104d90afe11280fb00ca08fc07b80db041e067c13ac9b3142d08c615b866a844b03dc0ae820f015628ac07d80f70546019411f80db0ffa0eb44df420f81f62b9403240fb8a0a03ea0abc60d0cee181a07dc16501f613440f9810b01ee036c0ae8169041e08940ab8ae107f2333a112c39113e609d43368d610e12260c4ea87430461083e07b80db02d20a8c6298225028214441d687fd041e18a460b4275872219e4214898313aa1d0c11886a0847708ec398410b82ca042a107c3ad0ffa2dd2085c505047e03ee06d863d0eb2183c47040f7841e03ec08581f51b8a05a415f82f704ea03da17bc503057f042c0b280fb002e083c15f80fb0216371406d85b714350afe08581f509b2084606d8169062627fa085c0fb041e084407b81f302d2362c13a80fb041e084407b8d8b02d2042c06d82bf02ba2b9404b85571432106c60689e905ee3314764441b94322a6c201cf531b0d084628180fb042207cc26881691b161cca108c16901b6042c07d820f0426084421e819f0bd9084607d80db0ffa0eb440585ec821703ec10780db04220bac07b816503e605a4572809702ba070408585070c7e067c1868375953625d2085c09704ea042a108c0fb041e35e4032850301f6083c21e864481f7083c07d821105d615d407b42eb8a06) (q (ReplayFast.packedGroup 6 0x348a088c11102c505260bd892b0302243419b8148830305ec48781811b5e241a0c0cce902c701940b1878882f705241f785671c95052603287890292243c0ae890719d2058e66687fe82bb0fec28887f7122105264858065115a140c48881490a0e24340a78e6d0ffd053e12180aa8293140c48888ad099601943c483e719d210843ff816d18c90456260821c81e70b4c1b240799a92050202cc35f094e12ac1538ef706c212bc724404989ba320425b8932808f0a1c18782870092045424a8507062211bc02381890b4e01646a782aa80b3012408a8495008e0524143831108de060c0c481870a0e0a9c315806502f603ca023c049022a12542268287062211bc2838505029e01e41ae816300920454283849500f20a9c3158287173a0c4423782c502ba053c792845d0a0a059c70483cd054e016412684f513ee32ac26e8047155a2b1456082d1082224ca023c0470aca0bb203cc049022a12542268505050e2e74188846f055611742838f25029e0eb4123818100f216fc4ee8be9171210440cc89dd1e7501e65e38bb117022f145e58ca905ea073403c8bc1148a0cb43b541818c5a0604260826b09e10eb628386ef02c71354326414f82ba012408a8495089a0a1c2838b9d08ba14140b183ad00ca2e5479282fb029e0fd21d6c049022a12541438507062211bc0ae81630b4e3824153810b024a0eb401d85a10a660ffe015892087eb0f1c25883cd024a12cc1fa811907f3059c02a43f59d4a0fe46ea83f487f31d644a98ead09de1c320b1c50702c50576283815d02c71ff4153819e82bb0a1c0248115092a2e740b185050256141c1fc82a70c5605721fccf2500ca141c20e8d4907fe0fd61fc83f504190ffe1ff8d3d0f8d10767cd80b287ff159469e889682c70a1c188812b02c50fe63d98a630f490fd63bf8f370aca1ecc71c87d287e33e343c043e580fa02ea1b2c8170065045608a812b050e0d947508d4686cb0a1c6bf848f18360c4208ac48f022909ae135838f112d060673a89f6808f011c38c4115850e04520a7c3651a8d045618883e908ae3c246bf40499c3e148c1f2834f02c6053c024815f1d0e3e6c253885d018618da024c28707d2217415382f10a0e06042588ccf06ca0f0c0a4814b02c237bc60d8491024202cc0cf811500922a74015844f0d610606377864c82c70154029816105d5053e70f83e50a46058c1f4815f181a053c1e34163869e387c29183e50a0a129c0b182e51be606020b1c1490bea3a1a0aece0906ba0eb466c816302b9053e258814f01223a1a1f2c5230782123414383e908ae3c240b38d7c87af1bf446d43c98db6237a1cfc4d71b5a00c4015843907de2cc4237839f1a76107c0a8892b05ce30821cfc4b31b5a137c1c58031166226e47488151084e34ea1c9c2a706510e265248a4f076628ca06dc38901b60a9419440db81b60ca20dac065048d036e1c4814b1b4a015406d810701da3ac20d8c0cf01a228fa06dc1b100aa0e240a583751b4a0a9c7b38c4f05d6036c0928f8483630e240a581b5020e35fc0d88494836b052c6b581b48713141c315832886eb005c7b54329829601940b5431f9a8a12b41ea428f851e0b0a163c53d0ae20e1c19c86ed1bd90a565128ad9052a28f406a8a28852b2b6450f8a2084632c9459441e78246096a099c295061d03ee013802d148d02ae0bd80d709a214440fe81330a0a140c1d687fd015603ec1e480ab03ce013c0b541e7855e0a1c1a9832881f705045ad83ff0f1e27cc07d89748267035c28185050abd035e06b81e70462134c62f81fd0ffa26fc163839302661e7a163cc5f0ffa26fc6aa8aff07ae182a118c1e701ae08c418f87fd137e0fd4163879e863f079c7454133821604cc098823284633a2c3fe89bf04620b245e841e781ae0eb428381e7073e107423b8c6283cf00ec06b81e7127636446c1823283cf035c1d683f9099a0ea416381e71eb610f474b895b1dc50b1e08583890465079e06b83ad059213340fe8507075215b414e801f172a3e9478740d781ae05ee26b83ad1e0a13e206bc3750a0a035a079c7fd075a050407988cb0d25035e1ba85570312141c1d687fd03ce2ed44df817f01ae03cc3cf817b181a3a4478c40f38ffa0eb40798f5b058e2f4206bc9bf1aaa2bfc06b860a8463355457f831f0f261f3c15b87b081e71ff41d6814116b61f444d380f304621bf21bac17f0abe155c281818902fe157c745837507ca24ec0bf855f1d160ea40bd8d9109b60d747768e871e310f962af8e8b07520fc40a0834d0a82042c1648dc707ca19822a0cc530ad9136e1a683d90a8212246df8847102a136c080456d82820d341ec85410afa211c5278b0101a62d721bac17f0abe3a2c2b6818906e915b649d804f1a910dd60bf855f1d160fc40bf855f1d160ea414e82c702f60dd42b6835307c915b60a0856c86eb157c266837506ba14c400f456d87b215b44238a4f1602034c330457d87b237742be8c910c3a3ed22bec811149d15d608f811a8adb2d7c4c28b5c81af364406b455f875a199a2abc17b02d515061ec834d0c123ed45f0453183fe31aa28dc41115d102ae11180aa89f300ac5f443f5894e0fd206bcb1d149a085c06b8aff1ae601f46c444f797060ce45c54483969a2dc45bd848316a5136e40a8341127113660b0801e898b1c4c258444f8c16) (ReplayFast.packedGroup 6 0x40e1d88103166d011e1ba8b8908fa2e1c036806b15de00945c182cf065a0d1418b8319170a089c5a18557077e0dfc1438123008e0ac22abcb8717060cb45c482cf08fa00045c583490b020b1c014422780da000458482270b0d0dd627c847d170e01ac5778025000229041ba8add0286147418c8589170a154c5c1806d065a0d222a9c2e719d50dd65c38375148105d619081748a9b01ac57781050571040e0358aef020601fc289854701c5150607e81051a422aaa09dc5530a9204ea28bc06b15de03fc5c48517148214ae14382f31bd5145e0358aef114a2e1c6138c4f17060ec416b889e8277038c1d88c4e80eb01d409d450d80fa0e1c6ed8dec89b701ac5778001024a04ac5a18b3701fe04f226ac30f0a4a0c5c555806d068512466138b868757000416682e9148201cc1d5448f98a22902226c317064a0df6226834286eb0b7c5c642b980d2000428b8adc844f143c09e41e1827a0e1415c855082872b740348cca8163089c3e3406b81620dd403582f105e60b940f08a4117062e24588838502860d44283819e83c30dd4058806b05e22e240cf857b19c102c60588b8b024a02c45c5806b16860df40f08b10857315c429e82b9002602f21d5c317064a2e141958d08816301ac058837d162102c60588b890706123a1bec083092107860588b89170e01ac0008065016a02cc07e80851c422cdc0f08503033d02fe520800119e902c65c380b116860df405f84d5162102fe1ba82e717060bd45208077059a01ac000850d070e0eac5c58503017e0f641d880fd0a9a3e4c1c6c12b166d0df603584da81632e1c1ba82cd00d6000417a82e714822e0c1be81250162316c5c5807b16220e1c2b48dec86fb2e1c5208073000203f4089810d15562cdc0108add0a2614542a3851f0096331c18b8b85050e36e47ac82c500f63e24071437586ea01ac1c68b8886eb01ac1d4414380020c9c1908aab02862e12035c00100d62e1c1be8b8906ea198416dc2db17190dd65c6837d171201ac00082a706ea0ba42778a710d161a4c21a802b02720e7c7c044ef98be29c21bac37d171200041ba448f800219f2035c06b00020df453f8b8906eb2e0c33e8301870a0e0458881c3825e2e2a0b8c5ad07b1050e16b8cc315b9032e16a8b8c80d731441518dd6800313bc5a180cb1482157c0008b871c4a13bc5a180cb148201ac57740cb8002019e6288b868003000427781411685000600084ef1686044c5778067148201ae064802880cf00042778b4302262bbc2b38b11019614ca014c121162100062b38301148224bc6928aab09de2d0c08f8b37024a2e2c5c18301067e1b842b38b11070e05c45c28a41125e0324577837d0102048c5c080010a8200a4036803d171a01ac03380fd1932123c0f481c316f9019e5c08b37016a02c433b860d166a02240338143088214ac5be4301832600020b8c319060101ae5c788f108fe05c2000cb7f155601b401e84ef168601942ab819918ba2e245c68e7f090a0ba45c1802d065a159c58880cb15de000405780b500320a9c0b581b703ca073c0918b80800313bc5a18c5d1712032c57782e917060e14196802d171a12140328aab01fa01ac5be814b0bf6398c1ba82b1062e00041a2437580ca1dd42028167054a036c1ba8c3f1de204947b18c5f0a06253a2b3c4ef02422d0a1a2c06d068a012a2afc121125d155e1668e7e8a830cbc27ac125171513be2778a4109ea2c44067853289eb13bc52084f515de0354299cb8909f30bd40c98e7e89eb04bc2778a410076019404180b305d22e0c5c582f5171a2e241c080c5035e00ac4d344ef805e04d406c8b8901a62bbc26a892489b7019405a44d580ca125604182c489230194059448d92a2012a227c89f166d11361958b84887b2cdc213c1271621107e5208b83083b0b645c643f588e62fc21d6c0f103520eb21b3c24306cd0f261e48690875b340470e433d93a23bca118c231164d0bb61e0830e858b0df4059426b81720b346298b2b0242338401d8b6f160a034c53042478f8a10a43df415382a61ada10ec7850f8a078c38b41e18aa6152404080e303a30ec41ec41cd9a86256452d4181867a07440f08c9682bb30dc26e41498486133415a411187ce132c40e40d78302044448880d7121205244868eef0a06243a0a4c1110a0a2442088c111120e035c48484eb0aca218c0a4845d08c61194486890b190e1cd428380c10dc6243c08889071836066c0df88f7055223f47908e9e8293035c7338e53199a1ffc2b28863029224340ae890f099a07ec0888907039a0fa4765822f02be334c047801e839b33343ff856510c60524486815d121e133408889070486059c701415d81ae39644844149999a1ffc28381db121d044606b890907f614444888e670222218c456873d121e0524283890c8293099450e4111915a044448580d712120fec288891108ca399c0a48e690ffd052606b83fb0a2224446cd89088223035c1fd85111222399c48481111972243a088c50707f6144448888ad01ae2424486842908c6395439a80d712120fec2888911199a38cc3ff82610721035e456815d09ae044428881490ffe019412180d68293044428889111d6e05220c0c0650f1105ee1218eb282bb0444288891102ba24344838db3121d05760888907029211bc283815d121d058e269865f03f6))) (q (ReplayFast.packedGroup 6 0x2e1c0128b8500020c645558317001e2d0c6fa8b3700222904039802907660112000c0010022290401382cd00d62bbc011800705ca2e1c03980330a3a1624012837c8053009c1738006804f341c003401182ee001e0078b4302422e0c0078b431622001c1c384f4800f009c5888025170a2e0c0088007185100460358aef00020042013cb11170600945c2806b15de0004013841f002230a2013cb1117060e1c00acb8b001e04945a140118aee3164586400f800200545c3801100ee2aac013831700a603f409e8555008e00540088aab004e0c5c02a800f050a059c1564027801e00a40138066805300a400a8b8700ee00945c28335008601ac5778001005a32cc64b853f01fe2cdc023802900d62bbc0938b1115b634945c4402d801e00b46838047801e00545c1804700761b82023c025170a0a0c6538cb1002a2e1c03b806b15de000469f80471eae2902016c01500222aac5c38077004a2e1400085550b0a04f409f834701fa077c02881c716fd003e0168b83059a00540088aab170e01ac57782e705d22e24520800f0756028a016c2cd002a00445558029170e01dc0128b8500020a0c0388b89070234fc2bb8cb10a1e00b2038c2cd002a00445558b8700ee000417a80bf0aaa00b62c2802d0279019e01d8a40809714144bb404780520e042994015808e314452080151719011e023848f00d62bbc000802300de346a007c023001e32b4673404780d615045774029804a2e140148333065612445c1402980522e2402582cd1a0e011a025c02917122e2c0358aef00962904011806f001e146428784da809701ac5778b8b009604ac59b80ff025e2c440148b89000207840bb8b82809701dc033404781962e0a016c0fd089a014a014c0291a4a2e0c27c841d148100a6000806b15de2e2c27c8a41004601bc01985130a8e14f40128b851a4a2e0c199802d0086070c588807d017616740958131166e2e041348ce4802301ac577810500210096012806b15de00040148aab0aa62e0c0238b87002201b40828b4318ba290437083650a26048458882c709e9011e0ba802480530a1c012806b15de0004192805301fa00a45208023008e0b341788b8700e600cc28a853700960ac41b482b90149012e192805502c23a1c02985251e0603bc0814047864a011c1a78b86808f0c9402a8053050e0aac53e836900d62bbc0148a41004603f401285531706000416980730066145429b80a500f61362014c4f9004b01ac0148aab004a012c19282e9008d012e0148aab1bc6045c5c58b8917060e0427b806b15de012c59b807f00522aac07e83251f120f4a012c117171600a455582fb148200940798071170e2dfc191849306a1045e0148aab064a045a081c06b0205045e0258029155601ac0298103824a045a07acf0104bd012e0148aab00962e2c1e085248097012c5c3802915562e240358aef000203d4081810f168601dc09e85550a7e2b6c21341038052378c55540f580522aac07e8de281e729040398024814703f4029404b80960f0c0148aab02563d8c690404b80521494555402980522d0c0258b8b071a00a45a1806b15de0414008807f0276145a014c2fb014600a427a40a3877e2e240358b830a562e1c1678b83171201ac5778001170e01b40908b11024a2e2c1c2807d065a0b1c2b1850d0b02162c1a48e590745012e17d802900d62bbc082852b002100a65208069004b2e145c48025170e290416e832f000201ac5778023006614742c48343062e144c29e8adb1622148c1d88028808b29045c48b8705ba01ac5778001004600cc289853d15b62c44014c06b15de0484093844f168500961e68b8900d62bbc520802300020c841a782cd0066144c2b8853d15b62c444768a7f170613dc5c68381057a04b4478852d170211440ea401585b2309c5c1401180d62bbc15c8b8700d62bbc012800100522e240088287008a0054520814315ba0c5c28a8537014a0da402582f90555012e0358aef004a00045c3802917120044022801514822b7428a85370146081c05283690a26151c2d181b702860c5c143895919ae0ec40358aef1a8e0c0c07a8b36802b00441df8014808f0a1c6f48958802b2e1c0148b89002201140358aef004a00045c1804b062e005405285350a76151c2c7804717160e041d04047850e01ac57782ed0a462cdc1d88302802b2e0c0148b8906022e1c0148b8d00d62bbc5c4836b002a12140c98b7e802b2e1c5c1832d00522e240088045008e01b40358aef004a00041a482270b0a160c5a18cb10a72163465182bd1a7e028c1d1840711e210242078015006211d409184a308822df45c081ef03aa068a025cb8717060cb40148b8900220114036806b15de00942464045859e065c5c1401180522e245c382db00d62bbc0128b87170a0c64036804b0a4e16240084029970e01b40358aef004a000427c8a4100522e142908cc6805313e45208b8700da01ac02280010aa62e0c37080f30a2614f42a68b4302062e2c6f68028820701ac000806d008a154c5c180f30a3a1624196828709aa04ac08142b980fa01fc21e404786ea2e2423e8b8700d62bbc0128047170a0c6419582db0689011e023828506ea2e2423e8b8700d62bbc0128001032e0ae45c5832f068a330418b8a4112b20ba46f442b9808e065c0928b43057229041dfc2e919d5) (q (ReplayFast.packedGroup 6 0x1f1405287bf00fa1f04028806b0ee631c41b384350f8d01ae03587c900e21f0c03680be80a301c43e180510f2e1ed403587a919221b4a035c50300e21f0c03587c70062028a038c78500fa1f04038804b00ee3eb40cd807f0f8e30cc109877280ff140c03bc7c900ee1dcc038804b19aa1f543c2844100fa01ac0db8c330ab6045203bc7c900ee01f43e083ef00fe11740bf8a8480ff01c43ea87c90a5e1ea2038c05100fa1f041f7806b1ae234bc1ea81a90f9211740388c850f8e132c03f81fb1d9639bc149407f80fa1f04035878500da1f146b887c900fe1dca038c7c90f0a099c04e877280a301b43e2806b00a2059c3df84370f1a0a8c038407f9cda39ac11c87c280e3001c028806d0f8a01f43e0806b02ce1efc21a87c70a061f243c280710ee63a2c1b3838b1ef501c613384c109e213cc23087c304823242028c0710f0a1f24028877304ce130403687c500fe357c3e1407f80fa1f0402887730f921e1403580cb033606a403f40cb9d6e3eca028c0510f8601ac051c16718e21efa028c7c900fa1f0464087c700a20d9c3da40518f9202740358051009606a40fd86b680a332043e3844100fa028c3e0806b036e156c121805081471e14035825101ba037c35a8e7910a501b603685070f8e14140158507126a1f1a036c06d00d6059c3df81c91d6901b6035807d0f82028c28287c90af2012c598819b00da3dd43b9406d80fa1f0405184d30a9e01f43e084d300d6028c03685050f9215e40258b3103360fbc3c2867f03d63c4a036c797000e1414035807d0f82028c2bc804b13720bec598819b0f0a06dc3e487d506360c741288f1300da12841b68373191e09f2051c5070a0a1f243fb87c680fb01f405187c7014a141c12340a380d610ac0b387be80fb101c03e80a31df21f1a052c16700d5028e03e87c90a0e1f143c280a31bbe1dca051c5070f8a01f43e487851e0e38cc025809d03f6359c3e1409d80d609841c887d480fb140c6fb87c680d702743e280a30f8201f43e3878500d61f2425e84631bbe13c43b9826102921f52051c06b00fa1f1c28380a50f0a1f2405187170f8a356474c8772814b028c23787c508ba1e143e4807d0f8e1c5c7358773048635d41308eb30fa9028e04e87c50f8601f43e380a50ee61e1473680a2814b027406587c50f861f04052839b0f7d03ce28183f4819701f43e3809d0f8a1f0c28187c908c20d9c3d48c470f69029603e87c7014a032c3b980e18486125a065c06b0f921f0c04e80bf8f8a39b43c2406b80fa01aa052c7c100fa1f1c04e87c5014a090c3b987851bbe028a052c7c10f52130c04e87c50f86117c1f0871700fa1f1c28187c908e62fc4218878d054e001c278844706ae09840cd819d09463b1402540a38a061f2204eceb500fb01f404e87c1096e141472d87c480fb02743e084b700fa32e43df409d8e2e170c2e280a30f7e02743b98139097603f43c280a50f92099c6ce87c5073e001c69e84f31d9a13c413e839d0301029628280a30f7e02743b984bb1b3a1f1204ec09d00563e9c49a40a380fa028c3e283e709ae133c04e8fad08e2296c0528ef508420b946928393030a02c410240a583ae02742388ce88147141403e409d8062084203ec07d0fee1f2203ec71707d201f435a809d00f61e5a04ec4d7054a0aa47948f7d061613fc7b3407d8f92135c03e879713a20a9407b8ef51b5501f618b807d013a306c291845d0f9212d40af8d4d05d5027638b819b01b608740dd407f9eea012a03ec3e90f9212d4686845502be06b406d845d0f8a01f43c680f718fd01f63e484b51ca6041a03dc1bf042a3ab203bc1db0f8d01c628182110f8d01ae28187c680cf126c1278d5307a212840a38c45034101460bf8000809701943be84690067014444b8033035e0194025877c80a300ac71f887e806701943be80330097001c48e8642806700cc44b807100ca30e43be403380ce219c28380330486125c629889300d61f2c43f40338a0e01943be8067112a219c3ee804b0996059c15488590c861ca4436834d03c60d0443f80330172014458b818b0f21012e0338507009501c64338643072a21fa025c04b1129019e4338067112e253443f406780ca1df40a7806680d7224c44a842908622244153886680cf190c3ee887f0172019a019c64319de00ca033c8590fba140c6a5889880a321fc3ee85030216226412687e7110d012e3ee82a710ce21fc44982b7086209ac32140479b1a001a022c503049900ce43f87dd0172140c1268d931632190436a402d885e10cc48f400380062c0c6fe8afb0a362be2014c8f115e1009e04e809b0ed900961078138802b00740b54007800e01943ce80150e7e059c104896c800f00940038025002a1cfc45e802704c2099c132881310ea141c0fd817b072225cc12c896f0f4225c2013c0650f3a009c61b84f0804f00942838b5512e50096032879d01c225d401584dd0972258a00ac8bd001f003c4098065199a1e72007c00f12e2005443a81fb004a1334013897303c6090c13d826102f608d44b78e2312da0fa42628e48804f141c012c975005632044bb8dad12da14144b984dd1caa12dc22e8ce912dd003e007801580ca15943ce401183c63722007c00f0882141c4ba87f70095003e22081b70fc225cc37587450ce5001e281897680030054003802705ca) (ReplayFast.packedGroup 6 0xfe06f8e0e807b00f45db848517c900f623f84811765003607880170372036c07a400b807a002c30184b70bce02c47d3803d0206002e058803d00ce002c2e884bb187a1374217843b0bce0034021803f1ae216d41538610807f00fc021800d02ce16f201fc5dd0ba2010c0068067016239ac22e8c87199a00fa021c00d001600f42ee85d10976137421785e7086a019c05885bb1ae22e8c75b85f2801b1774699800b8ba202c401e85dd09ae12ec26e804304ce39ac2c9845d0016101c20680e7183630c40da80008017177401e8c3d01621104006800b00c60184235859f0a7e15740b9821b070605e405e40e7807a12ec26e8e27081a3ccc0734043807a09d42828ccd0085019e03381090bb2047428285d6823b00f403381090b9a12ec26e85d9016210d421785d50bce059c1a54109816200f42ee81090976222c26e816d04a6010c03285051f46172421785e68213019412985c08207076c30184b90bc5039e03285c6816300f404fc031017e1382020c02b02b900fe03285b2807b01042ee803f007a042409b85ae808301042d8404380ca172a020c5ef0a0601042f2803f008617c41de85e080b7027c00340418a0604ec020801701621334121805a816301042ee85070be216e42f58e990ba1016e0fd803f008603c459c825f0356114c66740418a06016c01e80430082050c29481291586049c548814915a604e41c383831596349456840418292050c081805b016204742818a89007a01040948ab1027a141c23b80e7026504f6020803d1512049c5468ab512b216ac1c3813882670c2474b411d80b62a24094803d00b6010455b81490a062ad40a38ab0816305240a1810300b600f43f28503023a133426582770bce169c61881330162049c09e41338292140c02d803f007a2a7c5508147153104760a4814302061f94281805b007e00f472e8ca1026638047bf811d153e2a8408d8a9909da3d2409f411d9c023284281814300b6047c08e8067027d04f60b081568267052428181430206016c4ac8133029e049c0948157027a17720b0c139007a051c56783871525055e01e8ac915822a3c1c385e0829f0524281814300b600fc01e8a9f1542051c54c8727152d0526081850307b1050e081805b028600fc01e804101d22a540d48e40828f13b42f8414381d214a2081c05b027603c41d6810301e214a401f8041007a2a540d2814300ca354407885291cc60c420a1c0f1023235441838f49020604946a88f03016504fe2ec82530b9504ee281813a827b17c4132804a8273176c2f182650ba5040e08c81251c11016e281805a80bf06a4139825c80b7141c01f80410be2016c09c85dc80b7016c09e804f0bca040c02f83cf0bc1040e0278d45063e040c1018e86827b010c02085eb0be204ec1d684490bd104ee2f880678bba00fc020813880bf00fc2ef85e90772179202dc503009e06dc02d805f00c200fc2ee85df0be204ec2f2806701d2012a09dc5dd007e010407881399aa6012a058caaf15ae104c5664025804a135c058892a822f0d841ae835f0206007a058c4391d55029e00380250f0e10e40ab4025814e009405883970ca502c60128efc814f231c012c025103e045c012c4bb02720954058813d0276072401281031a6a3082012c02509ae029c26f413d809604f440f82550882009425d8ebb144504f60258117027a02c409c84d71c4e1fec34684eb073e142209ec0b903e1045e25c8c410c6102c63928435085602c471c8006816302c408b887300ca15943cd41178162095426b81171d460d546648c3310f6268208bc38f1d4502c60038e3904aa135c0588ea3199215e44d040b1804a18447514025804a389c058813d022e27ac1cf8daf13e904f609e806500961594028413d896a04f43018138827b019408b80b1036e005c09d8c81005610ac21a8051027a0e7c0fa413d902a20ec2c988de82770d740dc8f0108d902c60328117016239d461c81170f9202c626b813b016234f209dc1db199a0d5469e411780ca01442828dad0056089208acaf3162a032452140a5814a0142085c2850559041620a8105050e0f52081c01d07ee069c0814105803e3c047cf4103861e116a07bc5650c3d035e43081b101ad037e1b7801681af28c406c8b0e804f127c01386c3013e1aca065cc530b410306214842d123d02fe032803102ba3c42052ccbb0095028e0328050813b184c23d872e80ff01943c0407d98da279203dc1cb02523c92038c24300ca06bc055406d85423ce2024c803123201b4038804900fa01ec154807f0056320460986e70142240a03fc6e51c5e240203ec06d0092059c00b407b83f601f4060816702be249c0b1807b01ad01f603e815f0056058c76b407d82ce07ec49f873b0dca23ec49b8ead05f61dec71789011a720d741e68d6f1d9227a203dc669047a24fc6238916809301b4038804901ae01ec0158e3e80f70aa447d850907d203040b386e500f61cea024c1fb00fa081c03f8681124200ac024407f875e3c840c88195030e297469180b3045608a4490802b177a29ac5cf862f165a379c602407d9e420e9c1ff8be880e301b40fd84cd1d160ddc1d4406d80da01c4131407782be090c26683e902ce125c0fb8f67050e100a038ce8b099a0a8424e406d8aca21ac0ed886880d720dc4f5826711b5014603887c300da)))) (q (q (ReplayFast.packedGroup 6 0x3a038ce09001d003600680da80db026c106406386f60aba030c0631dfd011e467865100c6011c03088c8808f135c02340619dfe3bec1538102808f02c4467403384ee09340474031836a0182012c0f70095003e469800f014500462188048801f003c0128e7c801f00c4343891d001e333441580c1002100c601884eb0d0e264c03680330d0e0044038804680db20ac10f804183da131a018c0310021009601289bd0067059c3a6402d923a001a012c02d004a271c0f1827b04ca098400884cd04860ad40194025804a273401689c7036e004407089d302be010407580770266275a020c9cd0022133407781fb002e0fa47658e0d01260224786402d8a060042012c507002300944e3850500210096077801109d627140168255008206dc06d80251379010601289bd02ce00944e2802d04aa13ac00880ef01b61d3a012c9c5004a00b603189c4805705fc74040118022027c4e24011938a018c0168011139a00944e24011938a02c44e2802d005600444a689948057041c4e2802b005a10d44168065199a1eda016c065138a00b43c18041021100b64e2806d005a018c418402d80da2714077813900fe00b4074815d138901fe4e2806d0272059c4e384b5008213742b2807f0fb504e603280630ee101b64e280ef0272271c016815f01de271461e838b00d904e60328139199a1eea09cc26702ce01946668d750e29041e64089c480ff27144e380ef0876057c02482a5020e3bcc130819b00fe33340dd871e826706742328762823b0f6c1fe4109999a1fba081c4df073a001a077c0ef0d0e019402886f901360292077c0ef011620aa077c06303f62714266826f04b6049c121823681db0e2c71440eb8a0e2232074c43b054e0122053c0071c620142005c06f001501fe2408c84809303a4053806500a2012448d807f01d624641f385650066016476540eb80fe029c07480c187f601c203fc0a701d2090c07480a30092246c00380ef18bd01260608167020603a403f80c10a0e247c07580ed097a118c7348c83028a09841f483fb01d201940af804910061de4266824303f6131470640ed81820fec081806501da1e52075c0e90182141c48f807f0212078c081840708e619a408e80651006377c3ca80eb0dce005c7d5886a823b03a4283891f07f6085c032824300921e544a080e9099a01945e68e0307e10426060810307f6019407687108183246406080e880ff03a403f89190183358428380c080ff01fc08183fb01d9040e28180e881df0e2c6e6866081db333402440eb9b261982074c92100c6029e401808b80ca3334028407b80f633ac52d407b81d611c4152814b039a36940b3808a80af0804685402d80ae018c03d802d01d201940a6816b053e00b403d814d04e6383a02bc0630a0a095403280a700ae006c13f82851a6204243388e130205015e07a806304aa00b4074807b014e0fa402b8d46814f018c05382fc80f700b4031825501ea01ec0318255005a03b407880f501de351c66982571de504260318505123e1264217891a81df018c0538505005a03a412a832902123eb408e407b81da01ec0d582571c1903a612a805f81d2017a016c063014e0bf4016806304aa0fa40b380ef06163d92077c0f500c600b40b3825507d23d941868d4701de015e0438f3e805b00b40b3850500c6029c099810909be12ec02b8c8b105904ce03180a70ce900b6282806304aa029c0168109069604764ed842f13bd04260318108805b00b4031825500ca135c07a8eeb1afa1f341528f20805b018c12a80650a0a03d4270834b1afa3bac3e682a5005a30f432e843b1091042605386d0820730e43d740f5820603d469541038992269c003835706da03d6264819e81b7036c19e408f846226840478b9881cf04b465240bf823e079a05ec61b035234343d18d568163018c012408f8c8e0a2a045c34b04061b22031c603097212dc032820f00821eb43d5802b09c202fc045847107de180c25984d701d6023c7908a67054a052c031408f805613841538f04811700ac6408e6109c1002e005856080cf002c0f24063817e350c42e8ccf12b101860a0848680870f3c40f40318a06271a008c9c7002214144e140118022059c05889c70a062712008c9c70a0627144e38011008601846d7803100ce117403188d5011600ac72a408b9b5e095441684711b2e10bc4e44063811609542388062811713440fd8271045e3af463384b112ba023c2a1406780ce13440fd82711dbe02c413f808b045d02c66d789bc80cf36bc4de82551a860a944ac8d3100c73334417856f1cb500c623e8063006200b46b64063915e144472a845d09ba12ec25b880119d22452030c9c70e6e018c3a78061006210bc3a882a5099e11c40e64063886a018626e84b90e8d0046281804300ce00440308753139e223c46b81e3199a3724711883313b23e9c4f440118a06010c033806100c636bc46a8889016237dc4e4834b0022272a058c031085e0d2c4e440638e9e018c0588e27116a1d42058c1c91c4e3e9c3a84063847a1d1a030c0630ea6223c46b81e31b9201844ec406780861594432406382ba00c4030c3e91eca0a94291404380ca140c3de878b00c201940188435085e010c3db87b9054a133c0e640618a0601943de806109721e9a030c0650a0613743de404380ca00c421784710f71) (q (ReplayFast.packedGroup 6 0xbe40328a4b00422c6c24a8afd01a601260908b588043003407e803d05f20e940328a4b016e03342448b590226398c6dc8abb062e01a40108ccb01e100f602482f5009200f4067809118c22bf2067c0650092035457e805b001a033c02440d5801a020c05980cf874a00ea024c00d007a2d645ef80cf01aa2c6c57e8e8b19c100f600680490a06141c090812502462f84119817f031a11e45f18f3d007a27d2024c04903120002024c00d02462f140928be102422c6c281821918ba141c5ef8c5f070611e479e8828805f00bc069855919c22bf2018c00d0a0e01944fa80510062278c09f8208806327d408189a911c60aa408080f9009227ac0b38031186a1d6a081c00700a2247434a40f98d2a05444d440f784860032065c56b019503d6283800c80b7016c02840f180d200d2018c00d0a0e00c2077c5030019037607480f881b7015c52380a380ae028c5ea40cb80ca05041e480b515cd031e00684cb0f2103065918bef07062faa058cf1d0d29028e0b58bce813b04340a0409b801a026c37986010dba019474580510d8e07b426382670145026e04e809b00ca014414086528137003409b806500a23a2c04d8d950fe1028e2818dba81273334390407b982230740b68a6480db07445f04061811201fa024c14500220122006c06500a215940308cf3001a012a030c06500da014202cc379021a016403f405f93420f3c4f5405780ae058c0bb8a4a80af05ec528405396362f7c068803b149500ae00c801d07ee007c0d58d1708b50036051802b002e014c284800d1ab60182029c02b002e014c07480570126032c07880f880a700ac282801700a60bec02f84ad00f6116a02fc05f0056141403dc19b01de03dc616810880bf014c17d802b002e116427d825880a7014c015805f027a005c1dd80dd04ba097c25684fb08ad014e029807b1862017c09e8505076a0f3406380c1003602c413f8149053e0b241a681471832302c2088b9a816300ac0cd805f027a01ec02980b081833c0463c40b182921414032806100a208fc06080b1185a040a063c05f01ea01ec282847504e6140203dc02b002e01ec1948fac812708ec00f84fd011d01ee015801708e227ec02f80f500f5017e029802b002e1414032805f1f5a01440cd80930376031c0f18ccd0161031e6668102812700ac07b405f8056014c051805f199a030202fc0a300a6141402f8061029203bc08481e3054e004415481470915017e0a4802b002e017c28283dd1c4602c41ad813880bf03a404480f900ae03c47af405389a209c40b48187056900ae0b380611aee00ac02f80928057059c03080c701260f7c02980e90a1200ac12d84af01f20bec22540c780a603a40d4825d00561422029c509018e041c01580db0266024c0298391029d04ce17f8cbd0265016602c8bd8818f141c015824502ad027e04f8b6d16e2058c51d409f813e05cc0bb8a3e813f28e40b58b6e81232c6c0638b5880b32f841d98b3a80630384048805907ce132c15482a1054e00c40a0879102fa007c25880871e0202342818277022206246e3860904f22f12048c16700b20f9c26584b107ce132c15482a11a8e31d40488f3e8063309c018814302b6027c0aa8a770a16370a0aac0310286056c04f84cb084a0554283819305320a741a641939e720e941a9415b813e00c42658c3b184e0faa0a1c09f02860b940ad814305e200c404f850b05ca132c2838299032e0fbc0c941978c9a3e520c9c50318be11dc7df414382860d4a0a5c78f027e0f220a1c507006300c40a5818b028601820a5c1810063052c018834e8297027c154832103260182018c09f05e20b940188c2102fa1aea018c2a70546027c172815b00c20a6417882f30a0a0674285819711da0cdc6f9817d003e020c018814a833b345c0c9c9b91aee024a04fc1930292027c1538d1900c1027e0c98149067e004404f80ef055218ac083816719e635a407b419782e201fa0c9c50703020d4a0c5c2a710410616044837e83030a8c1a8409f8292027c030417b82e62f8a01bc2cd006d00e6166803882770b3409d4179859a0aea024c2e3009105de168804882eb0b3c024417385a601220b6c2d7009105ae16f804882c70b64024416185aa01220aec2dd0091054e170804882a30e540244145856e012209fc4370091003e1e3800e81f30f2c00740f1861a003a075c0f9001d03a6078800e81970d8c00740778a0e01da05ec15102a5018e144806280db01b40a54053805621f2023c0cb009100ae28280bd00a60984032802b028a03a46e7804680a703ac05e813f06b2014c1d685231ab904fe5988149054601240b3846700c102f609f80eb02ae02f40308b311a32052209fc15701d6072c13683b681d706a40ab402b828a036c099813f097e13cc2c98261005603aa0a2c3cd15ea05120abc167012635dc030414f80a23334075414d9c32003a030c06113c1052e0308692829301844f4414780c2088a0a2c0610b51050e0308cec827f01843ef413d80c23cb209dc061087d04e603089b6826701844d3410980c22382083c06112a5040e03087f881ef01843ac40ef80c227ca075c061107903a603088f481b701844fb40c180c21c8a058c061109d027e2168048812701844f7408f9e06003a044c35d001d0186030808901623b1a044c2a71d1e30e4051407f878a) (ReplayFast.packedGroup 6 0x60c23c83ed000200a42df8bcd148a2bdc5e08b570676076401180d30015010662e8008804f0104004802f00ca0bd40138141062a187c300820d0142001a013c02700120104202829b1a8e0a94029803f010d014e0b38009007e31bc79f4041804e03d4004804103160ea2020c0091a4a009c02080c70312036a020c0af004d00c61eb8ae6804f03bc026803100ca0144013804100a63654026800900ca20d409f893b1605014e077804d0062009c020808b0c6220d409f8b21019200ec528404180ca014407a80ef10761a444d280411b2602e463987e70e022c641e6814d04ed0136004802f004f001c0328051004e016c01acccd0c61009e032805101da002200ac03100fa118c4f640098146002400282e505e6026c1b48027094e03d40778059002a014c032835108f22a0418b8321064e07a40b881b7062602d401a81270252121c30f804d1c5e17f2026c0270952016402980ef011e08c201ac0a3004e129c03f801507121fcc40b8855006a145428c851f0a1e013455e8ce71545026e00380a300120014035c0f50301015607780308083237c133883a8013016400a805501ea03bc035809b016602dc00488d90852237a004c01500b201ac03280ef01ea0154013809b094e02cc05b8051001220d4020899e801303d4077842913ea002441d40b7860a06f2004c06500a203bc07a80b31b26377c4d2870101721f9c3208a6f16320024074804a8167194c31886911bbe1a5204dc06b01ea03bc02c801500a6279c059809b026211e45e5847f179902ce320812d07ae2d5a04dc0f500a603bc4f389a1013611e4060409b802a014c346847f037901ae02c805301de01ac130802709520164029804504b233ec02c80531862015407a80ef00ca026c01484731aba0bda04dcc31184a00a2047c261008a01ac12c8c310051020e040807700ea189200ac05301ea03bc0328059002a026c23c812102820494047835306a2047c151804f023639c473181830105023e029808f00a603bc0928059024203d423c809b14e206241748032813703bc02c80270952026c08f825a813702fc13b401580a6016407a806501de015423c8121024a009c2548123023e096c00a8dff01070b2c019405582be020c059829b00aa05040918e0e80ab02cc07a8167054a0d4400282a700ca07a402a8f850196026c5a440b380b2014c057c15f0306059c07a81e91cfd028e02980f501230d4c047c03b008d020e0b3815f00b2014c07a80ef010611cc0d9808f008a03bc13b8065179a2e845e184430f86159466687e2811f03d40778053010611cc02c82770b4e01145e08bcb179a102c03e408381de009c252816702be014c07a88b08103020c040815d02ea2952041ca5717e605b45ff408194b205cc5fa4013803a004a03dc05b014901de03d807714be05d4534407782ba05cc60a4075879e00c2006ca85001901be079800c80db01dc0064045808a0032034c11100190176070800c80b33a2c00640579b860032029cc5f00190126272800c807f138c0064039899a003201bc4cb001900be1d2800c804f13a4006402189ce0032009c23b01bd003e11d803e801304c40074005801a01942818009002604840a0811f024a048c04780710166003c25785451e1a0012009c00d002600840178027000900be006802f0042140c004806501d201241d2818501d602ba002c00d0a06001413c8c88805f00340178503001201940388049011e0f8a017c00d16b2004c281800900ca001430f8131178a04ac0978b3b163602040178279049203942a585470a7e05942a880bb000207b40c68bb300ea03fc105402f801a0084009802785ea3a2a009c00d0042140c0048065000a187c525802f074a009c10b80130092023c01b8b5907c601bc09380e900722c6c025851303de14f41f2820a806f003400980210a06002401783a50092023c0138217149600140908b1b007a2bf401183e5192600da01ec0650589004e009812516b1004e006803d0042140c0138507042e00bc1d28a4b17c60014032806f0072144c2b8853d00a6105c731812f08f20b2c58d8be5179e02ec009816e80a7085c57e8d9119ba2c6a01ec00d004200bc1d28048804f00340108503001200bc1d28065000a187c01e8131178a09e40298141016a2d6457e8dbb004e099c327405381d2049414b403d801a008401e8bcf0a06002401783a5149600140328be10092023c16280c515fa2c6c011838712ca00da024c065000a187c05a8afd1c6219ca01ec02105ce00be277800c804300845ef802f179e05845f1402f98a6003462f80219a0e2f3c62e805680130014058806c800b00f45258005001233ac051400980122d640028021007a122402983a90282049402c402180920026032803d14960364069855900122f7a002c03d149600140108121163603441738bde80430034032803d14962d640698559005e2bf409381af01060f8c05a4009892a2bf2002c00d179e2f8c002840b17ca101c281850708f10016006803d05f20e940348bcf17c6292c01083fb054a04ec2cc85970ae214740028179001203c41fc8aba800b00345f1803d05f20e94034802107f604ec2cb851d0b36152415280fd179e140c525805d06720ccc01a8be117b200140e88f9101c62cea034c065007a292c0a080b516b2034c57e4021807a))) (q (q (ReplayFast.packedGroup 5 0x65435182b2801305040278f35050e00242ba400b8282048c00280f506a60d44151804f023e046c0328e630013000401b81911d2e369c00783f3010d001600080f70009001e04b80a4800b001c0a08005015a0494004800a800b03bc0038123024a002c0a08005053a01e415182c3001e00ec67880828017061404e8070801303bc01b80f5000e048c092814100160d4c01d8011002e07cc07a8141024a0d4c01d8009000a025c6838077008636540284011851e020a005c007024605041518005012e308400980a4801303d40038037028201541518c2102fa03bc09180130b2210841f58125000a027403881f91afa344a003c0f5000604d4003806500a2002432984450fe100260288009012637942228690801320ec6f28720800b3cfc0878078800703dc000c0ef0006000407a800b02fe3f1400283711d5207fc6318dbd1afe07a4689828d1d2d0016005800100063f1407a800b00ca04b406181e900ba15cc74b82c10155000e0008003000a002c004802f05de105c0bf8e731b2225aa001c00900ca0044017800700a200241c580650005004600080058016019402e80aa8007029c7144001802a03d4004802f0022019400084951b22032c711814100ca181401840018016002400a82f501ea00bc008806500021dd42a28d8300ca05040658315004500060058009002a00e407a802f00220fec0328479000207fc2988cdb046e04a4091826f012a02d44298119064a0562000c00b0072005407a800905ea07f423c82e701f60bc4002802f00220fec01e8001000607047068e87036e12b40fd822d02e20cc403f88ff193a006408f8389003601cc08a875f1b7e073c02f8e2300cd000e004800b007207f401e8e870005008e711868c8007002c01c801501ea07a400482f508f20b9c178802f00ca05c403f80031e6a35246c181c5056a006408f807b003702c40258b3f1792092c5d2401980120bd40328dc70049000e00280650282032c6e38221016211fc5f74001801601940008199005208cc0ee8dd91d0e360c3028002802b00441fd80188023004400a800700120e2c53140158036008c004802f01ea11cc00a806f18a62f5c0b1817714a631440024011803603d400489a1135226942318027005e00440378023004f019433e805100120e2c003805b1c51008e0058039001201b40fd837680370064004802f00ca0144345805b0419006600580650155002e07a8027018a023400480ef013200fc258800b07de11dc00c8d250845006601380c50012023404c803f0962002c0208419009a0d4c06d400b804e031400d8019001203bc073803f025a02340908ce10082) (ReplayFast.packedGroup 4 0x414c800b001e0a9c077801501ea0be467d800906fe3c0470384b1052202a404283db07de097c0cd8013001a120c3c78dbb0eae1a3a006c40113bd0026005800500020be40778cfb05320a8c07a84ab06c2022400f802b017a11dc006400580d600060088003001617fc002806501de005407a80170002015c00c810b013e007414a80d71b823b74031814b02e203bc07a800b029a002400d401d81ea18240108edd003900860858065000603bc005813103a20204044827903a63b7406e401d81de002c03080b1184630740a98a648037267c09f89a48033341c02b80f500160a7400b8001000a005404f83eb0732007c6fd878f029604740434017801603d41a98046800b03d400580050121000615382a10001003e07a8299000a006400780ef08f1003e0a082a301ea0d440918121001e04940778005000629c400b803280330a6400282ca800301a40004017831e000200ac0490001004e0c8800080230654000400b80420002004c07500ed00160008021006e050400280f501de00242c8800b06fe01e41af804f1e72045c0be8f72801700240a0800501523a5c0058009006e0504054809d000a059c0328003003a0a7461081051b81002e01b8141001203bc2c8800501ea3c541428037010e3a5a004c0050246002c004800102ce)) (q (ReplayFast.packedGroup 1 0x430f8003006900060328001005a0142000c00b00060004032800f000a00240038184801303bc028804500960afc20d87051d1a1bca002c011000a) (ReplayFast.packedGroup 0 0xca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22802 : (runProg 6 (evenMask 217) (s22802,get4 s22802 0) p22802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h76 h79 h82 h84 h96 h98 h107 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s22802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5446,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u121 Z1279 121),Z5857,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R (R Z2585 u18 18) u34 34) u54 54) u58 58) u178 178),Z7788,(R (R (R (R (R Z2585 u18 18) u34 34) u54 54) u58 58) u178 178),(R (R (R (R (R Z2585 u18 18) u34 34) u54 54) u58 58) u178 178)⟩,(R (R (R Z4744 u48 48) u76 76) u112 112)⟩,⟨⟨(R u1 Z398 1),(R Z5556 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6896,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2885,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨Z654,Z5670,Z654,Z654⟩,⟨Z1893,(R Z7134 u28 28),Z1893,Z1893⟩,(R Z3263 u125 125),(R (R Z5039 u48 48) u112 112)⟩,⟨⟨Z958,Z5780,Z958,Z958⟩,⟨Z2194,(R Z7588 u28 28),Z2194,Z2194⟩,Z3689,(R Z5340 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5475 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1366 u28 28) u155 155),Z6733,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R Z2661 u116 116),Z7845,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4794 u76 76)⟩,⟨⟨Z459,Z5578,Z459,Z459⟩,⟨(R u98 Z1746 98),Z6931,(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R u57 Z2947 57),(R Z4896 u76 76)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5691 u48 48) u112 112),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u98 Z1951 98),(R (R Z7255 u28 28) u116 116),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3375,(R (R Z5215 u48 48) u112 112)⟩,⟨⟨Z1046,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1046,Z1046⟩,⟨(R Z2264 u48 48),(R Z7643 u28 28),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3823,Z5379⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5495,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1424,(R Z6808 u28 28),Z1424,Z1424⟩,Z2719,(R (R Z4817 u76 76) u107 107)⟩,⟨⟨(R Z519 u15 15),(R Z5614 u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1794,Z7002,Z1794,Z1794⟩,(R u57 Z3031 57),(R Z4953 u96 96)⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R Z5710 u48 48) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z2042,(R Z7393 u116 116),Z2042,Z2042⟩,Z3427,Z5272⟩,⟨⟨(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),(R (R Z5819 u48 48) u112 112),(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z2336,(R Z7734 u28 28),Z2336,Z2336⟩,Z4255,(R (R Z5398 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5520 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1553,(R Z6867 u116 116),Z1553,Z1553⟩,Z2827,(R (R (R Z4842 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5636 u48 48) u96 96) u112 112),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1838,(R Z7058 u28 28),Z1838,Z1838⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z4990 u96 96)⟩,⟨⟨(R u82 Z897 82),Z5750,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u121 Z2119 121),Z7454,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3505,Z5301⟩,⟨⟨Z1196,(R (R Z5841 u48 48) u112 112),Z1196,Z1196⟩,⟨(R u57 Z2518 57),(R Z7760 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R (R Z4595 u48 48) u107 107) u112 112),Z5426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5452,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),Z5861,(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2616,(R Z7796 u116 116),Z2616,Z2616⟩,(R Z4748 u76 76)⟩,⟨⟨(R u65 Z422 65),Z5560,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6900,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4881 u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5675 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1903,(R Z7192 u28 28),Z1903,Z1903⟩,(R u128 (R (R Z3315 u96 96) u112 112) 128),Z5049⟩,⟨⟨(R u84 (R u82 Z999 82) 84),Z5784,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R Z2215 u171 171),(R Z7593 u28 28),(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3696,(R Z5354 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5480 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1374,Z6749,Z1374,Z1374⟩,⟨Z2667,(R Z7851 u116 116),Z2667,Z2667⟩,(R (R Z4800 u76 76) u96 96)⟩,⟨⟨Z473,Z5584,Z473,Z473⟩,⟨(R u98 Z1755 98),Z6943,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u121 Z2957 121),(R Z4902 u76 76)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5696,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7262,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3382,(R (R Z5228 u48 48) u112 112)⟩,⟨⟨Z1058,(R (R (R Z5801 u48 48) u107 107) u112 112),Z1058,Z1058⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7657,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3866,(R (R (R Z5383 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨Z268,Z5500,Z268,Z268⟩,⟨Z1447,(R Z6842 u28 28),Z1447,Z1447⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4823 u76 76)⟩,⟨⟨Z548,(R (R Z5619 u96 96) u107 107),Z548,Z548⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z7006,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u121 Z3045 121),Z4960⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5730,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z2055 u48 48),(R Z7434 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3443,(R (R (R Z5278 u48 48) u107 107) u112 112)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z5823,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7738 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4303,(R (R Z5402 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5530,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1564,Z6878,Z1564,Z1564⟩,Z2840,(R Z4846 u76 76)⟩,⟨⟨(R u79 Z628 79),(R Z5642 u96 96),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u98 Z1848 98),Z7073,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R (R Z3121 u116 116) u122 122),Z5010⟩,⟨⟨(R u84 (R u82 Z905 82) 84),(R Z5759 u107 107),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z2136,(R Z7459 u116 116),Z2136,Z2136⟩,Z3524,Z5312⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z5845 u48 48) u112 112),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u121 Z2538 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z4659 u48 48) u112 112),(R Z5432 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5464 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1322 82),Z5866,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2623,Z7824,Z2623,Z2623⟩,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u65 Z430 65),(R (R Z5566 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1701 65),Z6911,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2914,(R (R (R Z4886 u48 48) u76 76) u112 112)⟩,⟨⟨Z683,(R Z5679 u107 107),Z683,Z683⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z7217 u28 28),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z3326,Z5196⟩,⟨⟨(R u84 (R u82 Z1007 82) 84),Z5788,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z2246,Z7598,Z2246,Z2246⟩,Z3752,Z5360⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5485,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1386,(R Z6762 u116 116),Z1386,Z1386⟩,Z2672,(R (R (R Z4806 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R (R (R Z5591 u48 48) u96 96) u112 112),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨(R u98 (R Z1763 u66 66) 98),Z6973,(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4935⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5700,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u7 Z1987 7),(R Z7297 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3388,(R Z5245 u96 96)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5809 u107 107),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2295,(R Z7688 u28 28),Z2295,Z2295⟩,(R (R Z4095 u48 48) u112 112),(R Z5388 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z5508,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z6846 u28 28) u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2761,(R (R (R Z4829 u76 76) u96 96) u107 107)⟩,⟨⟨Z555,(R (R Z5624 u96 96) u107 107),Z555,Z555⟩,⟨Z1824,Z7023,Z1824,Z1824⟩,(R u121 Z3057 121),Z4965⟩,⟨⟨(R u65 Z849 65),(R (R Z5735 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z7441,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,Z3469,Z5287⟩,⟨⟨(R u7 Z1139 7),Z5827,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2415,(R Z7750 u28 28),Z2415,Z2415⟩,(R (R Z4343 u48 48) u112 112),Z5411⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5541,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1592,Z6886,Z1592,Z1592⟩,Z2862,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨Z635,(R Z5649 u96 96),Z635,Z635⟩,⟨(R u98 Z1855 98),Z7114,(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),Z5019⟩,⟨⟨(R Z938 u20 20),(R (R Z5770 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z2160 u34 34) u58 58) u170 170),(R Z7481 u116 116),(R (R (R Z2160 u34 34) u58 58) u170 170),(R (R (R Z2160 u34 34) u58 58) u170 170)⟩,Z3642,Z5319⟩,⟨⟨(R u57 Z1248 57),(R (R Z5849 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2547 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4671 u48 48) u112 112),(R (R (R Z5436 u48 48) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1358,Z5871,Z1358,Z1358⟩,⟨Z2655,(R Z7835 u116 116),Z2655,Z2655⟩,(R Z4783 u76 76)⟩,⟨⟨Z450,(R (R Z5571 u48 48) u112 112),Z450,Z450⟩,⟨(R u98 Z1740 98),Z6923,(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R u57 Z2940 57),(R Z4891 u76 76)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5687 u48 48) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1928,(R Z7248 u28 28),Z1928,Z1928⟩,Z3355,Z5207⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5793 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2256,Z7604,Z2256,Z2256⟩,Z3793,Z5372⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5490 u48 48) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1391,Z6786,Z1391,Z1391⟩,Z2680,(R Z4810 u76 76)⟩,⟨⟨Z503,(R Z5606 u96 96),Z503,Z503⟩,⟨Z1787,(R Z6992 u28 28),Z1787,Z1787⟩,(R u57 Z3021 57),Z4949⟩,⟨⟨Z772,Z5704,Z772,Z772⟩,⟨(R u7 Z1995 7),(R Z7356 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3415,(R (R Z5251 u48 48) u112 112)⟩,⟨⟨Z1079,(R Z5815 u107 107),Z1079,Z1079⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7701,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R (R Z4227 u48 48) u112 112),Z5392⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z5514 u48 48) u96 96) u112 112),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6852,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4836 u76 76) u96 96)⟩,⟨⟨Z564,(R (R (R Z5632 u48 48) u96 96) u112 112),Z564,Z564⟩,⟨Z1828,Z7038,Z1828,Z1828⟩,Z3079,Z4978⟩,⟨⟨(R u65 Z856 65),Z5740,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2089 57),(R Z7448 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3498,(R (R Z5296 u48 48) u112 112)⟩,⟨⟨(R u7 Z1148 7),Z5833,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z7754 u28 28),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,Z4419,(R Z5422 u107 107)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5549,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1614,(R Z6891 u28 28),Z1614,Z1614⟩,(R (R Z2876 u87 87) u103 103),(R Z4865 u76 76)⟩,⟨⟨Z644,(R (R Z5656 u48 48) u112 112),Z644,Z644⟩,⟨(R Z1869 u116 116),(R Z7130 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u128 Z3245 128),(R (R Z5029 u48 48) u112 112)⟩,⟨⟨Z943,Z5776,Z943,Z943⟩,⟨Z2166,Z7487,Z2166,Z2166⟩,Z3649,Z5328⟩,⟨⟨(R u121 Z1271 121),Z5853,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2556,(R Z7780 u116 116),Z2556,Z2556⟩,(R Z4739 u76 76),(R Z5441 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5447 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1280 121),Z5858,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R (R Z2586 u18 18) u34 34) u54 54) u58 58) u178 178),Z7791,(R (R (R (R (R Z2586 u18 18) u34 34) u54 54) u58 58) u178 178),(R (R (R (R (R Z2586 u18 18) u34 34) u54 54) u58 58) u178 178)⟩,(R Z4745 u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z5557 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1672 1),Z6897,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2888,(R (R Z4873 u76 76) u107 107)⟩,⟨⟨Z657,Z5671,Z657,Z657⟩,⟨Z1894,(R (R Z7135 u28 28) u116 116),Z1894,Z1894⟩,(R u128 (R u126 Z3291 126) 128),(R (R Z5040 u48 48) u112 112)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5781,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2196,(R Z7590 u28 28),Z2196,Z2196⟩,Z3690,(R Z5344 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5476 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1368,(R Z6738 u28 28),Z1368,Z1368⟩,⟨(R Z2662 u116 116),(R Z7846 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4796 u76 76)⟩,⟨⟨Z461,Z5579,Z461,Z461⟩,⟨(R u98 Z1749 98),(R Z6936 u28 28),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4897 u76 76)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5692 u48 48) u112 112),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1954,(R Z7256 u28 28),Z1954,Z1954⟩,Z3376,Z5220⟩,⟨⟨Z1049,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1049,Z1049⟩,⟨(R Z2267 u48 48),(R Z7648 u28 28),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3824,Z5380⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5496,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1429 84),(R Z6829 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2735,(R (R (R Z4819 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 Z531 79),(R Z5615 u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z7003,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u57 Z3032 57),Z4956⟩,⟨⟨Z811,(R (R (R Z5718 u48 48) u107 107) u112 112),Z811,Z811⟩,⟨(R Z2052 u48 48),(R Z7413 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3428,Z5274⟩,⟨⟨(R u82 Z1103 82),(R (R Z5820 u48 48) u112 112),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2339,(R Z7735 u28 28),Z2339,Z2339⟩,(R (R Z4285 u48 48) u112 112),(R (R Z5399 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z5523 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1554,Z6874,Z1554,Z1554⟩,Z2830,(R Z4843 u76 76)⟩,⟨⟨(R Z621 u15 15),(R (R (R Z5637 u48 48) u96 96) u112 112),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1839 u34 34) u164 164),Z7059,(R (R Z1839 u34 34) u164 164),(R (R Z1839 u34 34) u164 164)⟩,(R u128 Z3103 128),(R Z4993 u107 107)⟩,⟨⟨(R u82 Z899 82),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u121 Z2126 121),Z7456,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3506,Z5304⟩,⟨⟨Z1197,(R (R Z5842 u48 48) u112 112),Z1197,Z1197⟩,⟨(R u57 Z2524 57),(R (R Z7761 u28 28) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4619 u107 107),Z5427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5453,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5862,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2619,Z7818,Z2619,Z2619⟩,(R Z4749 u76 76)⟩,⟨⟨(R u65 Z424 65),Z5561,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6902,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z4883 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5676 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1905,Z7193,Z1905,Z1905⟩,Z3318,Z5054⟩,⟨⟨(R u84 Z1001 84),Z5785,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2242,(R Z7594 u28 28),Z2242,Z2242⟩,Z3725,Z5355⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5481 u48 48) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1377,(R Z6754 u28 28),Z1377,Z1377⟩,Z2668,(R Z4801 u76 76)⟩,⟨⟨Z476,Z5586,Z476,Z476⟩,⟨(R u98 (R Z1760 u66 66) 98),(R Z6961 u28 28),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,(R u121 Z2961 121),(R Z4903 u76 76)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5697,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u7 Z1981 7),(R Z7276 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3384,Z5233⟩,⟨⟨Z1067,(R Z5804 u107 107),Z1067,Z1067⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7659,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3868,(R Z5384 u107 107)⟩⟩,⟨⟨⟨Z269,Z5501,Z269,Z269⟩,⟨Z1461,(R Z6843 u28 28),Z1461,Z1461⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4824 u76 76)⟩,⟨⟨Z550,(R (R Z5620 u96 96) u107 107),Z550,Z550⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z7016,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u121 Z3046 121),Z4962⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5732 u48 48) u112 112),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z2068,Z7435,Z2068,Z2068⟩,Z3445,(R Z5283 u107 107)⟩,⟨⟨(R u7 Z1132 7),Z5824,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7739 u28 28) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4311,Z5407⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5531,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1566,(R Z6879 u116 116),Z1566,Z1566⟩,Z2848,(R Z4847 u76 76)⟩,⟨⟨(R u79 Z629 79),(R Z5645 u96 96),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1849,Z7078,Z1849,Z1849⟩,Z3211,(R (R Z5014 u48 48) u112 112)⟩,⟨⟨(R u82 (R Z915 u66 66) 82),(R (R Z5761 u48 48) u112 112),(R u82 (R Z915 u66 66) 82),(R u82 (R Z915 u66 66) 82)⟩,⟨Z2140,Z7460,Z2140,Z2140⟩,Z3545,Z5316⟩,⟨⟨Z1235,(R (R Z5846 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u121 Z2541 121),(R Z7765 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4663 u48 48) u112 112),(R Z5433 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5466 u48 48) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1328 82),Z5867,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2632,(R Z7825 u116 116),Z2632,Z2632⟩,(R (R (R Z4777 u48 48) u76 76) u112 112)⟩,⟨⟨(R u65 Z431 65),(R (R Z5567 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1703 65),Z6916,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u128 Z2924 128),(R (R (R Z4887 u48 48) u76 76) u112 112)⟩,⟨⟨Z689,(R (R Z5680 u48 48) u112 112),Z689,Z689⟩,⟨(R Z1922 u69 69),Z7222,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3351,(R Z5199 u107 107)⟩,⟨⟨(R u84 (R u82 Z1008 82) 84),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z2250,Z7600,Z2250,Z2250⟩,Z3754,Z5361⟩⟩,⟨⟨⟨Z163,Z5486,Z163,Z163⟩,⟨Z1388,(R Z6769 u28 28),Z1388,Z1388⟩,Z2674,(R Z4807 u76 76)⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R Z5596 u96 96),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨(R u98 (R Z1764 u66 66) 98),Z6975,(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,Z3018,Z4937⟩,⟨⟨(R u79 Z754 79),Z5701,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u7 Z1990 7),Z7298,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3390,(R Z5246 u96 96)⟩,⟨⟨(R Z1074 u69 69),(R Z5810 u107 107),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2310,(R Z7692 u28 28),Z2310,Z2310⟩,Z4191,(R Z5389 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R Z5509 u96 96),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6847 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2764,(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112)⟩,⟨⟨Z557,(R (R (R Z5625 u48 48) u96 96) u112 112),Z557,Z557⟩,⟨Z1825,Z7024,Z1825,Z1825⟩,(R u121 Z3059 121),(R Z4966 u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R Z5736 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z7442 u116 116),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,Z3470,Z5290⟩,⟨⟨(R u7 Z1141 7),Z5829,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z7751 u28 28),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,(R Z4387 u107 107),Z5417⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5542 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u79 Z1595 79),Z6888,(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R Z2872 u103 103),(R (R (R Z4861 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 Z637 79),(R Z5650 u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u98 Z1857 98),(R Z7118 u28 28),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z5022 u48 48) u107 107) u112 112)⟩,⟨⟨(R Z940 u20 20),(R (R Z5771 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z7482,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,Z3644,(R (R Z5320 u48 48) u112 112)⟩,⟨⟨(R u121 Z1265 121),(R (R Z5850 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2548 121),Z7777,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4691,(R Z5437 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5471,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1362 u28 28) u155 155),Z5872,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2656,Z7837,Z2656,Z2656⟩,(R Z4784 u76 76)⟩,⟨⟨Z452,Z5574,Z452,Z452⟩,⟨(R u98 Z1741 98),Z6926,(R u98 Z1741 98),(R u98 Z1741 98)⟩,(R u57 Z2941 57),(R Z4892 u76 76)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5688 u48 48) u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R Z7252 u28 28),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,Z3357,Z5208⟩,⟨⟨Z1023,(R Z5794 u107 107),Z1023,Z1023⟩,⟨Z2257,Z7618,Z2257,Z2257⟩,Z3794,(R Z5373 u107 107)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R Z5491 u48 48) u112 112),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨Z1392,Z6788,Z1392,Z1392⟩,Z2683,(R Z4811 u76 76)⟩,⟨⟨(R Z514 u15 15),(R (R Z5608 u96 96) u107 107),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1788,(R Z6996 u28 28),Z1788,Z1788⟩,(R u57 Z3022 57),Z4950⟩,⟨⟨(R Z779 u15 15),Z5705,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u7 Z1996 7),(R Z7357 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3420,Z5256⟩,⟨⟨(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),(R Z5816 u107 107),(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7723,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4231,Z5394⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5515 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6864,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4837 u76 76) u96 96)⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R (R Z5633 u48 48) u96 96) u112 112),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1835,(R Z7043 u28 28),Z1835,Z1835⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z4981 u96 96)⟩,⟨⟨(R u84 (R u82 Z891 82) 84),Z5741,(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨(R u57 Z2095 57),(R Z7449 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3500,(R (R Z5297 u48 48) u112 112)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5838 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2507,(R Z7755 u28 28),Z2507,Z2507⟩,(R (R Z4435 u96 96) u107 107),Z5423⟩⟩,⟨⟨⟨Z387,Z5550,Z387,Z387⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6892,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2877 u87 87) u103 103),(R Z4866 u76 76)⟩,⟨⟨(R Z650 u69 69),Z5661,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1871,(R Z7131 u28 28),Z1871,Z1871⟩,(R u128 Z3246 128),(R (R Z5036 u48 48) u112 112)⟩,⟨⟨(R u84 Z945 84),Z5777,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u98 Z2171 98),(R Z7488 u116 116),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3651,(R Z5331 u107 107)⟩,⟨⟨(R u121 Z1274 121),Z5854,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2560,Z7781,Z2560,Z2560⟩,(R Z4740 u76 76),(R Z5442 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5449,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1282,Z5859,Z1282,Z1282⟩,⟨(R u98 (R u82 Z2596 82) 98),(R Z7792 u116 116),(R u98 (R u82 Z2596 82) 98),(R u98 (R u82 Z2596 82) 98)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u65 Z418 65),(R Z5558 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6898,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2897,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨Z663,(R (R (R Z5673 u48 48) u107 107) u112 112),Z663,Z663⟩,⟨Z1897,(R Z7156 u116 116),Z1897,Z1897⟩,(R u128 (R u126 Z3292 126) 128),(R (R Z5041 u48 48) u112 112)⟩,⟨⟨(R u84 (R u82 Z997 82) 84),Z5782,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z2198,(R Z7591 u28 28),Z2198,Z2198⟩,Z3691,(R (R (R Z5345 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5478 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1370,Z6744,Z1370,Z1370⟩,⟨(R Z2663 u116 116),(R Z7849 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4797 u76 76)⟩,⟨⟨Z462,Z5580,Z462,Z462⟩,⟨(R u98 Z1750 98),Z6937,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u121 Z2955 121),(R Z4899 u76 76)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5693,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u98 Z1957 98),Z7258,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3378,Z5221⟩,⟨⟨Z1054,(R (R (R Z5799 u48 48) u107 107) u112 112),Z1054,Z1054⟩,⟨Z2282,(R Z7649 u28 28),Z2282,Z2282⟩,Z3825,Z5381⟩⟩,⟨⟨⟨Z247,Z5497,Z247,Z247⟩,⟨(R u84 Z1435 84),(R Z6839 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4821 u76 76)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z5616 u96 96),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1814 u67 67) u103 103),Z7004,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z3033 57),(R Z4957 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z5723 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2053,Z7414,Z2053,Z2053⟩,Z3430,Z5275⟩,⟨⟨Z1105,(R (R Z5821 u48 48) u112 112),Z1105,Z1105⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7736 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R (R Z4287 u48 48) u112 112),(R (R Z5400 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5524,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1557,Z6875,Z1557,Z1557⟩,Z2836,(R Z4844 u76 76)⟩,⟨⟨(R Z625 u15 15),(R Z5639 u96 96),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u98 Z1845 98),Z7064,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u128 Z3104 128),Z5000⟩,⟨⟨(R u84 (R u82 Z901 82) 84),(R Z5756 u107 107),(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨(R u121 Z2128 121),Z7457,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3519,Z5305⟩,⟨⟨(R Z1205 u20 20),(R (R Z5843 u48 48) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2525 57),(R Z7762 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R (R Z4623 u48 48) u112 112),Z5429⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5457 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),Z5863,(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2620,Z7822,Z2620,Z2620⟩,(R Z4750 u76 76)⟩,⟨⟨(R u65 Z427 65),Z5563,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1698 65),Z6905,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u128 Z2912 128),(R (R (R Z4884 u48 48) u76 76) u112 112)⟩,⟨⟨Z679,(R Z5677 u107 107),Z679,Z679⟩,⟨Z1914,Z7198,Z1914,Z1914⟩,Z3322,Z5056⟩,⟨⟨(R u84 Z1002 84),Z5786,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2244,(R (R Z7595 u28 28) u116 116),Z2244,Z2244⟩,Z3727,(R (R Z5356 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5482,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1378,Z6755,Z1378,Z1378⟩,Z2669,(R Z4803 u76 76)⟩,⟨⟨Z485,(R (R Z5589 u96 96) u107 107),Z485,Z485⟩,⟨(R u98 (R Z1761 u66 66) 98),Z6962,(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,(R u121 Z2962 121),(R (R Z4930 u48 48) u112 112)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5698,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u7 Z1984 7),(R Z7288 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3385,Z5234⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5805 u107 107),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7682,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,(R (R (R Z4021 u48 48) u76 76) u112 112),(R Z5385 u107 107)⟩⟩,⟨⟨⟨Z271,Z5502,Z271,Z271⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6844 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2757,(R Z4825 u76 76)⟩,⟨⟨Z551,(R (R Z5622 u96 96) u107 107),Z551,Z551⟩,⟨Z1818,Z7019,Z1818,Z1818⟩,(R u121 Z3048 121),Z4963⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z5733 u48 48) u112 112),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R (R Z2077 u103 103) u112 112),Z7439,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,Z3446,(R (R Z5285 u48 48) u112 112)⟩,⟨⟨(R u7 Z1135 7),Z5825,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2401,(R Z7740 u28 28),Z2401,Z2401⟩,Z4315,Z5409⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5535 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1579 u15 15),Z6884,(R Z1579 u15 15),(R Z1579 u15 15)⟩,Z2850,(R (R (R Z4852 u48 48) u76 76) u112 112)⟩,⟨⟨Z631,(R Z5646 u96 96),Z631,Z631⟩,⟨Z1851,(R Z7080 u116 116),Z1851,Z1851⟩,Z3231,Z5016⟩,⟨⟨Z917,(R (R Z5768 u48 48) u112 112),Z917,Z917⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z7469,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,Z3611,Z5317⟩,⟨⟨(R u57 Z1239 57),(R (R Z5847 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2542 121),(R (R Z7766 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4665 u48 48) u112 112),(R (R Z5434 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5467,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5868,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2651,Z7827,Z2651,Z2651⟩,(R Z4778 u76 76)⟩,⟨⟨Z436,(R (R Z5569 u48 48) u112 112),Z436,Z436⟩,⟨(R u65 Z1704 65),Z6920,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2927 u116 116) u118 118),(R (R (R Z4888 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z700 u110 110),Z5682,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z7238 u28 28),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3352,Z5200⟩,⟨⟨(R u84 (R u82 Z1010 82) 84),(R Z5790 u107 107),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2251,Z7601,Z2251,Z2251⟩,Z3756,Z5362⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5488 u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1389,(R Z6783 u28 28),Z1389,Z1389⟩,Z2677,(R Z4808 u76 76)⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R Z5597 u96 96),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨Z1765,Z6979,Z1765,Z1765⟩,(R u57 Z3019 57),(R (R Z4945 u48 48) u112 112)⟩,⟨⟨Z758,Z5702,Z758,Z758⟩,⟨(R u7 Z1992 7),Z7303,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3412,(R Z5249 u107 107)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5812 u107 107),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7693 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4207,(R (R Z5390 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R Z5511 u96 96),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1487,Z6849,Z1487,Z1487⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4832 u76 76) u96 96)⟩,⟨⟨Z559,(R Z5626 u96 96),Z559,Z559⟩,⟨Z1826,(R Z7032 u116 116),Z1826,Z1826⟩,(R Z3069 u107 107),(R (R Z4972 u48 48) u112 112)⟩,⟨⟨(R u65 Z853 65),(R (R Z5737 u48 48) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2083,Z7443,Z2083,Z2083⟩,Z3471,(R (R Z5292 u48 48) u112 112)⟩,⟨⟨(R u7 Z1143 7),Z5830,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R Z7752 u28 28) u116 116),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z4399,(R Z5418 u96 96)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5544 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u79 Z1598 79),Z6889,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R (R Z2874 u87 87) u103 103),(R Z4862 u76 76)⟩,⟨⟨(R u79 Z638 79),(R Z5652 u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u98 Z1859 98),Z7124,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z5026 u107 107)⟩,⟨⟨(R Z941 u20 20),(R (R Z5772 u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R Z7484 u116 116),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,Z3645,Z5321⟩,⟨⟨(R u121 Z1268 121),(R (R Z5851 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2550 121),Z7778,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4736 u76 76),(R Z5438 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6713,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2657,Z7843,Z2657,Z2657⟩,(R Z4789 u76 76)⟩,⟨⟨Z453,Z5575,Z453,Z453⟩,⟨(R u98 Z1743 98),Z6928,(R u98 Z1743 98),(R u98 Z1743 98)⟩,(R u57 Z2945 57),(R Z4893 u76 76)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5689 u48 48) u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R Z7253 u28 28),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,Z3359,(R Z5209 u96 96)⟩,⟨⟨Z1032,(R Z5795 u107 107),Z1032,Z1032⟩,⟨Z2258,Z7627,Z2258,Z2258⟩,Z3800,(R (R Z5375 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5492 u48 48) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1393,Z6789,Z1393,Z1393⟩,(R Z2689 u20 20),(R Z4812 u76 76)⟩,⟨⟨(R Z515 u15 15),(R (R (R Z5610 u48 48) u96 96) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1790,(R Z6997 u28 28),Z1790,Z1790⟩,(R u57 Z3029 57),Z4951⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z5706,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u7 Z1997 7),(R Z7358 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3422,(R (R Z5261 u48 48) u112 112)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5817 u48 48) u112 112),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7728 u116 116),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z4251,Z5395⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5516 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6865,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2825,(R Z4839 u76 76)⟩,⟨⟨Z599,(R (R (R Z5634 u48 48) u96 96) u112 112),Z599,Z599⟩,⟨Z1836,Z7049,Z1836,Z1836⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R Z4984 u48 48) u96 96) u112 112)⟩,⟨⟨(R u84 (R u82 Z892 82) 84),Z5744,(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨(R u121 Z2115 121),(R Z7450 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3501,Z5298⟩,⟨⟨Z1182,(R (R Z5839 u48 48) u112 112),Z1182,Z1182⟩,⟨(R u57 Z2509 57),(R Z7756 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R (R Z4443 u48 48) u96 96) u112 112),(R (R Z5424 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5551 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6894,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2878,(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112)⟩,⟨⟨Z652,(R Z5663 u107 107),Z652,Z652⟩,⟨Z1877,(R Z7132 u28 28),Z1877,Z1877⟩,(R u128 Z3247 128),(R (R Z5037 u48 48) u112 112)⟩,⟨⟨(R u84 Z947 84),Z5778,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u98 Z2177 98),(R Z7568 u28 28),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3663,(R (R Z5333 u48 48) u112 112)⟩,⟨⟨(R u121 Z1276 121),Z5855,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),Z7783,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,(R (R Z4742 u76 76) u107 107),Z5444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5451,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1288,Z5860,Z1288,Z1288⟩,⟨Z2613,Z7793,Z2613,Z2613⟩,(R Z4747 u76 76)⟩,⟨⟨(R u65 Z421 65),(R (R Z5559 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6899 u116 116),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z4876 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5674 u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1902,(R Z7168 u116 116),Z1902,Z1902⟩,(R u128 (R u126 Z3301 126) 128),Z5045⟩,⟨⟨(R u84 (R u82 Z998 82) 84),Z5783,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2207,(R Z7592 u28 28),Z2207,Z2207⟩,Z3692,Z5353⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5479 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1373,(R Z6746 u116 116),Z1373,Z1373⟩,⟨(R Z2664 u116 116),Z7850,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4799 u76 76)⟩,⟨⟨Z472,Z5582,Z472,Z472⟩,⟨(R u98 Z1752 98),Z6942,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u121 Z2956 121),(R Z4901 u76 76)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5695,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u98 Z1963 98),Z7261,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3380,(R Z5222 u96 96)⟩,⟨⟨Z1056,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1056,Z1056⟩,⟨(R (R Z2289 u107 107) u112 112),Z7656,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3854,(R Z5382 u107 107)⟩⟩,⟨⟨⟨Z267,Z5498,Z267,Z267⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z6841 u28 28),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4822 u76 76)⟩,⟨⟨Z547,(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),Z547,Z547⟩,⟨(R (R Z1815 u67 67) u107 107),Z7005,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u57 Z3034 57),(R (R Z4959 u48 48) u112 112)⟩,⟨⟨(R u1 Z828 1),(R (R Z5725 u48 48) u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z2054 u48 48),(R Z7421 u116 116),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3441,(R Z5277 u107 107)⟩,⟨⟨(R u82 Z1114 82),(R (R Z5822 u48 48) u112 112),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7737 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4291,(R (R Z5401 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5525 u48 48) u112 112),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1560,(R Z6876 u116 116),Z1560,Z1560⟩,Z2839,(R Z4845 u76 76)⟩,⟨⟨(R u79 Z626 79),(R Z5641 u96 96),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u98 Z1846 98),(R Z7072 u28 28),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u128 Z3116 128),Z5001⟩,⟨⟨(R u84 (R u82 Z903 82) 84),(R Z5758 u107 107),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R Z2131 u107 107),Z7458,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3521,Z5310⟩,⟨⟨(R u84 Z1221 84),(R (R Z5844 u48 48) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2535 121),(R Z7763 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4655 u48 48) u112 112),(R Z5431 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5462,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z1316 82),Z5864,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2621,Z7823,Z2621,Z2621⟩,(R Z4769 u76 76)⟩,⟨⟨(R u65 Z428 65),Z5564,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),Z6908,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u128 Z2913 128),(R (R (R Z4885 u48 48) u76 76) u112 112)⟩,⟨⟨Z680,(R Z5678 u107 107),Z680,Z680⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7200 u116 116),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3323,Z5193⟩,⟨⟨(R u84 Z1004 84),Z5787,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2245,(R Z7596 u28 28),Z2245,Z2245⟩,Z3732,Z5358⟩⟩,⟨⟨⟨Z141,Z5483,Z141,Z141⟩,⟨Z1385,Z6760,Z1385,Z1385⟩,Z2671,(R (R Z4804 u76 76) u107 107)⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R Z5590 u96 96),(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨(R u98 (R Z1762 u66 66) 98),Z6968,(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,(R u121 Z2963 121),Z4931⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5699,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u7 Z1986 7),Z7291,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3386,(R (R (R Z5240 u48 48) u96 96) u112 112)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5806 u107 107),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7683 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R (R (R Z4023 u48 48) u76 76) u112 112),(R Z5387 u107 107)⟩⟩,⟨⟨⟨Z293,Z5506,Z293,Z293⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6845 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2758,(R (R Z4828 u76 76) u96 96)⟩,⟨⟨Z553,(R (R Z5623 u96 96) u107 107),Z553,Z553⟩,⟨Z1823,Z7021,Z1823,Z1823⟩,(R u121 Z3055 121),Z4964⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5734 u48 48) u112 112),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z7440,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z3447,Z5286⟩,⟨⟨(R u7 Z1137 7),Z5826,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2413,(R Z7749 u28 28),Z2413,Z2413⟩,(R (R Z4341 u48 48) u112 112),Z5410⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5540,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u79 Z1591 79),Z6885,(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2852,(R Z4857 u76 76)⟩,⟨⟨Z632,(R Z5648 u96 96),Z632,Z632⟩,⟨Z1853,(R Z7097 u28 28),Z1853,Z1853⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),Z5018⟩,⟨⟨Z935,(R (R Z5769 u48 48) u112 112),Z935,Z935⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7472 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3613,(R Z5318 u107 107)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5848 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2544 121),(R Z7767 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R Z4667 u48 48) u112 112),(R Z5435 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5468,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1341,Z5869,Z1341,Z1341⟩,⟨Z2652,(R Z7828 u116 116),Z2652,Z2652⟩,(R Z4782 u76 76)⟩,⟨⟨Z440,(R (R Z5570 u48 48) u112 112),Z440,Z440⟩,⟨(R u98 Z1739 98),(R Z6922 u28 28),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u57 Z2939 57),(R Z4890 u76 76)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5685,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1924,Z7243,Z1924,Z1924⟩,Z3353,(R (R Z5201 u48 48) u112 112)⟩,⟨⟨(R u84 Z1013 84),(R Z5791 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2252,(R Z7603 u116 116),Z2252,Z2252⟩,Z3757,(R (R Z5366 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5489 u48 48) u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1390,Z6784,Z1390,Z1390⟩,Z2678,(R Z4809 u76 76)⟩,⟨⟨Z493,(R (R (R Z5601 u48 48) u96 96) u112 112),Z493,Z493⟩,⟨Z1773,Z6981,Z1773,Z1773⟩,(R u57 Z3020 57),Z4947⟩,⟨⟨Z770,Z5703,Z770,Z770⟩,⟨(R u7 Z1993 7),(R Z7322 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3413,Z5250⟩,⟨⟨Z1076,(R Z5814 u107 107),Z1076,Z1076⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7696 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R (R Z4225 u48 48) u112 112),Z5391⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5512 u96 96) u107 107),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1490,Z6851,Z1490,Z1490⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4835 u76 76) u96 96)⟩,⟨⟨Z561,(R Z5630 u96 96),Z561,Z561⟩,⟨Z1827,Z7035,Z1827,Z1827⟩,Z3071,Z4977⟩,⟨⟨(R u65 Z854 65),Z5738,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2086 57),(R Z7444 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3472,(R (R Z5294 u48 48) u112 112)⟩,⟨⟨(R u7 Z1146 7),Z5832,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u79 Z2443 79),(R Z7753 u28 28),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z4411,Z5419⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5548,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6890,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R (R Z2875 u87 87) u103 103),(R Z4863 u76 76)⟩,⟨⟨(R u79 Z641 79),(R Z5654 u107 107),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1862,(R Z7128 u28 28),Z1862,Z1862⟩,(R (R Z3237 u61 61) u191 191),(R Z5027 u107 107)⟩,⟨⟨(R Z942 u20 20),(R (R Z5773 u48 48) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u98 Z2164 98),(R Z7486 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3647,Z5326⟩,⟨⟨(R u121 Z1270 121),(R (R Z5852 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2551 121),Z7779,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4738 u76 76) u96 96),(R Z5439 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z5474 u48 48) u107 107) u112 112),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6731,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2660 u116 116),(R Z7844 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R (R Z4792 u48 48) u76 76) u112 112)⟩,⟨⟨Z456,Z5576,Z456,Z456⟩,⟨(R u98 Z1744 98),Z6929,(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R u57 Z2946 57),(R Z4895 u76 76)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5690 u48 48) u112 112),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R Z7254 u28 28),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,Z3373,Z5214⟩,⟨⟨Z1044,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1044,Z1044⟩,⟨Z2262,(R Z7628 u116 116),Z2262,Z2262⟩,Z3821,Z5377⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5493 u48 48) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1422 84),(R Z6791 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2690 u20 20),(R (R Z4813 u76 76) u96 96)⟩,⟨⟨(R Z518 u15 15),(R Z5612 u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1791,(R Z6998 u28 28),Z1791,Z1791⟩,(R u57 Z3030 57),Z4952⟩,⟨⟨(R (R Z783 u15 15) u48 48),Z5707,(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z2030,(R Z7359 u28 28),Z2030,Z2030⟩,Z3425,(R (R Z5270 u48 48) u112 112)⟩,⟨⟨(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),(R (R Z5818 u48 48) u112 112),(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z2332,Z7729,Z2332,Z2332⟩,Z4253,(R (R Z5397 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z307 7),(R Z5519 u96 96),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6866,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2826,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z609,(R (R (R Z5635 u48 48) u96 96) u112 112),Z609,Z609⟩,⟨Z1837,(R Z7051 u116 116),Z1837,Z1837⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z4989 u96 96)⟩,⟨⟨(R u84 (R u82 Z894 82) 84),Z5745,(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨(R u121 Z2117 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3503,Z5300⟩,⟨⟨Z1191,(R (R Z5840 u48 48) u112 112),Z1191,Z1191⟩,⟨(R u57 Z2512 57),(R Z7759 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4527 u48 48) u112 112),Z5425⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6895,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2884,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z653,(R (R Z5665 u48 48) u112 112),Z653,Z653⟩,⟨Z1879,(R Z7133 u28 28),Z1879,Z1879⟩,Z3257,(R (R Z5038 u48 48) u112 112)⟩,⟨⟨(R u84 Z952 84),Z5779,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7578 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3668,Z5339⟩,⟨⟨(R u121 Z1277 121),Z5856,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),Z7787,(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178)⟩,(R Z4743 u76 76),(R Z5445 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22802 ok22802)
