import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s24983 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918834384642457654) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1130525561388253192) (lf 1417261) (lf 1417261)) (node (lf 972894631594852500) (lf 8191327223218675843084) (lf 972894631594852500) (lf 972894631594852500)) (lf 3539277)) (node (node (lf 253969) (lf 1035940071326974010) (lf 253969) (lf 253969)) (node (lf 9076626847213796245654) (lf 137999044902938) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 129757741613220) (lf 828759099197227040) (lf 129757741613220) (lf 129757741613220)) (lf 12080627723)) (node (node (lf 14563942537) (lf 109959619231816) (lf 14563942537) (lf 14563942537)) (node (lf 15235326147) (lf 14497022040) (lf 15235326147) (lf 15235326147)) (node (lf 2023603) (lf 999907981276201030) (lf 2023603) (lf 2023603)) (lf 16643866631)) (node (node (lf 1335331) (lf 136354475016282) (lf 1335331) (lf 1335331)) (node (lf 936859236700815496) (lf 999900281473581064) (lf 936859236700815496) (lf 936859236700815496)) (lf 3260687) (lf 1008906384169500726))) (node (node (node (lf 1089541) (lf 1026926280371077174) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 108861046964236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136904298930377) (lf 7231916391796985692180) (lf 136904298930377) (lf 136904298930377)) (lf 3440993)) (node (node (lf 1543675923) (lf 8456454202) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 1130500274499485732) (lf 16711622837) (lf 16711622837)) (node (lf 197919610052680) (lf 936849888703545382) (lf 197919610052680) (lf 197919610052680)) (lf 116561117970443)) (node (node (lf 10470252690) (lf 1008918473160212556) (lf 10470252690) (lf 10470252690)) (node (lf 117111478853765) (lf 1130534361105285182) (lf 117111478853765) (lf 117111478853765)) (node (lf 140754200232120) (lf 7305793463174249873470) (lf 140754200232120) (lf 140754200232120)) (lf 954875281658183708)) (node (node (lf 12148056227) (lf 136354475262048) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 7969885227341442498568) (lf 44535388921869) (lf 44535388921869)) (lf 3391773) (lf 1035937877538422856))) (node (node (node (lf 11074117765) (lf 1035927976699183158) (lf 11074117765) (lf 11074117765)) (node (lf 11216124826914795126800) (lf 1130512368053829652) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1826911) (lf 7453250300183650320406) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 99516339626131) (lf 116561118478400) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992669) (lf 1130522264866586662) (lf 12684992669) (lf 12684992669)) (node (lf 69826572574823) (lf 101166479114282) (lf 69826572574823) (lf 69826572574823)) (lf 1080976068271767563)) (node (node (lf 103914386186381) (lf 131956697890928) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736542807803314182) (lf 1130534362313244752) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17249018097) (lf 999903577860980798) (lf 17249018097) (lf 17249018097)) (lf 1008905284121002028)) (node (node (lf 12282290339) (lf 136355548889194) (lf 12282290339) (lf 12282290339)) (node (lf 1712331) (lf 828747003226963980) (lf 1712331) (lf 1712331)) (lf 3506477) (lf 12080332886))) (node (node (node (lf 221195) (lf 918839882200645690) (lf 221195) (lf 221195)) (node (lf 103915996881045) (lf 137998776467478) (lf 103915996881045) (lf 103915996881045)) (node (lf 1585320401457315872) (lf 828750302701420570) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 94563771711499)) (node (node (lf 12282159251) (lf 136352327614528) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028256) (lf 1130534359763107882) (lf 175926223028256) (lf 175926223028256)) (node (lf 1657386792661942320) (lf 8781623053369664536624) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 131948912263179)) (node (node (lf 4228112411) (lf 8456454230) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 828743704423596040) (lf 57729259986953) (lf 57729259986953)) (node (lf 3350935) (lf 972886378143219782) (lf 3350935) (lf 3350935)) (lf 125358554054700)) (node (node (lf 101166211170440) (lf 16846274670) (lf 101166211170440) (lf 101166211170440)) (node (lf 12396644407632368042000) (lf 7969759128750899150860) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3440961) (lf 136354475704416)))) (node (node (node (node (lf 548871) (lf 1008906378532044854) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 1130484879725854732) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 828747003763834900) (lf 52232775720983) (lf 52232775720983)) (lf 3408215)) (node (node (lf 9961448981879765155846) (lf 16644735034) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 12416639157) (lf 1130496975696117792) (lf 12416639157) (lf 12416639157)) (node (lf 57731273252903) (lf 972878685319921696) (lf 57731273252903) (lf 57731273252903)) (lf 100064014286859)) (node (node (lf 972878684649324680) (lf 136354744303688) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15235375299) (lf 138004682702958) (lf 15235375299) (lf 15235375299)) (node (lf 1859795) (lf 972888582535184458) (lf 1859795) (lf 1859795)) (lf 8486276978811053899804)) (node (node (lf 11208532131) (lf 126450951569498) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 7305766411889671651336) (lf 1663051) (lf 1663051)) (lf 3211543) (lf 12080463930))) (node (node (node (lf 4630585349) (lf 954873084379725878) (lf 4630585349) (lf 4630585349)) (node (lf 7449485359) (lf 1130517865075179532) (lf 7449485359) (lf 7449485359)) (node (lf 52232909840411) (lf 999900282278887444) (lf 52232909840411) (lf 52232909840411)) (lf 3359083)) (node (node (lf 10403094675) (lf 16644866106) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 1130514568150859812) (lf 16711688377) (lf 16711688377)) (node (lf 199018785882154) (lf 1071957877524906022) (lf 199018785882154) (lf 199018785882154)) (lf 1035933474257109003)) (node (node (lf 1269906) (lf 136354744336460) (lf 1269906) (lf 1269906)) (node (lf 125907840311429) (lf 1130514570432561222) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056381) (lf 7674737351848366751806) (lf 2056381) (lf 2056381)) (lf 1035913683048022044)) (node (node (lf 15369347237) (lf 126459139047526) (lf 15369347237) (lf 15369347237)) (node (lf 1495237412451287052) (lf 909801898499457032) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3244321) (lf 1008918478797406284))) (node (node (node (lf 13221798021) (lf 1008906380545622070) (lf 13221798021) (lf 13221798021)) (node (lf 12953460909) (lf 1130488178931875862) (lf 12953460909) (lf 12953460909)) (node (lf 69825498701855) (lf 999900282413105174) (lf 69825498701855) (lf 69825498701855)) (lf 3416479)) (node (node (lf 14295474325) (lf 105560230543424) (lf 14295474325) (lf 14295474325)) (node (lf 69823350956087) (lf 1130500274902138922) (lf 69823350956087) (lf 69823350956087)) (node (lf 13503521126143666995246) (lf 7969849217236121141290) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 131955623329803)) (node (node (lf 121506840682637) (lf 126458065305702) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503777987) (lf 1130534363252768862) (lf 15503777987) (lf 15503777987)) (node (lf 17248952513) (lf 7969885260326791331908) (lf 17248952513) (lf 17248952513)) (lf 819749697295401004)) (node (node (lf 11879637157) (lf 16845471756) (lf 11879637157) (lf 11879637157)) (node (lf 1663175) (lf 7453178237092054122508) (lf 1663175) (lf 1663175)) (lf 3244337) (lf 131953475846230))) (node (node (node (lf 42334217805837) (lf 1008911876090232890) (lf 42334217805837) (lf 42334217805837)) (node (lf 846776247694688404) (lf 1130494776270176282) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9445746397715736690848) (lf 882806692369694746) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 109963242962955)) (node (node (lf 12416376981) (lf 1026932878648901704) (lf 12416376981) (lf 12416376981)) (node (lf 106115288670369) (lf 1130514568956166192) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507191877809) (lf 936853188446388286) (lf 132507191877809) (lf 132507191877809)) (lf 123152416636939)) (node (node (lf 6375858207) (lf 1080987063388209238) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745221) (lf 7674539163777948139528) (lf 57730333745221) (lf 57730333745221)) (node (lf 3227913) (lf 8191291228506517274698) (lf 3227913) (lf 3227913)) (lf 94566456442924)) (node (node (lf 32438747504683) (lf 1130488177992351752) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432137) (lf 855785093665898508) (lf 14027432137) (lf 14027432137)) (lf 3162439) (lf 16644866228)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136351656132662) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 87970325725196) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 6272613642368306118676) (lf 1777753) (lf 1777753)) (lf 3391835)) (node (node (lf 5435957261) (lf 7114244154) (lf 5435957261) (lf 5435957261)) (node (lf 12953526455) (lf 1130512368859136032) (lf 12953526455) (lf 12953526455)) (node (lf 135805189808295) (lf 936849888569327652) (lf 135805189808295) (lf 135805189808295)) (lf 5771837451)) (node (node (lf 50029725442067) (lf 1080973869248757832) (lf 50029725442067) (lf 50029725442067)) (node (lf 117111478853827) (lf 111063425695806) (lf 117111478853827) (lf 117111478853827)) (node (lf 16712130791) (lf 999913478834339920) (lf 16712130791) (lf 16712130791)) (lf 7084369465202851627036)) (node (node (lf 11476983971) (lf 16643866714) (lf 11476983971) (lf 11476983971)) (node (lf 12175256454401242972170) (lf 8781505937789120135176) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 3326231) (lf 125357211942976))) (node (node (node (lf 2483200005) (lf 8486421108292781178934) (lf 2483200005) (lf 2483200005)) (node (lf 4228243495) (lf 1130488178797658132) (lf 4228243495) (lf 4228243495)) (node (lf 190221619118106) (lf 882786897804951572) (lf 190221619118106) (lf 190221619118106)) (lf 3539307)) (node (node (lf 12013723795) (lf 126452293746746) (lf 12013723795) (lf 12013723795)) (node (lf 172627486793754) (lf 1130496976098770982) (lf 172627486793754) (lf 172627486793754)) (node (lf 16175177901) (lf 7969885243834116915238) (lf 16175177901) (lf 16175177901)) (lf 105561572507659)) (node (node (lf 15944730714125) (lf 136353133084748) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 1130534361642156102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941725) (lf 8781541996272953114686) (lf 1941725) (lf 1941725)) (lf 125354795581468)) (node (node (lf 125905692565637) (lf 136355549839472) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 972852293282758664) (lf 114912724033677) (lf 114912724033677)) (lf 3227943) (lf 14228553818))) (node (node (node (lf 581639) (lf 1035927976967716918) (lf 581639) (lf 581639)) (node (lf 131954281685164) (lf 1130496975025029142) (lf 131954281685164) (lf 131954281685164)) (node (lf 12913288357932669026334) (lf 7969849206241004863510) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3441023)) (node (node (lf 99516339626117) (lf 125357211336768) (lf 99516339626117) (lf 99516339626117)) (node (lf 96114251522628260181950494) (lf 1130511270018580522) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16175194343) (lf 891813893100847152) (lf 16175194343) (lf 16175194343)) (lf 126450683002891)) (node (node (lf 8117414157133615939724) (lf 136355549708400) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166964805) (lf 5682227753418909384712) (lf 48933166964805) (lf 48933166964805)) (node (lf 3187075) (lf 7969930296323065118788) (lf 3187075) (lf 3187075)) (lf 1035922479140782124)) (node (node (lf 11879637129) (lf 16845717546) (lf 11879637129) (lf 11879637129)) (node (lf 1958087) (lf 8781343810401557757964) (lf 1958087) (lf 1958087)) (lf 3359035) (lf 126455917625434))) (node (node (node (lf 81000834017453136398098442) (lf 1080969471201902650) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 170428463505446) (lf 138001058578458) (lf 170428463505446) (lf 170428463505446)) (node (lf 15369789603) (lf 8191210137324945391642) (lf 15369789603) (lf 15369789603)) (lf 12080332811)) (node (node (lf 12416376969) (lf 136353670561864) (lf 12416376969) (lf 12416376969)) (node (lf 9445602263833815416992) (lf 138000521297968) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153054011731837104) (lf 891820490707484740) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 15301689355)) (node (node (lf 10625756950164884652048) (lf 15301853270) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933703852041) (lf 6493992579054663139336) (lf 48933703852041) (lf 48933703852041)) (node (lf 3195149) (lf 972891875701358672) (lf 3195149) (lf 3195149)) (lf 8855473077860397006892)) (node (node (lf 58827831861283) (lf 1130496974085505032) (lf 58827831861283) (lf 58827831861283)) (node (lf 132506252353741) (lf 999900281742016524) (lf 132506252353741) (lf 132506252353741)) (lf 3293511) (lf 136354878357606)))) (node (node (node (node (lf 1335443) (lf 954868686333149238) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 1130496974353940492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101272277) (lf 7231844334202947633172) (lf 15101272277) (lf 15101272277)) (lf 3539291)) (node (node (lf 3288604689) (lf 126450683035706) (lf 3288604689) (lf 3288604689)) (node (lf 16711622839) (lf 137999447556128) (lf 16711622839) (lf 16711622839)) (node (lf 1108012517094375590) (lf 8191327236412815376420) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 7114014731)) (node (node (lf 85231410240267290920763402) (lf 125358554316876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182403) (lf 122058542137406) (lf 125908377182403) (lf 125908377182403)) (node (lf 140754200477912) (lf 118759604682840) (lf 140754200477912) (lf 140754200477912)) (lf 85770363158556)) (node (node (lf 8338730055520019054755) (lf 136354744500320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 7969876220142187741192) (lf 13758980291) (lf 13758980291)) (lf 3277083) (lf 116561655791688))) (node (node (node (lf 10000343173) (lf 100061598629942) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446959) (lf 1130496974890811412) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101304989) (lf 8191048005539336503318) (lf 15101304989) (lf 15101304989)) (lf 3309935)) (node (node (lf 7748434236364146507923) (lf 16644030522) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 1130507971215212582) (lf 12953559213) (lf 12953559213)) (node (lf 1080994217999302828) (lf 909828291207708714) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 112156226453515)) (node (node (lf 88521223397525) (lf 125359359688800) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 1130534361910591562) (lf 1630279) (lf 1630279)) (node (lf 69826438225983) (lf 8191291221909447508030) (lf 69826438225983) (lf 69826438225983)) (lf 85770363551772)) (node (node (lf 10846928735012479320070) (lf 136354877751398) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707800064226900869260) (lf 6272568601973985820684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3195179) (lf 14228553834))) (node (node (node (lf 9740205138888510980100) (lf 100064014712886) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388643) (lf 1130512368188047382) (lf 12282388643) (lf 12282388643)) (node (lf 53332690018385) (lf 8781541974282720559126) (lf 53332690018385) (lf 53332690018385)) (lf 98966515712011)) (node (node (lf 1237015) (lf 1035933474525855808) (lf 1237015) (lf 1237015)) (node (lf 1564854) (lf 1130522265135022122) (lf 1564854) (lf 1564854)) (node (lf 62129856913457) (lf 101166881767472) (lf 62129856913457) (lf 62129856913457)) (lf 123151745499147)) (node (node (lf 2214846487) (lf 15301558358) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874311) (lf 6493884492663606050824) (lf 57729796874311) (lf 57729796874311)) (node (lf 3252619) (lf 999906876395864132) (lf 3252619) (lf 3252619)) (lf 864785694911365164)) (node (node (lf 12416491657) (lf 16845946950) (lf 12416491657) (lf 12416491657)) (node (lf 53331750395977) (lf 828755799320117260) (lf 53331750395977) (lf 53331750395977)) (lf 3522875) (lf 125359359426656))) (node (node (node (lf 112161729912964) (lf 109957203165242) (lf 112161729912964) (lf 112161729912964)) (node (lf 105015642742935) (lf 1130514567479771162) (lf 105015642742935) (lf 105015642742935)) (node (lf 129757741859012) (lf 7969930273233320935450) (lf 129757741859012) (lf 129757741859012)) (lf 126455917625355)) (node (node (lf 14563942549) (lf 109959619199048) (lf 14563942549) (lf 14563942549)) (node (lf 5033746499) (lf 13289062470) (lf 5033746499) (lf 5033746499)) (node (lf 1153054011597390000) (lf 999906881764573252) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1080990361923141643)) (node (node (lf 15100813469) (lf 16644030550) (lf 15100813469) (lf 15100813469)) (node (lf 110514274869385) (lf 891813890416492552) (lf 110514274869385) (lf 110514274869385)) (node (lf 3326221) (lf 999917871512141912) (lf 3326221) (lf 3326221)) (lf 136350985437228)) (node (node (lf 90068884532267569981440010) (lf 1130507969201946632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307530437) (lf 7674701295563557027852) (lf 119311307530437) (lf 119311307530437)) (lf 3342667) (lf 136355549446256))))) (node (node (node (node (node (lf 286725) (lf 116560446832694) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 137997836943368) (lf 26941055131685) (lf 26941055131685)) (node (lf 990909030104334484) (lf 972854492306014220) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178833)) (node (node (lf 385035) (lf 112157300195386) (lf 385035) (lf 385035)) (node (lf 9076653869361651826838) (lf 1130534358689366042) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892455) (lf 7305703374689027883040) (lf 1892455) (lf 1892455)) (lf 100059450884107)) (node (node (lf 14564139169) (lf 1008916276150272072) (lf 14564139169) (lf 14564139169)) (node (lf 14161600707) (lf 14899675230) (lf 14161600707) (lf 14161600707)) (node (lf 2056419) (lf 108864000032838) (lf 2056419) (lf 2056419)) (lf 16643866635)) (node (node (lf 2617548835) (lf 123153758814298) (lf 2617548835) (lf 2617548835)) (node (lf 972888033719779464) (lf 101164197412872) (lf 972888033719779464) (lf 972888033719779464)) (lf 3293455) (lf 125356540854326))) (node (node (node (lf 872488965) (lf 8486367065097252634678) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 1130512367516958732) (lf 3288719403) (lf 3288719403)) (node (lf 16711950553) (lf 855785094202769428) (lf 16711950553) (lf 16711950553)) (lf 3490145)) (node (node (lf 1812111379) (lf 123152416636986) (lf 1812111379) (lf 1812111379)) (node (lf 16711622837) (lf 138001058660388) (lf 16711622837) (lf 16711622837)) (node (lf 61030076604459) (lf 972878685722574886) (lf 61030076604459) (lf 61030076604459)) (lf 105558888153099)) (node (node (lf 10470252690) (lf 136353132789836) (lf 10470252690) (lf 10470252690)) (node (lf 125907571875973) (lf 1130512371275055172) (lf 125907571875973) (lf 125907571875973)) (node (lf 2105595) (lf 7674728344649111994430) (lf 2105595) (lf 2105595)) (lf 918820093004709916)) (node (node (lf 15369281699) (lf 126459138883686) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 8191246156226359771144) (lf 42336231399437) (lf 42336231399437)) (lf 3490077) (lf 109963243241544))) (node (node (node (lf 13221601413) (lf 136351656394806) (lf 13221601413) (lf 13221601413)) (node (lf 91882494649641645491191824) (lf 1130514567077117972) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332690034775) (lf 891813891356016662) (lf 53332690034775) (lf 53332690034775)) (lf 3449251)) (node (node (lf 117108525670547) (lf 105561572687936) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 1130525563401519142) (lf 1564735) (lf 1564735)) (node (lf 69826438324327) (lf 7305766430581369323562) (lf 69826438324327) (lf 69826438324327)) (lf 112158642372619)) (node (node (lf 121506572230797) (lf 16644866260) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504451858438) (lf 1130525566756962392) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 17249018081) (lf 8781650082664010203198) (lf 17249018081) (lf 17249018081)) (lf 136351522848812)) (node (node (lf 15503515811) (lf 16644030570) (lf 15503515811) (lf 15503515811)) (node (lf 1712327) (lf 7010456379322219577356) (lf 1712327) (lf 1712327)) (lf 3522861) (lf 123157382692950))) (node (node (node (lf 352267) (lf 116561117970490) (lf 352267) (lf 352267)) (node (lf 846777897163571364) (lf 1130534358420930582) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9445746397716005191888) (lf 7231844337501482516506) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 1008900880973791243)) (node (node (lf 12215050386) (lf 105561572851776) (lf 12215050386) (lf 12215050386)) (node (lf 106115691389105) (lf 138001058758704) (lf 106115691389105) (lf 106115691389105)) (node (lf 132507192107185) (lf 882809992917844030) (lf 132507192107185) (lf 132507192107185)) (lf 8456454155)) (node (node (lf 6375596059) (lf 125359358738518) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 828744803935240200) (lf 48933703852101) (lf 48933703852101)) (node (lf 3482023) (lf 8781623065464292442182) (lf 3482023) (lf 3482023)) (lf 136353670332460)) (node (node (lf 101166882275464) (lf 1130480481410842632) (lf 101166882275464) (lf 101166882275464)) (node (lf 12396716465226405969936) (lf 8191120057635816423436) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3522881) (lf 123157382938720)))) (node (node (node (node (lf 286739) (lf 125356539854902) (lf 286739) (lf 286739)) (node (lf 1351106279510458380) (lf 1130485979237498892) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48934106488855) (lf 7231817312605183361044) (lf 48934106488855) (lf 48934106488855)) (lf 3424599)) (node (node (lf 1140957193) (lf 14228111418) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 1130500274231050272) (lf 12416639157) (lf 12416639157)) (node (lf 61029808136231) (lf 101165808025632) (lf 61029808136231) (lf 61029808136231)) (lf 105557411708939)) (node (node (lf 972878685320429704) (lf 1035937872572366920) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 8338874188302428700867) (lf 107764890763326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859763) (lf 999910180299456586) (lf 1859763) (lf 1859763)) (lf 98966516351004)) (node (node (lf 11476967587) (lf 1080990361923141722) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 7674701293364533772296) (lf 50032947060803) (lf 50032947060803)) (lf 3227927) (lf 16644472890))) (node (node (node (lf 1409392645) (lf 900819989488533558) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 122055186694156) (lf 3154468903) (lf 3154468903)) (node (lf 190221820584010) (lf 1071957876316946452) (lf 190221820584010) (lf 190221820584010)) (lf 3391851)) (node (node (lf 12013707411) (lf 15301853242) (lf 12013707411) (lf 12013707411)) (node (lf 2039993) (lf 1130517866685792292) (lf 2039993) (lf 2039993)) (node (lf 1630363545428901930) (lf 7305766428382346068006) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 105560230330375)) (node (node (lf 1286173) (lf 1035940072937799756) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 1130517868967493702) (lf 125908377182341) (lf 125908377182341)) (node (lf 2105581) (lf 7969885257028256448574) (lf 2105581) (lf 2105581)) (lf 1035953269090598940)) (node (node (lf 12148056197) (lf 131956697071722) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082885) (lf 7969930263337716285448) (lf 114912724082885) (lf 114912724082885)) (lf 3309861) (lf 1080976072835465292))) (node (node (node (lf 73735) (lf 1035953270835429430) (lf 73735) (lf 73735)) (node (lf 16174686381) (lf 1130491477466808342) (lf 16174686381) (lf 16174686381)) (node (lf 69825364451415) (lf 101165136936982) (lf 69825364451415) (lf 69825364451415)) (lf 3359103)) (node (node (lf 12147925125) (lf 105561572720704) (lf 12147925125) (lf 12147925125)) (node (lf 69823216705591) (lf 138001058709546) (lf 69823216705591) (lf 69823216705591)) (node (lf 13503584177088541573166) (lf 8191210146121038413866) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 16644734987)) (node (node (lf 6936696433977169445004) (lf 131955623329898) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 126457260597442) (lf 15972810856) (lf 126457260597442) (lf 126457260597442)) (node (lf 17248821441) (lf 891820485338775620) (lf 17248821441) (lf 17248821441)) (lf 819749698637578284)) (node (node (lf 12416508069) (lf 16845586458) (lf 12416508069) (lf 12416508069)) (node (lf 1827019) (lf 7674539165976971395084) (lf 1827019) (lf 1827019)) (lf 3309873) (lf 16644472918))) (node (node (node (lf 80999653353768227677749252) (lf 125357210992698) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846777897163456660) (lf 93468823470106) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9445746396616225063072) (lf 936849887898239002) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 112162266251275)) (node (node (lf 14563860629) (lf 1117004871196311624) (lf 14563860629) (lf 14563860629)) (node (lf 9445602264933595545776) (lf 1130517867491098672) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507057660081) (lf 972881985465417790) (lf 132507057660081) (lf 132507057660081)) (lf 1080987063388209163)) (node (node (lf 1318945) (lf 136354475016278) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 693629116385280008) (lf 48933166948361) (lf 48933166948361)) (node (lf 3293449) (lf 936859780147445834) (lf 3293449) (lf 3293449)) (lf 125355869159468)) (node (node (lf 58827026571307) (lf 1130491476527284232) (lf 58827026571307) (lf 58827026571307)) (node (lf 16174948557) (lf 882806691430170636) (lf 16174948557) (lf 16174948557)) (lf 3211591) (lf 15302295678)))) (node (node (node (node (lf 1204357) (lf 100064014319670) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 1130491476795719692) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348809) (lf 6493974571253223391252) (lf 53332287348809) (lf 53332287348809)) (lf 3440987)) (node (node (lf 2214731785) (lf 8456421434) (lf 2214731785) (lf 2214731785)) (node (lf 136902151184567) (lf 1130514567882424352) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108016365720846534) (lf 101166076461092) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 6040272907)) (node (node (lf 50031738724379) (lf 136352864485448) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571876035) (lf 1130514569895690302) (lf 125907571876035) (lf 125907571876035)) (node (lf 16712130743) (lf 114361558171728) (lf 16712130743) (lf 16712130743)) (lf 819740902544556060)) (node (node (lf 12013854883) (lf 8456585306) (lf 12013854883) (lf 12013854883)) (node (lf 12175328511995280900106) (lf 7305793433487435923464) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 3162395) (lf 105565196730432))) (node (node (node (lf 4630683653) (lf 918834386655871030) (lf 4630683653) (lf 4630683653)) (node (lf 7449468967) (lf 1130491477332590612) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224209946) (lf 972858890352525332) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162479)) (node (node (lf 14161207443) (lf 131948912394298) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814563866) (lf 1130500274633703462) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15906676941) (lf 8191246172719034187814) (lf 15906676941) (lf 15906676941)) (lf 1035937872303685643)) (node (node (lf 18143888187405) (lf 14227947606) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670170696942895236) (lf 1130517869235929162) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941693) (lf 7674755366246876266558) (lf 1941693) (lf 1941693)) (lf 1035913683316555804)) (node (node (lf 8412526040113556504708) (lf 131956697186416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 999873891047030792) (lf 130305886822541) (lf 130305886822541)) (lf 3260711) (lf 123159530864736))) (node (node (node (lf 1122313) (lf 8855473083357955145782) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 1130500273559961622) (lf 12282405043) (lf 12282405043)) (node (lf 12913288357382577635358) (lf 8191210135125922136086) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3473791)) (node (node (lf 117108525670533) (lf 1080989267780304960) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886466742) (lf 1130512369530224682) (lf 12886466742) (lf 12886466742)) (node (lf 16108085478) (lf 936849889374634032) (lf 16108085478) (lf 16108085478)) (lf 7114244107)) (node (node (lf 8117414155484147122316) (lf 131955623444592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 5903588682303826657288) (lf 57729259987013) (lf 57729259987013)) (node (lf 3195139) (lf 8191291225207982391364) (lf 3195139) (lf 3195139)) (lf 94565114003500)) (node (node (lf 12416508041) (lf 16845766704) (lf 12416508041) (lf 12416508041)) (node (lf 1958111) (lf 828750301761896460) (lf 1958111) (lf 1958111)) (lf 3391803) (lf 131953475846234))) (node (node (node (lf 112711552966797) (lf 136352327270458) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091751) (lf 1130507970409906202) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007363) (lf 855768598575562778) (lf 15504007363) (lf 15504007363)) (lf 123157382692871)) (node (node (lf 14563860617) (lf 109957203279944) (lf 14563860617) (lf 14563860617)) (node (lf 1597507) (lf 1130534360165761072) (lf 1597507) (lf 1597507)) (node (lf 1085498367919390896) (lf 909834889216999492) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 131956697071627)) (node (node (lf 87046201075363972919820304) (lf 126452293746774) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874249) (lf 6494019600652427411464) (lf 57729796874249) (lf 57729796874249)) (node (lf 3244301) (lf 8781623070961850581072) (lf 3244301) (lf 3244301)) (lf 1117019162968637484)) (node (node (lf 90067113590792198824411146) (lf 1130500272620437512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080987069898653896) (lf 101164465848332) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3342663) (lf 131953475846250)))) (node (node (node (node (lf 1597587) (lf 864791189785149494) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 1130500272888872972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 136903762026697) (lf 7305631310497920057364) (lf 136903762026697) (lf 136903762026697)) (lf 3277151)) (node (node (lf 5436088337) (lf 7114276922) (lf 5436088337) (lf 5436088337)) (node (lf 12953526453) (lf 1130534359092019232) (lf 12953526453) (lf 12953526453)) (node (lf 1108016365720617126) (lf 7453250308979743342630) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 131948912001035)) (node (node (lf 85232590831888008332066826) (lf 136353670594636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747322053) (lf 1130525565012131902) (lf 117111747322053) (lf 117111747322053)) (node (lf 140754200477880) (lf 122058139566174) (lf 140754200477880) (lf 140754200477880)) (lf 864776896402423836)) (node (node (lf 1351717) (lf 125359358984288) (lf 1351717) (lf 1351717)) (node (lf 13691871426) (lf 8191237149027105013768) (lf 13691871426) (lf 13691871426)) (lf 3293467) (lf 109963243077704))) (node (node (node (lf 11074084997) (lf 1008906378532274230) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446957) (lf 1130500273425743892) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832804045) (lf 828750302432985110) (lf 14832804045) (lf 14832804045)) (lf 3375473)) (node (node (lf 1220629) (lf 900825484630753344) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 1130512369261789222) (lf 12953559197) (lf 12953559197)) (node (lf 1957999) (lf 936849888971980842) (lf 1957999) (lf 1957999)) (lf 1008918473160097803)) (node (node (lf 88521223397517) (lf 123159530258528) (lf 88521223397517) (lf 88521223397517)) (node (lf 47833655337027) (lf 122059750096976) (lf 47833655337027) (lf 47833655337027)) (node (lf 210015244632158) (lf 936853183077679166) (lf 210015244632158) (lf 210015244632158)) (lf 1080949680932519964)) (node (node (lf 10847144907794593103878) (lf 1117024664419172454) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132620) (lf 828744804203675660) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3244331) (lf 131955623886960))) (node (node (node (lf 1122437) (lf 1080963974583681078) (lf 1122437) (lf 1122437)) (node (lf 12282388627) (lf 1130514567211335702) (lf 12282388627) (lf 12282388627)) (node (lf 53332690018337) (lf 7969930271034297679894) (lf 53332690018337) (lf 53332690018337)) (lf 1035913683047514123)) (node (node (lf 10256632915856606773254) (lf 8855473088855513284672) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 1130525563669954602) (lf 1581121) (lf 1581121)) (node (lf 62129856716849) (lf 1071957878195994672) (lf 62129856716849) (lf 62129856716849)) (lf 126450683035659)) (node (node (lf 4228128799) (lf 126450683035734) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 828739306377019400) (lf 44535120453641) (lf 44535120453641)) (node (lf 3285391) (lf 7969930297422576746566) (lf 3285391) (lf 3285391)) (lf 1026932876769853484)) (node (node (lf 12416589961) (lf 16845979722) (lf 12416589961) (lf 12416589961)) (node (lf 62127843418185) (lf 7010528436916257636364) (lf 62127843418185) (lf 62127843418185)) (lf 3277119) (lf 1035951071677956192))) (node (node (node (lf 112161730035853) (lf 136352864206906) (lf 112161730035853) (lf 112161730035853)) (node (lf 7010591510958326464662) (lf 1130517866014703642) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 129757741858980) (lf 936833391868379162) (lf 129757741858980) (lf 129757741858980)) (lf 12080463883)) (node (node (lf 14563844233) (lf 1008916274136957000) (lf 14563844233) (lf 14563844233)) (node (lf 13356277955) (lf 138001998348358) (lf 13356277955) (lf 13356277955)) (node (lf 2056439) (lf 107764488405060) (lf 2056439) (lf 2056439)) (lf 136354877718539)) (node (node (lf 123708011454621) (lf 125359358738522) (lf 123708011454621) (lf 123708011454621)) (node (lf 119311039013061) (lf 909828288926007304) (lf 119311039013061) (lf 119311039013061)) (node (lf 3162383) (lf 1071975465952804952) (lf 3162383) (lf 3162383)) (lf 94566456573996)) (node (node (lf 1409195) (lf 1130512367248523272) (lf 1409195) (lf 1409195)) (node (lf 119311307415701) (lf 8191210129628363997196) (lf 119311307415701) (lf 119311307415701)) (lf 3375437) (lf 16644472958))))) (node (node (node (node (node (lf 548869) (lf 100061329965110) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 1130534357481406472) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573102740) (lf 8781623033578455236620) (lf 990910679573102740) (lf 990910679573102740)) (lf 3211601)) (node (node (lf 253959) (lf 112158642372666) (lf 253959) (lf 253959)) (node (lf 9076653868811560468630) (lf 1130493677161185312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61029942616135) (lf 891813892027105312) (lf 61029942616135) (lf 61029942616135)) (lf 864791188308672523)) (node (node (lf 828750302433935496) (lf 125357748207688) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235342531) (lf 138003608961118) (lf 15235342531) (lf 15235342531)) (node (lf 2056403) (lf 1071965575314260038) (lf 2056403) (lf 2056403)) (lf 8456585227)) (node (node (lf 2885984291) (lf 16644866138) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211819656) (lf 1071957875511640072) (lf 972891882211819656) (lf 972891882211819656)) (lf 3326223) (lf 100067638591542))) (node (node (node (lf 1409359877) (lf 864791191127326774) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 111060070252556) (lf 3288719399) (lf 3288719399)) (node (lf 16711885001) (lf 909828289731313684) (lf 16711885001) (lf 16711885001)) (lf 3514795)) (node (node (lf 1812127763) (lf 123153758814266) (lf 1812127763) (lf 1812127763)) (node (lf 1581241) (lf 1130507971080994852) (lf 1581241) (lf 1581241)) (node (lf 199018987479114) (lf 999900283486847014) (lf 199018987479114) (lf 199018987479114)) (lf 105559156588555)) (node (node (lf 1278107) (lf 112158642487372) (lf 1278107) (lf 1278107)) (node (lf 125908377247941) (lf 1130525565414785092) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056429) (lf 882809987549134910) (lf 2056429) (lf 2056429)) (lf 1117004868243521564)) (node (node (lf 125905692565667) (lf 1080990369707851878) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 891787499989942280) (lf 44535388872717) (lf 44535388872717)) (lf 3522845) (lf 1080973873812209736))) (node (node (node (lf 11074183301) (lf 100064014581814) (lf 11074183301) (lf 11074183301)) (node (lf 11216124835161333678096) (lf 1130517865612050452) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 69825498701915) (lf 909828289865531414) (lf 69825498701915) (lf 69825498701915)) (lf 3187075)) (node (node (lf 117110136283283) (lf 1008911876090445888) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356244535) (lf 137999850209318) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826438324271) (lf 7453340383171314171946) (lf 69826438324271) (lf 69826438324271)) (lf 14227816459)) (node (node (lf 88521223348365) (lf 126458065141862) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504384708614) (lf 138003608305758) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17249018049) (lf 1071961172301643838) (lf 17249018049) (lf 17249018049)) (lf 819749694074175532)) (node (node (lf 15503646887) (lf 136355549003888) (lf 15503646887) (lf 15503646887)) (node (lf 1827025) (lf 7231817308207136849932) (lf 1827025) (lf 1827025)) (lf 3178801) (lf 126455917625430))) (node (node (node (lf 614411) (lf 105558888153146) (lf 614411) (lf 614411)) (node (lf 846777897163571348) (lf 1130491477735243802) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8302034753247350751392) (lf 7305631313796454940698) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 94566456066059)) (node (node (lf 10805764245) (lf 1080969472141819968) (lf 10805764245) (lf 10805764245)) (node (lf 106115691389089) (lf 1130507971886301232) (lf 106115691389089) (lf 106115691389089)) (node (lf 141303419363537) (lf 891817192172601406) (lf 141303419363537) (lf 141303419363537)) (lf 125359358738443)) (node (node (lf 4228112407) (lf 1035951066443415638) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 5903651732698609958920) (lf 57729796874309) (lf 57729796874309)) (node (lf 3178761) (lf 999907975907491910) (lf 3178761) (lf 3178761)) (lf 94566456410156)) (node (node (lf 101166882259080) (lf 1130484879457419272) (lf 101166882259080) (lf 101166882259080)) (node (lf 12396716473473078755344) (lf 828759097855049740) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3547567) (lf 126459139489894)))) (node (node (node (node (lf 548883) (lf 1035927976698921014) (lf 548883) (lf 548883)) (node (lf 1351104630041640972) (lf 84671790792716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 52232641372183) (lf 7305604288900155785236) (lf 52232641372183) (lf 52232641372183)) (lf 3490135)) (node (node (lf 2214731789) (lf 6040502330) (lf 2214731789) (lf 2214731789)) (node (lf 136901614297269) (lf 138001058627616) (lf 136901614297269) (lf 136901614297269)) (node (lf 127008828350631) (lf 1071957877122252832) (lf 127008828350631) (lf 127008828350631)) (lf 112155286781963)) (node (node (lf 972878685320413320) (lf 8855473093253559795784) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1613893) (lf 1130511271360757822) (lf 1613893) (lf 1613893)) (node (lf 1728691) (lf 111063023288394) (lf 1728691) (lf 1728691)) (lf 136351522717724)) (node (node (lf 12013838499) (lf 126452293746778) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 8191210127429340741640) (lf 58829979623499) (lf 58829979623499)) (lf 3277079) (lf 105565196566592))) (node (node (node (lf 2483134469) (lf 918834385313693750) (lf 2483134469) (lf 2483134469)) (node (lf 4228243499) (lf 1130525561656688652) (lf 4228243499) (lf 4228243499)) (node (lf 190221820583962) (lf 7231979442191768993812) (lf 190221820583962) (lf 190221820583962)) (lf 3457387)) (node (node (lf 14161191059) (lf 126450951569466) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 1130525563267301412) (lf 34638576050203) (lf 34638576050203)) (node (lf 16175177957) (lf 855775195645329446) (lf 16175177957) (lf 16175177957)) (lf 105560230330379)) (node (node (lf 18143888236565) (lf 1117024662674341964) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172896167502018) (lf 1130525565549002822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2105565) (lf 8191246185913173721150) (lf 2105565) (lf 2105565)) (lf 1080989265364385820)) (node (node (lf 15369412773) (lf 16644866154) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082829) (lf 8191291192222633558024) (lf 114912724082829) (lf 114912724082829)) (lf 3162407) (lf 136353133527116))) (node (node (node (lf 188423) (lf 1080989267109216310) (lf 188423) (lf 188423)) (node (lf 132504104607917) (lf 1130493676490096662) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825364451359) (lf 1071957876451164182) (lf 69825364451359) (lf 69825364451359)) (lf 3383707)) (node (node (lf 14295408773) (lf 8486511185782886891584) (lf 14295408773) (lf 14295408773)) (node (lf 69823216705583) (lf 104465013653546) (lf 69823216705583) (lf 69823216705583)) (node (lf 13503584177088541540398) (lf 855777394668585002) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 14228111371)) (node (node (lf 8117288054694580748428) (lf 16644735082) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646665) (lf 138004682096744) (lf 1646665) (lf 1646665)) (node (lf 1157561459784024256) (lf 7674755369545411149892) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 864785690750566444)) (node (node (lf 11208532105) (lf 16845668388) (lf 11208532105) (lf 11208532105)) (node (lf 1958091) (lf 7969687071156861091852) (lf 1958091) (lf 1958091)) (lf 3359031) (lf 123157382692954))) (node (node (node (lf 81000833945388945089052676) (lf 1035933474257109050) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 1130496975293464602) (lf 1499191) (lf 1499191)) (node (lf 15504023779) (lf 999900282681540634) (lf 15504023779) (lf 15504023779)) (lf 14228553739)) (node (node (lf 10805764233) (lf 125358554284104) (lf 10805764233) (lf 10805764233)) (node (lf 9445602264933595545760) (lf 1130522265537675312) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141303419117745) (lf 999903583229689918) (lf 141303419117745) (lf 141303419117745)) (lf 123153758814219)) (node (node (lf 53330676293661) (lf 131956697071702) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259970569) (lf 828750301493461000) (lf 57729259970569) (lf 57729259970569)) (node (lf 3326217) (lf 8191327257303536304202) (lf 3326217) (lf 3326217)) (lf 136354744074284)) (node (node (lf 58827831877675) (lf 1130493675550572552) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174948553) (lf 936849886958714892) (lf 16174948553) (lf 16174948553)) (lf 3227975) (lf 126455917658214)))) (node (node (node (node (lf 1335429) (lf 7379562420672666271798) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 1130493675819008012) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709622493385) (lf 828750302298767380) (lf 123709622493385) (lf 123709622493385)) (lf 3473755)) (node (node (lf 3288473609) (lf 123151745499194) (lf 3288473609) (lf 3288473609)) (node (lf 1515703) (lf 1130517866417356832) (lf 1515703) (lf 1515703)) (node (lf 1108016365720846502) (lf 7674701308757696561188) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 126450682773515)) (node (node (lf 50031738740763) (lf 109959619362888) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 114361960628286) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577781943) (lf 1071971072872398928) (lf 16577781943) (lf 16577781943)) (lf 864776894657544220)) (node (node (lf 12013887651) (lf 131949851967578) (lf 12013887651) (lf 12013887651)) (node (lf 12175328519691929477130) (lf 7453367386077380771848) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 3195163) (lf 136352328220736))) (node (node (node (lf 4630814725) (lf 918834387998048310) (lf 4630814725) (lf 4630814725)) (node (lf 7449600047) (lf 1130493676355878932) (lf 7449600047) (lf 7449600047)) (node (lf 15101305045) (lf 828747003898052630) (lf 15101305045) (lf 15101305045)) (lf 3244399)) (node (node (lf 12013756563) (lf 8456585274) (lf 12013756563) (lf 12013756563)) (node (lf 172627285327898) (lf 12349390886) (lf 172627285327898) (lf 172627285327898)) (node (lf 15906676909) (lf 999890383721447462) (lf 15906676909) (lf 15906676909)) (lf 109959619084299)) (node (node (lf 1279039888305635340) (lf 16644735062) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8412670172895966150788) (lf 1130525565817438282) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810621) (lf 8191264200311683235902) (lf 1810621) (lf 1810621)) (lf 8855473069064303984668)) (node (node (lf 1368103) (lf 16644866174) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 828743704692031500) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3309863) (lf 15302557876))) (node (node (node (lf 1188959098322862084) (lf 1035927978309894198) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148170915) (lf 138001058545686) (lf 12148170915) (lf 12148170915)) (node (lf 1835231) (lf 8191246163922941165590) (lf 1835231) (lf 1835231)) (lf 3506559)) (node (node (lf 117110136348821) (lf 136354744238144) (lf 117110136348821) (lf 117110136348821)) (node (lf 1573055) (lf 1130514568553513002) (lf 1573055) (lf 1573055)) (node (lf 1974385) (lf 972878686393663536) (lf 1974385) (lf 1974385)) (lf 131948912230411)) (node (node (lf 8117414157133615890572) (lf 16644735102) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 40136939708425) (lf 6051162634893771505672) (lf 40136939708425) (lf 40136939708425)) (node (lf 3219847) (lf 936856481612562500) (lf 3219847) (lf 3219847)) (lf 94566456180780)) (node (node (lf 12416589989) (lf 2056376) (lf 12416589989) (lf 12416589989)) (node (lf 1071978771065159878) (lf 7231844329804901122060) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 3473723) (lf 16644472922))) (node (node (node (lf 94568470126724) (lf 105561572507706) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015777091735) (lf 1130511268944838682) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007331) (lf 7674728324857902694426) (lf 15504007331) (lf 15504007331)) (lf 123157382692875)) (node (node (lf 14564139159) (lf 1008916274136924232) (lf 14564139159) (lf 14564139159)) (node (lf 4765294659) (lf 12752191550) (lf 4765294659) (lf 4765294659)) (node (lf 9445818464107209818288) (lf 936856486981271620) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 15301853195)) (node (node (lf 10625756967207516225552) (lf 16643866710) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57730333745161) (lf 855785093397463048) (lf 57730333745161) (lf 57730333745161)) (node (lf 3260685) (lf 999913473465630800) (lf 3260685) (lf 3260685)) (lf 1035922480751755308)) (node (node (lf 90068884478223274941366282) (lf 138001058430984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 1071957875780075532) (lf 14295916739) (lf 14295916739)) (lf 3195211) (lf 16644472938)))) (node (node (node (node (lf 1597603) (lf 864791190053584950) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 138001058463756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564368585) (lf 828755799856988180) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 5436219409) (lf 131948912263226) (lf 5436219409) (lf 5436219409)) (node (lf 12953526453) (lf 1130494776941264932) (lf 12953526453) (lf 12953526453)) (node (lf 9076870067985174806694) (lf 855785095410728998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 8456192011)) (node (node (lf 85232590957989897477251082) (lf 112156226535500) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907840344261) (lf 138001460822078) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153058410315055288) (lf 1071978769453793374) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 864776898818342940)) (node (node (lf 1315075282931302404) (lf 1035951068054077536) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1679437) (lf 882780300735184904) (lf 1679437) (lf 1679437)) (lf 3326235) (lf 1008916279774150728))) (node (node (node (lf 13221568645) (lf 136351656362038) (lf 13221568645) (lf 13221568645)) (node (lf 62125695672337) (lf 138001058529300) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832803997) (lf 8191075027137100775446) (lf 14832803997) (lf 14832803997)) (lf 3457393)) (node (node (lf 12147925139) (lf 900825487046672448) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 1130514568285077542) (lf 12685058221) (lf 12685058221)) (node (lf 62129856929895) (lf 972878685991010346) (lf 62129856929895) (lf 62129856929895)) (lf 1035940071326973963)) (node (node (lf 103914654638235) (lf 136354475966560) (lf 103914654638235) (lf 103914654638235)) (node (lf 56630687899719) (lf 1130525566220091472) (lf 56630687899719) (lf 56630687899719)) (node (lf 210015244632126) (lf 8191327250706466537534) (lf 210015244632126) (lf 210015244632126)) (lf 136349911859228)) (node (node (lf 10847144912193109417990) (lf 1080990362862747750) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854107422429315212) (lf 7969669056758351577100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3309867) (lf 16644735156))) (node (node (node (lf 1646729) (lf 136351656689718) (lf 1646729) (lf 1646729)) (node (lf 819754100241744018) (lf 1130517865746268182) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332689952801) (lf 972859989864153110) (lf 53332689952801) (lf 53332689952801)) (lf 85770362912779)) (node (node (lf 10256777031044682629126) (lf 1035933475868033088) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356162593) (lf 138000118644778) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454063665) (lf 7969930285327948841008) (lf 62129454063665) (lf 62129454063665)) (lf 7114276871)) (node (node (lf 6375612447) (lf 7114276950) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745223) (lf 5682263782215928414216) (lf 57730333745223) (lf 57730333745223)) (node (lf 3293443) (lf 8191291226307494019142) (lf 3293443) (lf 3293443)) (lf 1117004869317263404)) (node (node (lf 828759099600830600) (lf 16846028880) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 62128917192781) (lf 7305676342096147333132) (lf 62128917192781) (lf 62128917192781)) (lf 3350935) (lf 123157382774880))) (node (node (node (lf 918828892453707908) (lf 109959619084346) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653869361651925158) (lf 1130522264061280282) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 125909249589412) (lf 972862188887408666) (lf 125909249589412) (lf 125909249589412)) (lf 131953475846155)) (node (node (lf 14564139157) (lf 1035937872303833160) (lf 14564139157) (lf 14564139157)) (node (lf 13624713411) (lf 138002266783818) (lf 13624713411) (lf 13624713411)) (node (lf 2023651) (lf 936857586492899398) (lf 2023651) (lf 2023651)) (lf 126452293746699)) (node (node (lf 15101075617) (lf 1035951066443415642) (lf 15101075617) (lf 15101075617)) (node (lf 114912455598217) (lf 936849886690279432) (lf 114912455598217) (lf 114912455598217)) (node (lf 3211535) (lf 1071978764487688286) (lf 3211535) (lf 3211535)) (lf 1080958477025542188)) (node (node (lf 11544125602) (lf 1130514566271811592) (lf 11544125602) (lf 11544125602)) (node (lf 990910679573217476) (lf 7969903243938975268876) (lf 990910679573217476) (lf 990910679573217476)) (lf 3457357) (lf 864791188308705334))))) (node (node (node (node (node (lf 286727) (lf 100061598400566) (lf 286727) (lf 286727)) (node (lf 24741897609229) (lf 81373255860236) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 7231799298206673846292) (lf 52232775721031) (lf 52232775721031)) (lf 3244369)) (node (node (lf 385055) (lf 15302557754) (lf 385055) (lf 385055)) (node (lf 106115288719541) (lf 1130494776672829472) (lf 106115288719541) (lf 106115288719541)) (node (lf 61029942616103) (lf 936849888300892192) (lf 61029942616103) (lf 61029942616103)) (lf 1035927976698888203)) (node (node (lf 972878685320429716) (lf 1080989268317175880) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 14161633475) (lf 15973417070) (lf 14161633475) (lf 14161633475)) (node (lf 2056371) (lf 936859785516154954) (lf 2056371) (lf 2056371)) (lf 131949851967499)) (node (node (lf 2886000675) (lf 15301853274) (lf 2886000675) (lf 2886000675)) (node (lf 972891882211803272) (lf 7231979435594699227144) (lf 972891882211803272) (lf 972891882211803272)) (lf 3162391) (lf 123157382692922))) (node (node (node (lf 2483101701) (lf 1116998272918487094) (lf 2483101701) (lf 2483101701)) (node (lf 4228259887) (lf 1130514566540247052) (lf 4228259887) (lf 4228259887)) (node (lf 1117015867454554312) (lf 936849887495585812) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3342697)) (node (node (lf 10134659219) (lf 15301689402) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 1130512369127571492) (lf 16711688377) (lf 16711688377)) (node (lf 1630363545428901930) (lf 101166210678822) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1008911876090232843)) (node (node (lf 10470252690) (lf 1117015866581188684) (lf 10470252690) (lf 10470252690)) (node (lf 117111747289221) (lf 1130534361507938372) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056413) (lf 7453376422963449479230) (lf 2056413) (lf 2056413)) (lf 136353670201372)) (node (node (lf 12148121765) (lf 136354878750822) (lf 12148121765) (lf 12148121765)) (node (lf 1495239061920104460) (lf 7674755336560062316552) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3178785) (lf 136352865091656))) (node (node (node (lf 13221666949) (lf 8486511180285328752694) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333661712) (lf 1130534358286712852) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 69825498701911) (lf 936849887629803542) (lf 69825498701911) (lf 69825498701911)) (lf 3219847)) (node (node (lf 12147990677) (lf 1035933474257322048) (lf 12147990677) (lf 12147990677)) (node (lf 69823350956091) (lf 1130534359494672422) (lf 69823350956091) (lf 69823350956091)) (node (lf 69826438291503) (lf 7674701312056231444522) (lf 69826438291503) (lf 69826438291503)) (lf 126458065109003)) (node (node (lf 103914654638221) (lf 1080990368634110054) (lf 103914654638221) (lf 103914654638221)) (node (lf 15503794375) (lf 130856782774366) (lf 15503794375) (lf 15503794375)) (node (lf 17248952545) (lf 7674737355146901635140) (lf 17248952545) (lf 17248952545)) (lf 7084369473998944649260)) (node (node (lf 126456052375714) (lf 16845438984) (lf 126456052375714) (lf 126456052375714)) (node (lf 1958097) (lf 7305604284502109274124) (lf 1958097) (lf 1958097)) (lf 3211569) (lf 12080463958))) (node (node (node (lf 1155085) (lf 105559156588602) (lf 1155085) (lf 1155085)) (node (lf 828761849185206420) (lf 1130493676758532122) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9445746397716005126304) (lf 8191075029336124031002) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 105565196386315)) (node (node (lf 10134659209) (lf 136352327778368) (lf 10134659209) (lf 10134659209)) (node (lf 106115691323553) (lf 1130512369932877872) (lf 106115691323553) (lf 106115691323553)) (node (lf 141303419363505) (lf 909831590682116158) (lf 141303419363505) (lf 141303419363505)) (lf 1035951066443415563)) (node (node (lf 6375596055) (lf 123152416637014) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 7231817306008113594376) (lf 44535120437257) (lf 44535120437257)) (node (lf 3211529) (lf 8781650087062056714310) (lf 3211529) (lf 3211529)) (lf 1035922479141044268)) (node (node (lf 1400875) (lf 1130485978969063432) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078722576) (lf 7969786150348663422988) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 3227973) (lf 15302295658)))) (node (node (node (node (lf 548899) (lf 100062672142390) (lf 548899) (lf 548899)) (node (lf 97318390292645) (lf 1130488178260787212) (lf 97318390292645) (lf 97318390292645)) (node (lf 1540282755513507910) (lf 6051252713483388846100) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3359067)) (node (node (lf 3288473613) (lf 123151745466426) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 1130507970812559392) (lf 12953526455) (lf 12953526455)) (node (lf 131407143297191) (lf 8191246169420499304480) (lf 131407143297191) (lf 131407143297191)) (lf 14227554315)) (node (node (lf 1269787) (lf 1035937873914544200) (lf 1269787) (lf 1269787)) (node (lf 11953832472922519257092) (lf 1130512370872401982) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1126035161941164210) (lf 972891881070067792) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 819740897981153308)) (node (node (lf 15235063971) (lf 131948912394330) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 855758702970912776) (lf 58829979607107) (lf 58829979607107)) (lf 3293463) (lf 1008911881727639616))) (node (node (node (lf 4630618117) (lf 918834385582129206) (lf 4630618117) (lf 4630618117)) (node (lf 7449468971) (lf 1130534357749841932) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224209946) (lf 7674728321559367811092) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3506539)) (node (node (lf 10403111059) (lf 1080990361923141690) (lf 10403111059) (lf 10403111059)) (node (lf 172627486793770) (lf 1130534359360454692) (lf 172627486793770) (lf 172627486793770)) (node (lf 16175177933) (lf 8781505954281794551846) (lf 16175177933) (lf 16175177933)) (lf 1080969471201902603)) (node (node (lf 18143888236557) (lf 1080976069211586636) (lf 18143888236557) (lf 18143888236557)) (node (lf 7822338331541218279556) (lf 138001997692998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105533) (lf 891817186803892286) (lf 2105533) (lf 2105533)) (lf 136354743943196)) (node (node (lf 15369281669) (lf 15301853290) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 936823496263729160) (lf 112713566560397) (lf 112713566560397)) (lf 3211559) (lf 14228553814))) (node (node (node (lf 319495) (lf 125356540411958) (lf 319495) (lf 319495)) (node (lf 16174817457) (lf 1130494776001740822) (lf 16174817457) (lf 16174817457)) (node (lf 12913153249393756520478) (lf 7305766419586253045782) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3408255)) (node (node (lf 14295670933) (lf 1008911878103760960) (lf 14295670933) (lf 14295670933)) (node (lf 69823216705567) (lf 1130507971483648042) (lf 69823216705567) (lf 69823216705567)) (node (lf 13503584176538450182190) (lf 8191291210914331230250) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 123151745466379)) (node (node (lf 8117414157133615939732) (lf 14228111466) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535120453701) (lf 5460866824533992112136) (lf 44535120453701) (lf 44535120453701)) (node (lf 3162371) (lf 909834883848290372) (lf 3162371) (lf 3162371)) (lf 94564040261676)) (node (node (lf 12416589991) (lf 16845684774) (lf 12416589991) (lf 12416589991)) (node (lf 1827015) (lf 8191048000041778364428) (lf 1827015) (lf 1827015)) (lf 3424567) (lf 15302295642))) (node (node (node (lf 81000834017446539126980612) (lf 105560230330426) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 1130500273828397082) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 7453340374375221149722) (lf 15369789635) (lf 15369789635)) (lf 12080300043)) (node (node (lf 14563942551) (lf 116561655185480) (lf 14563942551) (lf 14563942551)) (node (lf 9445602264933595480224) (lf 1130525564072607792) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153054011731837136) (lf 104465953521726) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 126459138850827)) (node (node (lf 10625612834976808796176) (lf 16644866134) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57730333810761) (lf 6272631650169745866760) (lf 57730333810761) (lf 57730333810761)) (node (lf 3178765) (lf 972888577166475338) (lf 3178765) (lf 3178765)) (lf 1035922479409578028)) (node (node (lf 58827831894059) (lf 1130494775062216712) (lf 58827831894059) (lf 58827831894059)) (node (lf 16175079633) (lf 972878683977744396) (lf 16175079633) (lf 16175079633)) (lf 3260743) (lf 1080990366486626406)))) (node (node (node (node (lf 1597573) (lf 7527136373262611120182) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 1130494775330652172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136904298930389) (lf 7010483405318030360596) (lf 136904298930389) (lf 136904298930389)) (lf 3490139)) (node (node (lf 5435957257) (lf 15301558330) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 1130525562998865952) (lf 16711622839) (lf 16711622839)) (node (lf 1071983720075411622) (lf 7969930278730879074340) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 7114014727)) (node (node (lf 50031738707987) (lf 1080973870188331080) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907840311491) (lf 1130517868430622782) (lf 125907840311491) (lf 125907840311491)) (node (lf 136356019617974) (lf 999917876880851032) (lf 136356019617974) (lf 136356019617974)) (lf 85767947239452)) (node (node (lf 15235113123) (lf 16644030554) (lf 15235113123) (lf 15235113123)) (node (lf 12175328519691862294538) (lf 7674728314962298044424) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3244315) (lf 918844287226576968))) (node (node (node (lf 9463472261) (lf 116560447389750) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 1130494775867523092) (lf 1450033) (lf 1450033)) (node (lf 15101305037) (lf 7010456384819777716246) (lf 15101305037) (lf 15101305037)) (lf 3285391)) (node (node (lf 14161240211) (lf 131949851967546) (lf 14161240211) (lf 14161240211)) (node (lf 12953559221) (lf 138001058676774) (lf 12953559221) (lf 12953559221)) (node (lf 15906480301) (lf 8781650069469870669862) (lf 15906480301) (lf 15906480301)) (lf 112155958018059)) (node (node (lf 1279038238836817932) (lf 16644735066) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172896167501956) (lf 138002266128458) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1153058959399813308) (lf 909831585313407038) (lf 1153058959399813308) (lf 1153058959399813308)) (lf 1035913684658733084)) (node (node (lf 30239724199971) (lf 1080990361923174502) (lf 30239724199971) (lf 30239724199971)) (node (lf 8117504253868195217548) (lf 7305577262904345001996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3162411) (lf 126458065748070))) (node (node (node (lf 9740205138888510980100) (lf 1080963973644107830) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148170899) (lf 1130507970141470742) (lf 12148170899) (lf 12148170899)) (node (lf 1843297) (lf 891795196571336726) (lf 1843297) (lf 1843297)) (lf 3539327)) (node (node (lf 117110136283269) (lf 125357211500608) (lf 117110136283269) (lf 117110136283269)) (node (lf 12886466742) (lf 1130517867088445482) (lf 12886466742) (lf 12886466742)) (node (lf 62129856913489) (lf 999900284157935664) (lf 62129856913489) (lf 62129856913489)) (lf 8456421387)) (node (node (lf 2214846491) (lf 123151745499222) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852103) (lf 6272523563778688778248) (lf 48933703852103) (lf 48933703852103)) (node (lf 3227907) (lf 972885278631592004) (lf 3227907) (lf 3227907)) (lf 864785693569187884)) (node (node (lf 11879620745) (lf 16845881406) (lf 11879620745) (lf 11879620745)) (node (lf 1712209) (lf 7305631306099873546252) (lf 1712209) (lf 1712209)) (lf 3506491) (lf 12080627802))) (node (node (node (lf 112160656171140) (lf 116561654906938) (lf 112160656171140) (lf 112160656171140)) (node (lf 105015642841239) (lf 1130512368456482842) (lf 105015642841239) (lf 105015642841239)) (node (lf 125909316706469) (lf 882790196339834906) (lf 125909316706469) (lf 125909316706469)) (lf 15302295563)) (node (node (lf 10805747849) (lf 136352864321608) (lf 10805747849) (lf 10805747849)) (node (lf 5033730115) (lf 138001461477438) (lf 5033730115) (lf 5033730115)) (node (lf 1153054011731607728) (lf 972885284000301124) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 126450951569419)) (node (node (lf 12953329821) (lf 131949851967574) (lf 12953329821) (lf 12953329821)) (node (lf 114912455614661) (lf 882806691161735176) (lf 114912455614661) (lf 114912455614661)) (node (lf 3293453) (lf 8781650092559614853200) (lf 3293453) (lf 3293453)) (lf 1080958476085968940)) (node (node (lf 90068884532267570048622602) (lf 104462731952136) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 7453340366678639755276) (lf 14295916691) (lf 14295916691)) (lf 3260747) (lf 12080627818)))) (node (node (node (node (lf 106663500726404) (lf 8265006136212335362102) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707709974640019669132) (lf 1130507969470382092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16711885013) (lf 828759098391920660) (lf 16711885013) (lf 16711885013)) (lf 3408225)) (node (node (lf 1204243) (lf 16643735610) (lf 1204243) (lf 1204243)) (node (lf 1515701) (lf 1130496975964553252) (lf 1515701) (lf 1515701)) (node (lf 62129454243913) (lf 909828290939273254) (lf 62129454243913) (lf 62129454243913)) (lf 918839882200645643)) (node (node (lf 85232590957989897410068490) (lf 136353132757068) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377215173) (lf 130854635290686) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905708208312) (lf 130854232637544) (lf 136905708208312) (lf 136905708208312)) (lf 1117002669220233244)) (node (node (lf 11611185315) (lf 136354475098208) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 7674737322161552801800) (lf 44535388921925) (lf 44535388921925)) (lf 3375389) (lf 125357748813896))) (node (node (node (lf 10000375941) (lf 100064014549046) (lf 10000375941) (lf 10000375941)) (node (lf 11215908654132681342992) (lf 1130507970007253012) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832738461) (lf 7305658333195195957270) (lf 14832738461) (lf 14832738461)) (lf 3482023)) (node (node (lf 14295408787) (lf 918839885556187200) (lf 14295408787) (lf 14295408787)) (node (lf 12685058205) (lf 1130517866820010022) (lf 12685058205) (lf 12685058205)) (node (lf 69826572574827) (lf 999900283755282474) (lf 69826572574827) (lf 69826572574827)) (lf 112157300195339)) (node (node (lf 86322065875085) (lf 15302557802) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027664485213765386246) (lf 138002668781648) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 210015244501054) (lf 8781623061066245931070) (lf 210015244501054) (lf 210015244501054)) (lf 918833291573428268)) (node (node (lf 88859811120685952352403462) (lf 136354877915238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898083468) (lf 6272586616372495335436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3457325) (lf 14228553854))) (node (node (node (lf 106507) (lf 900825483422728250) (lf 106507) (lf 106507)) (node (lf 99517816152213) (lf 1130525562327777302) (lf 99517816152213) (lf 99517816152213)) (node (lf 1585320401457315920) (lf 8781623039076013375510) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 98967589584907)) (node (node (lf 84023517546408279781031942) (lf 1080969471202246720) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223028272) (lf 130853293113386) (lf 175926223028272) (lf 175926223028272)) (node (lf 1657386792662138960) (lf 972874283515314224) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 7114276875)) (node (node (lf 2080595991) (lf 16643735638) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 5903624711100845686792) (lf 48933166964745) (lf 48933166964745)) (node (lf 3318163) (lf 936857581124190278) (lf 3318163) (lf 3318163)) (lf 918828890439909420)) (node (node (lf 101166882275492) (lf 16846143582) (lf 101166882275492) (lf 101166882275492)) (node (lf 62128917192777) (lf 7453250294686092181516) (lf 62128917192777) (lf 62128917192777)) (lf 3375425) (lf 1080987067951743072))) (node (node (node (lf 139275) (lf 112156226453562) (lf 139275) (lf 139275)) (node (lf 9076653869361651925142) (lf 1130525562596212762) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1062975421309026468) (lf 7010528447911373914144) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 16644472843)) (node (node (lf 12416458889) (lf 136352864354376) (lf 12416458889) (lf 12416458889)) (node (lf 14161584323) (lf 138002669437008) (lf 14161584323) (lf 14161584323)) (node (lf 2023635) (lf 972886383511928902) (lf 2023635) (lf 2023635)) (lf 131948912394247)) (node (node (lf 123158188531868) (lf 123152416637018) (lf 123158188531868) (lf 123158188531868)) (node (lf 972891882211819716) (lf 972878683709308936) (lf 972891882211819716) (lf 972891882211819716)) (lf 3244303) (lf 136350985601068)) (node (node (lf 1400994) (lf 1130517864806744072) (lf 1400994) (lf 1400994)) (node (lf 990910679573217428) (lf 7969930265536739541004) (lf 990910679573217428) (lf 990910679573217428)) (lf 3490125) (lf 900819985864540214))))))
set_option maxRecDepth 524288 in
private def p24983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2afc59582e50b6a157c2f8834105f216ce1e58b328ab706040ff42e5830e06ea03fc00713c22acc2ad8e2d00fe0b947178ac91c1616cc575809b01da2a2a2d9c1871bae29bc6f085af0aaa16cc3bb4de18466013c6f04e0b93e6024c5458ddb03c516ce2fa8e0a875b0e7403c42e59c5a02042ad89e1000e2acc119804f14a638bc5648187075a27cc0498a8b1bea0b9453781b9014a063c2d943ad800e27842ad8e2f15c600dc5598ac9030e08cc02785290a4a148c28184fb03b213c424a8af108f608642438079037616c42ac8635075a2bac26b8771099238d60f688ae875b0eb45748e338946268a718c5290a46141c27d828105e20b4a1a2c2f9081a0d12716c007156627842ad8e2f1592061c7168233009e141c28184fb05aa0b64147826d050206e46eb85b114de15642bf808902c62bbc1e783cb093a2b9c574848b094622b408a89889c5f07ec10982d505b20a3c0ef4e2d80c2018c5378ac91c5704a400c81fe9c53013c0dc8dd9030207fc56442e584da0b941694e239bea2a2a2adc55b05b137860dd8633890e2bc2172c2e515c5156e00389e10c662bac5598def03f62b240c38233009e09b40dc85b10ab215fc50d805f0a0e13ec2ad8089011a2a2c7118de09c4b2ba41e48ae69c47286c02f8089011603b44f94e0b87820f0c5748ae709460be421483968ab7156c6eb8a6f02c61dde1e28aee8c672acc6f781fb1592061c119804f04da06e42d885590afe286c02f80910112156c6eb8a6f02c62bbc02f85af0aaa17d41e583cf15d22b9c25183a105f20e4a2adca531c1605640b381251516156c577400793c218cc6f78e25000e0b5416c828f04f2071457185230a520bc416d8081045e018c50e8205047e17142e385510aaa16dc2b88777078a385c0928139078204ac0358003005607d42518a428eef149429184f50eee1df626d84d9167d1dde3b8877d0eed001e4f08e250c6637bc0fd8e231bca0b5416c827915c6287416d80068efb130c3be4e238a52148c71182f105a9001e0318205011e001a713c3c9165938963198def03f62b2c711c27305b1388604f80a5025229b270fc0550002036a121c243011137fe2b886470b8d18ce6ff81cb0c65381e703808891cb19042c548df91ca237c26188da9c3b103452a4e1b8a4a148c2784e198b163846320857e9c0f16040c7c18f01b518ce6ff8dfd13c214a429182d505b20b6c17882791bea381c10086328487160c1218e098abe172a319c5250a46384404080871c12382c11f85c50aa218cc70b83c5079e0f2c27a8e1902be297452d84db094622cc08a898e9c3329ec53c8a7709b6128c26484851501385e70a8a7f02ce292270ac15f02c6297a708ce1115c5384e00283409c23383c0038e11078607347064e11812a149429181cd038a27a44fd8e0d09e2280c1e08d9509b212144c54007845208fc6e885c5000e0134028855114a229642db83c903ea128c52d4e0f80c2018c5364e0d813a02544ff4e078312010429485250a0e14142818079007e099405c81b3003e0c5c23c4dff9bfa278429485250a46141c28282191bfe0b5416c82db04e609e41788df5007e02e47038acb14aa2b8c538822f02be01842828503009a374404e809515fe27d401b83c1078601e400f83b10615382e537815f14a53826536815f14a1381e57181459c0e2a8a01fc145007d381e1018aca9c0b17d41c94e0380aa02246eacdd50ac9380620680de8b3318dc2cc4dff83820b626fec19103fd0dde1bb83309bf70b8c13982d29bf309b416d8df09bef089402780891ba215fc16d855905a616c413681b89beb04ec0924df380aa00945234df1847e367c0dc4def8a52149410e82211bdb062c0ff455b88aa05ec16a42f5873a0f241d783ad16622c9c5a082f5069e156c1e58b488bef19142f4455b80a2058c044857b0afe15442ac86030bda0f84221833e8013046c2ca85990aaa156c2be85f7011200241c842e785ce0b526f5c2d505b637a60b780891baa169a6f3c5510aca01526f2c2e505a9378e0dc858d0c6e16ca2c3c0db00aa161c32285649bc30a541404ddf8b1e061c0dc855f0b6918ae32786490c5537762da80890abe160a6edc27505ca0b4a042c087010a37660c381b89baf02bc0944dd58c8a15ea6e9c09d1ba308fc6e7c5c51b9b15442bd80889b970bf423c4dc9825604b40978a47145e00fe01f80749b8f2cc41e48b388c7b0a5c28d45638ac618f26e2c1ad1b45370e28184fb092937062928523049e36fe27883c709f136f618d8c5988760ff262bcc59187e121c62b4dbb84a609926dcc5410a3536de2a085188bbf0a6428f45cd8bbe19342e64db5854609926d9c3d709dd36c602e83848c1f183c326859e9b5f02d428745d78c2e18942eb4dad8c9a183a325c43b09660c941da463b8c96193431d4dab88f236a629883fc9b4f004c00d832e9b470a6c15b82629743368c5d58359174136962a185209b4736745d7835d173d36861208d9f8b5a19142e24d9d86de0d5c5d2418f8c6e16320c6c18d031e143a6cdc3d309dd36662a285209b2f144428f4d95878a36426c9c6450c0536464fe84291401363e0d684809b1b10fc29b4d8b871a10c26c4c4ff1b0f150c14c84230a39048e05b81229b0b0fd41fb801e855f0b141574d838322071a6c0c443085535fe1ed83df124d) (q (ReplayFast.packedGroup 6 0x1bfc3ba48d9813a02222e8c64d0ba1232646c88df0982238a37fc2a50dfd215e0ac815f14c91dd60cf8e308ee7080c50a477190b2215c26088508e53009402a46ff852a0b4a0cfc50709f6379414082d880ff001c0cf807e83e32af42458b2880ff07c4003807f0dfe1ca455e476f8c8e15c23b3cdcf04811ca600389e107922aec384c48515891bfe4f081f100fe121c37f83c9166d1bfe4f086dd8916121c597455984da37622aaca6914f2122c1e48a7680ff375c0f8800713c201fc5348487150101fe003807f139d154604e83c5157d01fe4f081f1091601fc4ec83cf13bd08f659583cf167901fe0f889e100fe128c29285230852264c26084f1131d01fe6eb8e0f03e2278403f8229000e2ac4536804f09162b4c1e483cf0dba2b5456d8163085202242bd857d0afe15442aa85590b8a16542fa85b1047a1bfc0dc826d05a60b6c12284c1097a264a37fc20109162b4c1e48ad50016003c0c1811b07222a7c0958069143216160208074847b013c11480890afa15542fa857b0aa217146fb8241001e12f41cb41f19bae278403f8229000e07c41e4823d033e2ac45368ad500ca1b7402783cf15b6058c2c280891ba215fc16d855905a616c413681bc8dbb026404a8a8901da27c22c2c3cf15b6058c032804f1bae08042c28089012a023c4f88a191c96393a2c2c04f0afe15642d881bd089309b416c419f83f607fc16c819f1c5d08f60f883cf1bae278403f8229000e08f422484a30dba29a42c28ac28dbb018c027818705ca07d42d786470b7116164f0800700fe07c411e84490946140c27d8429092a2622224c063079e0f246eb8a79157a2cd40b181871bee026404a8a9301da27f211ec063079e0f246eb82290402080c102858509b6136411d823d089229e455e8b3502c6013c31acddd05c9133e70885b08893128c37f8449009e1c2436e444989461bfc0318ad1089215642d882e5158911360bd82f0889315fc31a8089099e058c224815d089a299c4bf8a65119201040bd80748dff018c5168aad15862cf4020804f00f20b941ce83b10b5e2c942aa82f71c0916161e78dd70452161425184c90c6a15642d886ff1586013c17246ff8a4a148c27886ff131e0b94384c42914d1161603183cf0792375c1148a79157a2cd402782e502c616c42ac857f011202741d6c3c3166507c66eb89e100fe001c29285230a0613ec24e87290ee607c41d684f10e110eb6101820100c6382c11484db09b2393411e81ed131216141e083ad0112045454043ad80c6382c2be857f0aaa15642fa85b105ca2aec55e8a9d05f20e4c02083ac8b0b018c7058abf14f60b942c285b08e1338d44db41f18e52018c0038e0b09f6140c24e8dd713c201fc11485250a4607c4534818705ca16b42d785510aaa17142dc81f5094629e41e084f514f6027426d8e2c83e314943948063000e382c27d8503093a278403f852303e213d43be87088ea312fc4c647099bae08a439a898b115e392c7068de083e314a4292872903ce07c410c81a9000e382c27d8503093a375c4f0807f04520f0470d8e330ea21cd472587088ea3136459b4709957a27f417280951b4107c63948063000e13ec281849d1bae01fc4f085250a461d9c3a8876f0ee207c425184f507822af453c8115022637dc38480951c9636523b9c72900c6001c70584fb0a0612746eb89e100fe08a46f787731bb6081404787749bb7018c50b8a0f14260b9404c81571bb91dce03f8773012a023c07689e28ee737bc394800709f6140c24e8dd700fe278429285230ee613d47048771040a288c5078a2909b60d6c39a8e4b13c51dce6ed8e0b1bae08a429184fb078a2b4410280ef0a3a1dca568c063142e283c5168e4505c91dd611487670ea21dbc3ba84bf1bc11ca60038e0b09f6140c24e8dd713c201fc1148e511c7a2ac456989f1012a2b4450c80231c260d6c1af8ad715b20f0456a80ef143229b470785290a4e0544544812f1c8e1ccc1c687289c8f055c097808900da38fe2bd86450add2b467238e51000e38f44f88ad31c7e0d6c1aa8ad715a239561d88e53808601e2723c07f1ca2001c71e89f1012a27845698ab11c1608a46f78e3f06b6391c56b4e3d83f638f46f74e518a52148c16a82d904ea03b41784e4f806e01d2726c8b1097e22b239ac98b115e044c39a4e4b8a52149c0768e4981ce053a709c0230abe01640dd8565001e15442f483408ee31dbc3ba84bf0ee116162ac81151c8115862f980890ac216122afc5ad0b6a15442af85650be2384a71fc0071c7a382c27d8503093a375c4f0807f04522ac44f880951c7e391e6eb8a6d1c1e0b6413683c5037a2b6c722c5b102c6390e2ac8e418afe022271fc5250a4613d471d4e3d83f60b64109827503b938ee70682291c1e29b45698ad713e2136c4c588af022a38e6044857b0afe15442ac85650bda384e70980589bc3375c16a82d905b609b412285c50aa215ec2d68089037a378271bc21303f538be13a81de9c13018c70584fb0a06127411485250a4613d43bb8e0905ca16b42d885510ab217142bf8e2d09b629ec59e8163011138b64db88af03da0902704c06304522afc5348ac309b6058c4db88af011207b42c18e090481382e027805115751dde03182290eee136c4db898b115e07b412085c50aa215ec2d6808905ca378608a8a688eef) (ReplayFast.packedGroup 6 0x15ca728c0a501b5391e15681f29c7b110c2164e3580c607ca717c2c705bd38b6294852503fe087a6eacdd71c1a04126d1c64f0ba719242e949678096024c0ac816f01b623942d448e38bba15e2468c5bd0c3a15da2c2c2150b0923261738a6e914f18742ae485994be14e4531482586b61dee04487799baa015a3b5c013006e055409347538c9e184632486108b77160c04445b794e6375c52b41f594aa07a66eb8a7082f705ec2dd877903d2375c3a98a5703ea2a3c0ac804d15ca04a400c81ff159e1dac590822300c602642db476b951e295c2938523078e0f4c1e88b171636119c587845d081a259a2dbc76709b22c720fac75315ca04a40928df5003202a40958a1f147e017c047802b00d615bc32285b703fe287c02f8ae5159e088c0fa8187030a2ae455281cb15ed1d4e6eb85290a461dac3bd85290a0e13ec292828504fe37f40e5828f04321d4a3b5c5290a0e13ec29282db0ea6171c142827f1bfa1daa2e3c2db104a171c45a477b9ca2229a3abc4db11651d4e3a9877b058e1d5a0f4c7790b7605ec42c81e914d1216653985290a4637f442c88c90ea61dec1638757051e0baa464c5290a4a232242cca730a52149442c88c98432072c53848a7904a21ba42cc8590ea507a62dd87790a52148c0da8e510ef229cc45388b503d221ba453c77914e6141c27d882511470a5413e4789809e37640dc855b14d91de62dd8e2c8ed7072c10c474985c629c22ddc17b0b7613ec291874904920b8c28d87788e9305ec16a85bb8b76141c28184fb0a4a1e245398749049220943b582c71c7a09f40e4847b135d1dae2dd878914e61d2412488250496141c27d876b038a228c13e476b89a6232454147498f1229cc2dd85070a0613ec292877b058e0b2c3ab8749051e09f40e4847b0ed51e262dd850709f6375c3c481cf050a275c412824910b31dec1658748904b209416282cb11c5209642c82c71049228e28181d50a4a11ec46882490ed51e266eb85bb0a0e13ec13f878904921dec45187488f13141c27d827f0b761e2441288e311470b2c57b47898a0e13ec13f85bb15ee0b1c16288588b77141c27d88b50ea6092443782d50b76375c723827f1c691bfe24a83d1093116ee45a8a7303d30b24407878914e105ee28384fb03d222d42dd817b1146375c16c86ff05aa0a0412781c5116622b42698e2e9147368c0bdc5bb03d2140c292817b114e29c22e3c2c9101d05ee45a850709f6375c723827f101e05ec2e3886e82f7226c45a85290a4e148c29282ed049e22cc0928df502f6228c2228b05078a0f2c1dd8aff07ba220a723c5030a4a229e0ea847b114d16ee0f488b51c5a16ec7238e5d15ca396c43782c9101e1e2614487889cb708040fd8ac91bae294c5728e470a52148c14782ef101e396c13781cb156539767238e5d054a21ba72ec5230a4a08ec6df88b29c8f375c45a85290a0e13ec29182eb04fe21bc71ac80f0b8f0b2457b45bb94e229bc7168a73044e07a434c8697116a08040fd8a6d040638d453389e9039602545348a81030e07e42dd85b90c82191c2d885c71bb20b941648483090e09145418e4589aa134a716cda31b821bfc57141e98a52141c0f48e471c8a38341328e2d0fed3966223853e9c8f1bfc0f4c1e913ad39160f48a731b471bfc53841e9840207a472282cb058a238c7238da29ca30a941754e4785863962722c1e9040239141638e5103f62b2a722c1e9058639146eb8e469ca339847284e478402368e0fd8a6c83d308040f48e471cba397c1638da314e238d40e581d513d229a45408a6f009602546ec82050b6a16b4507861d0c8a01042b585c5048a137453d8079076229d41b6802900b1368e6d18a709cc30a3c14487929cbf216414a8a709cbb391c16582c511c60a945384e478586391c16582c51cb2238a72dc1e705d237d43b98a1b040e2a8272cc5290a460a9472c4e479bae0b0c28384fb1c8a0b1c7238e5b03960a147284e5b9bae14a428384fb0a4609fc4128e5985da395e0bb81249c8f375c294850709f6368c13f82630f09368e2838e470512368c4124e479c8e394615288249c8f0a3c3c94e458a0e13ec42c827f1c7b0a5c4e14e3583b60764537820314cd38ce0118025143e28fc718c0a9027e049a716c5290a4e38340928dc10dfe0b54716806702aa0b9c5714e2d9bae3834294850709f638b412782e305b2099414081c50fe6134c3f68e2f89822782716c5290a46286c6fa86ff05e137066eb850709f608dc03f86ff05b20b546e082809c430b2c1584d9194da128c53c47699b2227a23afc77b0ed21d943af840d071a2ca2709c2d90dfe384c11b85290a0e13ec291828105aa0bc407681e29c37088c1128ab09c2708dc03f82d505b237060e28dc109a538060268adb15a638840b38e009c230be4008427584ea0b62706c0a9025138267048e0d141204b45074e0d826604bc5184e09946629940988a128487134c26a82429c0b2a4c0ac8a5a90af215c524815714952a7e544815702b229b46eb8a50831f063c027858101111dce54f8773143137de56a83c915a537be0fd81ff040206046fb4de1830e122c0df4ddb899e37626e7c6410b61368606d8a509b2b025404789e2953f08241028a9e965f19042b44b2593fa0f244fd4ad1809e1ca24dbc4a315791dd602680891c32037a03fc07f000e))) (q (ReplayFast.packedGroup 6 0x122c16c826d037d2c8658782d505ce0b6c0b98a90912301ec74782f502c6018415688910a7222d427d83c90a06127445884bd116e148c29283c109dd224644880971db12246563822d09f60f24281849d009602242bd857f0c8a190430185ed07922cc44488ed90e6b012c1ad8734912322c439cc48916991cd62258445067e0f84179839d07350bd6747807b02c6018417a89e10e6a37f45908acf05b20b54003873904da09e416d82e714a22a24052840d12ce1dd40898891098a224a39ace4300f6278474787390e6a3a54114823305aa2acc39bc2e3156d1cd60ff801d07360e741e081fb040213ec1e48503093a058c030804b0a461494044857b0c8a15bc301873b1e0e0ebc733807309ea1cdc2228f0f0e6a0f9455f848b16553c3e25f84c11c9a044c3994e4385ea3a3c1e4807b02c601840258ae115622b3c11987391c86162c16c826d1c02294413a8aca9e1b0f0457547378a4e148c29283bf09ea01cc39b8113116a22c425e88b69d5b012c5988ead164d0bd674787391d5e0bd2785c3c90a4614942778f009e13121456e4739812a022c04b8ed707822bac7338a2885eb01ec1618e9509f63a3c1e48503093a058c030804b0a461494044857b0c8a15bc17a853913a207ec0ff8201003a0e6c1e0839d0e72044c45a88b1097a22dc27a8e671e0e1cee011806e8e730e74100804b011215ec322856f09f6140c24e85230a4a01c47838e6700e613d439bc73b0e7212f439b4f079452285c511835b1e0b122c71c42f580c22b840fd81ff040200740c5839b155e0e7417a802700de28ba771c093012a3b8c5494f03890a2cda780c8b50a0613ec45b84bd1dff124c4584efd9672140c27d849d03e222c277dcb330a4e148c2338a931df311744524ef78096376277ac48916893bce04a8ea280f701ec4ef4d9f848a367c6ec4eef80960be47774ef180963bbe1ad83409ddb37642d6855f1dd3191424185c51dda134a773c2e316093ae61008e529d3b012c6fe81ff1586062c11887791559379604a808b1435223e30183e280f70f1c6f2807b1d3a10a40b180610a4e148c1e883cd16522c4c7738b3305b23b2c75c809704da029420684450eea223c11184671dc70b9c5744e9d8852058c03083cd16262ccc56a82d5012e37f40fd8abd1bde0924574407b878e01ea74dc2051d3501ee6f28ee3045a0f3403084291666025c0b1804b011215f432385b90b2a15ec32286030aca0f44594835b1d3a07cc03d81191dcb000402b4e9d80963a7203dc12b0a4e14941008ee500ea01ec02183b49dcb2ccc29385250776289c0348885088a0f82771c42902c601841e68ee11dc9379608a8113022e3ba47718a5f1c222c6c16c82d504da0b6c4b38a971bca2c12776c4d504893b8e1e68ee308523ba408b81131d962c4c16c82d504da0b6c4b38a931bca2bf2774c117022a3ba47088b1b04ea2c12708c061055a2b6c6fe83cd03fe2b0c59a8181031608c455680271c223bae1e38b3c9c23012c04b80890afa191c1e885531c222cb2774cee308520f34773cb1304ea2bf2771c4291dc60f34772c3d116513b8e1568115078e10a403083cd1dc3012c56a8b331bfa025c0ff835b157a062c1188aa90ef3022401387789dbf2d242068a629dbb2b3c5288adb15c2103429c89609db70f0459e4ed987822d0274fcb1b162e10a474f4ed795b62b5c21483c115a93b5615689d69da7001402b4ed19bf62b2a767cdfd15953b3621489de9d97297c2148a5a9d932d242148dc69d8f19042ab48599ce22162762cb0f16360f242148b12964337dc2148ada90b32b3c1178b2088a7383c22988a1023e029442c44539cd60ab45288adb0a7210342294ec3951204b451c4ec1804e015a75fc35b00ad3af61ce83e09d77012c01080589d73228444984291d6f103452d4eb582f636445414eb3944e28bc2148eb189460e5a757cdfd13a139c61168e709d5b00a41aa80569d5711746c94ea99bf62c12753c22d055a0034007811f071e07e2752c40d0a72224a751c3611c73012c71c4ea1881a1dd274fc3c116253a7600180589d370b74156874c9d3339dc1138ace8c6b383c31a8a6c9d2f092c0fd4e959d2a08cc11a8ab89d2b2b1c1188b209c4f389c59a4e93959e2b5429c842913193a4624582e49d1f10a44ed4e8d8946226a6eecddd03753a2e0fc8e630b71161e13785869d13061c156820103e521164228e87858a0b24450481d903a232c16588669d0b112c4324e7f809639fa741c45708a93a0654e8e7f804e015273ecae1041e2aba73dc5270a46018c0328a8915aa37dc1e0840d08ce2b5c22e86ce9cf3012c7014e77845a088c5724e7588ba10344474de78096379a739c023004a285c7188a369ce308d45704e6f85ba091270fc45d07cd161e118856b809615ac30e85b50372002c00185868ad7012c2b5858f1c3d133e26781bc908b211416388069bcf379c2bd4e6d95ca09bc5294597814a057c03182ad04de046472888e50b2d16f630e85bc9bdb2a846f68ac89cd739ac541420f8316083a735c2ad15c1179e32085e69cd317742f94e67842207ea732ce3f0111398e323857d0111364e04483e71b2615ea730cac9055a2b92107c20f03f9397e42982cb1379397628184fb0dfd28d6025808b1cb928260118025146a28242c28a3a9cbb01ac02b8e5b965e) (q (ReplayFast.packedGroup 6 0x128c456848b0e6d11261c9807b07a62784088822f079601840258115011215fc32085ed0b621cdc0c3848b1dde06fc2248b12822301ec1e98393022239346fe8007159d393603d83d3078a148c292811109ea0d6c4f083cf021e140c27d849d1106285408a88af091622dc55948af9c9a22ba50ace3b14293a0626d87669c7708a41198ab29107012c0298ac91562122c71d4111872604446fe8ed1159d04461c9807b07a627841e583cf078a0184025850309f612747408883110204447338acf15620b9c1198eff153e1582088c393143e0444173815714252206293852500ce0e841dd888091072b540f88b1303f6393416a824d115d2206441888509862202740c39300f6018408a81131d0218140888e67159e0b541718aca822301ec1e989e1079628640888a169d0301ec1e989e107962b5455e811184660442302c023074201b42b886470c0a3a0a1c9c07b0726025c7408f169e330f3c5484f17878a0f3c5954e8180f60f2c740473596662d0425187349e2b0f145754f11878a3c0e5148e6715ad3b065708e67145d3a061c980970116025403d804b078a3be45998aeb14520be47338ad70082191c2f58e811d820d02740c097139b0d8459f40418b2a16e42fa80408e6b0ce428184fb0e6a2afa1c9c07b07963a04116816100f6018402580890afa191c2ca85b90bea0e4c4e680411e2927361c9807b13930f3c1e98b3087273a04116806102c2012c044857d0c8e16542dc85f51e22010403d83c516660d6c0308161009602242bf86410bda15ec322856503ee3c0c77841f780963b4a0c2c45707cd0106156822d02c2018475384a3072607e40fb839d001606141008119025601a44e489cd008201f2788c07b1e220f4c59c4f119d0208b40308161009602242be86470b7215ec32286030aca0ab403d8ef906b63a0c1ce838d07423aec0fb820107a601e45174ef9878a0f4c5a04e8386b63a0c1f04e8180f60f2c77c823502c201ec030804b011215fc32085ed1d0237f456a8f011e1337f41e28ad71e123bba740cef900f63c2c7408f109e2b0f3c5944f119e2201ea789c3cf15753c461e789d89d0308d40b08a1580c2012c0448a15154f15ec3228565009607fc0c58e80942b012c24581ff02e706046ee411180c2012c044807b041e399c0fd81ff0402060408883cf165215f432385530af619142b7806100962a9c511802702e50446030804b011215f432385530af619142b78a15004e3c3455e8a1705f20442786c04b1d3d28562be86470aa615ec322856f00c2012c5548a1505f2008c088c11100d53c2e11a806102c2012c044857f0c8217b456a8ab11dfe3c061e78ad29dff122c77783c515ad3be603d83d315c237f41618e9502c2018402580890af619142b28e37079e2cc271bce3706b60f145a04e37809601640118027145e38dc5574ee78af619142b28e7f1cf915ae137856a9dc3089c1188ab29db70f1c7704ed984de1dd217acb4905ea08bc030804b1d53061c74fc48b1bb92c8674f806102c20ab45904e9f812e3b6a45bc5230a4a0f5c26d84f5116e3a3e26188b296430f245908b49165a08bc02580890af619142bf86410bda15f432385b90c060f0459e8e8f1de212145a24e8f845e0bcc007839b03f20e7478584bf07c52c861e48b2d06b63b6a448cac31692140c27d8b2d0e6b12741c5c48b11590bd65618ea9000d0b4677382d480f701ec4ef41738e7601ac1c581118222004203dc07b1d1e0bd444882d102e6024c04b8e9f1e0e001a0b9c2f500f63a3c44882d113c208bc0b18061009602242bd857f0b061914320861d0c0617b431c8173000e2b947628e9f09971cd426d8e43099505ce03d806102c60bd4747889105a22784117804b011215fc32085ed0af6191430183c102e62c841e083c90a4e148c78888b51df2390e025835b1c7212f476c4e3986b6012c7214173878201840b1822f022605cc590cb171bf62bfa0b9c04b011215ec32285a707922c8402580890af619142d386030afe19042f6817306b638e475e8ed987ce0f8c221839d067e0bcc1cd4ebd89f6148c25e891513ae270c4a78dfb083614720b9c3c1088a3c4458b82d51e0e0b6c0b942d182c6018415683c905a2025c76c85391d7a025c1e083c916563b062428b3e9d7b140c27d8efe85a308b41684e439de20d0c17984431d7a0e6a2edc4dd16990b4602580890b06187431c83c90a4614941e082d10a7222d42ed84bd09de22da2edc4cd09aa3c02168c3c1009602242c086370bb615fc32085ed0af61914301856507922cc45a0873506b60b441368e390906071c0c48ec1155d38e61ad8e3891233a3c4488e430126025404b8e9f1e1a3c1e1e082e71529390e17a807b11223a3c1e48e431e0e01840b189e1045e012c044857f0c8216c4748807f15713c1e03f8b0e9c8701ec030816305ea22444f0822f009602242bf86410b6217b42bd86450c0613ec74783c90a06127429385230782390c7888f07116222d425e8f131df32c3c1738a9108ce3be2789c35b0916387c55c82e7150d3c1e0308163045e012c04481131e0e1cda788c3c90e6a3c3e58782d505c62bea721ce4316553c1e2bd86450b4e3c1c590cb0f16420b9c22e8a908e6f2ae439b82d49e0f15fc32085b1045e012c0c3848b037e11244eb4e43845e012c55f8b17030e) (ReplayFast.packedGroup 6 0x2adc1e980e505aa0b8c58280e5079a0b54171806105e608ac2f98afd05f2156c77745f389061224269824d03f62b722adc2d505c601ec03085eb0c8e17d41c883a11596399c50e42f386b60b64136804b011215ec2bf86450c82180c2f685b105e63bc400781be85e70b9c241848909a62a6426a8e1e81cb275c17980e500f6140c27d83c5079e0f4c1e58ef91e2e2afc599849d0916262444c898d09460b1c25f8f0b118e262c12681fa85e70584072807b00c2012c1798e95011215ec32285650ab628241e18b3d168214e445082ad15ae083c73f8aaa8ab701ec28184fb067212742ad8ac3158e14e4384898c8ab70584030804b011215fc32085b100f627842458899131a0ab4165853915b6156c0df42f382c20394030804b079a0f1c1e88b33157e2cac17c8231011215fc32085ed03ee27341a041f789122cfa072c1f71572039403d8061079e0f4c1e58b0f13c22c4c24582f91dde0bcc2f583958c8e17d20fbc16101ca01ec030804b079e0f4c1e58e95011215ec2be86450c8e180c2fa81f715762af456382f90be63a0a0fbc06102c2012c044857d0c8e17d42dc857b0c8a15bc1e583cf00f607dc1ad89c9165221e41ca83910946001447141f780c2058402580890afa191c2fa85b90af619142b283d3079e0f2c03d89cf165221e40fb8390939f01840b0804b011215f432385950af619142b2807b124201840b0804b01123c147734921855a1146772811e869b012c044857b0c8a159402c80031bb9039607289d685e73ac41c88acf0742399c50f40e581ca01ec030804b02c2248474a80890afa160432386370bea186c50483c9142e28dc179834d055a3ac4450853916690d361eb85270a4a0d3429c845107b20e444928df71cce0eea1a6cb3515b60e4473383a114590bce072804b00f6248403081611d2a022450489cf142e0d342bf86410b620bcc007834b090606ea51bc57d0c8e16e42ca816100c2371c7738ea71645285e1e4857d0c8e17d41eb807b0a46149450b8b23146e14e44c98901068e263425e84ef132928de0b0807b00c228da591c57d0c8e17d42ca816100f601846e38ee707220ab41ce839f074204745938a2f02562b060218076946f3a7459a8eb115b5285e2bd86450aca07da504c07b0a0613ec5968b31093a14e44508993131a0ab425e8ad31d2e2652490c16100c20f341e88b29157608c4044857b0afa1914323856f0b2a16e42fa88790722001475388e395a6399c0fd8a23040201ba43cc23100c20e741cf83a11646288c733804315a63a2403c45f39d620e84229cab11cce285a148c739158d03961ad833900f60184025850309f6039458d8ab902c60a444f08e95093a122c044898d131215ec2bf84bf0c8a190430185ed07ce111c1a1429180f6018402583cd16260be41488eef0727122458e42918bd617b432386410bea15fc1c88089074208ac074ca1f1cce2b3a072c35b046e0184025816105223a54044857b0afa15fc32286470c8215942ca85ed0be6114c07480e500ae00140128ef1148e122c51b40e980f6043c02585290a4e141c27d839301c609f40748057029e009c504445380c2058402580890b0218dc30d857d0c8e165403d810f08a63b7c74e81ff081a06047868a4e8be715fc32085ed0af619142b2835b00963932148c16100c2012c14885f310f202241188ac3081a101c52780ef158121e62f98291079a05841ad833907ae01ec02580530af615f42bf86450c8e19042b286030b2a17b40888ef10906134c26a83e714c203bc02b8385000221e448084471c2117ce1e6816106b6018402588bb011208b41188edb15620be473381fb067e285c10085f30742238c39d48bb809615f42bf86470c8216542f68111067d0a461e6816107ae01ec030804b0a4e148c29284670522022411682311db62b0c5588a871cce11741dd8a1707422482148c3cd06b60ce41eb807b0096014c28384fb0afa15fc32386410b2a17b4088833f1de229841c98ec301c60e1413e829110f2240416388ba94c329842448ac3081a293a530cb45081a2982761c50709f60e4c07180f504f90e4e0b080610032027c05381ff023e046c1568ec28223058403d8061001a0be408f82ad1db501ee03d83930222024c04a80970eee3c541738ed1878a2a5275ec0891c320372726ced3067d1dde1e28b168e6f043c0ab8857151e112613c82d8822f0f141738b1682230e4c03d83cf07a60444587807f072601ec1e78f0f02230e4c03d83d3078a044458b807f072601ec1e28111162e0b541718afe82230e4c03d83d3022e044400389d6822301ec1e983c50a46149408b84f513c20444117835b07960f3c030810f0096140c27d849d0892128c0c28089022a22bc45a84c1116511260258ae903e21dda0c2c57f0c8217b42bd86450c060d6c777848b1566115426d8184822f0e4c03d83cb0892045c5898dfb15f9045e08b807b07a6278408883cf078a148c29284a3116a1cdc45684c109de22ca39bc50309f6124a08bc44900f60f2c1c98113022e1cdc58982d905aa0b9c136827905b62a4c4b38a5a8e6f01841c9807b07a62784088822f00960454044857f0c8217b42bd86450c0611241ad8eef08aa115c1f384c11d7911261c9807b02220f2c224873716260b541718afc8e6f01ec1e984fb079e140c24e839313c2)))) (q (q (ReplayFast.packedGroup 6 0x45e71d89e080b3149429480e5021e0f5c1ad803f022e07ec0ff818b0442007419c8061009602242bd86450aca180c02c827507aa285471b427586b60ce41cd839d075e0f8c26d8eac822f0ce427d8503093a148c29284f511062b8202ccab31bda2bcc0c18f0c807f0d6c072804b07a600fc04381630ab62b0c57782d505b20b6c13680591dda2b6a02cc1ff03f606041008df0807f0f4c0728061009600fc16c826d00b22b0c57782250112376c17a405981ca01640f38117048f386c1158ab2822f016401f82d904da0b5416d83cd06b60394030804b011215fc32085ed0b62045c1218ef71579090e030804b011215fc32085ed0afa191c2fa857b0c8a180c1ad807b05f23bbc1cb848309a6090c26a81ed07ce115c4ab411780962ba417c833f15c6103413a8a5280b300fc16a82db079a0d6c07280610096045c0ff81fb0302062c10082f50a9e089455e8a9d004e01642b285690c8a19042f485c91dde091c2418e448a9f0394030804b15d237b417c802700b2159432285e90a9e0cfc008840d080e028c5298aed01d628ea17ac35b05aa0b6c08b81fb0402012c044857f0c8216c46e882f385b209b47148ab2822f012c5648ab1044a02241a68ee90af500fe1e9835b00c200fc5618b1b04623bd41a6403f879a0d6c07280610096045c01f81ff03160bcc55c8ae5154a08943bc42f387ae0394030804b0a461494770811181120444241824d89f2134a08bc3cd06b60394030804b1cee02242bd81110c8a120c30184d309aa0f9c1f182f3073a2c4c57283a1073e1d9c50f8eb9161900fe1e680e500f601840258ac9159e2ac41138089069a15ec2be88bb09061914323840d080e134c2b285c50b2a294456c84d500b209047618023004a080450c803f14710396072824d05ea058439b82e7022e156a17ac24d01ca37f417a8a9905b209b413c8061009613142f9822f011215fc320858b15f60f0c4e64afb8096394452e4a9985ea09340728dfd146f01ec50bcf17072a13142f9898311c60d0a4c1cb1707862c3a471c2ad0a7222822f9c39516820f0c59844c595ae0f0c5694395878e0f4459542f58be6039416c827904da0b9c1268dfd00f6018402588e313c2260c26282f5078a0f2c56b8b33045e0e524c1c5f301ca0b6413c824d1bfa01ec030804b14ba29441e0822f14b60e560448983072a15f2262c061014a10344ae8961098a1dd2471c0610a4e148c1e983c70e12119c56b8a5d12ae0294206895d03de1dd22f9c24d01ca37f4030804b0be61c2442c808911c6277658b83c51635238e2be86470bea093438480e51bfa01ec03088e305a20f141e58ef913062cca384c3d31dd517ce12680e51bfa01ec030804b0e122164044857d0c8e17d42f98acf139f2c5c4f083c113062c4a2f9c07b0be60ab4450853913c11c261e389dc86872cb456d8b4907920ab47468b3485a301ec0308b4915b62c844c18b34849b03946fe82d105860b9c16c8dfb0e6e09b413c824d06861c244f049cd9ca22962384c06100962b2c11780890afe19042c58e5114a90d0e1e88afa849b0b4407282d904f20b5416d82c305ce1cdc6fd8dfd00f60184025824d13c20d0c17a83cb0e1208bc044857b0afa191432385a70bea115422b898302ea2a4a4c1c2f91d61037e19f800d05f2037c52d470981ca37ec76742f585ea2b6a1a1c35b00f6018402584410e1208bc044857f0c8217b470e8342849b0b440728dfb07a62c1416880e505b209e41e983d705ce148c293846705861cdc6fe807b00c2012c384824d0112255c0f7899312fe111c4ae495791422254223888c849b0f3416880e505b209e416182e70e6e012c2bf86410b16093452d80a51243103406e424d8afe19042f6857d0c8e17d42bd86450aca0d6c16880e505b209e416a807b00c2012c17c8eef067e0e44241840d073a0e842698ebb1416093403c470987ae148c29384671512294422e840d12ad0b4638482d102c2156c1e78b0e85a3275c0728dfd05a22164030804b01121c241eb807b0a46149451b88c712420ab444d88a1097e13bc44e49219e022b6a463cdfd0a72228415689d08e1303943848161118d1c260728dfd05a2216438448e39bfa2b6c1e5857f0c8217b46fe8ee71e122b52384c0e50e12231e0e78af6868725741a184c312c11c26030804b011215f432385950af619142b2835b00f624842f942d187a60f442ad82d113b1156e0b0816316350b46030804b0ab6022416885f3045a2bda2f9c0e51bfa0b44565455b85a20d6c1e683d301ca37f42bd81110c8a120c30184d309aa0f9c58283cd06b62b2c57b82f380f622ec156844711410b460e780e4822315fc32085ed0afa191c2ca8eef1de204445894233879e2cd2072c0e505ce08cc16881571da2156a168c23301ca0b5417185f315f60f0c57f423381ca0b9c384823302ae3c642ad42338e12039417989e105aa0b8c55b82d505c608cc1e78afa846721e41eb82d904da0b9c293852308ce08cc168487985aa0b8c1738a8c84670184025823300f611744c1897f0986133a384c0e505aa0b8c17385f302ae2a322f9c2f301ca278416a82e3156e039416c826d00c2012c119848b099d0bce07282d505c60f1c1798afe899f133c04442f381ca0b9c1e9855b07a20b5417182f315f5156e0b18157152d0bce07282d505c6) (q (ReplayFast.packedGroup 6 0xbd42a789e107822c4c25183c30b672ae44f0850309f61274587848b1311153e006807b072a0ab404b82d1012a022c17a81e70a9d15a656387391661153e450889b0a0613ec1e18a17093a22642618290872b01ec0068095012e0b441ca8f1515ca2bcc5648aef1bfa14e4559854f0c6626322a7c00d012a0e541688ac91bfa370a1cac07b001a0254045809705a20bd428184fb1d823c4407483951bfa2b6c1e083c3142e2b7424984851d250e56006808b08a6025c78882d11d8201ec00680950116025c16882f50a0613ec1e1849d1412122c4c683950a720d845a243959312263447e84bf07da0bca17acaeb162e2d0478182ad11c6226c59e84a30b650b461e3800d012e022c04a807b15d62c5c78182ad05a2073c57f42d187a20e5428184fb157e07dc24c8898830b012c6cf411185ba219a072c845103900fe16e881c801b0394006807f001a061401f82d90222088c16883c704da018455f827914ba0e5438480a502be3a82168c1850222088c00682d904da00fc030804b1bb216d430e85830112058c3844111801a061401f83c705b209b416a82db00962b5c6fe81fb03fe2afc1008181044a37c2006c03f00f60bd46fe8a170b92153c01f856900c2012c0c280e505ea37f474c80890afa191c2fa807b139e17242a7803f0ad20184025818501ca0bd46fe8e99011215f432385f50b72165403d82ad023e0474006800b014604ac0f98201040a080c088807b055a228403083c507820b44759853900ea291c0228aae8223228444d85230a4a13d40888b408b933abc17a454f807e15a4030804b030a039417a8dfd1d3202242be86470b7216542a785c9078e2c5a2e4c03f00f60184156811f023a002c051812b03e608041028203078e29145148aab008a01d22a7cdfd078e2b5a1cbc9b7158d0d36025805485eb0d3401f8983069a153c072807b0a4614941cb8ac71e260bd45614397807e15a42a78e95072e0d3401f8a36872f0e5c0c2434d807e15a4030804b0a9e3a54044857f0c8216c42be86470b7216542bd86450aca061419c834d0b920ab455c8e9113c1172627d8503093a01ec030889b1142047c08e88990016028c09584c303e6291c7568201040a011c03a8a2e869b13ec2a785030672127474a803f0ad2061403d806100960d3455c8acf13c2122c4c48ddd131a060425f859183fa08043b3434d807e153c2b4806100963a54044834d154e2ac21a6c07b01ca00fc2a7834d09f6140c19c849d0ad201840258e95011215f432385f5030a0f141e08591072f07fc1cb81fa8b232b84168848b1d250d3627d8503067212742918525157e13d45a0848b069a262a2a7c03f0a9e0e522b4c1610eee156a2a7c54f078e039473b803f00c2012c55f8b17030e05840fb8ddc8a9f0f1c0c2803f157e2b5c58b823103fe07ec0b08397830208042b442f58a7213c44c9850309f6265425e8243892a26320c2c0e513a5037e156826f100d00fe072839700fe06141eb80e50a4614941cb84f5007e01ec06f8dfd10b20bd40b0824285eb27845878acf09b60f2417a424380c2012c044857d0c8e17d42dc85950af619142b28dfd07ae03942918525072e13d401f807b021e153c1e78343118e090a2a7cb3115a6136c156889c81bf06141eb80e50a4614941cb84f5007e01ec06f83cf0ab601ec01f839707ae0394291852509ea061406f83c91d2a0184025854f13c22c4c26d898f0ece128c10081fb159d153e03d803f072e0f5c07285230a4a13d406f83cf0a9e07fc0fd8181040215a45638451158515a6030804b011215fc32085b100f6374474381b88a9f018402580890afa191c2fa85b90b2a15ec322856507ae03942918525072e13d401f807b021e0d0c22882439b8e2b847358ea7048622741ed839088a3136c29c899481bf140c27d8b31093a037a0c2c3d701ca148c292839709ea00fc03d8ae515ce2bcc0c280e51bfa2acc11a816100f6018402583cf03fe2bbc0c085391bba264c25e899488930f445734397807e0f444ec434d8ea2262206fc4db05e5016629c848b131900fe1eb80e500f6148c292803f1bfa016400384f5030a037c0b0855b13c22b3c1e584db05eb2c4c251898e81bf01ec072803f1bfa0164003885906b6018402580890af615f42bf86450c8e19042b285950bda037c76a824380f601840258450830b3984579889b1142044625f889c81bf0f5c291852509ea2b3c5648ae109b626544c7853909862b6c77783cb15a9016601f83d300b2156c2248e1480b30f341e9803f1bfa0d6c072807b0096016416a82d905b609b413982790222037c111811712ba07bc44640df86b60394030804b011215fc32085ed0b16037c08b8b0504863ada08bcaef081a294a088c33915b62b5452882f91c0210342c88e69067d01661e683d701ca018402585230a4a016473b811080b30f3401f8dfd07ae0394030804b0a4614945678ac9044e044201fc35b06720f5c072807b0a0613ec2918525007e13d424e811700b205844f082f309b6061457242f3932a263c261898a830b012c55982f30916157a02cc0e5007e01fc072803f022e0164030804b01120ce427d8503093a0f5c291852509ea0d6c1a682f515862ae456383cb055a06140f888ae869b039408b807b05ea2ae44718ac685eb01841a6848b13c109d657288e315e5) (ReplayFast.packedGroup 6 0x11642068a7d149203d45384027801a05ec02581f7004e29cc2db89e11c661584031822f09462c4c1e48b0f07820f2c17a8b1716360d6c0b3877a8ac3009c2a744c58096298c5708ac702ca09bc6ef8882875b04a404f8dd7001a05ec025806509462ac4528826f01b6163431b85810112024c0458a891bea28620c7c00d1d69009e006817b004e063c6fe85610be613142518739075a2ca22b0c1f71bfa15846eb812900321cdc28184fb0672124a2fbca5112ce2a222b0c00d02f629ec54183c11b21063e0068027068e0b440fb817b1d2a063c2f985611bae04a400c809f03fe131425185f70e730f241e08b2a8bef207417a83c31651158653d83c314ed0d1e006817b078a3be41e58a7b166604a4251801903fe2b5a0c7c4fb03ee140c19c849d004e00340c783c1168229ec55f8b3d0916375c29c8a5d081a25ca0c7c00d05a207dc74a817b0a0e13ec0c78dd702520a1400c809f03fe2074049808b04ea21e42518a931bea289a13ac4fb0a060ce424e8adb0e7217da0c7c00d02f62a0c5348a791b22019473381ff141e06040458f0c804f07dc006850309f609d42b082d1031e37f473880271bae04a400c80a90e6e0d1c1e48492868f120c6fe8e71001a0b4404b83d702f6012c1ea8347111a018c044857b0b06191430e85650c72225c2518e27166e14e426b84cc912f025c0258a47169a00941b98056911b148c29283d709de2b8456d8add0a72135c1b98916831f003413a856105a207dc74a818e8ac300340bd89c9079e0f2c2b084a31651063e04b804b004e375c0948019013e07fc40e8389079237dc55d818f14b12076006817b0096207403180890afe19042c5888309462af41f08a5a9107012c53183e1158d2076025839515622944032826f011238646d04027812e00340bd804b14ee2a0c1e48d9114f2083c73381fb00ca299c50782010112009c1d08e3f00dd17be1ad8097009601ec1ca8a4300c600943bd427589f607dc2f78dd700e204a400c85030672124c39b4071825200640ff809f1bae00340bd8071079609d43a8c16514c6296c1cbc4a314a109d67388097001a05ec02582750e72018c044857f0c82162c1cb804b0916298c1f0c26f01b509d604b804b00f62af41ca818f14b501c66eb850709f60a1419c8503093a04a400c81ff1ce2027c00d812502560d6c04b83d7001a05ec02582d107aa0e6c1ce875104ea3b7403180890af619142b7860307c60f8422b845d12ae07b4038881d097a21e654d8df5145d20764c6844712b51d4600682d11ce2012c56d8ac314be063e031826f031d09d6738835b012e00340bd804b04ea1ce403180890af615fc32286410c0617b41f08e430886298c76c8ac68e732b842458ab084eb0ce427d8503093a39c404b804b0bee018c13a45f795c22ac452885f58a7209bc42a45ef801a272a166c00d150629a4245833909f6140c24e8235012e0f5c02582d107aa29fc29c86fd04eb02242bd857f0c8a190430185ed1c7107de1e382f503ee2c5c00685b714e638cc02583cd07a60f445898b1b161e0be42fa41f783ee0f1c17a800d079a0f4c16885f704ea29ec3848b331bae04a40328a5d013e10344b0888d059a17ba2fbc00d07a60b441e883c705ea012c2b08063045a02242bd86450aca1d4213ac00d07a60b441e681f7078e0bd413a839514f22cd4031822d1bae04a452d809f081a258444685ef85961dd213ac5f71bfa00341e982d1078e0bd402582751bae04a400c809f0e6e120c777807b0bde08b431b8adb14a2163449047378a0e13ec0e381cf04fd09d62fb8dfd001a0f4c16883c705ea29b4116827500f60e741cf83a1090629d450784d30086092c03c45f7801a0f4c16883cd078e0bd42fb8abd072a29e459a823100c61cda2fbc00d07a60b442fb8dd7025200640ff8739045a1de61188ab08e730be4032835b078e0bd4025807b011215fc32085ed14c20cfa2fbc00d07a60b441e382f514d208c403d8489150107de1e382f503ee2c5c00685b714e638cc0bd804b079a0f4c1e88b13163617dc58741f7878e07dc17ac00d0126022c04b8a95145237d453d41f7801a0f4c16883d1079a07dc1168063078e012c044857b0afe191432085650b161d4417a8a7b0e12375c094873914b91d46006804b14ee04a4054872914810bd6006804b05ea29e459a8dd70252296c39cc09f12411cde6eb812914b6027c2e4c26f1d4107de1e385c903ee37f456b800d14da375c5288129015228e4012817b00960f341e983d1072a2b6c2b085f7871e17d61ad840d00ae0cfc2f4c5f70ac9153e0068a731c562b3a0fbc5c9001a0f341e983d10a9e15841ca82d1046207da2e4c08b012e3c0a0fbc065001a012c044857f0c8217b417a8a7b0e1207dc6eb834514b915860068a771c562b4a2a7c00d14d238ac5584395801a29e47158ad485eb00340bd838d04e90b460b2816914be375c53f427580ca0d6c025807b0112120c2bd84d30c8a1354447407b809601942b08eee801b003404a809700f609d457583c700fd09d603d800d012621e203dc00d012e025403d82d1072a0bd478a827515dd0bd61ca807b001a0254045809705a20bd428184fb0782153c4f08b130786260c2518b1d092612144c4454f872a0ab403d854f0a0614940e4847b112d153e1ca807b001a0254045809705a2))) (q (q (ReplayFast.packedGroup 6 0x24c04b80711e0e07da0dec055022f009c041c021079a01fa02ac021001a05ec02a8dfd05aa0b6416d826d04f2020c17a8ee300e2049409481f70256027c17383c70bee037625189e08107008402a82d904f209cc16a8dfd0a52148c06e8117024a383409581bd000e0bc46fa83c71b82020c006817b14762b2450d844915d600940f5835b146906f608b802100a60b9c6ea4117804200340bd818f14da088c0f78a6f05ce0f1c53d8a651492149c29183d307a229fc2338e7514ed037602a804b01ba04a404f81170112018c0328394822f008416c826d009615fc320858b01b6008416c8273001a07d207ac129013e049409580211c1a0b6413c826d05aa0b6c6fe804b05ce17dc0318deb011228cc0128de681bb008402a807b85b209cc0068a7080ab008428384fb00aa01c46eb81f705aa0b64171828080e302540498021001a232453240558042141c27d805505aa0b6416d826d00e2375c0928129033e0a040958019013e0b8c0ff82470bed01c601082d5001a29a4112874914dd015602a8129013e0064092812b1bae008402582d505b2067c0ff82db04da17dc03180890af615fc32286410b4e162c0b780db14950156013800d14de29a40068a7900ca008402580891bde15fc53686410b62156416c40278042003428384fb05aa0b6417181e905010086006804b004e00845398ae50b6e375c09481f70032006c04f805516260f241cd8b0f079a0f041e5839d0a9e07fc42c89e11636018c0b381bd0111015600680210b6e29cc01381f71c6605ec0328055157237f4567833f0946278473c816707a62c6a02ac065001a00842db8a73025202a451f81250256009c0fb8e3315a2159c323857100aa059c0ac8b1b151e1ddc6fa8a1f074201b202ac02700422b940068a73025202a451f81f715a21594322857b044a019402580888043009c006802100aa37f419f83cd00e20f241c4800d0096148c292807b1b8e389453b8df7012a04a4031801b07360f041e5839d01122cac27a8e270af6136c22885390c8a25dc301844307c901ee02580dd00f6049409481f70036027c054839b07820f2c1ce80f5022e06f4044806300be294456d8a191bea39ea0dec04b0af615fc32286410c06162c0de8a5d12422cf20dec35b09b60f8a08bc04b15c2291c5a08063004a209207ac12b001a05ec5778a53022e28ec5648af315d614e4752802500c60d6c0f68a350eca01cc50d407b801a012c03d40dd801a012c6eb807b94de383c04a80890af615fc2c186450c82187430185ed0c7200345418a6f012a148c29283c1079629ec27a8a7f0996114202ac021001a0154038c3cb05a101560138ee100420f241c4800d00aa389453b8abb012a375c1f34055804e00841e6850709f601546eb828500e20f041e58a5d157e2d0459e826f0a72103441f40559dc20f341c4800d00962a0c5378a690aaa025431a800d15060e242aa8a69079213ec281849d07820f2c2b58a7b059a1b6a010c00d02f601ec0108dfd031e375c3a8807b004237f40c781290152009c0fb8e71009601545218ad5004a018c701405580f600846fe818f025202a401381f71ce2012c0328089001a05ec6fe804b0af619142b2805509461ca451c40558af619142b2804b1be5008606e807b004e003474a80211bae01540b282d1079e296202ac02700f6037474a802103ee375c126807b1d2a009c06e80211bae141c27d828501ea07ec0328129013e07dc6eb804b011215ec2bf86450c8215942c58883059e06f47398054837b019402580890afe19042d8857b0c8a17142b78201001a05ec1208dd1097a21146ee81bd071a000c0c1826f00de29341098a0a859f012c52983e1156503d6094809f1bae0eb42624021801a2a0c0c78a6f14f229dc534806500420f3c1684021812a00340bd804b011215ec2bf86450c8215942d88021149209bc26781b9097a06042c84021812a003401080a715a228c2010c00d009639fc02a8a67004200a40c5801f05f629d206ec07b004e00340bd82cf1bfa063c6eb81f70bde1d440c78129015239c402580dd01ea2b545218063004a02242bd86450aca158402b40f59ce2012c03280890af619142d38565001a05ec09480a9024a04ac1e2834701ea1814251887905ba05ba06ec18f0252027c6eb800d02f6012c2f98065011215fc320858b072e1cdc2518edf01b91cde025892115b50e5e1cb8a628be7012c56a8a5b166a018c2068ebc8bdf2ba456484a315e50b3e03d8027001a3a5416785ef05a201c41a345ef804e01ec74a82cf0252027c00c8dd703ee07fc40e42cf867213ec281849d001a148c2928a8314de29e4534848b0bde0b441e284f514f622bc26d82cf137917be2458065001a29bc04a8ea3150115ae006804b03fe06046ee81bb05a2157c2b0c35b068d0f9e2b58a58849b2af42b58a5a83ef024c04a8e231bc901ee013800d00960f1c1e983d105ea0b4403d8129003202a40ff833f03ee2ca45208065004a380a0fbc02700f604a400c81ff067e02a400683d305a20f1c0fb848304990cfe73b8e99159109362f78b3f15ae2bac0318ef283ef148c292824c81eb0bd40258a3915ae009475f407b801a0f4c16883c705ea0f440258a6f14f229ec53f8a77044e019403d835b05f20224241857b0afe134c322864109aa180c2f683e7067e) (ReplayFast.packedGroup 6 0x382c00689fd01be0f1402c411589f6382c01081ff003207ec1008e67041e141c0f583c5022a067a0fbc7130e1e0b1c38841eb80e200840ff818500b313ec281849d001a27bc50289fb0ed201645004071804207fc733800d0a4e141c27d8525078e0eec1e983d100e229fc53b8a7314f227a45348a7b141e06141d08285149209bc206882c80e300841e883d30a4a149c73383c7077607fc0f3800d00e227e45898b1701d22c6c5878185074210a452b840d123901c60308071078e00840fd820103fe399c1078e0b07a6067c0c281eb157a296c5948b33144e2cd4118826f014a07d620680910ee907ae1e984fb0a0e0a1470580611cce0f1c0ff818103f6080410781bd014a07ac21481ef849203920f5cb3d165a2ab451681e985f200b41d0809100de00447638572837b149429383bb1d96297450583a110fe2494165882e833f003406f89fc830b006428384fb022b076c13e80e281bf00344f789ff13da278c118802d0742024406ece6500dd008628184fb004201c475a81610ab62c4c55c8acf13c20f3c251849d161e16cc2458115115901c60388a7307a60b42038c3d30ab50086707800d004201c475a89d101be047c28384fb050a0ab406e8abd14b62ce413788130a7208ca06ec3390a0e13ec14281850a0e13ec1428339079e03740c7834301ca238c1748b08831f10a4765826f158506161568807101e10a425189c91691037e00680df023f06144fc40df89f601c4281849d13a23ad42838021050a0ab406f8abd14b62ce40f8826f1019037e4e880711d6a141c27d8021050a009c707811f078a037a07ac70f05921c5206fc2ad01ea037c27d8503093a063c56384a30b8e2adc174886e831f09bc52c8a63072e0e2a07ac2ad1c16037c07a8ac7157e067c54340f59c16061c1378a4b14ba0e5c04d8e8a81bf13ec281849d101e2034251856880e3272c010807107a2141c27d8285004e383c1e980df01ea06160ed8af681eb0f4c1e382ad01ea063c7658185157a2ca459a826f081a20120c7c0e502fa063a0c2cecb08522b0c596826f100a102c0808b4281eb382c293852308ce063c7658185014a2af45948b3501ea17220c7c80712ae2b0c1378a5e830b10a47658ac3152e1c24052826f0136381a06fc50709f60a1400689ef13ce27e43b480de80e3141c27d8285159e2b545588a5104de0f4452883d315a62b6c20684291071008601080711d69021e5a485270a46021a08fc2ad023e128c45a85391121047e27d8503093a2cc45a48429023d021e2338185168101c60108071010e03b40388021004e383c06e83cf078a382c0c78abd165203d47548b38831f13ec01085031c1e01c404380dd079e12741e28441004e063c55c8b0f13c2122c25185b3115a044c7258732831f0ab40c787350479063e15684fb0a061274705818f0946010445686470afa022404d8a8709162a420c7cac71536061c04d80890afa191c2ca85b903e608046e481190146039c52340dd81ba0ce41e1818f16262cd459c82ad0a723bea0c7c5230a4e119c013818f16362b0c5a48a97167a013c0cfc09b1cc601020c7c429142e061454789e108ba128c4bf4185855a238c44a845d153503761ea83d701ba2c4c59a8b39055a14e477e40dd81ba2c6c5a482ad0946224206ec4fb0a0612742148a17023e03742d9411f855a238c1488898810f003428184fb13de27e44fe8a05055a128c44d8769079e12741c589fa8043021c01041178932134a043c0ed010b00344e34021878e009c0428a7b14ca026c0104085878e01c401383d30042021407a8087152e026c38440f59666026c5494087855a148c29384670852255a042cb1701362a3a040c00d13d6026c4ff4071801a27c40ed8aca804f009c116822b1571009e3bc8ace80430f4470583d3078e383c0068089004201c40138081010727a40ed8a7081030f4470580890afe19042d883d300fe2ae4587839305c901fe136800d01ca1da40ed8afd08522c12013c3d11c1602242bf86410b62009c3c48a68804f0f4470580890afe19042d883d30a0e13ec013827d1bb22ae455e8ac30852039203dc07b03e5009e1e88e0b011215fc32085b10afa191c2ca83d3001a009c156807b03b606e44f7407b8016061c08f8abd08522b0a038c24f00ab39742694027801a076c4fc40218b0218dc30d857d0c8e16545678ad514da2b4c56b8adb151210a422e844f080e3b0c56c400d8042015401382d505b20b6c1368279001a01c41738857079601ea038c083001b00840388dc1004e0084006800705b20f4c13c805514a6059c577400d80e2008401382d904f209b416a82db1bfa0b9c006807b07a62782038c021004e0b6413c8dfd00aa385c1e9818e804f045c03880270042020403f400d80aa00340bd8a9f09463812040c0211bae0b5416c819f05b609b41e9807b8252027c092812b1bae015403d896702ce2a5a03dca4b02ba297a038c02700aa02040438021001a012c5348a6f00e207ec0ff820105aa0b640c08df880e3003453c80550102021c010818f14da0b5416c82db04da061404284d50b6a134c30e83c707a2120c2f88a7b1dde29da02ac02100aa06f403883cd000d01c6010805500e206f416c827904da0b5416d8dfd05ce01ec092812901ea04ac04f83cd0bee08bc4f0407b804201ec0de40718042)) (q (ReplayFast.packedGroup 6 0x3fc5384021807e29a40278a7900ca00845398ee114de05ec532815b05ba026402083d31d6a2a0c044857b0c8a17146e88e6f040212f40b981fc8083008401f8a730a4614a41778a691dc229bc532809914f201940ad804f011215ec32286030b8a0b740208e6f078e2a0c26c8a80808329fc532809914f205ec293852314f6119c22e88c5071a0f9426e8a80807f275c4ea803f001a010407f89ee80830084052803f00f60f14291852509ea010404189d301e2140c27d84950efa0f3c36e818481e3140c27d84950efa237a02cc059058e20d2041c083161101062918525078a13d4770816100c214a428184fb05b60bac02089d3092a1df40788551157e09142e5861d0b06045c46c40f1851e03c44de83cf0db903c607882cb1d1e22ba078c85309861dc2074c00d13e227fc15684a30ead010616d83c5001a28145798ac71682076404e8aaf0082080c0788ae080f70294010807b16722cd429c8b3915d22af428184fb0a46149408e407b822a00fc052802101d201ec0888ac30a0613ec291852509e212545a284d9090e237c0c2c8af058e26f2088c50309f6148c292811082a300344f8876911c62802074c00d140a03a45a44115814a008428184fb0a46149408a8abd15d22ce459a8539023b13c424a8b3709b2121c4de41158a46008429482eb007e029428184fb0a4a020c08a8ac3022313c424a8110822b020c03d850309f6148c292828f09e212540888b4509b2121c72f88ae822310a429c82f3132612f44c64083801a03fc502407b95e62bbc214853915e62acc28184fb0c66090a038c2030e9d0106563804f1ba100fe01080a51dc20584030803f157a2ba454982dd013204445748a9305ba2ce4291852905de149456a82ad10de21d403d84bf078a13d4438403f8a4614a401082ef014a3b840b08061007e01c40208083150e2a6c02783c503f62a54100809d1d01020e77082dd022a020a08bc3cf1c15020e563850309f6148c29283c5079e13d455f849d0105045604c82dd02c20184088c04f03f608046e840f1809e3be40fd82011ba50106291852900420bbc05280f10a4614a4177804081e3003450289eb0ed2280416e85391195010602089de80e3148c29482ef1dc20584030800d13e62acc579804100e22bba043c04f037501c60278a8b078a0f3c0ff8aeb15ce060404d8e9e8083141c27d80f0807f148c294802105de0294770816100c2140c27d8525022e00fc1e283cf09ea382c24e8087055a01c446c857d0c8e16e4088818700822b1a088c1f909462a6c16e85db10e1021e5708a8915ae0b74041c4db11bd01c639a8b2a807f008405285230a520bbc0418111007e04540888ee1010e01c456141179dc217bc5598ac91cc22bcc34b88b510de14e4164804115de191c2d783cf1bc22b9a052c02107a20f1c28184fb0a46149427c8116807f00fc56184290149020e291852900420bbc558803f010501ee43388751d0a2cd201fc04f0a4614a401082ef1dc205840308111007e0ab408e80a508522a5c04c80890afa191c2ca85b900f6080c55681d916090296291852905de141c27d80a4823b141c27d8aef01e310a4052c0a501e2039201fc5230a520bbc1eb850709f62b245448ed7007e0294078c0f10509045629485270a4a08740a88115055a04740c28429152e3a6c516418590ce1d3c16e8205142504765458a1b15de04bc2148716822b2b2450c8a8915b604bc16e84290e35044600689f113e627ac3b482ad022103a621480ff014b14a428384fb0a4609f417580e4810f013c0b0806101060ab40c380df0afa191c2ca85b903e6080472780870256047408c80a51d95037e06f8aeb152a026404440df8112027404d8a8a810f14a42938e491c9d020e291852708ce2b245448adb15ae0b74214845d118901fe027859680e310a4471808680b3203c403838d10010086010800d0105008603885230a4a01644f0802106720f3c1e18dc31d8a260c2778b1d09ae0bca010c02103ce0164074820f154a00b455c804f00e2278458980611d2a07fc0c08b0f05f2122c03f8a57014a057c00885530c8e15f42f58089068a02444ee407f801a27e4010818503fd01660308071004207ec1008e67041e079c28384fb0a4614940b0805906720f3c1e180df00fe0a146e184ef022a2cdc55e8b391666389c26b84870a7226f208ac5230a4a13bc29383bb037a04540cf818f04de0bcc55f84d71589067e0f58771098612f442d4115958e09bc5a08ec11d920e8441740df801a037c4fe407f804201641e78e670a52149c28384fb0a46076c13e80e701da054c1768e0900fe07da06fc00d13de013c06f405982c2018403880210a0e13ec08a8285033e0f144ed85250a4e399c1dd820f03f608040ff806102c2016427d8503093a382c0c081e703d207bc0f881db156d07c62928527077609bc52e8a0b14b20e84440848b059624aa0f7ce6703ce07ac0f8845303de2afa0f5c1eb108107c62458b2b144607be1d08833098620d20f5c851071a20c20f4c06114c62d047608e7d166202940f4419f8a0e13ec0308161022a0a140388503093a067c55e8a5b167207c42fa8b34833f00840fd807100c2058427d81150a0e0a140cf818f03dd067e27d8503093a067c5638abb15862b1421484851081067e766884110721b7476f8b3080b3) (ReplayFast.packedGroup 6 0x59413780da84f310f429b4275860a0c0c2874273857e098a038c07119cd093627e851a848f094c131424589da13ac29b4233811608ca053c0a701c5090e024832e847f07dc199423d874a01b2119c023069908b66e6888e84372cbc02b4217843614cc10b4213965e0d32107c2fb066507e60c282e083ef0c0417f850e83eb150429041f382a2117a0f8c27b0a020a0a004c065001107be028855e83d7018c72341e9888239ea02cc15900b1076e02f873a837f0dc46ce40578096015a08cc061023106e602781b880df017c037411b80c2046a0dec051068101ae02f806a81b7013406d41bb80ca0e42036c05f00d9067e321860a831f190c2e741878c921682074c64101d106162f285e2830317942ec417b8bca170a0b9c5e50b4905463128622829b189430b414b8c4a18320a2c6250bfd049631285a2823f18fc316411d8c7e17f208ac64d0c5104462ee862681ff187431c40f18c3a16aa072c64701c900462ae801081d3155c00840e58aa60042006c00d1649037e2888db681bb00344f940a5801a27e2044c63f0b7d02160a685350295020625b83b480f714b429a82ea80e3327c1378c4480ab17742fc40278ade19142c94021810a2bf4010808515ed008602a8021024a04e46fa8065021e141c27d8dd7010a09fc0bd8523004e14a417580e901ca0e340388dfd067e2954026816500f607343b98aa3147a2874018808f01b901ee013808515c501c6010810f0a0e13ec6eb808504fe05ec29180270a520bac02a80e90252027c6fa80650a4e1494038807b1dc202041dd83c502020b4428e8a5501b6163431b8581011202940478a1c814b2bbc5768409107901560428af70042009c042808300ca148c29482eb00aa37f40e6833f014a0cfc5718a8d02ca013404c82dd028a3742052c0651bae292c52980f105ba037a02ac0210a0e13ec6eb808504fe148c013852905d6020c08a8dd7021e05ec02a8ee100f601c408885290a4e141c2818525024a04a400c809f015205541328073036611e41d88a5502ca036c70c80a4810b009c0108dd7001a02144fe8b1315d2296c0e981d91dc2013455e8aa904de060c0dc85b50c3a15dc07f8df5024a289c095805f011e0824016806a81ff00840138085001a27f40e98abd03b22aa40c18b131dc2375c52d804d04de06e42d686450b8a141c27d828515d2043c0bd85290a460bbc549809905ba1ff411f81ed040207ec56a4085810a074c0ec80ff1bae01c408781150b6e2ae45478ae5163a2a940ac8099030608940328ddd090e12244f083d1161d0456291852905de375c28384fb050a0194087817b01ca0e3c6eb80711dc203c4094809f015204545438a85146609bc0c180310372045e00888a70b69045609480a9024a04ac0b28ee11bae01c408a809905ba37a208ac071156628ec5508e6d0306378c02c40f19bae292c5298a4d02b6026416e8dd10402080c0fd8a5081d301940928139025637d46eb800d13e6279c6ca89e313ca089c0268165005603a4732806a81d30034100820503f627c206fcdfd00a21aac52c83d1072d029603280de80b3028406d4027801a009c0e781d113e900fe00d8334804f00846eb800d0a0e13ec142803f025200640ff8027023e04a400c81ff024a04e46fa810f02f6375c29385030a4a141402c808300f6075c716847b1cae029408a83c502020f0c1ff80f1022e0ef40748b3914b6289c5548b35040e14e43af41178036004c1be8332822b149c29283bb0229016617481db00b10296094809f021e05ec6eb85270a4a0f1c1dd83d307a20b440408ad514b62ccc5138b351652018c0fa40818102039203dc07b14a9020e00689f480b3039400685270a4a27bc4fe89e713e209bc1c684a300b228141e383ba807f003408f80211c5600fa02ac08301c900fe29180211bae141c27d8285007e076c28d80550a520bb405281171c1a01740838afd1bae043c0bd85290a4e141407483f1024a05541d88403084d045e01f81d703b62bf408b8dd7021e05ec294852701d204940aa807304a1045e29485251c62087c12841118072044208ac0e915f9044629485270ed503c613a8ad281d303941cb838d00b209bc55884a3158d0156010803f078e076c02a824b03f60296294852305da00846eb850709f60a140138afd01ca375c038810f02f6149c2928065071a2b2c52a816500f601641dd8e31156e37642da861d0b06163c04480db014228cc04d8a4481070e3452a807b00b102061c6805880f709bc55b405980b2205a038c04d009e293a01fc10f02f6375c00689ef13fa27ac4f3823102b609bc01f8a05094638ac4f84041803204a201fc065009e00341e38081011215fc32085b1007e06fc0c0818703fe27c201fc00d07a2280c24489fa80430034010803f13d2074c538403f8042003401f80211bfa14a42918525008201ec156807103a6073410c8afd01060f1427c83d3014a148c29283c509f213ec28183cf09262c2457f88b7115d029657885ef15e63c5426b88b281070ab45718b0508521d3c1018aa280e301ec1568041004237f40068083014a01c40e589f480e300344f985290a4a27b410c8070814b00341e98768810700344f989fd0a4614945028151078a13d4074407b9d5e0082020c02103a200340e789f4807f27e40e98af68043008401f800d13d2))))) (q (q (q (ReplayFast.packedGroup 6 0x76a210c06100ca29e41e48a7700c629b46fe8a69079a2a0c28184fb0841127606385908843122c24e82ee874f00740e3420b80ca1b4c6c086de82f70aac29041458b8e019402f81450cd2082c33e83db074e17ec08a8063095219ea0a2c677041619f40bd85310a56019402f84b30cf619ac2e4862f023e051432982f3074e19d41eb84db0b96118c210867e8b97110429d86808b93082c33e806500c6112434045c78cd612cc33b420b895a19da0bdc06500c619ec254863102f6017c031820b0cbe12d433b45c58556146a2b8c5110ae1170e285849880df029c0864003800601ba2dfc43507fd16f624f89a68b77085412845b986b616922dbc5b5121e12f448a45b5898212fc48545a388da124a1afc35f174106fe1af8baf037e2ec21afc35f0b4516ce05b8128861f060c11881b8832306440fe4035806a0d94187456f8a820a8e151851a836f06240e3419d844e027426e8d9281d3010c03a406b826601aa06dc43b08050236015805f01420564019808d0ae615bc47280e91b9a06dc06d40f181e206722d8cd1d1a16128c65f406b841201aa2d2c5a506ce0db46af4147828e14da2c3c1650b0d084e10985a8806704cc046806c804f00cc01345af88760c941a0c3410805166e1ac859a8b4b16946a345ad895a163a2d5c10302a9169e164853c86bf0d7c1b0835b1ae116961b98d4a8b47168c1b883731ac1168e6ad83751abd166e1a98b96893711b423d4497893613f424b44ed89da31940988bd689db04cc0968bc685bf12dc03983be837b0be40dd400f801e2d7c5a7812f16b9003e0078b5302622d92007c133025a2d42001c00f000606f2156c4ad08f10a4e28982930ad5088e1ad83591765086e10d8cb51966121465b421b843635942438d66843712242458d7c83e707cc32a41ef85be06160c2865683d70afc6c6411989da098a043c46d093101be0f78086804f02440b18131085208f4013806e8147086c303406f814604c408d4001855a08140f581190002002c03741eb8b3616642de857503d6000c035406f844601ba27bc3090a1d13ce279852b09ed132605980e281ff03fc26445a1823e185209ac60f0269165e1c183c3070d165620d8dbc8b2710e423345918516113a2c6c4330b19163e23684788b1b1114215432386260c8c00f403f802600fa2c5c2c905c1160e021807c8b03069c135457f8a8a107c28e457d99822fcc1028cd88af7108c1a244df87b6137a2bbc5110a3515c6152856b8a8a146a2b4c17d05e1159e0be82ec8ac312b429b455f887e0eea2aecc15181204bc5da44cd899a03fe07f85ba8ab70e34215455983da0e346628c4104de326a2abc11f0ba915560348bca8aa7075c1784551832a065c2874529846205a4720442d819609aa120c753085901be102806b11a238d2016c09109b600b41d0820900de37fc1204505815e038a227c253057e0992219c615023e12fc25243e7884636920a8c1510ca90d161538d9886870a8c19bc0c704c90c360d382628243033c14e8264815302a409042ef87ce0bbc317863102e6018402f83370cb604dc05d814506861b9c1a2830d0d8d0d0e030814d0dfa01941cb86da866f1bbc19b86e708721bec2a183e70db61bf403080650a321b4427d851308961a1c21986150c32047c0c0844f068614da19bc6c700ca018437e86db072e185408e83e7087a0cdc18643a987fa0d062848478861b0d04032805f080a0c3418d83a90d790f9e37d841f0d8d0d0635986fb07ce150c37385410df20f7c37e83410db61b44308844508260f821f3c3e701761bf4030806500be154437385050d8e10f432d86db072e18640b981368a0b141429445518df614641a285050aa114a6294855189fe0ff436345298a321bea282c5050a521b1a2a7c5410a6d14a619286ee8a4b12b427c4505861a017c03286bd07ce1b1c1d4860102e602ec030805f026e196c19bc0d50cf10cb61968017066d0ebe02183af09eb0bf419744f18a3213f423d43e78d660f9c36344ed8a1611fa1f3c6fd00c2019402f86db07ce10ec21a86bd0dce0f641cb8615023a0e9a1f3c6db0dfa019402f840507fe0d04368814d0c22112c32a861f09da14fc1f386e708aa117c6b68c0107b20ebc35e43e789fe1bec2a1851d0df61bf46c482a907ce1a1a276c6fd09fe1bec20986e70a86362428e868705521aa4275c2c90a7d11862228460899f112c21944cb858e0aca227c6fd00ca018c256844f0df113162a4824f09e10f961f28448894f0adc0d6826a88d3151c29b4465856e14da229c25304cd1146192847e889f1bdc224c4bf094d0f9e16486a887cb04542fd43e18c3e117a1eac31f1b550eb6238801e872f1114217434180c201941a043958a92093c178439388e211bc00f426981aa09a21a1c2bb06861aa41628694872303241ff438f8476082a1c5c0890ba90d1e030806508610d1621a86c68687018403182b30d290d0621886da867f047430a42f5831607f2179c06500be0b9a177c06500c612a437b42e9853609aa173c3dd074d0b96030805f05c705b409a42d18a6614d41da42cf85a2057c16742d185a230dc0b38c7085a305940b0816918710b3e0b1816118a506f60de85e900ad0b3601b8076852312dc1de428f88d214b42324285816a0482141cd991b4a05fa0c6c50f031a007c23781b284f7) (q (ReplayFast.packedGroup 6 0x12b403f854709f21ef421e807107e216ca03fc003095a18a403f852f1b7d01fe25687bd087a000c6df852300e2361403f848108f2100c28584fd0186063203fc7bd00e20c643a780030f7a12b421e877903fa01c403c83f907f605540b585ab032e01fc25d87950f161fec16381f880ff11543b487fa80e312b4195868680071ef42568003093611b40e48071087a1c5437f4071800616b43de83fb07f201c4256849b03aa07240eb81a31ca60cac18c846d0dfe140428a822b027a03bc05c801e80e312b4001849b03ae075404181c9034616b43de832b063211b40fd824f087a11a429b84e7048a12542ff83cf0a2a007c0618697015e0b4c038877b0ea633b2001c4ad049e000c03f848108f207240ea860280ff000c0fd87bd06560c6412784ad04b20b5403f83190656007c14a80e103e2072423d850b09fa09fa03fc471034607040cc40038f7a10f42ac81af00f216cc3de843d095a0d043de83190ab2068c0d7800308221d3a001c7bd06320d2c2ac81af00f207540e481d703f601fc1fc800280ff12b43de824f0ab206bc0d181d703aa020c18c84770a2e19dc29787ab03920b4c0fd812b0a1e097405a80b1032e01fc3bd80708cef19dc00f8d851b5d15663de843d095a120472985b3049e12b423d8471038e14242408e530f7a0b4c0fd843d01920ffc3fe852f0f56065c08180850a0a1564169877b0f2a1cd458c410382061df23fec43d01920ffc2d581550efb04040f0422b810a141408240039a3233fc65e8bef16fe328c1b08489011608ac00147798a9236fa3a9c7790ef9180e28584fd0ea50916256824509ce180a3d5c3c51b351b6e36d88e68b6703240bc8419010a16cc1ff47a58a0a04221cdc38d0735037670980dc8f2f14bc0aa4789895a11ea3a2c2c9058e1d120fcc1f90a7908f60248478805f00bc11e470992be1c244ba477f85fa007a3bec89f0596210a2acc5590efd1da63ea87e10ed21fd23bdc63512be111c4c047798e6a18d42d888e087e30fc403c46db91720b1442e45e38bc60b7436d44f387860f44279455990ba22e44e189310ab2265a3abc7350ead01c642e89c31262265c1c680708eef0b1c3ff4773850202cc28747719aca088c6ba476b86b20dcc5bc4769888a16c23b2c47b0a16098a060c0c1003d1d7e12a8257003d096612c825b003d01fe65f8ca5189231b403f8cec8eaf21cc16588268ea70b5413e4751858e14fc6d182b28317062c0ff474f887a361400f80c307fd11a621c846882a704a40a9455f80e6157a3a4c0c704d515fe163857f05651cee16382c910091ce66758cd505ba322239bc8630596206239ac2c9058e2042328c91707b224ba056c18f0ca102ae05580ad0a1d16ae21e85ab07fd1cce21f82908b8f0b1c2e347298f560f643d2471b879e0e1238bcc8b19b20b74677471589fe0e42387c2fb06951c261c6891e8dfb0a6c1ca453b8df2098a06fc42301bd090622582410a7516862d08d8a893311d424c46fb862a100a305c5490c151be60d081ab003d1bde11487668ddf0a3437741ef859212fc0f746458896090429f4639887a18e432285f28ddf035413246e78542147a36ec2ab0a3d17ce06485f28db7117467446d1895e153a30fc5a1094917e630f864f0bf11b1e0d6847c8d7b117c1ef892c8bf3111c2fc46b38a02146a24cc1c309311aae256849a8d5312b4240410d854a04320cdc4ad03351a5e03c81528d2b005400e832e8d0f06bc240467b927a24d420988f08cf30f741ef87968cef10f40648e5302a50f8671e844307c119ae24f87f08c870e3432146698a5611ea32dc38d0b1918e621e86388c9b072c28d46498556365a323c3d91ad118761c6861c8c8b13fc1fc85188c87112c219842a8c73107c31c4641884a365a31fc46d08f918ce19284b30c65184e207819f0c2518f625984788c7303242024637883e0d122fac4450be918d6225844512d518ce23884788c5b0744279434181920d02315c36f06d20d746a3462988e2068c23d462788e2069423d45ff8792125a2e5c41d07fd0e6e26185cb0bfd065e2568197073518762ff862b0c390236027808c8c4b05e42c945f98a7617e422f462380920cca30ec4c30a75186e22589628c2f110c4b84605886e181230ac5010a16124a307c42506891836223853a875b120423d83290759182e12782ea83df07bc2d346078a8213da302c3f108c513de289863c860f0c1c27b46038936125c300c1c909e5066e0cd849a8bff130c25245fd849617da2fcc4bb1b6507e60fc86568bef06a410c45df8a26177a2fac44712b117ce20f83fe8be3107c1fe43e18c220f82184c1c5092d065e1848dca8317065c0c545ef863a16e22f6c46d0bd117ae260853a8bcb17944a545e98a22124a2f2c4c11289178e6698c8108ba335a2eec4bf098624322edc4bf0986251a1afc4bf09861fba0dfc35f037d042e225896480df01bc08545d9897a2522255c4c30955173e16388a88b6b16d4488418b831611ea2e5c11f0b93194c29e41b1836211fa2e3c4c10a7916e60d484808b37104c49945918aae12aa2bfcda30a790006113800080d702640354529809e14a227dc3d70b71136e1b0859a847b024411e4337857e0cda019c02b00650b7e21f82de85530aa42bf4121856e04821a1c2bf0685129e14d84a680b3013402c41db8116) (ReplayFast.packedGroup 6 0x1254207819f0c42180432582590d7a23aa300c3390886125428687e91252036e06d875e8ab725ac2ad864b12dd156e384897911ee247c3bd8646892b184c2ad40cd883a107c06688fe84b3142c2808494819b107c20c8981083e0f241e183d1079e02fc3bc89970a1a264430080cd01b6248c1ec8d69094607fc66740cd9322096406681ff113e210c1658d350946332a300c50d1aee0f6449180db04b2033444f88430596350a24ac6ab0c0212523bcc41f08321dce3bd8996819b096416c40bf817e033400f470b86b21ff2000c16100011bee20e88228bdf12dc2f7459985321662313c43b0df50cae14f832a8bfb017c31345e382d6178a12dc25b0ee512d625a85fc8c7323cc480844711f513361e483c3077509ee0db81e2801723946e7800b04f505a60b485390999140e27e850b0a061de2302c5470c090dde141806e830b0bec1bb41118fea1f1c0c287f70a821fcc295881d0fba111c41387e70c72163c08887a307be1ee419283f3167518e63fb881d0fba111c41387f30fda134c2608b46830b1ee43e386390e16061420f851884f312c413c4185905a1e4c40e87dd0a261fdc3c28447030920b63fa86370f71209e40e8454904b1094402418582da0612411c0cd06421002410c46d07a6124a326c5430a3518ee26480a707fd14f6288846d0936193437f44e18a7a18ec270481f8a22146240ec7f51037108c1558da48b3b068c2ce45f7896a0ae412485f6903320644dd84c31381206625f84c11371204e4df89c5097a270a10bc1ff042d11962a5846484bb097413a45a184c6140428e4559857e1562252c38d0b4212923a2c037020917362e682708d2b0b1c72c44e786ca1a52271c4e709c614da18ec31d0e651a561d288e8875b006400e8695075a0cca11fc047047d0e8e1d283a31a65080e60b8c0f1822304c1018744901b0b1416588bc90170a7c21a80cf07fe1ffe28683f507ee1ffa3cbc6b304c90a361468dba8ef309d41a547698e76206a3b3c7690f851d663bd89a08b7b24242de89b08eaf00740fe4687853e11a22cec39308f907e60fc862907260c8c3434599884a144c28f40db864e036a174c2b705d10a2e129828b0196099a022c2c1029d00ee022803b021115d615e81a7048d157e4ad844712f910ce2228968885f0e34219842e84d30afc13444e981321d9a0ddc52d0a5601d41de411b896e157a036cc35025e2eea035c0a104de01aa002c091074210a408d859d0b3201542ba81bb000a01b2143c52d0f2d02de2748250812f0adc143402980520d9c04b40b5816a02dc0dcc48d0922143a005c00b0371085610a8e548eab12c412587788abb04cc2ae45cf8b9e23522e4c5c911620b1442a474d909e235c16288aa8e971d2c41082cb10d51d2e16482c710151d1e2e482c9058e20323a2c7450e8e1d3416587588e8b1d143a582c50ea906de0db81e48db71d5c36d43e3903e0b2c43440a3887e0ed204bc09701460f8a408c467084d0f8e1cf83e290130b1c16488088eef0b243bb480f906e222c16288c0900f224c41f82c5118520162a0817a8fff1be413347fd86b60d3c5ce477d86ca356a36ec42308a9187e00a801d066515b65d683611ab913ae12781e4894303ec0f24185830a13aa215c38d0c3e10aa088c51100af109436e40238046128402b81110ad91bbe297851a8b4b0d842d244ed89da1bba102c77d040a2d541018b58840b08141038b708b8714042e1477d96ae2dbc1048b72875b12cc1d6425d803a006c12e432b834e11a20d8c4b5065606c21f8c077043d069623881a507e11de615e81a70431076e72d81da8ed31f241ef879a8ebb0ec456041dd838e07723adc019038d04360bb810c8ea7329c625826f19dd09e61608278815702ac00f4749835212d423d473f88760c941fe473582be055c0b18c3c8cef10642024037806e01e2334c04707f9091625a8244826704cc33486768e6712cc2404715887a100a123c289048d04ce09986768be733942448c9c8b93237443682cb1045022e10383a30be5015e04580568b17172408f84a4830b06142c5412d8e2a04c40968bd48e2b2f140998c628ddf1bbc5db46fd981604bc60c46ef983604bc606467797a604b45e0466982623182109c023042511ae21a846a8663004c198446b883211aa313c06300c22efa198c01b066107de00e801b04ba07da301c4ad098917fe067826a8be71cfc3ae875b049b0a840d685cb04c614cc297824d08f5172e280850b0cd2146a180c29f060116ce3af801f017a09922d5cd85019e10742004301895a06b43148d8f08f6099c1808047017a007a227c0d5089d156612986ee83bf06d40ef42a78ae20a9c1498d8303bd0a1e1438dba85c70b8c162859f0ba20ac20a4c48b090e340a0a3c149028d0a5614a81f0872310f41c84517887a03242e5430f86aa355208bc2c504e101ae0c18117061d00ae015806a88ef01cc3994469857e1d22228c2b70df90fe621e85f287e312cc22843b9896a189a1dbc5131b0d0d060268e06861b0ee429883b6848b06a424d422b857a0c320fcc4790c520c8a0cbc047065d0636071825704c9062e20c85be800712b400182bf035a0a7c3b24003800610fc25687bd064a0d0209ec4ad06521a1a001c4ad00060b040c585fc815f04040aa4001811e000203fc48108f611bc19740038006))) (q (q (ReplayFast.packedGroup 6 0x85c2dc81a915820882187c1ad0d0d0c360d685fe85e3169426d8b9306ca2e7a174c76b16fa0d8467e42d18c2e261a167c1ad0c3503f607c80fd05d90aee10b84b485530c5c31e42a588da1bfa145c31f00ba10742cb41f98a6607e20d7c1af0346007a143cd85045d09a623e84810a1236a2117c0bf031508b61e884ee8453110c4ce4091849e024210ec58712f5035e1ff837b0805031606b80c4843310ec10c83ff07fa0c5405f421988760fd46c280bf064e1012101c4750a1211cc05f83fe833b19a41ff40c5818a007a0b1c1c1034207820afc1ab051505561528130826b18e4222844b11e904ce13483fe8263152c2b4412f825e2054097880d10bd04be23082c50eee20aa093c4191015048609a8430805b033c01640ed81c6042206cc2c101b1039e16f83c108ed036625b8073043d03366ac8d4f085231da060c0d1018102d614e82b70a96159a04fc4b3086e1192048c5490a49023e2a582bb0899022e2238d16810314342df407b9a8a32bc2448d3080db102c629404d81aa0afc38a850d04c9012621a8462808b103462f403588163142016c12105d2095c37c8045054a067c016841f05d206ac090850d0c4e00d403e825712521db439780690e5e049c4c28113141900e601c8baf061e357a017c55b1a8900b606782e902421434200804907fe10ec14e839104ae062c022850105520adc016802f003e0c6415b829d1b7601341f982d90c15013614e819f0b06095c09389991252242439789850eda0f640898554808b048428082a9019e0ba40d688a8807313ec3858ba4806b0adc067829d1b7610f434b817702aa14143a2402f8df616cc18885aa805b09540904027896616ba004c31f08361464295852d0751001e27e84ff08360f52002cd451a6e128c6664001891e00041e1862c80030f3c24781d10792001c1e1805b0386000400f81d3091a124403d81cd007202d4013800502560024080822f019a109c051851b006e14b40224009803e027c31f8d97005a19ec0048cf71a1e0d9448384d709ba3382004cd5719be31f46b88d7b1af235bc04e82290852058c1cf8008800b0f241e1807b0009009e01382cd1c9e10dc040402782f2164c21c852f029d00160e682cd1c9e0b4425b8dfd043100060e181c503a2016c0e9848f00f607341e4801f000e0004080802d016a040407b80ed079e0f241e1863f004e0012016cd850439009e0808d9701ee03b41e183c9061a0f3c31f867b08ae05f40bc82d7059e009c016840f06d220a44068876804f31a40308027005e2faa013c027184100be09880f519c5009e6038c31185a30bc026836f033900161868cf7000a2ffc5f38c03177a30145fe8bcd09ba02741b2804d02be08a4032839f045900160028c7d09ce31e2002c027000a139c619402780be316c66e8d711ae6325c1a6804d02be023c10486f6800b3424098802f0ae6179c1d2802705ee35e401a8c988003123c0e883c9000e070c02d801f038a000426480b10371000603d83c9091e074400381c300b6074c2468491039a00e40e1801f013e0f0c1e4848f000e0f3c0e284910c7e041c11780cd000214bc14380b504420644016812f0bae0c3404880e70266022c036820301b20012101c4e718d1022e65d8cf51922022c6834005800a139c6794005874200142d88722825f281c6048c27185230546128735025e0012000c48f020e001c248851b084e1894233853504420bc405a819105ae00b41bc8a07040630246118c1f183a04bc00043798bae0c3404880e702661c8407a83a319c503360668d85037108be29585310a361734408402d9926347c66c8bf31a263434114802c81cf2eec5f8816717da2fd45f58bbb17b22fc45e9836509ae01341178eaa812302445f6809d17c90246047809119a5001e003802080f7074c30981c5039a00f41bc82fb00f6184c19780e701e6038c05884c907fe149c0dc461386f21c3a03dc3790e1e0de430981d1007a0bec0e6832f0792070c6c2807b03720b64010407b9b0a02fc066874f0b7e041c1ff82d900f605fa197c333065e186e259849a8c270de40e2870e8c230d4c3be46099aae35841a78d708137027404d460180be01945e4409b8136320a2c5c4bf0b15175e031805f00ca2f7a2e6cd850805102e205840d081234aa205cd2d081634f210ec0bf0801055e6fe821c80db30ec61a8c451776312403681570009036606c81590e6a059c6334581867a13b20cfc2bd0b0103d607a819f0e31161e30d899a8157111422188f8807300e4055434d9ae6136466e4025804a024c1a6455b9032204a2a8c06300be2f72134c50d07ea0fdc37c82688a0f101c2048c4e81d30eec07483b4894b044c25242e18b9a0b8210bc24b058214bc29981a9042e16e224ac5d7072d11863bb887c842f0ee4292875d042d03d607a819f833e1c741658710881f33a467784e717d109660498586833f0b1c162871283271d2c3a641618162038a0a5c5010a0e14342a881fe819b142c280841d069603340c986fe81ff0b2c72c40cd819a107405f841f08320d2c241841106720964381897512261c044cf89c30886103c304814b033e184432a86211c7a3964306846108be08d40b0809b07be03fa12cc3c9079e0f0c20883390ab609643ac8495124e192c4cc425987920f0c1e7855b06960f4420883390886) (ReplayFast.packedGroup 6 0x266c4c3811305c50bc65c78d3b06b634ba054c0a9025d0b3e5c68d2d06b634e2135c029034e02041158255035609ac2d0852b03fe0fc2135c029034e067c115808103560e540d382a30a56052c1f8426588460bc2131c4250dcd097e12a819f034e03ec1d2402f8b7a00ba0bec4270cf6115412f8d3c810300a40d385ff128500a6014808107ce05f4132408180ee0b4c0408399049a0b3c0cbc55b0db6134c58f40818052020403b82d3073207e412681ad04d6098c28086db032e134c2ad8b1e832f18fc24d819705f614ac29885a310420f1c12884a108c50e6601483e704cb00a44a180818832020208cc80f0e6e0b1c16488028103033c040402980ee0b4c1328119049a00a46dc850104c60bd41bac193012500a61328119049a01dc0c9802905a603a41ba41ab835610b2014c2650232093403b819305a600a4074c2f501272b34049893e8053046413282d1005203a41358263072b03ec12a83a481d30934151852b0a5a0e540d081ab0b6611cc1cc81bb041e17a41e380e8872b01dc13580fb07290b4602e842506ed00a608c824d04ca01dc1698029100a0f6a014c119049a09944768077023209341ea8db90a0236d407d84fd09fe0e8c0d581a104ca0cb401482d10b6500a60c984d5065a0b4c08383c916222c2c58a802913ed0f6e1f980d38326034a1eac07704ca0464126819307e60b4c069c94101a62c521d1c11904c614041d1851e874b071c0f043a384d603ec08c82630a0236e403b839584a207921bac2630a02147a103c0770325046613281ed04ca0dac131850b04ca0dd4131825504d6032c132807705a61b6c4a1895103fa23c410381190b65081e1f9807d1afe32545fc8cc7040e1d8a1bac78912850dae0fc894284cb01dc16980cf04ca1434280836b06e31b6c12f845516310dae20f83ff0a5a14720bec1ad02f90bae22a82ea862f07342e14315869e3492188c35906a6348a178c5430b410206040826485a30f0c16842eb843a33b20eec25103b90b461e0830a80ef01dc0fc802d0c1e250a15bc727126e2224252891a853b12f4188421d843a17d4168410b8216263422189728537042c4ce425f8ef61d643b9818d888625e20bbcc4719d209bc6504175865a097a0b0c429175104361f584f8812f025c0ba837506d20dbc5cb4107820e0a741aa83671a51041e6918b8706b6348204bc175012e0dac1b18bae812f2e741b88d54811f006c1994077821a063414d810d00ee025c04781d708d1025e03b82eb018e0a6c03b82b7012e099412b817701c6041a086c077021a15140b042ed82620132086c10d00ee0bac2a5816085d700b421340c581aa0312099c2e902660cb2086c077018e04320bac17505d60d941b38bb085d72eac1b68d7085d310f421f832c82c305dc0638160845b0f0c116429d97120d3c5c54077805a01da141cd8518b1020e04183a284bf00e4484417d895a1d920bacd571aa20dcc5cc40f9808e0cca03bc077056e0a7407c82e9053a152415b81d7074a0bac6dd82d881f30a7403b84eb00ee05d414e825f1b8a114407c8283128505d614e8549056e0994280856f02c205f4213817482c30a7415b816105d90ba613580f7072905d66dd8174842733b4624826f194907b60d68942831b0a7415b8d990ad603ec2808db480ef01dc4a68077049a24fa0bac18d021104662598317023101de16d8076826b145445140ab826a18e4055890282c309940b08104810716dc041403985e200e2054c2e9015104c61fd80c5862a031207ec32507e502d62068d0481532e0c689835b1a05027e285830a8127221c0f687608107177448b407781fa05d403b88f102fa02d415b829d0262020c0ba82c3046e084c4a18955012612fc584809e81070f4c1e3828e80ef03f40ba88f101fa084c0ba80b505860adc14e8131046e01dc4a180830e7a12fc27083db059e1c92041c175016a0b0c15b829d026208dc0be80a901f6020c04f809392aa246c25f83db09c101de14e817d08ae156c2698b09191a0f5404f84a7019603ec0758077170a024c62643d58b7a347a15cc1ed0ec5084e4a88175856e0a74098854b076e108c2d081d7057103f607e829d084e19ec58040fd853a36642a284f701f9024e049815917ea084c0ba40fd8a8a0a7415b82d901fa1e5a1d6cd051952122468f43a991de166c49d40a984d602a42c2855c874b03dc2a943a38b6a2452151c51105450ca612b825508fe0c5c194801e818b031413240d392320f7449c40c381a6030c1c943a185be1dfc08d439f895a363a1c8c3250e650c0e1a5830307f9031628680c482c70a240b1402d856e00b2154c46f055109de030860082c309dc0b0437987ea189a035c04f00d50d3622085e2861b00541d6402d85360c3401640d983fe036219ac04706690c9e0d5804704d5036e2868627018b095406280da86430a7c3af85b3003214ea0fcc1ad06420a7c1338263017a07e2190c50b04aa095c19186c685730a7c0be806e82ab0ae41248154862312fc4d44301863e1aa2142c5f5043909ce3a385c88217157c222810a81530a14054826482670354099424b81aa0afc026826506420c443af40c98192107428b83f701d9034645f82c51109030606881ab03420302068c2bf04e609ac068875e81830afc060875f04c908860d687890a160c0210bc4b10496)) (q (ReplayFast.packedGroup 6 0x13dc28f852301f608fc0b18074808f00dc017851305421bbc6dd4037808e250c1108036808f049c0178029006e0a240574037806e07b401b8943005e00dc2ad84d30aea094c04981fd008d024e0e0847103f6066201bc0cf005e0a2422981ad128600bc1448453035a156c2698029006e0c6c0744075812606ea01bc43b00e900a601b829f093a00a2069c5130c99027e0e681f0808f067c56f4039863e09a201bc29f0052011c2898263053e00a402385130a3e027c0d0829f0052011c30380d301f20edc1f98455017a057c126832d0aea094c28981fb09a603ec075828104fe072406e8037003e00e418380ab0b62241204fc29f0052011c0708246808f03e40f68077013e07e414f8029048e14cc07c80d3020a011c1cf410581f2156c15b894c81f3033c069c29f005236ec29784f7053e00a422981ad00ee027e069809e81d316f45a540e18a5e13da069c5cf1369031e09686fd140d011e023807e815f033c2298dbb0a5e0de422784af00ee1be4070817f020a075c08640a3826620241f1409f935a24a44d389b507362612017c29f005300a4299802f013e017405181ad0d56036a051c0290a6a027c02e80a3057e0b444a1409f805e088404f83e701a5027e04f802f00ee00a416982bd015e09346dc85010326031c0748266818f01dc014852f015e0a8c126809f032600bc0fa82d30a66098407d83a5061a08b467780c711d902be04f807705a602ba06dc6290749034e04f89428197107c0fa409f819e00a429a80770ffe049c1ff841f013d031e0638b8706c23482063c36d06a62e22017c029057e14d4017805d01460b441b540a3819e107431d810881270c1c00f402f805e024c014852f08461482049c09300ee0b4c0cb4093805e024c05181ad1286049c01740a3805e024c01485330936250c01780cf04ce14340c540758ffe100a026c04d05960b24430404d90020b1c40b402f80ee00bc0d6819305a60baa017c0290a66028c02682670a160ca4014804d04ce028c06d807509a6140403b82d30a5e064c28d802e80eb14bc29982a30936250a026c07705a6013406784d300ea093433d84270ab61b6c69f40758052033c03b82bd032601d407c875702e901d60518029057a0afc29a853300ea393c06083be80eb01dc014804d019e0af40c982d300ea031c476407580520afc15e80cb014614d4299807501830f041de404d80ee00a429782a3019e0b4c33d84270a66126c02640a3805214bc05180d30181035607a812f0226160413940d3814609341f9807705a6033c06940c7820e0d2c00e81dc81831acc13340a380ee027e1698370806f09d400f402980520cdc01b80290872095c06381790252053a049c543054501360c98cea806f00a4060809f009a027c01b80a30125031621281f481470c4c1cf4093805201dc1698037003a07f4051824b0125028e014803700ee092c08c4037813e00dc026c22b02961d5201bc0770052027c0d580031212028c36d82d3009a0bec17f815312860ba406a83ff026200dc06280d99a8a34c41b08b90809b01341cf81ab128503164da89a7098626b204fc01d00ee0b4c014809f01b21d5c15481a7018a0dd20d3c09f0052007406c82a90eae01dc169804d0126027c1548206833f253415c888882eb0b4c049410b8216176c2f240d9834e03620a9c615066d027e04f830505f61b1c014804d00ee0074103832b05a607f4049409f82a600a404f819f02ea054c04f8029084a067e00d801d0646092c4a1417d890e1214655415380520c3c014807705a6054c010809f05fe0ba419680d5033e12e429b83f90a99027e0a98029066e143404f415385fa054c02e83c10701054e0be824d00520bf4026807707e6054a0bec21f005105d60ba851e82a70b4c0c988ed02a60c4469083651a51054e69783151a7502be36d817c81470f4403b82d3005202bc21f83cd0042054c25786d103d6139405180c501820aa44a14153879a02bc0148153049a134c15185111b2e14ac1768223064e0954131833284ab00a405783cd02a6134c28882a30a56088c193849903fe365c176824d00ee0b4c00d83c707420dd2111c43f078e0ed20a9c07705a60f340108029015e10fc2a681eb04460ecc19b80c704ae054a111c029066e1434285830b0181087e17e804d061e250a0d5cdb902eb14041a140af815e09341e6802903560cdc28685010a16095412b83f904c60cb4185801e8267229446782c5109102be014830f015e088c099821e815f01dc01483cd015e0c3c1698175066e0cac12a80c7061e008410f82e909c600dc0f184d1038d087e0268942815f00a418780af043e088e02e8222843f0fcc099821e815f00a418780af02eb10744a140af80ee1534014846906560c3c19b82d3079a00840ba82e9097214da01bc037015d05d6269804d02e9088e1e3838482eb0fcc18b81748227044c403421f86fe019c48441138ed20b2c39d88648217254c2ec894e8153042c14d40818ada0dcc1118ba280cf020431580671aaa0d5c6a540818c1218446a883591a91019e1b183511abd00a6014822b0a161d24014822b0a02020428f80290456097c0d5802904d612dc190819f0456069c040826500ee140413182d31b2e052c07d86dd043e019c1a48615078e02a408980ab19d9044e16982cf050a213c39888d71156) (ReplayFast.packedGroup 6 0x1a442bf86a283771ac434e82c5039e1a220a9c3c90396069c0a98141027e06ec0df85390382073e1468680837f018c6618485199906ee0e581a702a604ec0d6813f0286050402082d3051a05142a781b1037e06ea0a9c05f00c6054c16a8bda82a7054c0e041cb9c56069a0e0c5390d621a741628688837f130425e8704834f01040fd81a683771c1c22386d48363018402f80630d4e1bb40cb86630dd6132c1c5838e8357018403280630d4e1bb40cb86e90b22132a0d3c06100c629aa020c065034e017c0208a24834f115402081a700be018c16a8bdb00c6017c2fe8dd717722f8c1e48551081a01ca0d3c3cd05aa38ac22a804100c2017c5e78bd1178614e403986ed08861b8a0a9c05f00c6047614c8bd880e71a8c36b82c70d21010603980410842150413c86cd00e60104210854104f2054c36286a100c201941cb86190302018c265868e80e701cc08e86ed03621b0a08ec11d00e6069c36c81bb08961b3a0d3c065034e1ae42c686be823b06fc37541158052199a020c06100ca018c0208541022a1a9c37486eb0dda065c22485570995045603981ab022a1abc34d807300c2018c08e87070d860bcc2fd85d1056904760308063099617540c0811d0cae1a540e082f30da9070603986b6837f018403280630d5e1c1c34d86e1092a132a0ddc0610d761ba437586ed085e1b620d8c06100ca017c38386e30dae0b9c19f8e3c834f019402f82e7034e17ec6d6820a822b0184032805f00c60b9c2fd85d1022a1a6435684cb0e090456032805f05ce17ec08a81af80c612a20d5c06100ca018c34f86c10d861afc22486310302132c346404182860b0402081ab0a6d010602f8063084201047158a18808310840208df503fe06b62108dd700ca018c5288ad503d20f2c56d402d835a1b2c0d6802d0cfd06b60148345083e19b20d5c0290289069e032805f00c60f9417341a5805219fa0d0c2e50cb1030603980c105bd027e0ec809e833f334467282dd1909025e0df870f012d04d609a833083330e9c1a5418f80521f120bcc0290ff10576014807680fb0f7c209807c822f104c08b413580320864009411787be0412088c54302f102be00c80ae818700a43cf40bf877207fc15d40ad908e267416488cc80ef1f8408887d900ee09242fb81a9054d01de3ec80770fb60914088407780ee02b43f084830222181c3ef87d9093e1f8c3ce80dd0bde030a056c7e300ee1e3c0cb80ad0fc21e042d3864f0ba60abc0f3848302220aac3ec83b9057606a43ef83a5093e01743ce40ad832e1e3c3c087e3059201dc08886730cea13042638487015a0b24100811705c2063c0ae85e109d238ba03bc7e102a604d43ef87e302221f64003879d0332194c2b180770f5210ec0d28325017e17c20ccc1350fbe1f8c3c785c7032d04d6004815282231f643f0819f02221e04043c297010d04463f1811103321f7c3f0819f0ae204d40f7878e833f1f8415587db03321f7c08884bd09a62c1a0ccc15300121f8203ac4ad00ea000a061c7e30f5204443e180c30f99065e014878683271504256853c82f3151405141758e56127c396407d897e01f2024c04902d31064211812c82bf00a43d3404982be01220b1c23d08f5057e25685470f55012625683ef0a8e0124277413385a604cc089808f85e2023c69483611715007600e80170365054e01487b282932ad40a483ac82a317cc677414f8a8215da0a5c0290f6904f60d280bf08321cfa05cc4350ced02d61c6858a80ff00a43f8406d9a3a02d46264049805201fc024854708c614c427c81d51b4901262a380490f7900d6036803480ff02e42a38463087214c40248605097604f427886a900fe0f440a5413d900a151c30280b900920cb41e8813c829700f40df88eb0e3e23fc48984a510f504f603387a681730f446d8407d888e07cc306407180520442023c5090a1602e201cc2ab025a00a403e807103960aac3f887fb0fd21fe418e8039008e1eb420887e107ba04143e5407d855600a43f4802900e2072c18087bc80e3073c0e981cb00520aac3d3866b0fd21fe400184f30f7a00a4386807107221eb410b807d0e860644102806906c2288209ac78f0fbe08ec3a040ad84e202b429f413380521e6a098c407081a3172074c2ab01d104b601487bc825332c42048c3e80a301440328e40824f00a43f4402185a60082052c41f07f213fc28f406d8a0e01b2006c2d300420e24052802f0019023e1b983591711004e009808e821b006400981b2821302a419e80aa80eb0c7c03a8478817f14240d88d84803f12b4314813d0552007a013c633004d02060408770804f0aa405f8026820b111c08241078a061c3c23c410588be05442f540878a26146c295858f0936148c23681c5010e096c17d81ae81f313044d740c181820fca074c41f1b2d038620f85de81bb0d7c088409d970600dc5f94095813a02545be40cf9a5e122c65640c3889610aa05ec325050502be00a859c801709bc00540098556032a003c0070011024e11a816880d700c4035400b8462002a03bc4c109bd01d628480c30e29011e18f841504d100de0ed8232805f044c097833d04e500a60148077005e094c0e282d5026900a601b82a1049a00a401785590c0e034c269810b08aa087468e4029806e0a841268029005e15d41298513008e033c0af8263017a)))) (q (q (ReplayFast.packedGroup 6 0xf1c13683d7010a00a404187e5059204f40308039046e06da09ec01f0592020a09dc13b063e206c093413b903601fc0938049011e05e209bc1231a2504ce31a818d134101ce19d807282630d3c039412f86b201ca094c35700e504961aa807282470d6c039412186ce01ca08fc37300e504761b08072822f0dbc039411586ba01ca084c36500e5040e1a9807281ff0db403940f987be01ca07ac36900e503c619e807281b3104c0394075801a01d205ac5df06ed01f63f4878b0ff6001c05f87f900fa01dc0aa87fb01b21eb43ca82c7016a01c206cc0d9027a1ef206cc0bf0ff21fec03b800700fb01c43de865b0f5a024c039807d0f9500be01780f101b2315a078c485026100be0178c570812358a06cc1290812121c6b0406786fe019c0394097812e01ca068c3d900e5033e02483ed000605fa065c049024d01ee6398d41085234da03cc07900f5030e136804d01a1011e0238392816f2d9c2148b94815705d403940a980521e32051c2d30046044c05182730886086a049c0930836165427f851f0556024e014828b0fd1024625684c5078e0242031cd030262346a030c4c109c1001e01480070126192403140078fa201843e0800700e6018c3e7800d0fa6045c40d80768127018c20f87b0800f1f3c03180070f61023e24f8072810b00a43c8408380521faa040c36300e501e603c84c3097a26ca03dc9a3053a269203cc0f9135501ce014807302be03a43cc407380e600a43d0407380e6120c04184d302be0aac583407382be0034061406980d201da022c167081a01ca008c0f100210036006804908a900be2038044804700d40c7801f812601ea006c825019e093c30382d3095a15043038193045a007c31480cf038e093c05f8049001a00242e284fd0f12075c011802f174634b462a8c8f04b232ca017c0ab0102046404740238a82171427e80cf0f12075c25680090c0e08b400f824f0092008c08c8d2d011e02aa011c6070a0a12b42a080cf004603ac2e284fd055a1e240068193045a007c31481c7049e02fc02480b7042a01e404284ed01e900362a080cf049e12b401186290c0e064c0e3810303ae0034116801f017e012426a800902fe051c0178081816e046403ccd311a5a024c054402f82320422011c4f103aa148200fc0cf049e181c16982ab0196020400f84ad009218a4067824f0c0e0ce42a0851b09fa058c3c481d7104a064c0e380bf09aa01e40178023011e02dc06c8093015203fa084c08f004702ac011402f819e093c3038825032600ba07fcb8d06c23502040c5410a4210942a0851b09fa0ab46d380cf0a82146c27e878903ae0fac19c86070326093c0248133021202040978cec819f12b42a08dbe80472fec5c680231a81024e0be80ce80430084049406b804201aa072c0210681037e01085288177008407240b980423732044c0211c810046010801080e700843ba40698cf21ca2032c5770a56126a031c0290fa9018601487d680bf017c66d84dd1a29017e26b84d919a5010668d84891a0100b63d6870d00d21d0a010c02d022a010401080290cbd0086030805f00c600a40328021071e170409282e500ed00860328029034a00840a280770cfa06842a08805030e104434085f90cdd019640d81a480c3008407f404180821b340d280b900821bb42a180210cba1b8c030806500be10c4090861902d605cc09b80bb00e5010605c80890db200b43538061032e0b1c0204089811218c40c0802d00c2018c06f86a509961a4a06fc0890c5e05341a34089834a150c03280630112047422484ab01be0bbc024881f082e1b2208ec06100ca1b7c26786d281bf019403180de81130694032806301121bc406fc44909561bcc06f82ee811318640c0802d00c2018c08e80890d59047603280630956091417740b9804203fc016806100ca017c05c86e30d6205b409040b98052018403280b905ca167c6d683970ce103fe0148658817300b4333408989961a62039c46b0172062c3ae83c1024609da010c1a5005a206c01040418c8a1b3a010c0210a2601cc020806500c6022416182971972064408e827c81130b54032829919cd0086039806505a603fc010869d0d060b245884021808201cc07f82d300420184032805f00c6047c3328689058a0ac46378bf70baa05040a18089071e1c1c2a085610de9047e03980ff05a601941638b1081ff018434586b10d4e1a1471081810cae03fc351411d832a07f2039c3cb00c6072c03981a700be2f8c08e813f1996047c169411d80c6072c039811d0d16047c16986830592332a08ec07300c6072c0308751023a047e14b8cbe823b018c16986850596332a039c04100e6047408f8663088e198208fc073023a047c0cb84470d21047e039813b05de0104030805f00c60acc2ea8089023e06c4106819b0dc9047e039811d088e018403182b30baa047c3698065035d0476030806500c61a7415985d5023e12a438240738396069c0398153023a04fe0a0813f0375054e22385390355047634e86b100be018c16a8bdb058a0474344413b8396069c020805f00c60f240a981ab037e1b5c09d8551080e0cf40e08be082771a7433286b100c2017c0318141028604fc09d81ad03760acc2ea8089039e0e3c1698707051a05142a741cf80c631fc661845b067a33240e0c4250d6906fe0308063088e) (q (ReplayFast.packedGroup 6 0x5a042cd97002d01ce212801680d7148400b405b8a26005a02cc511002d015e01c88cc80a300e4054404f80720b4a025c03911b5012628d80168087147c00b403780722372018c41f002d00ae2198976804b00e412840218556005a004c017083e0022008c017018a00e400b84250c82015c02e8db109fa0e1c1e482fb04f602d41288749023600fc19a80ec8013017406480b48003005c000842500ba36c42cc871b0792001c03780b5001204e43d24001804a09b40088ab5010e00046698225004200ac5be80f301f604046238c27190e02840ac80e48057005c0128053006500960128001802e00440008087083e075c5be8d13006e03fc67a870f05f6015431140258072334c018802100222ad4112804f010e00ac05c80890aca002c62380f301d603bc5be8c27004a321a015c08702ca056c62380ef190d00860438095013204046434011807200040e68b7d0096004424181c50392334c04a8d13006e0f4468a805f079e0b5c688802119d1004600b81cd006607340cc80368003005c000814f0c0e024400b8039010e00440798c4701f6309c64880010c0e053c55a80511a0e00ac67e82f900d600c616b8ce88057005c01c8ab5010e004407980011a26181c0a7842307a20f3c68a8d1105ae121c0bb80488023010c0f04001800206d40f080390056341c64880010306013c04380f301f604046238c27190e00c4050801119fa0be403580bb19d2162402c826d05ad004600b803900e6021c0798c4701f6309c0508c910062016c0158d070002060c027841f010a01941078cf504a20bdc1008010810b0f44281870f1a2a11f403c407383be0002015c3c9000206d40158051802e021c1e48cfd083e344c042809d0912040c07980fb0202016c5f6818f19ea311c6138c8709ea01cc1ce808c80570f3424b4001956a005c021802b0a2207146898aff0052014467a810319fa09740004051802e14440e2808700b6107c57f802903ee0cba015c0170072010c0e88cd3010e0404643809901e6311c0ac80fb184e344c648809104da13dc02c858911ca1dbc2d4802b17da027468380af0c2633f4028822705aa33a2057c039013a14b42958cd3010e0404643809901e6311c0ac8cf5076a040c1668cfd02560f3c0b8816f05aa0d34688409d802e021c20f83af079233d40818cfc8123005c6898087083e066467e810319ea0c340e34043802e2df4043841f0066344c01b80ff033233d42888065065a083c2e280430a5614b42664087802e365c0438d0f0e1e33d407a8d12810f343c67e81151a2501fe07c8650805b00b43878302801f031c2768125001d01c618680ae807300e430780168073005c2b88017068a104401480710f5e1ed43db800d0f761efc03f803900ed01fe07c8104807315ec00b4019803204341d24035806a047c084812f172500d603f8b9d02622e9200ac0150072021c04880ff006a2da2048cd4d085231d2043c11f021202da01cc039023e04245cd4039975a03fc6a94015802a0334090803880ff04840918d4a80eb021401b8b7880e318dc00b4037810a00dc6814055802e14441524049831e211c2238854806f047c67e402d802e14b40bd402781b233fa00bc0170052001c093812d004e00dc03a8127009204cc22a87ad0ff600b402a8a2b0b0616b201bc0270f961eb401b87fa80ab049c024813300fe187403840378ff2190c0384027825a009c093403385320edc14980e109ee14ac297854100662e0c02a8d03024a021467d83f3073a0ec45f9803719b2021c649809119b2021c64981a9013a0bd42be4091876200a4311801d02ae078a01bc3f3073a00da043cbf30412027202ac4f70a5a14ac14c80e107920f0c689812100aa33ea019c4f70a5a14ac14c80e1006602140438b7916fa0f240848b7700ab0bec02a870e810f13dc296852b0532038407f811f19ea33f417d834b0792015602a83bb0086021c10740558486126c1964033853200cc1e18af8806f0944100803680670edc27b854107e60e7414c83c50bbe040c08e8b7717020ec41d58b5b16f6024405f818f014a10340de8b6300aa03ac077857916c200cc5b640bf890a0f1c5c240a5831e112c114409186720f1c1844085810a04740978b7c810b04dc5c1407d99c60494672403998f635d42148d6a806b2e9c2148bac802f00a403e40098012341a00acbb302c22daa004cd11085231aa001c00901d2000a004c003001200d400a8017078610d41178419040613fc1e38492806b049c001831900120f0c1e3849703860a1a004c0090106049a004c0cb024e00d416c83c5000e024400486db0c6a2c6201ac003038a0f0c1e38496801300a43fd4003800604ec0ae4003801204ec00181270106049c0148795078e180a001c00900060c7c0934003801200a409383250276020c00182db019e1d7405f870d005a05b45084009801218dc09d808507e610ec04180a504da00e41e180fd05ae107c1e2863b006a25b207ec0390276020c46980a5059226ca042c13b014a09b404240a5807204ec00480e101062132042c37d06f60d1415580a502fe01ba041c31f01f900e620f803901060c7c2ef80290f05020e20f803909aa04ec04783f3064a177c425403989aa04ec01c83f3064a023c01487e480730f0c1be837b063e00e2030c3c51a7900e61a2826d05ae) (ReplayFast.packedGroup 5 0x7c01684c1011e03e400083c7169500b6011800d000a25a441d808f05920b64677402782ba0fcc03f80008047000c018814a803f01cc0014011825e33ba004c07d16e900160b48003800a010c27f806b0a5a02a40048001002200a400187af07fa0df40374003805a00a43da8005008613fc035852d01520024000802d0126035c1fe819d078a0614053800300c500160548005001200040428051010e0f1400f8057006e0364045401f800a014407880870012000400280510786009c0ae400585b2002400083c3002200140cf8739022a1c5a002c009000202e4002808707e500160048001010a0f0c05c804d03a201ac02180870a5a13fc1e383c5078200940038023076208441fe80af005e007c00280a500c1008e035852d001200041e08085078600b4148813501c6008a026c01100dd00fe02580ad01f226f41648852801302a41eb8009007d012e02580f900ad00fe042803f0e1e013408b81291a050136042803f0e1e33fc0978d18807f0f5c008803f19ee32240988cff079e345c147845d02b900fe1eb8011010204a467883cf051e04a467883cf19f211640ae403b80ee03e43f740118022010c27f806b0a5a14ac0548087005a021405c803b009a00fc06480b6807f02a405c8085005a021c035852b0a5a010c27f80110076013400483c3010e115405480b9010a00b4035852b0a5a010c27f801100760134004838300ba00fc1e380e301da008c1d3833480bb02a405c8085005a021c035852b0a5a010c27f8011007601341f48008809b025c1f983c3078a02dc00380c1078e024409a861f038e01c201dc04300d613fc296802d0052019a00ec0690001004602680b9004a02a40168029010604340718029005a007402184ff00d614b40548085007606cc0c481e300ba03dc1a583ff00460f1400840838052010c27f806b0a5a00b40f2806781ee0ffc3da404d810a02e4269400587520454002402f9a56349c6988cc309460ea2016c0a9009e01ac295804309fa058c23c8629010e021405c8067051602f40168083000200bc06380d10099019e05480af009e2bd2017cce5025233aa011c04f0045004600880668047008c05a80bf005e086a038c0e301450046008861e809b030c02688348073110c0ae4011834601c2004c009002100ce01c80d4802f00cc00b40c38072030a051c03901450036006801680cb019400b40c78222005a056c039015903160698016817f00e408940bb9b72005a026c039009902e60fa8016816f00e40bf40b5807209ca057c039023102a62ef8016813b172c00b409580720b52048c3f9002d02362f68016811300e42dd40879b4a))) (q (q (ReplayFast.packedGroup 4 0x38c0028003003a01640248523006201cc00d80b1016606e4287846d002602bc004401d800a1d6c071401b800a03cc00140158792004c1e78015000d002e0d4800a80230d2c00d80e28017019406d4005803e008c005802d000a009c00883cf000e00e458140118046002c00e8055039a01d2005c023000a002c00680290786041c00084b300d1002e01780030046007408081cd03ae00c40138ab5006e000400882d9007603c40a88c430136002c06f403b800a008c00680290075004616c8003004600740178101039a075c0068005007a0f4c0a4804b007e00440cf403d803a00bc0e68ab5004600340028ced008200fa01bc00d078a0f1c085806c805f008c00e81a9001a00ba00ec023003a11ec24080650c520e9401e801f004e041c00684d3000a000c20880fb008e043c01b83d7009e0f1400381c700720f84109821b108d00de00280030062008c00f800d0052000401b807701f2254a01bc0030046019400e8629074a03ec23d8481007a0034023810f004e00a400380dd0481007600f8023000a003401484b307e60072013c02700a100be012827a804f007c0118027001a00140148767000200b61e183c70119009e0c78023001a000c016883f12ee01cc011800d000a009c04784b30c52013c0e38752805b008c00680290f92) (ReplayFast.packedGroup 3 0x4046268c2b191a028404c8d1f00160f0c003805f007200aa005c001189a34741368d0500da0114028823912d90026002800100b602ec03c40058002016c0018073002e0274079809504fd00060018001006200340a540018012000c0b48073003600541f980010966078c005802480030014001807302d20054071803100260fcc02783c50002004400480ef01d6141400d802903c6078400c808901ce0f040078033000e02ac03d4015800a000c03980010022006c03a40018012000c01880730036001402a8015092e0f1c0718001002600d200ac00500061414004807300aa00c400d83c3002a038a004c04f000a)) (q (ReplayFast.packedGroup 2 0x1c002800301e600040e2809505290016000800300e600140298016800b1154002800100b602ec26940058002000c002800901e6025404f40098002000c003c073002d0016000800300e6001400b800100b6000c018802901e60744140809d0f690016000805b0176000c0028009170a336c68e80f301f6) (ReplayFast.packedGroup 0 0x42000406280010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24983 : (runProg 6 (evenMask 217) (s24983,get4 s24983 0) p24983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h87 h93 h103 h107 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s24983 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5420 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,Z6020,Z1076,Z1076⟩,⟨(R Z2186 u122 122),Z7031,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3679⟩,⟨⟨(R u7 Z304 7),(R Z5537 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1391,(R Z6288 u116 116),Z1391,Z1391⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7434 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,(R (R Z4311 u26 26) u127 127)⟩,⟨⟨(R u76 Z590 76),(R (R Z5686 u109 109) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1695 65),(R u58 (R Z6553 u28 28) 58),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2957 121),(R Z7751 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4713 u60 60) u117 117)⟩,⟨⟨Z811,(R (R Z5821 u60 60) u109 109),Z811,Z811⟩,⟨(R Z1867 u116 116),(R Z6845 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3386,(R Z5320 u26 26)⟩⟩,⟨⟨⟨Z35,(R Z5437 u50 50),Z35,Z35⟩,⟨Z1128,(R u58 Z6073 58),Z1128,Z1128⟩,⟨Z2285,Z7120,Z2285,Z2285⟩,Z3760⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1435 84),Z6360,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2692 u20 20) u50 50) u60 60),(R Z7592 u28 28),(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R Z2692 u20 20) u50 50) u60 60)⟩,(R Z4431 u42 42)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5725 u109 109),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1753,Z6600,Z1753,Z1753⟩,⟨(R (R Z3123 u116 116) u122 122),Z7769,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩,(R Z5002 u42 42)⟩,⟨⟨(R u84 Z892 84),(R (R Z5852 u60 60) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1928,Z6865,Z1928,Z1928⟩,Z3452,(R Z5358 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5483 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1205 u20 20),Z6144,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2401,Z7232,Z2401,Z2401⟩,Z3854⟩,⟨⟨Z472,(R (R Z5616 u42 42) u127 127),Z472,Z472⟩,⟨(R u126 Z1546 126),Z6436,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2830,(R (R Z7650 u28 28) u116 116),Z2830,Z2830⟩,Z4543⟩,⟨⟨Z686,(R (R Z5776 u42 42) u50 50),Z686,Z686⟩,⟨(R Z1788 u39 39),Z6688,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u126 Z3301 126),(R Z7794 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R Z5201 u26 26)⟩,⟨⟨(R u84 Z945 84),(R (R Z5869 u60 60) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z6922 u28 28),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,Z3533,(R (R (R Z5382 u26 26) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5510 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1331,(R Z6228 u116 116),Z1331,Z1331⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7297 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u76 Z522 76),(R (R Z5648 u60 60) u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6492,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7729,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4639 u109 109)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,(R Z6738 u28 28),Z1828,Z1828⟩,⟨Z3328,(R Z7828 u116 116),Z3328,Z3328⟩,(R (R Z5271 u42 42) u50 50)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R u58 Z5950 58),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2052 u39 39),Z6978,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3616,(R (R Z5401 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5424 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1088,Z6032,Z1088,Z1088⟩,⟨Z2196,(R Z7058 u28 28),Z2196,Z2196⟩,Z3718⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R (R Z5549 u42 42) u60 60) u93 93),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u84 Z1422 84),Z6304,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2623,(R Z7449 u28 28),Z2623,Z2623⟩,(R Z4367 u127 127)⟩,⟨⟨(R u76 Z596 76),(R (R Z5696 u50 50) u60 60),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1704 65),(R Z6568 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2961 121),(R Z7755 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4932⟩,⟨⟨(R u65 Z840 65),(R (R Z5828 u109 109) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z6849,Z1871,Z1871⟩,Z3424,(R (R (R Z5336 u26 26) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5444 u42 42),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),Z6084,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2310,(R Z7134 u28 28),Z2310,Z2310⟩,Z3801⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5575 u50 50) u60 60) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1439 76),Z6380,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),(R Z7596 u28 28),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩,Z4451⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R Z5741 u50 50) u60 60),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1757,Z6632,Z1757,Z1757⟩,⟨(R u126 Z3199 126),Z7777,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z5031 u109 109)⟩,⟨⟨(R u84 Z903 84),(R (R Z5856 u50 50) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6872 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3471,(R Z5366 u26 26)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5493 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1219 84),Z6172,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2411,(R Z7254 u28 28),Z2411,Z2411⟩,Z3875⟩,⟨⟨(R u76 Z479 76),(R (R Z5628 u109 109) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1560,Z6452,Z1560,Z1560⟩,⟨(R Z2848 u39 39),Z7656,(R Z2848 u39 39),(R Z2848 u39 39)⟩,(R Z4579 u42 42)⟩,⟨⟨Z693,(R (R Z5782 u42 42) u127 127),Z693,Z693⟩,⟨(R u103 Z1803 103),Z6708,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u126 Z3305 126),Z7799,(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z5218 u117 117)⟩,⟨⟨(R u84 Z997 84),(R u58 Z5878 58),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6926,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,Z3547,(R (R Z5387 u26 26) u107 107)⟩⟩,⟨⟨⟨Z267,(R Z5514 u93 93),Z267,Z267⟩,⟨(R Z1339 u122 122),Z6244,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2505,(R Z7354 u28 28),Z2505,Z2505⟩,(R Z4267 u26 26)⟩,⟨⟨(R u76 Z575 76),(R Z5657 u50 50),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1649,Z6512,Z1649,Z1649⟩,⟨Z2914,(R Z7736 u28 28),Z2914,Z2914⟩,(R Z4659 u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z5799 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1832,Z6774,Z1832,Z1832⟩,⟨Z3353,Z7834,Z3353,Z3353⟩,(R (R Z5291 u109 109) u127 127)⟩,⟨⟨Z1025,Z5968,Z1025,Z1025⟩,⟨(R u103 Z2057 103),(R Z6992 u28 28),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3642,(R (R (R Z5406 u26 26) u50 50) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5429 u60 60) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R u58 Z6041 58),Z1105,Z1105⟩,⟨Z2242,Z7070,Z2242,Z2242⟩,Z3735⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u76 Z1426 76),Z6324,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2659,(R Z7526 u28 28),Z2659,Z2659⟩,(R (R Z4387 u93 93) u107 107)⟩,⟨⟨Z606,(R Z5702 u117 117),Z606,Z606⟩,⟨Z1740,(R u58 Z6577 58),Z1740,Z1740⟩,⟨(R u121 Z3046 121),(R Z7760 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4953⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5833 u60 60) u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u39 39),Z6855,(R Z1893 u39 39),(R Z1893 u39 39)⟩,Z3430,(R (R Z5346 u26 26) u50 50)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5459,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1146 7),Z6108,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z7150 u116 116),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3809⟩,⟨⟨(R u65 Z427 65),(R (R Z5580 u93 93) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6404,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u126 Z2813 126),Z7614,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4467 u127 127)⟩,⟨⟨Z657,(R (R Z5752 u60 60) u127 127),Z657,Z657⟩,⟨Z1761,Z6652,Z1761,Z1761⟩,⟨(R u126 Z3207 126),Z7781,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z5046 u50 50) u127 127)⟩,⟨⟨Z909,(R (R Z5860 u50 50) u60 60),Z909,Z909⟩,⟨Z1963,(R Z6879 u116 116),Z1963,Z1963⟩,Z3501,(R (R (R Z5374 u26 26) u42 42) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5499 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z6188,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R Z2425 u39 39),Z7261,(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3883⟩,⟨⟨Z483,(R (R Z5639 u50 50) u117 117),Z483,Z483⟩,⟨Z1579,Z6464,Z1579,Z1579⟩,⟨(R u103 Z2857 103),(R Z7690 u28 28),(R u103 Z2857 103),(R u103 Z2857 103)⟩,(R Z4603 u107 107)⟩,⟨⟨Z702,(R (R Z5786 u42 42) u60 60),Z702,Z702⟩,⟨Z1820,Z6715,Z1820,Z1820⟩,⟨Z3318,Z7808,Z3318,Z3318⟩,(R Z5230 u93 93)⟩,⟨⟨(R u84 Z1002 84),(R u58 Z5906 58),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6931,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,Z3589,(R (R Z5392 u26 26) u109 109)⟩⟩,⟨⟨⟨Z271,(R Z5518 u93 93),Z271,Z271⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z6256 u28 28),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2542 121),Z7367,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4283 u26 26) u109 109)⟩,⟨⟨(R u76 Z580 76),(R (R Z5670 u42 42) u60 60),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1658,(R Z6528 u116 116),Z1658,Z1658⟩,⟨(R Z2926 u116 116),(R Z7741 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4679 u50 50) u117 117)⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5806 u50 50) u107 107) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1836,Z6795,Z1836,Z1836⟩,⟨Z3373,(R Z7844 u116 116),Z3373,Z3373⟩,Z5304⟩,⟨⟨Z1041,Z5984,Z1041,Z1041⟩,⟨Z2070,(R Z6998 u28 28),Z2070,Z2070⟩,Z3649,(R (R Z5410 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5433 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,Z6056,Z1124,Z1124⟩,⟨(R u76 Z2281 76),Z7074,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3741⟩,⟨⟨(R u7 Z342 7),(R (R Z5561 u93 93) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u76 Z1430 76),(R Z6344 u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2663 u116 116),Z7561,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z620,(R (R Z5711 u42 42) u50 50),Z620,Z620⟩,⟨Z1746,(R u58 Z6589 58),Z1746,Z1746⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7764 u28 28) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z859,(R (R Z5841 u50 50) u60 60),Z859,Z859⟩,⟨(R u103 Z1898 103),Z6859,(R u103 Z1898 103),(R u103 Z1898 103)⟩,Z3446,(R (R Z5353 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5473 u107 107) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1191,Z6124,Z1191,Z1191⟩,⟨(R u126 Z2390 126),Z7185,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3824⟩,⟨⟨Z436,(R (R (R Z5586 u60 60) u93 93) u127 127),Z436,Z436⟩,⟨(R u126 Z1541 126),Z6416,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2821 u117 117),(R Z7646 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4523 u109 109)⟩,⟨⟨Z679,(R (R Z5768 u42 42) u50 50),Z679,Z679⟩,⟨Z1765,Z6672,Z1765,Z1765⟩,⟨Z3231,Z7788,Z3231,Z3231⟩,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R Z938 u20 20),(R (R Z5864 u60 60) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1973,Z6905,Z1973,Z1973⟩,Z3519,(R (R (R Z5378 u26 26) u42 42) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5505 u117 117) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1276 121),Z6208,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2459,Z7277,Z2459,Z2459⟩,(R Z4059 u26 26)⟩,⟨⟨Z493,(R Z5643 u117 117),Z493,Z493⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z6480,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2885,(R (R Z7695 u28 28) u116 116),Z2885,Z2885⟩,(R Z4623 u109 109)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5790 u50 50) u107 107) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1824,Z6720,Z1824,Z1824⟩,⟨Z3322,(R Z7815 u116 116),Z3322,Z3322⟩,(R Z5246 u127 127)⟩,⟨⟨(R u84 Z1010 84),(R u58 Z5926 58),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2041,(R Z6972 u28 28),Z2041,Z2041⟩,Z3596,(R (R Z5397 u26 26) u50 50)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5524 u93 93) u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1384,Z6272,Z1384,Z1384⟩,⟨(R (R Z2607 u116 116) u122 122),Z7388,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,(R Z4295 u26 26)⟩,⟨⟨(R u76 Z585 76),(R (R Z5679 u107 107) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1672 1),(R u58 (R Z6541 u28 28) 58),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2930 u116 116),(R Z7745 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4699⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5816 u60 60) u107 107) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1848,(R Z6841 u28 28),Z1848,Z1848⟩,⟨Z3380,(R Z7849 u116 116),Z3380,Z3380⟩,(R (R Z5308 u60 60) u117 117)⟩,⟨⟨Z1049,Z5996,Z1049,Z1049⟩,⟨Z2164,Z7004,Z2164,Z2164⟩,Z3670,(R (R Z5415 u26 26) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5421 u42 42) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R Z6024 u116 116),Z1077,Z1077⟩,⟨(R Z2187 u122 122),(R Z7032 u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3689⟩,⟨⟨(R u7 Z309 7),(R (R Z5538 u93 93) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1392,Z6292,Z1392,Z1392⟩,⟨Z2613,Z7437,Z2613,Z2613⟩,(R Z4315 u93 93)⟩,⟨⟨(R u76 Z591 76),(R Z5692 u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1700 65),(R u58 (R Z6557 u28 28) 58),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2958 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4715 u60 60) u117 117)⟩,⟨⟨(R u1 Z814 1),(R (R Z5822 u109 109) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u116 116),(R (R Z6846 u28 28) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3388,(R (R Z5321 u26 26) u50 50)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5438,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),Z6076,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2287 76),(R Z7128 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3762⟩,⟨⟨(R u1 Z392 1),(R (R Z5568 u93 93) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1436 76),(R Z6364 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2735,(R Z7593 u28 28),Z2735,Z2735⟩,(R Z4435 u107 107)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z5730 u60 60) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1754,Z6604,Z1754,Z1754⟩,⟨(R u126 Z3195 126),Z7771,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z5008 u117 117)⟩,⟨⟨(R u84 Z894 84),(R (R Z5853 u50 50) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1931,Z6866,Z1931,Z1931⟩,Z3456,(R (R Z5359 u26 26) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5486 u60 60) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1206,Z6148,Z1206,Z1206⟩,⟨Z2402,(R Z7250 u28 28),Z2402,Z2402⟩,Z3861⟩,⟨⟨Z473,(R (R Z5624 u107 107) u127 127),Z473,Z473⟩,⟨Z1553,Z6440,Z1553,Z1553⟩,⟨Z2836,Z7653,Z2836,Z2836⟩,(R Z4551 u127 127)⟩,⟨⟨Z687,(R (R (R Z5777 u42 42) u50 50) u60 60),Z687,Z687⟩,⟨(R Z1790 u39 39),Z6692,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u126 Z3302 126),Z7795,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z5206 u26 26) u60 60)⟩,⟨⟨(R u84 Z947 84),(R (R (R Z5871 u60 60) u117 117) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6923,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,Z3534,(R (R Z5383 u26 26) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5511 u42 42) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1336 u122 122),Z6232,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2501,Z7299,Z2501,Z2501⟩,Z4227⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z5649 u117 117) u127 127),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1637,(R Z6496 u28 28),Z1637,Z1637⟩,⟨Z2908,(R Z7733 u28 28),Z2908,Z2908⟩,(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R u7 Z720 7),(R (R Z5796 u50 50) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,(R Z6754 u28 28),Z1829,Z1829⟩,⟨Z3335,Z7829,Z3335,Z3335⟩,(R (R Z5275 u42 42) u60 60)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5956,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z2053 u39 39),Z6979,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z3619,(R (R Z5402 u26 26) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5425 u50 50) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6036,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2198,Z7060,Z2198,Z2198⟩,Z3719⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5550 u42 42) u93 93) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u76 Z1423 76),Z6308,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2632,(R (R Z7451 u28 28) u116 116),Z2632,Z2632⟩,(R Z4371 u93 93)⟩,⟨⟨(R u76 Z597 76),(R Z5698 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1706,(R u58 Z6569 58),Z1706,Z1706⟩,⟨(R u121 Z2962 121),(R Z7756 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4948 u26 26) u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z5829 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,Z6851,Z1876,Z1876⟩,Z3425,(R (R (R Z5338 u26 26) u60 60) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5453 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R u58 Z6089 58),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z7136 u28 28),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3803⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5576 u50 50) u93 93) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6384,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2745 u49 49) u61 61),Z7598,(R (R Z2745 u49 49) u61 61),(R (R Z2745 u49 49) u61 61)⟩,(R Z4453 u117 117)⟩,⟨⟨Z652,(R Z5746 u127 127),Z652,Z652⟩,⟨Z1758,Z6636,Z1758,Z1758⟩,⟨(R u126 Z3201 126),Z7778,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z5042 u50 50)⟩,⟨⟨(R u84 Z904 84),(R (R Z5857 u50 50) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1951,Z6874,Z1951,Z1951⟩,Z3495,(R Z5370 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5494 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1221 84),Z6176,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2413,(R (R Z7255 u28 28) u116 116),Z2413,Z2413⟩,Z3880⟩,⟨⟨(R u76 Z480 76),(R (R Z5631 u109 109) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1566,(R Z6456 u28 28),Z1566,Z1566⟩,⟨(R Z2849 u39 39),Z7657,(R Z2849 u39 39),(R Z2849 u39 39)⟩,(R (R Z4583 u42 42) u60 60)⟩,⟨⟨Z699,(R (R Z5783 u42 42) u117 117),Z699,Z699⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R u58 Z6709 58) u116 116),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u126 Z3306 126),(R Z7801 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z5221 u127 127)⟩,⟨⟨(R u84 Z998 84),(R u58 Z5890 58),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6927,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,Z3550,(R (R (R Z5388 u26 26) u60 60) u107 107)⟩⟩,⟨⟨⟨Z268,(R (R Z5515 u50 50) u93 93),Z268,Z268⟩,⟨(R Z1340 u122 122),(R u58 Z6245 58),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2506,(R Z7357 u28 28),Z2506,Z2506⟩,(R Z4271 u26 26)⟩,⟨⟨(R u76 Z576 76),(R Z5661 u60 60),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1654,Z6516,Z1654,Z1654⟩,⟨Z2920,(R Z7737 u28 28),Z2920,Z2920⟩,Z4663⟩,⟨⟨Z758,(R (R Z5800 u60 60) u107 107),Z758,Z758⟩,⟨Z1833,(R Z6777 u116 116),Z1833,Z1833⟩,⟨Z3357,(R Z7835 u116 116),Z3357,Z3357⟩,(R (R Z5299 u50 50) u117 117)⟩,⟨⟨Z1027,Z5972,Z1027,Z1027⟩,⟨(R u103 Z2059 103),(R Z6993 u28 28),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3644,(R (R (R Z5407 u26 26) u50 50) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5430 u93 93) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z6044,Z1108,Z1108⟩,⟨Z2247,Z7071,Z2247,Z2247⟩,Z3737⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1427,Z6328,Z1427,Z1427⟩,⟨(R Z2660 u116 116),(R (R Z7529 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨Z609,(R (R Z5703 u60 60) u117 117),Z609,Z609⟩,⟨Z1741,Z6580,Z1741,Z1741⟩,⟨(R u121 Z3048 121),(R (R Z7761 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4965 u127 127)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1894 u39 39),Z6856,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3441,(R (R Z5348 u26 26) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5460 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),Z6112,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2321 u41 41) u61 61),(R Z7168 u116 116),(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,Z3818⟩,⟨⟨(R u65 Z428 65),(R (R Z5581 u93 93) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6408,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2815 126),Z7615,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4495⟩,⟨⟨Z663,(R (R (R Z5757 u42 42) u107 107) u117 117),Z663,Z663⟩,⟨Z1762,Z6656,Z1762,Z1762⟩,⟨(R u126 Z3208 126),Z7782,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z5047 u117 117)⟩,⟨⟨Z915,(R (R Z5861 u50 50) u127 127),Z915,Z915⟩,⟨Z1969,(R Z6881 u116 116),Z1969,Z1969⟩,Z3503,(R (R Z5375 u26 26) u42 42)⟩⟩,⟨⟨⟨Z141,Z5500,Z141,Z141⟩,⟨(R u121 Z1265 121),Z6192,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2427 u39 39),Z7262,(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3884⟩,⟨⟨Z484,(R Z5640 u50 50),Z484,Z484⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6468,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7692 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨Z703,(R (R Z5787 u42 42) u127 127),Z703,Z703⟩,⟨Z1821,Z6716,Z1821,Z1821⟩,⟨Z3319,Z7809,Z3319,Z3319⟩,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u84 Z1004 84),(R u58 Z5910 58),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z6936 u28 28),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,Z3591,(R (R Z5394 u26 26) u109 109)⟩⟩,⟨⟨⟨Z293,(R (R Z5519 u60 60) u93 93),Z293,Z293⟩,⟨Z1372,Z6260,Z1372,Z1372⟩,⟨(R u121 Z2547 121),(R Z7368 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4285 u26 26)⟩,⟨⟨(R u76 Z581 76),(R (R Z5672 u107 107) u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1659,Z6532,Z1659,Z1659⟩,⟨(R Z2927 u116 116),(R Z7742 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R Z4683 u50 50)⟩,⟨⟨Z782,(R (R Z5810 u107 107) u127 127),Z782,Z782⟩,⟨Z1837,Z6818,Z1837,Z1837⟩,⟨Z3375,Z7845,Z3375,Z3375⟩,(R Z5305 u60 60)⟩,⟨⟨Z1044,Z5988,Z1044,Z1044⟩,⟨(R Z2082 u72 72),(R (R Z6999 u28 28) u116 116),(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z3651,(R (R Z5412 u26 26) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5434 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,Z6060,Z1125,Z1125⟩,⟨Z2282,Z7075,Z2282,Z2282⟩,Z3754⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1431 84),Z6348,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2664 u116 116),Z7572,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4411 u93 93)⟩,⟨⟨Z621,(R (R Z5715 u42 42) u60 60),Z621,Z621⟩,⟨Z1749,Z6592,Z1749,Z1749⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7766 u28 28) u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R Z4983 u109 109)⟩,⟨⟨Z864,(R (R Z5842 u50 50) u127 127),Z864,Z864⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6860,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,Z3447,(R (R Z5354 u26 26) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5474 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1197,Z6128,Z1197,Z1197⟩,⟨(R u126 Z2391 126),(R Z7192 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3826⟩,⟨⟨Z440,(R Z5590 u109 109),Z440,Z440⟩,⟨(R u126 Z1542 126),Z6424,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2825,(R Z7647 u28 28),Z2825,Z2825⟩,Z4527⟩,⟨⟨Z680,(R (R Z5770 u42 42) u117 117),Z680,Z680⟩,⟨Z1767,(R u58 Z6677 58),Z1767,Z1767⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7789 u116 116),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,(R Z5055 u127 127)⟩,⟨⟨(R Z940 u20 20),(R Z5866 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1974,(R Z6907 u28 28),Z1974,Z1974⟩,Z3521,(R (R Z5379 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5507 u127 127),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u121 Z1277 121),Z6212,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2461,Z7283,Z2461,Z2461⟩,Z4103⟩,⟨⟨(R Z514 u12 12),Z5644,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1606,Z6484,Z1606,Z1606⟩,⟨Z2888,(R Z7696 u28 28),Z2888,Z2888⟩,(R Z4631 u109 109)⟩,⟨⟨(R u7 Z713 7),(R (R Z5791 u107 107) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,(R Z6721 u28 28),Z1825,Z1825⟩,⟨Z3324,Z7823,Z3324,Z3324⟩,(R Z5262 u50 50)⟩,⟨⟨(R u84 Z1013 84),(R u58 Z5930 58),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2042,Z6973,Z2042,Z2042⟩,Z3610,(R Z5398 u26 26)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5530 u60 60) u93 93),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1388,Z6276,Z1388,Z1388⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7390 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R (R Z4299 u26 26) u117 117)⟩,⟨⟨(R u76 Z587 76),(R Z5680 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1689 65),(R Z6544 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2954 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4703 u60 60)⟩,⟨⟨Z800,(R (R Z5817 u50 50) u109 109),Z800,Z800⟩,⟨Z1855,(R Z6842 u28 28),Z1855,Z1855⟩,⟨Z3382,(R Z7851 u116 116),Z3382,Z3382⟩,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z6004,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2177,Z7006,Z2177,Z2177⟩,Z3671,(R (R (R Z5417 u26 26) u60 60) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5422 u93 93) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,Z6028,Z1079,Z1079⟩,⟨(R Z2188 u122 122),Z7033,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3690⟩,⟨⟨(R u7 Z311 7),(R (R Z5541 u93 93) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1393,Z6296,Z1393,Z1393⟩,⟨Z2619,(R Z7446 u28 28),Z2619,Z2619⟩,Z4319⟩,⟨⟨(R u76 Z593 76),(R (R Z5694 u50 50) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1701 65),(R Z6560 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2959 121),(R Z7753 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5826 u50 50) u60 60) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u116 116),(R Z6847 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3390,(R (R Z5323 u26 26) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5439 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),(R u58 Z6077 58),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2288 76),(R Z7131 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3763⟩,⟨⟨(R u1 Z398 1),(R (R Z5571 u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6368,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z7594 u28 28),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,(R Z4439 u109 109)⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R Z5731 u109 109) u127 127),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1755,Z6620,Z1755,Z1755⟩,⟨(R u126 Z3197 126),(R Z7774 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z5010 u60 60)⟩,⟨⟨Z897,(R Z5854 u50 50),Z897,Z897⟩,⟨Z1937,(R Z6867 u116 116),Z1937,Z1937⟩,Z3458,(R Z5360 u26 26)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5487 u109 109) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1207 u20 20),Z6152,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2404,(R Z7251 u28 28),Z2404,Z2404⟩,Z3866⟩,⟨⟨Z476,(R Z5625 u109 109),Z476,Z476⟩,⟨Z1554,(R Z6444 u116 116),Z1554,Z1554⟩,⟨Z2840,Z7654,Z2840,Z2840⟩,(R (R Z4559 u42 42) u109 109)⟩,⟨⟨Z689,(R (R Z5779 u42 42) u117 117),Z689,Z689⟩,⟨(R Z1791 u39 39),(R Z6704 u116 116),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u126 Z3303 126),(R Z7796 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z5208 u93 93)⟩,⟨⟨(R u84 Z952 84),(R (R Z5872 u60 60) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6924,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,Z3545,(R (R Z5385 u26 26) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5512 u93 93) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1337 u122 122),Z6236,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2502,Z7300,Z2502,Z2502⟩,(R Z4251 u127 127)⟩,⟨⟨(R u76 Z573 76),(R Z5651 u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1638,Z6500,Z1638,Z1638⟩,⟨Z2912,(R Z7734 u28 28),Z2912,Z2912⟩,(R Z4651 u50 50)⟩,⟨⟨(R u7 Z722 7),(R Z5797 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,Z6764,Z1830,Z1830⟩,⟨Z3351,(R Z7830 u116 116),Z3351,Z3351⟩,(R (R Z5284 u107 107) u127 127)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5960,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2054 u39 39),(R Z6982 u28 28),(R Z2054 u39 39),(R Z2054 u39 39)⟩,Z3620,(R (R Z5403 u26 26) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5426 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u58 Z6037 58),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2207,Z7061,Z2207,Z2207⟩,Z3722⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5551 u93 93) u107 107) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1424,(R Z6312 u28 28),Z1424,Z1424⟩,⟨Z2655,(R Z7452 u28 28),Z2655,Z2655⟩,(R Z4379 u93 93)⟩,⟨⟨(R u76 Z598 76),Z5699,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1712,Z6572,Z1712,Z1712⟩,⟨(R u121 Z2963 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4950 u26 26) u60 60)⟩,⟨⟨(R u65 Z845 65),(R (R Z5831 u109 109) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z6853,Z1879,Z1879⟩,Z3427,(R (R Z5343 u26 26) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5455 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),Z6092,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z7137,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3806⟩,⟨⟨(R u65 Z422 65),(R (R Z5577 u93 93) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,Z6392,Z1461,Z1461⟩,⟨(R u126 Z2809 126),(R Z7603 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4455 u117 117)⟩,⟨⟨Z653,(R Z5750 u60 60),Z653,Z653⟩,⟨Z1759,Z6644,Z1759,Z1759⟩,⟨(R u126 Z3202 126),Z7779,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z5044 u50 50)⟩,⟨⟨(R u84 Z905 84),(R (R (R Z5858 u50 50) u60 60) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1954,Z6875,Z1954,Z1954⟩,Z3498,(R (R Z5371 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5496 u50 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1223,Z6180,Z1223,Z1223⟩,⟨Z2417,(R Z7256 u28 28),Z2417,Z2417⟩,Z3881⟩,⟨⟨(R u76 Z481 76),Z5633,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1568,(R u58 Z6457 58),Z1568,Z1568⟩,⟨(R Z2850 u39 39),(R Z7658 u116 116),(R Z2850 u39 39),(R Z2850 u39 39)⟩,(R (R Z4587 u42 42) u127 127)⟩,⟨⟨Z700,(R (R (R Z5784 u42 42) u60 60) u117 117),Z700,Z700⟩,⟨Z1818,(R Z6712 u116 116),Z1818,Z1818⟩,⟨(R Z3315 u127 127),Z7803,(R Z3315 u127 127),(R Z3315 u127 127)⟩,(R Z5222 u93 93)⟩,⟨⟨(R u84 Z999 84),(R u58 Z5898 58),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6928,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,Z3572,(R (R Z5390 u26 26) u109 109)⟩⟩,⟨⟨⟨Z269,(R Z5516 u93 93),Z269,Z269⟩,⟨Z1341,Z6248,Z1341,Z1341⟩,⟨(R u121 Z2535 121),(R Z7359 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4275 u26 26) u42 42)⟩,⟨⟨(R u76 Z577 76),(R (R Z5666 u42 42) u50 50),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1655,Z6520,Z1655,Z1655⟩,⟨Z2924,(R Z7738 u28 28),Z2924,Z2924⟩,(R Z4671 u127 127)⟩,⟨⟨Z774,(R (R Z5804 u50 50) u107 107),Z774,Z774⟩,⟨Z1834,(R Z6783 u28 28),Z1834,Z1834⟩,⟨Z3359,Z7837,Z3359,Z3359⟩,(R (R Z5301 u50 50) u60 60)⟩,⟨⟨Z1032,Z5976,Z1032,Z1032⟩,⟨(R u103 Z2062 103),(R Z6996 u28 28),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z3645,(R (R Z5408 u26 26) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5431,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z6048,Z1114,Z1114⟩,⟨Z2279,(R Z7072 u28 28),Z2279,Z2279⟩,Z3738⟩,⟨⟨(R u7 Z340 7),(R (R Z5559 u93 93) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6332,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2661 u116 116),Z7534,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4403 u93 93)⟩,⟨⟨Z615,(R (R Z5704 u117 117) u127 127),Z615,Z615⟩,⟨Z1743,(R u58 Z6581 58),Z1743,Z1743⟩,⟨(R u121 Z3059 121),(R Z7762 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4966 u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R Z5836 u109 109) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1895 u39 39),Z6857,(R Z1895 u39 39),(R Z1895 u39 39)⟩,Z3443,(R (R Z5350 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5463 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1149 7),Z6116,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2386 126),(R Z7178 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3821⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R u58 (R Z6409 u28 28) 58),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R u126 Z2816 126),(R Z7630 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4511 u127 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5759 u42 42) u60 60) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1763,Z6664,Z1763,Z1763⟩,⟨(R u126 Z3209 126),Z7784,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z5048⟩,⟨⟨Z917,(R (R (R Z5862 u50 50) u60 60) u127 127),Z917,Z917⟩,⟨Z1971,(R Z6891 u28 28),Z1971,Z1971⟩,Z3505,(R (R (R Z5376 u26 26) u42 42) u50 50)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5502 u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u121 Z1270 121),(R Z6196 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),Z7275,(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127)⟩,Z3885⟩,⟨⟨Z485,(R (R Z5641 u50 50) u60 60),Z485,Z485⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z6472,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2878,(R Z7693 u28 28),Z2878,Z2878⟩,(R Z4611 u107 107)⟩,⟨⟨Z704,(R (R (R Z5788 u42 42) u60 60) u127 127),Z704,Z704⟩,⟨Z1822,Z6717,Z1822,Z1822⟩,⟨Z3320,(R Z7810 u116 116),Z3320,Z3320⟩,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u84 Z1007 84),(R u58 (R Z5914 u28 28) 58),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u103 Z2024 103),Z6938,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3594,(R (R (R Z5395 u26 26) u60 60) u109 109)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5520 u93 93) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1373,Z6264,Z1373,Z1373⟩,⟨(R u121 Z2548 121),Z7372,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4287 u26 26)⟩,⟨⟨(R u76 Z582 76),(R Z5673 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1663 1),(R u58 (R Z6533 u28 28) 58),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2928,(R Z7743 u28 28),Z2928,Z2928⟩,(R (R Z4691 u50 50) u127 127)⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5812 u60 60) u107 107) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1838,(R Z6839 u28 28),Z1838,Z1838⟩,⟨Z3376,(R Z7846 u116 116),Z3376,Z3376⟩,(R Z5306 u127 127)⟩,⟨⟨Z1046,(R Z5992 u28 28),Z1046,Z1046⟩,⟨(R u121 Z2117 121),(R Z7000 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3663,(R (R (R Z5413 u26 26) u60 60) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5435 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,(R Z6064 u28 28),Z1126,Z1126⟩,⟨(R u76 Z2283 76),(R Z7108 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3756⟩,⟨⟨(R u7 Z344 7),(R (R Z5563 u93 93) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u76 Z1432 76),Z6352,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2665,(R Z7588 u28 28),Z2665,Z2665⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z623,(R (R Z5717 u107 107) u109 109),Z623,Z623⟩,⟨Z1750,(R Z6596 u116 116),Z1750,Z1750⟩,⟨(R Z3120 u122 122),(R Z7767 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4990 u127 127)⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z5846 u127 127),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1924,(R Z6861 u116 116),Z1924,Z1924⟩,Z3449,(R Z5356 u26 26)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5479 u60 60) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1198,(R Z6132 u28 28),Z1198,Z1198⟩,⟨(R u126 Z2393 126),Z7199,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3829⟩,⟨⟨(R u76 Z469 76),(R Z5597 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u126 Z1544 126),Z6428,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2826,(R Z7648 u28 28),Z2826,Z2826⟩,Z4535⟩,⟨⟨Z681,(R (R Z5772 u42 42) u60 60),Z681,Z681⟩,⟨Z1773,Z6680,Z1773,Z1773⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7791,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,(R (R Z5056 u60 60) u127 127)⟩,⟨⟨(R Z942 u20 20),(R Z5867 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1975,Z6913,Z1975,Z1975⟩,Z3524,(R (R (R Z5380 u26 26) u42 42) u60 60)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z5508 u60 60) u127 127),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1282 u93 93),Z6216,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2463,(R Z7288 u116 116),Z2463,Z2463⟩,(R Z4119 u127 127)⟩,⟨⟨(R Z515 u12 12),(R Z5646 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1614,(R Z6488 u116 116),Z1614,Z1614⟩,⟨Z2897,Z7723,Z2897,Z2897⟩,(R (R Z4633 u109 109) u117 117)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1826,Z6732,Z1826,Z1826⟩,⟨Z3325,Z7824,Z3325,Z3325⟩,(R Z5266 u60 60)⟩,⟨⟨(R u84 Z1017 84),(R u58 Z5934 58),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2044,Z6975,Z2044,Z2044⟩,Z3613,(R (R Z5399 u26 26) u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5531 u93 93) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1389,Z6280,Z1389,Z1389⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7393 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R Z4303 u26 26)⟩,⟨⟨(R u76 Z588 76),(R Z5682 u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1692 65),(R Z6548 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2955 121),(R Z7749 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4707 u127 127)⟩,⟨⟨(R u76 Z803 76),(R Z5818 u109 109),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1857,(R Z6843 u28 28),Z1857,Z1857⟩,⟨Z3384,(R Z7852 u116 116),Z3384,Z3384⟩,(R Z5311 u127 127)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6008,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R Z2183 u122 122),Z7023,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3675,(R Z5418 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5423 u93 93) u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1082,(R u58 Z6029 58),Z1082,Z1082⟩,⟨Z2194,Z7045,Z2194,Z2194⟩,Z3691⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5545 u42 42) u50 50) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1421,Z6300,Z1421,Z1421⟩,⟨Z2620,(R Z7448 u28 28),Z2620,Z2620⟩,Z4351⟩,⟨⟨(R u76 Z595 76),(R Z5695 u50 50),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1703 65),(R u58 (R Z6565 u28 28) 58),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2960 121),(R Z7754 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4727 u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5827 u50 50) u109 109) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u116 116),Z6848,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3422,(R (R Z5333 u26 26) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5441 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),Z6080,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2289 u107 107),(R Z7132 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3800⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5573 u50 50) u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1438 84),Z6376,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7595 u28 28) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4443⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5736 u60 60),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1756,Z6628,Z1756,Z1756⟩,⟨(R u126 Z3198 126),Z7776,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z5019 u42 42) u60 60)⟩,⟨⟨(R u84 Z901 84),(R (R Z5855 u50 50) u60 60),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6869,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3469,(R (R Z5361 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5489,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1208 u20 20),Z6168,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2407,(R Z7252 u28 28),Z2407,Z2407⟩,Z3868⟩,⟨⟨(R u76 Z478 76),(R Z5627 u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1557,Z6448,Z1557,Z1557⟩,⟨Z2843,Z7655,Z2843,Z2843⟩,(R Z4571 u42 42)⟩,⟨⟨Z692,(R Z5780 u42 42),Z692,Z692⟩,⟨(R u103 Z1797 103),(R u58 Z6705 58),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u126 Z3304 126),Z7798,(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z5209⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R u58 Z5874 58),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6925,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,Z3546,(R (R (R Z5386 u26 26) u107 107) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5513 u93 93) u109 109),Z247,Z247⟩,⟨(R Z1338 u122 122),Z6240,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2504,Z7304,Z2504,Z2504⟩,(R Z4263 u26 26)⟩,⟨⟨(R u76 Z574 76),(R (R Z5652 u60 60) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1640,Z6508,Z1640,Z1640⟩,⟨Z2913,(R Z7735 u28 28),Z2913,Z2913⟩,Z4655⟩,⟨⟨(R u7 Z723 7),(R (R Z5798 u107 107) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,Z6771,Z1831,Z1831⟩,⟨Z3352,Z7831,Z3352,Z3352⟩,(R Z5287 u109 109)⟩,⟨⟨Z1023,Z5964,Z1023,Z1023⟩,⟨(R Z2055 u39 39),Z6988,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z3635,(R (R (R Z5404 u26 26) u50 50) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5427 u93 93) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1103,Z6040,Z1103,Z1103⟩,⟨(R (R Z2210 u41 41) u59 59),Z7068,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3733⟩,⟨⟨(R u7 Z337 7),(R (R Z5552 u93 93) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1425 84),Z6316,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2658,Z7471,Z2658,Z2658⟩,(R (R Z4383 u42 42) u93 93)⟩,⟨⟨Z599,(R Z5701 u127 127),Z599,Z599⟩,⟨(R Z1735 u50 50),Z6576,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7759 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4952 u93 93)⟩,⟨⟨(R u65 Z847 65),(R (R Z5832 u109 109) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R Z6854 u116 116),Z1888,Z1888⟩,Z3428,(R Z5345 u26 26)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5456 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),Z6100,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7147,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3808⟩,⟨⟨(R u65 Z424 65),(R Z5578 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z6400,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u126 Z2812 126),Z7604,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4459⟩,⟨⟨Z654,(R Z5751 u127 127),Z654,Z654⟩,⟨Z1760,(R Z6648 u116 116),Z1760,Z1760⟩,⟨(R u126 Z3203 126),(R Z7780 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z5045 u50 50) u60 60)⟩,⟨⟨(R u84 Z906 84),(R (R (R Z5859 u50 50) u117 117) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1957,(R Z6876 u116 116),Z1957,Z1957⟩,Z3500,(R (R (R Z5373 u26 26) u42 42) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5498 u50 50) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1226 84),Z6184,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2423 u39 39),Z7258,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3882⟩,⟨⟨(R u76 Z482 76),(R Z5637 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1569,Z6460,Z1569,Z1569⟩,⟨(R Z2851 u39 39),Z7679,(R Z2851 u39 39),(R Z2851 u39 39)⟩,(R Z4595 u107 107)⟩,⟨⟨Z701,(R (R (R Z5785 u42 42) u117 117) u127 127),Z701,Z701⟩,⟨Z1819,Z6713,Z1819,Z1819⟩,⟨Z3317,(R Z7806 u116 116),Z3317,Z3317⟩,(R (R Z5227 u93 93) u109 109)⟩,⟨⟨(R u84 Z1001 84),(R u58 Z5902 58),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6929,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,Z3575,(R (R (R Z5391 u26 26) u50 50) u109 109)⟩⟩,⟨⟨⟨Z270,(R (R Z5517 u93 93) u117 117),Z270,Z270⟩,⟨Z1358,Z6252,Z1358,Z1358⟩,⟨(R u121 Z2541 121),Z7364,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4279 u26 26) u107 107)⟩,⟨⟨(R u76 Z579 76),(R (R Z5668 u42 42) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1656,Z6524,Z1656,Z1656⟩,⟨(R Z2925 u116 116),(R (R Z7739 u28 28) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4675 u50 50)⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5805 u50 50) u60 60) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1835,Z6794,Z1835,Z1835⟩,⟨Z3372,(R Z7838 u116 116),Z3372,Z3372⟩,(R Z5303 u117 117)⟩,⟨⟨Z1038,Z5980,Z1038,Z1038⟩,⟨(R u103 Z2064 103),(R Z6997 u28 28),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z3647,(R Z5409 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5432,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1123,Z6052,Z1123,Z1123⟩,⟨Z2280,Z7073,Z2280,Z2280⟩,Z3739⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5560 u50 50) u93 93) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1429 84),Z6340,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2662 u116 116),Z7557,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z618,(R Z5706 u127 127),Z618,Z618⟩,⟨Z1744,Z6584,Z1744,Z1744⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7763 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5837 u60 60) u109 109) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u39 39),Z6858,(R Z1897 u39 39),(R Z1897 u39 39)⟩,Z3445,(R Z5352 u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5472 u42 42) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,Z6120,Z1182,Z1182⟩,⟨(R u126 Z2388 126),Z7179,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3823⟩,⟨⟨(R u65 Z431 65),(R (R Z5585 u93 93) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1539 126),(R Z6412 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2818 126),Z7631,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4519 u107 107)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5766 u42 42) u60 60) u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1764,(R Z6668 u116 116),Z1764,Z1764⟩,⟨(R u126 (R Z3210 u122 122) 126),(R Z7785 u116 116),(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩,(R Z5050 u127 127)⟩,⟨⟨Z928,(R Z5863 u117 117),Z928,Z928⟩,⟨Z1972,Z6894,Z1972,Z1972⟩,Z3517,(R (R Z5377 u26 26) u42 42)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5503 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1271 121),Z6200,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2454,(R Z7276 u116 116),Z2454,Z2454⟩,Z3886⟩,⟨⟨Z486,(R (R Z5642 u50 50) u127 127),Z486,Z486⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z6476,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2884,(R Z7694 u28 28),Z2884,Z2884⟩,(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z5789 u107 107) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1823,Z6719,Z1823,Z1823⟩,⟨Z3321,(R Z7813 u116 116),Z3321,Z3321⟩,(R Z5243 u117 117)⟩,⟨⟨(R u84 Z1008 84),(R u58 Z5918 58),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2030,Z6939,Z2030,Z2030⟩,Z3595,(R (R (R Z5396 u26 26) u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5522 u42 42) u93 93),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1379,Z6268,Z1379,Z1379⟩,⟨Z2596,(R Z7375 u116 116),Z2596,Z2596⟩,(R (R Z4291 u26 26) u50 50)⟩,⟨⟨(R u76 Z583 76),(R (R Z5678 u60 60) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1666 1),(R Z6536 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2929 u116 116),(R Z7744 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R Z4695 u117 117)⟩,⟨⟨(R u76 Z796 76),(R (R Z5815 u107 107) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1845,(R Z6840 u28 28),Z1845,Z1845⟩,⟨Z3378,Z7847,Z3378,Z3378⟩,(R Z5307 u117 117)⟩,⟨⟨Z1047,(R u58 Z5993 58),Z1047,Z1047⟩,⟨(R u121 Z2119 121),Z7003,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3666,(R (R (R Z5414 u26 26) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5436,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1127,Z6068,Z1127,Z1127⟩,⟨(R u76 Z2284 76),(R Z7118 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3759⟩,⟨⟨Z387,(R (R (R Z5564 u60 60) u93 93) u109 109),Z387,Z387⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6356,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2672,(R Z7591 u28 28),Z2672,Z2672⟩,Z4427⟩,⟨⟨Z625,(R (R Z5723 u60 60) u107 107),Z625,Z625⟩,⟨Z1752,(R u58 Z6597 58),Z1752,Z1752⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7768 u28 28) u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,(R Z5000 u60 60)⟩,⟨⟨(R u84 Z891 84),(R (R Z5848 u60 60) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1925,Z6864,Z1925,Z1925⟩,Z3451,(R (R Z5357 u26 26) u50 50)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5480 u107 107) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1203 u20 20),Z6136,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2394 126),Z7220,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3830⟩,⟨⟨(R u76 Z470 76),(R Z5607 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1545 126),Z6432,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2827,(R Z7649 u28 28),Z2827,Z2827⟩,(R Z4539 u117 117)⟩,⟨⟨Z683,(R (R (R Z5775 u42 42) u50 50) u117 117),Z683,Z683⟩,⟨(R Z1787 u39 39),(R Z6684 u116 116),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z7793,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,(R Z5197 u26 26)⟩,⟨⟨Z943,(R (R Z5868 u60 60) u127 127),Z943,Z943⟩,⟨Z1976,Z6920,Z1976,Z1976⟩,Z3531,(R (R (R Z5381 u26 26) u42 42) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5509 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1322,Z6224,Z1322,Z1322⟩,⟨(R (R Z2475 u46 46) u64 64),Z7289,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,(R Z4191 u26 26)⟩,⟨⟨Z519,(R Z5647 u117 117),Z519,Z519⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u58 Z6489 58),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7728 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5794 u60 60) u107 107) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,Z6733,Z1827,Z1827⟩,⟨Z3326,(R Z7825 u116 116),Z3326,Z3326⟩,(R Z5267 u127 127)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R u58 Z5942 58),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2047,Z6976,Z2047,Z2047⟩,Z3614,(R Z5400 u26 26)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5534 u93 93) u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1390,Z6284,Z1390,Z1390⟩,⟨(R Z2611 u122 122),Z7425,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R (R Z4307 u26 26) u60 60)⟩,⟨⟨(R u76 Z589 76),(R (R Z5685 u60 60) u109 109),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1694 65),(R Z6552 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2956 121),(R Z7750 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4709 u117 117)⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5819 u109 109) u117 117),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R Z1865 u116 116),(R Z6844 u28 28),(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z3385,(R (R Z5312 u60 60) u127 127)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z6012,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R Z2185 u122 122),Z7027,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3677,(R Z5419 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24983 ok24983)
