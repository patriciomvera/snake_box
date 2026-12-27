import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s25477 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080300084) (lf 90117) (lf 90117)) (node (lf 12282355879) (lf 8634112164368642523208) (lf 12282355879) (lf 12282355879)) (node (lf 47834057990211) (lf 7969669061156398088212) (lf 47834057990211) (lf 47834057990211)) (lf 7583957040)) (node (node (lf 106507) (lf 136355548954736) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1103500665894404116) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 7674755344256643710998) (lf 112713566560397) (lf 112713566560397)) (lf 3318163)) (node (node (lf 1543675923) (lf 7379562419573154644020) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 6272631650169745866760) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106603593) (lf 7453232293481722200100) (lf 48934106603593) (lf 48934106603593)) (lf 3342663)) (node (node (lf 87971467575436) (lf 8412616119798322495546) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362584096) (lf 7674512144379207122956) (lf 4362584096) (lf 4362584096)) (node (lf 1892581) (lf 7453376411968333201450) (lf 1892581) (lf 1892581)) (lf 100064886997046))) (node (node (node (lf 1138823) (lf 125356808634426) (lf 1138823) (lf 1138823)) (node (lf 12416491657) (lf 9150639015030982262860) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 7453223277486374420500) (lf 40136939708425) (lf 40136939708425)) (lf 64877763379250)) (node (node (lf 112710479126669) (lf 1035913683047989276) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 1103496271471706186) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 6272640667264605274138) (lf 1712209) (lf 1712209)) (lf 3260687)) (node (node (lf 46732801187861) (lf 918833285802065972) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 828755799051681800) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564335777) (lf 7305766427282834440228) (lf 14564335777) (lf 14564335777)) (lf 9060401163)) (node (node (lf 106113677893777) (lf 8486403099391829803072) (lf 106113677893777) (lf 106113677893777)) (node (lf 3615931174303144902723) (lf 7453178237092054122508) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 58830449360938) (lf 7305793455477668479024) (lf 58830449360938) (lf 58830449360938)) (lf 1053952273028038728))) (node (node (node (lf 1409392645) (lf 126457259802696) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 9150639019429028773972) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455598217) (lf 8781559987581718446100) (lf 114912455598217) (lf 114912455598217)) (lf 2023543)) (node (node (lf 647199) (lf 7822284272944942678060) (lf 647199) (lf 647199)) (node (lf 132504104607919) (lf 5682263782215928414216) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027399313) (lf 7969876230037792391194) (lf 14027399313) (lf 14027399313)) (lf 3293467)) (node (node (lf 1237015) (lf 1116991671688183860) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 936849886690279432) (lf 16711688377) (lf 16711688377)) (node (lf 15772442787) (lf 7305703377987562766374) (lf 15772442787) (lf 15772442787)) (lf 1138774)) (node (node (lf 12013887651) (lf 9150620994035402981440) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021443) (lf 7453232280287582666764) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906726093) (lf 936856486981271620) (lf 15906726093) (lf 15906726093)) (lf 131950455947354))) (node (node (node (lf 73735) (lf 15301640278) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 9150621013826612281444) (lf 26941055082509) (lf 26941055082509)) (node (lf 128656552321162) (lf 7305703369191469744150) (lf 128656552321162) (lf 128656552321162)) (lf 8121139288)) (node (node (lf 5435957257) (lf 8855392013067104190508) (lf 5435957257) (lf 5435957257)) (node (lf 12148170915) (lf 7305586267904576503816) (lf 12148170915) (lf 12148170915)) (node (lf 396363501956268052) (lf 891813892027105312) (lf 396363501956268052) (lf 396363501956268052)) (lf 3244331)) (node (node (lf 85772310036618) (lf 954863182332723254) (lf 85772310036618) (lf 85772310036618)) (node (lf 35738356244535) (lf 7969903241739952013320) (lf 35738356244535) (lf 35738356244535)) (node (lf 65427854647335) (lf 7969903258232626429990) (lf 65427854647335) (lf 65427854647335)) (lf 1026915282100977708)) (node (node (lf 12148056197) (lf 9150539933640156676168) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 1071957875780075532) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503521126143666798638) (lf 7969885257028256448574) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 100067101294636)))) (node (node (node (node (lf 155659) (lf 128654940913716) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 9150666034429723279432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 828747003763834900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175194321)) (node (node (lf 1155211) (lf 7379517370382741323804) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1103490770692259866) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 6272613645666841002010) (lf 130305886822541) (lf 130305886822541)) (lf 3227913)) (node (node (lf 3422740499) (lf 8633941016587685855284) (lf 3422740499) (lf 3422740499)) (node (lf 1098979476296204436) (lf 7305649318299359805448) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564368585) (lf 7969759141945038684196) (lf 14564368585) (lf 14564368585)) (lf 3244369)) (node (node (lf 2214846487) (lf 9150485882748046737466) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 828744804203675660) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892553) (lf 7969903260431649685546) (lf 1892553) (lf 1892553)) (lf 102263641784378))) (node (node (node (lf 1204363) (lf 109964048269376) (lf 1204363) (lf 1204363)) (node (lf 1515697) (lf 1053958868151484500) (lf 1515697) (lf 1515697)) (node (lf 48933703852101) (lf 7453277320681902964756) (lf 48933703852101) (lf 48933703852101)) (lf 2007219)) (node (node (lf 112711552966797) (lf 7379508371979579588652) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 5682227753418909384712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 828755800259641370) (lf 62127843418185) (lf 62127843418185)) (lf 3195157)) (node (node (lf 117108525670547) (lf 8486457135990288580660) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 7674611221371986198536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 7674728330355460833316) (lf 7181475939) (lf 7181475939)) (lf 11543830572)) (node (node (lf 105563922071696) (lf 7822338327135587500096) (lf 105563922071696) (lf 105563922071696)) (node (lf 15235326147) (lf 828750301761896460) (lf 15235326147) (lf 15235326147)) (node (lf 130307900137643) (lf 7674737344151785357360) (lf 130307900137643) (lf 130307900137643)) (lf 112159246434380))) (node (node (node (lf 4630814725) (lf 116561923440716) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649251) (lf 1035953265466703958) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027399305) (lf 7453178242589612261398) (lf 14027399305) (lf 14027399305)) (lf 7986798679)) (node (node (lf 1187975) (lf 900814489514475564) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 828743704423596040) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 7674755346455666966554) (lf 5839167571) (lf 5839167571)) (lf 3277089)) (node (node (lf 100065692762246) (lf 7379562420672666271798) (lf 100065692762246) (lf 100065692762246)) (node (lf 32439015923739) (lf 7453340364479616499720) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778798116) (lf 936849888703545382) (lf 6778798116) (lf 6778798116)) (lf 15704612970)) (node (node (lf 55528894341157) (lf 918844281186779208) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 7969759128750899150860) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177901) (lf 936857586492899398) (lf 16175177901) (lf 16175177901)) (lf 1117024658043895920))) (node (node (node (lf 1122439) (lf 15301640282) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 9150666050922397696102) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 909828289865531414) (lf 44535388921925) (lf 44535388921925)) (lf 2007277)) (node (node (lf 9731940489) (lf 1116987273641639980) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 5903651732698609958920) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 1071957877122252832) (lf 119311307530389) (lf 119311307530389)) (lf 3211569)) (node (node (lf 1286173) (lf 1035927976699150390) (lf 1286173) (lf 1286173)) (node (lf 11732412989545260630046) (lf 5534689831825006821388) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16040911015) (lf 7305703380186586021930) (lf 16040911015) (lf 16040911015)) (lf 1116987274916986924)) (node (node (lf 125906229502117) (lf 1053952271081717832) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 7453367388276404027404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507192090799) (lf 7674737355146901635140) (lf 132507192090799) (lf 132507192090799)) (lf 112161729380396)))) (node (node (node (node (lf 548883) (lf 116560447045686) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 9150539935839179931724) (lf 12416589991) (lf 12416589991)) (node (lf 109964519030918) (lf 7674539170375017906196) (lf 109964519030918) (lf 109964519030918)) (lf 16174948529)) (node (node (lf 1155085) (lf 8412616103305648078876) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1103492970789290026) (lf 7449468967) (lf 7449468967)) (node (lf 1062962225558880396) (lf 7305631313796454940698) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3178765)) (node (node (lf 12013707411) (lf 900818887292551220) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 828753600028393480) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 7969786163542802956324) (lf 50033349713947) (lf 50033349713947)) (lf 3309935)) (node (node (lf 4228112407) (lf 9150611983537613340730) (lf 4228112407) (lf 4228112407)) (node (lf 106115624272032) (lf 6051225687487578062860) (lf 106115624272032) (lf 106115624272032)) (node (lf 2040049) (lf 882806693846089776) (lf 2040049) (lf 2040049)) (lf 105562176700480))) (node (node (node (lf 1597587) (lf 125357211287616) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1035944469373599828) (lf 1400875) (lf 1400875)) (node (lf 396360752573235268) (lf 936849887495585812) (lf 396360752573235268) (lf 396360752573235268)) (lf 1859795)) (node (node (lf 7527046286980976582794) (lf 9150395803058917769260) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62125695672337) (lf 6493884492663606050824) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716465226540220432) (lf 7305703371390492999706) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3211543)) (node (node (lf 117110136348821) (lf 98962087002164) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 7305703361494888349704) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504023779) (lf 7969885242734605287460) (lf 15504023779) (lf 15504023779)) (lf 12214919222)) (node (node (lf 3422855203) (lf 8412670166292385923136) (lf 3422855203) (lf 3422855203)) (node (lf 14161633475) (lf 7674566187574735667212) (lf 14161633475) (lf 14161633475)) (node (lf 129207851638955) (lf 8781560002974881234992) (lf 129207851638955) (lf 129207851638955)) (lf 1080980467862077524))) (node (node (node (lf 13221568645) (lf 131955086458956) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 1080992560946430038) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033081294923) (lf 7305649325995941199894) (lf 50033081294923) (lf 50033081294923)) (lf 16712130791)) (node (node (lf 95667176423558) (lf 8855337969871575646252) (lf 95667176423558) (lf 95667176423558)) (node (lf 132504104607889) (lf 7453151213295266594824) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107586627) (lf 7305658338692754096160) (lf 6107586627) (lf 6107586627)) (lf 3162407)) (node (node (lf 32437673631771) (lf 900819986804178998) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276715) (lf 7674728314962298044424) (lf 105015911276715) (lf 105015911276715)) (node (lf 15906676933) (lf 7453340380972290916390) (lf 15906676933) (lf 15906676933)) (lf 918820094950866972)) (node (node (lf 11611185315) (lf 8855355999663247949896) (lf 11611185315) (lf 11611185315)) (node (lf 117111478853827) (lf 7453277316283856453644) (lf 117111478853827) (lf 117111478853827)) (node (lf 8855504637150434525356) (lf 972891881070067792) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 112160655638556))) (node (node (node (lf 1122313) (lf 16643981402) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 1103490769484300296) (lf 97318390243469) (lf 97318390243469)) (node (lf 43985633099844) (lf 7453340372176197894166) (lf 43985633099844) (lf 43985633099844)) (lf 1958079)) (node (node (lf 10805715081) (lf 9150611975841031946284) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 7674539163777948139528) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109332) (lf 7674728328156437577760) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3211583)) (node (node (lf 18143888187405) (lf 9150639002936354357302) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575599) (lf 6124985642184786214924) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526567) (lf 891813892698193962) (lf 131407143526567) (lf 131407143526567)) (lf 1053941278180196404)) (node (node (lf 30239724199971) (lf 1035937872303833160) (lf 30239724199971) (lf 30239724199971)) (node (lf 8412670172895966150788) (lf 7969885229540465754124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943791) (lf 7969903274725300846660) (lf 16040943791) (lf 16040943791)) (lf 125355869110316)))) (node (node (node (node (lf 1138821) (lf 112162668904506) (lf 1138821) (lf 1138821)) (node (lf 1368201) (lf 1117004865827717196) (lf 1368201) (lf 1368201)) (node (lf 126457193447558) (lf 7305631310497920057364) (lf 126457193447558) (lf 126457193447558)) (lf 974899)) (node (node (lf 81000834017446539126980612) (lf 7822338307344378200092) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1103490773510832196) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 6272631660065350516762) (lf 7449747535) (lf 7449747535)) (lf 3326221)) (node (node (lf 14161207443) (lf 8633977045384704884788) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 7674593206973476683784) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033282596890) (lf 909828290805055524) (lf 50033282596890) (lf 50033282596890)) (lf 3219847)) (node (node (lf 1297054836638056464) (lf 7822320312737077985344) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4765294659) (lf 828747003226963980) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 972878686393663536) (lf 1925227) (lf 1925227)) (lf 1026930672914726919))) (node (node (node (lf 872488965) (lf 116561655005256) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 9150611997831264501844) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027399367) (lf 7969876226739257507860) (lf 14027399367) (lf 14027399367)) (lf 2040053)) (node (node (lf 385041) (lf 9150404810258172526636) (lf 385041) (lf 385041)) (node (lf 11216124835161333678096) (lf 7674476113383164837896) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16174948557) (lf 972878684917268506) (lf 16174948557) (lf 16174948557)) (lf 3162395)) (node (node (lf 954862087519248530) (lf 1080962874132316212) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711622839) (lf 855785093397463048) (lf 16711622839) (lf 16711622839)) (node (lf 15772475619) (lf 7969930278730879074340) (lf 15772475619) (lf 15772475619)) (lf 13422911560)) (node (node (lf 11476967587) (lf 1116998268757917760) (lf 11476967587) (lf 11476967587)) (node (lf 42336097181763) (lf 7453223273088327909388) (lf 42336097181763) (lf 42336097181763)) (node (lf 1062978719843958954) (lf 972881985465417790) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 131950724382806))) (node (node (node (lf 11074183301) (lf 126458065109076) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1117018059967332442) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 7453232285785140805654) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577781943)) (node (node (lf 3288473613) (lf 954857684774584364) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 6051207670890045292552) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 828759099197227040) (lf 1744981) (lf 1744981)) (lf 3309863)) (node (node (lf 85231410240267290920763402) (lf 8633977046484216512566) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 7674737322161552801800) (lf 104466155454618) (lf 104466155454618)) (node (lf 9003074083391570215076) (lf 7453376409769309945894) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 900814492534374444)) (node (node (lf 125906229436579) (lf 8412670170690432434248) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747322053) (lf 891813890684928012) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129856929839) (lf 7453367415764194721854) (lf 62129856929839) (lf 62129856929839)) (lf 126454307012636))) (node (node (node (lf 1188989884648439812) (lf 136354743648356) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062946280693907620) (lf 1103463281961631756) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082885) (lf 7969876227838769135638) (lf 114912724082885) (lf 114912724082885)) (lf 3195139)) (node (node (lf 14027071633) (lf 7822239241346715402292) (lf 14027071633) (lf 14027071633)) (node (lf 3557064724) (lf 7305631303900850290696) (lf 3557064724) (lf 3557064724)) (node (lf 47834326425623) (lf 7969885240535582031904) (lf 47834326425623) (lf 47834326425623)) (lf 3350935)) (node (node (lf 86322065875085) (lf 7527172404258653405242) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299327662) (lf 7010429357724455305228) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 131407143297191) (lf 1071957877793341482) (lf 131407143297191) (lf 131407143297191)) (lf 918834388870463542)) (node (node (lf 10847144912193109417990) (lf 8486529204579442917448) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56629748359235) (lf 7969930265536739541004) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856716849) (lf 7969903275824812474438) (lf 62129856716849) (lf 62129856716849)) (lf 136350985551916))))) (node (node (node (node (node (lf 155653) (lf 12080332852) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 9150620998433449492552) (lf 15503581351) (lf 15503581351)) (node (lf 56630151012419) (lf 6051225691885624573972) (lf 56630151012419) (lf 56630151012419)) (lf 16175194349)) (node (node (lf 221195) (lf 7379472334386467536924) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1103490770423824406) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323589) (lf 7969903249436533407766) (lf 130306155323589) (lf 130306155323589)) (lf 3350935)) (node (node (lf 1812111379) (lf 7822284277342989189172) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 6493992579054663139336) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882133) (lf 828755800930730020) (lf 66526426882133) (lf 66526426882133)) (lf 3162443)) (node (node (lf 86321998758028) (lf 8486403096093294919738) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738289045536) (lf 7969660049559096819724) (lf 35738289045536) (lf 35738289045536)) (node (lf 1974503) (lf 7674737340853250474026) (lf 1974503) (lf 1974503)) (lf 1035927978913873974))) (node (node (node (lf 1204359) (lf 128655343566906) (lf 1204359) (lf 1204359)) (node (lf 1515685) (lf 9150666036628746534988) (lf 1515685) (lf 1515685)) (node (lf 48933703852103) (lf 7453232284685629177876) (lf 48933703852103) (lf 48933703852103)) (lf 2023669)) (node (node (lf 112711552868493) (lf 1080949679992782876) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 1103500669920936016) (lf 12819226791) (lf 12819226791)) (node (lf 44535523156041) (lf 7305658335394219212826) (lf 44535523156041) (lf 44535523156041)) (lf 3293455)) (node (node (lf 10182836931262867980292) (lf 9150503893848021368884) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642841239) (lf 7231889363602151653384) (lf 105015642841239) (lf 105015642841239)) (node (lf 14497218720) (lf 7453340379872779288612) (lf 14497218720) (lf 14497218720)) (lf 136348502523915)) (node (node (lf 10805813393) (lf 8633977051981774651456) (lf 10805813393) (lf 10805813393)) (node (lf 13356277955) (lf 7674539165976971395084) (lf 13356277955) (lf 13356277955)) (node (lf 131407546245323) (lf 7453367408067613327408) (lf 131407546245323) (lf 131407546245323)) (lf 1080973870792310856))) (node (node (node (lf 2483134469) (lf 128656283091016) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 9150666041026793046100) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270277) (lf 7969930269934786052116) (lf 14564270277) (lf 14564270277)) (lf 8121147495)) (node (node (lf 647215) (lf 7527172396562072010796) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 5903624711100845686792) (lf 12953460909) (lf 12953460909)) (node (lf 16174948497) (lf 7453376403172240179226) (lf 16174948497) (lf 16174948497)) (lf 3178785)) (node (node (lf 10256632915856606773254) (lf 9150620987438333214772) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1116998273120780468) (lf 972878683709308936) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8634112179769926238370) (lf 7453277330577507614758) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1138778)) (node (node (lf 15235113123) (lf 9150639008433912496192) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 828755799320117260) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726061) (lf 972885284000301124) (lf 15906726061) (lf 15906726061)) (lf 136348770959450))) (node (node (node (lf 188423) (lf 15435874390) (lf 188423) (lf 188423)) (node (lf 26391299309604) (lf 9150639028225121796196) (lf 26391299309604) (lf 26391299309604)) (node (lf 1053954476615417994) (lf 7453277321781414592534) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 991320)) (node (node (lf 3288604689) (lf 9150539918246993887276) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 7453160220494521352200) (lf 12148170899) (lf 12148170899)) (node (lf 46734747664404) (lf 909828290536620064) (lf 46734747664404) (lf 46734747664404)) (lf 3260715)) (node (node (lf 102265051635850) (lf 8634031089679745056822) (lf 102265051635850) (lf 102265051635850)) (node (lf 96111964126363120197550110) (lf 8781559980984648679432) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 531485236082262086) (lf 7969930279830390702118) (lf 531485236082262086) (lf 531485236082262086)) (lf 1053936879865249836)) (node (node (lf 15369412773) (lf 109957203279944) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 7305766414088694906892) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503521126143398363182) (lf 7674755366246876266558) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 102266124582956)))) (node (node (node (node (lf 286731) (lf 131953475846196) (lf 286731) (lf 286731)) (node (lf 11879637157) (lf 954875276960628812) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 7231817312605183361044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177937)) (node (node (lf 1269899) (lf 9150449837458353291292) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1103492969715548186) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027697860) (lf 6493974574551758274586) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3260681)) (node (node (lf 5570224147) (lf 9150449850652492824628) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 7453223270889304653832) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 828759099465662500) (lf 16711885013) (lf 16711885013)) (lf 3342673)) (node (node (lf 4228128799) (lf 9150539925943575281722) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 7305586270103599759372) (lf 106115691323553) (lf 106115691323553)) (node (lf 1974501) (lf 8781559999676346351658) (lf 1974501) (lf 1974501)) (lf 900825487650652224))) (node (node (node (lf 1335435) (lf 112163071557696) (lf 1335435) (lf 1335435)) (node (lf 1450121) (lf 1080980466318360660) (lf 1450121) (lf 1450121)) (node (lf 44535120437257) (lf 882806691967041556) (lf 44535120437257) (lf 44535120437257)) (lf 2023651)) (node (node (lf 6346382602072256233604) (lf 7822230229749414133804) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 5903588682303826657288) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 7010528444612839030810) (lf 62127843418129) (lf 62127843418129)) (lf 3227925)) (node (node (lf 117110136283283) (lf 8634031088580233429044) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 7969759126551875895304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 7969876235535350530084) (lf 7181492323) (lf 7181492323)) (lf 11543863340)) (node (node (lf 1335331) (lf 9150503900445091135552) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 7231844329804901122060) (lf 13624729795) (lf 13624729795)) (node (lf 131407411962059) (lf 7969885249331675054128) (lf 131407411962059) (lf 131407411962059)) (lf 1053954472319729740))) (node (node (node (lf 9463472261) (lf 13690945612) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 1117018059967332438) (lf 129205167055019) (lf 129205167055019)) (node (lf 14564270217) (lf 7305631311597431685142) (lf 14564270217) (lf 14564270217)) (lf 7986798647)) (node (node (lf 1433745) (lf 8412616112101741101100) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 7010429355525432049672) (lf 12953460881) (lf 12953460881)) (node (lf 6107603027) (lf 7969903251635556663322) (lf 6107603027) (lf 6107603027)) (lf 3195173)) (node (node (lf 10134634630) (lf 7822284278442500816950) (lf 10134634630) (lf 10134634630)) (node (lf 34088820293674) (lf 7969849198544423469064) (lf 34088820293674) (lf 34088820293674)) (node (lf 55531914428452) (lf 972878685722574886) (lf 55531914428452) (lf 55531914428452)) (lf 16644104312)) (node (node (lf 55528357404677) (lf 8412634141893413404744) (lf 55528357404677) (lf 55528357404677)) (node (lf 55531042086981) (lf 828759097855049740) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 972886383511928902) (lf 15906676941) (lf 15906676941)) (lf 94568469331996))) (node (node (node (lf 1237127) (lf 15435874394) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 9150666053121420951658) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 936849887629803542) (lf 44535388921869) (lf 44535388921869)) (lf 1999084)) (node (node (lf 10805715085) (lf 1035922479141044268) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 828747002958528520) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 7305766425083811184672) (lf 117112149942421) (lf 117112149942421)) (lf 3244337)) (node (node (lf 18143888236565) (lf 1080963973643943990) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405495) (lf 5682263784414951669772) (lf 106115691405495) (lf 106115691405495)) (node (lf 16577781959) (lf 7453277332776530870314) (lf 16577781959) (lf 16577781959)) (lf 819754097556504628)) (node (node (lf 125905692565637) (lf 1080973869248593992) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 7969876222341210996748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175194343) (lf 7969885260326791331908) (lf 16175194343) (lf 16175194343)) (lf 116559775957036)))) (node (node (node (node (lf 548899) (lf 12214517814) (lf 548899) (lf 548899)) (node (lf 1450151) (lf 1035940071327055948) (lf 1450151) (lf 1450151)) (node (lf 1035937878814244998) (lf 7969687075554907602964) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1085498367919390896)) (node (node (lf 42334217805837) (lf 8486403079600620503068) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 1103492971191943216) (lf 7449600047) (lf 7449600047)) (node (lf 1062963875027648652) (lf 7453205266386399789082) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3195149)) (node (node (lf 14161191059) (lf 900818887560986676) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161703) (lf 7231871349203642138632) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107578442) (lf 855785095276511268) (lf 6107578442) (lf 6107578442)) (lf 3342703)) (node (node (lf 1318945) (lf 9150639005135377612858) (lf 1318945) (lf 1318945)) (node (lf 106115624206496) (lf 6125012663782550487052) (lf 106115624206496) (lf 106115624206496)) (node (lf 1974473) (lf 891813893100847152) (lf 1974473) (lf 1974473)) (lf 1116998269764829248))) (node (node (node (lf 1597603) (lf 128655746220096) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 1053958868151517268) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614661) (lf 7453340371076686266388) (lf 114912455614661) (lf 114912455614661)) (lf 1859763)) (node (node (lf 7527046286980775231620) (lf 7379517379178834346028) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446929) (lf 7231754255613330292744) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027432137) (lf 7453277323980437848090) (lf 14027432137) (lf 14027432137)) (lf 3227927)) (node (node (lf 117110136283269) (lf 1026919677798563892) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 7453277314084833198088) (lf 12416639157) (lf 12416639157)) (node (lf 15772459235) (lf 7674755351953225105444) (lf 15772459235) (lf 15772459235)) (lf 12214951990)) (node (node (lf 2886000675) (lf 8486457142587358347328) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 7969714092754625363980) (lf 15235375299) (lf 15235375299)) (node (lf 1071986469458690250) (lf 7969930285327948841008) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 125353654517846))) (node (node (node (lf 10000375941) (lf 136353133035596) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 1117021358502264918) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 50032947060803) (lf 7453223278585886048278) (lf 50032947060803) (lf 50032947060803)) (lf 16712130743)) (node (node (lf 1187857) (lf 9150485875051465343020) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 7674512142180183867400) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916739) (lf 7453232291282698944544) (lf 14295916739) (lf 14295916739)) (lf 3211559)) (node (node (lf 50031738724379) (lf 900819987072614454) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 7969876220142187741192) (lf 105015911276699) (lf 105015911276699)) (node (lf 15906676901) (lf 7305793449980110340134) (lf 15906676901) (lf 15906676901)) (lf 1116978478823964700)) (node (node (lf 12148056227) (lf 9150503904843137646664) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289283) (lf 7969786150348663422988) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 1071971072872398928) (lf 1957999) (lf 1957999)) (lf 116558702215196))) (node (node (node (lf 1188959098322862084) (lf 126459138850916) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130304007577741) (lf 1103492968507588616) (lf 130304007577741) (lf 130304007577741)) (node (lf 43985633099788) (lf 7305793441184017317910) (lf 43985633099788) (lf 43985633099788)) (lf 16510730430)) (node (node (lf 11879456905) (lf 9150620983040286703660) (lf 11879456905) (lf 11879456905)) (node (lf 3557179428) (lf 7969687068957837836296) (lf 3557179428) (lf 3557179428)) (node (lf 1098995421161226388) (lf 7969876233336327274528) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244351)) (node (node (lf 17594132414484) (lf 7379562422871689527354) (lf 17594132414484) (lf 17594132414484)) (node (lf 12819325111) (lf 6272559594774731063308) (lf 12819325111) (lf 12819325111)) (node (lf 127008828350631) (lf 909828291207708714) (lf 127008828350631) (lf 127008828350631)) (lf 1116991672963498036)) (node (node (lf 56628540203047) (lf 1053952271081750600) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167501956) (lf 7674755338759085572108) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911023) (lf 7969930296323065118788) (lf 16040911023) (lf 16040911023)) (lf 126455380754476)))) (node (node (node (node (lf 1204357) (lf 116560715481146) (lf 1204357) (lf 1204357)) (node (lf 12416589989) (lf 8486529206778466173004) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 7453205263087864905748) (lf 1646665) (lf 1646665)) (lf 811091)) (node (node (lf 81000834017453136398098442) (lf 8412634117704157593628) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 1103500669115629636) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 6493992588950267789338) (lf 5302214727) (lf 5302214727)) (lf 3162383)) (node (node (lf 12013756563) (lf 8855337974269622157364) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 7969741112153366380552) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777873) (lf 936849888569327652) (lf 1777873) (lf 1777873)) (lf 1105931)) (node (node (lf 10625612834976808796176) (lf 900825484362317888) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033730115) (lf 7010456379322219577356) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 1071957878195994672) (lf 61030076604459) (lf 61030076604459)) (lf 1026930672914726923))) (node (node (node (lf 1409359877) (lf 13422477384) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 8634112170965712289876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455614601) (lf 7674737328758622568468) (lf 114912455614601) (lf 114912455614601)) (lf 2007269)) (node (node (lf 647185) (lf 7379535393577343860780) (lf 647185) (lf 647185)) (node (lf 11879702701) (lf 7969624018563054534664) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 7453340374375221149722) (lf 14027432081) (lf 14027432081)) (lf 3195163)) (node (node (lf 954862087049461892) (lf 1116991671688151092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526453) (lf 882806691161735176) (lf 12953526453) (lf 12953526453)) (node (lf 15504007363) (lf 8781623046772594769956) (lf 15504007363) (lf 15504007363)) (lf 14228185172)) (node (node (lf 12013838499) (lf 1080969471202115648) (lf 12013838499) (lf 12013838499)) (node (lf 46734143692867) (lf 7969732107153134878732) (lf 46734143692867) (lf 46734143692867)) (node (lf 1071985919098699946) (lf 1071961177267748926) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 136348502523990))) (node (node (node (lf 13221666949) (lf 128657088397396) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1117019159478976602) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385855918090) (lf 7674593214670058078230) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2039929)) (node (node (lf 5435957261) (lf 954857685043019820) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 6493929528659879837704) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 7305703374689027883040) (lf 48933972254741) (lf 48933972254741)) (lf 3326247)) (node (node (lf 85232590831888008332066826) (lf 8855337975369133785142) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 7969885227341442498568) (lf 104466155389082) (lf 104466155389082)) (node (lf 1892455) (lf 7674737338654227218470) (lf 1892455) (lf 1892455)) (lf 954857688062918700)) (node (node (lf 12148121765) (lf 8486457146985404858440) (lf 12148121765) (lf 12148121765)) (node (lf 125907840344261) (lf 909828289194442764) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129856897103) (lf 7969876249829001691198) (lf 62129856897103) (lf 62129856897103)) (lf 128653330300956))) (node (node (node (lf 1188989885118226438) (lf 136354877866086) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1062946280693907596) (lf 1103490769752735756) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323595) (lf 7453376400973216923670) (lf 130306155323595) (lf 130306155323595)) (lf 3227907)) (node (node (lf 14027202705) (lf 819754093999734836) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 7453205256490795139080) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 8781559994178788212768) (lf 65426780905495) (lf 65426780905495)) (lf 3162439)) (node (node (lf 88521223348365) (lf 7822320309438543102010) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 7231790286609372577804) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 7453340383171314171946) (lf 135805189808295) (lf 135805189808295)) (lf 954863185889493046)) (node (node (lf 88859811120685952352403462) (lf 8634103157169387765832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 8781623033578455236620) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584202832) (lf 7969930297422576746566) (lf 7584202832) (lf 7584202832)) (lf 105565196386356))))) (node (node (node (node (node (lf 286725) (lf 125356405981236) (lf 286725) (lf 286725)) (node (lf 15503646887) (lf 8855491107652069310536) (lf 15503646887) (lf 15503646887)) (node (lf 56630687883331) (lf 6272586620770541846548) (lf 56630687883331) (lf 56630687883331)) (lf 132507192107217)) (node (node (lf 352267) (lf 7379508363183486566428) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 1103492969447112726) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 7969930271034297679894) (lf 114912724033677) (lf 114912724033677)) (lf 3178761)) (node (node (lf 3422724115) (lf 864790090541957172) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 828752500516749320) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882121) (lf 7305676355290286866468) (lf 66526426882121) (lf 66526426882121)) (lf 3195211)) (node (node (lf 87971467526284) (lf 8633977048683239768122) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362469408) (lf 8781316788803793485836) (lf 4362469408) (lf 4362469408)) (node (lf 16711999689) (lf 7969885246033140170794) (lf 16711999689) (lf 16711999689)) (lf 1053942377691824182))) (node (node (node (lf 1335431) (lf 131953878499386) (lf 1335431) (lf 1335431)) (node (lf 1351817) (lf 116554273046612) (lf 1351817) (lf 1351817)) (node (lf 44535120453641) (lf 7969741118750436147220) (lf 44535120453641) (lf 44535120453641)) (lf 2007267)) (node (node (lf 95118293049477) (lf 9150611967044938924060) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 5460866824533992112136) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434573) (lf 7453232287984164061210) (lf 62127843434573) (lf 62127843434573)) (lf 3326223)) (node (node (lf 10182981046450943836164) (lf 954862082821095476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322647) (lf 7305676339897124077576) (lf 135802505322647) (lf 135802505322647)) (node (lf 1859683) (lf 7305793448880598712356) (lf 1859683) (lf 1859683)) (lf 10470088732)) (node (node (lf 12953329821) (lf 8855337980866691924032) (lf 12953329821) (lf 12953329821)) (node (lf 13624713411) (lf 7969687071156861091852) (lf 13624713411) (lf 13624713411)) (node (lf 131407546245291) (lf 7969876242132420296752) (lf 131407546245291) (lf 131407546245291)) (lf 1117002667811340360))) (node (node (node (lf 4630618117) (lf 131954818023496) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 131948912263254) (lf 129204227498147) (lf 129204227498147)) (node (lf 119310502109321) (lf 6272586621870053474326) (lf 119310502109321) (lf 119310502109321)) (lf 8121147479)) (node (node (lf 81605370723245044590002182) (lf 7822320301741961707564) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 6124985639985762959368) (lf 11879686289) (lf 11879686289)) (node (lf 1080978823225868432) (lf 7674737332057157451802) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3211553)) (node (node (lf 10256777031044682629126) (lf 9150639001836842729524) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 1071957875511640072) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 891813892429758502) (lf 1876069) (lf 1876069)) (lf 15301959780)) (node (node (lf 8338730055520019054755) (lf 7822338331533634011208) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 7305676342096147333132) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177957) (lf 1071964475802632260) (lf 16175177957) (lf 16175177957)) (lf 1117019160485757030))) (node (node (node (lf 319495) (lf 15704342614) (lf 319495) (lf 319495)) (node (lf 26391299309580) (lf 9150666049822886068324) (lf 26391299309580) (lf 26391299309580)) (node (lf 128656485138570) (lf 7674638250666331865110) (lf 128656485138570) (lf 128656485138570)) (lf 16711884985)) (node (node (lf 5436088337) (lf 94564040491052) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 7674521149379438624776) (lf 12550856883) (lf 12550856883)) (node (lf 48384216432660) (lf 936849888300892192) (lf 48384216432660) (lf 48384216432660)) (lf 3309867)) (node (node (lf 837755303000948874) (lf 9150539923744552026166) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 11732417495893935505438) (lf 7969930263337716285448) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007367) (lf 8781623047872106397734) (lf 15504007367) (lf 15504007367)) (lf 1053936880133685292)) (node (node (lf 15369281669) (lf 1026930672914841672) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311429) (lf 7453340366678639755276) (lf 125907840311429) (lf 125907840311429)) (node (lf 132507192090855) (lf 7969930293024530235454) (lf 132507192090855) (lf 132507192090855)) (lf 105564659515436)))) (node (node (node (node (lf 548875) (lf 136351522422836) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 954875277229064268) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821732469624815622) (lf 7305604288900155785236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175177905)) (node (node (lf 1400971) (lf 7822320292945868685340) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 134702523777060) (lf 4228243499) (lf 4228243499)) (node (lf 936861435992506508) (lf 828750302701420570) (lf 936861435992506508) (lf 936861435992506508)) (lf 3293449)) (node (node (lf 10134659219) (lf 7527172400960118521908) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 7674584199774221926408) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 7305703376888051138596) (lf 16711885001) (lf 16711885001)) (lf 3318163)) (node (node (lf 2080595991) (lf 1035930175722405946) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 7453160222693544607756) (lf 106115288670369) (lf 106115288670369)) (node (lf 2040037) (lf 7969930282029413957674) (lf 2040037) (lf 2040037)) (lf 954868683179196480))) (node (node (node (lf 1597579) (lf 116561118134336) (lf 1597579) (lf 1597579)) (node (lf 1515657) (lf 1117009263874195540) (lf 1515657) (lf 1515657)) (node (lf 48933166948361) (lf 891813891221798932) (lf 48933166948361) (lf 48933166948361)) (lf 2023635)) (node (node (lf 7526974222789667537028) (lf 810742496966901804) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446959) (lf 6051162634893771505672) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396576851988690042896) (lf 7453250302382673575962) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293461)) (node (node (lf 99516339626117) (lf 8855392017465150701620) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 828759097586614280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913024067) (lf 7453376408669798318116) (lf 6913024067) (lf 6913024067)) (lf 12080701492)) (node (node (lf 2617548835) (lf 954868679890862144) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 7305631306099873546252) (lf 14161600707) (lf 14161600707)) (node (lf 131407411962027) (lf 7674755358550294872112) (lf 131407411962027) (lf 131407411962027)) (lf 1117004866834595916))) (node (node (node (lf 10000343173) (lf 125358016593996) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022243) (lf 1053968763756265558) (lf 129205167022243) (lf 129205167022243)) (node (lf 7969930299079227113608) (lf 7453205264187376533526) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7986667575)) (node (node (lf 1433739) (lf 8486403088396713525292) (lf 1433739) (lf 1433739)) (node (lf 16174817457) (lf 7231790284410349322248) (lf 16174817457) (lf 16174817457)) (node (lf 6107619411) (lf 7305649331493499338784) (lf 6107619411) (lf 6107619411)) (lf 3227941)) (node (node (lf 12215050374) (lf 9150449851752004452406) (lf 12215050374) (lf 12215050374)) (node (lf 34088820293658) (lf 7305793433487435923464) (lf 34088820293658) (lf 34088820293658)) (node (lf 6778552356) (lf 1071957877524906022) (lf 6778552356) (lf 6778552356)) (lf 16644137080)) (node (node (lf 10773132750418740527108) (lf 8486421118188385828936) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042021381) (lf 7010555458514021908492) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676909) (lf 936859785516154954) (lf 15906676909) (lf 15906676909)) (lf 100066027552796))) (node (node (node (lf 1368199) (lf 15704342618) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 1103464381204840456) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 972878684648833046) (lf 42336231399437) (lf 42336231399437)) (lf 2023663)) (node (node (lf 11879456909) (lf 1053936877918961708) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 7305604282303086018568) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 7453340377673756033056) (lf 119311307415701) (lf 119311307415701)) (lf 3260721)) (node (node (lf 18143888236557) (lf 1053942375477100598) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575611) (lf 5903624713299868942348) (lf 12953575611) (lf 12953575611)) (node (lf 15503777959) (lf 7969786166841337839658) (lf 15503777959) (lf 15503777959)) (lf 900818890580885556)) (node (node (lf 125906229436549) (lf 1117002666804428872) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 7453376395475658784780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175194287) (lf 8781541999571487998020) (lf 16175194287) (lf 16175194287)) (lf 11543429164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128655075131446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 1080976068271849548) (lf 12416508041) (lf 12416508041)) (node (lf 1035937878814244998) (lf 6272613642368306118676) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 974947)) (node (node (lf 80999653353768227677749252) (lf 8633977032190565351452) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 134703731900490) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 7674566195271317061658) (lf 5436465227) (lf 5436465227)) (lf 3244301)) (node (node (lf 10403111059) (lf 8412616116499787612212) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 7305658325498614562824) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107578394) (lf 882806693040783396) (lf 6107578394) (lf 6107578394)) (lf 3252619)) (node (node (lf 35736342749213) (lf 9150666026733141884986) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115221553312) (lf 6272586616372495335436) (lf 106115221553312) (lf 106115221553312)) (node (lf 2040009) (lf 909828291610361904) (lf 2040009) (lf 2040009)) (lf 954873081225707592))) (node (node (node (lf 7158066364012550996100) (lf 136352327729216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 1080980466318393428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 7969849205141493235732) (lf 119310502125765) (lf 119310502125765)) (lf 1728691)) (node (node (lf 139275) (lf 7822239236948668891180) (lf 139275) (lf 139275)) (node (lf 11215908654132681342992) (lf 7305541231908302716936) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178579145) (lf 891813891624452122) (lf 132505178579145) (lf 132505178579145)) (lf 3277079)) (node (node (lf 810733704834072708) (lf 1035926877187522612) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 7674638242969750470664) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369789635) (lf 7969903257133114802212) (lf 15369789635) (lf 15369789635)) (lf 12483387450)) (node (node (lf 3422871587) (lf 9150539929242110165056) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 828752500785184780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071986469458690218) (lf 8781623053369664536624) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 126450683002891))) (node (node (node (lf 11074117765) (lf 14227783764) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 1117024657037197398) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979623499) (lf 7674584207470803320854) (lf 58829979623499) (lf 58829979623499)) (lf 2023655)) (node (node (lf 1140957193) (lf 7822338316140471222316) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 7969660047360073564168) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 7305676353091263610912) (lf 14295916691) (lf 14295916691)) (lf 3227943)) (node (node (lf 32437673615379) (lf 8412616117599299239990) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015911211163) (lf 8781532959386884407304) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369543845) (lf 7453367402570055188518) (lf 15369543845) (lf 15369543845)) (lf 810742499986800684)) (node (node (lf 15369281699) (lf 954873077937373256) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311491) (lf 855785093665898508) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929895) (lf 1071975470918910040) (lf 62129856929895) (lf 62129856929895)) (lf 10469687324))) (node (node (node (lf 9740205138888510980100) (lf 128658162139236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 1103496267042521096) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336164282380) (lf 7453367393773962166294) (lf 42336164282380) (lf 42336164282380)) (lf 3162371)) (node (node (lf 14026940553) (lf 9150638997438796218412) (lf 14026940553) (lf 14026940553)) (node (lf 3557179412) (lf 828750301493461000) (lf 3557179412) (lf 3557179412)) (node (lf 1098997070629994644) (lf 7453376406470775062560) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3277119)) (node (node (lf 88521223397525) (lf 7822284280641524072506) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325103) (lf 6493920523659648335884) (lf 12819325103) (lf 12819325103)) (node (lf 135805726941383) (lf 936849888971980842) (lf 135805726941383) (lf 135805726941383)) (lf 900819985864507399)) (node (node (lf 10846928735012479320070) (lf 1080973869248626760) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43435608825923) (lf 7969903243938975268876) (lf 43435608825923) (lf 43435608825923)) (node (lf 1080995317913796782) (lf 8781623064364780814404) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 128654404042796)))) (node (node (node (node (lf 1335429) (lf 12482953274) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 9150611993433217990732) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 7674566191972782178324) (lf 44535120453701) (lf 44535120453701)) (lf 811059)) (node (node (lf 86321394720901) (lf 8855355975473992138780) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452199) (lf 1103496271203270726) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 7305649328194964455450) (lf 7449731147) (lf 7449731147)) (lf 3211535)) (node (node (lf 14161240211) (lf 9150485879449511854132) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 8781397851398063046664) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777825) (lf 972878685588357156) (lf 1777825) (lf 1777825)) (lf 109960223064075)) (node (node (lf 1297071879269629968) (lf 900825484630753344) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 6644342851) (lf 7231817308207136849932) (lf 6644342851) (lf 6644342851)) (node (lf 60480320979018) (lf 7305766433879904206896) (lf 60480320979018) (lf 60480320979018)) (lf 1026930675532202056))) (node (node (node (lf 2483101701) (lf 13422510152) (lf 2483101701) (lf 2483101701)) (node (lf 96218878664867) (lf 8855473099850629562452) (lf 96218878664867) (lf 96218878664867)) (node (lf 14564270279) (lf 7969885233938512265236) (lf 14564270279) (lf 14564270279)) (lf 2007253)) (node (node (lf 253963) (lf 9150422824656682041388) (lf 253963) (lf 253963)) (node (lf 106114751783085) (lf 8781280757807751200776) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178579089) (lf 7305793443383040573466) (lf 132505178579089) (lf 132505178579089)) (lf 3244315)) (node (node (lf 7822230220957683957892) (lf 1035926877187555380) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184565) (lf 891813890416492552) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007331) (lf 7453250308979743342630) (lf 15504007331) (lf 15504007331)) (lf 14228217940)) (node (node (lf 15235063971) (lf 1116998268757950528) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715075) (lf 828753600296828940) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175177963) (lf 891820490707484740) (lf 16175177963) (lf 16175177963)) (lf 125353386082394))) (node (node (node (lf 13221798021) (lf 136353669906516) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 1117021358502264922) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 7453250300183650320406) (lf 129206375243971) (lf 129206375243971)) (lf 8121139288)) (node (node (lf 2214731785) (lf 8486457131592242069548) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 828744803935240200) (lf 12282405043) (lf 12282405043)) (node (lf 48384216547396) (lf 7453277327278972731424) (lf 48384216547396) (lf 48384216547396)) (lf 3162411)) (node (node (lf 85232590957989897410068490) (lf 9150485880549023481910) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 8781541966586139164680) (lf 102816283967642) (lf 102816283967642)) (node (lf 56631493189671) (lf 7969885243834116915238) (lf 56631493189671) (lf 56631493189671)) (lf 94567060389932)) (node (node (lf 11611185285) (lf 8634031099575349706824) (lf 11611185285) (lf 11611185285)) (node (lf 125908377215173) (lf 936849886958714892) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129856897071) (lf 7453376422963449479230) (lf 62129856897071) (lf 62129856897071)) (lf 136349911810076))) (node (node (node (lf 9731907717) (lf 131957099724906) (lf 9731907717) (lf 9731907717)) (node (lf 1062944631225090188) (lf 1103490770289606676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 7674737329858134196246) (lf 114912724082829) (lf 114912724082829)) (lf 3260675)) (node (node (lf 7674638256168252833928) (lf 9150404814656219037748) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101716973740181) (lf 7674566185375712411656) (lf 101716973740181) (lf 101716973740181)) (node (lf 531473140380483654) (lf 828753601907441700) (lf 531473140380483654) (lf 531473140380483654)) (lf 3227975)) (node (node (lf 720662262378037388) (lf 900822185827434554) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 7305577262904345001996) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 7305793452179133595690) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100064618528822)) (node (node (lf 12282290339) (lf 8855464086054305038408) (lf 12282290339) (lf 12282290339)) (node (lf 56630151028807) (lf 7453160227091591118868) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584202800) (lf 8781623065464292442182) (lf 7584202800) (lf 7584202800)) (lf 109963242962996))))) (node (node (node (node (node (lf 548869) (lf 126455917625396) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 9150639012831959007304) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687948871) (lf 6493947549655459119124) (lf 56630687948871) (lf 56630687948871)) (lf 132507192107185)) (node (node (lf 614411) (lf 7527082315773431414812) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1103500666028621846) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323533) (lf 6051252716781923729434) (lf 130306155323533) (lf 130306155323533)) (lf 3211529)) (node (node (lf 1812127763) (lf 8486367063997741006900) (lf 1812127763) (lf 1812127763)) (node (lf 1098977826827436180) (lf 7231862342004387381256) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426865737) (lf 7453250307880231714852) (lf 66526426865737) (lf 66526426865737)) (lf 3178833)) (node (node (lf 2214846491) (lf 8855337977568157040698) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 5682272791614206427148) (lf 106115691389105) (lf 106115691389105)) (node (lf 2040039) (lf 7674755355251759988778) (lf 2040039) (lf 2040039)) (lf 1116992772475125814))) (node (node (node (lf 1597575) (lf 136351925076026) (lf 1597575) (lf 1597575)) (node (lf 12416589961) (lf 1035944469373567060) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964745) (lf 7453250299084138692628) (lf 48933166964745) (lf 48933166964745)) (lf 2007251)) (node (node (lf 112710479093893) (lf 9150666010240467468316) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 5534653800828964536328) (lf 16040583343) (lf 16040583343)) (node (lf 62127843434569) (lf 6494019610548032061466) (lf 62127843434569) (lf 62127843434569)) (lf 3178773)) (node (node (lf 99516339626131) (lf 954862083089530932) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 7453250292487068925960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913040483) (lf 7453367401470543560740) (lf 6913040483) (lf 6913040483)) (lf 10470121500)) (node (node (lf 12953329809) (lf 9150485886046581620800) (lf 12953329809) (lf 12953329809)) (node (lf 14161584323) (lf 6272613637970259607564) (lf 14161584323) (lf 14161584323)) (node (lf 130307900334251) (lf 7453376415266868084784) (lf 130307900334251) (lf 130307900334251)) (lf 1117002668079775816))) (node (node (node (lf 2483200005) (lf 136352864600136) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 136347495645270) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490495625) (lf 7305604289999667413014) (lf 13490495625) (lf 13490495625)) (lf 8121147447)) (node (node (lf 1187979) (lf 900814489246040108) (lf 1187979) (lf 1187979)) (node (lf 16174686381) (lf 6493920521460625080328) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 7969885237237047148570) (lf 1728595) (lf 1728595)) (lf 3244321)) (node (node (lf 84023517546408279781031942) (lf 9150666023434607001652) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 7305766411889671651336) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778798148) (lf 909828290939273254) (lf 6778798148) (lf 6778798148)) (lf 15436144742)) (node (node (lf 1351717) (lf 918844280918343752) (lf 1351717) (lf 1351717)) (node (lf 42336097181701) (lf 7453250294686092181516) (lf 42336097181701) (lf 42336097181701)) (node (lf 16175177933) (lf 909835988728627270) (lf 16175177933) (lf 16175177933)) (lf 1117021359777448042))) (node (node (node (lf 581639) (lf 16643981398) (lf 581639) (lf 581639)) (node (lf 26391299260428) (lf 9150639029324633423974) (lf 26391299260428) (lf 26391299260428)) (node (lf 1679437) (lf 891813891356016662) (lf 1679437) (lf 1679437)) (lf 1121531563521802424)) (node (node (lf 5436219409) (lf 1080958476085805100) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 7969669054559328321544) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 972878685319921696) (lf 119311307530437) (lf 119311307530437)) (lf 3178801)) (node (node (lf 102264984453258) (lf 1026920777310191670) (lf 102264984453258) (lf 102264984453258)) (node (lf 11732417495893667069982) (lf 8781623031379431981064) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16040911047) (lf 828759099868315690) (lf 16040911047) (lf 16040911047)) (lf 1116987274648551468)) (node (node (lf 99517413499013) (lf 1035937872303800392) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 7305793435686459179020) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175194347) (lf 7453376426261984362564) (lf 16175194347) (lf 16175194347)) (lf 109962706092076)))) (node (node (node (node (lf 286739) (lf 109963377180726) (lf 286739) (lf 286739)) (node (lf 1368229) (lf 8486457149184428113996) (lf 1368229) (lf 1368229)) (node (lf 98531217821735768159698950) (lf 7453178241490100633620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507057660081)) (node (node (lf 1663115) (lf 900805693153017884) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1103492970520854566) (lf 4228243495) (lf 4228243495)) (node (lf 1062963875027697804) (lf 7231844337501482516506) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3326217)) (node (node (lf 10403094675) (lf 7822320306140008218676) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 7969732104954111623176) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354006204616) (lf 7453277329477995986980) (lf 136354006204616) (lf 136354006204616)) (lf 3285391)) (node (node (lf 4228112411) (lf 1080966172667199546) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272048) (lf 7674521151578461880332) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876169) (lf 8781623050071129653290) (lf 1876169) (lf 1876169)) (lf 105562176667712))) (node (node (node (lf 1335443) (lf 12885606464) (lf 1335443) (lf 1335443)) (node (lf 828759099600830600) (lf 1026937269984641108) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852041) (lf 909828289731313684) (lf 48933703852041) (lf 48933703852041)) (lf 2023603)) (node (node (lf 7527046280383705464964) (lf 8633886968994110799916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 6272523563778688778248) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901283135817486237712) (lf 7969759136447480545306) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162391)) (node (node (lf 117108525670533) (lf 9150539922645040398388) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 7231916385199915925512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181459523) (lf 7674737337554715590692) (lf 7181459523) (lf 7181459523)) (lf 12080734260)) (node (node (lf 2885984291) (lf 954868680159297600) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 7453205258689818394636) (lf 15235342531) (lf 15235342531)) (node (lf 131407411765419) (lf 7969903263730184568880) (lf 131407411765419) (lf 131407411765419)) (lf 1117004867103031372))) (node (node (node (lf 11074084997) (lf 126457528238156) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 1080990361923141718) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 828752501456273430) (lf 1663051) (lf 1663051)) (lf 2040055)) (node (node (lf 1433735) (lf 8633977040986658373676) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 7305577260705321746440) (lf 16174686353) (lf 16174686353)) (node (lf 5839151171) (lf 7453223284083444187168) (lf 5839151171) (lf 5839151171)) (lf 3309861)) (node (node (lf 1269787) (lf 7822320307239519846454) (lf 1269787) (lf 1269787)) (node (lf 32438948806682) (lf 7453367386077380771848) (lf 32438948806682) (lf 32438948806682)) (node (lf 15369789637) (lf 7305766428382346068006) (lf 15369789637) (lf 15369789637)) (lf 819740903416971292)) (node (node (lf 10773348923200854310916) (lf 8633995070778330677320) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342723) (lf 7305703363693911605260) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906480301) (lf 972888582535184458) (lf 15906480301) (lf 15906480301)) (lf 109961632350236))) (node (node (node (lf 1630343) (lf 16107044954) (lf 1630343) (lf 1630343)) (node (lf 130303739125901) (lf 1103489669972656136) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 1071957876451164182) (lf 44535388872717) (lf 44535388872717)) (lf 2023615)) (node (node (lf 14026940557) (lf 1116987273641672748) (lf 14026940557) (lf 14026940557)) (node (lf 6863008549520194945170) (lf 7453178234893030866952) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098997070630109380) (lf 7305793446681575456800) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3309873)) (node (node (lf 15944730714125) (lf 9150611981338590085174) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575607) (lf 6051198665889813790732) (lf 12953575607) (lf 12953575607)) (node (lf 131407143526599) (lf 882806693443436586) (lf 131407143526599) (lf 131407143526599)) (lf 954862086109429812)) (node (node (lf 8412526040113556504708) (lf 1026930672914874440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 7674737324360576057356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943847) (lf 7674755369545411149892) (lf 16040943847) (lf 16040943847)) (lf 11543461932)))) (node (node (node (node (lf 1106053) (lf 136351656640566) (lf 1106053) (lf 1106053)) (node (lf 1515687) (lf 1117004865827684428) (lf 1515687) (lf 1515687)) (node (lf 126457260597382) (lf 7231844334202947633172) (lf 126457260597382) (lf 126457260597382)) (lf 974931)) (node (node (lf 81000833945388945089052676) (lf 9150485866255372320796) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 134704134553680) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 7969714100451206758426) (lf 5436465223) (lf 5436465223)) (lf 3293453)) (node (node (lf 12013723795) (lf 8486403092794760036404) (lf 12013723795) (lf 12013723795)) (node (lf 531458844581576726) (lf 7453232278088559411208) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6107512858) (lf 891813892295540772) (lf 6107512858) (lf 6107512858)) (lf 3187075)) (node (node (lf 10625612834976808796176) (lf 7527172407557188288576) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 6493947545257412608012) (lf 1597507) (lf 1597507)) (node (lf 1117024664420122824) (lf 936849889374634032) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 954873081494143048))) (node (node (node (lf 1089541) (lf 112163608428616) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 1117009263874228308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512069) (lf 7305793440084505690132) (lf 13490512069) (lf 13490512069)) (lf 1108019663920054450)) (node (node (lf 253969) (lf 819749696221659180) (lf 253969) (lf 253969)) (node (lf 11216124826914795126800) (lf 7453115184498247565320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724066449) (lf 909828290133966874) (lf 114912724066449) (lf 114912724066449)) (lf 3293463)) (node (node (lf 954848892909928580) (lf 1053941275965440052) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526455) (lf 7969786148149640167432) (lf 12953526455) (lf 12953526455)) (node (lf 15369789603) (lf 8781559996377811468324) (lf 15369789603) (lf 15369789603)) (lf 13422878792)) (node (node (lf 6644097059) (lf 105559156768832) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 7305649320498383061004) (lf 1613893) (lf 1613893)) (node (lf 1071986469458493610) (lf 909831590682116158) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 131950455947350))) (node (node (node (lf 13221601413) (lf 125358553464916) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 1053967664244621402) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829174300739) (lf 7305658333195195957270) (lf 58829174300739) (lf 58829174300739)) (lf 2023607)) (node (node (lf 2214731789) (lf 9150503889449974857772) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 8781316786604770230280) (lf 3691421747) (lf 3691421747)) (node (lf 116562394103954) (lf 7453250305681208459296) (lf 116562394103954) (lf 116562394103954)) (lf 3260711)) (node (node (lf 50031738740763) (lf 8486403093894271664182) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466155454634) (lf 7453376393276635529224) (lf 104466155454634) (lf 104466155454634)) (node (lf 130307497435301) (lf 7969876236634862157862) (lf 130307497435301) (lf 130307497435301)) (lf 819749699509993516)) (node (node (lf 125905692565667) (lf 954873078205808712) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 882806691430170636) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929871) (lf 7305793463174249873470) (lf 62129856929871) (lf 62129856929871)) (lf 125354795368476))) (node (node (node (lf 9740205138888510980100) (lf 131956697071716) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 1103500665089097736) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 43985633050636) (lf 7674728322658879438870) (lf 43985633050636) (lf 43985633050636)) (lf 3187075)) (node (node (lf 11879587985) (lf 7379517383576880857140) (lf 11879587985) (lf 11879587985)) (node (lf 29140413874196) (lf 7231844327605877866504) (lf 29140413874196) (lf 29140413874196)) (node (lf 48934106488855) (lf 7674737335355692335136) (lf 48934106488855) (lf 48934106488855)) (lf 3309887)) (node (node (lf 88521223397517) (lf 9150449853951027707962) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292335) (lf 828743704692031500) (lf 12819292335) (lf 12819292335)) (node (lf 135805726941351) (lf 972878685991010346) (lf 135805726941351) (lf 135805726941351)) (lf 900819990092513334)) (node (node (lf 10847144907794593103878) (lf 1117002666804461640) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47833655337027) (lf 8781559983183671934988) (lf 47833655337027) (lf 47833655337027)) (node (lf 1974385) (lf 7674755370644922777670) (lf 1974385) (lf 1974385)) (lf 131952938975276)))) (node (node (node (node (lf 1597573) (lf 12482986042) (lf 1597573) (lf 1597573)) (node (lf 1450149) (lf 9150621000632472748108) (lf 1450149) (lf 1450149)) (node (lf 48933166964805) (lf 7969714097152671875092) (lf 48933166964805) (lf 48933166964805)) (lf 679987)) (node (node (lf 95118293082253) (lf 9150539909450900865052) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 1103500669249847366) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 7453223280784909303834) (lf 7449731143) (lf 7449731143)) (lf 3244303)) (node (node (lf 1220629) (lf 7822338320538517733428) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 6494019600652427411464) (lf 101717107859607) (lf 101717107859607)) (node (lf 1712289) (lf 1071957877390688292) (lf 1712289) (lf 1712289)) (lf 112159246352395)) (node (node (lf 1297071879269613584) (lf 8412616123096857378880) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 5033746499) (lf 7305604284502109274124) (lf 5033746499) (lf 5033746499)) (node (lf 60480320978986) (lf 7453340386469849055280) (lf 60480320978986) (lf 60480320978986)) (lf 1035937874518523976))) (node (node (node (lf 4630585349) (lf 125357748158536) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 9150621005030519259220) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512009) (lf 7674755343157132083220) (lf 13490512009) (lf 13490512009)) (lf 2007221)) (node (node (lf 385055) (lf 7379562415175108132908) (lf 385055) (lf 385055)) (node (lf 12953460911) (lf 5534689829625983565832) (lf 12953460911) (lf 12953460911)) (node (lf 16174948553) (lf 7453367395972985421850) (lf 16174948553) (lf 16174948553)) (lf 3277083)) (node (node (lf 954862087519248516) (lf 1080962874132348980) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711622837) (lf 909828288926007304) (lf 16711622837) (lf 16711622837)) (node (lf 15772442819) (lf 7969759143044550311974) (lf 15772442819) (lf 15772442819)) (lf 1106006)) (node (node (lf 11476983971) (lf 9150611986836148224064) (lf 11476983971) (lf 11476983971)) (node (lf 46734412128323) (lf 7305658327697637818380) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906726117) (lf 909834889216999492) (lf 15906726117) (lf 15906726117)) (lf 126450683035659))) (node (node (node (lf 1105927) (lf 737366) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1117024657037197402) (lf 24741897609229) (lf 24741897609229)) (node (lf 112163810721930) (lf 7969759134248457289750) (lf 112163810721930) (lf 112163810721930)) (lf 991350)) (node (node (lf 3288473609) (lf 8634031084182186917932) (lf 3288473609) (lf 3288473609)) (node (lf 12550840499) (lf 7231799291609604079624) (lf 12550840499) (lf 12550840499)) (node (lf 48384216547348) (lf 882806692772347936) (lf 48384216547348) (lf 48384216547348)) (lf 3195179)) (node (node (lf 102814874558611) (lf 9150503894947532996662) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 7674755336560062316552) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 7674755353052736733222) (lf 61029808136231) (lf 61029808136231)) (lf 94567060422700)) (node (node (lf 15369347237) (lf 8855392028460266979400) (lf 15369347237) (lf 15369347237)) (node (lf 117111478853765) (lf 972878683977744396) (lf 117111478853765) (lf 117111478853765)) (node (lf 110620845065368920025317422) (lf 7674737351848366751806) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 98967589650476))) (node (node (node (lf 900799099506311300) (lf 136355146301546) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 1103492969312894996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871749) (lf 7969885235038023893014) (lf 130305886871749) (lf 130305886871749)) (lf 3293443)) (node (node (lf 1204243) (lf 7379535397975390371892) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 7969714090555602108424) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 7305658340891777351716) (lf 1777753) (lf 1777753)) (lf 3293511)) (node (node (lf 87971467575444) (lf 900822186095870010) (lf 87971467575444) (lf 87971467575444)) (node (lf 4362584112) (lf 7453151215494289850380) (lf 4362584112) (lf 4362584112)) (node (lf 15504023753) (lf 7969876238833885413418) (lf 15504023753) (lf 15504023753)) (lf 100064886964278)) (node (node (lf 15503515811) (lf 9150611991234194735176) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 7674521155976508391444) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129789599792) (lf 8781623070961850581072) (lf 62129789599792) (lf 62129789599792)) (lf 116560312827956))))))
set_option maxRecDepth 524288 in
private def p25477 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2141a3806101be00e412e82390dc21b9438a870d0d121a5c04a816d19a6147428f8d611abe10bc03a4f4386223d0c6244eb980ee3ae403b8083031e3d1c6a18d3d17820a1c1a3825d04723d5e36f87190de20da27a3c18f010601941478f47166635ac6318bd1068e06cc08380d5007208ec37086df0e2a1c6433d86d50d3a00540fd80c51eab0e5c2018f538ab6369c7a8c06f08313d1e147806501063d1c7a7c347036608ec37087150daa39d27a3c28f031e0ee662e8f47164d01de6a88d9f197635ec5a48c7117ca019414280830366037c0c681070072097411b8ebb0dc21b7c372855b0e2a1c64386867b0d121a743748697002a01dc06282b701320ee41fa8f4d894e37646ee84331bc53ae66528cb3174232b4032828f0102097475c4f4b82ba3d26773823a9e8f037c7414f458b8609ea773cee70d7d3d0e0418065051e0c446318ae318ba2e3406f8347036600e411d86e10e2a1a2403946f78e1a1bda780c28f00ca063c7808e750daa1c543794f419a8e3cfe1888c689e7b06447414f3b8e2e1ae279cc10102853cde0458f2c9da73b4c11d4e1b811a386a220c05108813cd628886209e6701940fb46a18d42031277ac0651de93c2e00a8f0b01293cc62668e1e9e5f13243104f2d81f60342785cf0b0d293a5e74b80989e570afc0684f2984520e42793c5f9095d3c960428ec88df71bec3424f2382d206a2790c00500e53a6e74d80c49e3f0a2c73a47058e321c1278dc08d052a0342230c08f08c11a6e03080c50d361c5c3428077000a39da74ec0c51d3a051237ec0c50d361a7c38b87150d0a1bf478d84089e3b01b414b80d09d9b01ec766819c9e2f063c0418f169e37001c03b4f1986223a0a78bc10706223b2278ac23b001e0562786c64d0c41119678684649e2700e404c4f119d961b82787c061084a102a786c02701a11a9635280c49e171c5433d4f09818a1a6c38b868500ed3c1e03081449e0b1a6c0624e779cee07da771cee30db13c0e1d184ed07d53bf60308efc9e030d1c1b146eb9d961baa208c3a308213bfe030807a9dfb00f40394efb81ba0a147414ef980c23a4277bc37d05713a0e0308ea70e1a1b640fa800f000a3a0a753c0610d1a1adc7534e9b9d3607e237ac70f0de93bd6083818d010a0d1c18881591dd23a7c35e4e87802a031474386789de71c343724ef1821a052e035814a9ddf063c0418eee9db3043476c47018df21c02777c36302b21bdc38686c09d2f3a5c0624eed8d3a0312744c347018a3a240ac4eeb9d9a065a774c107028508d604282349dcf1c3c37146998e161be434c4ee58dca3b8e38686969dc3022407682711d791a06340870a9dbf3a7c3704edd8d46031271cc2d905e91b7636e8e3905693ae60d98eb91ce9082e10583289db706941c94e6f81d639ba341c0e90d053b66035831b02913b5e1c48e2c9dab0b641794ed3818a3a1c36f4ed18e2e1b72767c7150da93b363638ecb8e2a1a22760c0651d813b2603180c51d3a051a763c3a509253b1611182789d871b7c75082b69c6f013471b4ec1807601ca349c7190d253afe34d86dd018a055c11d4ebd80aa02aa75dc08500ca06cc7548eb9846e1b4c75bc7190dbd3a6e74d86d49d6b01947544eb3830e05b406280971d2f1a6c38b86908d07022402580aa8d03031434186a48cef1b4436c86770d021a1437f8e969d631a7c0624e979d2e01da757c7150df93ab6035831b02993aae3688ea9836607da753c0730006050a752c095056a3a8e3498ea18e321ba274cce9901893a7e38a86b29d3b1acc74dc7150d3d3a663508e3502851bbe34086ee9d2f001c2054e6f811205ec7374e958e2e1aba749c063007a0374748c0731ce3031473886849d1f1c3c35f4e7f9cfe1b42746c18d02853a2e38b86d08df71c5c37d4e898d763a1e38c869c82c7022c0b14e85818a1a6c33b86c303311ad635a870f0dad3a0e0a180731d031abc73fc7170d091aa638c86a884a702341294e7d811e119273dc6810db139e6294859c9cef1b6406286810d45094e14f82529ceb06cc0fa4e73856a03143738e718e2e1a6a737c0530155059e04581669cdb190c32f45eb8bd619ca735c63d07b213ba734c2cb0729399e05084929ccb190c32e4e618c7e3982731c2ab06fd13f632483ff09f9398616e83029cbf18e41a086669cbb193c3394e5b834a148a72cc35906b60bac12842d185a20b040684e57805e00c42a14e558142068c0c04e5383860a841284e51834202840c04e4f853e093a726c29d04a1392e2e583e1091539262808e4789921372722c01b00620faa721cbeb04c23692720c35906ba02340dc829f04a138fe1d5845e9c7b023c1d584649c771b4471cc7170dcd38de03480f100fd38d638786b48ad7104c2b2c5650ad618da719c2df060106ee0dd81bd0c6d38c603784109c5f0bfc09a4e2d81e206a2715c11309ad38a60788069088a01fa713c6390c9e199a712c64f0caa165a22fc08f08bd388e04783a51c4510ce03784330746104a220c06901ea110403f4e2388f2117a710c43b0821387e22a85129c3b169470dc2a104a538660df824e9c2f189c70ac5cf0cd5384e22a85189c2313040684e0f823a0582330c6470cc1383626984d50069382e30c82f29c130abc3004e0785b60d841a54e05837e0a741044e03899a144a700c2af04c5) (q (ReplayFast.packedGroup 6 0x6a435f837b0dc61bd41b146c1994a040c0c7828d068e05a40ac8f3d0d813afe0c38ebe9d9b018476646d185061b4209ec01f02793a960408ea49d2f020474b4e7780ca39da74dc0651d353ace06b8eb28ad701bc2b5467780ce19da749c1891d251b5614686d49def0a1c77b4efb851e3c5a75dc1891e711c660378f2c8e2f0624783471583123bea389c4971e1d1c460408f128e1f0a2c75d407980c201e203ac06100e90566041815883eb01940fa40998102026211bc085046d056e041815a82bb020c0ae440d80ce1032205c06708150256040809488b3021c22c440980ce1022207c067081d07ee03281fa83f301940fc414780c6051a0a2c0630289050e031814288b7021c22d40978102025a04dc081013508ee042823a8473021411c467b8e2a19ea366c7150d991aae38a86aa8e1b1c5c78246758e2e19d2381c7170e051be637c87128e171be438546cf8e1a1c42365c70d0d9d1b2638786c88cf31c6433c467f8e321b2a00ac67f002919f633e80148cf719ec00a46798cf2005233ac675002901ce06e806100e53d361a3818f051a0d8a7a3c061030e037c01d816b00e53c7e0328f1e9d1b041c0318e8c9d830bfc02c81349d53061c7a34e53811a394a726c08d1c99393e0468e4e8167022405940af811202ba182c63f06090c1e31f830688c7023c231420980da082212bc08d04ad093e046824e84a302341284e19811a386212ac08d04a913c631e84f09c3b023470e407f80d201fa056c089015902ae04480aa8163022405845598c76156227ac63d09e913be31e84ee89e718f427943038c7e0c0a184c63f06110c0631f83008ccf18e43334e0f8116383a0b0c08b02c105960458164882b01bc20a441780de105a719c63f1c6539d61d58e309c5301447144e0580da381236ecf1518651b4636e82368d73038c0c381b301060a14032810302d600ec76086850e2e19d435c86d1002a3d1c0ad8ea91cea14b426883491e97192c3104eeb8b9619aa039ceeb00e53d26568816f156d3d1e041810302d60562766c42f1d993d0e29f80349e2b04340a44ee9890a1312154c5f105513afe0b586bb032d3af606f8ec09d57121c3354ea18cd6172c19d81ee9c5f03ac04480ad1c2a02aa0a4c06b029101de0a680769c4308846834de381fe043436a8c1b983605b40b58b7e98372ebc0b78c1a8dcb0a1c37246e999c605ac61746e581c60df415a46df846e1b7c37287190e1a1ba434b82b5012a0dec79146d984ba096c5dc414d80d6053236ac085031e0d1c7a481588d77021436486c50e1e1c6437186bb1e290d9675086de80ef01dc1b286b28d7b348c1108db68d6708b46db436586ca32cc6a18d6b18c6020c0c78347051e06cc1888f5704751a8e68382211ae5031606c806500d206b4130804303ea1b64368870d0e2e1a8c33f86970d6e1b9c06280150132051c15b8397080212946c08e211b0d0d9603d83650d3b08b46b944138b9e122a1b2c28706ca312418881b3010a019473a86d50e2a1b8411b825b0823327c1108cb686cb06cc0428287068e08ec37087150daa01941438e75045a3d020fbc18f00ca0c44774407b845a351a03bc07706ca35446cf8cbb1af62d246388db70826063406f81b301060a1403281f718661a740fb8c3300a6063406f81b301060a14032816902f633b434f8efd00e601ec2088d23007e106c07780a11bb2378c2128ddd074615541f6469f831a037c344c6890e2a1b1c0cc441181be104411b84198d661b7a208c0df00e600fc6ec807b0112096405784851bc610946ee806f082107de08380df0366020c142806500763b0434287170cea1b4475f801503ee0e5c2018ddd00de1062209c18d01be06cc041828500ca104c67686bd02d205ac619869d8d3e3aec11b855b0dc21b7c38a87190d121a74374807300f6031415b803f07fa3d3234fc0df03660a14032808904b2096c6918055015602cc06480ef05fe378c71787150d3e031424b8ddd027a1066032841108321a142ad87171d5504f6019803103de392c09e441180e601ec01f841b08223762717c0650d121b5403d81f7083610942ad84171bb91af6083818d0106056c35d86b38e321b140cc4413820e063406f81b301060a1403286bd1d7608dc2ad86e10dbe1b9438a87190e1a1a24359869d0d823b0477e807300f60514062815b1866348c01b841b07f605a47178ddd004600c420946bd81d6037c041808904b2096c7378d231866015476080ab0d0a05a438b86b902b50ee60418f4a86cb01dc1dc8d431a7a2c5c6528c59050e02141a3818f020e1abc7a086bd02ba056475e8cd306fa3d0c36f87190de20d927a1c085050e08ec0d78f218446340275ec16900c20a1c07586bf0dc21c543598e0302891afe0428089047608e40d782591d7a340235ec0df00c20d1c04282870d7a1afc38a870f0d121b8c7904ea780c201ca357c18f01be01841a382871dd21abc38b868500c20214753870d0dca3c86790823a9e7b1bdc1b443b980ee0a3c1dc83111892318c62e8083031e0d1c0d9823b0dbe1b9438c870d0de21b0479e8c4d06fa0d9279ec18f01d63cf41bd81a9010605a40bd815902062ff279ec28f06c90ee614783b915de32cc6248eb981be3cf21dcc28f00ca020c7a7818f051e0ee46b5407780ee3ae47a18d431a7a2c5c6528bc1050e) (ReplayFast.packedGroup 6 0x6cc141841104b6308436cc1031d7a00ec368c6850d0e3b4435486b30475104606f81b30506367c11b8c210dc23b2c75e401580ee005406c8411175e2adc368822117b51b4606c80e717e609dc36c8bdb07123b5c3f28183056638dc25f87f6882300546aa807700f6104436880d318462cfa669ceab0159308e539838919a51b4653981b305062c2c12d82370dc23b3c0fa830b0da21afc56846d185062c2c12d82370dc21b340738b5f14e6011c59f81cd05e20e2406983430b221654378469d890e02ba208c04b01ce034c03f822d0892373200ac07b00ee308c00a4407975e097420840158366019414180850d3a2adc12e870f046e156c3708ef31d3e3b3c34b81f506161b4478a8ae3031a041c0a28edd080e2d5c7a88397074600540228b4e8da32adc7a48f0715a11a761af869d04422f6c12e81b3010a104234ec35f03660e04042869d0da209745dc4f0780820252611c07b184635540d9808501d639bc0bd82590da20dec0d44c23984635566aa8afa9d870a0c7618236878306cc141825b0e1e0f0411b4d55845a338a611c07b00ee308c6aa8b3e9e0b0e8c21b83ee9aab2b446aa8eef84b63b061118b0a9c4317043354d558712040c6aa4d878ce22d8a6aac1b3050608dc3878a7301d606a40b483c11616334e373866a878306cc37086cd0d563bcc03280850781308e611825b045a334a225c02f022e0c0c0f74447809601fc6aa844b088e112469a84f50916136c2e0885a9ac33c7c35a8e8c9abf0a9c0684c2380ee308c03d4d55809601fc11284471a4d334e1128d188783011c00a81cf024a14b41e08546984706cc04286d106be0e025e0c55507dd2c5e1a283a986f60de203dc3a919a6038c03b807b162e308c5e0825d02da00e404a86c10d29308e6118d469a033b2c77f4c59830e05ac01d80729847361c6118ed918b2014c0718e2104b2096c68082ff1d0205a434f8ea71dfe00fc6aa8d611abe3a960778485015d358620d842f084a35846ac84ed0aaa0e8c1f74e8180a604fc09a80ab016600bc0778e4b03dd388614180e31e42367e0d7803d0189361e07181871af705ac683c03b151f1a24753487d808606bc3fac0951dca08da34ec08504b606bc36843a980ee0ea46a3835f17823c8406c825d032602140d7841187021b421d4c41100ee1a746a343a787520e9c31b46e780aa09d437380af0b821fd415788328dcf015413a80af0b8e170443e469d86162a3c18d86bf18b2308c1168b1701be00ec7538e811d1910466a3807b162e037c03b8a8f027a104435f8c2288230e2407581a902d210440a68c58882300ec081818d1d4e1a143438e950d52050c091832d85ae0bca09ec0df050600f412d81af018b08dc36086e080ef01dc09e80c5196635ac6cf81b3051a0d1c1858410847305bc35740c5847204f403b80c5065a35ec6b98bc719ae0df4656816d07ea341c185869d164e1c547a38c5d184e043402c82ff030204d234ecbc719ae0df4656816d1c420fd6142832781b2010c1308ea4818b01dc09e832d195a08e45e380c51af60c2c1938b2707ea35ca251ce711d790fd601c80d9031e020c14280650d3a1b4c73d86930d1a3b7403a86e71a0e0fd404b84a31aa3147c6c346e78072036473d868d00ea3a2c37386d30cfe1a4c14281ad04c2073c38882b715230f14238c4a908e11a760c78285061607d40fc800f035a341c1fa869d1de2309a34ec03901b2020c14280650d3a3a42360cecb1d4d1a7601c80d90d3a1a143438f3b0d520564359ced502451a8e21e84168d3b354403a43f582d205bc1fa8c26864f1a8c06c8285008606b413081f50da63a2c34986e7012a0ad40b4837b1c5903166bd832718ba0c2c06c8285031e020c08380c5164e00e4777806503ea1b5c73d8e350d1a3b740a38075002a106c1fd83970d8103161428221018a341a1fac10d1d810cb609e81b3050a08e403b830b065a2e8412e82370dc23b3c78f432d83660a14196823b046e0d1c12e8be4847304f403b830b0d3a08e409e80770d6632b46bd8b27031e0fd466b830b1af60a146b98a9103ea3bbe0d68ebf8446341a548c37d0dae1bd41b343f59af6063c0418a9106161afc613810307ea06b468382231ae535462ad841b07fa105c6c046f19d5613121faca910d7e309c01d80df050a01940fa86d31cf61a3476e80750cf2106c1cb83f50d8338c46c046bf80a605ec71746b3827a08e403b830b0d661afc5a48cbb19da1c5435c8c711de230ca35fc1b3050a0c2c78f86d30dae3adc37a823b068e324c1be818b06cd1ace0d9828506161acc5a48f1f0da639ec75b868d046e09647378ebd18651ace18581b3050a3c7c3698e7b1d6e1a3411d8237068e09645778e6f1d7a303a357c1030da908e609e8077061608e434ecd9f196635ac14683470366104611d832d8dc23b3c0fa4327864e18bc19642398d3a04f41428077061606cc78f86d31d6e08ec11b825b0d660d1c208413d80ee0c2c6528d511a7a350c1a3828d031e04f45e0825d1eae08e209ecca51aa2063c69e828d068e350c03b830b011201ec58b80df0d5e316403586c119a60df41b18ebf0de2308c75b8053021a08ec11c81ab001e06bc12c80351dde34040b486bf016603bc09e82ff1a8d1b06652818f068e3c14360817b18451b066528347031e1b04782c0eb051a))) (q (ReplayFast.packedGroup 6 0x2c9c06c8285080a3ab462e440580723a9c342808300ca0634386843f1aa101ee652807b1a790f0603b822d0782350c6598d6b1666101466e84111b5a03740c38083051606cc1af84331d4e1a147458ed11e3e3ad411d82db0c960c5c224c083020e1122219c0ef051606cc0328037007e368c24280af04b208dc38786e11d6e156c7658eed08663bfc1fe8da688930a2c0d980651d4e1a14745870d0cea3d5475a441181ba061c044844918c63b64614803b01ba061c041828b18b23a9c1bd86850822032c79e4449820e020c224803d0446343a224c28b0366019475386851d161c3433a8eb5092e0e5c7a94405996635ac5498ead0d7e318c614803b010606342248107051606cc03286f100f21a1474a8e8b0cea051475a8397080a3d4a378ca9308361b42373c0eb03511b462ed80eb0de1176e305866a88930e2407580891b5a1046070828b00ca3a9c3428f3d0e1a033c22443c1845a01dc1e08d3d195a2c9c142808301be10446138ed918ba06340838ebf00ca06b477e803d0d0a1a1c33c8e951d160e5c0a28f33080a156c7a88d80882332b41af81030076104466b816b1d7a1a143438f3b0d52048e754812309470b641a544119aa2037c6568083050a01942088cd7030e3af4342870d087f12643388d8a8823037c6568083050a019404480eb08223ab462e818d0945104621f849700de36021e0c41101de176c0d98283045a01dc1af86d101c60f045778d87181e014c76c8c490e2a06241878db104b202bc2428cbf007e3a9c3428ed1069a08ea1e0c41101de1b442ed807707821b9c76c8053030e03bc09e8db104b202ac0578169090a30fc09e80e31d0200fc34f8ea69d03088c6934db181c603bc0d980650506021411b870f1d861b8475b855b0bee3b2c7768ea71dfe00fc20d83fd098a121420b8de68aaf00fc7534411845a36c420880eb1dde176c03b8557078137be342868b1e7a1b241bd819c9a6f3b34217837b1dfe320679e86848bc30e8c71845578dce3b6402980d3027a129c2ab85e102d20284111813d18a63aac34f8ea71dfe00fc20d84251a4e3c0c69645e184b2061c06980650506021464086710bc234da640c2ff1d01155e76c84a704b204f402980d3154234cc64082ff1d0205a4050869f1d4e3bfc01f841b0cd637bc2ab81ef00660fb2777c01519253aae09e80e318a634cc69a869f1bef10bc77f44a7830e038c0d980650506021411b870f094e1b8475b855b1d963bb477f83fd0836105c6fb4411845a10446d8caef027a088c64f4d8783660a0c75e86851d163b440fa823b0e0f0b6c1a644118da2176c03b83c10e0e014c02a84108e0f1b9c76c8706987f088c629470783660194111813d030e038c6998c53094e096405581690d3e3a9c77f803f083610bc6938d3509da199428744a78506021411b8ec30dc23adc7658eed094e3bfa373c223082304f4208816b18411b462ed81b3050608b403b801515162bbc649838903521afc0b48c0f1d5a00ec6248101027a1b4475e45db80f63292224c49901a20a9c6d8443f893203441538d8a879f012c03f818703660194224804b00fe106c03481930bb6096412d80ab02d20f3c21f8706879f02ac0578089079e122c1ca86e6879f0f3c1ec83db187e04ec01781ee987f049c0e98034887f34cc24b843f1a59176e0718283010a08dc75b8eed1b9a125c21f8dc68833012c03f8449009600540718187032601ec0d980650506021420c8edd1de608dc12c844782fe02aa20cc01500ee02240348c3f02d6012c03d81b3030e106412c825b015e0894223441981c60a0c20c82368783005403d80770782176c06580e901de2d7c071818703660194141808516c63b743868e7b1de61b0c0fa823704760c2c12c825b068a2c2c1bc82ff06f63a040b4819a96c712646c345db80ee01ec00a83c1045a29cc02980e3030e06cc0328283010a3bbc5af85db1dba3bcc78345db9dde2d7c53980531e262c2c7558a7303661c3c761855b0bee176c5b182a70bea38bc33585c1015d3c4e0d9825b0e1e3b0c2ed8d869ddf02240d98065050602147608edd1de63bbc11b4f07846e3aae12c8eab015d3b0624b849916ae2d8c0378d5e8e0f038c14180851dba1c3477986c30e0e08dc0cb825904b60abc0578d3308ce12ba620c1870831178624c85f91dba1b3c2f04c3f987e12646af8c408db30c2c18d8d6115c50f061168ad102d6040c1e08ec0880f0e8c7a840c582f606a200ac07b0366021403b835f002a037c36c84070db2005403d80771e26032c07c80df03660a0c78380c49e2f3a9c01c8bda9e0f04f406f828307123cf43428ea71dfe3c5c01c8ed9171a2fcc5dc8d61085e0bfc1858f0717e93cf60d98e8b1da23ce60fa823b06163c861a283789e2f037c75e8ea700722dfa789c6d9002a3c4c03d40c597b6097401c80c49e2706cc36f813d1772088c5ed46df81be0a0c042825d00721b7a783c66506851b6636c80151e0e338a787c55b1ea13c1e09e8223199d3b9e0ac8ee7047538be13a866a8db3005403d86d900ed355676580748fcb0e8c20a46d98fca355402a813d03660a0c54a86bf1c5e30bc0b486d89aab1f9409e8d188fcb03ac0d98283071206a40b4817b08221b9c3f286851d1607d41858c238cd618fc31c83428fcb03ac37381a902f63af453f866a8823) (q (ReplayFast.packedGroup 6 0x5042008aee880717042dc4401851606cc77e83498d0a3a2c7688f1f1d6a08ec3258349062d000e14581b3010a01941a38003047605a43708eb71dc23b2c7678eed1dfa3a9c77f8eb5007e106c1fe855b1a4e1f94696415b820605bc33a815b012e0494296840309a20efc1d0423983663c041858bdb1e2a08e4617439d851606cc2008c71068e000c11d81690dc23b2c77e8ea718a600e41ce44018516183c74183111b6e041c2008aef8436348a200c28b1d060c440d9808500ca00f477e86851d2a3a2c3868675028a3ad41cb84010ab63d446ee439d9dc22e32138c25904e2367c691421d880a005410e83c1051606cc1ce80f301da03dc07d8ab715f62d7c0b6818715de2b8c59f8ed90e222b441a281031dcd2bbe0c38299051606cc0428065020e3b9c1a28aef06f20c2c7468e3516c61a82577c387167d2a4e14c8d6106162cfc1c38378873b08ac1ce844995c63ab459f439d967e0a2c1ce8ab70d7a2bec0b6844904362c2a35ec3871e461aea1cec387020e063414c828b03660e7477383450db20de21cec3870d7a2bec0448107031a0a2c0d9808500ca05a4355816b1dc209645688b0b046e014c3708eb7015a3a7c7768e8d028a3b0418a830f16be12145a780490cf6133c1ce86208d7b063414c86bb02d21af40448a7305323b040688b5f002e334a388c299070e0c6c1bc46e3830e063462646bd851606cc04280651d623b747678ef31e711aee1c58299051606cc0c681071dce0d141bc830b1ac10876202828b002a087407980ed01ee2bbc5a48afb156e1ae41a3816d0d75087600a821d07830f04577443b80ca3aec35b8e7b1e3d0f061138cb6843b1014145801508760f0435c869716660a2c224821d044e346234bc091051606cc0b4816d18362bec676804d068e08ec3708e9f0d9a07dc6268de3043a04d466782f10086097c0e643c1851606cc34f869716920d1c11c8ef504762b4457186e107823c5234bc28b08921af414581b3068e1b5411d80ff0dc23b3c59386968d3f024414581b302d205bc2198b491e920d1c11d86e30dea1a7a219c711051606cc1a3823b0dc61bd4716838d086630ba34bc2271e823c7a21dc405051610ec34b86b915262cce5a48afb068e1aee35d81989527101400a8711051606cc1a386d51dea08ec07f86e11d9e2a4c593cf1f06160522549c22718d11a5e21d8405051606cc00a869716922adc1a386d50476040c3718ad10dea05ec34fc43303511a5e21d8405051606cc34b8be5068e1b5477a823b01fe2e34370814907833b3c1e046978876101400a82270d2e2a4c34f4697802a089c21d84050d2e2a4e0bd887d9b6e06cc36a8103185d10ee00a843b045629cc55b86ab04e619aa3fac22717b51c461138db68de30b0c341443b887605a4202828b03661a7c5a48ab7068e022411d86e11d3e07dc57186c580d6034234fc01500d21a7c5f2834701a20d6c39a469f8d060b0c716460f831e0634638443b82d2101400a829b0d2e10ec5a48ab7068e1aac139835b0b6e208a21dc6b905360a2c0d9808500ca183c34f8be517ee306c1a3804d04763adc776849f17da10ec03f460f85360a2c0d980650d3e183c5f9469f82d21a7a35cc18f030e33b2359ce9f03ed1aae0b4868301562bec029816b15a11a5e00a869703511a7e15d86828d2f0af41c68bdb0d062cfa307c08517ca2fdc1a3818f09323b4a2abc60f0cd510ce1bd838d1e9a0c2c78a8f40800710cc3428ea70006001436a4433868e0a3479d8ed10866003c11d44a787160a64076805504e202bc169843f8b8e19aa219c347031e0562202cd47079f08a400a412385323cb200ac123002a36521e0c30b1e3d04f60cc80970d261b1200ac123002a35ca04dc3a707dd01ce01c816d00e501ee29985b880ef1aac34a4015824632dc03d81b3050a01dc12e82371de61a5c06c808500ca048c00a818702da10cc76e843f0136011459f8dbf088237342528ec280ef048c65b812317b6005403d812300ee0f0459f83cf027a101220ccc5318ea31ec2538c82880b3bc4634413d879e014c09e818701c60a1468c8405019603bc6e68d371b9e10647538eff007e10946df8dc7094f15542768f048833038c1428dee880b0f3c029818701c610146d88259015602bc0b484850d3e155c6df440581c637342538259015605a434f8ea71dfe00fc20d84251b7e17846e343cf8d7230ba1e0c3cf024601ec1e08014879f03a420c43c181d20f3a091c0770782048c2028d428893097c43e44059ad632cc5e8822d1666035401c840518523b64631818d089110fe01c80d50fe910160b78103007203540d9828b1d4e1a143438ed10d5208dc11d825f0d65048e1e0807700f60a1420280e3024632b45d081b304ba08dc3708ecb045a2bbc01c8ea6824710fc3788bc7007205b40c380e306be01cc75386850d0e3cec3548123184e3b6462e81070e2a381c0ac41238206048a378c28503661bc401c84328de304f41118bb8887f10fc1168b268dbf11bc04b443f83660a1411680e3156e09740b68c41046d10ce071816d04ba1fd2202c07b050a0f0403b8405195a2e8464981b304ba036411b86e11de63b2c34b843315de00e403a87111d8612a436f80f9199110ce1108ed7193e05a443e440580f60f0403b8015178e101466b441187de172c2474405845a) (ReplayFast.packedGroup 6 0x6c09c46e387b213d2370c5bd0cd50fce26484e287d30fa400f83f28dbb0cfc18446d981de02ba36ac2df06b91af60f483068d770b7c18346b987ba13d2359c1e3061112fe25f85228d5f0f842ac46ab848e0d72353c5330b651a7e0d283908d3b04bc27945358a6e14d401a46978bda0342307c1a301a115d609883068adf0abc132444988921efa296c6390cd51346281865c894f078c18044498106021c28c84cd0f6910ee12385b4886f191432e4435848e0d5a219c1b904a11066161838e8817064c1c9440589860342200c5290b410ff6265851887f3019437f8eaf1cf63ac40058f32879f021c24e870c8783022407580d0877f3944068808903010ee61d184351c610ebe02b80ac86d30d1c1b443ad88c23b1c73e429385120a4c5e643a98346383a1cec0f901a10e5e29c85b286c70a1c1be8edd0dee0d8a1c5c40b06931bec03a4325864636ac2168da0864710842138da4861f022c068802302c109c62e78490847318dc0dd80350a6a07ba113c1910622050a10ec28b03663af43428e8b1da23c7c11d830f06220d3203dc5bf00f505562a08f42828315bc2ba8636820718f433540c585320b4a05cc3af075a18da05ac085051a3a2200ac085051a0d1c7694003802a000c1148d7280f339fc7994003800602dc05c80d3080a00540a080dd01c2035405a8a8b192633245d08079181e014c10e866a80f3022401d80c505320e2c38c8f3d19861a1403c84270a42332a062ccbb018a31245458154818b0c440808f1f0d6a050a05ac0030282035400a80b504522f6a05ac003028203740698015016a040c113838b0189040e05a80030282037420280b9002a089c0d98e6f04b209cc11b86e11d9e3c7c1858f1502063d046db4103871a308a05ac0030282101400a80b501ba040c113c22919c5040e0708229185e373414c80890e3202e41c58f3d0d0a00ec03c841b02061a9c0d980b7047205a435d8ee7024a31a41a28a951b8e13641bc8421064a0c8c1138dbe84730e2c06981a8844f015c24281f7874e0faa05ac003028202d405c8405002a08a46178103007636dc0d98065068e08ec3708ecb1d9e19ec03c8eb5072e106c1fc855b082a371a0aac66b043a006c0a54141802a0f0400180d3080a00540a081f702aa08ac55b80d715f62cfc76c86bd15c505560fb822b167e014c08f80d3070e3b6457180c515f603945af810705320e1c10d8b0b036602dc05c80d30db2358418781551e423b9a0aac1690d5602b412c8485046e2d3c37080490d9a055210ec2730d3907de0fb821d1e922adc06b8afb0d76112210ec227043a2f6c06b8ce2843b0e2c0c18e2c83ef02d405b80b904562b440fb8349167e02e405b80b503ee2bec08181b31dce0d1414c83871d5a2b8c21d830b06f107de59f8a73094e2c2c02381031d5a2b8c0d980651ac22a4c18a830f068a08ec1dc86e11d9e19ec75a852d09a218820a0c141043a101400180b9002a09c40d98b49068e08ec3708ecf047207da138c2271b6e06cc05c83470daa08ec07f86e11d9e3c7c18581491e7d08e678f830b1e29050610e811f080a000c069801502821a5c11c87f5156d08e600a84050006034c10e811f028208e41158b3e8473034c3558273044e29cc335414182d210cc0a08b3e843b101400a800301a602e410e887d080a06cc00a800301a602e410e822716921abc56841f783662d24571834703ee3b7c11d421d84e21ba41388b3f02d21a7c10e8e2d06f61bc411c8be4843b06cc10e8bdb0d06096411b86e11b6e1acc634427184e2089c1a4cad102d62bea138c169028108765a48ae3062235820adc4cb0a2505560b480ab04b20bd40e6400380060f3c6b94073835a3bf473f81f4806f0b741804003880a005410e8003006e32dc1c3821b193e0a641458c811df900de0398187051606cc0428065006e056c5d780391d4e1a147458ed11d6a08ec2ad81550cea19c41cb8cfb0abe3d4467a415b806e08a41384037845201cc0c68299051602240ad834907163cf43428ea71dfe00dc01f803b077e01ac09183a907390efe68c8a85094d0ea607680890532109421786c508322ff21cecd331542129a1a4c0ed01120a6436286e282b7061c14c828b1dfa1a1479e838b19c505462b38437082901ce0a8834902b60d7c1558bdb19c60dfc039434982a2056c138c29905160e2c79e86851e2d056e0d9828b07fa08ec1a28711070e0a641458f3d06f2086c342830b1dfa3584629415182a20a2c0ad868503663b4411b825904760d1434586c91d163c7c185822919c609c46bd8c2e84e30a640768053015605a41d4819682b73bf4114821f1a31054614c828b0716320477e8ea7045200ec68c84a71dc205ec53f4003800600541148cb682830e340d44003843a101414581b3010a019400a839d0282000c0c7815b17ca00e475386850d0e3a2c76886930d523c7c11d8237061605440aa825f1e2a025c33a8d231866119c1cb812509b20efc6ec805d0aaa0fc20adc18f0d720a2c0d982711cde30cc01d83491d4d000e00a8405043a0e7414581b3010a019400183fd04760d1c5f280391d4e1a143438e8b0e1a1a4c3548f1f1d6a0c2c36e8f3b02b50ff6145808500ca1b8475b8ecb1d9e3bb47538eff1d6a00fc01c841b07fa156c5f487e517d9000e00a8405043a0e740018db70006)))) (q (q (ReplayFast.packedGroup 6 0x5c5e0407782e201da5cfcb9f192205bc5d64b9f82e205ac5cf4cb78cc61d2a659c58b07d932a6036806f00d22c54148828f16ba19c45a34c998b2e08a4111855b165e2c1c574c1ad18c52b060138ca89557132c26e478380da01a458d806b15ce195c33686550cde32643c18b4a95532aa45618aa502da2b02554caa9155605bc5744aa982e205ac5544cad83921532655c027002e171c2a883ec80ef025c03b81249953171c2de8462994f329459e438b802600141c544e189921382566c06f159a10942158c36959b01bc0348acf083a2b32652c425085636f2650c027002e15441f7478386221e0a64fc5cd0cd507ce77e868503e61c3264dc06f00da01a4211842f16293266037806916ce157c5ad4c9380de01ac6428dfb0622157c6f286711bfd32360fd86b5028d322e1b68392991301b4035837305ca0cba643c3110e611d1e3a3873707fe1cfa641c6490e21318e1428e768cef19dc7994b0b835a29461488f32949f12b4384cd550e11285602580e900fd263e24083a508bd25ae32b867291cf096412e82511651228e1418b0a8f73063408381468e1f0ecc31b434f851607ea158c55f010e166c0d98e771e661c3c36d82b10df2177a103c181030a043c0b340a38c8a29143218645149e191c4b586190c2e028c1af837706e6263c33882070a720d2c2898231089e16ea103c7b90f6e03444c78a511c3e2854451834c8147191430b86410c32191c3218a4f0f721edc4b586730be617bc068834f131e0b9452887b90f6e0d5c1ac814f0146384c50a40a381a212ec10382510146173c6224207805e081c60a434f94a2387c50a8c630b9e239c451834e98c712ec52888a3069e239c0518c45875a123a451c14f02a639544514c2f866e0e4260ac14b065d302640287d70242215a603c027002e148c25f84b907d91cb6392873b02421cb2602c1530a29300e3018e5c974f13c427a84d307d92e6e32983390ccd2e661e48b978a52151a5cac3c50a8d2e4e2a48b918c2a197a3e1c18102fe014c05747af8a4e151a3bdc2e302560c1a3b4c5d50a56167213dc5cf015209ea3a7c74f0e4d1d4e044808d0b9a07a413e474f81120234161874383b609da39ac1db061101e603c80748e4f1cd43a784530e4e0e34229874302a6389c01480190a1604dc28e8c088823023c044802d00321044246474f88a61d3c3bd838d0ed21d4c3d787c30ed2114c3a982db02a62e441a787c697232e440478089011a01ec2e0848f0b7212cc29c85968f5f022404587af01261f0c0a98b988f0f072413145eb8caa17aa3c0c6410eff0d7c339477988d637023abc4a90bf51d3e3bd8787071a1e04229874f02a618e43bc87568ef70e3439584530e8a1d3c5c9877b0efe134632284d0972718f43c081530ef30224046808b19522e6411980930f0a38843bc4b87811e023403d8089005a00642e08b868ed70f2c2a345c58b8a19aa1c6c3410e9a0e3439a876b0e552e462e38c04970f124424784b307dd1dae1618089011a1dac13b47ab8a1213ba3b5c1c70676197c3238ed50ed51d16323865e8e7b0b5c17a47338112022c0c1438d8e6a114c1c646cf893a178c3678edc88a70694634438d86760964617808f011200a400c808d0056022c09a8745071a0e243938b9104661ccc2298b93172e1cf4631863d041a07bc7508b8700f6024c3d54b9187120e343998089011a022c2298b95188a329c655831104c232841068c988e8b1d14393474983923b523a2c02900320cec09a8259011e0224046802b01162e9c119845317262e6c3a4872f00f607bc3a281c91721114e0a9874288a311442298e869737097412f81711916086c6434b938112022c5b5825d04be301c10d8c02970f2e1c5c9831117352e5e044808b04be096c5cb4c05811e022425c848e974f02346028ba702da05bc60a4ba7980a02240468b7302d62e9a640c4550b391cf6393872f02421cf263ac12105e931c6294823308aa1682634c08901160602631c089011a022c5c88c9904ba326a62ec1c71da931662668e1298a712842fd4c4d8b9209ea1a7c233069d3016044808d01162e5464481711809312616d8c32988314a42a443178c8e0c5a604c089011632345cc8171181130fe31f866a9867054c1a64c2f805205225d1c17102d62e8a611c4cb09bd306e2f38612976705bc5d94c0f80ae02ba0e1c233069507060e081c30c6d2ff631b81c306b919d603281ad0ce92fde24e839f0abe103a0e6c1ad03992fce1aa816488ff11fc3354be981ee03425f2c5bd0b6509a614a82690372093a5e8c04f00fd2f361e4854c975f132c28a4ba18a52152a5c6cafb01a2022c1ae4b6388d611a45bd4b4991de297c58ec2af06fd0d261a48408957b018c043859b157a2d7458e8ad701b2010412e839f036604047854b3381f203ac5c04b0b84ba2c2a593c05902752c2e04a8ee5046905660c6810702b12bee046829f01a12bbe71e8e3f0b8216d2571c11b02cd2ade0318e9c95433c4411a4a9584ba2a4e0d982349517017401a436585060ad41b28234846f0a0c0d7825b046d2a16235826101323a8c15b4a7f822a0522539c355053e0de243ec3551c9d1fd632983350ccd1efe1af823106ad09ce13980ed015d1ed605481848e23149c31046ff8a4e1522378c2c307291ba619f8302827f076c1804139827e) (q (ReplayFast.packedGroup 6 0x5b46fc8bf108fa117a3c6c1b709420edc21841b7802206dc39f85051c4e1d2a3c4ccb309891df60648483195613120dbc315085a004428f81b70efa01bc54c85da8efb162c60341b7862a10b4008851f083601bc0db8cef0efa08a4192477d80de01ac639818901ba01b46a987150622375c037806d1aa60a1454c80c9098a119c067805f004a19c46f6866b08f6173c2e084871bce09445f3849d1afa1d7601c8108836f032420d81b709891d463c682af0f6118363e482af0f250c56008841b00de01a418a85530c1a2d6c5ac8429169a01a40378223161229c401380170cd6154411483ed166212242e78691156918362a980690836009c00b860d14ee2d9420e8b5304462c3c335855104520fb459b84890b9e2aec348c2610e5118362a98069083601ac211841f15ca2d4427b806914ea033c0138017004a19ac2a8822907da2cd424485cf0b821d744738ab88aa701bc0348b3d1686108c5a04315802201bc0358069062a2cf456e8cd316850c5600883150192106c262860d0aa6176a344c41f16611836064841b098a009c00b8cb288a3005c36c83c78b9219aa18ac0110a3e106c0358069078e088c2a9831515ce2bfc5878b53031201241148b3701c619ac036806916360a140378b5b08ce033c02f802508f6173c2e0848716c2094455d849b08a10c5600883c70aa6088c067806f00d200943068229166219ac2e785c1090e094455a83150e51183628f841b00d601a420f8adf15ee06241148b2f01c619ac034806d16260a145838467019e017c012847b0b9e17042438b4f04a22acc24d831500863a5a2a9c06f00d229dc538841f14dd114618a8e96878f106c0dbc26f036d0c5612e826116010ac63db878f055e1d7213ac5ef0ce509be01380170c7a18ec1f7410b8192176c33584830989004628d80108213097474b401180221a2418a841b0a3a042420e8069004e005c13a826f02162cea13ac06d00d2009c00b810b162509be22882750002125c064806b00d2005c1e38adf15ee19940c480e504de2c8c1588c990b9617342a980af160e010c55942b1851601a4158445180d601a413a83c715be2bdc0c480e50cca125c034805f04de2c8c042828b0e1a1a44228875119320ac63018ac10c1a2d545a782b1165d1d460648069004e005c2e585cd0aa602bc2318b0715662d3c12f846b013111462de85bf193109be0678069004a09bc12885bd0b7e16a464c8087169d09be2e685c904de32640408ab2878f13b46504275987e008c00b810302750426344806914ea19ac18a868900d200445a0872109da2d441cc806b15ca147457e818900da2c64067802504ea173c2e082510452088c5948b35161a02140d9825b01c6012408483fb0eb909d6344806900222d0439084ed16a2199428e8afd09fe009c22f8b5f0ea21df4034802708be2d7c043806b15ca06240368b190192017c00b83c5078e11b455c817904e602bc5788b3504ea1734083828501c62c343de81ad08a11df63d684370f511d4606780c900d2005c18780ad15e22ae40b6846d0ea11c86332841b0a1d0c56344806f00d22d6418a868900d201bc59e866509fe2afa18ac68900d201bc59e86650f761a24034806f00da2c540358ae109fe0c54034806f0a3a2be4072806b15c206243c48b4700d201bc0358ae1004632a4338866f0e421df45ae8c890932059c764810715d91e26034806f0a3a2be4072806d162a01ac57080cf004600941af877d12d6195c644878902ce2bb477d8347092a2c945ab85af04ad1a2627f8011158e2b0c344447b8192182c23d84c48d13108421583b70a3601bc0358023002e32ec63e851d027604dc67b82ff02d203740c486891a5d2b1e008851b083601bc0138017158e042c6528dc0958f004428d851d158e13fc56180dd083601bc0358023002e04ec09b863f05fe05a43358ca1159a10946398acb1a492b3606e806b18ee34a4565c1890d112b1e20d806f004e005c0858ac599de1094678410b89da0fbc1f585cb02152b0e2858cb6957f10dc3a546898d123bf253ec63b1dd5158628d8dc089f7186417a44f980de01b46ae8c9b1ab505f6698842f1a5d0046008806f00d22b3c0be8c3b085e01bc61e8c2d0cca32da0dac4370e7d05f6034806f00222b3c53e841b0192146c28f8c3d085a30dc2b084fb00de303460c817d036a2df2008c41b00221084213842509f230c4621866500d62ffc39f8c630e9513e6037806d00d6146c61c8c2518021d1c27c84f10c5a18c431a857d0ce230d41978c868ac303240118161030a13ee2ed8ee889f3009c00b858107dd06de241866a836b05b4392401180d201b4562806b157e2b246678ac30312334c56a851b15a62b3424b80e50cca00441ff84f909f606d42b081b70102021c552898f15a11586034806d158a0a141148ac6836b01a403681b5158906de0c48e76836b06dc0da8620802301a40368ac500d62afc02f87210f76335c565828f06223ac47648eaf0022103c2b0865c959701a45658ad699af157c1488eb11d5e103c0088ec9062b0c5432e4cd389ee1cfa667c51d0a3e2b542118ad2959719c45654c6389f619722aec2611d2d042e0118017187e04ea084c28500be3bb463186790ac21574084810b0c41332e0418eb299930a3c78c4cbf8cc61d9a65dcdc9192310846e04bc1804e) (ReplayFast.packedGroup 6 0xa14193809506f61a543668ecf039a07d4178830b068506de244866a812b098404a41b58a3a02fa0cfc06f00d631446908101044d042627f8662820b01dc0378011017e042408286650e9613fc0da416584460c1a092c2af07090426114806f023e106c06780c9004a0494290832509ea0424228860b098a172c2e785c104a20594158819f0ec21d6c1e485011bd5067e03787510a021ec45f84165834a0cec39641258a420c52084c06f0a420c543354105820a10bc2168de8820b37ac2158dfa817f01bc05f8ce1020a08a466d4105802201bc03580bf189604040368cd119c201dc0118ebd050a1a147688e95044e33ac082816902122eb45cf8bf302ca33541a28a948213004403b80bf00de3384082816900d6312c080806d19a23af43428e95044e1a34377828501be032400b80ab04b20e0415a410580de01ac6258101023e01b46688ebd0d0a3a541138ceb0d0e19fc354869301be00ec20d812509b2041467b810919de0f0c1dd8097175a088c6668675010e1c7c23e8cf4821301bc013801707d6119c242809717590416036806f19a2037c20d80c9004e005c01284a108562b145e083eb07de33342338545035a025c0e78bad04b2096c0558cd510fa05fa05fc01100ee00ec20d806f00da01ac06e847b021206dc13580bf018206240c58c6718ae31f4630842b085e3af46398c7f0d0a1a1c345868f0cca3a2c354867f0d921c2c0cf826d09b20494007810503ea0c5c3a5426d80d601bc0368c57004e005c5e083eb07de31442338545035a12c415781ce84d701dc00880dd1a0d087626c8124836f042403b80dd002200ec037806b0452176c633410988f601dc00880dd019201bc036806b0046005c0b4817102d604246ad8c7d17de33140c480ab02ca09641a281b71dc209ac6978d831dfa06b41458aa0836f008c0b2834500d601bc63e806d1ab636a43918ebd1e321a146ef8ed117e62a4c6c14109802205c40b4807701ba01bc064806d00d6017c00b842b0e4204246338c57171631cc05680ab090209641148c7b18c21c8c04384951d7a1a14346870d0dde065415a4109804605a4008807708561c840b2817100de03240368017021235145df8d53015a02ac1148481091235046ac8087092a06dc136835519fe353c1438e92836f08a47624109831200440808169004601dc215872102d605c406e803b00de017c0db8bd904522f3c3918ebd1e321a143438be31d2a2fcc38b8bc5010a0874084870d099e115c29783a0836f11ec03b87250192005c05680ab0b9e01bc24081b68e4b032400b80ad0156173c20d87bd09151c8e0378023050a0a3c1458d9d17e635a2390c16b02d2037403780c900da01ac02f8017173e328c65a8c47197a02b40c48481198608a4043849519621b0675e82851ce1176e0c48a8e88f7176c0c4806b00de2a0c008811f083619ac23d8451030a1c922edc0770022037401d85db0d821b1a2edc07701ba066423dc06f002201dc2ed817100d62e2c080806d177e2f6406e803b08361c843be8be7085a2fc4332847b04462fb47538bb70e460e6c33a86848e4301bc53d866a8bb705ac0b4802302c201bc20d8a89153101de03b873e84db032400b826d0155042604281b30cf101de008806900de2cf420d807716b2176c5ad8429169a01b40378069162a01ac5708a71023e033c0648017004a19ac1148ca10aa22cc42788ba7050a385c2e0847f091204241288b57156a06440c68b25168e2bb412e8671061e1d8c0b48abc821301a40378b5914e2047c067805f002e009433582291942154459884f1174e039c70b84670b8211fc244825116ae2ad45928495008204222edc4ff00d201bc59e87210a162afa09ec171027901de008806900de01ac570851f15f2040408f841b0192176c26284670a362d6c280873b09ea121455a804101ae01da2edc06900de29c42ed4a9d8c6213ca54dcbf315d52a6633584518192121c22884c494ef01ac0348adf083a2b920dbc1b70cd51c56188871494eb098404c47238cc61c8a537c30b1d35239e2908cde8d031a0425847c98466381a3d4c41b0f511ef6137866a8f772b24616842518611ede3db8b3d085a36f23dbc427083e2cea3d8c25d1b091eb60348a770cd51ea6137810a8aa701bc2a986918d22109c2128dd08d23372c2178dc8862b2a7c2168a98836f2a742158a988023004418a81b7084a109c34887a9045237423d4c41b0842109c3ae810b0f1f08a46e14691862a06dc00886908f1b06cc73b472983920be2348c41b0842109c3ae87290d211d761378a9a8e53109c210841b019e0324036806b00be0094335877d18f2355c191851f0bb611ec06f828519e613146f8818908ce173c2e08487093609445f5875d1afd1a462138421084a106c0138017154637cc6e88db30cd6088c2a88d3907da173c244869117f106de0088315083601bc0138017036e1e34216842f1bd2372454e82231a5e19ac11485511b520fb42e784890e5209845f7478d80de106c01380171b9637ec54f842b1bd6088c698866b0aa208a41f68dab0b9e12243488bf0879f0a2c75a41b7862a004403781b70a3e33e406e8dcb0f1a37ac01f8ea700d601bc63f851f19f2062406e806d1aba033c064805f004e1a1434586c9033206740b482291b560a141be8de10ce20c3c6fe8cc7079e))) (q (q (ReplayFast.packedGroup 6 0xfba3b6c14f04620d720f8c20503e11d8e163827a8ec300cc128475d897211823adc2d506b91d1e1c2874704cd1d461af8e628e8f05c417c473b859a0e3a398c1c908e51cb609084fa8e4b064c1c2472385420d5a390c1c905e51c7e0e48c408e370724196470f87621c3a0f8c65903e11c5e15582788dbf0f2c090840c8da303bc05646cd8a521daa206c40d09c50fce1e583f28d8f1324360c3cb09b91ac626686208d5b19442be430f811e00d409a830e8d3b0f8c34e46a9821e04d2330c0110cc21dda353c0110f491a56008878a8d2700443d04691823e38e2343c02f02cd12de25b80d08cff064c1c0467b8062007c09d4679876639f233bc0f9030119d62648a448c231334514460b89fe137a2edc1211c71158e32a857c8ac3140c28389e88aa718ec33544fb89f6197a297c527008d13e61ff856289b30f2472444cf8afa161471844b1858609fa242c4391c610f6e1ed855889030174249447d82421cf223dc12109bd07ae0f5855888e7048417c445780221db2228c0110f29112e2c98198881b187c17a43fb87921db21fbc0e1149d02d60c780b4802b063c00a40d7821a112a020c0d700810eee06c88a286d30f143d7428d851a0da21d0c63306b102fe2e180be8717010c53a41cd807a07321a7c0db0dbd038e0718ef6869304540a5432785be0d5a191c5bf0d4d0c762d68e52862f0a7470c431580aa07ba187c3a509e50ac600f846284df157c0be426d85420342135c52b0b41089e0e48b92843b07242a441f185ca0ca20e7c4a908e506fe1b7896a836f1bf4000800d069106d616f8358833f0e642064199854216bc2fa417d871619da0a2c1b3069d025e04b8bb3192d04f651f83cb143d042e08e8166820b06b414781f4820314f401a40e5837e3932064c5c10a7e11742d940bf848e09e203bc0570155017e0418107031a3a1a023c2d70c41005e2af8a508023004402f80770836005c213806b084a32142108c790efa2a1c335401780d601a420d8a6d15ce108c20f8ae502162b7a008c51b09fe01ac034805f008e01dc20d8027002e02fc008866504522b6c064855107da12242e78223154e2b641308cbe8193017c20d80770f7a02fa01dc6950d9a073a008c41b00ee017c05f8047002200ec212866500d601b462d826f004e005c1118c55035a08a463280df050a19ac655855107da165c23384890ab62e3c7998ee314e902fe0358a770842109463b4041808204f202fc05f008e19943a5807709fe318c39f40998312038c55b4081861629ca039c4d70c6d017e008804700ee01b40408427084a017c6b182291b66037c75e82850d0a3a2c1118d3900e606b46498f3280bf1cfc008808100ee147c38d8421084e01b402f83fb0132355c3c78cf3064603740c486c0813301dc040841b084e10843ae810a812f05c40b58ba4810302046698076810301dc04083fb0e7d0206034801101021c6c57f8047031201b40348b1b00be08a459b828501c61a8436480cf019201a40cc816902d60c3c5794081808e01dc008841b00d2147c5b2841d092e2d4c04b80bf013202040c880e516950206080806900be050c74c86b10102021c00086a915762d84240819e81cb011c072831d00d2008c0c68af31912059a072c731017f0044034851f16ca01dc0368b1b06222d2c20d841d16a61e0c338811f00de1d1c3d6857d194218c4278409780da01a458d8285012d026603480e7012f08a459b4047808e02640824047812e01a404c8b4100ee125c008806b15ba040406780c900be2bd438d818901ca02fc74f8ebb028a0fdc02386a10d9206640b4816b061e2baa023c71b00d201ac56e810100da2c4402f828503e22cb433d8047043e2c1205fc06900d62b740c4806d1622017c01186c71d620664147828b02d205ac59c8a9b16410266034806b012e2b7403b8cd30a362d0a04bc09701ba037c06a8077084a108420d80991b2e36445e5822719b1026604b80dd01aa01dc21084270836032404c8611098a02fc24288e71b8502fe5d4852117bd026620d806f00ee109465d809701aa2f74008806b18d604040368d49152e00ec10f8d1b035a06dc0648027002e0fb4057819f0a8a096435686cb039d025e008803b1d4e025c04c80bf020b14742a940bf812e147c04cc7a9002201ac38d86851d2a1a1c03b8425007601b402f8ce518d6352475d8189020205141fb83fb0cf207c4386409780ee109421084270ac2370a03bc0bf0a3a01dc0378097017e147c3484097817e01dc008841b019201bc0138017045204140da817d1b5610bc6d4878900de089c5e780d50076119c04b86871d4d025e06a806f00d631840368d410076008c34980970132088c0b4816f1a1a32c412f87231ad201cc5f983111b3905f60da841b020a09bc05f801100ee00ec135810102fa089c27c8ebd0d0e1aa40db819f8192009c00b80ad07d605a410e417d81be00ec20d806f0a3e13e475e86850d0e3a54349867f044605f40cf8bef085e2fc20cfc1ad004e005c0cf826108ce073c2a283ec833f01bc0128097013205bc53a825904ba067c64e887d1a0909ae06f803b00de106c0358c7f085e31f475386870d1a1a4c3778227171609ac233809904c2088c628426b80d601bc0368c57050a03240138017098a0fb42fb8555056e0984628422784de1b4204ac261035a) (ReplayFast.packedGroup 6 0x145c27085190a5212d417886110f12257c5c58a748c2313845168a11174a384c53b89648a3329043608a20896b0e14067851709c214643c489230c7e12d228cc4e1125e284431f8a8915e9145e31c8af5029e145c28a84cb0c21145e28c84cb099a145c50545198c7212d65c58af4870b033c57f8a37176e291a18ec60f0a4506f61e489c8819f119c06786230c9e23bc27081bc808f14a402341bd88ce188c1c288ee819f033c0de831d09c22e2c25a417782ee123a25ac3590f7a0d7472a83fb804a2bea18ec63900562af457a8bff0c6e149410e8b8b09961e520dec0cf10e22af401586390ca62ffc31b852511da1c7c45b88db17262392067cabd0056033c0de84b507f606941b6839306ae19cc0728295063a0944012803303722b345a484d71cfa02843748669091d12d6311864f0caa10fc4a288b112861ea44a343fb819e06f41fd892f116213844858aab09be0edc1e4811f123a12d44a382af17160d6453d817e87f72af4015863915ea053c5ff86e906ea0fec45788ab0eaa2e5c3b783fc87f718e40158abd15ea2ffc374837506be18dc0a78b4b07f61d9c49c892d099a2aac28c876f876e113c5fe43fb804a009c3b785430b0a0fec55547678c7200ac3af860d163a24243d489068c1b14f455f80a70c1e19e40c2805b17f906f60de81a506da0cec1c841bd837a193c270838597160e12270c4cb0f1d0e163378358837b18fc21f8abd00562bd45ff809b0dd20d7c0de87930ece18341bf41bd8c7e00ac55e8af517fe1ba41ba8bbf0c6e053c21f875f157e06f4183811f0cf22ff43c883b7070a238c27088e88f232ebc521475f874e0ecc5fe43858c6e070429e835706be2c744e187a91381026e31f8637087e2c4c04d8025004e09442a1835706be161400887a30eb22c7434a40cf957a00ac06789411262249c31c8b4b0c9e132449f8bff0ebe22b448282af0bfe13741c284a10792064c291850d1225033e2338abd005618fc47780cf17fe1d7e1b686e9952a19ca067c4670c7e23bc21f86e9004a033c3af87910f8209445af48ef8c9e195452e8a1911de296c3d4c5d517811ba60158abd0c7e10fc59c8bff0136297451b8a470992137c08f87a9060d026e31f863700562c4c04d86e8980339f45fe409b969218fc09681750a46143433c809b17f92ffe31684d7004e0e9c1d88bfd15330dd454c835697fb2d2424680a101a12d2625d80d0967318fc1ac8af506be193c5a489bc92c718d459c492b967213ca3dfc7bf06fd237e49589630e36237a5f1c1c9174114ee16580d0820314ec0804bdf87a613ca5e7c1c917970be4179811f0c3a2d3c2794bc582622baa4b3c1d303c200d234cce4102ea0c0a25ac5c7096a15be245834f889e144a0e5c6450c8e259a06dc4010a52167c24e8b99055e38042b78b970c02072c06d834f07961a64256495f92461c6c4af4bc1988217f412d8b2c9433297c21f8a18977f04b40f08306976f1b1c50c4bb3963a1fe25d6c2d301da03dc0c04ba98462098a55ec02f15792e9e19f866688cb023c2324ba585ae3c325c9c2d70c9a3cba53fca7f029200bc17687bc971f113c2464b8b829e14525afc35716af0d7c58e4b4f876e152a5a5c5c70a592d1e2ea8b2c967b2ff43de4b398d3a0f4c55c4b3583922cc6179861d0a91295e1578b1d06be295c72e4af385d60d445794b2d8a52167a594c03309ad2c4e1ba8e5d05420c9a588c9110392231a48cc959119e1c6c48c476d87922aaa28bc45508021db428b4b05874e0fb257fc63915fb164457cc5d10cd52bde2668f0c95eb1ef41ae802f0066135c0e04af39cba0a841284af1823e182a576c4c9136d2bae0b283028bff0abc2ff4ae78caa19ca2ffc5ff06fe174c1af8e5c95cb0d7c11883268f4700443d1451788aa145a56fc4550ed12b762ea8a508ca70dcc3294a9b86da2a6a3adc4a91c1109ae295826b0c4208c43ad4adb8e8a253a33ece8f0cf92b663de801d15af05fc0c180eb015d2b562658e1295a7172c00f80a707ca2a82568cd9517b635cc02183ba80430d641ad802105d62b1239bc0110e6d0086045802115852b3e55c8356959b00940e2824901a12b165628abe8057022c01587bc959731b46a58b431b3236e414783111d712b266368d4b1686366467387151b712b1e2ea859e91f7191c32288fa958b033c1284ac386b20d6c0468ab89583022c046835a957f2ae401a8abd82be1ef2451ca7502be052c4514477895211da55cc2eb05da00d2553c53703892a6e1ad8359011a18bc54d4aa386da0e42550ce7d09212a7e14a825095370db472c835b15330a843394a97876a00d2451c2e506e6195c451832e952b0d5c18e86368b8b18ec2e24a93874a118a547c4ff09e92a260a78e12950f13cc1248e0c8ca7194c1728a8386ae0d64072815f182929ee1af819307051d1e157874694ef053c53ac2e506e60d62538c2e506e60d5a536c4db0cc5295e2e985fc8bff0abc2ff4a51855e17f24b6c1c90dfd23b64768a570e3625b2527c6450cbd29160ba8160943f071c133452f899a1934297497194c623d438d8970939f05e41ad48e78a7a18da451c0e506ad1ef61ae8359053e09423d8c5c702051eb602d83ec8f53071c62047a18b92040a3cac4cd11b11e3e2668a2c8f17132c2648a468f130f2c555478387960f244e7477d80ba)) (q (ReplayFast.packedGroup 6 0xe4c1ab82cb1e350a4e1ec84b31cd613d4269852302f606ae73e848c8043198c010415980221d62022c2310089041e0e482f905e6047c30e8b4f09e9011622785a080431f04067863d0cd60114010810702b218d431782eb09e2184433982510c0a0fdc1ad41598c7a19ac0838c03157a0d641ab8795029203940ac862d09e213bc0ba83430a46155c2208ac882b30d5c01586110ce6094430280250639041e31e843f06e6164408383510ce2118418a410786ea18f4335802b020e056427881ab02ea148c25f8cab080906ae3378b3c82b3041c1b9863d0b2210fc26984eb08c619c456c83550629041e1b98abd029200ac1ba863d087e13bc27a84d308c616441a18c6d1b9e370c043839b020e05d429184bf0d4e1012083c06302d20d1472087bd197234740d58159020e012433e4021808a033c31e866b0ba20a4c1fa863509e213bc34e83d3090600841fbc1750a450fd601583570776092415086730c5a13bc34e83d315890eee3d1809c8527033c31e866b0ba201143e0837306ea08e431a82eb05da0d441a984ef0d3a07bc0a48bad08fe19c41498315868635dc43f8dd50b36373a149c6351cd61a7472a807f0c7a19ac2778489090611fc317846702d20d14333821705260b3c3498962859f1dc43c2871b0ec90a4e14982cf062a166c24e8d3f195e317c6c68b2b179235b40328285031a039c01e855c862b2d9c6b28db51b1e2fec01e81ad07750b3e5b08daf1b122fd401e81af07750a4e6848d350b3634ea11cc37506e600ac04e80250f7a0a4c0ba84f507b208e2149c523096608e622b80110eee1c6c3ac409d96920c72022c0cf0c7a19ac3e085090a16228c35383430cf210fc022862f05d61844128809d0bd619cc1ad8209082e1474303808b08c208e40c28a15062a08ba11cc6330c6a04bc27683b5157102760228353013a14740bf409d808a19e431a8633019e18f421f850b0a121a9c09784ed0a3a11846348ab9076a160c20b4045819e18f433c843f0f82142c45183430a121a9c335804506ae027428e8185052608e4279429380ae303c1f680cb0ec108e631686030ce5027631e843f0056118428485eb082e146c1ab80e506b217dc4518a7f0a1605a409784e909da05d40bc86e90c5619b41da8abf03722b3406982cf04720fd404e829307ee11b43bc43f791ae07244914293810e2e245de8bd917aa0a4c03181910abe1b3a04ecd9b19d235345f0809d1b750fd60438c4f19fa342c5da8d131a3634540318191050a11b424a8680847334645ed8d951b6e351c671809d86fa0fd2022c0cf0c7a19e421f85090f82142c45186a714fe0dd426180450a3a05fc0c283550cde19c450a8b8d013a03b411c8b0509e508e6230850b0686142426984e71c6208e40e38c41115908e643f8239115e22c42cd849d1ade35c46ba8b210092108423483f69163021c6cd8c6f19d22d146e98d790506125474948af9b8e2cfc6ca8dbf1ae6108412d88d28473340c68f859b1a310116284850b11461a9c1ba84c3157a00ac31e843f0bee0d0c0b48345025e13a4276851d0cde19c42308b8d04722cf4069887f06aa05e416780fd0432011445788b10b3635bc5e18d751ace01241448a849163366c6e98dc51af22f841418049150922be6a381ad15a1011667e8d0b176a340c68a81b3008a0eea261c4c3171919e6067850b0a121a9c31e866b0ba219e431788af09da22c4339851b0ba621fc73c8b2d089e08c44e7848c91630dd41a98e550a3a31a406848af8c6a1ccc4954679819e18f433585d10a161424353802b0cf20d5c28e88af030a029c0508489150e0342457c63d0a1213a471286e88cf318f433585d10cf2147445746798c7a19ac2e883750a1213a42768e250cf122be1ba818501422e32456c971128919e601586370cf22ff23e0c6c1019d1efe22a8a168d830b7c5e242d1834a0b44314862f0d8219aa33ac4cb0ce91e8e012825086d70dac61742d188a606941b6835707260b04128802505a11e5632b83731505033e33180ce8f27259c18040db81b60abc3df478f89962bb2329c3cb0ca51b061b683930c0e19ca067c0cf0d821e3a306c8e30c1a24ba3c8c4e10a291e3e17282df05aa1db417981c90ff11db64a08945127623f427085291e191b063608afe8ebf006409d87328d831b0417282df0b2a237c3b6875f11d91db617282df0ed91d7e265875e8edf07245e6476d926e13243af46c18ede0b9416f82d50b2a1b043b6878f099614a455583c9118e2e94459478f973222a23b6c71f099614a43b689111e1a23da360c6c10e3e1e265cc89128edf18a421f82e505be0b54294876f11c2236445a864d0b2a161c46288dd09f3175427c476f8a5208763b7821d124a2bdc47c476f8a52087449347679c8634aa3afc4dd079224623aaca530d8e2882360cb9911911a562c38a308a2f18e432786e906ea145c31b46538792274a0dec3cb037918461ba85ed0ce5183638d89648a331bfc4e045178c7200ac3af860d0b2a150c00e83ef180112d601280270a8616143d14385804a009c2a185850d2909ae31c864f0dd1033e06783850c46193c33585d1096a138432786550c821464135878915560f242c989d284d7284451f84551c26053c13544b58c9e188c4778a370d8e291a1c2c0cf070a145c25a88e30f12235a25ac385019e) (ReplayFast.packedGroup 6 0x974556825b1561097612e825f16050e361c6841891fb0db4161872691f30334393837891df13b41f7441995821064393438d811a022c19b835b07191b56046808b0da923b65578b0104c22c7a177c03300620bba473c3e1153a0362472c65511cd07ae2e683e703d5238612380bf04fa03b405641d78a6e075c06c48df83b609e245bc5891ce922d65c885468593038416448b18242225a457c80d039221e2456c5c30a7216d2301c36d1cba180c55148a38a72223e2f785b48e2f0d84703837f04621c5a432c37310ab0b9453a8349065d1a661558698905b18f4228c32b08a2052a3e3c36f08311f061b6838e83e30dcc0f8477f8ba61dfa149c2931be51efe58684271a5d1e8e06f8efc8f2b014c05947918bde06fa15ac3e109dd02be15a8efc8097012c057478980b613ba306c24706b618341ab438b8a720e2a01bc333006d17962f283968f0b0234150839c84df127c13747798542095a0b8c17102de05ac5d54171973a05c4647404380862df23bbcb83182605b460f40d5981605b460b4043983205b4606403b8086098401d80d48337066c36486ec85ef0b6417b4773805a0fb23b8c1c1049d10de4478437112d1bae0e08e4e856b1bac15a476d81261fe21b2c01b0ed906be0d7825b06c91db601883ec888300cc01882ef074d0146028844100fe111429147658b8614b209dc04d0275004e1d58f50801b00340098e768dd316fc3744761942a08ba257c495095d0bae17587f88ebf1704296475d897a03423acc331006d1a6629486990a911cbe0738f268e5705e40b0472180c23c22204c08d053a03421cfc49b073e1022374c5330b691b3e2f385b48d83169433546bf81be01d221dc53908751abe22785b28d4f16642fa469d888613ca34ccb2d038e08c413c46938c7a18dc27483068877170c21d468788c2171c3ae83ac8a8719a435f428d831e0a321c5c5bd0a8509c6054827081b3172c35740d581b20e2a04ac0d5012907ce03281f28d03018c74c436383160d8a145c28b1e790b26215803f00e90af616482bd01a119f602d8e45026d19e632a85f30ce5198602d83ea8c3b13fc29146118ce60a8454c835b0c1b046c0b04607834e1612302c2af0705180e1c785a185362fa22c2c37101a112462da83170af903a6044808f092102be07480ae8aef15dc31b4561834a06121b5c3e706d515760c28181021e2c9a2abc05b0275057e01a815f1585141e119826282b305642818507133515361eb84d309e5150e2f285b48a77022c046835c8a2f1a1c12743a5811e0e92273c4e71ada2f4c12f8d1089cf139c12d82611791139e5dd825d1a11130e0dc8254896b0b7c1814465948e1efc52943a5874a00d21d8c3b108bd115e0a5832a88a30cac1fdc1190c6d0fde093803487eb0b84171803486d70f5c1b5438585ce0e121ddc0571d490e16174803486d704c43bd830705c200d218ac131061100ae0158834859f383401a812909e106de054848e80cf019c0db41118222044c31b42938cca370200ac1b3002909ae30780d1013e081a10ec5c30cd505de34c8300805720b4281882e804b00940d2836d1e520e4a012c02109fe00ac012409d843a216a04dc09b10b900ae172802b14e20dcc4b582a10775009601084ff004a12e4291843f0c52068c31184b90b8e1844232817704d50096010809d004908e62838854813b13fc04e82cf052608e43f685050fcd08e611c850510861c7c3fe42cf813a0b3a179c0290ebd0b3e16782eb8fd6140c3f642cf859e293c3a28960859f140c11cc8650e3e200204ec4ff05be0274098830709ea071c06dc3b70a99027627f809d01b608e42838503118d08e646c85051189036e06d81758ac227742828a2881b70b7c0b481750a0e140c4f580db133505d641c850510a905664cc85051359033e06785070a06278a067ca250a0a275a04ec2df0966148c0d1826b02ea2baa013c5011001009604e87f9013a009401084ff0b2a056401387eb047218d4277872b12c502760128021013a13fc06782cf0966026c30642cf89fe148c0d1887109c214540a7826b05aa1c843b6426b86b21ef41fd835c819f08e431a8e6b09de1a9c1db89630f8e2f8c3b9409d804a008427f8595013a033c46f821d90ca140442140cf8b2a1a4c11c863509de0b3c4b1409d804213fc012859504d6087417580cf05da2bcc38f878909961d7c04e837517160d6a175c45700221c6c3bb426b89fe08e431a82eb0d3a13bc38f83d308ae1cbc55f423984720fd210ec5290b2a114406782d50439033e31c80cf0a2d009e3f685010fcd009631f866b05be0094360802109fe009c29184870302053c135879110e109ae067864f04d6145c31b835f096a0e140088b1d0eb1009e01084ff004e0b463278ba6804f064c013409b908e1404433402589660b7c01586c10c7e008427f85230326033c012802781361fe2012c2df0c7e193c58985850c6e027401280270a85026e36082d10c7e0b7c067864f01362bd2168c835024a2202067cabd00562ffa010c0cf0c7a008433582d1004206941b580cf00420c5428483f70cc2130c17943f78042033c31e866b05a20c5428585090d4e0fdc261c62f08a606941b6867307260a6c29d43f7862a142428586a705e50b4616885d0862b18f433581a50a46120c277863506da0fd2179c1a506da))))) (q (q (q (ReplayFast.packedGroup 6 0x7e45c286db0bf21be42f140b5854602d208bc01516d203fc0a14069802a2da407f81910285019600a8b6900c608540188069052e0a6414a8b7116f22dcc0c8808500ca3ac4070828e80d300545b4821501fe00c4011802914f2034403480d301ee2a945b6818902861a0471a808300021a2c5b580750236047420d856a816b00a401180d1002a2da40188a79031206345b68b6b0752046c05a41158ae22e1205ac2871ea101967678f0f0289005601881170ae6005405a8b85054a2dc403282a116e60a0c78f4065802a02d45c282a516e2019408a8b6b054e2de41508b73068e06cc14d8b7501be063c041821500621b4c7678eb71d6208ec24d8599035d045e00a80b5170a0a945b882a116e60a6c5ba80df054e2de408a8b6b0232045c53c855b02820a345be40b5802a02d45ba8295052e2dcc5b882030da612f42ad83ce897b080c3698015016a2dd414b8b71052a2dcc0d987df057300c47a84203822a2dac00a80b516ea0a645bc829516e60d1c14b8b71036608540188eb7047616642cd81af9cfa2dfa05ac0b516fa0ae45b880150062080c7a840b585722dc43728aa500c204545b5801505462de414e8b73068e037c06580ff093e02d40b481af06f60df40d48b6c835f037c0d7895e8443037c2af8ae904410c7e77f830d883638c215cc0310572126424f8b81090a2df215cc0df0512063c08a8b6b01060854018830d16fa157c15c430d9ea238c42ad841b0d35063e00a80cb022a2dac08c8117042a00c40118029016e063c5bc8d5f0dca0a8c5c28aa516e20c345be894704dd0c3653c830c802b046408b803114f200545be830d8aca3d42147c4851701004e5bf855b0025005600a8b850052008c06880d3051e2dc408a8b6b042a157c24f831f16da061c186431f81a61b945998313927209bc552430d81060ae674d82838616053200ac01502bb19c45bc4015850612dc08a8b6b06be0a3c5b88119022e00bc53c80150ab605045be828d02ba2dca146c18f042a00c40d983470f1a0f3c24d86d316fe3adc73e85990475057618f85ad0aed0056014802301a20a0c25b811516d60a3c5b88119022e00c425e801516fe16ac73e401580620a0c25b811516d6063c1478b71022e0464014802301a212f415c86f51d1e0d7c07f802f14f2005418f8b730cda0d1c146863702ba0c4c18685251e6900560328a790b3219b431b85ad002916ae03285990b5e005600a8b728ae73d445be44bd94f23d445be8497170212f424d8b7e897b16ac25e85e708c50ae614184b7022a2dac0c7828f16e201940418119022e085453c86a10572125c24a8b7d16fe050400942b98062045c08c82830d1604545b5818f010608541478b7100ca12dc35080290046034437686d706be00bc53c8b8116663cb45b68b7506fa0ae42fb857316fa126c5bf85ab0ab60f3c5b985af063d16ae2fa857b8b5615de33686368ae729e40a08961082912de0118029096d0a0e0118029050612de06980d085072e1425b828300623d445be814d051e2dc42af811516d6020c10a818f14dd0a0e24f849d050512de32a855b170a04545b5818f06be0a3c5b880650232045c10a802f14f218dc29c831f16e606cc1a385730476166c5bf878d0062008c0148499093e118c5c08b7d096e38c22b9c083042a3adc776849f093a2df471e8b7e863f0d6412b428f863e0532143c5730af618da140c213121508561408215170a00bc14782870ad20822143c28f04222dd414389368ae300c44974215842a0a3a148c5710aed0a3e5b8828f16f20a4418cc6711709083624c849f093a2e045be8b7f011e1c62038cb6d03120c2c06980c716ea01c407e8b7706322de43dc837d06ce1bcc765820d12c525c673d8144895b1c2c25640e181c20a22071c5fb01c507060e0825681bf037c14443b997060ee45be4937926e2de20cfc19f16f50a263728aa483f707ec5524215851208524b1cefd16dd08461088b76925f15e47a847b9850e2dd407d8f1c842b084c5ba41fb842a2dda007cb75001708a45bb40098322018c18880091d623b24767800f03f50026004800b1919039e2fc80e705020a8c14f8b7116e624bc5b783cf1c760ada35ac281052e0a645b88b7903660c440fd86b50f710fee08b83fa85072dfc0098b7c846b0a0c12d80af162e08d24b0c41b01a62e0407a8eff1549257e5bb820d16dd08861108b6e80d301a407980d0928f10942138b81128b146c5c149439666250624b849509322df45bf8b850ace004a49fc3a7151524ee12d8b7292731094211841d154a2e0c7148b7a856f096c15b431f863e2dda49bc31916ed1e36042878c92632dcc5398b6a925f2494495c0e705221094137447988f22a4a492caa5044308845bb40798002002c03c49239e322da248cc20d16ed242e5ba828901ce1094137890996e2241e10b8b768fbf005c5be46e5845a2dda1ccc55f0732127c207419b8dca0df40c5819a8fab027c0c247cb8f962d4c2128df28f9710742108b64832f172416388de81bb03740cb47098fd61f2c09087de895f038438484ae827b04f453044af88d212ba177c3b108be0bbc31b45018f9e1f4c28087d4920b04c439947778b96241204bc0970eed24161f080e88d73142435c48ed8a1213c23a7c2db0c41106636a874e84bf02240468c4c80872e7c021425d91da) (q (ReplayFast.packedGroup 6 0x1c0c24a840716f62d8c01f84af07361cbc22c85f70d4e2e12011c5330ab100560a58b688017002c5ba8b77002a2db406f85d3094208b41118aa516de3bf434686ef01c6057200bcbf316d500562908b8301f2037c3048023002a2dcc3428ed100ca2dc41528016802b1b945528eff085a109c5bd801516f901960008e8b079e3c7c2ad830b02922da41888b79054e0e242fa85990515008e3728aa501f2182404682a10f0a1b14037801116d22df42908b8309ee3bfc37d839f16fe06642d7855b08f2067a00bc06d0ad2102410785f516e62dbc2cc8236802b0e8c0a8400d8002052a004c16716d50016552800502ba02ec060806d19922dc2002c007000a0a6c7964007805a023c5bf849b16fa159c21c8414800b2db45528b75000a03440038b710ce201c45bc837d154a02ec061891916de15a40578e051275001e38a815c800b0a941538b710e2a2de2000ca79006201945be800516d6046c08e8001093e126c5c28b7f0af639f2000c00516d600545b4821501fe008c0148007001200045c2811901a200345c08b331e6e2db404c8b74801b00240008b85023212dc003801516d2085407f800d16da062455b400d80ca2df449c8001170a1b94552801516d208540318007001212dc08c80670df900060048023000a2dac00b8b751e6e2e040328b7d00022dc42af84b7000e00545b48215001a06245b686e50625005e0328b7d00022dc42af8009096e001c00a8b69042a008c014800d03122db4372839d154a24ac5c04009800e00045b8806516fa00545b4821500d2005c5c2855f00122de414c829f16ea2dcc07383cf17021b6c3808bf70732048a034c00700022dc40328b7d002a2da407f80b701c2037c5c08b7500d20a6c14a8147170a2dcc35b855f12e1005e003800116e200545b4821501fe0a9c1508b7916e606441888f24800f01945be801516d213dc5c1801700ca2df400a8b6909ee2e0c08b80b50232001c5c240b5802a2da4082830b016a2de40328b7d00c608547588ecb028200045b8800516d600545b48063042a00bc3c68e7716e606b41aa887d14e62dbc134825906f639cc5ba414187fe3bfc1444105816a2de40a08318816b01945be801516d200045b88063042a0c440a08b8502323ac47658ecf02860ffc08280b5124a2dba0a1c21500023a6c5b8414180022dc40328b7d042a157c74d800780ca2df40008b710abe174c0188085010e11245b98b7f1cfa16c42b1400180020a745b98085042a0a5c5ba80df002a2da403182a316f2064438686c3000e2db41be81910339001e00a8b6900ca2df400384f70a3a2e0a003c001052e2dd406f801516d20a8c5bc8191053a2dcc042821501fe2ada000c00516d6047408d801516d2085407f802f14f212dc0008007170a0a4408c820906163b24033c19102b9001e0338219154a01941408b7c800307ec0328b7d002a2da427b8b8300ce12dc10a80ff005e000400381178312045a000c06516fa1094018808700022dfc03a845f0d1e119c256400780c61a043528ef906161c0400382090ab61c4a033c4b700ca2df400a8b69004600a45c0839d16da03440c480f5154a019c27b894480cf01945be801516d2085407f8ab700ce021c210812396fe388c5bd4119806202140438b7316fe16bc73e400d87f200342074005823200145c2890716e200545b4818d010601945be821501fe008c014829b096e034407d8b81092e1a04188815c823300545b4890716e20464188812282332dd408c812396f2001418c41198232037c4838b71002a2da40c6808300ca2df4031821502463b7477d86f709ee2e0c28e836706fa2db2091c06516fa00545b480230052125c0688b8101ea2ccc552871516d9046606f8005170a241c5b8801516d201945be8031054e0a845bc8b730622048c24d8b7f0be239f2002c90716e200545b4818d00ca2df410a855f093e00140a18b7501be0504188811916f1050e002806516fa241c5b8855f002a2da414a829916e62de435a831109ee05045c1801781c2146c5c04005896e01945be849f120e2dc400a8b69031a020c03182151dba39ec0a18b750442005c55280051d21050e00a8b69120e2dc45bb806516fa127c0c682150106018c76e8e7b0abe086c5858b6e828301945be849f002a2da40c682150106241c5b8855f1d35048e0328b7d002a2da4041818d01fe085476484f71706018c1a38363022f14745b64065857201942b68b7080cb1b9455282b90ab60194185801516d200c4188811716f22ddc05b8189031a2db45b5838914e62dcc1e78e8b0d0a0c7a08bc031005200545b4806506222de410a82b90ab6045c3728aa502320c2c5bb812316ea0e1c38c8b8101c21e345b98a7316d6020c186869a82471b9455281170572156c10a803101be38c420d80790d35046614c829f16ea2dcc06f878c822f045c4a08b80822f00c4242411596f22bec5b94069802a2da40118029024603ec5bc8f1d06222dc2032c0311c62106c0348e350d161b94552811716e201945ba80df1dfd01960328297041a045208bc6e5154a01a471a868b0d6e39ec20d8215022e04645ba80bb00c9046620d8215016b02d403a41178d7e02d600281f480d300545b4806916f2045c060818d16d6046c08e80b516e2046421c8b80823301945ba8215006229e47a8855b0282) (ReplayFast.packedGroup 6 0x172461f42ad8a720a9e2f7856280c3195403085ef1c6215f2151c58502090a7631a84f0852f27ec0e188ca83cf0a7c0f3426f86be04120b7c5d504de17ea0b6c373010105ae0b5816f02da30720b5c00102d62ec214ac4130d050a460498000851f0ec431b428d8cba185c28a80688517142427a42899c1a13ca143c4cd135d0a162818e648507091c7a2426d811a09b2140c9cd141e0f2450d426f88d21672134c36d06ad08ee40888170a06204a11cc225061108de1c782358c0e0e52110c36f0662041210dc63509a613544b3857484330ddc33c421581fe15f2108c2b50c620362106c15303e5082e2f78396840700643b941fb811209da0eec0690cbd07460e881dd006907e6265847a83eb21743ee8121101907ce1b0870683cf18bc31486350381052629c8148836f23f41c640258a8a0092010c545004106ce2e78c3e835f0cdc3e3417b8b7a1b3a056c17b0159067e2de85e482ef0dd430840638ca2133a02fc06300bd051616f817681af006c06b409b828a026a0cec3550196059c28b810f0fa9019603287cb084e108c20f8b5080cb01940ce842d08522d620cecde9085e2d32032c0651bd506666538dc88323173c34c418f855a17742fe418b866e04120c4c2cb02fb06841ca415d8c76327a0abc5cf020501960328dfa82a30fa41f78057091d05262f783970b76170c18b41478cae115a0a2c1450a0a08e20a2c8390a0620ea0a1c05b11dd050612681c482470a8c104411d860218bc333411b8a4e1daa035c36f00d5008e2df8022823323a42ca88c6822f11141f44115825e13b454b410587220e3c2d0867281ff02e471840f7803a00bc09b40eb85460de2073c0cb0351038e09681270201038607580b081bf0604029817e81bb016402a818281870cfc09f40c18a6a07a401e40bd80a61b4205dc10f02c102b60758053015902de19a8e60816b16e44c7827c815f188c70a40998066093c12a82a10191021e25a8667023e13fc2724085825a1aea040c5e70ce501e62f480d080eb0f8c279406f83b600da036c5cf04fd01ae16e87590662082c1c740698c8a217a033c031003e04d2032c7cb08562d6a030c5390a66165a01fc5c90b9e131201ec5cd0ab1005e2e986e8802b140c36340138b86091c2dc400f83ce04cc183400d8a2e12d40878a448017173c0db4009821e1caa003c5cf092500162e08396800324245bb8001050a08a45ba4001800e00044a180010dca002c00380fd000a2dfc0048074800b00345b486e5093a0012005c001018200345b4800701a6032c3728aa501f608345c08b8500162dc43388cc916f1002e0048b7d0dca2a9424c8b850af20192004c00d16d2001c3728497093e2e045998005800a2e12000c909001200345b4800701a6032c3728aa50002004c5b781ad002a1a143458ed11d161b240fa830b16ee002c5ba823516e6003c1bd838916da062406e8e9302d2020c00b400f8dca2a940098b6f035a001c06980cb001200543428e8b03ea0c2c768800b16ea08d45b98f33001a2da40078a7303e606345b5401580262dbc3728aa5007a001c0698ea68027088c5bb400f801a2da400380d30dca2a940428083017a2dcc5b580811d05002e004800d16d2001c06986e5154a03dc5b681891d062ddc1858387001602140418930801700345b4800701ee2db40c480fb1702034c3728aa500c21c347488685007e3bfc6fb8b7b084a0ee2004c00d16f2001c06986e5154a241c0348b70800f019c5be800f120e2dc4003800d16d206445bc818d16d6022c0378d5f170a00245c085f915f62dcc14280df00161a3437782b716ee088c5b7400b80122e040338b7d0dca2a9400780df05923bfc5bd841b0bc1001e0048b81000e019c5be800f120e2dc414286e5154a037c0058b7b007e10ac3908079010e004a005c00700ce2df4007890716e20a143728aa501be01841d1800b1d62021c5bf80150ab601e420d8e74802b019c2038b7c8017019c5be8e310dca2a94007841b00d9002600580af00ce2df405a809916fe2e140338b7d00de02bc00a806b15f62dcc2cd890716e206cc003800f050a00041e786d30db63adc38286f90476177c1a285f7098a119c22d81570011005604c8b7f010e019c5be800700de003c4838b71050a037c05b878d002a045205bc06716fa02bc05ac55b082d0056003800f120e2dc414280df0002005474d406b96f2062c03540af80ce10e45be409980ce01d603a8b7c800f02640038b808133003c4838b71050a037c3728aa5001a01a45bc806716fa01bc24c8495170a2dfc0478d5e800f019c5be8007170a12745bf8075887239d2003c00f120e2dc414280df0dca2a94006806916f2019c5be806f000e357a035c51f16d9019e0338b8100d6002c5c2406b8dca2a94007890716e2019c5c0828501be09bc213894480cf003c4838b71050a1b9455280df1256109424b8b8502fa156c03a8b73011a0a84068806b16d2019c04c80870e3a112c5bf409980c21c343428efe80eb241c5b886e5154a003c4958b8502ba241c5b881b3010a125c3728aa5001e0a1406f8061000201d47588ecf03ea0056188801480eb00040c8801480e31b2c346406584222dd47a883a316f600fc1d58b7f0d462e0c21780e100ea12bc2fc8b85054a0192036c0df1a0101a65b4819112450196347870b0d0a))) (q (ReplayFast.packedGroup 6 0x244c1db81b311920abc1198e0904ca10042508091171d028e05188468193173c054827c8147028c06441598d3217f2064c1590cc5028e06480a30cbd03260ad8003002a022c26580c902a205f42e781870ba625ac1af81750a25064613283cd199505d633181750b360d2c30c865e830f294445488cf1882071c01b417d82a2198c28181bc82a3033c45a40c98e8a119c4ac877502fa2e5c4ab83cd0caa03242e985d70bb2033c47b8c3f0b9e19cc459835f055e08cc132838319962eba067ca6d09f5032652885fd032222ca045c9ff0116198a00ac01513ee01a4067865c802b132c001801502b617040c382210192067c50140c9899608d400880c90b822e1c4b583771692144c2278151091508d62f784d113cd08862e0815b099639b411087110c9227b2110c2d9187e24720decc3f1221061e26585c1030e06f411089a70c8e056432e42219c0e08c43a288a3140506f64ab819f869e082a0c3c4cb0a4e05f416d8f4a82fb2574321865d0a0625420adc989072a198a0a4c3e30cb900564f7801513f217041058061889e056a00ac9ff0c86022c32e4003802a16440014015844201844f7801513ad01860a4806102fa27744f084550a26185c32f417d87961b34503817515550186030800302fa278473689db033e17ac1c5844f06be08c4289861f069505f6001858302920f2c55587af0731052600189d90996052470f89fa829327fc265828513f20d3c0cf408b93fe140c4f24061930226244bf897b07960e54555400380c2000c4e48979138a161c045406380220a8c15e817c8007000c031818713ae06f40a4418780c6061c11a42678b0e276a0c3c6cd030d08d6031800300c227743c187af0b0e2802031c00300c62762030c0610443274c4e284090c8a271a109c0110cae0882030c00300c2275c4ee818788aa380c4ea4149972e27ca030c00300c60f2c5cb8061140d018e4fd89ef0996387a001c003029208d403189c5030e2724045c4cb05dd018e0a48003030e08d41098267133227644ed864f029e022c1a080110dfe071c031826f0699099e10989d9000605240c389db13be275c11a814f0eca23140f983f914a2253c30f85d3062e25aa109c0030292061c1fb83cb04260fdc1e5814907f6099c22443fb87ee0f2c11a80030292061c0a783fb0f5e26821fdc3cb0f5e2aac27f81f31736255a1fbc003029e2ebc4f7431786be0d3211ac0030292061c11a8978830f193c31c853902162b8c31b4149800605242cb401593ee00544f141498bde14e432a810b02ce2b8c018863708be19a42d9406385aa0b64180890e80c32e443b54003830e189c31686310c6a01841d880030bde082c0a483170172018a001c18700c2131c00189c505de25e2001c061030e0ec431380030eca0fda1fcc7af0bfe11a428943f78d82397472783b3805e2ca211ac981046a25ea030c1870c6a18c43168627076617bc1d881490afa02e403043e38a0625f21d9c40707c6061c26383fb07961ebc26e83999406140c4f342ef9396273429386ff038e047448682d90c4219244e3411d867e0c24578811c84cf13fc55542138f5e27c20c3c267089e084c2c381871392056c4e2418788be0ecc3278639011e061c3b288c50cd6168c72e835f073226640df82ef067a10ea1cccb1d13bd061e0c383f713dd061e1cc818707961d94222418788be0ecc327863913fa1d944658187133e19ac2d18439037e0bba1ccc981046b046c4c1421384ce38fc04785970a7217bc2b18217040a084c00886550ce608d407542678732103c2158765000627244e889c5118627342658267132e112427f89cb138a137c08f86ff038e07241a083091219099e4e58a510dfe174c0e381c90b7611644864003881e1d941fc840f0b3220fc225897b13be231413389990022276c3cb864f0dfe071c0e48341121e0c0411082d505c204144a7835f0246192c1a680030a221c42133c40f13b60abc2ff87af08de099c52881c70392174c48785bb08b30cfc319830088970f2c22244498c9e397a222c4450f5e23346568916888b2aac27f82d0887300443ce864f04420cf44aa8e27020a0b6c27f835f087110ee00882a3059608da21cc4cb09be047c1a6830902a6078456b8890830f27e42ff84ab094a132c3cd879914a2063c2e98e5d06be18145d78c05030e3a12215c3990b2e103e29c85ef0b75101e4e98e6d13990e661cc84070c721b0472e44098cba140c4e344078732165c13ac65504e90fee4ec89ff13f20a1614289e487f327bc4eb83f793e206f43d743e393c20f4e73689da87330a7c1cc86690b8638943b843998a5a19ac31283990b650f3e4f0865313fd0ee63fe81c9107d0eae31b8155802205521d4c8b113c10e8e2f7843a873f00443c9439d86ea0e6e2f88672802f08c400b43998bde165a1cac97d0a0625ea1c8c3d309dd0e361aa8162870f004409683f686fb0fec0a543178a72170c2dd83170d590d9e29584f886c707a413f43478b8230fa1a2c313060d0c660988318866f0a74183426985be09a2198c13109e50c7e11186ba863315d4189c63509e50c2e0ed857480230044189831f0f3e0c2c18c431f862616542c4830b0f890c662c385890f490c4e736874b0b2a1cda188c0a900d90c362e6852c8617293c39f42c9826213cc31a830285732cbc3448b36856f) (q (ReplayFast.packedGroup 6 0xf3a023c36d158206941c982c10a1e0652006c09b036a010400180af000601040da8047001a0db428781390f9e0274540866b0b822a6c71286731c1e05841768a94815f0db456080af1c2a0b0c31483931532069c0684195832a05ca0dac00300820034023850f02721f3c1f4809d1872198c1e7404786da2b040d28c8b057e143c0ca8522801b000c020836d036a09a416f833b0f822a8c09f82bf001901060208591008e01044f0858307a50046008828884db0044136421b8022086a0e8c01103a108de008823685df004430141058022041208ac0110229030600880c08203004408040e38022038a03cc01100f10b6e008893e859f004429a42bd80223caa151c011159d0a5e0088584851b0044303428580221a5a0afc01102bd09f600883a484df0044167426b80220fd2133c01106d5097e0088b48846b00441c24227802209aa110c0111571087e008830e8427004457d41f980222e320e1c011078106fe008860e833f0044202419580223cb2068c01101a106460088e10806b004401a417d80223832023c0410b22011a0bdc21f0c25021e1e386e10041011e42384d11075010641c8829108a011c0be8639107e01040438e150ffa1f9c0e486ff0b0e2102043c83f010e20dc1e5817b0c361324588854a82f713742718501013b04843fe40878006021c41b83cb172e210a043c83702360272020c17d008e18e4001808708ce385416f87cf0fce20ec15785ff024a13242508193032a148c020860a810f20dc0be8003107e193c1e58086813b0e8c4204047908a05f40018639107e056c3278191008e1d941ce82f3106e0f2c0cf87af09fe05cc25085870bfe2332023c63902b605ec264804706e629d45388e5d029e08c42e98515165a27ca023c83709921b1c407809d0c9a011c3fe419f8d8e20ea0c8c83f000618e40ad864f0316021e19f808683170f2c41b417d82fa06f44f6417d89a2211a020c11f0082287c183417b938e1b344f4417380220c720adce151c4200920a4ce750af9020631f86e0802b195c0c540038006164400a406b8c5e18cc17080811c9e05ea001c003002a171c03589d913c205244628227187e243a0a4c003002a01ac4bd808b111a026c4eb8153051a2782045ce150c460b1c188827b0372022c12b8779053e19ca045c011058e097c13d85c70bce09043ae861280d7052400a800300d60544045815b0136132c25c85c709ba0edc2b741518c7e10fa05bc539092101ae001801502920adc035809b016e27dc034865c816f02dc0fc8436816f132c602888480d712e42e380a900160b1c60d83ac802b000c00a8639016e01ac4bd89d902a200443cb864f067a084c082894f06be0b6c08e88c503861d7c4ee406b80d621120adc9130e92232208cc5c1111d01ae0018015016e056c0b9806b107e04640be87e70ffa1f3c1dc812105ed05f634f875f06de09bc4ac88b30e3e23da08cc015068202da035c003002a02dc0ad81730c9e01ac393817d023223240c8834713e5064629482330b3e17542c389f08233004419e864f00d61c9c082835f1c4e13fc26581910232222416d84df033e047c2e0834b06060c241188633038e16d437f85ef1125067e16d8c05110608d444a41918c9e01ac3938011067a193c082826f101d05f6008833d0c9e0414035895505b60d7c3af829682e726043af898511761ea42c3898282b7000c08e80148233132c60240b7802a18e400180b713be276408c8151921e385446281c90dfe099a08cc0030366231452b8998816f0054001815b016e047408c89ef13ea267448988c90392294438f85d313e617040a84119823227f44688b35123504662658173023222fc59a89008233295c265865b11520b642c388cd0e22192408c4173933e232c48a851314a20b6422785d31cba0d7c14b817d0945047631c8e14816f047405b89ef13ea2674464817312a60d8458e417385ba0cd461f83010b82071c62089f2816f05cc05b89a511a206444ad87c9068e28120c8c7f509fe0cd426584df023e39820bec2310b8216da05bc0b705b6132c61f85c102fa22fc11a89a282fb0b6c2658361163a233c29486210c9a231a05bc4cb016e18e42658467129205f43ba8a51055e144c61f85d3093a170472e895906be08cc5cb85d90c0a06445d7417393fa267c52b88ca823b0bc412c819f099604720adc639130225fc4c3897302e623fc70a88bb0b0e07240ad41738996047452b88ba823b076c08e40b78fea2bc405b4015802a05cc4ec89e1037e243c1108ada84cb0b0c1884221835e089c46241bf93c21e5c1098ada831700441b7818a82e70054001808b029206f44fb8265123a05cc46981c904fa06fc110427d8caa1bfc5014221844219ca0dfc1bf12ba072413783a905ed09be008837106be0694383814f077d06fe0df822183921c7c37f8a070bde280a0b9c1af12ba004448e87a713ee088444b83a902a609bc0b982bd081509be1af8c4884cb282426587a70c7e084c4ae82db1c2a234c11a8347140d08d62948bc1038618842e98780844302a40ba41bd8136198a0cfc8c90366244a0c3c65700d505f670a88b2829326240a4864512f905d60d2820682b71bfc4c14015802a028a0a8ce010a9208c429285b48147278432f864513a90056001801502b6028c4f789f513ee26744f98151172e) (ReplayFast.packedGroup 6 0x132c1f0820f10590f8632b8e5708ad00a61ca80b70992195c16e84cb03a607841f0802908af083c22b43e185ba18fc25e803107c1132619484c8899700dc1ca44c98cc6196c73683c0898319143218a48897b195c0aa8637105a07f40be439d8dd619ca14fc38f0b2d03ae32a85ef0a722b9c1bc80eb053e15f4577840e816f0ccc1ca40058b8219542f780b700090bfe32d839d0cc502de45b80b683ff1b54096812702aa0bfc16f863f0caa17bc0ff80b9042e158a25bc53f0caa17bc05c820f0ac5102e05d87bc87571dec099840b075507b629e81ec895f2904471898b12ca1f244da41ff8daa0e1c29c81fe895b11bc42e41ff83fe0502255ca65163a26fa252c09900ae02ba1fac3f51575062e41c818b107d128e099838e8287142c0a1433b867621d2198c3e706610c4e1898304893f287453288f10eb626fa24cc65d10a5125e4c8823311e112560848a1c89231bfc435434d8a420d3204cc2e30132059c56b448581362174555887088f71ebc5cb8a6684f3160c0ed82788877078c01142798b2609e2169c29b05a5106620c843b147107ce3c584e282a707cc51b8153113d11e63aa8a4088db1bfc5d08a6688770f0c1e48a1c88330f141e48a1087db12cc2e08492871f05f418c433b87da218215ec41708d909fe4408bb31069075e0eb8c4110b503ce31f843b142a03cc065827e81330b7c1358099071d061e0c382bc85db21fc438882710f2214c63887f8857b0cec20c82ed057911be3c584de857b0a5c15e446d88c20ed21c7c633080609aa15ec2bd071d100e22e840288d71bfc43c445b94462994534811b1485116652186c714c9112e43f8879088b214c366885c88772f4403f804d061109fe13b827f0b86070221cc3c5079223521fac3f517f110de5548427008510c62168aa8885700c41f743f787ee23d2212cb371b6610946d5440b8c6a134c178830687eb10bc2128bf087c309ac1fa41cd8f6e0f82038c0710399102602d832e880f2c3c69c84251a6110162028b1908462c52202c427085e356a200cb1b1aba10946b143fb8792391a1fcc031003e04da1fbc8e3173223c2146c41700c906660cc828d19222d021fac2f106050f8e433887b10a60ffc25483c308610f861f08dc2873316340014389913e262c51b84e118090a36652841d1675069e1cc85230712069a082c65507320414146852287c32d0c2108dca8287016c0a18031026d075e1e484dd0c36151a055c7410a0a1ce2008c8e70eee0f842e5854d1542015400881d7015603bc73e8e4a859b0b3437383e287e3141443043ed90ee0d9c43943e3897231121efcb1d0efe29421e9ce6f015612ec29142a5854a19ca1c1c3830cbd0a1e17081e78c5e1de40f3867283d31e3c143403d8ea607a401e86bd0a9a0f9c135435d81760d721e8c6e31cd60f64259810309a6148c2a181aa872b1d145278812866b38cc19381c717510cc61eb826a825304bc09482ce858f0cd409b4279858e1724060426791b20ffc46e421b84360cc20ecc1e303b1030613c827f1c0a1d8201ec77b018200f4319800e81c30db407041d984ce24140ec4351920a0e520f3c35103cd04562698bde812b13a408a4039807202521e6c5c311c10f0618e887a81831d4c06042a395820a8a1b3c64906cd0116064804504e1099e4828266801b18b4006419b9bb636940cd8cf2838b07fc0e243bf9be636942fc8df487770e9c1dcc05b07e10eb60df817e87530f241e288488637195418d43298b020ca21d2c637074e13ac330431986321eaa1cec74504750c6e080831a865319541ce82dd06660436102810d06510e762c480030cc614143a2881283f30dd40fc4287850e26b218cc3df07a20bc40be88ec83db07fc1ce41d982620c6427981ed03b10e862e88c3e834f069c33c80d0873b090c0e2439989820a5c33c8190872f14ac3a743838c860e0a1cac13105920c0c1ef83d104d50e161ca81e103a60e121cac301061204b41354385870e09ac18143838c8a191c4b441d983b205f21b8c3d705c20bc21b7c5cb187d0dae09c800086c7396c1dd8560869f19143218934869b1b640c0407b88be01ea1a5c64314250cbe08881368403195c197820104d10d261bb85ed12d5075626a81d483cb078c01b41d583ca075401a433d8b9a0d8a19ace5702210cae3eb884d01261fc218ec8590a06218a086c10d06550c6e0be8636862f054c709430f86ee0342086c2dd0636052c086830285e304cc17842f78f1213c2179c3490741086610c82ee85e304ac01a42ef832205ca176c1a71cd10b460878136859b12e4291421b920a086a160c131120a086c278414982920e5a0cfc19f02e50a262858448850b142c713426d876e047c54742698bea19ca001c003044e20fc134883d1c4e161c19c880f0ffa20ec297884084d3000c1688227908e197c322883a8083054c62c40038006142c020421585760b1406841b584da19ca0c1c4f109aa02ba07ec0fd052d0426084818308d611a45eb41839b7e11bc5ed410997ba37342368dc081c30dbc47c8296815f059c0c140a386e2089a04ec1310969011e22083ec80830424423400d8c6218d410a4003800601041b68ac1001a0d04177400d8146026c287800300820034023836d15820b3439d8393034e0a1433986230c8210fc1e383e901c21f9c11187670cba)))) (q (q (ReplayFast.packedGroup 6 0x554014818702e60c0431782e102ce021402581810326147471384cb09be116a025c04b04e608ba0b9c039009a00a40e381730b2a03520b9c3e90006165c7138417044a059c1a6819881330c0c18481e1013105560268039062a04c41648351120a07640ed830306ca1292026c04d007212d471981d303c20b7c09f840b02e605541ae863f0c9e0cbc2d3866a82ab0b7c36a863f025605f40aa864f0c6d05ce31f804d007238cc0e982df027e12d420586e102e607840f18029030e0b4426583591102065e1af8bb282e705cc01c804d1c66074c0f086d5071d05ce01c804d1c66078c16f813f03a612d4205863f0dc2165a0a0c419079d04f64c8836112dd031624b8a62815b280c4698add140d01ae2c68afc809b04f432780391c4e02b42ca8003018a0fa403584170c7e146c0a082c7009a06620a0c13d00721654713851b015a000c06283e9082e08e40cc413d805203140568172818b02b4035803900520a1406282b705d904de1078328818b00e414280ad0052031409f863505c21d3418c8596818b01ac1d080ad8b1601ac05680390d66047c014858d007a04f42c7809a815b16340358039005202b409581330e9a0b3c2c784a70c6a0dc415e826a815b078c2c6803900520c14189874d066101ae05680c500720b8c0358137009a0fe427c863f0c6618bc204802902e6165471384170419031601c806b018a078c0cb85951c4e105c11280db87d20832062c039061101ae01c828500d501ee0628e5c80d718fc10e807b005202b43a682e1028201ac27b407b805202b4170862f0c6a00e40c3873500d6093c03d8309038e23b400184f301b6127a03dc39b00f508361218002815b083405683f909f20ee401c802902e6165471384170006094c11282438a3606620b9c17310f102b601c82850486083412981d300521d3425180ad0005094e01c8300848700e4253420d80720c0a104c6ff10f5065e0f181c7005203520b9c85310f6046c42e417181ee102a06ac46b10f500060b880d5000104f62378a371482284456f8a3e824725344e0897703d2270c3258396815b214c43d836910f1021610481230549010644589ab137225dc4de8041138500f65358a2314aa229c52f8041132900e6056803d010a0cfc01c82fd0616047c01480bc815b00e431f8c9e810b0cfc0148085007a047c05680bd90a6219c42e83f310f102b6014833f010a00e401e822d0452163c19e850f017a065c423408580720adc0b9803d007208a428480ad010a1d0a056c0ad017a148a042c187066605cc2c78029010a0cfc01e8133007208c4046838f048608f4440813d0f5618b40fb413d876e04f44df89c3168e270209ec47b027905ce01c833f012718fc64f8596807305cc2c58593000600f4042822d042e08a4111833f0052024c1f484190a1e026c6ab8b531a5636941068169025a00e45f586d90519083620c87950ece0fda049c1730b16164c01e8029010a0cfc09880030ff2214c43f88790fba024c1e2847508aa21c20cbc3f90cfa10540324173810a18fc57c818700520cfc2c788810ff220d4429875b108d00f604282230d7600f40b98197050e0c1a0b9c03d0b16088c35d8085067e00a4176416f9c36094c339413d94b222944c8820d12dd00f60c3802906660cfc04282230d7605cc183862f05c600f4178816702ba05fc0c9813d110208ec01583c1066e214c29383810f5e0d840b78992827b0d1419b813d135626e436389b4868b288c22c8a54827b0cdc23c838106be19cc2e985fb1cf22e5c2328469027a192424c43379472287452c8a630f16387a01ec223060e18d419f803d066e165a178c22302e60c1c17082d50c6a1aec042822906660cfc014818703ce09dc46f85cd0b2e23b4373888110f20bc4222847885e308ec1e0861d0c96128438885fb09c21e2c2ea8a328323209c3fc8817106a1f2443f417384461aec0428333067e00a40c3819109ca163c0b941f786f209a20c8c63f0cd617442a88344810b02142e18c3e82e7026c440884707c621720a0c43b0b1e0f8433e4085842e088c31f84cf0daa0b7c35d82f1010a15d4093815502820e1c0b981f70e1e06442f38be483230cfc16f82230aea00a40c3845b09960f7c46b88f30322238a0b9c63f0dc20cfc11184cf0d760b7c17886d5042e0214093815502820e1c1e1863f02e6165a0c8c11b11e105ce316866b02e619bc1ab4173849616a40c88173088610f41da42f18446133c35d82df067e00a40c3863f06ba093417883ab07f213e4370850108b50eae35d82df0daa18fc1d542f18446133c35d82df067e00a40c3862b05e20fe427c850108b6179c2de845f0b6514062658bb306be02ec1ac44f98876163c33042f1899e0b7c11186bb06ba093436a863f05e20e6c370833f09ef128c2cb439b87ae10ea127c24f1c9e0e6a04cc7330131139644084cb09c712f45d9439d8b4a0e7219bc69d066d132e26589be89bf0e0409288bd06c222e2267c081030e00a4199833f09931fe42648834899727044d5811b136907de31f843b0b1e07da264c881163a12f64138361102d115e2f785390caa170c2c48217029111461bc8672805300a42c0802903ca0e0a1f0c3d705e10f0e31f85bf0cd501ce1d380728653195c0a38e5708a102de1e183c9113500a619480b7072a0b7432b84c90052) (q (ReplayFast.packedGroup 6 0x2f6318812909e502ee27882f70d5102be00d812f015d02e60d287c2816b07f455340858a660214153409f848e02d204ec581070502662df8552812728f451583ff13bd021e1308bf0810b159c71f83228107027c33b40818cae0df40688377040101ce1d8840e80df21c422a885280d714e40a4404b943a296422a8a6280830dd412582a8807b383c3de403981ba2b5a01bc5f101a100ae28483d08053069c082400f87fe2fb2004c0fd072500160048005001e0ccc0f8400f8012161c31f80050012195416f800f0daa00ac0718637024e04c4014818700e6135c387803703b609c42c0825902d2195410a8a9901a206fc069809f030209dc539804105de026c0a0819a806f18fc00282df0012195438780330daa160c3358a990072078c25b80368073001416f80090caa2a6431f866b0daa160c719858103fe00de3de85d102f2097c246402b800a0b7c007835d005603dc004863f0caa0fe471586370a72102c11f813f03b614c478a86d50ab600a40d983bb042a02ec06880d30b1239f4287809b01fe05046f58d2b18f233046f88da5093606340418ae9042e355a015c63f0012001436a82df001e04cc095831b0066074c0f6835d049a092447284e909d616042c1866b1cfa174412f83d30919003e02580058012161c00780090cb20b74002810c801f003c00481b30052061c2c184c8801f061c00480050052003c0ed813f0e6a160416a811f006e00ac18a887910fe14a442e878b08de07cc310823b0796193450b402b8012001400781870e6a047c014802b007201bc4c540398b0207cc2c48140806f17bc4568ae704820de2015c029000a003c09f80090b021cd4170863f0cd621e43a685c30946000c42983c5172e21fa007c187006e0022002c0050666003c0a880090b0200a40c3863f0cd638842e78039095e00f4015806b05c61ccc0b38099015e0eb424484870cf217cc14c85890006026c1e483bf110101ae4788081095500f60b2802b830e00a400780050666054431f866b1c4200e42e784af023e11bc27f809b05d600ac44081250966064c29140398c7e19ac098821b0582122428e8184801f0014014803902ba003c01e82e305fa0264160844a807b00a4002803902ba076c1858093060d00e60c38009066600de2c1863f0cd603ac2c085d0800b0ccc01481870c7e001471081b3032100160c380090666160c01480370072115c2258333000a0b8417d8187005200242c180370072115c0f382fd0c6a23b42798003076e080c10a8277075e032c1bc8ae70ba600f444085fb172e12a4510403d943a292c5318f3114b1003e22b8008800b00242c182230052003c0048333036600140c38190801f061c0148009066600dc01c863f007a003c2c48879000621fc5cc838880831624287400f8c7e00241998187005200dc01c83070caa1dec007874d1102040418d86370d2600cc0e284eb047a0de457385d30b12000c718822d18a6019201ec6550b8614e4147820a807303ac02084e3007900de2c08009806e0cfc03584b51c66074c16f80c30daa00e431f8b130c9e0214720810f073e0b6c387825f00121232035c03900d600dc19f858d0b2a389c20b8003187e021c09681270a3a146c0b38e55030201fc2448198813314740b3817e80d700dc042806b0c9e0cfc71385950b1a00e431f851b010e050c16383f900a606aa043c085006e164419f8e270b1a01ac27f85950006021c0e381d70675021e36e803680d700dc19f8284809b097c2474037807218fc21f803680970c7c25a4037807218fc70a8037009a012c01480850072061c01289bf14c229944788a630a560abc2ea837f15ca167a026c0390c7e38540268085006e0b7c0b8804b009a061c0148085006e1aec0e3806b0d7622040cb82df1c82053c1938231010e2ebc438404d809601340f080370daa074c14f404d806e00e4025804d0d75021e51f8a410a5628fc5218ac7148102161a38038806f00e40a88036810304f44df4037807218fc70a803680df25940a989b480d714644df4037805200dc0e381e301a900de01b8029030e1322026c1330b2e0f6428483d107a60fb2025c36f007301ac0268039009638cc0f182df0daa0e1404e863f0b2a089432780b901b6389a035c0290072012c16f813f1c66078c026809d0c7e01ac0a2866b10f2174404384ff097e026a035c04d00960b7c01c813f1c6612d401481e3023e02740c38081099612b41758881055e2d5c19a404b813200e40c3804b00de076c09f81470c6a18bc170806b0b2a03cc042822f057607da035c04d0072012c39a81db062a00a4035858f0127047c05e406b8072012c0a380928097026431f806b009502b6063807e8097026401c863f00960b740f28137006d012e31f804d0cd6026401c80290096078c0f085d1015a04c426181c70b260fa404d81410a1e35fc23680c4815b0c0c56b82e302cd012e01c804d0c7e0c241808315025a049c31782e1010a059c025851d0a3e02b42e2859307d2000c71b828c815b061c01480990072013418a83010c5e18fc184812d024e059c170808500961474091851f0cd617442c785d11c6e105c2a88065015a2202025c66b009606020a3c06f04f10266026863f007219ac2e18099024e055416e8147041e00da0aac04d007218fc33585c30132049c09685bf0dc2) (ReplayFast.packedGroup 6 0x26c00284ff005e071c044865f0afe0d3a02cc05900d5009e013800501fa2022013c09b09fe00145cb83b709ea047c27d802681fb03f404dc65b0136197c32185890781043614d810c829b07e41ab4141800a24a2083c325057102e609a80b90b22209205cc14d01c602e440d8135103a13640aa40b9829a038c40f81350a16207400284cd00be050440c80b91042041c08840b98a1602e20a0c81f1c3e12a428988230bf6113c2e983231042041c0a085c30fc505562c6882082a7170c0a0414d8b2a04d20a2c71f00bd04d64138a4f1039044608e87ed01c604443f583c90f5e161c3f941118a16161c5cd87f30fc20b5c32485270d621fba071c399044d00be108802e819b302420d80e280b7016c033813502221eb205cc777017101ce06680728287171c1664141972a0f1429280d2815f193c05740179c02005c528412b83921d1a089c005068502d6002805f020a0be2038c00500bd014e22087ac807b13fc53e803d0c7a327c02c8053025e01ae72d86d902e901661b681a507260afc05a405386c613d201ec63d14fa00f41ee858d0b16327c1db806b0296214c4238477110100f627f8a7d09ea13bc03381130c6218d400e81eb00b2014c017802308c600f412a858d10fe052c037812b178d0126013804880bf017c402802782862034013814480bf050c2c6880c809316344024027828620340a08143101a16543fd802702a6201a013c143101a20043fe855b0a4e192401383ff082e1ffc142850b10062e6c266822d00e205342a487af0e2210a4216851300920ef40d886010bf62b8424e8515031e0acc02f41538286161c40641418282200401382890ffd050e32d814280df01bc43f4151886e025a0a5c8530eda1f720a4c1f506d5012e50a804a80f3077c03c41478976399a0a2c5911015009e01383fa82872004527880c828316543fe413f8066007c0f7413d8b1e211a09dc587082d04462a78110826f0a542464113827204d408984ee8267193c228407b85a601ea079c2130369039626a81d081bb10340798472808b14a402240d78d2219fc3da40ad89da155a038c2230452085c11686651a6236ac5ad8d5d0f460abc03840a7880a100204fc2e50a760052047c3e500462b4a046c1c70113382c32f40798b9a14cc04f802280ab101c3df842f08462c22027c0190159012e0c28181021e04ea01cc089011e123a010c5930042171c25c80a7026d00862c5813300b201540c2813300b200e404681a300420a8403c8432807306e443e8038804304cc027805d003e00842de8583044605ec20a8521039a000a010c13300aa0164027805d0b2206e407284c3153e0ac406e814f01ae13fc2908021009613cc31688550279012e27f8663009629641fe8a38827b0e54111849481af13d411180d701362b2a09bc58b026706e400281ee808b2e5c62083b7038e0112098c5d502b104b62e583da82571fe41198826825312342098446824f0ecc0dd4123965636142108d7e8037006c21541198e1e117a086c2991cb9042e32781f6820b22bc3fc40d781ae052a080cc311856107461640438002010c20e816b192a05ac5d18c10816302c43fc40f3876e071c01140b190a604e40fa80b105221f72035c555005d00360358669001902e605c821103aa0ad2062c27d091d025622785b8801b081432b806b055a17bc2c485c31cea003404a40af85ca02bc06240eb81e628ea074c54505020f2c07540af85ca0dcc21a40a5814a02ba070c019005a0fbc07440db811a07ea053c0a70901033e05485c1096215740d082c304f60904068409d819e027405180cf034a036c76d80e1191602840ba409d8cc6033c27f809d01470b0c0d284531db6322c051409d834a396c06d8c8b013a05d206fc0df02bd03fe16a81c7017d037e12682a2819f001406f80fd01be033c3a2872d1021033e3a287cc818700bc0618a4f10c100de01b830f12d5030e00280c280d7195c2f782050b1201aa061c0c3019e03f45278920819f001406180ce81ef195c0b640cf916a033c07b84fb0242197c3228a0a81ef247c2688920819f221c0678898817f10d43a880be8187001407b88b5078a03f432d80c3044d03f645a84fb04da198a061c589018503de45a865b078a089c32f8589069d03ce2e180d281d70f144ed40e38752062a06fc8fb0cbd036e16582bf036e034206ac4f105ee13bc1b2813480d3151403440cd8a720462063c63d1c4102f629f84028173134c1c840b588a60652055c19d0719027607786d90172006c0b340958416103c334839c81030f3400d801f002618cc0b086aa8027117c0094069878a000a017c5810b1e01a404e809901aa036c33184ff015600bc04a81bf016900be32b863b018e0f9c1eb826f046a00bc29b83a50102059c0d1817e812b057432b863b018e05bc06680cb017a020423084170c6a0b9c174809501c502d60ae86570c76031c0b780e3017a105c23080b50c6a0b9c1748095812a13ca05ac6570c7618dc05a810b01be05f2071c4f509de04bc31a80b502f9036e04e80690692198c27f80ab033d035632d81bc81a71d5c23885d30d5d01a604c809d0c76162c06380690cbe19141a540698cbe185c322864300d222844c683171499031e32b82e506e60804179837c818b0dcc4b5872304d1030e32f86450c8624d4450872d144d))) (q (q (ReplayFast.packedGroup 6 0x1bc416186ff038e112420d80c10b9e28341f483c5095214846e0400f8b2a044a005c013000a0084008801500de005c3fc814b001607d409c80b10292032c05980ed08c200746148c2104a2096c613400b804a162c44080150022005c0a5801300de214c00586b9039e038a005c00b106a00940028011002600f443380150046005c0a5806f0f2a019c5fa850901c6160443d8415001d00960028013002200540118017029601bc429802110f2041423a8bb90f2a00d200bc013002201bc4388853001620d443f874d002e057443c85290206172444080250a1200a443d85d51901009654880e28047118c0198031003e134c10f4017802a1f740058835000a017c42e847d035e205a00ac0150b1622040088013002e21fa00ac00b106a00444298879004600940978015078a211c284802a802b004c0058835034a0044429806f002a06040488474802b053c009801110e2214c00a887e804b21e4008885310ba0f2c011811f03e5008e009887f10f2002c41a81a50022214c0bf814f0046217456a88708047002c41a85610122004442980350026214c03784748023008400588350026001402f801104ca1fe453e8879004a008a008c00b106a001402f8011006e06bc061403794fa02d4008c01310fe047c00281f5002221e4294863d1c2a04142a44035876e0f14145884680471d2405c4021838e001402f8097000a017c0e3800b106a0cb404f8816802b316443340138026026443c4013801620d4002805f0a8a004c00a8817004204d41b6860d020a0cb2010c015102e004c3ee80210bde1954339835f189221c2010c015102e21ec002805f00261f744b687f90b86001402f810308fa217200ac00b106a001402f879110f625b40d787f88027002c41a874d002a00142a28021020a0824009800b106a1d342f786550ce6062414b40218026002c41a874d004219540314021801620d42e1810310ba00143a6887b0236033c4294013800a002c41a874d00261fe42e1810310ba033c42983cb08ae0162009c817000a1c6c02f400b804600dc0108881002600d442984b901521a1c0054035802621fc01a88790a52008444080230f421dac42e4037806a21e401180211102001402f87dd006e214c36f87a110b900de010888110e2004c011837b028613fc01b8c230f62217201bc0050f4207d201ac02101f9008e0108881014a004c43f87f9000a0512010c01310fe001402f802110f200d401187f9020a0abc09585070fba009409a4035802621fc43888531e62219a011c023000a173c01a810303e900d601088790026011443f4023804221e4002805f002621fc2e7808d0e7a205c098887b0cb20814432402182ba008200bc06f002d00863fc801310fe160456e887a802f1da40564013806a21ec00b8853000a008c01081350e9a00dc43c85970dfe1ebc08d81c7020a0edc42e85090102004c2774037802e214c0118881004204d403c858f0ff21d6c0714035822a005c0118881000a017c2a288530b122cc407181530209008e2c1887b004204d400b8853004601e443c83690069008e2c587f9000a017c4b688788043008401140358b26211a010c00500be008400b8ed5020a170c0e38717102e08141568e3f0415008e002805f002e214c01088791c72047c43d87af06d2046c1db884705162172010c01710a614cc2df808b038e008c1db858b1102034c09e4017802e02e401087dd000a017c2ed80c710b9008600b80210e9a00d425e8073011e071c18882c5006d023e00b80b9011700140514073802e02e4002805f0176005c05c800500be14cc0398ed5038e008c09683b7090901ce299800500be317406c40358172001402f837b01ae09fa010c58b002e02e4002805f0bce008404580ba80430084002805f01720b644388c330fb900861af896b0979005e002837b006a005c440858b00e6091c010810501ee1b840898a8c80e7001401a801711021d8c43c81050716082200bc0350b8221c4002801710ba01cc04787f9015209ec06482ab0e4a1572047cb1d06be0d6c1ab814f0c6602541fe4073806a00143a68231048e1fe41578263163a071c082835f0046023c1ea80de802f01cc00b887880e7001402f8545017a1fe408282af0f0e1bfc5e7823100e621ea05ec035048e032405e81c7000a017c3a680e5179500d6002805f0e9a1f7406e885d01fe2204087887b024221e409586ff0ff2071c01a80be824303fc44080dd10ba005e299815d01b21fe40e38016821f043c08ac58110f1043e07f8881000a1f7402f812b07461fe207fc0dd10ba18f4002805f078e162c43c8105166103763ee800500be037443c87310ff231d407f847281bb001402f812101b903f62c5888081871cf440b40bb820a3b52056c58110f502962c5887880eb12240c08185021e02b201ac63505aa0bd408f811500ea0882009c63109aa134c05d8013014a00d205dc0330b861504122845f0b71028e76a805e8137383c05d40979daa02e2046c05f1c7202e2000c0010862025a044c0891bfa37d42108b66811302246f6842716a9022620f842d16b901ae114819880b31ebc43d402f89fe00ba015c0a300b1009e0028027013613fc01580e307e2017c017c08d005d00ae035809b0056009c27f80890186197c32281cb09821ecc10c4089800a071c044880480d7) (ReplayFast.packedGroup 6 0x563b384271a4a09845f34007845a389a000c001000e004e1118e26801f019422680e2800f0004112851b0a1a04ec000802f0002193c28580390a1a038c186801d07d2017400d85cf0189000600082c50002001c1148e26800f000428680e30a16001c00c802d009e38c400983eb001d004e2e7815d0045001e08680d08003193c009827701e6004c06d85950002005407a8027000e000406d80130b2a0054013858d0b2209dc29685c301e2032c327850b002e322c0028595009604e423080f509fe038c33285870006105c2fa82690156010c05b8109052637146c885f91139000e28580030041009e07a807d0a16009c2c68116804f032c2e7815d009a311422e83ee802b000428585950026163409d801500da0fa200ac0010b2a038c007c51b003900062ca80e30196004c13b864f1c4e164419c822d0b0e105c007806501f2000400a820701060d5413440019c4e08b419c800f0b2a038c2c38013082e019425d80f90b1a193c2c880cb04ee001400a82690bea0e34044800101aa13d4263811f0022009c002805f0e7a2052013c51308aa213c2ea8850800304e400087db0fae1f4c36687d08027004c28680270a16163428d80e3142a0fa4019c13b0039009600f8e310039004e06d864f004a032c0798013019200cc014802b9c4e16542c3822d01c6131414640299c4e0ce400740258386034407785228027112401280ef0026106c01f8028804b1b9c291400f889216442c38025006e00ec073810b002a009422480370076039c0e180050b22161c08581331c4e003c3f2851f044608b407182290b1a00a401a8e1d009200ac02c403b8892389c00780050c9e00dc2c6803b07d2011c0228057030500ee0148e270892088c1148311004a003c2c387e50c9e147c0d180f3076e12247138449000a088c116800f01c6015410b80a70452161c2c8858d009200ec01e825d039210bc4188e0910ed00de32780530a5a00940d181931c4e112410b82230452003c2c8858d01e6018c0208037106221dc09287f080c7047413b814d07d2150c14e40418406174402080d080a700942248e27001e00142c387e5035203e4111822d01c601542c8858d00a6009c024806310ee07243fb40638892389c00780050092163402d81c914ae20c202dc1110fe100ee23381ad01c610941fa8261022200ea029c0250892389c00780050b0e1f940d480f9044608b4071805501ce070c0c9858d00220fa406a809b0c6a1124713800f01c6001411485870b221634024805b00b20724029405b85060d641af805b070220aa02dc381105e3cc441940598fe21fcc1b487e8805709dc02a825d09ce0724217842706562fba012c523004a120c01440258892389c00780050b1a148c2c387e5045a193c2c884c5019603bc012802b0bea1d940c28005089216342c88587076e047c024803d0e52014e4188a5710ed00f63f887af0fe500ae3278e5d026606040c2835300561eb2012c3e901c60edc01e809b02a21f5c3d787d8801b00341ca4017804a005a023c025008d01160128052807b009402d4039804a049a01bc02502b500d60128e20806700941e34031804a11fa017c0251c5d00ae01283a6805300943354015804a0872008c1dd001600540ee80110015009e70a80258c72002c31e80248007161c42b80110b22143400184ff004e28ac0158a3c804f1434013811d000613fc42b8011005201a40748a0b0057133427e40298f5e283c2a38b970a4a03aa013c5910a1a000c42b8587082e009c014802b039200bc1f484391b7900be42b850d022100ae2c3800506f624b44558141055e149c6c98547045601ec07d83b700d500a62868587082e000c0028d17044a04fc3be8242804f024c52b8266804b003417f402381c212cc01c4021804226d40068024804300842c389b2804300940138021004a008c013c00d1369008e00289030046156c0128027015e00ba013c005120625d416c89ad03d2320a012c02b136200944da8029004e26cc002811d120600be4b688c08053009c4d9802b136200a44cc8369135100ae012858d1369009e2c3802680531654013c9b5004b1d144a540238b0626cc2c88e6d136900862c689b0801b197c33186410c8a190c01380050042003449a8025126500363318027004609d41b9800c804b09d453e85ef0c760c8c04283210231008e32f86630c860c7433180210cbe00bc2604021800a198c013865f0c8619140108935004a197c3228663004e0014321800d1269008633180270042008c012c5ef06e62b9a011c663004e0034010c6630cbe190c32286190c2a0bd427f811f0a8e0edc26d84f5144d00763328198802f07041d982568023164400840158b1a21a2008c86f002200740108017002a28943b28a3306ce1a52010c011002a007400b8b990eca21b200bc0210046001400a83c90f5e005a011c021004600541e487af0b0e23aa011c76f0029008652b88da8023007400880050042249c46d858712da28c2008c0111376112427f8015003a28d41e4867509b9004600e8071002200544d784d9136d004600e8545035e0044010c01509b2217a00ec01d002a055c42583690b0e21aa00ec0710fde07242c38490802f161c49e401583ba002c009c59507310046517809d146e00442ca89d6802328bc04e8a370682161c518896d11b6)) (q (ReplayFast.packedGroup 4 0x4400b83b700ee014400d848f0b9600243328012803700c400bc0110006001c285800f0a1a147407180010036124c2458683002d006e06580e30c9e17040bb8163003639d473e801f00fe007200dc0050272038c09b802502510046003850b001e143428e80e3000a00440258032802f39d400e4011800e147400280168007001c285800f0a1a104428e800501a2000c008801780ea14b2008c0a1091a06140a3867b0b8239f2001c0070a16003c286841109fe0004008858d0cca006400b822b046e000c00d8061026d006e1db8aaa802f001409c80e3003a0edc3dd801580be302465687088027001c27f80111556000a007c51b000f00a400380131c4e000400d859501c616441148019001e1fdc00a80ef002d006e003801b0032000422485f7004212ec03d84b301c6163400b8001000a016c02f4017800e041c009864f01e6005a010c58d0bee001c0098e270002004400285950b0e0ce411480190056038c00780ef002a017c3f687f10fe614bc3f0401b801e00662ca813a802f005c00c801b04b634942138d2a803735f421381228033005c21684210246096c69840178032005c12d8b2b083e2c9200ccb0704b62c8a00ac107002a006458382611565006600b82611576107c55a40179612107c5874015802a10b421080871a61) (ReplayFast.packedGroup 2 0x4006800a8003001c28680090002003c0718019003900062c68019000e199428680090006147400780e30a16000400280110202012c06680148023012c09c4009800e000c286850b0b1a0fa2001c0070a3a003c286850b0002104400180cb021a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25477 : (runProg 6 (evenMask 217) (s25477,get4 s25477 0) p25477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h107 h110 h111 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25477 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4790 u12 12) u76 76) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z948 84),Z5698,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1776,Z7049,Z1776,Z1776⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4901 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z6154,Z1129,Z1129⟩,⟨Z1957,Z7278,Z1957,Z1957⟩,Z3326⟩,⟨⟨(R u1 Z389 1),Z5340,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),Z6794,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2244,Z7495,Z2244,Z2244⟩,Z3651⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5526,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6896,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7667,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4820 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1010 84),Z5748,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,Z7089,Z1822,Z1822⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z288,(R Z5024 u107 107),Z288,Z288⟩,⟨(R u71 Z1171 71),Z6654,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z7320,Z2030,Z2030⟩,Z3386⟩,⟨⟨Z459,(R Z5364 u107 107),Z459,Z459⟩,⟨Z1378,(R Z6819 u28 28),Z1378,Z1378⟩,⟨(R u112 Z2498 112),Z7532,(R u112 Z2498 112),(R u112 Z2498 112)⟩,(R Z3939 u107 107)⟩,⟨⟨Z798,Z5593,Z798,Z798⟩,⟨(R Z1680 u161 161),Z6926,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7705,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4498⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4844 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,Z5784,Z1053,Z1053⟩,⟨Z1857,Z7162,Z1857,Z1857⟩,Z3018⟩,⟨⟨(R u7 Z315 7),Z5237,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1217,Z6732,Z1217,Z1217⟩,⟨(R u112 Z2074 112),Z7373,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3447⟩,⟨⟨Z493,(R Z5395 u109 109),Z493,Z493⟩,⟨(R u84 Z1438 84),(R Z6843 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2551 121),Z7581,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨(R u65 Z854 65),Z5645,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1720,Z6965,Z1720,Z1720⟩,⟨(R u126 Z2806 126),(R Z7743 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4638 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z5855,Z1088,Z1088⟩,⟨(R (R Z1921 u103 103) u109 109),Z7241,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z341 7),Z5274,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),Z6757,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z7446 u28 28),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3521⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5464 u107 107),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1554,Z6870,Z1554,Z1554⟩,⟨Z2633,Z7619,Z2633,Z2633⟩,Z4230⟩,⟨⟨(R u84 Z904 84),Z5670,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1755,(R Z7000 u28 28),Z1755,Z1755⟩,⟨(R Z2849 u63 63),Z7778,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R (R Z4769 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4795 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z5705,Z969,Z969⟩,⟨Z1787,(R Z7058 u28 28),Z1787,Z1787⟩,(R u116 Z2910 116)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4954,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z6266,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,Z7295,Z1969,Z1969⟩,Z3353⟩,⟨⟨(R u1 Z401 1),Z5348,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1340 u94 94),Z6799,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2279 112),Z7508,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3691⟩,⟨⟨(R u7 Z710 7),Z5530,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R Z6907 u28 28),Z1638,Z1638⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7674,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4826 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5757 u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1829,Z7122,Z1829,Z1829⟩,(R u121 Z2953 121)⟩,⟨⟨Z293,Z5196,Z293,Z293⟩,⟨Z1177,Z6715,Z1177,Z1177⟩,⟨Z2042,(R Z7333 u28 28),Z2042,Z2042⟩,Z3413⟩,⟨⟨Z473,Z5377,Z473,Z473⟩,⟨Z1389,Z6824,Z1389,Z1389⟩,⟨(R u57 Z2512 57),Z7541,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5598,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u65 Z1695 65),(R Z6936 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2755,Z7713,Z2755,Z2755⟩,(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4849 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1060,(R Z5802 u107 107),Z1060,Z1060⟩,⟨(R u116 Z1863 116),Z7182,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z319 71),(R Z5250 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,(R Z6738 u28 28),Z1222,Z1222⟩,⟨(R u57 Z2086 57),Z7383,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3472⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5431,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1464,Z6850,Z1464,Z1464⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7592 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z882,(R Z5655 u109 109),Z882,Z882⟩,⟨Z1726,Z6978,Z1726,Z1726⟩,⟨(R u126 Z2813 126),(R Z7749 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4722⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z5866,Z1103,Z1103⟩,⟨Z1925,(R Z7251 u28 28),Z1925,Z1925⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z361 71),(R Z5283 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),Z6764,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,(R Z7452 u28 28),Z2166,Z2166⟩,Z3546⟩,⟨⟨Z652,(R Z5476 u107 107),Z652,Z652⟩,⟨(R Z1579 u63 63),Z6884,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u116 Z2646 116),Z7636,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4248⟩,⟨⟨Z908,(R Z5676 u107 107),Z908,Z908⟩,⟨Z1759,Z7010,Z1759,Z1759⟩,⟨Z2855,Z7798,Z2855,Z2855⟩,(R (R Z4773 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4803 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),Z5715,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1813 u103 103) u107 107),Z7063,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u116 Z2923 116)⟩,⟨⟨Z247,Z4996,Z247,Z247⟩,⟨(R u7 Z1148 7),Z6470,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1975 u110 110),Z7300,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3372⟩,⟨⟨(R u65 Z421 65),(R Z5354 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z6808 u28 28),Z1358,Z1358⟩,⟨Z2313,Z7518,Z2313,Z2313⟩,Z3824⟩,⟨⟨(R u7 Z722 7),Z5575,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6918,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7689 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R Z4438 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4832 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5763 u109 109),Z1023,Z1023⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z7132 u28 28),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,(R u121 Z2961 121)⟩,⟨⟨Z297,Z5206,Z297,Z297⟩,⟨Z1198,Z6720,Z1198,Z1198⟩,⟨(R Z2054 u48 48),Z7346,(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3424⟩,⟨⟨Z485,(R (R Z5382 u107 107) u109 109),Z485,Z485⟩,⟨Z1421,Z6832,Z1421,Z1421⟩,⟨(R u121 Z2535 121),Z7548,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u1 Z819 1),Z5611,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1703 65),Z6941,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2764,Z7722,Z2764,Z2764⟩,Z4578⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4856 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,(R Z5811 u107 107),Z1072,Z1072⟩,⟨Z1873,Z7208,Z1873,Z1873⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z5255,(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1228,Z6742,Z1228,Z1228⟩,⟨(R u57 Z2100 57),Z7416,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3498⟩,⟨⟨Z602,(R Z5445 u107 107),Z602,Z602⟩,⟨Z1484,Z6858,Z1484,Z1484⟩,⟨(R u116 Z2598 116),Z7599,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4078⟩,⟨⟨(R u84 Z891 84),Z5660,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1740,Z6986,Z1740,Z1740⟩,⟨Z2821,(R Z7759 u28 28),Z2821,Z2821⟩,(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4881 u12 12) u76 76) u109 109),Z141,Z141⟩,⟨Z1114,Z6002,Z1114,Z1114⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7259,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R u71 Z365 71),Z5301,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,Z6774,Z1288,Z1288⟩,⟨(R Z2185 u110 110),Z7463,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3608⟩,⟨⟨Z663,Z5504,Z663,Z663⟩,⟨(R u127 Z1588 127),Z6888,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2652,(R Z7645 u28 28),Z2652,Z2652⟩,Z4300⟩,⟨⟨Z928,(R Z5682 u109 109),Z928,Z928⟩,⟨Z1763,Z7018,Z1763,Z1763⟩,⟨(R u127 Z2866 127),Z7804,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R (R Z4778 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4815 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5730 u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1817 u103 103) u107 107),Z7075,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u57 Z2941 57)⟩,⟨⟨Z270,Z5002,Z270,Z270⟩,⟨(R u71 Z1163 71),Z6602,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z7308,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3380⟩,⟨⟨(R u65 Z428 65),Z5359,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z6813,Z1372,Z1372⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7525 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3868⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5588,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u1 Z1663 1),(R Z6922 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,(R Z7693 u28 28),Z2719,Z2719⟩,Z4489⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4839 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,Z5777,Z1047,Z1047⟩,⟨(R u116 Z1850 116),Z7148,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z305 7),Z5220,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u20 20),Z6726,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u112 Z2070 112),(R Z7358 u28 28),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3441⟩,⟨⟨(R Z489 u76 76),(R Z5387 u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u84 Z1429 84),(R Z6839 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2544 121),Z7557,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5623 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1713,Z6953,Z1713,Z1713⟩,⟨(R Z2770 u125 125),(R Z7737 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4612 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4863 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5826 u109 109),Z1076,Z1076⟩,⟨Z1894,Z7221,Z1894,Z1894⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z337 7),(R Z5268 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z6750,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z7434 u28 28),Z2136,Z2136⟩,Z3505⟩,⟨⟨Z620,Z5450,Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z6864,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2611,Z7612,Z2611,Z2611⟩,Z4206⟩,⟨⟨Z899,Z5666,Z899,Z899⟩,⟨Z1749,(R Z6994 u28 28),Z1749,Z1749⟩,⟨Z2829,Z7770,Z2829,Z2829⟩,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4892 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1124 u94 94),Z6030,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1951,Z7268,Z1951,Z1951⟩,Z3319⟩,⟨⟨(R u71 Z369 71),Z5317,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6786,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2204,Z7470,Z2204,Z2204⟩,Z3613⟩,⟨⟨Z683,Z5521,Z683,Z683⟩,⟨(R Z1600 u79 79),Z6892,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2658,(R Z7651 u28 28),Z2658,Z2658⟩,Z4328⟩,⟨⟨(R Z942 u20 20),Z5693,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1768,Z7027,Z1768,Z1768⟩,⟨Z2888,Z7819,Z2888,Z2888⟩,(R (R Z4782 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4791 u12 12) u76 76) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z950 84),Z5700,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1777,Z7054,Z1777,Z1777⟩,(R u116 Z2905 116)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4925,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z6206,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1962,Z7279,Z1962,Z1962⟩,Z3328⟩,⟨⟨(R u1 Z392 1),Z5342,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u94 94),Z6795,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2245,(R Z7502 u28 28),Z2245,Z2245⟩,Z3661⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5527,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6897,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7668,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4822 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5750,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1823,Z7101,Z1823,Z1823⟩,(R u121 Z2949 121)⟩,⟨⟨Z289,(R Z5026 u107 107),Z289,Z289⟩,⟨(R u71 Z1172 71),Z6674,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2031,Z7325,Z2031,Z2031⟩,Z3388⟩,⟨⟨(R Z461 u12 12),Z5371,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1379,Z6821,Z1379,Z1379⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z7533,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,Z3967⟩,⟨⟨(R u112 Z799 112),Z5594,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1689 65),Z6927,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2748,Z7706,Z2748,Z2748⟩,Z4502⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4845 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,Z5786,Z1054,Z1054⟩,⟨(R u116 Z1858 116),Z7163,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z316 7),Z5247,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),Z6733,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u112 Z2076 112),Z7377,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3469⟩,⟨⟨(R Z514 u12 12),Z5410,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1443 u76 76),(R Z6844 u28 28),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2556,Z7582,Z2556,Z2556⟩,(R (R (R Z4020 u12 12) u76 76) u109 109)⟩,⟨⟨(R u65 Z856 65),Z5648,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,(R Z6972 u28 28),Z1723,Z1723⟩,⟨(R u126 Z2807 126),(R Z7744 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5858,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1922 u109 109),Z7242,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z342 7),Z5275,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z6758,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7447 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3522⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5469,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1574,Z6873,Z1574,Z1574⟩,⟨(R (R Z2634 u52 52) u179 179),Z7623,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4238⟩,⟨⟨(R u84 Z905 84),(R (R Z5672 u107 107) u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1756,Z7002,Z1756,Z1756⟩,⟨(R Z2850 u63 63),Z7782,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R (R Z4770 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4796 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),(R Z5708 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,Z7060,Z1788,Z1788⟩,(R u116 Z2916 116)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4989,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z6270,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1971 u110 110),Z7296,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3355⟩,⟨⟨(R u1 Z402 1),Z5350,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,Z6800,Z1341,Z1341⟩,⟨(R u112 Z2280 112),(R Z7512 u28 28),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3696⟩,⟨⟨(R u7 Z713 7),Z5549,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z6910,Z1640,Z1640⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7677,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4827 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5758 u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1831,(R Z7129 u28 28),Z1831,Z1831⟩,(R u121 Z2955 121)⟩,⟨⟨Z294,Z5198,Z294,Z294⟩,⟨Z1182,Z6716,Z1182,Z1182⟩,⟨Z2046,Z7334,Z2046,Z2046⟩,Z3415⟩,⟨⟨Z476,Z5378,Z476,Z476⟩,⟨Z1391,Z6825,Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z7542,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z811,Z5606,Z811,Z811⟩,⟨(R u65 Z1698 65),Z6938,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2757,Z7714,Z2757,Z2757⟩,Z4540⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,(R Z5805 u107 107),Z1064,Z1064⟩,⟨(R u116 Z1864 116),Z7195,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z321 71),Z5252,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1225 84),Z6739,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2089 57),Z7384,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3489⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z5433,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6852,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7593 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z883,Z5657,Z883,Z883⟩,⟨Z1729,(R Z6982 u28 28),Z1729,Z1729⟩,⟨(R u126 Z2815 126),(R Z7750 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5869,Z1105,Z1105⟩,⟨Z1928,(R Z7252 u28 28),Z1928,Z1928⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z362 71),(R Z5287 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R Z6769 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,Z7454,Z2171,Z2171⟩,Z3547⟩,⟨⟨Z653,(R Z5478 u107 107),Z653,Z653⟩,⟨Z1580,Z6885,Z1580,Z1580⟩,⟨(R u116 Z2647 116),Z7637,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4256⟩,⟨⟨Z909,(R Z5677 u107 107),Z909,Z909⟩,⟨Z1760,Z7012,Z1760,Z1760⟩,⟨(R u127 Z2856 127),Z7799,(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R (R Z4774 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5720 u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1814 u103 103),Z7064,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2928 u128 128)⟩,⟨⟨Z267,Z4997,Z267,Z267⟩,⟨(R u7 Z1149 7),Z6510,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1976 u110 110),Z7301,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3373⟩,⟨⟨(R u65 Z422 65),(R Z5355 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1359,Z6810,Z1359,Z1359⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R Z7522 u28 28),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,Z3825⟩,⟨⟨Z758,Z5582,Z758,Z758⟩,⟨(R (R Z1656 u94 94) u128 128),Z6919,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7690 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4834 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R Z5764 u109 109),Z1032,Z1032⟩,⟨Z1845,Z7139,Z1845,Z1845⟩,(R u121 Z2962 121)⟩,⟨⟨Z298,Z5210,Z298,Z298⟩,⟨Z1202,Z6723,Z1202,Z1202⟩,⟨(R u112 Z2067 112),Z7347,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3425⟩,⟨⟨Z486,(R Z5384 u107 107),Z486,Z486⟩,⟨(R u84 Z1422 84),Z6833,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2538 121),Z7552,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z5612,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z6942,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2766 u125 125),Z7723,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4857 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1073,(R Z5812 u107 107),Z1073,Z1073⟩,⟨Z1876,Z7209,Z1876,Z1876⟩,(R u121 Z3048 121)⟩,⟨⟨Z334,Z5256,Z334,Z334⟩,⟨Z1232,Z6743,Z1232,Z1232⟩,⟨(R u121 Z2117 121),Z7417,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3500⟩,⟨⟨Z609,(R Z5446 u109 109),Z609,Z609⟩,⟨Z1485,Z6859,Z1485,Z1485⟩,⟨(R u116 Z2599 116),Z7605,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4116⟩,⟨⟨(R u84 Z892 84),Z5661,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1743,Z6988,Z1743,Z1743⟩,⟨Z2825,(R Z7762 u28 28),Z2825,Z2825⟩,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4889 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1118,Z6006,Z1118,Z1118⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7265,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z366 71),Z5305,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6775,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2187 u110 110),Z7464,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3609⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5509,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1592 127),Z6889,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2655,(R Z7646 u28 28),Z2655,Z2655⟩,Z4308⟩,⟨⟨Z935,(R Z5683 u109 109),Z935,Z935⟩,⟨Z1764,Z7022,Z1764,Z1764⟩,⟨(R u127 Z2869 127),Z7808,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R (R Z4779 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4816 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),Z5738,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1818,Z7076,Z1818,Z1818⟩,(R u57 Z2945 57)⟩,⟨⟨Z271,Z5006,Z271,Z271⟩,⟨(R u71 Z1165 71),Z6614,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z7309,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3382⟩,⟨⟨(R u65 Z430 65),Z5360,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z6814,Z1373,Z1373⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z7526 u28 28),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R Z782 u48 48),(R Z5589 u107 107),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u1 Z1666 1),Z6923,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,(R Z7696 u28 28),Z2735,Z2735⟩,Z4491⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,Z5779,Z1049,Z1049⟩,⟨Z1851,Z7153,Z1851,Z1851⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z306 7),Z5223,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1209 84),Z6727,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u112 Z2071 112),Z7364,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3443⟩,⟨⟨(R Z490 u76 76),(R Z5388 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1431 84),(R Z6840 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2547 121),Z7563,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5629 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1714,Z6955,Z1714,Z1714⟩,⟨(R Z2771 u125 125),(R Z7740 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4864 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z5830 u109 109),Z1077,Z1077⟩,⟨Z1895,Z7222,Z1895,Z1895⟩,Z3071⟩,⟨⟨(R u7 Z338 7),(R Z5269 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z6753,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z7437,Z2151,Z2151⟩,Z3506⟩,⟨⟨Z621,Z5451,Z621,Z621⟩,⟨(R (R Z1497 u94 94) u125 125),Z6865,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2613,Z7613,Z2613,Z2613⟩,Z4214⟩,⟨⟨(R u84 Z901 84),Z5667,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1750,(R Z6995 u28 28),Z1750,Z1750⟩,⟨Z2831,Z7772,Z2831,Z2831⟩,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4896 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1126 u94 94),Z6074,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1953,Z7272,Z1953,Z1953⟩,Z3321⟩,⟨⟨(R u71 Z370 71),(R Z5318 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1316,Z6787,Z1316,Z1316⟩,⟨Z2209,Z7478,Z2209,Z2209⟩,Z3642⟩,⟨⟨Z689,Z5522,Z689,Z689⟩,⟨Z1606,Z6893,Z1606,Z1606⟩,⟨Z2659,Z7654,Z2659,Z2659⟩,Z4332⟩,⟨⟨Z943,Z5694,Z943,Z943⟩,⟨Z1770,Z7033,Z1770,Z1770⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7823,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,(R (R Z4786 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4793 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z952 84),Z5702,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1779,Z7056,Z1779,Z1779⟩,Z2907⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4940,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z6210,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z7283,Z1963,Z1963⟩,Z3351⟩,⟨⟨(R u1 Z395 1),(R Z5344 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1338,(R Z6796 u28 28),Z1338,Z1338⟩,⟨Z2250,Z7505,Z2250,Z2250⟩,Z3663⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5528,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6900,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2700 116),Z7669,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4823 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5753 u107 107) u109 109),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1825,Z7103,Z1825,Z1825⟩,(R u121 Z2951 121)⟩,⟨⟨Z290,Z5045,Z290,Z290⟩,⟨(R u71 Z1174 71),Z6713,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2033,Z7326,Z2033,Z2033⟩,Z3390⟩,⟨⟨(R Z462 u12 12),(R Z5373 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1386,Z6822,Z1386,Z1386⟩,⟨Z2507,Z7539,Z2507,Z2507⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u112 Z800 112),Z5595,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u65 Z1692 65),Z6928,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2749,Z7708,Z2749,Z2749⟩,Z4506⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4846 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R (R Z5793 u107 107) u109 109),Z1056,Z1056⟩,⟨Z1859,Z7176,Z1859,Z1859⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z317 7),Z5248,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1220 84),Z6735,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2079 u103 103),Z7378,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3470⟩,⟨⟨(R Z515 u12 12),Z5413,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1447,(R Z6847 u28 28),Z1447,Z1447⟩,⟨Z2560,(R Z7590 u28 28),Z2560,Z2560⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨Z859,Z5653,Z859,Z859⟩,⟨Z1724,Z6975,Z1724,Z1724⟩,⟨(R u126 Z2809 126),(R Z7747 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5860,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1923 u103 103) u109 109),Z7243,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z343 7),(R (R Z5277 u107 107) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),Z6759,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7448 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3524⟩,⟨⟨(R Z650 u109 109),Z5471,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1577 u63 63),Z6874,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u116 Z2642 116),Z7629,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4240⟩,⟨⟨(R u84 Z906 84),(R Z5674 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1757,Z7003,Z1757,Z1757⟩,⟨Z2852,Z7787,Z2852,Z2852⟩,(R (R Z4771 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4797 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),(R Z5709 u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1789,Z7061,Z1789,Z1789⟩,(R u116 Z2917 116)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4992,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z6362 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1972 u110 110),(R Z7297 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3357⟩,⟨⟨(R u65 Z415 65),Z5352,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,Z6801,Z1352,Z1352⟩,⟨(R u112 Z2285 112),Z7515,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3756⟩,⟨⟨(R u7 Z716 7),(R Z5554 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,Z6911,Z1649,Z1649⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7678,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4430⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4828 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5759 u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1833,(R Z7130 u28 28),Z1833,Z1833⟩,(R u121 Z2956 121)⟩,⟨⟨Z295,(R Z5200 u109 109),Z295,Z295⟩,⟨Z1191,Z6717,Z1191,Z1191⟩,⟨(R Z2052 u48 48),Z7337,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3418⟩,⟨⟨Z483,Z5379,Z483,Z483⟩,⟨Z1392,(R Z6829 u28 28),Z1392,Z1392⟩,⟨(R u57 Z2521 57),Z7546,(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5608 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6939,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2758,Z7718,Z2758,Z2758⟩,Z4546⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4853 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,(R Z5807 u107 107),Z1067,Z1067⟩,⟨Z1866,Z7196,Z1866,Z1866⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z325 71),Z5253,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1226 84),Z6740,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2095 57),Z7404,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3491⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z5441,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6856,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7596 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R Z885 u20 20),Z5658,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1732,Z6983,Z1732,Z1732⟩,⟨(R u126 Z2816 126),(R Z7754 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4879 u12 12) u76 76) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z5962,Z1108,Z1108⟩,⟨Z1931,(R Z7253 u28 28),Z1931,Z1931⟩,(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨(R u71 Z363 71),(R Z5288 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),Z6772,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z7455,Z2177,Z2177⟩,Z3548⟩,⟨⟨Z654,(R Z5484 u109 109),Z654,Z654⟩,⟨(R u127 Z1583 127),Z6886,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u116 Z2649 116),Z7639,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4266⟩,⟨⟨Z910,(R Z5678 u107 107),Z910,Z910⟩,⟨Z1761,Z7016,Z1761,Z1761⟩,⟨(R u127 Z2860 127),Z7802,(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R (R (R Z4775 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4809 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),(R Z5722 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1815 u107 107),Z7070,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u57 Z2939 57)⟩,⟨⟨Z268,Z4998,Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z6546 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),Z7302,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3375⟩,⟨⟨(R u65 Z424 65),Z5357,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,Z6811,Z1361,Z1361⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R Z7523 u28 28),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,Z3854⟩,⟨⟨Z761,Z5584,Z761,Z761⟩,⟨(R (R Z1658 u94 94) u128 128),Z6920,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7691 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4836 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R Z5765 u109 109),Z1044,Z1044⟩,⟨Z1846,Z7141,Z1846,Z1846⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z302 7),Z5212,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1203 u20 20),Z6724,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2068,(R Z7355 u28 28),Z2068,Z2068⟩,Z3427⟩,⟨⟨(R Z487 u76 76),(R Z5385 u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1424,Z6834,Z1424,Z1424⟩,⟨(R u121 Z2541 121),Z7553,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R u1 Z825 1),Z5615,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,(R Z6949 u28 28),Z1706,Z1706⟩,⟨(R Z2767 u125 125),Z7729,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,(R Z5814 u107 107),Z1074,Z1074⟩,⟨Z1879,Z7210,Z1879,Z1879⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u7 Z335 7),Z5258,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z6744,Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z7427,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3501⟩,⟨⟨Z611,Z5448,Z611,Z611⟩,⟨Z1487,Z6862,Z1487,Z1487⟩,⟨(R u116 Z2602 116),Z7606,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4190⟩,⟨⟨(R u84 Z894 84),(R Z5663 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1744,(R Z6992 u28 28),Z1744,Z1744⟩,⟨Z2826,(R Z7765 u28 28),Z2826,Z2826⟩,(R (R (R Z4742 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4890 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1121,Z6010,Z1121,Z1121⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7266,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3317⟩,⟨⟨(R u71 Z367 71),Z5308,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6783 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2188 u110 110),Z7468,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3610⟩,⟨⟨Z679,Z5511,Z679,Z679⟩,⟨(R u127 Z1594 127),Z6890,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2656,(R Z7647 u28 28),Z2656,Z2656⟩,Z4321⟩,⟨⟨(R Z938 u20 20),(R Z5684 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1766,Z7023,Z1766,Z1766⟩,⟨(R Z2874 u103 103),Z7814,(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R (R Z4780 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),Z5741,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,Z7077,Z1819,Z1819⟩,(R u57 Z2946 57)⟩,⟨⟨Z284,Z5009,Z284,Z284⟩,⟨(R u71 Z1167 71),Z6634,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),Z7313,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3384⟩,⟨⟨(R u65 Z431 65),Z5361,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,Z6817,Z1374,Z1374⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z7527 u28 28),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3927⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5590 u109 109),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u1 Z1669 1),Z6924,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7698,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4492⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1050,Z5780,Z1050,Z1050⟩,⟨(R u116 Z1852 116),Z7154,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z308 7),Z5233,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1210,Z6730,Z1210,Z1210⟩,⟨Z2072,Z7370,Z2072,Z2072⟩,Z3445⟩,⟨⟨Z491,(R Z5392 u109 109),Z491,Z491⟩,⟨Z1433,(R Z6841 u28 28),Z1433,Z1433⟩,⟨(R u121 Z2548 121),Z7572,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5630 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1715,(R Z6961 u28 28),Z1715,Z1715⟩,⟨(R u126 Z2800 126),(R Z7741 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4626 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4866 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z5833 u109 109),Z1079,Z1079⟩,⟨Z1903,Z7232,Z1903,Z1903⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z339 7),Z5272,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),(R Z6754 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7438,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3517⟩,⟨⟨Z625,Z5452,Z625,Z625⟩,⟨(R (R Z1498 u94 94) u125 125),Z6868,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2629,Z7614,Z2629,Z2629⟩,(R Z4218 u107 107)⟩,⟨⟨(R u84 Z902 84),Z5668,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1752,(R Z6996 u28 28),Z1752,Z1752⟩,⟨Z2832,Z7776,Z2832,Z2832⟩,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4898 u12 12) u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1127 u94 94),Z6142,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1954,Z7273,Z1954,Z1954⟩,Z3323⟩,⟨⟨Z386,Z5325,Z386,Z386⟩,⟨Z1317,Z6788,Z1317,Z1317⟩,⟨(R (R Z2210 u47 47) u171 171),(R Z7491 u28 28),(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,Z3645⟩,⟨⟨(R Z699 u94 94),(R Z5523 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1614,Z6894,Z1614,Z1614⟩,⟨Z2665,Z7660,Z2665,Z2665⟩,(R Z4334 u107 107)⟩,⟨⟨(R u84 Z945 84),Z5695,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1771,Z7047,Z1771,Z1771⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7829,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,(R (R Z4787 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4794 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,Z5703,Z958,Z958⟩,⟨Z1782,Z7057,Z1782,Z1782⟩,Z2908⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4941,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z6218,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1966,Z7293,Z1966,Z1966⟩,Z3352⟩,⟨⟨(R u1 Z398 1),Z5347,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u94 94),Z6798,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2256,Z7506,Z2256,Z2256⟩,Z3689⟩,⟨⟨(R u7 Z707 7),Z5529,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z6901,Z1637,Z1637⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7673,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4824 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1013 84),(R Z5756 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1827,Z7112,Z1827,Z1827⟩,(R u121 Z2952 121)⟩,⟨⟨Z291,Z5054,Z291,Z291⟩,⟨(R u71 Z1175 71),Z6714,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2036,Z7332,Z2036,Z2036⟩,Z3412⟩,⟨⟨Z472,(R Z5374 u109 109),Z472,Z472⟩,⟨Z1388,Z6823,Z1388,Z1388⟩,⟨(R u57 Z2509 57),Z7540,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u112 Z804 112),Z5596,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u65 Z1694 65),Z6934,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2752,Z7712,Z2752,Z2752⟩,Z4508⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4847 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1058,(R (R Z5794 u107 107) u109 109),Z1058,Z1058⟩,⟨(R u116 Z1860 116),Z7181,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z318 71),(R Z5249 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1221 84),Z6737,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2083,Z7379,Z2083,Z2083⟩,Z3471⟩,⟨⟨Z519,Z5415,Z519,Z519⟩,⟨Z1461,Z6849,Z1461,Z1461⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7591 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z864,(R Z5654 u107 107),Z864,Z864⟩,⟨Z1725,Z6976,Z1725,Z1725⟩,⟨(R u126 Z2812 126),(R Z7748 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5864,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1924,(R Z7250 u28 28),Z1924,Z1924⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z344 7),(R Z5282 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z6760,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,(R Z7449 u28 28),Z2164,Z2164⟩,Z3545⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5475 u107 107),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1578 u63 63),Z6880,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u116 Z2645 116),(R Z7633 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4246⟩,⟨⟨Z907,(R Z5675 u107 107),Z907,Z907⟩,⟨Z1758,Z7009,Z1758,Z1758⟩,⟨(R u127 Z2853 127),Z7797,(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R (R Z4772 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4801 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5712,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1791,Z7062,Z1791,Z1791⟩,Z2920⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4993 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z6426,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1974 u110 110),Z7299,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3359⟩,⟨⟨(R u65 Z418 65),Z5353,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z6802,Z1355,Z1355⟩,⟨(R (R Z2292 u76 76) u107 107),Z7516,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3823⟩,⟨⟨(R u7 Z719 7),(R Z5556 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6912,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7684,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),(R Z5762 u109 109),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1836,(R Z7131 u28 28),Z1836,Z1836⟩,(R u121 Z2957 121)⟩,⟨⟨Z296,Z5204,Z296,Z296⟩,⟨Z1197,Z6719,Z1197,Z1197⟩,⟨Z2053,Z7339,Z2053,Z2053⟩,Z3422⟩,⟨⟨Z484,Z5380,Z484,Z484⟩,⟨Z1393,Z6831,Z1393,Z1393⟩,⟨(R u57 Z2524 57),Z7547,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5609 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z6940,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2761,Z7719,Z2761,Z2761⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4854 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,(R Z5808 u107 107),Z1070,Z1070⟩,⟨Z1871,(R Z7205 u28 28),Z1871,Z1871⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z328 71),Z5254,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),Z6741,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2097 57),Z7405,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3495⟩,⟨⟨Z599,Z5444,Z599,Z599⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6857,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2589 116),Z7598,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4064⟩,⟨⟨(R Z887 u20 20),Z5659,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1739,Z6985,Z1739,Z1739⟩,⟨(R u126 Z2818 126),(R Z7755 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,Z5998,Z1112,Z1112⟩,⟨Z1937,(R Z7256 u28 28),Z1937,Z1937⟩,(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨(R u71 Z364 71),(R Z5290 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1282,Z6773,Z1282,Z1282⟩,⟨(R Z2183 u110 110),Z7461,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3550⟩,⟨⟨Z657,Z5497,Z657,Z657⟩,⟨(R u127 Z1586 127),Z6887,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2651,(R Z7644 u28 28),Z2651,Z2651⟩,Z4274⟩,⟨⟨Z915,(R Z5681 u109 109),Z915,Z915⟩,⟨Z1762,Z7017,Z1762,Z1762⟩,⟨(R u127 Z2862 127),Z7803,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R (R (R Z4776 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4811 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5723 u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1816 u103 103) u107 107),Z7074,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,(R u57 Z2940 57)⟩,⟨⟨Z269,Z5000,Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z6550 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),Z7303,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3378⟩,⟨⟨(R u65 Z427 65),Z5358,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6812,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R Z7524 u28 28),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,Z3866⟩,⟨⟨(R Z779 u12 12),Z5587,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,Z6921,Z1659,Z1659⟩,⟨(R u116 Z2713 116),(R Z7692 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z4476⟩⟩,⟨⟨⟨Z35,(R (R Z4838 u12 12) u76 76),Z35,Z35⟩,⟨Z1046,(R Z5766 u109 109),Z1046,Z1046⟩,⟨(R u116 Z1847 116),Z7145,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z304 7),(R Z5214 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u20 20),Z6725,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2069,(R Z7356 u28 28),Z2069,Z2069⟩,Z3428⟩,⟨⟨(R Z488 u76 76),(R Z5386 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1425 84),Z6835,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2542 121),Z7556,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R u1 Z827 1),(R (R Z5617 u107 107) u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z6952,Z1712,Z1712⟩,⟨(R Z2769 u125 125),(R Z7735 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4862 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,(R Z5824 u109 109),Z1075,Z1075⟩,⟨Z1883,Z7220,Z1883,Z1883⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z336 7),Z5266,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),Z6747,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2131 u107 107) u109 109),Z7428,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3503⟩,⟨⟨Z615,Z5449,Z615,Z615⟩,⟨(R (R Z1495 u94 94) u125 125),Z6863,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2605,Z7608,Z2605,Z2605⟩,Z4196⟩,⟨⟨Z897,(R Z5664 u109 109),Z897,Z897⟩,⟨Z1746,(R Z6993 u28 28),Z1746,Z1746⟩,⟨Z2828,Z7769,Z2828,Z2828⟩,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4891 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1123 u94 94),Z6014,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7267,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3318⟩,⟨⟨(R u71 Z368 71),Z5315,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6785,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2198,Z7469,Z2198,Z2198⟩,Z3611⟩,⟨⟨Z680,Z5519,Z680,Z680⟩,⟨(R u127 Z1597 127),(R Z6891 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2657,(R Z7648 u28 28),Z2657,Z2657⟩,Z4322⟩,⟨⟨(R Z940 u20 20),(R Z5685 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1767,Z7026,Z1767,Z1767⟩,⟨Z2878,Z7818,Z2878,Z2878⟩,(R (R Z4781 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4818 u12 12) u76 76) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5745,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1820,Z7078,Z1820,Z1820⟩,(R u57 Z2947 57)⟩,⟨⟨Z287,Z5019,Z287,Z287⟩,⟨(R u71 Z1169 71),Z6638,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),Z7314,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3385⟩,⟨⟨Z440,Z5363,Z440,Z440⟩,⟨Z1375,Z6818,Z1375,Z1375⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z7530 u28 28),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3931⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z5592,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u1 Z1672 1),Z6925,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7699,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4494⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4843 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,Z5781,Z1051,Z1051⟩,⟨(R u116 Z1854 116),Z7158,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z314 7),Z5235,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1213 84),Z6731,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u112 Z2073 112),Z7371,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3446⟩,⟨⟨(R Z492 u76 76),(R Z5394 u109 109),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1435 84),(R Z6842 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2550 121),Z7574,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨(R u65 Z849 65),Z5641,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1717,Z6964,Z1717,Z1717⟩,⟨(R u126 Z2803 126),(R Z7742 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4631 u109 109)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4868 u12 12) u76 76) u107 107) u109 109),Z88,Z88⟩,⟨Z1082,(R Z5835 u109 109),Z1082,Z1082⟩,⟨(R (R Z1919 u103 103) u109 109),Z7234,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z340 7),Z5273,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1268 121),Z6756,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7445 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨Z631,Z5462,Z631,Z631⟩,⟨Z1553,Z6869,Z1553,Z1553⟩,⟨Z2632,Z7618,Z2632,Z2632⟩,(R Z4222 u109 109)⟩,⟨⟨(R u84 Z903 84),Z5669,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1753,(R Z6997 u28 28),Z1753,Z1753⟩,⟨Z2848,Z7777,Z2848,Z2848⟩,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4899 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1128 u94 94),Z6146,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1956,Z7274,Z1956,Z1956⟩,Z3325⟩,⟨⟨Z387,Z5328,Z387,Z387⟩,⟨Z1328,Z6789,Z1328,Z1328⟩,⟨Z2242,Z7494,Z2242,Z2242⟩,Z3649⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5524 u109 109),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6895,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2695 116),Z7663,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z4336 u107 107)⟩,⟨⟨(R u84 Z947 84),Z5696,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1773,Z7048,Z1773,Z1773⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7845,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R (R Z4789 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25477 ok25477)
