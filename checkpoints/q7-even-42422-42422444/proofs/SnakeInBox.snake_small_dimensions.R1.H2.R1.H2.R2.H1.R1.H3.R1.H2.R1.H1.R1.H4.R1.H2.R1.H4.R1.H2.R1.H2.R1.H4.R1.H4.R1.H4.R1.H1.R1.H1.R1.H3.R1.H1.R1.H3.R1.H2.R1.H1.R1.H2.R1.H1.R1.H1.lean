import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s27733 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981870490002604060) (lf 999906876395864132) (lf 90117)) (node (lf 125906229436579) (lf 9150593952646429409308) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1144037459110920256) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 855785093665898508) (lf 974947) (lf 974947))) (node (node (lf 900799099506311300) (lf 1053958870366240852) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686285) (lf 8634085127377715462188) (lf 11879686285) (lf 11879686285)) (node (lf 13893198023) (lf 123159530176596) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 909808493958610964) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 12214255640) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 128654940913716) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 909817292534661156) (lf 16711885001) (lf 16711885001)) (node (lf 3424567) (lf 118757591416858) (lf 3424567) (lf 3424567))) (node (node (lf 8043618171440365453450) (lf 94568469331996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200551866551) (lf 1026922976333267002) (lf 140200551866551) (lf 140200551866551)) (node (lf 125909316706469) (lf 101164197216264) (lf 125909316706469) (lf 125909316706469)) (node (lf 3285391) (lf 882802290967740464) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 98965375156276) (lf 122052770775120) (lf 1204359)) (node (lf 12282355879) (lf 7379508371979579588652) (lf 12282355879) (lf 12282355879)) (node (lf 110514207752328) (lf 8043735289215570313288) (lf 110514207752328) (lf 110514207752328)) (node (lf 958549) (lf 8781559983183671934988) (lf 958549) (lf 958549))) (node (node (lf 81000834017453136398098442) (lf 1117018061242564708) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 100067638165556) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298487312) (lf 9372062998708729348180) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162391) (lf 828755799991205910) (lf 3162391) (lf 3162391))) (node (node (lf 46731190542357) (lf 128649974513688) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841239) (lf 954863182198341686) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244826) (lf 7453115184498247565320) (lf 122060489244826) (lf 122060489244826)) (node (lf 3547567) (lf 909817290051633188) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 8264961085922410414108) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 9150539925943575281722) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 7453376393276635529224) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3219847) (lf 104465953521726) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 900822189115768890) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275464) (lf 900814488306450476) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314800843) (lf 9150593976835685220424) (lf 129207314800843) (lf 129207314800843)) (node (lf 206716307144808) (lf 7305604288900155785236) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1187979) (lf 900805692213133336) (lf 1187979) (lf 1187979)) (node (lf 16174686383) (lf 7822320306140008218676) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530389) (lf 9372063002007264231514) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244321) (lf 909809595080851478) (lf 3244321) (lf 3244321))) (node (node (lf 1237015) (lf 981901273039798296) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 8412634131997808754742) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321375) (lf 675614717875765256) (lf 15101321375) (lf 15101321375)) (node (lf 3457357) (lf 7453376409769309945894) (lf 3457357) (lf 3457357))) (node (node (lf 6509797401) (lf 1026906483658850332) (lf 6509797401) (lf 6509797401)) (node (lf 97926681079912863791333380) (lf 139650460008506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13503584177088541573166) (lf 5682263784414951669772) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 98965375057944) (lf 12348883024) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 1105927) (lf 1138752) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 8633995055385167888428) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758972100) (lf 8634031101774372962380) (lf 13758972100) (lf 13758972100)) (node (lf 140204243271870) (lf 792714903646765076) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1140957193) (lf 837768490630152216) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 9150539922645040398388) (lf 12282388627) (lf 12282388627)) (node (lf 14967005335) (lf 9371999957110039068772) (lf 14967005335) (lf 14967005335)) (node (lf 3440941) (lf 118759605092378) (lf 3440941) (lf 3440941))) (node (node (lf 50031738724379) (lf 15301640216) (lf 50031738724379) (lf 50031738724379)) (node (lf 1417373) (lf 125356540198966) (lf 1417373) (lf 1417373)) (node (lf 1843422) (lf 7453232278088559411208) (lf 1843422) (lf 1843422)) (node (lf 3162463) (lf 7453340383171314171946) (lf 3162463) (lf 3162463))) (node (node (lf 12013838499) (lf 9150503880653881835548) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1144026463994478656) (lf 125907840311429) (lf 125907840311429)) (node (lf 1144046262788145326) (lf 7453160222693544607756) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 128652189450264) (lf 972888582937722942) (lf 128652189450264) (lf 128652189450264))))) (node (node (node (node (lf 155659) (lf 10470121500) (lf 909835983359918150) (lf 155659)) (node (lf 15369412773) (lf 9150611967044938924060) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874311) (lf 1144039658134208576) (lf 57729796874311) (lf 57729796874311)) (node (lf 811059) (lf 7453340366678639755276) (lf 811059) (lf 811059))) (node (node (lf 352267) (lf 14630838362) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8855464070661142249516) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 8855464092651374805076) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 8781559987581718446100) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 102258876825624) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 9371999930721760002100) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136904298930377) (lf 1071950177655177258) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440955) (lf 7453277329477995986980) (lf 3440955) (lf 3440955))) (node (node (lf 1946378253) (lf 810733699129049116) (lf 1946378253) (lf 1946378253)) (node (lf 140200551833759) (lf 7527172404258653405242) (lf 140200551833759) (lf 140200551833759)) (node (lf 125909249589412) (lf 7305766411889671651336) (lf 125909249589412) (lf 125909249589412)) (node (lf 3457393) (lf 909823887121399856) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335435) (lf 954862086377865268) (lf 1335435) (lf 1335435)) (node (lf 11208532105) (lf 98967589650476) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 8634031099575349706824) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 6272568606372032331796) (lf 8121147447) (lf 8121147447))) (node (node (lf 112710479093893) (lf 16643981323) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 7379535397975390371892) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 9150593986731289870426) (lf 14698586323) (lf 14698586323)) (node (lf 3293463) (lf 882806692101259286) (lf 3293463) (lf 3293463))) (node (node (lf 83418980732527781374738436) (lf 918844280247222296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 12214337590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034767) (lf 7305577260705321746440) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342661) (lf 8781559996377811468324) (lf 3342661) (lf 3342661))) (node (node (lf 6375596055) (lf 8855256896282189807644) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 8855419042361449857082) (lf 15235326147) (lf 15235326147)) (node (lf 131407411962027) (lf 891787499989942280) (lf 131407411962027) (lf 131407411962027)) (node (lf 3441021) (lf 118760410644548) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630814725) (lf 12482723851) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 1116987273641459756) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 9150611991234194735176) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16711876792) (lf 693635713455046676) (lf 16711876792) (lf 16711876792))) (node (node (lf 1695889) (lf 1026906483658555416) (lf 1695889) (lf 1695889)) (node (lf 1080961229026328720) (lf 109963242962996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118761551708308) (lf 9371972933313251541088) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162407) (lf 7305649328194964455450) (lf 3162407) (lf 3162407))) (node (node (lf 10256632915856673923078) (lf 1117009263874179096) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325099) (lf 8855392018564662329398) (lf 12819325099) (lf 12819325099)) (node (lf 17114587355) (lf 7010456377123196321800) (lf 17114587355) (lf 17114587355)) (node (lf 3244369) (lf 909818389563260966) (lf 3244369) (lf 3244369))) (node (node (lf 6509764625) (lf 1144000075715313692) (lf 6509764625) (lf 6509764625)) (node (lf 125907571876035) (lf 954873077803057216) (lf 125907571876035) (lf 125907571876035)) (node (lf 13503584176538449985582) (lf 6493920523659648335884) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 9060220952) (lf 7305793463174249873470) (lf 9060220952) (lf 9060220952)))) (node (node (node (lf 581639) (lf 139647305891904) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 8634031084182186917932) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758922892) (lf 8412724216084984234060) (lf 13758922892) (lf 13758922892)) (node (lf 3187075) (lf 909828289731313684) (lf 3187075) (lf 3187075))) (node (node (lf 139273) (lf 954862082686615576) (lf 139273) (lf 139273)) (node (lf 1482805) (lf 8634058110177997701172) (lf 1482805) (lf 1482805)) (node (lf 16577519767) (lf 131957099724906) (lf 16577519767) (lf 16577519767)) (node (lf 3178801) (lf 7305793443383040573466) (lf 3178801) (lf 3178801))) (node (node (lf 85232590957989897410068490) (lf 16643981336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244511) (lf 128655075131446) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772459235) (lf 6494019600652427411464) (lf 15772459235) (lf 15772459235)) (node (lf 3408225) (lf 909820588586516522) (lf 3408225) (lf 3408225))) (node (node (lf 15235080355) (lf 9150539909450900865052) (lf 15235080355) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 1117009263874179136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856913457) (lf 7231817308207136849932) (lf 62129856913457) (lf 62129856913457)) (node (lf 139647037456408) (lf 104460584615998) (lf 139647037456408) (lf 139647037456408))))) (node (node (node (node (lf 548883) (lf 1144000076588236828) (lf 118760544206918) (lf 548883)) (node (lf 125906229436549) (lf 136349911810076) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 17046683712) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023635) (lf 882782499758440460) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 1117012563684425818) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 139649520484396) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 131955623329876) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293453) (lf 1071938082557263892) (lf 3293453) (lf 3293453))) (node (node (lf 10403111059) (lf 12482723864) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 7379535399074901999670) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 5534653800828964536328) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211583) (lf 101166076264484) (lf 3211583) (lf 3211583))) (node (node (lf 10537361549) (lf 8264952078723155656732) (lf 10537361549) (lf 10537361549)) (node (lf 1144019321196232862) (lf 8855337977568157040698) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738633) (lf 8191210127429340741640) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375481) (lf 8781560002974881234992) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597603) (lf 12080734260) (lf 1597603) (lf 1597603)) (node (lf 12416589989) (lf 8043600165833586163756) (lf 12416589989) (lf 12416589989)) (node (lf 99740291179273090748661770) (lf 8412697192288196706376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130743) (lf 7453160227091591118868) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046280383705464964) (lf 1117021359777448042) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622125) (lf 954862082686713908) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 9150612001129799385178) (lf 1728707) (lf 1728707)) (node (lf 3244315) (lf 999900282413105174) (lf 3244315) (lf 3244315))) (node (node (lf 117110136348821) (lf 1026930672914726936) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 7822320307239519846454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756454942) (lf 666607518621007880) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260743) (lf 118758262505508) (lf 3260743) (lf 3260743))) (node (node (lf 14966579355) (lf 8043618171436002656284) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 123157785346106) (lf 14161633475) (lf 14161633475)) (node (lf 130857656139946) (lf 909801898499457032) (lf 130857656139946) (lf 130857656139946)) (node (lf 3359103) (lf 118760544862278) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221568645) (lf 1144016569262653498) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 8265042159511796252716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 139651399532616) (lf 44535388921925) (lf 44535388921925)) (node (lf 1720444884563640414) (lf 738671709728833556) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302663) (lf 1144000075715018776) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 8412634130898297126964) (lf 3959873587) (lf 3959873587)) (node (lf 14564352199) (lf 139653010145376) (lf 14564352199) (lf 14564352199)) (node (lf 3309863) (lf 7305676349792728727578) (lf 3309863) (lf 3309863))) (node (node (lf 12282159251) (lf 1080983764853276696) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276699) (lf 119858981978166) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587343) (lf 693629114774667272) (lf 17114587343) (lf 17114587343)) (node (lf 3424597) (lf 8781559997477323096102) (lf 3424597) (lf 3424597))) (node (node (lf 10625756967207314882576) (lf 8412616103305648078876) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 117111747322053) (lf 13422362688) (lf 117111747322053) (lf 117111747322053)) (node (lf 140203907735759) (lf 7305577262904345001996) (lf 140203907735759) (lf 140203907735759)) (node (lf 112159514787864) (lf 8781532989073698357310) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 1630343) (lf 1117002667811340360) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458380) (lf 8412697176895033917484) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6376005711) (lf 9150611993433217990732) (lf 6376005711) (lf 6376005711)) (node (lf 3416479) (lf 7453340371076686266388) (lf 3416479) (lf 3416479))) (node (node (lf 663569) (lf 12080021528) (lf 663569) (lf 663569)) (node (lf 1387172460461588500) (lf 8412724202890844700724) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1108004269683425430) (lf 139654620758136) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3375413) (lf 7453376403172240179226) (lf 3375413) (lf 3375413))) (node (node (lf 120407060603027) (lf 1144042956669141016) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956063) (lf 9150639002936354357302) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772442787) (lf 7453250292487068925960) (lf 15772442787) (lf 15772442787)) (node (lf 3457381) (lf 8781559999676346351658) (lf 3457381) (lf 3457381))) (node (node (lf 1351717) (lf 119857237147676) (lf 1351717) (lf 1351717)) (node (lf 12027628456416746422278) (lf 14630469696) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1657386792662138928) (lf 7453223273088327909388) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 810733698323546123) (lf 1071961172301643838) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 1138821) (lf 11543863340) (lf 111057654382666) (lf 1138821)) (node (lf 1324083581831888902) (lf 9150666010240467468316) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 110514274869385) (lf 1144050653250650176) (lf 110514274869385) (lf 110514274869385)) (node (lf 1728691) (lf 909804095912099852) (lf 1728691) (lf 1728691))) (node (node (lf 42334217805837) (lf 1117015862219309152) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 819754092523339828) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 9150639019429028773972) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260687) (lf 7453178242589612261398) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 116553870213144) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 8412553067204515938358) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 6493884492663606050824) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375425) (lf 882795693897973796) (lf 3375425) (lf 3375425))) (node (node (lf 253979) (lf 9150395794262824747036) (lf 253979) (lf 253979)) (node (lf 175926223028272) (lf 8855355991966666555450) (lf 175926223028272) (lf 175926223028272)) (node (lf 1621361844068098120) (lf 7453367386077380771848) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473785) (lf 909831590682116158) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409359877) (lf 900819990092513334) (lf 1409359877) (lf 1409359877)) (node (lf 828759099600830600) (lf 837764092986343468) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410416455883) (lf 9150566955237920948296) (lf 120410416455883) (lf 120410416455883)) (node (lf 2039929) (lf 6272586620770541846548) (lf 2039929) (lf 2039929))) (node (node (lf 385035) (lf 810733698323546136) (lf 385035) (lf 385035)) (node (lf 11216124826914795126800) (lf 12080119860) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531287650685304900) (lf 136354072559706) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3490077) (lf 891795196571336726) (lf 3490077) (lf 3490077))) (node (node (lf 954862087519248530) (lf 954875276826345496) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136351858475188) (lf 109963377180726) (lf 136351858475188) (lf 136351858475188)) (node (lf 123710025195727) (lf 7305586267904576503816) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244363) (lf 118759605190694) (lf 3244363) (lf 3244363))) (node (node (lf 999903581552459926) (lf 900805692213428252) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 8855464078357723643962) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 74773770665992) (lf 1957999) (lf 1957999)) (node (lf 3539327) (lf 999910180299456586) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074183301) (lf 119856096297024) (lf 11074183301) (lf 11074183301)) (node (lf 129205167022243) (lf 9150485875051465343020) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104516) (lf 9150666034429723279432) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140204310388959) (lf 7453250299084138692628) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1695903) (lf 1008900880973791256) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 8265096207105371308084) (lf 12148170915) (lf 12148170915)) (node (lf 16577667271) (lf 136354743648356) (lf 16577667271) (lf 16577667271)) (node (lf 3244331) (lf 855785094605422618) (lf 3244331) (lf 3244331))) (node (node (lf 13745439023113) (lf 15033171992) (lf 13745439023113) (lf 13745439023113)) (node (lf 1532077) (lf 8412724203990356328502) (lf 1532077) (lf 1532077)) (node (lf 6510338129) (lf 6272640657369000624136) (lf 6510338129) (lf 6510338129)) (node (lf 3359067) (lf 792726999885283370) (lf 3359067) (lf 3359067))) (node (node (lf 2885984291) (lf 8265060165114212745244) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 1008918473160097856) (lf 117111478853765) (lf 117111478853765)) (node (lf 1144046262788374734) (lf 8191020978444014092300) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 125353654517784) (lf 8191246185913173721150) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 9740205138888510980100) (lf 1053954472319729740) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234469) (lf 9150566939844758159404) (lf 11611234469) (lf 11611234469)) (node (lf 7449731147) (lf 9372062994310682837068) (lf 7449731147) (lf 7449731147)) (node (lf 3547567) (lf 882786897804951572) (lf 3547567) (lf 3547567))) (node (node (lf 11879456905) (lf 100059853537304) (lf 11879456905) (lf 11879456905)) (node (lf 12416622741) (lf 9371954894725486215220) (lf 12416622741) (lf 12416622741)) (node (lf 14564368585) (lf 909801899371872264) (lf 14564368585) (lf 14564368585)) (node (lf 3506485) (lf 972888580521803802) (lf 3506485) (lf 3506485))) (node (node (lf 120409073868947) (lf 774704902110019612) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251527134608588390430) (lf 900822184887844922) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13134604255219359170628) (lf 855785093397463048) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3359083) (lf 909828291610361904) (lf 3359083) (lf 3359083))) (node (node (lf 10773348927598900822020) (lf 8412724189696705167388) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512067) (lf 1026943867054456896) (lf 13490512067) (lf 13490512067)) (node (lf 16175186096) (lf 7453250294686092181516) (lf 16175186096) (lf 16175186096)) (node (lf 85771235622940) (lf 909834882237677636) (lf 85771235622940) (lf 85771235622940)))))) (node (node (node (node (node (lf 155653) (lf 1008892087766876188) (lf 909835981749305414) (lf 155653)) (node (lf 12148121765) (lf 9371954881531346681884) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 15301640256) (lf 44535120453701) (lf 44535120453701)) (node (lf 974931) (lf 909828289194442764) (lf 974931) (lf 974931))) (node (node (lf 1138699) (lf 1080980468130512980) (lf 1138699) (lf 1138699)) (node (lf 11611185293) (lf 9150593961442522431532) (lf 11611185293) (lf 11611185293)) (node (lf 14966972619) (lf 9150593983432754987092) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 972888580119150612) (lf 3260681) (lf 3260681))) (node (node (lf 1812127763) (lf 1080963973643681816) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 131953475846196) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622493385) (lf 909818392046288934) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522871) (lf 7453232293481722200100) (lf 3522871) (lf 3522871))) (node (node (lf 8043618172539877081226) (lf 8633850931400998748188) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866543) (lf 12482773050) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369781444) (lf 118759604944904) (lf 15369781444) (lf 15369781444)) (node (lf 3309935) (lf 7453376415266868084784) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335431) (lf 900818886352863239) (lf 130856380121192) (lf 1335431)) (node (lf 819750800901554310) (lf 8043591158634331406380) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972888033719779464) (lf 8265096218100487585864) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 958517) (lf 76972793921548) (lf 958517) (lf 958517))) (node (node (lf 112709673787525) (lf 15704342539) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452199) (lf 8855256909476329340980) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 8412724223781565628506) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211543) (lf 7453250300183650320406) (lf 3211543) (lf 3211543))) (node (node (lf 46732801155093) (lf 131948912050200) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 981884780365217846) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410617757850) (lf 5534689829625983565832) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178821) (lf 972888581192892452) (lf 3178821) (lf 3178821))) (node (node (lf 4228112411) (lf 8412535038512355262492) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 9371900854828492554298) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545428901930) (lf 891787498379329544) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375485) (lf 1071961177267748926) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630618117) (lf 918836587893719098) (lf 4630618117) (lf 4630618117)) (node (lf 101166882259080) (lf 1008900880973955116) (lf 101166882259080) (lf 101166882259080)) (node (lf 129207314768067) (lf 125357748158536) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712122584) (lf 7453178241490100633620) (lf 16712122584) (lf 16712122584))) (node (node (lf 1187975) (lf 954848888546885656) (lf 1187975) (lf 1187975)) (node (lf 16174686381) (lf 8043681235024925491252) (lf 16174686381) (lf 16174686381)) (node (lf 117112149942421) (lf 125359358771296) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277089) (lf 8781559988681230073878) (lf 3277089) (lf 3277089))) (node (node (lf 30238650343447) (lf 1008922871206674456) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414164371814563866) (lf 112162400469046) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140202833862863) (lf 6125012661583527231496) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490125) (lf 891803991053746214) (lf 3490125) (lf 3490125))) (node (node (lf 4362313745) (lf 10469507100) (lf 4362313745) (lf 4362313745)) (node (lf 97926681115943860034904068) (lf 9150639005135377612858) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13503521126143666798638) (lf 6051198665889813790732) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 100064886702104) (lf 122060287705182) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 73735) (lf 128652189450304) (lf 73735) (lf 73735)) (node (lf 8633913991695749628042) (lf 9150503889449974857772) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713499443340) (lf 8855392030659290234956) (lf 112713499443340) (lf 112713499443340)) (node (lf 140204243140798) (lf 792714905257377812) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 139277) (lf 98960341893144) (lf 139277) (lf 139277)) (node (lf 12550824099) (lf 9371900851529957670964) (lf 12550824099) (lf 12550824099)) (node (lf 16577716423) (lf 9150666049822886068324) (lf 16577716423) (lf 16577716423)) (node (lf 3457325) (lf 101165405372442) (lf 3457325) (lf 3457325))) (node (node (lf 85231410240267290920763402) (lf 1117018059967332376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102266662387868) (lf 8855464076158700388406) (lf 102266662387868) (lf 102266662387868)) (node (lf 1843416) (lf 747672310303211528) (lf 1843416) (lf 1843416)) (node (lf 3277151) (lf 8781505956480817807402) (lf 3277151) (lf 3277151))) (node (node (lf 15235063971) (lf 8265096193911231774748) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 981901273039798336) (lf 125908377182341) (lf 125908377182341)) (node (lf 1144045712696787118) (lf 6272586616372495335436) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 131950724382744) (lf 8191264200311683235902) (lf 131950724382744) (lf 131950724382744))))) (node (node (node (node (lf 286731) (lf 1053928084040663068) (lf 118760544010310) (lf 286731)) (node (lf 15369281669) (lf 9371972895929856196636) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 15704342592) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 8781505939988143390732) (lf 679987) (lf 679987))) (node (node (lf 614411) (lf 14630871130) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 9150611975841031946284) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 9150611997831264501844) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 118757188567060) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 900822184887795736) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 9150666023434607001652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454554312) (lf 111063023394890) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3473723) (lf 792723701350400036) (lf 3473723) (lf 3473723))) (node (node (lf 15944730714125) (lf 7379508363183486566428) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 7822320309438543102010) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369535652) (lf 7453340364479616499720) (lf 15369535652) (lf 15369535652)) (node (lf 3482023) (lf 972888581998198832) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 981883684142137396) (lf 1597579) (lf 1597579)) (node (lf 12416589991) (lf 8633886968994110799916) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 8855392028460266979400) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800631) (lf 828744804740546580) (lf 8523800631) (lf 8523800631))) (node (node (lf 112711552966797) (lf 16644137080) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 102266661453876) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 9371954915616207143002) (lf 14295916739) (lf 14295916739)) (node (lf 3326231) (lf 909828289865531414) (lf 3326231) (lf 3326231))) (node (node (lf 117108525670547) (lf 954873077803057176) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 1053942375476887606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 7453151213295266594824) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162439) (lf 118758262308900) (lf 3162439) (lf 3162439))) (node (node (lf 6375858207) (lf 9371765730346996776988) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 9150566947541339553850) (lf 13624729795) (lf 13624729795)) (node (lf 131407411765419) (lf 909801896888844296) (lf 131407411765419) (lf 131407411765419)) (node (lf 3473789) (lf 107764488405060) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9463472261) (lf 12483387450) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 1144008871808335916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 128656283091016) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3113076) (lf 828752501322055700) (lf 3113076) (lf 3113076))) (node (node (lf 1302667) (lf 10469212184) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 8855337974269622157364) (lf 1466419) (lf 1466419)) (node (lf 117112082825364) (lf 128657893703776) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211559) (lf 7453223280784909303834) (lf 3211559) (lf 3211559))) (node (node (lf 10256632915856606773254) (lf 1144030862041055256) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325083) (lf 9371900852629469298742) (lf 12819325083) (lf 12819325083)) (node (lf 14967070879) (lf 7231817306008113594376) (lf 14967070879) (lf 14967070879)) (node (lf 3342673) (lf 972888581327110182) (lf 3342673) (lf 3342673))) (node (node (lf 6510092313) (lf 7822320292945868685340) (lf 6510092313) (lf 6510092313)) (node (lf 117111747289283) (lf 981894675969933376) (lf 117111747289283) (lf 117111747289283)) (node (lf 140203907735787) (lf 828743704692031500) (lf 140203907735787) (lf 140203907735787)) (node (lf 9328656408) (lf 882809985938522174) (lf 9328656408) (lf 9328656408)))) (node (node (node (lf 1122439) (lf 13422878792) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 8855392013067104190508) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 9150593979034708475980) (lf 1695823) (lf 1695823)) (node (lf 3195139) (lf 101165002522644) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 981883680853491736) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461703204) (lf 8855419039062914973748) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1108007568621060294) (lf 136355146301546) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3211569) (lf 7453367395972985421850) (lf 3211569) (lf 3211569))) (node (node (lf 87421711769747) (lf 17046683672) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956091) (lf 131953610063926) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 828755799051681800) (lf 15369789635) (lf 15369789635)) (node (lf 3514795) (lf 972888581595545642) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 9371900838335818137628) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 1144030862041055296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856716849) (lf 7305604284502109274124) (lf 62129856716849) (lf 62129856716849)) (node (lf 139647305891864) (lf 1071961172301447230) (lf 139647305891864) (lf 139647305891864))))) (node (node (node (node (lf 548899) (lf 94567328645164) (lf 999907975907491910) (lf 548899)) (node (lf 8412526040113556504708) (lf 139648446742556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 1117021358502264896) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023603) (lf 7453376395475658784780) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 15033491552) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 9371999926323713490988) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 136353669906516) (lf 62128917192783) (lf 62128917192783)) (node (lf 3162383) (lf 118757188763668) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 1116994970222805016) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 7822257256844736544822) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275530) (lf 5682227753418909384712) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277119) (lf 7453340379872779288612) (lf 3277119) (lf 3277119))) (node (node (lf 10537312397) (lf 8412526031313100505116) (lf 10537312397) (lf 10537312397)) (node (lf 1144019320927797406) (lf 9150485882748046737466) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 66528037642313) (lf 855758702970912776) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408249) (lf 96764003221552) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7158066364012550996100) (lf 1053941278180196404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879620745) (lf 8264961094718503436332) (lf 11879620745) (lf 11879620745)) (node (lf 99740291233317385855918090) (lf 119860189937736) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2089207) (lf 675621313334919188) (lf 2089207) (lf 2089207))) (node (node (lf 7527046286980976582794) (lf 1117024658312331376) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 981883680853590068) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 9371972930014716657754) (lf 1728659) (lf 1728659)) (node (lf 3277083) (lf 7453340372176197894166) (lf 3277083) (lf 3277083))) (node (node (lf 117110136283269) (lf 13422362648) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 8043681236124437119030) (lf 12416639157) (lf 12416639157)) (node (lf 12913288357932668928030) (lf 6272568599774962565128) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293511) (lf 7453250308979743342630) (lf 3293511) (lf 3293511))) (node (node (lf 12819095703) (lf 8264979100320919928860) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 9150593969139103825978) (lf 15235375299) (lf 15235375299)) (node (lf 130857655943338) (lf 8781559980984648679432) (lf 130857655943338) (lf 130857655943338)) (node (lf 3383707) (lf 108864000032838) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 109960223064128) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 8412616112101741101100) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 8855491107652069310536) (lf 44535388921869) (lf 44535388921869)) (node (lf 1720444884563640382) (lf 7453232284685629177876) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1433735) (lf 819749693805658136) (lf 1433735) (lf 1433735)) (node (lf 3959840787) (lf 112162266251316) (lf 3959840787) (lf 3959840787)) (node (lf 14564352151) (lf 9150666047623862812768) (lf 14564352151) (lf 14564352151)) (node (lf 3326247) (lf 7453250302382673575962) (lf 3326247) (lf 3326247))) (node (node (lf 12282224791) (lf 1117012562409111576) (lf 12282224791) (lf 12282224791)) (node (lf 105015911211163) (lf 8855419040162426601526) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587295) (lf 693629116385280008) (lf 17114587295) (lf 17114587295)) (node (lf 3473749) (lf 91266445082662) (lf 3473749) (lf 3473749))) (node (node (lf 10625756967207314849808) (lf 109961632350236) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 125907840344261) (lf 1080973869248479296) (lf 125907840344261) (lf 125907840344261)) (node (lf 140203907735727) (lf 7453151215494289850380) (lf 140203907735727) (lf 140203907735727)) (node (lf 116557561364504) (lf 7453376422963449479230) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1122313) (lf 1117002666804314123) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 119858310889516) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 9371972922318135263308) (lf 7449747535) (lf 7449747535)) (node (lf 3449251) (lf 855765298430066708) (lf 3449251) (lf 3449251))) (node (node (lf 5436219409) (lf 1116991671687872536) (lf 5436219409) (lf 5436219409)) (node (lf 12148170917) (lf 123157382692916) (lf 12148170917) (lf 12148170917)) (node (lf 1108007568620961942) (lf 9150666053121420951658) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3391797) (lf 891797393983979546) (lf 3391797) (lf 3391797))) (node (node (lf 120409073885339) (lf 1117024657037197336) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216705591) (lf 9150666024534118629430) (lf 69823216705591) (lf 69823216705591)) (node (lf 1053967672365564066) (lf 765686708812726280) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3228009) (lf 999892582073499690) (lf 3228009) (lf 3228009))) (node (node (lf 55528894341157) (lf 8634058096983858167836) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027628456416746422278) (lf 1080983764853276736) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1974510) (lf 738667311682322444) (lf 1974510) (lf 1974510)) (node (lf 810733704162213916) (lf 7453376426261984362564) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1204357) (lf 1053936880133685292) (lf 999917878088810570) (lf 1204357)) (node (lf 1324087980348203014) (lf 9372026939125384740892) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 119310502125705) (lf 112163608428616) (lf 119310502125705) (lf 119310502125705)) (node (lf 135255098540210) (lf 972888579582279692) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 80999653353768227677749252) (lf 15301640199) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 7379517383576880857140) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 9371999948313946046548) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293455) (lf 828752501456273430) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 119852807749656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 102266795671606) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 828739306377019400) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408193) (lf 891802891542118436) (lf 3408193) (lf 3408193))) (node (node (lf 253975) (lf 9371756723147742019612) (lf 253975) (lf 253975)) (node (lf 1597507) (lf 9150503897146556252218) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 882780299124572168) (lf 1925227) (lf 1925227)) (node (lf 3506553) (lf 104465953325118) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483101701) (lf 12214951990) (lf 2483101701) (lf 2483101701)) (node (lf 101166882275492) (lf 7379535393577343860780) (lf 101166882275492) (lf 101166882275492)) (node (lf 129206509478091) (lf 9371927884122838220872) (lf 129206509478091) (lf 129206509478091)) (node (lf 1693419988264583272) (lf 828747003763834900) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 385055) (lf 819740897712504856) (lf 385055) (lf 385055)) (node (lf 11216124835161333678096) (lf 1116991671687970868) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531287650685304852) (lf 139652607492186) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3522845) (lf 909809593470238742) (lf 3522845) (lf 3522845))) (node (node (lf 954862087049461892) (lf 1008918473160097816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 8855337975369133785142) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 7453160220494521352200) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293515) (lf 7453340380972290916390) (lf 3293515) (lf 3293515))) (node (node (lf 4362330141) (lf 954848888547180572) (lf 4362330141) (lf 4362330141)) (node (lf 55530505183301) (lf 9150611983537613340730) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826572574827) (lf 118756383457288) (lf 69826572574827) (lf 69826572574827)) (node (lf 85770966892568) (lf 111063023288394) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 13221666949) (lf 125353654517824) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 9371846803936382615596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 9372026963314640552008) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140204310388927) (lf 765693305882492948) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1695919) (lf 11543085080) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 8412670159695316156468) (lf 12148170899) (lf 12148170899)) (node (lf 14564253847) (lf 139653278580836) (lf 14564253847) (lf 14564253847)) (node (lf 3260715) (lf 882806692369694746) (lf 3260715) (lf 3260715))) (node (node (lf 1677910025) (lf 1080987063388209176) (lf 1677910025) (lf 1677910025)) (node (lf 1532061) (lf 123157516910646) (lf 1532061) (lf 1532061)) (node (lf 193520556818512) (lf 6494001586253917896712) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391835) (lf 909828291207708714) (lf 3391835) (lf 3391835))) (node (node (lf 2886000675) (lf 112160655638556) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 1026932871938015296) (lf 125907571875973) (lf 125907571875973)) (node (lf 1144046262788374702) (lf 666609717644263436) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 1105944) (lf 891817186803892286) (lf 1105944) (lf 1105944)))) (node (node (node (lf 9740205143287027277830) (lf 1117004867103031372) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611234445) (lf 9371927868729675431980) (lf 11611234445) (lf 11611234445)) (node (lf 6375989319) (lf 8265123246295321624660) (lf 6375989319) (lf 6375989319)) (node (lf 3383707) (lf 7453376399873705295892) (lf 3383707) (lf 3383707))) (node (node (lf 96766755176584) (lf 900819985864507416) (lf 96766755176584) (lf 96766755176584)) (node (lf 101716973625493) (lf 125356405981236) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885013) (lf 666609718516678668) (lf 16711885013) (lf 16711885013)) (node (lf 3522869) (lf 8191264180520473935898) (lf 3522869) (lf 3522869))) (node (node (lf 6862900449933387776138) (lf 7379472334386467536924) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251522628260181950494) (lf 954865381221597242) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13134604255219359170596) (lf 882806691161735176) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3457387) (lf 7453340386469849055280) (lf 3457387) (lf 3457387))) (node (node (lf 12148056227) (lf 123155772080156) (lf 12148056227) (lf 12148056227)) (node (lf 13893181639) (lf 15033172032) (lf 13893181639) (lf 13893181639)) (node (lf 1974448) (lf 765688909446594572) (lf 1974448) (lf 1974448)) (node (lf 900805696709787676) (lf 909834883848290372) (lf 900805696709787676) (lf 900805696709787676)))))) (node (node (node (node (node (lf 286725) (lf 1026906486276390940) (lf 972888583474593862) (lf 286725)) (node (lf 15369347237) (lf 125354795368476) (lf 15369347237) (lf 15369347237)) (node (lf 57729259987013) (lf 1053967664244621376) (lf 57729259987013) (lf 57729259987013)) (node (lf 974899) (lf 101164465651724) (lf 974899) (lf 974899))) (node (node (lf 106507) (lf 1008926169741606919) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 9371954890327439704108) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 125358553464916) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 8191264177221939052564) (lf 3293449) (lf 3293449))) (node (node (lf 5570224147) (lf 1116992771199516696) (lf 5570224147) (lf 5570224147)) (node (lf 34638307581975) (lf 136351522422836) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 855777395541000234) (lf 136904298930389) (lf 136904298930389)) (node (lf 3359035) (lf 7453250307880231714852) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 6715425576528734748700) (lf 1286173) (lf 1286173)) (node (lf 140200551866527) (lf 1053944574500143162) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369781412) (lf 999900281473581064) (lf 15369781412) (lf 15369781412)) (node (lf 3342703) (lf 891809488611885104) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597575) (lf 900818890580885556) (lf 1597575) (lf 1597575)) (node (lf 11879637157) (lf 8264952087519248678956) (lf 11879637157) (lf 11879637157)) (node (lf 118760746303624) (lf 8412670170690432434248) (lf 118760746303624) (lf 118760746303624)) (node (lf 2023543) (lf 118756651892748) (lf 2023543) (lf 2023543))) (node (node (lf 112710479126669) (lf 15704612970) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 9371765743541136310324) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 123159932829786) (lf 6107603027) (lf 6107603027)) (node (lf 3227927) (lf 7453277321781414592534) (lf 3227927) (lf 3227927))) (node (node (lf 46732801187861) (lf 136347495432216) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 1008906378532094006) (lf 135802505322663) (lf 135802505322663)) (node (lf 999919527894007962) (lf 5682263782215928414216) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195205) (lf 8191264186018032074788) (lf 3195205) (lf 3195205))) (node (node (lf 6375596059) (lf 100066027552796) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 8265123232001670463546) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 972886380290555912) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391869) (lf 891820490707484740) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483200005) (lf 981886982677020730) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 1026915279751872556) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 8634103157169387765832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712122552) (lf 693635711844433940) (lf 16712122552) (lf 16712122552))) (node (node (lf 1302673) (lf 981870486713761816) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 8265042163909842763828) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 8634103170363527299168) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195173) (lf 82470352060438) (lf 3195173) (lf 3195173))) (node (node (lf 84022336846697872777953286) (lf 1026937269984591896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414162721943142426) (lf 8043735279319965663286) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202833862815) (lf 6272586614173472079880) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178833) (lf 8191246172719034187814) (lf 3178833) (lf 3178833))) (node (node (lf 6510092317) (lf 1080949679992602652) (lf 6510092317) (lf 6510092317)) (node (lf 112713432342723) (lf 9150666026733141884986) (lf 112713432342723) (lf 112713432342723)) (node (lf 110621361578709332567638062) (lf 6124985642184786214924) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 102263641554968) (lf 14497022056) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 188423) (lf 131950724382784) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 8412670155297269645356) (lf 1417261) (lf 1417261)) (node (lf 13758972044) (lf 9150539935839179931724) (lf 13758972044) (lf 13758972044)) (node (lf 140203706269886) (lf 855785094202769428) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 3288473613) (lf 900818886352863256) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 8412697181293080428596) (lf 12550824083) (lf 12550824083)) (node (lf 14966907031) (lf 9372026978707803340900) (lf 14966907031) (lf 14966907031)) (node (lf 3506477) (lf 7305766421785276301338) (lf 3506477) (lf 3506477))) (node (node (lf 85232590831888008332066826) (lf 1144039658134208536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 9150611981338590085174) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 747672311913824264) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 7453376411968333201450) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 8412670146501176623132) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 1008922871206674496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1974385) (lf 828747003226963980) (lf 1974385) (lf 1974385)) (node (lf 136348502523928) (lf 909831585313407038) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 548875) (lf 1080949681804935196) (lf 999907975236288582) (lf 548875)) (node (lf 125906229502117) (lf 128653330300956) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 16107044928) (lf 57729259986953) (lf 57729259986953)) (node (lf 13651122103079349665842) (lf 7305793435686459179020) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1155211) (lf 1053962168901124186) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 131952938975276) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412365) (lf 9371972926716181774420) (lf 53331750412365) (lf 53331750412365)) (node (lf 3244301) (lf 999880487445594132) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 954865381221548056) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 9372062981116543303732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 1071961172771455038) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 882806693040783396) (lf 3506491) (lf 3506491))) (node (node (lf 1946329101) (lf 7527082315773431414812) (lf 1946329101) (lf 1946329101)) (node (lf 1144019321196298414) (lf 8043681238323460374586) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 66528037642341) (lf 855758701360300040) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359091) (lf 8191264192615101841456) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335443) (lf 12080021511) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 6863008545114027376684) (lf 11879637129) (lf 11879637129)) (node (lf 58829979639883) (lf 9150539933640156676168) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114800375) (lf 7010438369321756573716) (lf 17114800375) (lf 17114800375))) (node (node (lf 6346382602072256233604) (lf 17046683659) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 900818886352961588) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 125358956118106) (lf 14295916691) (lf 14295916691)) (node (lf 3162395) (lf 101165136740374) (lf 3162395) (lf 3162395))) (node (node (lf 117110136283283) (lf 981894675969933336) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 1080963973643763766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701903) (lf 666607517010395144) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211591) (lf 90166933454884) (lf 3211591) (lf 3211591))) (node (node (lf 10671579287) (lf 837755296893321244) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 9371927876426256826426) (lf 14161600707) (lf 14161600707)) (node (lf 129207851638955) (lf 972888579313844232) (lf 129207851638955) (lf 129207851638955)) (node (lf 3506557) (lf 909835988728627270) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10000343173) (lf 1053944576715079738) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 7822320301741961707564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 131954818023496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2089087) (lf 7453223277486374420500) (lf 2089087) (lf 2089087))) (node (node (lf 1433739) (lf 1080949679992307736) (lf 1433739) (lf 1433739)) (node (lf 3691421747) (lf 9150485879449511854132) (lf 3691421747) (lf 3691421747)) (node (lf 118761551593620) (lf 131956428636256) (lf 118761551593620) (lf 118761551593620)) (node (lf 3227943) (lf 7305658335394219212826) (lf 3227943) (lf 3227943))) (node (node (lf 100615985488019) (lf 1008926169741606936) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824107) (lf 8265123229802647207990) (lf 12550824107) (lf 12550824107)) (node (lf 140202699612367) (lf 7305604282303086018568) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375445) (lf 8191264187117543702566) (lf 3375445) (lf 3375445))) (node (node (lf 10625612833327407104016) (lf 8043681221830785957916) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 125907840311491) (lf 1008916274136809536) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507192090831) (lf 7010429357724455305228) (lf 132507192090831) (lf 132507192090831)) (node (lf 109960223064088) (lf 972885284402790462) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 1237127) (lf 13422911560) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 9150539918246993887276) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 125358016593996) (lf 5436465227) (lf 5436465227)) (node (lf 3252619) (lf 118759605043220) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 1008905279020367896) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461703188) (lf 9150566944242804670516) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999917878626533526) (lf 136355548954736) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3244337) (lf 882790194729222170) (lf 3244337) (lf 3244337))) (node (node (lf 120407194837147) (lf 1080992560946429976) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356211759) (lf 136351656640566) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789603) (lf 7010528434717234380808) (lf 15369789603) (lf 15369789603)) (node (lf 3391845) (lf 8191264189316566958122) (lf 3391845) (lf 3391845))) (node (node (lf 15235113123) (lf 8265123215508996046876) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 1008926169741606976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454063665) (lf 7453178237092054122508) (lf 62129454063665) (lf 62129454063665)) (node (lf 774704907143184412) (lf 999917877283504190) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879286095626284) (lf 118760812445770) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 9150638988642703196188) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1144042956669141056) (lf 57729796874249) (lf 57729796874249)) (node (lf 1859795) (lf 891789697402585100) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 15033171979) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 9150666019036560490540) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 139652204838996) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211535) (lf 7010456384819777716246) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 1144016568389681176) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 8043618185729653817398) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275482) (lf 6124949611188743929864) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309887) (lf 7305793448880598712356) (lf 3309887) (lf 3309887))) (node (node (lf 86321998758028) (lf 98966515908636) (lf 86321998758028) (lf 86321998758028)) (node (lf 9371806279240076607646) (lf 9371846811632964010042) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1621361844068098148) (lf 8781505937789120135176) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3424633) (lf 118759067811888) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1089541) (lf 837769595577647158) (lf 1089541) (lf 1089541)) (node (lf 12416491657) (lf 100067101294636) (lf 12416491657) (lf 12416491657)) (node (lf 99740291233317385788735498) (lf 8634058121173113978952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114783927) (lf 972859992816402452) (lf 17114783927) (lf 17114783927))) (node (node (lf 7527046286980775231620) (lf 1144050654123114616) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446929) (lf 1008905279020466228) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569923) (lf 128657491050586) (lf 14698569923) (lf 14698569923)) (node (lf 3293467) (lf 7453376400973216923670) (lf 3293467) (lf 3293467))) (node (node (lf 810733704834072708) (lf 1080973869248479256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711622839) (lf 8265042165009354391606) (lf 16711622839) (lf 16711622839)) (node (lf 12913288357382577569822) (lf 6493929528659879837704) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3342663) (lf 7453277330577507614758) (lf 3342663) (lf 3342663))) (node (node (lf 14966579351) (lf 8855274910680699322396) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 9371954898024021098554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129207784521898) (lf 118756383260680) (lf 129207784521898) (lf 129207784521898)) (node (lf 3408255) (lf 111063023091786) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074117765) (lf 109960491499584) (lf 11074117765) (lf 11074117765)) (node (lf 102816082649251) (lf 109962706092076) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 9150639012831959007304) (lf 42336231399437) (lf 42336231399437)) (node (lf 1720444884563509310) (lf 747678907372978196) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1695879) (lf 94562295316504) (lf 1695879) (lf 1695879)) (node (lf 12282405043) (lf 8633995059783214399540) (lf 12282405043) (lf 12282405043)) (node (lf 14967054535) (lf 9372063005305799114848) (lf 14967054535) (lf 14967054535)) (node (lf 3162411) (lf 765696604417376282) (lf 3162411) (lf 3162411))) (node (node (lf 819742003734659206) (lf 1144034160575987736) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855786745484361882) (lf 9150566945342316298294) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9371954918371161129118) (lf 828752500516749320) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490133) (lf 118758396723238) (lf 3490133) (lf 3490133))) (node (node (lf 1335331) (lf 8855337961075482624028) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 1117002666804314176) (lf 112713432342661) (lf 112713432342661)) (node (lf 140203773485263) (lf 666609716033650700) (lf 140203773485263) (lf 140203773485263)) (node (lf 119856096296984) (lf 891817185193279550) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 9739988966106397196292) (lf 1117002668079775816) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351106279510409228) (lf 8634058105779951190060) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 128656551526476) (lf 5302214727) (lf 5302214727)) (node (lf 3482023) (lf 8191210134026410508308) (lf 3482023) (lf 3482023))) (node (node (lf 9731940489) (lf 1144013269854748696) (lf 9731940489) (lf 9731940489)) (node (lf 12148170901) (lf 8634085131775761973300) (lf 12148170901) (lf 12148170901)) (node (lf 1108007568218308758) (lf 9372063010803357253738) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3424565) (lf 8191246166121964421146) (lf 3424565) (lf 3424565))) (node (node (lf 120407194820755) (lf 1144046255204073496) (lf 120407194820755) (lf 120407194820755)) (node (lf 96111964126363120197550110) (lf 9372026953419035902006) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 7305703361494888349704) (lf 1876069) (lf 1876069)) (node (lf 3309929) (lf 118758665158698) (lf 3309929) (lf 3309929))) (node (node (lf 10773132750418740527108) (lf 9150566931048665137180) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468216364308684806) (lf 1117012562409111616) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16175186096) (lf 7453232280287582666764) (lf 16175186096) (lf 16175186096)) (node (lf 819740903416971292) (lf 891820483728162884) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1335429) (lf 1116987274916986924) (lf 118760812642378) (lf 1335429)) (node (lf 10846928735012479320070) (lf 9372062967922403770396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502109321) (lf 8855355999663247949896) (lf 119310502109321) (lf 119310502109321)) (node (lf 991349) (lf 8191264172823892541452) (lf 991349) (lf 991349))) (node (node (lf 81000833945388945089052676) (lf 15301640203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 8043600170231632674868) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 9150666041026793046100) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326223) (lf 7453223278585886048278) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 125351036977176) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 9150422830154240180278) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 7010393326728413020168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440961) (lf 8191246171619522560036) (lf 3440961) (lf 3440961))) (node (node (lf 516127) (lf 819740898383806492) (lf 516127) (lf 516127)) (node (lf 4765294659) (lf 8412670162993851039802) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 8191237149027105013768) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539321) (lf 118760007991358) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630585349) (lf 1144014370239397942) (lf 4630585349) (lf 4630585349)) (node (lf 96768164659336) (lf 8043618180232095678508) (lf 96768164659336) (lf 96768164659336)) (node (lf 129206375243971) (lf 8412724213885960978504) (lf 129206375243971) (lf 129206375243971)) (node (lf 1693419988264583272) (lf 7010456383720266088468) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647215) (lf 837755296490422296) (lf 647215) (lf 647215)) (node (lf 11879702701) (lf 1144013269854847028) (lf 11879702701) (lf 11879702701)) (node (lf 12544308434414017740820) (lf 9150639022727563657306) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178785) (lf 972888580253368342) (lf 3178785) (lf 3178785))) (node (node (lf 7822230220957683957892) (lf 1026932871938015256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 9150485880549023481910) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321423) (lf 675614716265152520) (lf 15101321423) (lf 15101321423)) (node (lf 3342667) (lf 972881984257245222) (lf 3342667) (lf 3342667))) (node (node (lf 4362330137) (lf 981870486714056732) (lf 4362330137) (lf 4362330137)) (node (lf 55531042054213) (lf 9371972912422530613306) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929871) (lf 999873891047030792) (lf 62129856929871) (lf 62129856929871)) (node (lf 85771235328024) (lf 14497022032) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 13221798021) (lf 1105984) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 8412634126500250615852) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920055308) (lf 9372062992111659581512) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203773386943) (lf 828759098391920660) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7600842271574581133446) (lf 1116987273641295896) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 116560312827956) (lf 12550856883) (lf 12550856883)) (node (lf 16577667223) (lf 8855491123045232099428) (lf 16577667223) (lf 16577667223)) (node (lf 3309867) (lf 909828290133966874) (lf 3309867) (lf 3309867))) (node (node (lf 1677893641) (lf 1117015860944044056) (lf 1677893641) (lf 1677893641)) (node (lf 1482925) (lf 8855446061760190873654) (lf 1482925) (lf 1482925)) (node (lf 15101313240) (lf 7010510420318724866056) (lf 15101313240) (lf 15101313240)) (node (lf 3440987) (lf 118759605223466) (lf 3440987) (lf 3440987))) (node (node (lf 11208532131) (lf 8633995046589074866204) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 1080976068271767616) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080995317913600174) (lf 8781316788803793485836) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 196619) (lf 8781541996272953114686) (lf 196619) (lf 196619)))) (node (node (node (lf 13490004101) (lf 1026937272601968724) (lf 13490004101) (lf 13490004101)) (node (lf 11879686309) (lf 8412724198492798189612) (lf 11879686309) (lf 11879686309)) (node (lf 7449731143) (lf 119860995244116) (lf 7449731143) (lf 7449731143)) (node (lf 3178761) (lf 891794095449096212) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 1008906378532012056) (lf 1204243) (lf 1204243)) (node (lf 12148056213) (lf 8634103146174271488052) (lf 12148056213) (lf 12148056213)) (node (lf 15101272265) (lf 909809595953266710) (lf 15101272265) (lf 15101272265)) (node (lf 3359031) (lf 909811794104107034) (lf 3359031) (lf 3359031))) (node (node (lf 8043492070650799079562) (lf 8264916049926136627228) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309487) (lf 981886979388473402) (lf 105015911309487) (lf 105015911309487)) (node (lf 13134604253569890156580) (lf 891813890416492552) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506539) (lf 7305793455477668479024) (lf 3506539) (lf 3506539))) (node (node (lf 15369281699) (lf 8634085118581622439964) (lf 15369281699) (lf 15369281699)) (node (lf 13893165251) (lf 1080987063388209216) (lf 13893165251) (lf 13893165251)) (node (lf 974965) (lf 7453277316283856453644) (lf 974965) (lf 974965)) (node (lf 918820095219302428) (lf 999906875724660804) (lf 918820095219302428) (lf 918820095219302428)))))) (node (node (node (node (node (lf 548869) (lf 10469212171) (lf 8191264204709729747014) (lf 548869)) (node (lf 12148056197) (lf 8634103132980131954716) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 1117018059967332416) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 118759604977676) (lf 811091) (lf 811091))) (node (node (lf 221195) (lf 1026940571136852058) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 8634103141776224976940) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 8634103163766457532500) (lf 14966972615) (lf 14966972615)) (node (lf 3326217) (lf 909808495569223700) (lf 3326217) (lf 3326217))) (node (node (lf 5570256915) (lf 1144014369366392856) (lf 5570256915) (lf 5570256915)) (node (lf 65425170161703) (lf 139650057355316) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762026697) (lf 909820591069544490) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391803) (lf 765702103586127908) (lf 3391803) (lf 3391803))) (node (node (lf 1946378261) (lf 6862999529118679597084) (lf 1946378261) (lf 1946378261)) (node (lf 140200551833775) (lf 1116994970222854202) (lf 140200551833775) (lf 140200551833775)) (node (lf 125909249589412) (lf 101164197412872) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408241) (lf 891809490222497840) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1204363) (lf 918833289358835764) (lf 1204363) (lf 1204363)) (node (lf 12416508069) (lf 8412526040109193527340) (lf 12416508069) (lf 12416508069)) (node (lf 118760746287240) (lf 116561655005256) (lf 118760746287240) (lf 118760746287240)) (node (lf 8523817079) (lf 5682272796012252938260) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552868493) (lf 16107266160) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 837768491032854580) (lf 16040452267) (lf 16040452267)) (node (lf 1745107) (lf 8855446081551400173658) (lf 1745107) (lf 1745107)) (node (lf 3277079) (lf 855785094336987158) (lf 3277079) (lf 3277079))) (node (node (lf 83417800140907063963435012) (lf 139646432968728) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 1026920777310011446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 828743704423596040) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 909817291662245924) (lf 3227973) (lf 3227973))) (node (node (lf 4228112407) (lf 8633895967397272535068) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 119859250413626) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962059) (lf 8191246156226359771144) (lf 131407411962059) (lf 131407411962059)) (node (lf 3416479) (lf 107764488208452) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 1008908580441292858) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 11543248940) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634004080183119200394) (lf 8855464086054305038408) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905708208312) (lf 972862191839690772) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1433745) (lf 1008892084880637976) (lf 1433745) (lf 1433745)) (node (lf 16174686353) (lf 8412616116499787612212) (lf 16174686353) (lf 16174686353)) (node (lf 118761551708356) (lf 9150612004428334268512) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227941) (lf 118757322981398) (lf 3227941) (lf 3227941))) (node (node (lf 10256524826167014998022) (lf 14227767320) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819325107) (lf 116560447045686) (lf 12819325107) (lf 12819325107)) (node (lf 14967070927) (lf 6493947543058389352456) (lf 14967070927) (lf 14967070927)) (node (lf 3211601) (lf 891803992664358950) (lf 3211601) (lf 3211601))) (node (node (lf 4362280977) (lf 1116978477548437532) (lf 4362280977) (lf 4362280977)) (node (lf 117111478853827) (lf 9372062984415078187066) (lf 117111478853827) (lf 117111478853827)) (node (lf 13503584177088541343790) (lf 6272559594774731063308) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 102263909990424) (lf 130856380727406) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 319495) (lf 136348770959424) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 116559775957036) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713499443340) (lf 9150566957436944203852) (lf 112713499443340) (lf 112713499443340)) (node (lf 1148553160883421374) (lf 891813891221798932) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 5435957261) (lf 918833285130780696) (lf 5435957261) (lf 5435957261)) (node (lf 6863008549520194945170) (lf 119858847760436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577716375) (lf 9372063007504822370404) (lf 16577716375) (lf 16577716375)) (node (lf 3522861) (lf 7453340374375221149722) (lf 3522861) (lf 3522861))) (node (node (lf 85232590957989897477251082) (lf 16107044888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 9371972910223507357750) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 8781397851398063046664) (lf 7181475939) (lf 7181475939)) (node (lf 3342687) (lf 891806190077001770) (lf 3342687) (lf 3342687))) (node (node (lf 12013854883) (lf 116558702215196) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 14227767360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856913489) (lf 7010456379322219577356) (lf 62129856913489) (lf 62129856913489)) (node (lf 136348770959384) (lf 118760007139390) (lf 136348770959384) (lf 136348770959384))))) (node (node (node (node (lf 286739) (lf 1116978478823964700) (lf 108858631127110) (lf 286739)) (node (lf 125905692565637) (lf 131951865233436) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 16643981376) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023651) (lf 882782498147827724) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 1080983766665396314) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 136350985551916) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434573) (lf 128657088397396) (lf 62127843434573) (lf 62127843434573)) (node (lf 3260685) (lf 81370840432660) (lf 3260685) (lf 3260685))) (node (node (lf 14161191059) (lf 1008908577555300376) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 837769590544482358) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909840411) (lf 5460866824533992112136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 909828290805055524) (lf 3522875) (lf 3522875))) (node (node (lf 1279038238836817932) (lf 8043591149838238384156) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019321196298398) (lf 109963645616186) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 62129454227529) (lf 972881982243979272) (lf 62129454227529) (lf 62129454227529)) (node (lf 3252619) (lf 909823888732012592) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 12080021515) (lf 1597587) (lf 1597587)) (node (lf 12416508041) (lf 819749694476828716) (lf 12416508041) (lf 12416508041)) (node (lf 99739700883462732043010058) (lf 8265123239698251857992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040055) (lf 7305586274501646270484) (lf 2040055) (lf 2040055))) (node (node (lf 7526974222789667537028) (lf 17046790270) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 918833285130879028) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 8855464095949909688410) (lf 1794259) (lf 1794259)) (node (lf 3195163) (lf 118759605059606) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670533) (lf 1008916274136809496) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 1116992771199598646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701855) (lf 972858892499451912) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227975) (lf 999917875538673700) (lf 3227975) (lf 3227975))) (node (node (lf 12819095707) (lf 7822257242551085383708) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 8412724206189379584058) (lf 15235342531) (lf 15235342531)) (node (lf 130857656139978) (lf 8191264170624869285896) (lf 130857656139978) (lf 130857656139978)) (node (lf 3539325) (lf 108863999836230) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074084997) (lf 1116994971498381370) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 8043681230626878980140) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 136352864600136) (lf 1679437) (lf 1679437)) (node (lf 69826438225983) (lf 738671708118220820) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695883) (lf 1116978477548142616) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 8265060178308352278580) (lf 3959857203) (lf 3959857203)) (node (lf 14967054547) (lf 136354475212896) (lf 14967054547) (lf 14967054547)) (node (lf 3260711) (lf 7453232287984164061210) (lf 3260711) (lf 3260711))) (node (node (lf 10671546515) (lf 14630469656) (lf 10671546515) (lf 10671546515)) (node (lf 12550758555) (lf 8412697182392592056374) (lf 12550758555) (lf 12550758555)) (node (lf 140202699612319) (lf 7453178234893030866952) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391829) (lf 909818391173873702) (lf 3391829) (lf 3391829))) (node (node (lf 10625756948515482959888) (lf 8265042150715703230492) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 125908377182403) (lf 1026930672914726976) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192090799) (lf 7231790286609372577804) (lf 132507192090799) (lf 132507192090799)) (node (lf 109960491499544) (lf 882809987549134910) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 1368199) (lf 1117002666804314119) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458404) (lf 9371900847131911159852) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 8634103159368411021388) (lf 5436465223) (lf 5436465223)) (node (lf 3318163) (lf 7305766418486741418004) (lf 3318163) (lf 3318163))) (node (node (lf 401425) (lf 1026919677798285336) (lf 401425) (lf 401425)) (node (lf 11363716796102272647188) (lf 9371927873127721943092) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1108007568621060246) (lf 139654083887216) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3309873) (lf 882790196339834906) (lf 3309873) (lf 3309873))) (node (node (lf 102814874558611) (lf 1117021358502264856) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956087) (lf 139650191573046) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442819) (lf 7305676339897124077576) (lf 15772442819) (lf 15772442819)) (node (lf 3424613) (lf 909820590197129258) (lf 3424613) (lf 3424613))) (node (node (lf 8338730055520019054755) (lf 8412697168098940895260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 1026940568519524416) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1657386792662138960) (lf 693631315408535564) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 810733698323546119) (lf 118760007335998) (lf 810733698323546119) (lf 810733698323546119))))) (node (node (node (node (lf 1106053) (lf 11543085067) (lf 999910174259544138) (lf 1106053)) (node (lf 10846928735012479320070) (lf 9371999917527620468764) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125765) (lf 1117024657037197376) (lf 119310502125765) (lf 119310502125765)) (node (lf 1859763) (lf 891789699013197836) (lf 1859763) (lf 1859763))) (node (node (lf 42333143932933) (lf 15033524320) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228243495) (lf 9372062976718496792620) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 8855491114249139077204) (lf 62127843418185) (lf 62127843418185)) (node (lf 3244303) (lf 7305604289999667413014) (lf 3244303) (lf 3244303))) (node (node (lf 12013756563) (lf 109955995140120) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 8264979114614571089974) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224209946) (lf 6272523563778688778248) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 882795692287361060) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 8855247889082935050268) (lf 1302559) (lf 1302559)) (node (lf 4362592305) (lf 8412634134196832010298) (lf 4362592305) (lf 4362592305)) (node (lf 1621357445551784008) (lf 7305793433487435923464) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3449251) (lf 882809992917844030) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 100064886784054) (lf 872488965) (lf 872488965)) (node (lf 12416589961) (lf 9371765739143089799212) (lf 12416589961) (lf 12416589961)) (node (lf 113813212455107) (lf 8855419050058031251528) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023607) (lf 675621314945531924) (lf 2023607) (lf 2023607))) (node (node (lf 647185) (lf 774704900767711256) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 1026919677798383668) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 131956025983066) (lf 14698569875) (lf 14698569875)) (node (lf 3326235) (lf 891795194960723990) (lf 3326235) (lf 3326235))) (node (node (lf 954848892909928580) (lf 1117002666804314136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622837) (lf 8412616117599299239990) (lf 16711622837) (lf 16711622837)) (node (lf 15101321435) (lf 828744803935240200) (lf 15101321435) (lf 15101321435)) (node (lf 3195211) (lf 909828290939273254) (lf 3195211) (lf 3195211))) (node (node (lf 14966841503) (lf 9150422815860589019164) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 125356808634426) (lf 1613893) (lf 1613893)) (node (lf 1071985919098699946) (lf 999873890375827464) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3441023) (lf 118760813297738) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221601413) (lf 112159514787904) (lf 13221601413) (lf 13221601413)) (node (lf 129204361715875) (lf 8855337969871575646252) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388872717) (lf 9371999941716876279880) (lf 44535388872717) (lf 44535388872717)) (node (lf 1720444884026638398) (lf 747678908983590932) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1433759) (lf 900814488306286616) (lf 1433759) (lf 1433759)) (node (lf 12550840499) (lf 8855355988668131672116) (lf 12550840499) (lf 12550840499)) (node (lf 14967054487) (lf 131956697071716) (lf 14967054487) (lf 14967054487)) (node (lf 3195179) (lf 7453277323980437848090) (lf 3195179) (lf 3195179))) (node (node (lf 1677910037) (lf 1026943867054456856) (lf 1677910037) (lf 1677910037)) (node (lf 1532085) (lf 9371927874227233570870) (lf 1532085) (lf 1532085)) (node (lf 1843297) (lf 7453223270889304653832) (lf 1843297) (lf 1843297)) (node (lf 3539285) (lf 7453277332776530870314) (lf 3539285) (lf 3539285))) (node (node (lf 2617548835) (lf 9150485866255372320796) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 1144024264971190336) (lf 125908377215173) (lf 125908377215173)) (node (lf 140203773485231) (lf 972858892767887372) (lf 140203773485231) (lf 140203773485231)) (node (lf 123154631229464) (lf 972886383914434622) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 79791760533807327459983364) (lf 1144024265575612488) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 8855419034664868462636) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 136353133035596) (lf 6375989323) (lf 6375989323)) (node (lf 3514795) (lf 882786896194338836) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 837769590141796376) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 9150593965840568942644) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 9372063014101892137072) (lf 15101272277) (lf 15101272277)) (node (lf 3473717) (lf 909811792493494298) (lf 3473717) (lf 3473717))) (node (node (lf 120409073901723) (lf 1144050653250650136) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251527134608856825886) (lf 9372062982216054931510) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 57731139018789) (lf 7453277314084833198088) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342697) (lf 1071950177185366058) (lf 3342697) (lf 3342697))) (node (node (lf 10773348923200854310916) (lf 9371927859933582409756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1468216364241534982) (lf 1144034160575987776) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 16175186096) (lf 7010528436916257636364) (lf 16175186096) (lf 16175186096)) (node (lf 837755301926486044) (lf 891820485338775620) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1597573) (lf 837768496066019380) (lf 14496366672) (lf 1597573)) (node (lf 12282290339) (lf 810742495222071340) (lf 12282290339) (lf 12282290339)) (node (lf 118760746303684) (lf 9150503904843137646664) (lf 118760746303684) (lf 118760746303684)) (node (lf 958565) (lf 909804097522712588) (lf 958565) (lf 958565))) (node (node (lf 81000834017446539126980612) (lf 15301959780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 8264961099116549947444) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 9372026969911710318676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195157) (lf 7453232285785140805654) (lf 3195157) (lf 3195157))) (node (node (lf 29139004497941) (lf 524312) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841255) (lf 900819985864589366) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489244874) (lf 7305541231908302716936) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522881) (lf 891802893152731172) (lf 3522881) (lf 3522881))) (node (node (lf 778271) (lf 8043600157037493141532) (lf 778271) (lf 778271)) (node (lf 5033730115) (lf 8855392020763685584954) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 882780300735184904) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3187075) (lf 999903583229689918) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 102263910039610) (lf 1409392645) (lf 1409392645)) (node (lf 101166211170440) (lf 9371783753541599313964) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314784459) (lf 123158724870216) (lf 129207314784459) (lf 129207314784459)) (node (lf 206716307161204) (lf 7231817312605183361044) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 81605370723245044590002182) (lf 85766202163224) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 7527172400960118521908) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531287650685190164) (lf 9150666044325327929434) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3211553) (lf 8191264178321450680342) (lf 3211553) (lf 3211553))) (node (node (lf 954862087519248516) (lf 1080976068271767576) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414164371814629418) (lf 9371846809433940754486) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17114603743) (lf 972859992011096072) (lf 17114603743) (lf 17114603743)) (node (lf 3391821) (lf 882796791798988838) (lf 3391821) (lf 3391821))) (node (node (lf 4362313753) (lf 1008892084880932892) (lf 4362313753) (lf 4362313753)) (node (lf 55531042086981) (lf 136351925076026) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574799) (lf 5534689831825006821388) (lf 69826572574799) (lf 69826572574799)) (node (lf 94567328481304) (lf 122058139484240) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 7231862348606289805445) (lf 524299) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913991695816810634) (lf 112161729380396) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 116561923440716) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204243271902) (lf 7453277320681902964756) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1187857) (lf 1144008871808172056) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 8634031088580233429044) (lf 12282388643) (lf 12282388643)) (node (lf 14967005383) (lf 9150639028225121796196) (lf 14967005383) (lf 14967005383)) (node (lf 3391789) (lf 101165405175834) (lf 3391789) (lf 3391789))) (node (node (lf 1269787) (lf 1144037459110920216) (lf 1269787) (lf 1269787)) (node (lf 1482909) (lf 9371954895824997842998) (lf 1482909) (lf 1482909)) (node (lf 15101313240) (lf 7305658325498614562824) (lf 15101313240) (lf 15101313240)) (node (lf 3490139) (lf 7305766430581369323562) (lf 3490139) (lf 3490139))) (node (node (lf 11476967587) (lf 8855355975473992138780) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 1117004865827602496) (lf 117111747289221) (lf 117111747289221)) (node (lf 9372026984762365821102) (lf 828744804203675660) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 1138712) (lf 909831583702794302) (lf 1138712) (lf 1138712)))) (node (node (node (lf 13490069641) (lf 14227767307) (lf 13490069641) (lf 13490069641)) (node (lf 97318390243469) (lf 123156845821996) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 9371927890719907987540) (lf 7449862223) (lf 7449862223)) (node (lf 3211529) (lf 891794097059708948) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 1026920777309929496) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 9371972909123995729972) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711950553) (lf 909811794976522266) (lf 16711950553) (lf 16711950553)) (node (lf 3408183) (lf 84669375315994) (lf 3408183) (lf 3408183))) (node (node (lf 8043618172539944263818) (lf 8412490002516081475612) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 1008908577555349562) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604255219358924836) (lf 909828288926007304) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3162479) (lf 882802289357127728) (lf 3162479) (lf 3162479))) (node (node (lf 125905692565667) (lf 8855446047466539712540) (lf 125905692565667) (lf 125905692565667)) (node (lf 927851487757353094) (lf 1117015860944044096) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 958563) (lf 792710507210866700) (lf 958563) (lf 958563)) (node (lf 954848892238331932) (lf 107759119499332) (lf 954848892238331932) (lf 954848892238331932)))))))
set_option maxRecDepth 524288 in
private def p27733 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94281ec0912079427e05f85eb213d428e13680e5214545f60338218a2f703cc23880be8d331a6405f5179830a058a85dc067217545de033830521a9439e873809e842f075c10b5175858203728b9c3a1218145c6395867ca2df001403a50d5a1aa02fa8b6c29121491cde3d08736a2d7024414d80dc8893024c224516980c602fc349879f0cfa01e400290a8a2cf0b1406e444d812611328b2c06f053a03728b0c1a3010e45828b1c3052161458608183050d2d457e128800f02c5457687f86d887e711b403183a107e5456e03183f388160fca8acc0eb08f6453a8abc745093d1a7634e80be8d4b1b643c786a522a5455605f86930f3e19f403c515380c6056c0a3515186ce07328a7c40d00c61cba8a6c693017d427e84f82baa15342a410c46d18da21d94354814aa2970e8c26283e6a293016417d8134a287018c8a150b5a16a1b628a3d0ff0dd94516031807aa28700ec03a514182b603a414590b0a27f018c01e841300ed44f61cb82baa277156425150b180c643743b286d1042e003c00290b0a1bb018c34286a921b9435686a821a8e271e0438950bb82060684044833d060a058c892866ba1ae1ac200ac015017e42ec33551398eca1b7289bc1b3065144d615085e2a263068c04391308e4f1e3c39351338212442239ac7170e6944c61ba8163225f1c543b286b4a1cf439c05f512d8d2a02fa85ec33d017e42f40b1512b854217ca894d1010399449e87f868ca24b040c0a2424b867a092a891c29f07214486044824aa2271874889511f86d60e6288ec0bf0a52074288dc7b50e0f1e9c38351198f021b6a88bc6dd0eca1a4288ac08d01ee09fc878463d8c7a1e9632587930f4e1e9231fc61d094a18fa87dc62321f5444e313863c8eb71e9c3ad47958f2e1e5234dc69b017d1d3e3d3874ea0c70b3c17646d58daa418c15b50ed83b61c6687690a48e0b0e6438c8704a2230b3c175c62305d540b6816864aa21f0b441b983408f631ecc3d89044a21b122c2aa510b81ea2602884c06d03660c5c0aa50fb859e43ea883c0bf21761b5a882c79f0da9440e3c786cca2031b0487fc78f0d0140fe033903ea1fb155c0e8469780ca1a5a87dc2eb21f3420c1a050f78f661c1234bc0bf0d2e19b633686a50295428636b90d9057140fe01c80748d171e84345478da1420ae2306c60d0c9640fc3c64655a122195287ac61d213143ce82d857aa1e3015405650ef8112019c0ed90df21db093436590eb8f421b5a86ad0d50d9943a603390dea1cf1a4c3cf8688a1a3039413682b89303023402580ac8cdf26044ca81f3140919a636486d10cd219bc33e873321a1439634b80be8e5f02fc34986970cd219b433e872f21a3434403c50e38f1e1cba870c55509d5437e0ed8218a1bb01d40018144a1b7026c15b868b21b31e8437550d3a1a602fa86bc78f0d4943563c78696a1a71a6482f81448ddf19bc37750d1800e0fca867c79f0d4142e603290b8a19b019401d80e902b6427603a80bf213a19f2865c7810d6543260d08144a18f0aa419650c58f3e1b22861c7a10d5d1cae3cf872aa18302fc34b866d0e5e0fc285fc0bf217b1abc85dc7a10d2905fe047817ea173040c85bc0bf0d2e42d633686a5028d42ce08481548d4f1a9c3c086cea163051403a90af8d421e7c33e469f8f421a7a853c091214d41660499058a15b19bc36850ab8ace167c33dc67b0ef142a636880bf0cde1a6a853c2a504bd42960ed8216a1470adc850c0bf213f1ba484ec79f0d251e262f886758cea1e221c7d0910ca5060e0478182871b0e3c06b838c8e070f4426346798cf21c0a841d0830e091da627d86468cef079c0f4861a8ab71da42ad463f89761d5431f86770f35426e1a0860b0a2942668489044a12f029423450458c4e1952338c6710f4a4112379c7a70de519ce3ca86730e3a0e623d4c7a9208942561578398a12718c432150918f6219ee33d87a38f46192a3b4d0810ed1423e0f080328e3319ec38c508d894a1452845c62b0ca9422609884c88dfb1ecc37e47518ea219cc843c7a90c9542162ad874f0f4e1da2841c7b30de11bd617681e38c96078c37a50818ce21e94325507f8c3a18fa83ec7970ea141ee3168660a0f3046408b861a8eb31ecc3ac50778f2e1bd283ac02d005e15ca839c1ed054e0972838c2a504b541be151825ca0db0f74230506b887e1182834c62b06de0c2a833c01b005e0f9a13cc1df04f2096a832c4e509be046a17bc2f7021a04d2824c3ab209136d60498481075611326d2cdb508123692831c79f0dd10ffe03883fea0c31cc482fc7810d4d417606780d5006515fe30f857f20b7192c3b781e38f2e1ea20f0c1e103c6186a276c4ed00e212041ff50598906113282bc62f0c8541562f985fb0542414e24580dca0a3183c30a84eea09f11c425085330e8a1d863cf8760a09b042409b504b94920d645c350498126120422244f389e6184427650478412162a108c64b07321e943d3871a840308441008032a05b1ea433986f50f4a19c43c9902ca08b187432550438a2641063258759207f1ecc3d1503d854e097a81dc1e504b51db63d3876ca073194c3c890378f661ec281ac11902f940ce30e86290c7d40c625584ad006540be30e902d8c7e1814175502b85a20d9c19f502983ca0a8c1115027856609ba31dc61d0c75409624b849b18d5) (q (ReplayFast.packedGroup 6 0x1a4c86d8e5904ca09b47828f5b1ed6387617d83b580b2042403681550196136c26984dd027607842628213006615ac1da4e1ba25201d2709c0670346021c146806d067a076c8c8825102aa1b5c0da87a10d2a436407580bf1c3642cc7094e1b8312384e70e847b1c36136c70950d9851a464c69050b384d245ea7c1c087051a3ccc6b091891be91b8e03690b28433260403d82191dae35dc79a8f57010e068c19e8063052e076c12886d70dba1e843b286950d6a03a405f86811cbe04240368155036a3e3423d8f8309b63e2a340c0870202061c0b14219930201ec10c8ed30d0235c235ec56f00651a4e075815d030e44a481f46818346021c1468f6b09b6135c7b28f6d22b23dba336c78b0dc508664c0807b00da19b403382191a9e124c721810902aa3b740da8efb02120e5c0ce80eb01120a3434081850d5e02fc349879f0d7a07442ac8ef68d5f11c477b468180a60be409a4493872e0674075806701120a340ae903f0cfa1a043cf878f0d261b0437680bf03a644f42498ef68cdb0224146806d1ac23b3c07581a3067a0e5c0e68e530212055406281b51e9a43643d086af0dae0944336800f22f143660318695017e11ec7a084db1e9507360ae8187214a0732851c0eb207d26064c08ed71e6a3d5c7f2c297010e076c7f2498180f60a3486c911d1da6068c1cb89811eb637e4769808700ce01b48cc810902aa06d411a8f6d1e0a460c85151999bf2396401f8ed3031203bc04390db04da465e11a8f0493030e5c14689811eb5460e2388f689303012c03682351e0a075c07a808101de460c132898106be0ce48cac50120ad460e03382b723061bb2892c06723061b6288ec28d0112076c88e91251bda09a48af512583b60a348928e0323270394134818922f5464607e810921e2463e0c481871ba544960ed912504d2099c8c3c2351be144961468089067a4494128517b81120cf412886dd0eca1a4487880030135447688e916f9dba076c044828d046a3b2c133915fa24a093288ec1db0112019c14681a3067a094436b86dd0f421d9434a86bf0d6a457c878816701fa4474146806d01de0e5c0e88155017e06d42948fb8a23b1b5c3d086bf0d2a0224033828d00da44940aa8267046a06d479280ef072e44728afc0f5030a260413291258dae1e84375837781de0a341bb50fd84d2099c6f850f18112068c19e918f02c543667998ecf0dab0e5c077833d051a1b5479b50b58ab23d32852c0890d861afc3c087a10db61abc8af46d5811208d478181d904ce1b541284217a1b21b5a03dc07b042e3cec38ccf7b1ec23e64368828b21dd1b4613382351e25085e10b8ed71e6a3d5c75286b3810e068c19e810300ce0a5c0ed8305232d085e14686b30da2085c146808903b61c6474c8fe5867a0944366c6d90f1e1b348744719860a076c0448067051a3f946f682690e313f9618281db0112019c146833d23291b461468f331d9e3a7c6fa808903460cf40818269049e1b743b286b50312058a359c28d0d663f9410bced31d46068c1828f5b0206019c3688067046a085c7824fe5851a086474c830503b6022403390a50d9a1e3c36c824d04ce3b2c11a8edc8433076c044828d067a094436c878f0d9a076c033828d04311ace76786b301e63d22761c06521691ace74f810303463ccc19e8089051a3b0c0c281630d661e0436d825103b23c0c11a8f369d8703d414689810cda099436b87a10dd60dde1cb82b680f70ddc79d8f7b1dce362c759815b01d6019c350807b1fbe10547f246a18206068433e879f0d42454a352c031005e084c836813c894345ec23885590d261e7c35e874503a60acc250437786ee3cd47998d611d9e3a7c19e81a30206056c35280eb00c602241468251000a3d2403a8f4f0d0217b43c786ed227919b6044808d04a2093c0ec826521e23c0a2dfc15b034603ac031833d051a4494350879f0cfa018c04490dd0eca1b748b7825086ef19b40468067052e46448c383051d323a9469d8ea3010e068c075833d03b6094436c86d70dba1e3c3d087650d8e1a5435f86eb0e221ad405f846b232614348cc8ebf072e44f41bb82b70bca16fc326826504ce3b0c74e85e100aa031c06b80ad0aaa061487e5199a2f63aea8c9c08702d2059c07e8003020206147188053026a0ba417d8e9d04ce07d28c8d1931a9e3b5c74c81a7228143b630785b48cdb464433690ed1e6a3ccc6b08ecf1bea0a340449189867a03ac01b8269049e1b743b286910312026a876c30523123a62336d19121da464404381a323263cd47998d611d3e37d4146833d00c6040c134866d049d464e0d1808700ce0a5c8c98f571d4a0cf40ed8103232f0944336c66d0db1464e14b8067010e464c19e81db232b094436c878f0d9a42928c9c1a31d4645046b851919e763dec7738f611b163acc70480670516021c0ed80eb034200dc134824d0db21b5c3c787a10d021a543758079017e0ae42488fdea1db3b3c76b8ded1da6019c14b808504d243b28c7d11904a146362aa918b895e148a88cd1190d6546260438067052e0c147528d3b1d463784075833d03b600dc13482510db21b5c36e878f0f421d9434086eb0d2201d415b81bf01351c5686e87650e29461e79b9185860a3aaa39ec7170e791ab63cf86aca3071e3c3668218a30303fc0ab8144a2ff00bc1f65107a20e) (ReplayFast.packedGroup 6 0x1272866c1a1028d432632e82ad072542ce82d857c92db17ec4b650a988f61a6a353c9810d4e1da2839c2ad01b941c619d838a9e9f1d642948512898301ec2608d611e9e3cda7bdd0ff00e93d3e7bd8e5322663a7c0ad80ef0d4245147a484151e9d41be1d183eaa0c7014c09f8135016a00b48368212a07f056c0818075207719f48678784a053076401d824d22ba01d27bdc06301de066468182890112061c0ae8101007201d433e867f0d061ab43b5869f0d86059409481cf094a14a48214ec380820764709c09b222e0932388cec304991bae86b8146898303bc79b8289046a3c0c7a7826703b2093487586eb057217b47a4432f87520e9c30d432780ea42bc3b4431d87160e3415683138c6614fc32f41f58cfa07468678146839b07d436386d880f701ec0e681d11dae3d5c7bd81db05260cf4180832e83c3062c35241d183a2073403d83271ec23d6c6fc83971da6062481d8f0501ca0a2c180903f1ae200dc3c18e1320523a8c72c826500da0c74189810900b20bec7b5813b0982078430d8711042540fe6fc83971da606248cb903b85160394020826d20511ebe3a187ac8e2315ac2b4886300651b3e86b814a8d271b3c82f814a8b7f04248a44327839a076c14581d100f60c041938ded04d20934249c6d922062602193c1db05160c9c128824d067a09a470441d1839a01ec18081d10b7d0bde0ad876883a31a4c0e6807b03a23b4c7b08d71010e068c1cb8e131cb20c043c18ea300a603ac145808d00ce3dac7ad84d71eda124c10e81d71e0a0bdc7b287af1edd124e85691830d3507460e6828b0d26019c03d83010112076c0e88d8b1dce03ac3c181990d9226047598e710d9642b4875869b049a099c7898053011a3f8426b8fe308f63f4c7cc82f7821201b418e831305f604ec260861b03c20ebc01941d183b6022414580670602260436586cf215a43ac361871304a2093419e82671a9e3b2c0758493072e1e0c0ce8e4306f23a6434d82f7030a07442968ef909ae3bea17bc10900aa0bdc09a82fb0dab18dc1944693839a01ec18085bf039a01ec18086931ec23d6c077828b046a3c147b781d7043a431437487970bda3da2349c69322de3b9a352c1010f411a4e0ed828b13021b2c8758251049a0cf434945bf9ef63b5c7ab837585260cf40ed832f84a20c9e36c91030439093e1938613065d073603d83011d9e3cec7998f35067a0a4c0e68df504d2093c36d8713072e38720eac103029507367678f3b03463ccc149833d1e6a01ec180808d0daa358407585bf1d3e01b41cb8375039a1c4472990eb00a60424128824f03aa003c0ec8265006644c47818185016a1a9417d8f368dab3b3c79d8f330daa3cd2250c0f3094107360cc81cca06b069485c46a5803e1a92814c08521b53e2e04290e69f07019c85447b380ce43523d7c28b22b119a603486688f4f066c86647a1852643c2125c08904951e7e238913a8f2f0a3489e478f852e45823c5c19b23011e160cd91528f07066c8a0478188de456a3bfc29121dd01e6031807880eb018c03a407780c601da2bec61f0af9058e0438162813f021404f424d811209320b2c08702c905a604381688137021404d4431811610c21f8c06907e10fde03483f687eb01a41fa4167810e059a10ec0670439086e033821a829701940a5414780ca051a0a4c065029105160328144885f022c2174433811610ca04ec0850139028604280a085df188c17742ed8c460bb2178c62305e112fe31084be897b188425e44bb8c4212ea128c08904a110d604584348c83187432044b98c4212e2127c089049d15e630f85788af7187c2bd47018f2e1c023b7c7970edd1cfe3d3873e8dbf1e9c36f47738f1e1dca363c78f0d8d1dae3cf914c8e431e7c3bf471f8e421c7a387c7210e1d1bee39086fa8dcf1c8437346bb8e421aea3afc76b0ebd1d563b587548e871dac3a146b98ed61ae23bdc78b0ef51d063c587408ee31e2c3b847798f661de238bc7170f091dde38b87768ecf1c5c3b3474b8e2e1d2a394c7170e511d963b287828eeb1d943ba47638f021d8a361c7810d851c963d087248d8b1e84362464b8f5e192a3d6c7ad0c951eae3d5864a9c3703a40318e1a9c3b0cf40d1829306e9384e031819901d6057401c81871c352606033916c8ed3040c03290c88d03066434047198c46418a36ec62f0ed11b5e04890728da302448374695812241c217bc05905ed09e60488278888b024c22240b5811a02d2058c08d0161111e04984468897024c225422380de088a131c09104c5096e048825a84bb024412e425f8122097a1dac09120750986048826082ab01b40aa408180d60202057c08d015d02b604680ac816702340594219811e40d20bec08f02f905ee047817a8303023c0c040bf80de40a203dc07b04323cec7bd8ee703323d8404387191b161b24738810901de01b40aa81b51fc602fc13282671e263e6470e8fe0817f076c1458067049a1b5c3d08695017e11ec1da46c981de0a2c033815d207e19f43cf86c921bd1a4e3688f98876b3f8426d8fd2843301ec4c082190d263b5c6bb8f351eae37f404381a3052e0cf40ed80e104a21b743b286b51ef20624340917b1cbe09941358f0905f60ed47c54693851a1a4c7678ded1da6021413481db22bd1a4e146808703463e0c7098d711bf203ac01b83970312))) (q (q (ReplayFast.packedGroup 6 0x49a34fcdfd1e6a0a4476b818901c60bec11a8f0885f709ac7614127806e0384148870c81f7029403d812901f63b4c0ed828b1bda09a470940fb81f60bec6fc812702ba056c72c91331d45049e01b81891a0e066407783651c3601d433e867f0d5a1a7c325870f024e39648998ea302061e0c8158162824f0404340812709830b3c19f42fb8516076c17d803709810bee3648dd3226603bc6f0815b1c3e1a848a284151c3103ee07780fb1bf235c40c4823505f6010478242fb851608d478281d704da026c8c8868c81f7066404380ef0516019c0ed877f1d1203ec6808f2881f73a2401a81db0332021c077828b00ce055c72f8d211a5636b413481891d86010c1268d571b3243ac17d84c5225a04ec01380fb20e636aa72fc1db0332021c077828b00ce340672f82690312010c12690eb225a03bc13481db0516093489c869101423b0c850848f08b21d043d582351a013a96180838a8eff1dfc7448ea51e53348469d803f226634aa3bfc1db0516019c3bf8ea5846a439a3bfc1030332021c0778d2104d20624126911906761dfa744c1db051613046908e5fa2f6461a709d12504991306077818904d2384a094cecf09823cca052c07b1ee2029479a8ed71eae35dc0e881291f1133fe17586f312db1c6c1cc470da27601d20e8c15d02b6397c8998ea4825303a40cc808d03a23a940d991331cbe00e40748199010e0a4403a867d0252031c8ae41d18206074433e9145082a3e3a094c0ed0522019c03a867d22ba1dac0698f8c814b3dc403d80a51e6635c4033828b01d604a472c870d1ed107d60fa91428e1b44cc7518ed30342021c386846f08e23d947b684d51ed51c360ad876b0cfa451420a8f6e825303ac76980870516019c1b28101007206640c3815d214619f433f86830d5a1dac34f86c30d0205940938129039e0b3c19f84a50a521c343af85128eff1b648b790d706021da2052c77f1f223dc403d80a519fe353c77b896d1c8644cc74c815b23323bf24b6c1db05120d940ae90a30cfa4314882821d04a20b44397c341092343dc3d140a58efe3e4403d896d0332037c0ed80670e5e44cc052815b1d76124474e8f2904ca3a22794c1db214217b476040a58e5e44cc02980df227a248489891991e52029476091930d4201d48a2803d0802102c7fd914b20113ca6132913300a6066406f80c5018e019c1448089016a113c25090631d3a3c943c183010726193432e91291e51418e17d9062a26344cc4908265227a3c84744c2fb0326418a73dc03107d11cbe0cc80df00ce0a2404491311d1205740ad8e831c62136c73d846f08161cba744ce892333037c06280c7051210548a29197a2ba19f28c9c0ef202a464c20a901c9243066407781db00ce0a2412689210db23aec86b915982061e12898c6c91d011dfe7c88f7100f61dfc6a786c91c8644cc74c815b227a4564765477f9f2201ec4b6877f0036014c02a9109226246260ae815b1c611246144808904ce00ec12690a10db243ac87f912d092201e2490c2890112093485086d921d643fc896849122891dfe49091890efd464e35091449d131b247434921833203bc0ed828901120234490815d02b638c40368e891f0524863bf8265015a24848985183851617a48c9517b84ce1dfa7c8c4c11d9d3dc603d8f711e6a3e24046806b01ea3e3476b80871eae0a440ed819901e23e0a7c6c4711f2206dc7c64f9188d611cc06e82ad1f213dc603d917b1e663da40798ed3010e0a2c033804b01ea01ac0468081046a10047b78f050bda465c13280b1089e06648ab91831ee206dc7b651578ed6455a7b8c46b08e603741568f70a32f075c145919385721bb48c8d10322f945ee8c88ecf1dee076c07982351dfa3b2c2f6917aa32301cc4b6515381de066426081db051202247c1804b01023ed47db846f08363eb286dd073232125b603d84c112da064c03d84c112da436c8a9823ca3231a6c89c824d231309948c0c193015941ce235847108de11cc6d78da11b6606dc0389072a2f7099c85051798a5219ae0a3866b02c945be0cc86d90db643ac86b90cb0d8644b40b281cf0a5236bc1c6865d1b6611f40a38da122db139469d512988e617ac34d87650b893a262358e8108e211cc7428e89036e41ca4b6c19903b60a244b680c7018a03d469581870202446419d912902ae34ec8afc317071544a606280c70d4e0e2a726c4711b6619746d746a786020c5c3538d3a92db076c144896d22be0934128826504ce0cec7268d2b02ae34ec6d683170366135c26e838d1e4744a41c54e4d8096020488582351c9a055c1af8e9d1e460c5c280833892db076c144915f049a099c4b6516183c60baa4b6c26522c2355c02a80ad12430d7c8b68921056625b28b6c5b50ad215c4109516180960204058823508c21074791515f85121b328aec1db218a4414838c21d04a20c04838515ba0e20942854d0ad215145660c99152a233058c88c8250a2a70bec1419062a29b43fc03c514189120e8c1ff513d81d60a241339028a2630a2489882671c9a428c89dc67d218a43a2898c0eb03b60a24814824d1c9a1b6487f90a2a2530ab432f511d88de3e0a87ec39d07e143c6319865ea1df06840818146a1cf43f43bf50dba1b6437e0c9910aa1b7064c1ae80f500a602bc040813f21b30f4423050a18512428412650d58e8a) (ReplayFast.packedGroup 6 0xbec78746d98a7e1572052c0fb00f63b3c0528d6100c603a40ae815b1e6e394c7a58e9f2266135c79d8f4d0db211ec26d8f40875b0ebc1d6861a8db30664352800f03b21abc7818185222a1dfa357c089052642f2352c08905260cf488340fb81f603a435246ad865e0f9a352c0fb03eb07d403d4281894e131a123c28121bd07d60fa80f11b5507d611b80f11f6907466c586a51a5503ee03d81d1048e03ec0fa8f5a8d4f174432f41f59da61a9c72c91331d46040c0d0823103ea3c12353c03900ea19f43568ed30d4e3a8c681833b0d011a9e01c80750cfa433c08090cc81f707447ad81d101f6091c03d8f61052e08c478281d722860f0e33e90c522f90af63078644848f074403d8d7103f308dc7ad41d181f601ec12381f903a23b7414f829104623b2c8a182bd0cfa065c8ae42bd853e0a440448067228619f43b5915d0d5e06dc77d41d183320af41e18365055e380c0e88d0b04210f0e0ed82910d4e094419d829f1a0608c40ed82910d4e09346f0808900ce36cc33e86830ed6457436181b70db23a741e18f249bc300ec135903f1bc136ce8a18075006e37c26d6c06d0366037215ec2bd0cfa4314392c29121d10f0e0e7810322f10af68a18075228a00e415e8f0f222a064c74384151d010af61188f27082a3c820fcc247057a01ec07d81f91bda0a440ed86a7049a09ac76582311db907e6773819d1dce3b7414881db03f20f0c33e8683218a4414361898122a209421e1d14304623b2a0fcc0f70522076c0c291151d9640a48a182650cfe02cc05686c50e4a113c02980571c863bac77e803b0aee104c0fc812507853406319853f0cc51dfe8c7877f031237823bfc1850db216fc0c48e028db306246f846cd836a0552353c2910d990af603d80fb048e3f947cc8fe5057a0a4489d9142857b08c4789424781f601ec12386d90522076c15e80c501f203dc6908dab0312066435387699a7635fc8998d031a560cec08091188d4f066414f829103b60224033810322320cec1c5839106021da482f869908e6393215ec29103b60af43538d3b1afe44cc6818d2b0676094436d90cb0d011a9e6bf82910d4e1c46690818905f608c46ab46a78206068414f829103b60224388911906761a9c1c581b71b5e40d42388daa8e23040c0d0829103b634041328710857b0af4148823703121dfa683c5690b051dfe17d82331e1d0af63bf82bc9a0706cc14f915e8eff1dfc6fa4cf98b9616ca3bfc19900d606cc14f808d0efd0af66fa8237011a0664035829f0522022403382bd19f21dfc0db8ebf1a061a6436181cf0ab23ed2681c1b71b5a3afa67cc237011a0664035829f052202243bf81b71f7236b481a477f81ba11ac246c29103b6022403390e50d36440c89c9070848f03ec14881db0112019c03d824701f203dc6a78d8b1a4206646d5833d0312429488c82510efe073c00190eb0d1244b4246809c848f01ec12386d99a9e14a611b8edc848f03ec14881db0112019c03d8247033206242948cf91b160cf43d090a504a2041c0e786db21d6432c89687a31e9e059a294c29105f608cc11b8f0e848f03ec14881db0112019c03d824703321b646c58d21067a42ec04690a504a234ec0e786db21d601b4865912d02ce11ac2948daf036a139406e8da1054211f46d946d981f601ec7f28d06848f01ec07d82471a061b646fac2371c051b660cc81850522076c04480672216099412690eb225a1b64683c2371f311b66035808d08d603740ed8291030a442c132824d0db2440c68381b5046e3ee46d6c4711f69341e4c082372309091e07d807b048e340e69082bd85023402123c2a10522076c03382bd048e386215ec185057934060c2910b015a014c3c1c1871a550af615e910a848f02247048e21067a068c239910681f73b3c79980a51ac203ec6fa81890f06066407080371a0601d433e867f0d061ab434586c30136073c123816302ce1e8c08387591e921564289478380f63ccc05280fb1bea3b3c6b0818901c20bec78182311e6d1c36286816881f701ec07b808d014a35847678f3301d21c343c18f3b053e03ec01d80391e06394c0c9911481f703a40cc8063010e01d433e868321fe433c36181cf01f6456474f4921836e0e2a07dc06d0366037423590e5052a3d4407d90b51e911e0e3bf867d00ea000c00287a08eff0cf414986ad220a1b2400782508e1b03dc0c281871ca6014c14080ac8d930cf40d18162814b029479b46a1836e03ea348c4f9094e1c0a250c5cd01b9029611b807b814a3de4052807b1eb5123e19783ea83a300dc0c48e1a828345f400983f082530a2c2f485c281f70ab482940a18ad216d203dc0a51dba04a40ed828b00f609a412691390d2203940448067014a06640c4869b01423ed424790a080f7029476e80a51c060664077808902520a2c03380a500f603ec6bf814102ba056c7db8e691d5606cc084815509ae0c0426d8fb9130242a47d6414183a205040778eab03661a840638fb509423edc8a2840b09b63eb2350d13d1e1e014c14191808d3f44040e7414182823ed48cc8fba89430a2c8cb414183a2014c7db8141033203bc044828b00ce3ed449082650162113c35084a1228a3ee420584d51f5907463648e68824f076c0448fb708363eb488e8fb481f703d48a980a580f6029407d8f351eae37f434f8d7703a2)) (q (ReplayFast.packedGroup 6 0x1e7431d4de79c7a06346f3460d830e06246e645118a2215943064f8f8a5621127c6d13f1f1342bc0a24f7b80ae02c27bcc62321013dc612487a321ee0cfa7b6c1eb03da186a7b5c08905121a6a7b2ce1908993d5e04584770ed53d4614b81ab21c93d3e0d7835302f53d3614d82771e97077c12d4f49809e02027a0c5910b1a31323d8c7b10f213cee1fc80329e6f13dc25390889e6b159c2be4f3388a611446e74f298c3a3c9e3d290329e4b0acc1084f098c5e3c2217dc2fb07e114a6244865e861f11bc205852907e90c261848605061d3c861d783fe814b16740524f1388a60272787c2690136445c8904f0989fe190a782cf7b0d1939c62ce85c49153024415280dc913b045c1a881830a920e3244ac0ff0206370243fc065216d1bae0d086eb0d62058a42fc05d006520be0ec826b2241085e14482b7042e4482126c28903b2099c12648178bd60aea403c4811e111f760d78353054a0e2a34ac3530d291df627b84fd07cd1c7607b80b08dcb41dc38e45ff849216ec7b143458c621912106c6270c7d04fe085817a827304fc00d8138810b08343be80851e090836782820d010b1ae40428345100e021c0c785ff112a07043ee45ff868a201c42f88a90a0a21fc09087dc84e70f4c2c1420d8f5a1b9404580890bfe39c404280890c3e188c44e882f0ad216140f8820d04e6205a451c6230f45212630a85828e1712a42634345810e022c042808906c20d7c1ad8817105e212416783450e1619b43bd827303e207cc44e8df10b0a228c2b285a49e130eac1ff46bb8d76063a782c85f115218bc42f864311513c0e3a884be87df188c3d543e587ca007c1f74efd80ae117c77dc3a507cd3be6321860f0b093bae16686fb05d522b625484c88f5f1ebc22d485f90be22b4773c6710f2639a276ec60709713b5e25484ca9da70f7426545a38f461de42d14ecf8c6e13d2765c637065513361eb84cc9d870b341b7830c9d831eac3bd85a49d7f18542c2858300ba0e9c1f34ebd894e132275dc2d505fd3ad61ee85889d671c2483b87189d3f41f43844e9d8ad216ba74cc43f0a3d3a262b680329d0f1d543cd907e9d0b12943ae8e83a0fa12ea738c5a5114539a6313907e9cbf0a941c84e538f2a12ec301907e9c9b18042bc412f825e132a710c56d0ad600ca28bd0410a2d387e302907e9c3b12a428f4e1b82e638662578520857f0afc8b34e138ba6037242fc85f112a382629f85609c0704940c74dfd8c66198a6fac53b0ac134ae1db84609a1713dc2ae485f90be342c69588489be315a42c24d0b9be2188c417835f1a1537c604380890f4643dc1a281c5059e201c1af882e9bc3172c2f94db3859e0d126d7c1df04b933f6045808919f9355e3d2907e9a570d6c685c1c5100d340e3ca907e99fb159c2d247a1894a14623c1c0670e66438c85690e5001645f23bfc08b08f21daa1bdc33d06f51da6224844d074a11a2388c3a1081a1af61f88529a2e201e21bac03d01d6104c03c42fba2e201da123c54703f312bc28f41f5835a04440bd41d18bce170a083c6330cc103ee0d383050289029613381d9214101ee03d80fb014a3ccc0fc8d7102ba056c7ad8e591ed63a8c26b8f6d22663d8414b80e91da60664043806709b63d9423d876b0cfa074403c803b020d07462068f6e820f08c478240a5814a03a4083412786b602b2083c1f5014b029407d8127020e3bdc76e815d1c86056c74c91331dce067477c84d71df60a440ed8067011211c42ac869b0d3242b489c876304a226041b98532820f049c05280fb020e01ea0b3c5710d79041e14881db00ce0224083829f02ce03140cb81b3036e056c75d81d11d7e1a6c3b591390e8a093413282c90bca3b0420a879e82cf041c123829100ce02240b382fb22663ee47da8fb7033e11c426d90e51f5a438c20583f485f70a7c0cc815b03a212320b3c107048e059c89984d71f6d059e083819902ce0bea083c2470522019c0448199020e0dd40da85291fbe3f8c238869b215a43a2294c1db00ce1a9429484db0e2211c423d90028e23405c23790068a534054238901a86eb091c083819903b6019c3b481b90d4a059e0ad8528820f066414881db00ce0224083810902aa0c040b383751fbe3f8c238869b215a08720b3c19909ae13940b386a51fc1059e80a846f2009041e0cc81db00ce1da4352810702b60742083c1db05221da419e82510db6432c0cc85270e22056c0df8cfd0f42059c08390428ed3056c75947118522076c033833d0d4a094436d87131c3a0c14294cebb08de3af426a8eb4848f019c0ed82910e2246240448529053e06cc18b8d0307260cec319825106ae43ac19c864309ae06640ae8247225914a60cc85290d4a05748c4824709ae3a0a388c15d1cd1091e1238e808a53057473842fb853e1232123c4711d09074675d84711d7d049e052829103b603ec03d81271a9e07446a78d7f1b56091c6c5829105f603dc38842fb85220bec0cc87110522076c0338089011a436a17dc05300b2348417d8d56848f06640ed80670d4a11c42378daf1b4245b40ed8291067a094436d871302060c143d081bf1c3907460cc8d2b0f06055c3b481d0824f01ec11b8edd00f6029409382370466091c1488e031e1e0bee0c482fa824f14a411980f9052208dc093918f0efd049e148804b01020664093477f9c06) (ReplayFast.packedGroup 6 0x392e2dd8c4a9b4b392c6d24dbb9c9636ea74bcac7184a04944e84e4ba3a2402a3f4cc93077e31da3f2c58f0b1a313a3e4c04d20991f1625485208f7706c409f47b18b563d92368c1e50da10126024840f0aee0f023d3c4830a3a15523c5c11122111b1e2b7843d0b5d1b060d983928bb7077411145d98bb2036c2ed46bf9cba349c1198e4a839f015c056402380da073c0358023235a34f2346c68d0d8e07da011c023039e01b420591988d03129425c4279869209e2141c19b050514ee89091391ed5114e287866a839f073c3ed428381de21fa0e7c157234902be8ee84110826403a030c2310b09008e03091a500e2030c037806d002e466c2b08023039e06140c3853b0822114c6f58ecd1dd202bc056845f04f60a0c7788ed11d92022c2368e9705221e9a29dc0711c2a1a0477941cf80c246940ae919b0ac2155c074803900e201b422980750d061b0c0e7819b03323a5a229c537233d008e8cd85610a4e158c03091a502ba047420080d1004a008400b8095031a1eec1ad8195030614ec28e84650046104420a845307ce14143e287c90fca1fa41b587b088a706340ae80e900e23fcc2298f04804701c40368eb700de01c47a1819b02ba03a406980d100460d6c1b0825b1ece0a448b190b11d4a3f5234fc19b01d21a7a340c0d10186008400b8191235e02b2030c07100d646948cd8da30aae01ac038806d1a72055c0788060813b0634071809c80c301ac038806d1a72066c07f806f1abe034c0688061239e073c36086bf21ae430c3c580fb060236241c5833b06961a046a651cf80e201ac0c68d1f01a2030c038806b0042005c0c28187239e02b28f1c6150995471620491c4a3c3100c6cf469f82b61a7c03a51df84da027a8eecff5082a3fda8edc74f0979348e691840d1c6d14c634e87670a614766124902aa3af0d6c0be51d58ed621fc33e800300e9449e8939142a34b466c8d28562a3a7076c7c151d1881a102c80f4f47a3823d1a3d8c7b12225473e6a691af86b205ea8d2d1af234a466a85ed0bd0e31469627b91a4a39b181417650118f261bcc85b500ba016105480851af80e201ac8d791cb9a5239f420a8e7ea393129c26551afa35e102c2068e8ea07740ec8a151c79e12466a8d7c06b235e34b28e2c4051b35470e30a860f09e1470614b9162a37f1bcc17851bd82b63aa2782c0371e0a02726f5c18d030e37aa3b6c5670eda1902769c4a71da519463138650a37715942bc51b983ae46428dbc6271aad46d631087a4885f0e8421750b9834242e28cfc0d10042467c0be51b38c3a1e963d28640a3631e4c37982eaa35f01c40358d31081234a21a2c33506891af600980050d7946b6038806d00d635042048d38a35719f439583f0a353102c2048dbca34f01c4035842499ff0b3467f4d3782ae34da8d2c021002e4682715c15b02ba38aa449c1cb11251a4e349821ca34734f40ab8d2ca34304dc1af813a8f730e6438f87b8a33f0d6c0c1519d82b60574719519b91261f6c0e5885ca33310347625197a0521c628c9c62d0c89001e341873108160fc40038076a3230a2c7c146698cd245f28c4c6150c3207ba8c3c26306b209728a6c29922f91ce607084770a1e0e7c22a842f229a1ce207ac49d229a1d22025c04b01ea02028c2d05d07fd3c3e24483fe8e77117c35ac3a508891a3e31a8660849710c42e187650e75026e19e82690136058c001800f1e1d026e35a90cb22721a3c12580050135460628781689e1f0a2478741d5834207528bfc4b10766186a8bdc1a7029519ae0d08103030e055c33550a9a152170a8bcc4fd0ab945c60558464a2df12142d383b3088d45b627b86d8a2cf459c8b688c9024627928b6c11f024a25128b3c8ef1326048456d476d8f261db42bc515f8c5a190a8aec4a722b318dc30d4647866a191a381c5070e0540fe3018605207d454e257851f100e13d28a8c3bb0b2215e28a5c43f08cd3bee2c2858300ba3bea89fc7ab0e82117289ec63709d5144e2958512a2770f241ed8032a267006c8bf513180ae02d2850c623214144a683b82ea87870f0c03c50ed8126024487651258c420b441b98f70a23b18bc32251198a02192200ac3a10029445e24c855aa20f13fc324510186e617fa874c5b90ca5439e83f8f790f2538ee71d81891b95437e30e8d56a1b70d9468050cd85da42f637d879d20fd42ee28184c68def1dc437b4285840a0a1285bc2cd05d942d627b8ebca1531d9434d50a58c3a192a851d07722211aee35d864aa143078c88850898f261bcc88850738ace15ea838c249107b20f40c4883d011a02440c38dc69ca71eb484387551ca5418e2158512a0a7129425d501b8126023c80d4829a0a620a43e081250fa520a6090811f1051414e3de87f302461ffa2d2c567049210ac2d2503f897640d617690298df61d5a80dc4a90a4538e6065802702a917be3d586750bdd1e263c487aa907b0234048808f1bc6063471c4837a03620f41b58836a0370d9c1b988688e2311d4388467b8cf6168280bc093011e12bc2a48524a02b02340478de78c1a379a186c629061940262529007a08214527c8c6fb1f210c36186907f0cf21e72397c2cf0e5d401616786f4a007024c047918a9fcb0dcc87a4fe386d643d27f0c093011a11927efc4a51d073a0c8434fbb8ea212e27dcc5cb0bf13eb630e863c9f23)))) (q (q (ReplayFast.packedGroup 6 0x94049866507060e1406e85f901ee11a24f9c2ef0c4210a47938afa88930bbc04b844913b718cc35342ef8ac2025c4ed82ef0852285c1ad862113fa41044f94a1786b6285a4f7c1230975276e177809723da1584214835b13b627ba53fcc61131127be31089f9141641044f74a7580ba0faa515c4a51db927760f9902c8a27048c81f42ef812e47b44ee809706b2144c0928a2b024a10a42b08a7f14ea18840f9908720ee41f4177860b097529d60928a7494ff30140e28cc494eb29d47428a80945718846708a871525144e310842915d22c243d187590a2628aa4eec09723da0d648b0809713ba1584092862124be421c83b8afd085229fc7428a72a4bf10a46568e85198527768b08125012e277492f526383e6491a92fc6211fbe32ca92bc12111e9492e895924aa2c3188421485a30c42025c843907d22c247b68f591dda4ba11328b0c18515ca12948b384baa06b0b3431191609e4f3c9c855434ba06a12fa0f1c62103c5025e04b86331dd20d2c33146118cca197c308834b0a41474616385faa36342ac57d4097812e45d621c9135a26a17ca744c58b0b0a0f8474446f78dee0bc23b9c77321c944ae89585faa26b44d42fd509583e247d27ddd0950be93b763108fba9d9b048c4604c61a3da264257ad1b120652b7e16380dc94d318845524a67855e0842515c56115e9281e163917493bb10a44edc6210b451b9e0e281bf11d91aee316865e8a1318b413ac5090c85025e1ad809713ce289c1ac80970d7629a4630809915be321c0f986230c961b9c51582748d77289c04b83590d75260e02a80b48d7710a435d86230852299c32586e7190a07cc85585b918be026493182748d772b6c30f85a2812f0d6c1ac8097132a1aec4ee898313b6289c50349db83e60efc310897f8f5a421c3aa876f1dba15f235dca2706b20d6c04b897f0852276c35d8a0492ff188421485a312fd29860f987af859a0baa35dc3bf0c421eb484391d10e861dbc22d826b1d99025e5138359012e1ebc092862114c21aec6378a8783e647d2530c1250c42298454383bf1e051ebe2148a270f5d025e04b812521d31884775c7ad0eaa192c37d91dc8d77026492b86ba95fb07cc1784097812e289e8f5925e8b4742ac2dc85f284e32adc0e28af0839b43a42f9409786b210a4138833b0b462b4c1df86210f5a421c85587430ede0a5422d8ecd0132025c0ec81cd105d168e55b81c50ac22bc2138c62123a2168c3258ad1144e16e4373809924c609c256aceeb0c9528ae15785fa934f269c12e47af8c4228ac57e8ad5077e02643d7525b859a496a932c5b924c70abc2fa4f278b7243c20f1c7ad03c60bb43aa860b09792a967938aa4a4c30ecc2b9525f888e497624285f2a4b707c41755259a3d6111a92bc15f1c31495625b81790a41494e1c086350cc54946092903fa07e439a927c59123ed49361d58481088d3f5e7f38fd708063f32925c4850bc549260e28998a48f159c87951b1859a46c2922c2ad0bf1490e55e91f715754906319861aa47f1c6417682cd163148f60e281bf12ad46fe8df907ea47704ac01952398b1a1644565519f812600cc09a919ea3df47bc4e04c558b1a163c62a412f87be04ba91bc7090c4e340a91ac62721cd48c61e892310216132a919c02310ed21c6011887090a7008c429523187a204d4265522f835e0e42914c6270c7d00960129228a45b12c4019463f824618fa915c62b06de194a914c0d50899489e1d9844ca44b18bc2755223824a4012910d083098140163119004a43b11348f5c3b32439269e14d91ea8dd706b4088817c861b28544f9833b06ca0e044d382cd20660c343c986f30eb61e8417681230dd5487e8d88640a43b0e942c147a58b1a1e9290dc7930c81486684090870f2641dc8e6863aa42f18a47d652158966042427a4e859d0a144a820d0410a25484e2dd8c4ca423049409188d0a37f46fc3c94513894a144a907c03305ca4836259861aa41718b43534dbb8a1613aa6d2cda51b75482625981511d9d481e0928123117d455e0799156a40b12142fc4db39b66420c8884e4b9c96314a901c3d508d148060928e82a023404481947578eae1bec85b51ff87a610828fed07705d947ee30e862115c147e609282ec918f048c09288c6a1f70dac87d51f7a1021e4c8894825804620928fac1e305e147ce102858aa3e308142c251ef838224728f6c1cb117147ae15385f4a3d307941518262a3cf18b433151e5838a305a8efc2c30bf53e2e23f8f8aa237446c32951dd8976182c17651d18ace3b0235dc621024a1aea07ac0ed01e9092e23c824a81370a3404d473980761ce2357c1a30d5d1a960d186a48f6312143d8400781da001a40bc0f3102d3d460338f50861f03b4187489d836e22721bdc29306f5074623e81d0a39f01048ef51c5881a47128c0c1a523011bae08186ea8f3f03c43cf479781de1e5a3d3c1b10f4d027601f809ca35f0aac11151ad86de422a8d2c1b7219109e615282788daf16a436b43b585460ed28cfc3a50995466e27c8280a333140c2ae516382e61f12826c6230c95402e29b91789fe7056c8e04f67a15e01da7a1c26706ed1af624282a70b561772334c6bd0cd13c1624581b70cba1552779c633095e15242754ee98a923862768c58d176d3b361df8f349d93163c2c98cd89d6f102c0574ea598a2) (q (ReplayFast.packedGroup 6 0x4a4c946529b86ce245294cc05b07ce04ec16a832e96432dec1b98b20963b0dbc1b58b1ca52f054c767529597422eac5cd8bb322c62e4a949cbf50a562ffa948c10d021e186a947c18303294886888836b244142268449112a51b2f7c5fa8be922c62f52352c1db0d494a2e03680d10722093a944c4b70a414a1e2a0815309e92b5e56b8495159510de2328769086e41625bac6270c522dd2942c58d16054a0e54781f316094a06585858f1599167e2b3859e839b189c3da81cca4ff0a7c1c9527d83e61842681cd03210d49ee1b78398a4f3187c3d24ebd877e3af2939c53f24e549de8148680a4eb13f42b14e1b8a6e386a939c4ff0abd49c61b78f24a4df149c2b04ebd877a307a57ec4f915fa3af292ac3cb0995277630f89dca36f187c8db42f18c3e07cc843876f20ee0bc4175811d0c124954265524789f23af2921c1fb040e00ca90dc61f205a420451585772435340e3b78d030c0215ea3c3c61f21021e8c92387870ef217c413392428a770a2429d4c1d877e0ef460e47b985661ee2936c61f1e4949ae08e9266a4d30b3409182eca4cf13ec75e52638c5e13ec321525f82463baa92ec12323e949561db857ca49f187c84052438ace1682543c2b31e4a42041b28787150e41ea8b0d05b1e6942368b0908ca463048c3a052258c3e498a8fec337232547de27784f1090e155281cd03920fd47b62dc85270d7547362148460a36312c430d519f8c3a47da3c4c2b30f11458e1dc8495210b421434051618eba41f434051298a4e0d948f350aba276160a820c5bb2455191e31885010c8d40be15985f09fdb07c41db858a9fcf120c2234f278246414a743c5d10be51d0616686f488b3129421583b9092a12e422c87410ea53a163148e870d01338600e803107cd331e028823c98d31eb424a842b0e853186105858a98a718a45a34c0b8c4e18a45b74abf8932126c55f4c078906121435d4c058b262b22584c4fb22bd1d0e3a1845885cb3f9c2ac8fec85c70b8c172803295fb047437a4af98c4e4332574c7b90ca52b3e30491288c2318447d64a938c52439a543c5b90be1112e1d2844a88b7129c22d42ef85de16342c98c4485df33742c88c52812f14ac32a4025812e00942b0809722c60bbc6658a0d038a302a542c3dd0b051c0e2b6858285df0bbc04b8025804a0d6c92e844d006200bc00f83b1233d0bbe04b84a905de1c0c926845a8deb188c37a4703812e0bbc2548703100e116e27d922485df158422d82ef15ee0d6c9248aba85df0d6c17745a383e640d2177c2ef0852188c2d14a8180a603dc05642ef88b60bbc8f68cc7180e0714504445b86b6116a52dc0810485116e22d8561144f2bcc5138ab884e309c44c949fd823a19ce30e8a5a88b70bbc339835b06b218748f6845a8ce70bbc339844b074a0ec454080968ce7158404b89fd0ce618742148f268ce70d6491a861d0ce6071452592630d2216445eb4a818c3a421c83b84cb023a473487346738c3a421c3ca90770ce527f6177842913fa18743d5877b21e216e42cf860121bd27f62b091ed246a27f46044a458952131c45683a500b60fa237bc11d216d0bbe04b82ef22c6303c50885610ded28962b681fd0b090bbe1778097144a29148b189c30c3a1eb435c83dd0952132c08e852102be063c04a8468948b025c25483dd0996047430e8a4514b7439c843860523f9291604b91630ac228ce5798a27838a2652512ca2705dd27ce2b681ff0b090bbe04b916305de15844f98a01138e287e0e588ce93e7158417789f317fe285e0e0892493e7158417786f7838a19be0df895c8ccb1bdc79a46118c0a487a177c359012e19941778611012e458c33746118952458c29089f3142e300c30e8429215616e4308861d143e498c2c891b717ad287e30e8a4b249e290250bc61d0852421c83b8795142e42ac2dc8611246a40bc32081f30b22296a50bc5610c3a421c3ca9033142e494c5b04a17a46a27f60e28cc885df025c8b183590cca0bbc337c61d08b7421c3ca90770cde40ba177c3590cca10a404b84a90a42057c8b192550ac2116c17785670c3a42ac2dc89fd0c3a285c32f86251aad285e30e90870ede13e48db8be122a22f5a177c61d17b629143d680990d721d0c177445b8c3a025c84387ad20ee1e5435c874308b6071481790330ce607cc9298a3293fb131c456805b026919ce91a902f03e62a1222dc4a90a42057c21481c518d2116c53e4665812e458c4ca8359012e458c25485210852199433989f3155a2adc2c8861d215616e4308924293e70f4491884cb13b7014c23446738c3a10a48438795038a19cc85585b90c2215847348af88ce7342c57846658c3a057c21485610f5a1ae43a18665038a2abc22d8a1e8ccb2894567845b81320bbe22d818f076e0474265409785de025c647430d86de084204bc09723da0c341778623085217cc2dc90ab19091126311863c870b19cc31d438385ba0d521a3c36f19fd0c3656e82ef85de025c186862d23ce482c22683b107660d1c30d430d870633ac04b82ef07062c04214835b0c66198c81f812506190e0e1c1809723d90e0e177925308520e0c316835b0cbe16e41c286212156188450281250c961bec85b8b60870b18b432f85b90c4210a48d8438393e6025c177844913b6188421483830b720d6c8558a0524a233621c1c44d074a) (ReplayFast.packedGroup 6 0x289413085e506720e347708f5d1d5e3e7414986c90d62435c8bd83051e72089411192ed25860aac125443b8c9e1614512801706b6166c963843b14c6096c27646ada5564832276c017144a2a941e68b9b0a16009c25984ed029e474406e44ed900e13c4276863725920ce41118ee11eba3e7475786b31e71193e1ad8a2518f2098400b8aa5079a2e6c2c281f1076e113c2f28119022205ac0af850b23ee189431b8339071a1e9c7ae8f9d0d5a0a4c32792cf231a092a327c4f31e1e193a63cca25002e2a941ad83cd173604442c2850b0f4e4b1a5cdc033251a2c3e047808d03292a0e11b8da48d5b2a0c3564aa587c23182531c2c112e3173c2fb401786c2005a46fc56b079e160a04dc0e50135005e00b85fa88b30f8c63040d58ada07f410f82df03dd005e1ad82c111be005c2c58583044a08c4952401791be0d6c22c92e70582005c53183e3079e0b0406780d501b24aac1c8897101aa0f3c1f180cf2556417431b81511d9608ac198424f849e08942c286170c1e0caa4b8c56d03fa087c0f748df92e207f410584590582005c46f85830c2a15ac265812b20ba298a46fc97103e208c4112823303fa082c1ad845925ce0b1c1578017079e20e405888df025613148c2929d25dd237e05888de94c7178c2f9497185820b1c00b858b0b0a0f8c2b682230caf0ce4040823e88b30b1c00b835b0ad2160c2c283cf07c63dec0f881fd17364b1c2548459104a214c01192330cae210222cd01b253e4a7426281710329005e2fd80170b06183c30b858b06b60b0411282312546005c2c1835b25ae1c0c630858b03e215ac22c82c10be6158429e85e2922b430c33f48df832a4b6446f44599072488455284591816298a00bc0170bf51ab695c929282db149c2af401786b646c41638f7b122a0b04833928d002e4a2c3568195011e05b2356c35b20ce4a348d882c71ef606540c181b10ac1005e833928d06b646c41638f7b122a0b04118822b0b0a185c30786ad0032005c4b8816d82da06524b8c195245e060c0a98330922b0b1c833835b25ae3afc95e81f1041616040fe8233044a08c41f38efb05ce0e8c30d8f7b25ce0abc977906709ba4a3446fc1951a4e057c6d98b0f122a25c446f8d2f11e92c3e73487930f3a2c3c38f839924f623de1b588f682db05b406e85390ac12a968fd8c79205a2a928d8c5fb25960d6c16392dd1ef60b0475f928f041646c495652f1836e0e42977cfc51f623d747038d831f6e3ce423a840d01c20a44334528f8582419c75f85850c2e183c356805b0be6178c8b791b10a3e4a3a965c5fb20ce3afc1ad82c725ba0b0495e81f1041616040fe83e71df60b9c015832f0c4a20e422c851f0a46091c0d880dc88b3116486f8a62a57b0b042c286170c1e15b4356822300a20ce411f4459a1be116241cc82510e2008c57a8838950741fc3c9874f257a2bd454152a58c2e183c951528f81b24a3a946c05b0275488680192c1006546c62f9848b0bc543ee9658c189c5718dc8d847a7900e1e9c279426f849209ba69bc5371c31349e7158d371a4d38d6133839899070f3c25584ca8caf0dac91090fb222209140af86f10b62148481b85b90a4e195a5cdd2c724ee458c0ef8e3494c747ec9468b9b254a320c1b58a62a53b024c94e52eda3d648142264a2d86de0dac51652eb86d60d02974d2ab22b12c3e38386f3161e443c8888a98961f2a9c57a8b0ea51305c494452e78536097a8acc4af22b14b96285913ca5c70a6c15085b0a5bb0d6c96bd2d71be131e663c92dca5c34ac42fa4b9b97422e6c5158baaa5bf01742c152dd994228ac66052db83be098296cc1ad0222055296bc5691df64b1a96ac1af030536ce489896f11e62374697c2491b651f3669787cca53b0e9401944599942116466a4e3581b6096a697cd3f1a5e056c71a52958ab239ca93bc5690b6216d42e69163a3d6111263cd29d18f134fe0ab815d1a7d2a0e5ab86811695116667a8c5d18f211646604a6394c614ac94a86550c0a3dc46754a6394c629e45368a8322c5320e6418c6b15ee31046548bb3077249dc88852a595da29e45d592a51979458e8b18a58a5a7422c5b651fb8c4647ea275c8071fce13aa968c2ad0bc544be08086c9225e0dea967c48707fd4ae695c8a96a59b18ac76152cb978e0d9c5bb4dbb8c1e18546dd52c9836e155406d8390a58f15a474e85b503be4ada962c2d522b1438606b80db07fe4382961cf0f0bed3f1e259811a8c9f3f0c3278fc6a58312dc0b892c11fce148a960c51f0a42111c0b8905ca57f05b4290430f80760c3a952c24924412c7658e92a496230dac588424b9f8e3d747d88fb70742167412552bd95c61a0457752bb818e03141c852b999ea09245e35013a02646a48104d7d881210546be520d8c6e483295bc5b50b9e096a8c6d18d091606c40b88554a56b0b6416d80329aaf18746058d56a5570b7c955528b80de034c94552b389ba134c30d52b1818e03242f152af8a821582541ca830a5629e2956c63707ce0e8c6dd52ab85c200ca81cc62720714aa67ba8fef067a3c028c6c48b231a035c2f152a78c0612e2952cb8706e62cba951c329065a06cc1c852a18c6e12cc170861aa53f40c4019812b09914a369468bfe97372e6c5d04ccf8cae32e42958cce97372e6c1dc8b92a53b31741dc8ca0a5272f1c6d98b0ca51b))) (q (q (ReplayFast.packedGroup 6 0x35bc6a68d5f1a720a440ed82690342040c40d91210a761b6c21690cb02d117d6455886100f6352403d889f261a033c06685e30bea229e06680cf0bc6229c457883b114a16ec1b78d949a9341ec98680cf019a17ec2ee4d3b8182006469d4d43846a161269dc23501023be420e858a850b0234048828480f701ec44fc89f1155347606680cb0715227e00c80c1232a0202436c867262a1f9a1c1c091011e0e041c1407b80f6058e1a288aa80f7058c4368d43113e20ec03d8d1d114a34ec1ab883106b2168c40c4d3b819a032c1ca8d3a9a3b024c04885b280f722bc41d80cd0052088c06780cb012602340418091011e178c2cd807b08ea0e4c430836f1a3a35246b6819901c60a448e94d43819a00a411180cf019602440478d591a8635842f18d8b0c2e0e4c6ae8355067a20fc41a836f10a1358606680290446024c6b080911ace16cc452486d80560064455915f232a13ec43683eb23894c6627d83ea9b17024c04885b49a7738e406680cf0122166c2f18d3b1b1620ec45783731095359e6ac859d1acd362e6b6859d1b2934ee06680290446024c6c58d3b1ac20c1441d5317819e032c7848554a62b072c44c5313a1ee20e244bc08d01c603bc68c41639156023c6a680911ade0334065802700520d14111883b1abe1c9436590c30fbe055469c8305020606846c4838b1e120cec44b81c102c54c461e984690b1644542fd530f900e11928f1c031005e0b9a713c3dd23c63ad2291c5231c4e147a29cc4390a72147a986c091012602820ffc56d03fe3ad2985c54921e14c2627e86d8a60f4a1457d4f918c523e443d753058c120baa981c1d7051645f2611cc23024a273a980c22304714bfe09289d6a5fb009428f52fb8aa21a9a97cc9e90246266297bc5d30be94bd62c68c84a13f03cc84f52f389ea13bc27c8f0e8c7b18ac1b9838e8a37187c31e43b18762146c22647bb8a461eec28f52ef9eda097273dc01d1cf54bb61ee84c68d5b1ab401952dd8c66154c33152d780c64b5a555ca291556092458052d780ca01a469c5147a28e450a967c58d140919462958650a59742d427b805b098d0cfe1b982d1067d4b26310862311d1042e085810f0a4137960c68de4a58f30445c1837316514b0e2d5825ca57b11f433452af84d6115452f52ad81c201e2952c5d90bba122c33152a3854e098a382d02b06ce1c1294fc3bb0af137a60c3818d1bd139267248dd09c8f375c0c48e469c7f062471f4e49831239026f2c1871bc91a366ed81891c910396020826d0d1a0392757cd8302b63aba949c02b07d14a3e7b6825a8d3f00dc34f417d8a1a05f28a3d147056d48ce00d9232a5170b441a04e27836205ea692ce2702b6349293dcd271175427e147909e842f07641338216a46700bc1f45221806200bc173832ea3bb055c6e549fb93f6232c0e589c2a39f274c2c78a0ea363013409d518d8f060fc48aac00d21c3004c7c1504d8df64132501c95f1802249c0e089c892bf438450181bf12bd43860e581c511a1434e21f8522a11711b424f421380ba084a7dec33722393ede19b8209057b0af42c24fb186de40e27d4c58d1a07187c6814f398c2a148429183b31fcd3c0e12285b29dfb18cc32f854909061112770c13111593ac692787929c27017494e41f98a9207e20b2c06322a9040601c8101030e03a40b2891500ed36ee22880489b67024415180dc9b0b11d41d083f09a5f04040cc816498f3097c12d81ed0b5d2e6e2b485b095d303ac03c4a638d0601da52dc2cf15f121de1b3883890e33ac40ad8d849083049485b4105820a03fc25d4839859e0d0240bc4071ffd1f3609286f48f4f172c74e437b851e205a17dc1a306f5039607291ce80230194869400782b6001c205905f0f0a004400182fa809f013c84747298c423c0a35bc1211d051ace02680808d63160c512913a8caf049438c43c180b60f9a069c11f219903462e88e1280db14ac845404780ae016c0ca401786be0d841ad85fb0be60abc2dc801710a621c401188771082189c1b58ae8802f005c02385fb058e44ac7f0806d0a7a1582036d2af01b9011e00b8aa5144a0d6c02383dd11be162c2c181f10c2a185c30784cb025605c4019806d01a2034c1c8842f107105c6046809308cd011e00b8aa50a16011c010806b00da04ec01187cc808f005c1ad8aa5089e28940c2857502e2160c2b5856904c2092c0238656873b023c0498522808f142c80191c3006604240a8811101fa0ce41c68fa91f8a3d747d88ee11cda3e741ce84050d92011c1e04657802e05c432b43c187821ca435b46578b0615ac2b4824b1b76193e82c84608497201c23041718a16005c5528a25079a2e6c0b885810496193c94492cf02a2470a327c60f0c2a2e6c285864e84970ce412580c70582296a327d0e1049613b60a884f1259e13ba125c3390446195c163823a82e3289400b8aa506b60f345cd824b096e05c4291843f04c2005c5128aa5079a2e6c25b81710a463bf4944818501fa009c96792e90a160ce41c68fbd1dc23d747038fb11f3a11bc04381a30d920a4c0738069217d10ee0a8832c885f0cac113833084970d6c512843b04c2193c00b8aa5079a2e6c07e850b089e0614259824b02a2044c8ee8339071a3edc7708f5d1f3a186c36484e709d21adc7e18fb10e7a11dc287842e8497161407e80270d5a) (ReplayFast.packedGroup 6 0x9f204ec0e900b6015c73e8e1502ba449c04e427d87ca0fac1d483a508ca4adc07b81268427017413e83eb00620ea41d2821306ae4ada1cec5fb1be208c47d7428583fa37c2101c2251be20d14111818f803a00c41f540999b6e103480640838c3a084203dcd8b0c2a0e72039c45d106201cc041807b1115020e041835d031e4c3404c418f831e117440f835b0fe616944104073850a01cc0c7c357109501ce142807301064c341ae809882630acc3824099811a023c0ca8809114a41c440c407380e611740138019234220c4098880880e7047419d808300e618740138019030a058409a813706ba18343d686b9031e080c3e880990f7d080e306850d261a06fc29d835d1025020e04180730bea16343e0880d04061f8a2fac0830e8617d414280730c3a023404787d9100a065408e81311fbe1f3a3ecc0830fb2080e0df82028e87020c039808d011e01ec0ca82030fbe16343a188048fbf0234047807b032a1f8c0df880c8f9f01cc441858d10f9020e04187c186be0a122d2c1bf0f81020e80180828a77218c42c88570db620fa041cfe101060a1429d87cf06ba0d5c039861d0f561dec409886310b2215c42d85a5107d1f3e7f08083050a14ec1ab80730c3a0d743e787ab0ef61f7c0df87be8fbf1f843ef87428fc306fc3e847df8fda1f7c0df87e08fdb06fc3ea47df8b4a06fc3e347cf90021fdc40287fd10161fb42b3842b04923b023a1c1bf0fb11b6e12487ce8a770d5c039861d0126024467c85b3115e16e4313838f10960dac430428588ba20c2041cfe108ba009c00c930d010604d43fa4083850a4c347f0835d0a761f7c3de87fd101610ac041809101260d743f6930d10160d5c3fb824900e6187406080190db602043fd8d710f5a105420987428fbf1f7c3df81bf10251f7e1ab87df10061f1c0df883e900709243f081bf10c51f7e1ab87cf0fa206fc42b47cf81260234048808f013237e46f1842b02c2213229dc7d5100206fc42c4285a61a3f8422e8027003204dc3fa835706ba0a1440088150a7620f2142c45d1fc2006401381370fea0d5c065809301220a143de87f70ffa202c3f6842b049239640ab8ea31eb60ccc0aa428586ae0234047883d0f9e1f7c142888110f2213440d8121013205846e0428586ae0a142158a5e8feb20ac3f98827106610ac3e7445d8fbe1fd408f845c8f9f024c046808f231e1f3c0c68dec8feb023404787f5032a20223ffc5030ac51fd608e845c8f9f024c046808f231e390a3b9c11f0ce51b6e1eb8849217518361ee81708beb01cc447858d110d1176339807285db180c86f420380e6216c2c6886480f7406c0138019234101ce039807b10d9058e1eb919a80e701cc0158027003200a48ca918481071fe40e5880280f73c24455407382c6020c1ab884b010601cc7de886680e70334065808306ae0e2c014822300f601cc455883b066e0d9c11f82ed0406206412488a521da1912176c08d012237dc01b80e1012602447b087111ebd020e03d8083115509d604c845c833b056c753415982b23992041c2ed068a1b6c0ce835b0196009c0aa80cd011a0064047813501060e4c31685f50f7a0ac420687cf04ea07143eb45f580e6057469240838032009c09a80cb02aa020c4148b090bea05743f5836f0f8517d604785f4833b1b6c0658027068a055417680cd0032023c1c5860d026a020c4148b09033a1dcc2face95202a05643de419d8fd606fc408408381260234041808f0bea37047218e3d1c82038401b8293033a103423a81648c1b009c0468019011e183236dc0cb004e0d140aa82ed00e6023400c808f0fea065436d813a8feb1f2c41080270032023c09a87f9023e34923b9c36b06de20d2176c08d004e006404782ed0c1b065409d901b1612183236dcb0910d2406c326860da62e116a184c40d015d0bb600c8027026a032c17688290612055427d9092861313ec0398d3f06110bb600c8027026a033406582ed22be1b6c40887f9212605543fa839306de183236dc08d011e391a184d15f019a032c046808f0f7a1fac84987c307261f2c1b78de685db00640138135011a023c17682b1081a0c2428087ce861310340df850110a90bb600c8027026a1fcc36d87f7068a1ef406580270122023c0aa87f50bea0b3417686f10df21bf43aa830906ca0d5430c839d09f6200482987fe861301cc04980e902b60c247188e2f1a460a4423a86688db70cec06680cb004e0d140aa838b0bea0cf430645f5812220f42fa8e288c1b02343068e2d0beb056c3de401588ea00522cac3d302e114ee422824911190a1612488450856210a03dc163050a01ec986853b0b2a17d468e8091109620ec43088a5103209241b38d6c8beb0d6c4308809037e1f7a2cac07b050a14ec98680cf019a032c8f882c30c1e17741ac838b0cc2229c430453b846608dc2c2860f0c8a22aa216c62304210a1603d85f5050a03340658393115634ec8c942b19bd63922142c07b050a17d468e88610676033401482230196024c04180270122023c0aa8897103214ec1588d751aee35a46a38d5b1a6a11d414881db03423e0a158d2d700f64c342ba80930106024404782b104d20acc2168d451ae234cc2ca81a108ea1dca29dc093011a020c048808f1a2e348468f8d131a32345468881db08ea06848c8442da5ae024c048808f1b42)) (q (ReplayFast.packedGroup 6 0x122440383ff00620ebc11185b50712178a058c05f01960aac244806f07f202c41c485e30216185426884af096616d482481e7043e00ca0f3c3d500fa109a085c10b039b08942fd413d8ca6189c667410b80be06dc0d780b11c321f8c20d83150486017c058838906fe06dc3f184890556178c20b8d0708360c940d983f9024e0c5418f8401035e0d940cb85b9055e042c16187cf0b4e04f41af91fb073a47ec1088c10827b079c75d8053027a07a450181cd0e0e2edc6568a0502c20b4c1a0439da10207320f4d24f039a280a0f3c1391a4e07a427181e7123a07144ab41e991ea23444bb92511295079e92781cc8217017c18f83250c36017c1c484890556178c18a8301035e06dc0d98197018a032c03785a703d200cc16187e101fa042a0e6c7b5039a333a09ec3010217118c085813d1afe355422b8d7a827b118c076813d1e1a3b6c75491bd073904f63e887d91f1a00f41938ee282173ed46c08edf1e223efc7d387391c0902c61fc805f036e06cc08586330162049e25392f281630aac8d781e7005a00742ed87c1016208b42fd40b1a35e00b400e813b018a017c244810b06720fe40d781b70b963d9432682ab03d2079c0d981970bca06e41618a25024e06543e780b1089e39b409e8fb51dbe3ab42298fbe827b03c47e18559209d049e1fc80ad024e11941f641278f9e109a085c05f035e46bc0f381e909120aac2f185b5005a00740db81b3018a17ec11582c3045a0e341ab835b021604f43e781271c32109c1db88011bca38ea400cd2724f6230c4678e85118909f613e92c717820d9c5b747fd96ce30241b38bbc8ff71fec593837317011fee1b7836b163109f6963836f04f91f3e26c84d10c351c2e3858a2f14720dcc525470b945a28dc1b38a3e8a770b9494d892689c740e446741b98bb6090a02fc2ab0f9e201c24492dd0bc6169c02f869109f2129c0859049258a0d5c770870b115a152c290841905f206b42ae81b91d5e280c17284e306de2422172c53b120d06e61728eaf12b1017e155805f03720074111833302a60b5476541b985561f3c1d5848925ba178c2d3805f06ae032c03792b5037246bc2ed802d0f831f041af813705fd1fde58e90fa8fdb2c941b98b7e89c70dcc29d41b98756032c95a8153258a4ba490684df06be06040dc410b900e1a4427c84a720921c2c456854b07b2042c95f813480bf1f3c40383ab019601bc02f81b509aa152c26f84e3209217ec115822d084e0f5424f87ec8fe72fa44e38125157519fe22e894a81c313a430d405f8f9e0eac1558807019601bc2f2805f2092477c2fd8225045608b4070841709b2134426d867f0fdb19dc8d7467f9d960b74955846901520d8a070c44f0802032c037842708be0f54070822302a6127e9558eca81c300b49468e071eba39b401f8d8301c24ab433f86870d161d2c04f826b1e563cbc238849e80bf477c25792bf09120aac96e85e31d320314059805f0bf51f8e0a987bf8c6e13ba02fc7cf095e122415592dd0bc63a641d5880700de0894115822d00be46bc00e87bf084e136433b405f895e4afc06581531d9618dc27792ab082e04e402f47e18586118405847df872e379472e47d982b61f467508ddf1d364abc75544579ad64abc68d445188a23a0422a8dd488a3115c2288dd28f9f0aac24492dd0bc616d430b81e90446054c76587c1845617ea3dfc03103d216141f6478f82462b423a1c7e919b1150e2a186a68e7711448454705853245a2355c1af023517d61d283ea852b0a5473845a59196279c09189948a7723dc47c445da422495c4cd427d86d62c6a109c36b06de2c5a08bc11702f5080e1b78b1083132d2c5d1836717d500ae784802b015f30fc49981cb17a100ae2fd82130056027607c8051010100ae2f9912b0bf602bc04e8189042609f422e840d081200ac0db81b11b1a354427d82031ac60a5c18281d50d521aac8568735130208746b980130b560fdc23a8daa805717cc05785fb0312084c01585cd2256471c56f427d8a7602bc04e827d081a102469e427d8a7602bc04e827d0816350229dc5fb015e135c0c4445da38e17cc2fd80af013a0624109802b04fa102c22e8d93058e1a8222ec0af013a09f42058d87238e17ec057809d0312084c015827d081603c423782c7045641546b281b10f1e354a13ed1c70be617ec0578189042600ac6dc80e91f82474482a86a1036a06c47f48ec51dfe056c13e82311e5a0e7601d832684fb17ec182822b1ea5084e057809d0426471413d8fff080e36e213dc40b23c1084e2fd80af013a08dc1098fc108063eaa109c40508123e9a0c4ca830c9102be26a84e30c85027604e91c70be6173489585fb031236946d480af0056084c56f402b803200ac98693188427027480781891b5203b42fd8197036a06dc75c8fdb02b63ecc1158f46831302742fd82371f6502762fd809d01f2020411b80511f4a103c7d7409d8be6173489585fb00e637846d2809d1b46103c6cb827b1e1203c42aa8f05036a06c427d8d891a72353410181031abe084c182846d03aa368435185ab0e76430c6b78d1f03121b2213dc5fb0be6471c13d81b1058e415213dd18b087e45bc27d8efb07c9084e2aa8f05036a06c46c48d390f1e353204ec415015e13ec2f985fb073a0f9422782131e3602741f583a9074a119401885b504f6) (ReplayFast.packedGroup 6 0x37040d185db1b8a019c04381d30d321cdc6ec87b19baa11bc2728dd08e8f196430d473788e23752393c7270e6303c46ea472d8b36461c6e347279bba04446e081a30bb63714033808703a61a4c391d0e521c6042c6e88715a1c20fda349c113022211fc23e8dd920ca37422edc4e3005a088a2ccc435093b0cec3e041d3805a0a1c0e9822303a614bc6e4828d10310d2601691af0b4e4a8215dd1811ba509de0a590611b09097616385dc83a7371414b82911b9a371c1a48dc5000e0a1c14b8dcd0522371c14c8ddd005a098c2d492a1071506b614384710a4e001c3c583172212370407e81130966136c26e8dd10c36102c0d68dd30a1e3614396873121861d8c8c08535067619341ca41ada21200bc3c581ad1b9206d46ee8299045637120dac4850b4e3d920d6c28f051237743d88dc6832f06ac0f383171b9903b614c917d0da61d2c38b80ec81f711cc6ea4049851603bc244819b00ce106c1ff880709aa0e6c1d18dd31bb2373c7ab8f330e4601246ed400781f6343c00384011baa031404080511b9e103c6ed40fb800e375405cc4151bb5001e6ea80b908e2376400387d11ba102e66eb80fb1a1e001c6e8841b1baa06b46e681b71bb2156407880b9057637140cb80c51e9202046e1805103ae373c7c182991bba376c13b825c835b001c6e881ad021636fa0d6c2bb1b8a375407880b9032e0a5c8bb40b99baa03c415d8dc5010e02e46e081ad035e36fc3498dcc81f7375407882bb1b8a06d40438001001237040d681af1b7e37340ad8f6701f506d66ea80f1057637140cb8cfb036a45a46ec8297051615646e685db228a1a0c361821103a5114620d8dd684ef001c6e883ab0576371414b82911b9a371c0d781b70f6109766ea82bb1b8a019c0cb80d71ba611441cf849d0e921d1c3a287270e6e1dac6dd843105220a2c6e1859b1b8e37240ef827704b9001e15d8dc5000e36fc0d98dcd052e375407885991a1e1c36205846f0cd1166615d8dc500ce37540038dbf01e211bc0d68dc1010e065c0d98dcd052e439487180c50b3202040288dcf080643f22cccdd508de001c6df81ad1b82021c0cb82bb1b8a019c07881b31b9a0a5c87290e31bae100420e90fd1b9d001e6ea80f108de0aec6e28067032e1c346e681af1b82021c00390e521c61ce41fa4007857637141458dc91baa11bc07880070b311c366ea846f01e20aec6e282970d2516662cc8d0e8bb706cc251c15b1b7d0dee14c837a836b0aec6e28197036a06dc6df8ff31b990de6131844d06761c321bbc41510290aee2e382bb032e056c6eb80e91b7e372c0d981ad036a089c1158dcd1b8237646ed8dc31b920a34043803b09b63744206847b02c90aee1bc80ef0946065c06b8dcb045e089c6878ddb1b86018c15d87150d0a376437785db1b9a0a347ab8dd3072e3d0c1bb82f71b8e09946ee81e52585176e25190cf032e06cc0d78dbf112a051a251c67d0576171a17bc28f09450aee1bc82bb01ae03ac8a185db1b850aee18f8dc306f22034687803b060203ac03a867d219e0bdc6e583190576376a17bc1b3035e0bdc6df481988ae373240ac47102c91c560da81b705770aec6df45e589aa37622e3c80d1a1d0de62978dc8857714bc15d42f785ee370215dc5c71bba343c0748dcd032e036406b8dc9051a0e5c38a830106f2437432686ef057617942f047159a1e37341cb828d01d20c7c6e1914704ce02fc6e345c79a1e03a46e6852f1b9217a43cb86ed063e43fc8a18dc28a5f08ac6e5437981d20e5c38a8378894717a415d412980e201cc06e88a905520a7c6e38dc51b9202240ed80eb232204a420a8dd481db0a6423584870902171c6ec8dd51ba6105407681d10a5e128a409c0ed02c90db624c81d306da0842408c4890bb908b611685971b9120361178dca9017100420983ff0746373a404c33d02d11a4e0d38065060a1a4c87286972206003c10e46938012002c34948058bd6455a401c7d11bb120066df83231b991f8e0ad87e182aa36fa3ecc02d0552115c11147d189aa375a3e0c59b04c51de603580f901b91dde197885e8eeb372c18c8dbe8e7310246ed470581da01e22e0cdc90b3308dc6e540f381e617b42514597801a376a15cc2670571138e18c8dca8763120c1d84457862a372a229c08923a50fe66e387dd1b810f0e009914c843711bc6ea41298e4a1b4c38b81290b3616746e983c31b6904a61b285e9051604a42e0847f0c9a37640db845303b6371c15283f904360c041c944538bd20a2c67d917d0da61ddc84c859887f31b4c3bb90f50b31097e2f4828b07f20224043800b1b8e37048c1917d06a60a9413286d304be1c5c2cd85c287f30a2c7c191b903b6370c13cc2791b8d0dee1bd8704878706640cf8dd90a3a37021cecdbf09ca37621bdc00100160f0a0e8c08b08da45a2006c39d06f6102414785eb01e611bc0348cfb001a0fc439990e30eea1d943a485970b3207442e384a3249e1e8c3da877919fa43941b8852f208900362f5828f01e610242378069001a0fd439990e30eea1d943a490e50b32171c25183710a5e43d21cec40908de1bb487183f4864b372414780f308164af46e2830f861e0c7e1138dca861f0c3c6e142d389ae375a0f4c65d0725079e0cc92d91b81042e26d8dd681633acc41c405f8216017c0db919522f202c2085c05f0556))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc05b414781de004c6ee80fb1b8a03846df80051ba20ab46e68305043602da009c731000a374423e80fb1b8a03846df81a1010e01940e9869b0d3a42b439a801281f71cc40af80fb01c236fc0d08087000a37440e98dcb045e376c8a78d0e81f700146e880e1005a11f46ee82ab04460b847e340b781c236fc04381a101fa074c34b4011901a3712002cdd5100603c4017800507fe03846df81a908e200442288d0e802300bc00283ff080203846df81d301fa00440a3887f20be0004531401181c2128a002c005060203846df81d301fa006c01680db019211ac24384810912088c6ec8dd31baa37746e281a9011603c443f80110102056c6874011880211441bd8d0e800b03846df81d301fa00142358487090237646e98dd50352022c0788696800b00bc1ff814b20be1a0c2288d0f000a37140088dc91bae105c0f38dce8023009c0038011053a459407d825d1ba900162288d0f0296417c34186a9215a10040e9829b000a372405b8010800b10040e9800500f10a6e5748005800a08720a5c0e11b7e052c0d48802829703846df80fd029500460708dbf00ca074c07e8011053e0a6c6e68dc7034e0224367873121c900460708dbf03a603f40108027000e03743bc80df1baa343c0ad819b028a004482f80010d0602e403b42d38a5e371212ec46d1bba374c1a4825c842f121c2408dd90a1e374a0f3c3751bb50446182821c81c3074c07e802f0222044c08a8dc1010e03840f382171bba0a8415682a7055637246e68dc71b8a03bc19e806705a637442728dd90fa2374c8c08477217d0b4e07082171bba0aac6e282a71b8e076c0e9917d01c2085c6ee82ab1b8a019c0888dc1055a37341538dc7067a076c1508dc901de079c06d808703a603f401786cb220643ac86190e504a205a423a859b05a5085e17d86cb01c2085c6e4829d1b8a0a6c6e381db22990bee0888dc101c2085c6e4829f1b9a0a6c6e3833d053a37140ed81e701b6074c07e802f21d6430c12881690b361674169c50d089a374a10bc2170217042c6e8421785a6371410b8d0f00c604446e080e10552373407781e7010e074c23e869b0dde0e5c07782f71bb5085e0888dc101c20b4c6e282a91b9a0a8c6e3833d1b9a0e5c07782170452370a169c0ef05a6376423f81e700ce04446e0808703a61c8a009c0132299079e0888dc1034a10c2070c39f1bba1a4c0888dc103320f0c6e9839f1bba009c010800703ce037406f85db1b8a019c04381d301fa00bc01686990d36432c3b280e108a617246e3859b06f103860888dc1033219342ed8dc500ce04446e0808703a6009c010800703ce037406f8699219610cc6e883c31ba60bec6e68115022603f401787b308a60c046e38395067605a4286844d0b5a0382219c39f1bba009c010800703ce037406f85db1b8a04446e0808703a611f40cc87830e29004e00983f687870e7c6ee80270042001c0f380dd01be176c6e280670222370404381d301fa00b423c83c30c9a066434c869b05a6114c86587651bb2371c8c0849d0b910f0e1cf8ddd08f2009c010800703ce037406f82fb1b9a176c6e2806702223704043811303a603f41e18dd102a241941ca8dd90676069485f9180873f001c17d8dcd073e05441c943c3804e008400381e701ba037c17d8dcd0bb637140888dc103a603f423a843100ce021c0d287b30d320c048658395067646021cfc0270042001c0f380dd01be0bec6e685db1b8a019c0888dc1010e045408981d3005e193432d865d0c3637640d2839f1ba611dc28786990ec614d21cfc5a71031079e2ed8dc50e62079c6e381db08d604446e0808703a60e7c6e884871bb206947c1439f9baa176c6e2873103ce371c23580670222370404381d3073e377424584851bb2374c0d2873922e50e7e0ed846b022237040e9801b229a1b4c2298735034a10cc6ec83a10906374a181c0e91a1d079e17d8dcd0606372c18b81e6860711ac2ed8dc500ce04446e0808703a6006c34c869b21ca1a7486590ad21c61cf41818ddd073e12046e88dd5078610ce23580c907e21e0420080811a1d0e7e0888dc1010e074c23585db1b8a019c34c90cb0d3a1cf418180fd005a374c1cf826306764604218c2d31bb10e7e6e98ddd08d6021c0e980670d3a1cf487290e30d361d942cd8e9d073e143c6ec84871ba237541d085c307e2125c218439f88d600bc00d843508660e841cf844f1ba2373c1f48307882e375a181c46b01fa00b4244848b090a37446ec8dd30a1e46041d0859885f7176c6e280670222370404381d301fa00b40d187270e621f0486582fb08d6122424584850d3a37446ec8dd30e7a143c8c083a1067a1cb421a42fb8f82432c3938731022237040d185db1b8a045408980fd005e00b43d884e905f6374c40a918720b2371c286880885f700bc39384e90e6204446e081a30bb6371408981150f621f0438990cb01fa00b467d84e7230e178c6e3864d0cb20cf417d861b02d20c1c181851089cf019c2cd84e70c3616a435244e98e4e1cc40888dc1010e074c0d185db1b8a019c0178113022a1ec434e873d0f82432c07e802d1bb2206c6e9850f23020cf46e391870b52166c30d8435074213a46e8481b9b82205440cc52108992056033859b0b561a963528dc68f631ec46ec847b08ee37446e987d1836a03823e0c7310222) (q (ReplayFast.packedGroup 6 0x370c01d80b902c900f60ee8776804300346df8dcd034e000c06f80111a1e47040088d0f0946003600682d31baa00446878dd709b6135c6e88dd908de067c01082971b9606b46e6400d821637240068dc508620a2c23d819f0043000c06f8020801b001400384e302a9000e0328dd1000600f4243800d1bb100f601e8dcd000601bc0328dd100e20044687800700ce36fc0d081a91b82376404786a1014a377201ec00300ca03ec6e840039baa01bc0328dd100e203b40018dc50516004468780ef000a001c0a38dc70282373c01e84110252059433e808b001643146e9821d09020c0445480491b99050603780651ba203b40018dc50516004468780ef00c60e8c0a0808521c905060328dd102820ffc88180111a1e018c07680ef00de000c6e2828b00ca37442408dd3011644b486180db028e371c00381491b9a052c32683931cbe0c0419d8353043a3704007821702d1052e07680031b8a0a2c07780111a1e018c03780651ba212046e9808b0d3a1c5c6ea84891bba17ac3c6826501b6051c6e385c51bae166c26884d925dd052607680031b8a0a2c07780111a1e018c0328dd10902374c2438dd91eae1ba46ea84891bba17ac3cb41479baa01bc0328dd101da000c6e2828b0022343c0778063000e02240ed8f6b21ca44e43b290ff0252373c1d18141100e3c3c1ff8dd31bba036c2ce85eb213e09442e2836b091a37320a0c0111a1e375487f81291b9e01941838dd0825300f4208870481f7069c0d5839c814b04a46ed406f9bae01bc39b8dd880df01940a54067821601966ea80ed0006371414580111a1e03bc386400381da0abc0088d0f00060aac6ee8dd500ca0c946e8406580ce000c1558ddd01da37541548dcd0546371c14380ef0022343c6ed8415014a370c403806480cf000c1558ddd01da37542f584730546371c04482a91b9a0a1c066806f01de00446878401014a370c0ee85971ba2376c40180111a1e018c00281ab06ee1dac01a874500cd029604480630076099c0ec80790cfa1a1488286ef049a44840a482b706d216f43b5406583ba03b40088d0f00060a8c6e382ab1bba0a1c06d80cd00de00146e9859d00ca0dd46e7805d00660e8c1d48dd10b6e1034625400380063752006c1411b95000e03780ed055e004468780071bb601cc20a80dd014a37440068ddd01f6122c24282231bb2374c18081470eea09dc6c280030e6a1a1c079414985120ae20a0c197035236fa076c0ed1b9103ce205870481db376c0088d0f01da01bc03880e91b8a37442068dcb0462370c0eb803b00f219f439590c522fa02f41fa40ed85a603cc6ee80111a1e001c14c80ed22d6371c1818725218a19f40a48dd108fa05020a4c0111a1e202c0088d0f00f200f46e78dd70746105c1ff40ed85320044687846b0e6205046e88487090237546ec8dd30bce10540e880ed034a06ac0ed8dc11b9a371c1a98f4d03ae370a0a0c40d0cd103ce03980111a1e001c1508dd501ba03c42358489090a122c6e88dd31bb20fcc045873321c642b4388803b1b8608946e28f510e4a09e46e6406780660e8c1d58dcf1ba6103c39d40118b8200446ea4049860a1f82008c0111bb601246df814902160a2c237840901e61d2487191030281012614580ef1bb6066c0248dd108de10248c6404983360a2c0338ddb0bda03bc0e98dd703ce1a6c37787971b9a372c12f82351bba01246e141e788e217920e9cdd70116374c20d8806829713546e841498ab210c207dcddd090a374c2458dd90e720e84045806901e211ac0f28dc70512067c86040a59b9217b40778489090237746e980fb03ba07946e180a51b8d03ee2408dd3090e37642448ddd01de001411181470b8e105407d4147835206ac40040fb80c6022c147846b100a0594799803507464172070c301029102de2b4858880cb001c0378db31b8e1a14377867d0e42018c03980dd22ca0aac1548dc91bba373407785e908f21dfc17b83710529004e0cf8f56800b00146e8821b0e62004c6e280051ba203846df81d303360082009c0130546371c04481d3053a372407780e11b7e01941548dcd034e439486b80fd10fe1e148ee822f1a1d004e0708dbf03a603f40168731016e3774009822306021a5c0d387d91b9902de6ea80b71a1e00141878dd0816f00141168dd08027004c6e0802f005a02240458dc71ba612142d5826302f21132010c78322aa0fda009c021002637740708dbf010e00146e881d3004e001c1508731016e1de46878dd502b611bc85c40b7802637740708dbf0342021c0028dd100ca074c23584850d3a374c6ea8735016d00860098ddd01c236fc0d08087000a374403281d31b9203bc0a5869d0e6a00842428dd31baa02de1d0873907e100866e480ef01c236fc0d081d3010e01940a5869d0ece44b487580fb1b8a02dc1828dcd0602051c0098ddd000e43246ec80211b8e0e4c07d8dc503b603846df81a103a600bc003864d0a6a14342878dd3089a166c8ad402181c236fc00380131bba37240a380b7060203ec6e283051b9a43246ec80270042037407781a103a6021c032814b0d3a1d9c89690c301fa00bc0f3864d0a6a14342878dd30b5611320f3c00725620e542d5833b0575052e0708dbf01f6371405b83051b9a0c046e48147002637740028dd1000e11ec0f48dd8816f00146e8821b1b92) (ReplayFast.packedGroup 6 0x1e8c87b86f5023e249414b891287ef287466a81c51831038e1b0835906ee280a04fc0e3013d0fd6248910e87e7412c0e289b687e30d9c94543c3a4724a021bbc5491dd218cc1bb425d86c20d64317825d0a923ba41bbc663022e0dda1d0cbd907722f321cec62107721254394818d227d0976317836106ba0d6493186451e120e741d08a27059e1f3437a81232422231c45f825d066a22ea1d9c1c511c50eb60e5898887430e844748ab103962b621d0d005074226ec4f181cb11850e8608f83a112310e761d6890d073a2dea1d6c3ad11c20e7455343ad8c420e5477543ab823e0aa430586f4874307144a142e18c2e0b848554087877a021a0bdd237052d045e31b84af0a924c2c7748663022e0e1c1c4851f090a07d41d9916f0b4e05ec767802d1e4215cc98885dc873f049445f439d839606fc4d94397a07e0e561ca89af024622f21cac125023e24321c9c4af0a923ba431981f509dd0dee2a48ee90c660de63318377835e066a1bace6502ae3a9a1b8c95b12460714466436d99a6479450c436991820d4e4dc81cb139d0d261db8086822f12bc2a48ee90c66198c92081af022d0cf68a9833b89ae07d470c431b86362bc2193c7fb0ff90c9629b855e863f172c985431b956e072c477429786d620e20ccc5510a5104060cc8100836b0ecc0da4111852e044213dc40904f50bee01682fa8137068c04d40bd8aae02f2188c1871a5d0c3e27c84cc860f129c965406ba0ce4a62027c06b009d0c1682292d28607188c81642fb80364b0217bc1a3225d0b9631b9286837306e412042df8c3a188c576405980b2423a169c51d20b10b1630e90871f5a1dbc300915085771524779924d1c390ae631785491dd2479c3c59152825f0f7446f85830c2a15b4265812f24750ade2a686a6855b058480342a98c421ada151c2ab0481029e0538436853700ac89a429599da16ec675419d833a35e2146c61f0c423092143c56904e6005a13cc43f0f7612dc09b805b00a6452a13bc5b50b5e0a9c2f0426b8192031c2f04269a3c60eb212fc6230f56192c3b886fb260a15ea01ec03d0c2a434a12ec62b06de0b3431190810c96195437a86ff0e1e14ac761866b25d5094e311925c84a3188c92f424d82ce16d2116cc1d18560eec631421d9d3e20e2080c15d0201086e30b82e105be42aa10bc11f024626ea0f4c3d30b15079e3df913d02a23cea0f2d04503bb1ed4383875b2135074e00e802d026d0746016803119c23a241f541ad80b6123a0d3c5a5034e048409288f0834f251c08f8adc834b015c24741a1a54e41fa0cdcf230cc5065e1b3837317ad03ce14b8812811703cc23791aa802b022c00a4169821e48b20b2d2b50c35052e2e58106800b0014764814b0b22335a0a5cec919d90526018825b04c20a9c36341478ae200f20a2ce210b0d05062e5866082530b0497b410b8d622894710913b18c103ee2e784a081eb0f7c26540ed817a3292070c5912365037e3018e82817b037c05e831281bf189c65d40bd8c4e02f465d40c3823e1bd205ed1b3018618a4302861d00e6037c05e85d30ba22d446528889196a14fc680925306ca0e245d380dd1ee229cc16285fa81bf164c65293091865030e30e85cb196e32948b68d0118fa0d945f89081210e1c6c83b83990c0a0acc539836106ba27c48fc8ae6817b382465340bb8242048c4c840b98242048c4c7400b801637fc6f982671bf5029614884528113129c9764087824a01de8cb84be80e316e45cd406f84b244ec683406784920cfa032ce6906de1e7481c871f0b723eea024c2530b6900f621f85b48043188480440118c2e183c194400f88be112a006c2e50a760dbc1b989088017002c7ac826b1e15002e13682691e0d00260d78194800f134c26e8676800b310c7a087e518b1000e2ec85e1090a16d2000c0011b8a14bc0028dc88003372c00082911b8e0a5c6e682991bba000c6ea828b001a36fc0088d0f02b602f405d80df19f6001c6e1803b22861a0c34386c30e96376c20a8009234a1f746ec8dc10ab21e7c193836d01e90026000800d1b7e0044687815b0006037c0038dc3228619f486780bb01c1001e000828b04623722002c001051a37341448dc70516371422b80be800300046ea821b1ba211c44014001801a36fc0088d0f02b600040048dc5000e001404480871b8e37040f28f4f06c21a52004c00d1b7e0044687815b000200346df800301be0044687819b21620c040038089010e0fe2003c00d1b7e000c0cd80df0022343c03191d48003000c06f80111a1e018c0068dbf1b9a069c00090e52206435c0038dc5060a0444007917a800f00840088d0f000e00ec6e181dd0006031c1114007804200346df8dcd034e004468780630006037c0008005000e1f8c84e4001804237340068dbf0002002c0048dc3007a19f48628111063e371201ec00301be00446878005000e1f8c03a40098022343c004800d1b7e000c06f815b207500860068dbf1b9a069c00180df018600446878005060200846e2803d0112022c0048dc71ba607940248dcf1c26370c0ad8145215e450a024c03d00120004180800d1b7e069c00180df0022343c6ea841102b63e2403b403d801a36fc0d3800301be004468780630ed619f46ea803d0252373a01ec00d1b7e069c0088d0f0006037c06180c1000a372c188831b007a))) (q (q (ReplayFast.packedGroup 6 0x10c04a80870cdd030e1678afc8087025402181c500860d8404a81cb1195027e07a821c810f071404a4043818602e41b0835924c6025408c8265008627b463d8ba5232a30bc04383491945010e9318043136606fc48740438086278c463825c8087010c0df89428087058425281250cae06ec37886f90eb243dc35c87550f42145414b8e03097a11dc22a8043013e14cc3b08688812b046405d80b901860d841ac81e516fe2fb44df8bff02c2498c5f291950cae049425286f10df21d6435c87550f42380c25e8429012a0edc23383a083cb030c1b0811901760d641cb8bf5137a2df49318be3073e2fbc04381e4873f0e5c061835906c202ec5fa926317c62df44de811906930d248f9439781760e7c1fa8361142e0e5a1fac36101760e7c1fa8397872e271a1cfc3610232188c3a88f27073e414a228d02920a5100685b908307e10fd60e0926312310fce49681cb185d0ece4de89ed039623121d6c12304b90e5e93189ba858b18cc1d1819907fd085e30e92188177046405d86728303080c5ca4119823202e41ae8181076623b20c0c11901720d740c081bf156906060e0811986ba0d8405c8a7e81eb060408c802f080102ee162835d06c202e410b80f501762ac40e588e8858b0d741b080b9042e03d405d82c511c6071445c42c5842e0d741b080b901ea02ec09083ac81772b6405d88ec81eb02e41ae8361042e3ca41cb835906ba0d8406180b9023a3ca410b83f5248e129c26582c50796100456484a70996491c41283b701ea2c041f9827081eb129c07a84cb07963f849558435043a457221ad2ab006615c48ae42c586b20d741b080c301720474794821707ea491c21a8453058a26340df88e6858b0b14228445386ba2b22228c8ef03962bc221acaad155e2adc162c591058906360c681871bdd10ce00c929287eb491c41284a70996320c76983e3072e10cc98687f4872f2a7c4c281c51531085e794811d01860d841ac839707ea085c25384cb02c6320c1f1843510a610cc4ce844b823e23e221ac7f9023e1f2a219c4a725564574710821d080305fc06c81b107fe4a5a10bc361072e085c48c8361072e481a1fac39706c2481c1cb836107ea100448e811f138110061b08397023a491c07089b9023e245a1fac361072e085c48c4397872e072c1b088cb038a0e5e05c895901720d8408f89fa837b14ac0de439582c20fd214fc391053e491219cd015101d083e1078582864b117433f89eb023e2b8a10ec6170c2a054408d420f9c42083c2c541e5a32a2f2a0dec16103c905ee06692ab0c6e431c24f4079880201e205cc56301860d841ae835909fe13dc05c817b037a48d44fa83f913d209744db41bd9dce26620bdc0b9037a13fc1ae84f701860d841ac817b037e23cc326843482f706fc10e83f9024a0e540bd81611281087610e894914b6243210ed03f12a6244c82982cf02c21d3487b92ea817306f427b84ff01860d841ae835901720c9419c8125207e0e5c319853f0cc60d940df89531226414c0b0821c872f06fc4bb433986720d9468081bf12950ce60df8941121a058441c870920ee069c38c4325864a06fc4744325864a382422e4325864a06fc4704325867218cc29f866306ca0c940df88f2867306fc47a4325864a06fc4754325a0a605843a6875521ee1e6c70f834081730d841ae899506ba13fc1b084f701860d6405c89e6838f164c8d940b98aae071c4fa88c5136203b405c90bc838f071c1cb89b6838f09740e383f884bb465c82941c7834e40fa0dec4f709fe030c1b0835d06b209940de81c71376271c4c48513117d071e27b825d038e49445f1891917d62dec08f86330a7e198c16781610e320d9487c425d89ee2acc55888e3041b129415441c789ee13fc5fa8be907f2306482590530c6614fc33181610e9a0d9498941bd86ba0d840de8359038e2acc5588abb11c6048410641c7a3f6071c5fa8be907f23f7a0e3c1bd23f6189c0e3891b1232129490041c7823e42f481f8b7a837b26f44dd89c7131248a445f40c386c20d741ac826504ba0ddc06180e3037a071c4e489c7135a262445f82cf042e2be20e3c0e306ee071c8fd908720ee3b9c21941c797d6249c1d58abc837b030c1ac80e31a6e057c2ab836106ee14341ae8325038e06f419c84350cfe05ec1ca43398242047c7738ae2837b112c0de8395024605ec4f541c7864a030c12e835d06b2038c8fd836106ee0ce20dec99b130e1fc43f78e6906d63f8c3ce903908fe06f40e3871f0a620a3c88f444b91a222e40bd88bc886b3b9c47a433981c619cc7738e5315c50c961b0825d06b2030c071832506ba13f469b81f50a6e0ddc21a83390c6e454a1fcc44b25f2048408f8ae0867304e41c68339163a39941fc844b9292233c09288f287f307d41ba4325864a030a071c4f70649030e06180e287e716443b640c387f209741b08ee7086e12bc290852704ba0d641b0835d04ca0fcc1b580c30c461142061c6550c0a112c57b8a0101862572225c1c5143d10de5ff8a17138d10ce21b904a87f310cc1b0835904ba0ddc1fb835906c2057c12e835d04ca0fcc2258abb059e0fe2225c44b08a3492457b444b86d6188c39743f387e62eca21bc7f30e322aea21aca1d161a2f1c9118ca088670d841ac837708633b9c50143f98c461e8c87b83f9138e0a5c4db43f98c46) (ReplayFast.packedGroup 6 0x7420b4c02302d1079e01181e682cb008c0b240fb804603ea269c0230eed13360118e12896f008c710449f8046483a068c02301a1042e011810a893b008c94e447780464ba2236c0232569100601192aa87e3008c92142e380460b8a1e1c0231d110eb6011913a8757008c35042018046080206ec02301b900ce01180328727008c8184349a4e60d0e5e8828985120d241a1893711ca4944460434385120d241a189d707562b321a1c513037e262a053c0a704bf2f24144892b037e272a053c0a706862f3414489b90382245a053c2890692029c146908720ee18b40098377037e239409290b711f60b741c0925321260cd412f437793160944460434986ae004a1a1cf09014d0cf6092812111c90ab61df8928814f0a3419e80a717a61e945ea40a78512382415682890026029c4ea925106ae2b2a053c0a7067b2f3c14489d11c12071461e42ed93ae06fc49b428986b6004a12ed0e707863eb2009c25d0512004c2578549068a1272144c013057e004c6fa84af0c6615240fc92bf100e0a2215fc5490c660cf41c94289a5ca066a12ec377002502ae1768edc814f0a343d240138156004c0538c21171630945e48289139647f4560825d02c2100408f892a85130d7c1b08ac1149a097453086f121ee40ac1248de11851029e05583450512029c1a18b8f075a2f444e98161057e0fc4384907710822b2215fc1c51669029e14480ab0c5a1334009854306860d8c2b080231fc2151415f85f90b96029c0684343a3fa02aa144c0ab00260a341af8361171e0a24564834914a90a265e78ac705120d1459b4289859e0d9c6f084768157309c055834305120eb65e58c2f038a2732144c28d075a2f442368fdf093e0a24566446d987e071490d828913150eb65e78c3d038a27421a1c04306be0d0c6188c39158627745274343971e010c621835f06862b341a48a588687486c25b426384c64a8c1a0c2a50cc10ab64eb81c518810a265e8835f13a6071461f40ab971e133414680ab055a0d0414484a51dba0edc230842924de410a1a0c4e918910ab6619835f13a6058425287a31dba1d641db91cd0a3102ae2668013171e0d7415680ab068230e456180bd21cd0d062528ac90682058409290530e9a1d6493785148683275c18191b30aee3b72055c0ab22e20b0c9028fb90ed10ab61ae8c49158e0d8474b903e85132b0c1a48a4e84bf135c195401389c60a340098c21171630ac6128bc923fa2b0412f89cb06c2293415981f30686097212fc1610f4643dc43b825d868a2cc2009c4e3051a004c8c9825f23fa097461b83ad1595097614691fd23260ab412e8bcb15860b3c3e68335139a2ccc496836106ce49a452786f3056625b212ed19305120d841a08aad04ba048c48b4341945615dc8508a211e4a0cd41b38a9a851312948c98a2b0aee42842368289066a2a6a156cc31158e0974091893084bf2e3425287ad0eaa0cdc55489ef1215004e27184cd051a14741a0801304be30c461b8bcb15860ab4527434386ce33fa156c1f30f121eac91285b90a2230d212fc2ad188e295c12f8aca855b1294156834314822ab412fc1f304bd0d0e54387ad0eaa129451089ef11ad0ab65e78a53158e134c3c482cf0f4610a42dc90f720f60d9423b8f030981004e146834106c2004c56192231399004e1b0801317a627540df893480270a341a08012851305843d182ad21ee14a2009c4a5089e0a342978161094a1eac3d182ad0cea1d6487b85270f421aec8f385b906ca17bc2f8883906860a2441180128a5f0d844c587ad0eaa27bc460434186ba0d045e5835f139a06fc49643418a5e313425287ab0f461dc43ac90f70a66058415687a10a4e10a48f383650682182469585788a6712941af8a2b12f626e41db91cd09a514be6238bcf150e294a294d129251514765c68b9116f2129428e8aa91d06048c485451d86ba2a1c51d43ad875a24d2288c66d0ee2409c2bd82450aca16c2274cac70a2624c2271c00509c5139e59d858d1679138e8d98c4e89bb2b340f9836114b113661618fb889a71e248f69042899b306c6198c2718860efc51544b786be2b2225ad0011ff6143c77740a381461192251c0b52262015405b44a1985a3af462441678046059a24fd2ff18590fd601181fb248615bc1fa4071848a01c224ec62d257e066a246c58d24f911f60af83f080471f6c42e847d091a008a248c6190995123627e8892890f08246f840238046469c435448186ce38d4815447d804621aa23dc3d71a0d09ee13d8db9102e403a23cc20f1fe111de6228f7114a511d62d785b5054e4a3a13dceb704f636a2239c473171212645c84473892a126c5cc447187124b72237ceef030e39e2177c2ef19be3154679446d9316265c2c7899288cf32943408c8080271564009445f81960d5c1c8445d8c3e18846454457a062132a229ce2b0d590fd630d8311896e12d4019403f807e062c78940398622245401c43a1817e16c20acc1591af10e7e8eb835481e30ed48538328802711b4078801321a90e5e60d8c5f077a31b20bac1750a9638621a4c1f321410a5602883ec807300e4074815d00e9083e14a8cf0823317ec23280f7017102ee10789f3227502e623281cf08c1025624286b4810f4bb430a8eb480870d8405c80bb012a010c043811883cb172c32f4119943e2802043c0b90176)) (q (ReplayFast.packedGroup 6 0x10ee0278365070220e42398bb08863187486f87ad0ab6180c3af851501d90df62a49152813b080c027863500e60c3c1be8d010a7e0b14904809d03fa093c26984b106423b3a04ed2090a22027475f8ece813b0c5c191809c86fb0c3c1db8203009e18e403983fb0a1610c410581fd0b02114c20083a306f910c631c850b076e080c21385850ad610c21becef306f910c631c850b04060e9c02786351d7e13ac0fc837c884f0f3428884b309d90fee297804e861f080c1a9858a810f017c19982091d76411c1e084c5010d017e6028b02809f013c2c9805f0406058c274430787ae0c3c2c5811d2129013e027830680bf080c1fd820903e2017a1fdc43b04050e9e31b80730ad237c4683859723e2289412784cd09a60e9c16e847486fb0df42c98c331456309a1becc91145632da183cee719dd093e512820b0065086e087928c84030f6c6f88073075a12dc4f981ef06b6429a0b5c56b0ada10d202fd0df1dce109a027c203009e017c039810b09fa12cc2cb81510f7e14f489a413580360f8c02c854c80bf080c02f804f0c72005c09a405991be01cc2c186150c1e016209ac8df00e6129c27b90b5060e13b4100813480bf477c1018639002e017c1e08ee70abd017e51280730be617ec08c8aa50a6a0b1c242854b1be203ec104823106c605341be824e809f477c101857b009e01cc085802f0862165c17d8a25003618dc1ad805f066612cc0a8821b07f647dc0f384f102d6419408e84708b2f15a495043fb866612cc0a8802f05f60fec20b920908e2047408d816b0a3111c630e90810f2641fc73486050dea2c1a1fdc1510c6e162c2178235046210842fb83fb25a1017e039821b0c6e042c0a8832d1d9600bc00d817b0966289412d839125e24a5c02f85f28877162c1db8ee721be180c76e8c94884f429430286fb05d62c1a114c5cd0d69013e039821b07a609cc0f4860f0216013c2138235045210ea027c3d303d2341c55291f308d2165c23080730216086c027859923fe08d423845999b6a13549444597815a4454970404f84e615ac307861502a2136c02791fe8af7080c31c801708610f06512807306660b5410490470b0a0bfc2b58435078113b631b84ec8aef27ec0df81c512b1157e5838c9524a2284a100c2010a9b01cc2c5858507c612da2a5c0730a85151628881091d75150e01984b70a770f342c1451180e60f0e2c583cd078511c631b81cd06590bb683a92908407144410182ed0c6a150c03984710a511446101851109ee158a288c20324ea14ec2888c8506be2bec28989608a7714446018a05037e258229ac5f324960462299c5b90d1d080e17682030a5f01cc295c4711d0e14a627185fa8a3b41d49504519a21a17ca101c2030a3246dc66845199dce25ac0e58c108a231644274cee718a1139e25384f489071f14241847c89bb31e42d9447d89521eea1bfc0c5019215521bec37d06fe037221ac13308f9069623081a508c90a0618383e90501016602c84ca86d3017466342ed8c720bb42c6800509ce30342c6896709fa0da46488281078e10d40df8a0e886b01cc183858d05020edc85a811d1e6e04ac942843519d219940f9836115190da62c689670c3a0da40908a0e86d313f42c686d912ce33bc313836909b9139e176858d199a30340e589668243437c09080de89bb0d7c9424369824641fc8df90cd0f2615dc30591da85db335c4b082ed037e300a176c3690c72001427e86d919b60da431c8005140a258460182ed195a189c26e8c851e6e491c57d811d0dea0b3c1ad8ed089bb18fc1af8afa85db13f436c8e1b19b60bb4768447d825a00ca22bd1110dca447a176c36b05d90da66618c03039625821a9c1f106050bb6734879d0e3e40e42f48398851b27044fc81cb119109767738afe84073b9c66d41dd851a0774101862904b907761ab809682c31bdc85a406d86e601b4295816103b9025e17882ed1882004c624861f18ba2f545c98b3d06e618ac04b87a30caa30e487b852708fa3862176c2f117aa0bb41788353167a312456684dd20690d4e1788c49002631745ea8b93167a21bc439835f13ae155c30f83730c560e54108863d0caa06ec0e1828f08fe14c2185c4f705010bc679480131dce2cfa146c013167e2cdc273919e84072a4c56340a586e60b443138fb120661e4c3c8879d1fca067c38386fd0e3e11fc19f830b223e03bc0524197800a3e820c0c181163e06040cb8b78830306041b38203167d004e4998013051a0bc40e08bcc85e306fc009c28d06d20d4c009845706c2129c2748a4105e22ab2274c36109d20bc40e58ac489d3072c5284457979e072c61e4369851a0d7c1b44377a54a19821a4c55101b90d0e96a92dd03050c7e81e90a70ccd00260cd80090cc50a8e0d984f481f308fc07c823a813b08fc04e823a81f303e4040428da2da004a144c2a10545097e19e8ecc8027004c12f40a781ee02ca009c3430026029c5568345163e48c448b40a7a3fa0d0a009c2890692029c009828d0a920c7c25792fc851b004c146835b210e41f422b81c506ed115e5628c2f1846414a144d1fd0511008e01184568623008c18844538046114a21ac0230869016601180588177008c05d417b804605ea170c02305c104be011812e89c7008c503424d80460932037c02300dd051601181448437008c10d41d18046) (ReplayFast.packedGroup 6 0x11f2116c61f0bda163c3d5822d0ee215f2301c431122624141688431001a2374489896312de187c7b845fd886217c6467895d038a24922f7c4fb012d174688e850a85af0b5c23681490ba106e606482c9037117b630f90f289bb0ffc787880701b613722f5d2b70b5d00be01785e58886148a2eec0d7018a0b222edc577123d175616493008ba70ed411c45d18c2e10f423645cf99de163466d45c984b6000a2e3cd8b08a511062b7853b20ba178221ec43d0b69091e2208246841b28444b48c93041a32e22e2c58d142233c45b68cb9072a2efa2d6c5ad19cd04f6848813c8b872a546798bc516e632748928cf68b832e5c5a08c6f14ba4494639415982b23a9a04ec09d151116f65ac8baf198a29f48808cc8813b2d8c6728c89013a3372140c4f706160cbc14045b79fc2059a2d6ca0919622eec1ca8b64883f107c5b8408b8dc613d201bc0370115144680e85111ee916962878db082b705740ad8e368b3b37a471f80008b331ad413b457b88c2201c13d455f805e0faa24ccc59183e1264620454d82ae35022a5c9351252126449745458a8a256c24b893a883f33d466f8a15178632f430f8394858b0b1420f4545892a126c49f4003800616c229dc5b10b66024c0b3453580b6017a297c05b07d514462ce902289d700bc00f8136858b3a94275427b858a09ea15dc2bb1b0e3f042058fb289df2e741248a6489d7484c62d44e9849229b226fc6210f563b743b886070af1107e7258c5683ff389c30683dd190611a402a802303fe02b4064844d20d90a5e263919909be107a06fc0df1f59061e14b81870e310b6e16d82d90b120f341f0803289cf0f7476b44e18382290a256c1bf05190d265128fe1154a04642fd85f3095644ac1638485006603740ba844c85db0bb409b433d8aa60d2212fc33d04be262a14ec29d044505ae75a860d02d6389a146c9c5039627fa0eec28d247a47bc5fc419983323c82073c63903b900fe073803e83a300a40e8421b8986086a0ccc633033112ae2b5853a88bb187422e448389564952079c03b01e50056034801481bf17f406f408b8816022a037c09100dd074600e81d088eb12bc3dd447388fa111c06c813f090511c602d83ec88cf0ef41dd893888bf186425684ab07e20bfa0b2c3c507aa05921f3c3e7169110ee066845e85531874840879322263eb43018629120e2d2c15489aa886346cc02cc04f086201649848d568863013c7948b5b1202072c59441218c3a0482213ca93260d0fee64d8ba317d6476453743e7992e327c5358067173d09fe13f871c879f0f5c82343c1a59e283a1cbc04f20662a8a1bdc04f16d50c1e1838b5c8643154c87842fb8c522d8209aced91f3235e47cf8e650073143c01c412f89de105c27a40d1a5ba0344083412b894a418a08bc04f16b502ae0278b6e80b30c8408b80ab00e601641e088df144a10d485a4059809e016405583c106ae411c1db90df1aae18a41bd83e680b3045c05583c107ba3b4c2c5812d00b1045e79483c10156013c5a38117208d02ae19080ab009e0c3a055c593009e02ac5498b6a815702ac1e7863902560f048b68016825702ac1e78073072e04bc09a88df009e01cc512803302560bec01183b715260f9e30e8b5b16d22d0c6348b50872f16441cb43cf9e52013c4d2877312010f062c8804f074f3ca45b04397809e2a4c5b0432387720e5a055c0ab06433ca4184c04f167102ae027830901560c3e7948aa08157013c7948b4706063fb405543098b22013c5b08a9315f50c1e0e289a885c3150468542c5861247146cb840f1b450aee6be8d81081a3eba101cf291dce2d9a0f4c6f10dfa41a20d0cae315ea2d2a08bc3b70155042e91083e6813b44945dc4087973602842ea844480bf4a4409b404f809e080c30e809d00be0e9c04383d709f21a448f99047058a0aec2c18b0107020b842b28116810f0fec101805f013a021a02fc09d040601cc1fd810b041207f402f81a10b024a841d641a180e6013c1fd8203013a042c104805f03fa082c16281a102a20c8401984b71c5506860f4804f04060fec1d3809d0216082402f82c5070208142c18565034210a40fc82e196022b4c2158ae683d3013c10183fb074e0274085820900be0b141c385830c2a15ac21883ce83432c0430e811795563b02085c3fb0406013c30e807305c24c240f4858b076e0f6c0d083330b0a0d5c75d835f022e12dc08e81510e521eb408587550a4e10ea0d0c09d0406162c1db861d0f5a42043aa879303422b72170c3fb04060e9c04e804f0c72017c19983c10b0a15142c583e1079a109c30a817b0a1614fc1e7420189c20cc204ec2030c3a0274183809d040601cc18783db07921004170835308e20544191820108cd11c6101809d061e11c4085c0730b0a042c8288417241111c6027809d05c201cc1c4838706ca154406e807f07c60abc216891f0a262f9a170c0730406027417080730406027402783fb074e0c3c1ed83c9080211c2233c2e9034e19ca21dcc9108ce445c62f44318a92193a1f1c243062a08f21e7c6350cbe204476742c580e60b14170c15102150b1631a80730b1607f4170842e813b080c1d3804f061e027403983e3079e10048ae83fb22da129c25b815109da131408d815f0c6a0df41ee82c509ce149c238861d0f4643dc21d843088e318d4198822106ed)))) (q (q (q (ReplayFast.packedGroup 6 0x6e60dc85b1076a090411f4197832e49d4001426b83a60a720cbc357071a18f41ab8197049709f412541978006411c0cb826106ae0e341ae835f04fa0564885807d083611a46ab833919b209ac0f881fb0b5a0cec188865906da3e6a135c2d905fd05661ab835f06ba09f41c6826b02b20cec6ab820c84d711743344261858a132c0fd82070cb5065e1ab827d032e092e1c68f9c832f0bf4001904706ae0d741af84f9032d08b622081ac832f074c0cb813700fa0a720cbc27d03a61174084810f053a01fc20d828921021ed46ab80b70c1e13d4293830507ed02de05b85b1076a08ea0a2c571088102de97182c88007000c883819706ae02dc04b8209028a10c462741978006441c1ab80b7208e025a05bc00306ae02dc1048197220e09820cbc24b016e0bcc103820900060d5c1ae8277045a441c0f8838d032e193a116c48f045a0f92130c5d908620e34155424b80060c9c05bc003220e0d5c1c680b70c7a05166f8814506ba0d5c1f282d905fe10f4297414580060b6416b82fe816f0d5c1c6835d028a02dc21885d9041e1fdc7e884790e0609847b184e9077209ac7ee824b18ed09ae2018fea816f05141ae8357016e0b6417f827704d50b661ae83570c2e0b642e480c725c60a241d0823a84d70e3408e85670c9d05161ab838d06ba0b14099812d04d610c416d85d90fee051423c426b858a04b4099835d01f202fc29d826b010206e2193c2fd21690bbe96c84d70f890b6e21880cd019e177a16bc4c50ac50b1624882fe8487117c2654197864e1fdc2c8867e813b379c2ff406d8932090a001c357071a0d741af800303e207ec104806d04c2027436e827d08aa07740cb897f07cd065e13e908107ce1ed41de8645058a18943298c50813b0d74001820900da0d5c0fd8261086207c41c680970fee027422a85c30cda1eac2c781970ee241cc1fd409d86ba000c104806d06ae07ec04e8fe1040e0bf40f8835f00460e4c1db82d70991065e30f857f032e0bba16bc26105ae10c43fb838d06760dd42fe42d788621fdc1c6841f032e187c68282d1977609245454197a2c20b42036c09d00060bcc103820906ba0d7c1ab819700da123c116c3eb0c1e0522036c22d20d6274c5c78b39186631440368c3e845b09f413b838d0c9d065e1ab8003041209f436e8196813b000c10481fb03e20d5c1c6835d06be260c16b82610bb209f416d83e5045a027462185bd0cae126c2e083b91f950b6e1ab800304120b5c13e85d908620e3436e847885af0d740018209040e07ec17e8357071a05a416b827d04ee44741d742d78cb6132a0b4c3e9246612742b785a880070ff47f0800305fe185c16d816900060bfc2ec861306ae10c41c6827d0c8a11e20b4c00305fe0b6430b83fd1fc20d741af835705ae05a40d6c5d50b9216c497185d282d3442c028846881170e34343400385ea0ff41ae835f06ae000c2db8fb70c5e06b427581d3011615cc4ed805e81170dfc12581d304f205a4045437fa21611a2045c65d06fe022a0b4cfe113b605a22dbc00306ae0d742db8677886219dc64945b7800637c408e8357071a025c00285670a163fba001c3fd06ae0e340b586dd026604b407c80bf000610c42ec82ab8fee11e2001c5b70a760aac0014499950211a2220c1670882024429d43fda23a0d5c1c6868908621fdc21885d9041e34347f587a30932409481b8c1719ee48ac5b943af812e0f943274277900e13741d783fd04ed1a2634283571be2065e1c681968d0f142c7ce468586ae09f2144c289235e08ea2eac26b0512175415582388bff35e4753869f1c01177e2ef8091071a22c440e884f116a22cc3fb85fe8cef2efc5478ceb19e244945b644e9993213a45d04657973a323464385ff14c90fee1de8c9887cf323c840864b0f6a1c3c5f383e707f641045a345ed83e217b2327c6570c9e3f242078fd48caf3f6c32b8fe8816f082405b466d9776339c5b28a8b0cda322a21ec56f0293052421e4367976a30041b38b5e8b5309dc06d85c8888317640b385a9019a11022f0c56f0bd50a2615082c883730a240dc85e087f70fec5a544558c3e115204cc099082a46a46d3466b8b2232122cfcd931fd2102c7ed4479800a11e22b3c3270fee06242c883bd097e1d4c3aa87710f36393431d43bb877619dc64542d188621fdc16844ef85b20a720c4c18916420dac1b78b1288ab188468284ef190d08b62ec83e50c3e1eac3bd822d058a312c7058fd10b3e115460d422d845a159c5068ccb191e0e7463a429d84860a7411f45c58862083c6788c0f24562db2168cbbb16ca337c168866a8b5b11742d68ced0b8a1fa42bf46839e6a33aa33fcfa916ea3eb233bc3b9077a31c21ddc3bb077a3192337c81d0492213a336d12519bd19ae5dd8f71151519a646d89671e4a247a313c4310bb2189a2e7c5cf19e1199e0068211124d179e2c6896686db355c678924f0f6a0c1429384f50c4a194c2f3836c8ccb187c0ee437f8cba15541bf80db0ba9197606b80c50ba9196e30a8d8b072519661c6827d1f41182e1c6901b0c15195e2018fce8c9f10242028fca8c7f3f346c784131fdd18f62ec84310fee189e1078fa284833d34120460b9c72033c06585550c1606744388837108e3e3c428460b8f861f5c3f587c70f7a01b43ea46099c7202340478d27001a379c3de4605948a) (ReplayFast.packedGroup 6 0x3262a2854a80a711a402980ad08c20324913413582ea04d2121cdf10861090614982911e79054e31b82d50066087c1948153065905c6099812d02e1054e0a9829e826b059409a423fa2b2498423a423b88760c440f341cd839a08e610381fb05aa18dc2e3832d065215bc0a8843b07e108b61f49233093a1782109c2d506be3aec2f981d30c6e084c04985a708a614d44ed421388ca2a042fd417b85aa0d7c196913702f507be75d812d0266059c16a835f06ae12a40178435043e07bc12b81e70da902e604980c1017105260b381490065079e91792f10a4106d60198443049904d609a814f00cd0516096813305aa05148ae4011894e1324096813305aa0d5c8ae84c7028a0ea42b9821f002208ea0bdc2d506523aec1ab9123036900462ee92e7224600440f7410f804e006c087815109da079c765817b25e106e60fd83110bca0fc20dac32d0f9208e20d6c61b09960ea42b9409f813e4a820b8c19d0ae600cc30d84c302e102fe0e580be8047117c011861b20ea05520cec3cb22fe118204fd247013d065e0b3915c826b04d40b2c04f2365056e30e9217210e3eb43b7860118a615e41df8b4282b330342c68c02829f37842184135a1be18a45b0862924f22daa098c5cb062502fe0df897c8107072c0df8a0080cf0d5c13e835f010602fc0018067066e04c2041c003066e25a4033c35f017e019c4b581bf1425019e03380bf181618740419265071d02fe05f8003066e303a05fcee7182102de1b382130fd9027682984bf077e319a033c003066e0274218806712e6305c0df835f1431019e0018337013a0d5c1ae84310fee02dc05f843118262cbc03385bb0c56446a05fc43116da1714547836f0f7102762438003066e0d5c05f835d013a338c67b861f026902763fb814f19ce027454b414f826a187c66c40bf80060cdc7738c0b017d04d66078ced16da49c45474131837e284205fc5cf1f59019e2188c13165e29240338b86816f10c454b8bc719ee30645bb92b9026102769368c18812f0f1c21a408b900e45042d7407d82b615346984007900e137401885e08007000c1ae835f000e01f409a80b7011617ec1ea83c50be60b1c05c8093090a11b427182ff07e208cc8ca85f3090a44d42d380930b720abc1ab827d07a211740a784b31a4e0594312838f0ccd022e88e8097000e04d405b807d06ba0d7c045910b00a301442fa84648117000c0038135016e022c1ab835d012e01f41af8fe10aae09f41c685630ac2135c29e85410a6e138c0bf85f9013a015c05683eb25620ea40a4408b86ae025c13e808a812f447400390b506ae000c0038135012e01f405b83df09060edc1c6835f02b2182c0cb845f08da07c4264827d017e07740ce859112d102fe1ba80bf25b2135c95981b50be506762bf81dc826b08242c2861705fd02de05b9195026a01f4899800306ba0d5c0d6829500620e940ce41ad86be01f4003800306ae0e341ae8609032e07ec1f884cd033b178433b419789de0bfa09ac0b7000e491a05fc37525b2135c09a40b780fa000c0ac80b707ca3384104829c816f000c03e8159017e10cc73d9233053a0bcc269862f000602fc00390b5016d02fe1048459017d02de1af8357000601f40ac860b1cf648cc003845f09921a141ae807d00060d5c1c6829d016e081c266860302ce17aa0bac4870861055626982fe816f0dd496c84d705de055406c86b5026901f6001835d06be02dc0ba919500f905d62fd8469058e442c88a80ad003a0a7203ec357208e01f413e838d1f2e355c3a1407d816e06b403e40b7a08e447405b413d92560ab449840b786ae0d7c1ae807d012e02dc234910b0af502de04b827d071a02dc7cb83bb064619aa05bc27d071a3f3c04b82a9077501f60038357071a0d7c13082430862023c04687f71bce203a003c35f000e0bf403e8357071a04f40e9822d016d04f60038357071a131405bc27d1f3901f6003805b05fa000c1af80bf016e1314324800305fa001c02d807d017f28948e88081053901f6003835f00fa02de275852e80fb001c02d8003016e001c2628357012e016c17e800306ba0d7c8e8829d015a39ec9878da4800f01f493a8003000e013405b400785fa0d7c003826a80fb0d7c00381d305fa000c2c5835706ba02fc14e807d026e04f48ca8676827b47442c5919504fa117401385f30b7203ec0ba813d140502fe275838d0ba2192413e8097032e13747eb40078616466c05f843100060bf48e881330b160d5c07c8081053a1b741c680970fee18fc003819d12d102fe1af813306ba000c17e91d1015a04b41ab919b017d06b62838648817f162c07c8081017e182c14e853b049a00c42e6880708d209ec22285ef0c09065e21887f70115056602880b7a3a20202001c003016e0d5c27e824a816f000c88c835706ba06e433b8357071a09f47ce80b70006121c0dc8197083a056205bc003032e0bf40dc835f03a608b41ab848709d6016c1f68279026e043c08482f506ba06b403f80b6835b19740d6860f23ed08b620e829c816f10648e180b683730d5c1c6827d0c4e000c923835706be0d740cb800307a20f6417e812d098a130c11f83d704fa19941ec81b9083213cc27885270c4a195450141b9845a15c40dc423fa5b238e437186cd0f8a059c06c8598832f000c88c8196816f02dc17f81d30511)) (q (ReplayFast.packedGroup 6 0xc121809d13822adc48e811f0486027410b804f0e822c9a05ac04306c502760b2809d016a000c06980d715264a1206bc0d70b1a0c1a06bc0030b1a4a145498b2c81a7485c04e800301a6035c10b89a5023e240206bc003153e07144c240d3953226742258216816b10c404e80b501a63b9c06b8ee7086237844af40d78b46304426c8a4681a702745948b5b038a269205ac0b5000628ca05ac0031571027605a809c819718741b782110376070c81c90f5051e11fc854409d8006090c04e858d084e0dea04ec15b013a146a05acee70862030406583590be6172c05a8b6e81973b9c218861d0be6172c2fd8c1104fa299a060c0031bc22c1a05ccb670c520b340698964816b168c54840ad927a25141dc8930814f119c09e409f809e467a04ed16d1815025e319837c8107478c8bf406d8ad216d41148b9a80d7172c5cd4067824a037a02fc1d701c9016e6f8805880ab2e6c74e825b01b61ad2029c63501ae0e241bb402980aa09fa011cf6d04c5004627381fe800b341c02c4003800a019c1a28002800b47f4001c35706be000c13c806706ba0b5400280110052016c02981fb040e147405c802280a7019c31b83330006014c75d405b86ba0d24001402984f2019c008800506660d7400181cd0425004600282790022016c099812d0006019c31b806d05aa0ccc0b8819d00520a0202dc011026604b413c806705aa04d445581968023129c001827900ce18dc34882d5066604d475d809d2392025c0fd8239013e03d40aa8225011a10ec40788670fbe0ce2002c27900ce01ac31b8005014e0044104820705d90046053800504f2019c31b806b00060044029c2ed00b6276a008c279014e019c19980050c6e05ec110813506ba01ac16a80f1041e17640418003002212bc80181e71d9604241e140118ea2014c02d801080a7047431b805f00a60edc25f8c92814f09e409a806b041e019c16a833306ba000c75d81fb0412081c28e802300e6207445088b30f0e22c2002c06b04f2019c1ae833305aa18dc0788135041e17640018691094e01b40028f7722ba0aa42b280970bda04cc001806d05aa0ccc05380f8812f000c03682d5066606b2036c20902d501ae13c806705aa0ccc1ae80030c6e01ac0a28097044208b430a806d040e02b2036c27900ce0d74001833300d618dc0a28097045a185411082d5015a016c026806c815b074c2758637026e043c084832b25760e440db80ad252e09dc20b846880d7019c31b82d506663aec03581fb040e171c30a8441043a05fc0a686ab085d029e10f8170805f18cc09481408047114c019814924c20ea4230401180a61622003c0c10101000e1af8357014e0b140018011000e027416a84af0c6e11d48bf8023090e00bc23880970442079c76581f506761f2470c84e50845008e3dd84471fce036409f8520800f004405382c500060b5400386310046027404b8221095e424c0f3833b1d9500be00184a9203600bc09683f103dd001e00880a7058a000c011809d000e02d416a81d3047d02d600182d522b212bc31b820902f6088479c81e703ea3b2a003c0a7058a000c1ae8011013a047409a8023095e18dc24380b5055a001c69b82e5027d027600182d522b212bc75d81fb041201ac28e92610a4501ae00190031d76081c0fd863705aa08e41fa822102a208ec7654023814e0b14001863700220b5480d8023025a04cc03582948047029c0018169004501ae80d8003037207ba008c0a7058a000c0358647002204d4106409780060bf40bd406b814e0b140018345026a01ac0088cd908ba025c08e87ad0eaa027464940b5826a029c001835d08ba0b4415580050f5607c43b8817b19b246ec1164097814e0b140018345014e0b140018ebb040e07ec07a801100d60f9416a813505a202d42e3821d02ce01cc237880e80d7029c16280030c6e004410482d505fe01ac82340838c4213a46844011814e0b140018135010613e48498257233613e41e78003094e1324099812d06ba025c1e381fb02a60042041c0a70dba032c05382c5000618dc1ae82d5026a0a440ba80828503054c0014083981e0a040414175894e05d4962402385aa3aec0fd8209040e008a065c0a7058a000c31b82d5026a121c0b4828122ba04b409985650ade15c40b3918520ba032c039855508b6077443a82c9086d02d60f880b505a30eec25040b5816a3362155c45d19b21d0c15542618c3e42ca116c21f044217220b4c0a700060d742438ebb03f6081c130822d02d10b2630f87ab0ee24a7c63581c513c106b675d81fb03590b16053919304f304d47048278855b020c4e38bdf17fe2fa41ce8bd482eb08242b5856d086a3aea0a0c5cb02ea0502155c7ad0f561d543b8857d0c0e12f464942a985a2337a14fc49b092e276214ec5b50b5e175c7a5429588e645fc23e42919162203c427881d10f61b6c44840b58c3e02d2144c087074a0282053c35d06ae0d7c0538337026a09e66078083810617c2111c4d70335029e1af833300ce34041118135066e45b418e81af014e4c2400983e50776284417c859c8447019c680831d036614fc31982090b0a4c2430a819909e902d682d8682816746748d140a79306029c88580b3016a08f4063801d04450936366824c84d70e2c1bb4257901e1f9c0df8866849b4424331424b8a9e4afa0bac9210cbd) (ReplayFast.packedGroup 6 0x3bc204dcc9125ea324a048c091116e23540e288d8812302fc2708978811f059c48c408d8246078a01fc47b086100de7e28301011e024404680931e023dd4712803f1d8e0c6418b8f551fde076c04d8e930316078417b859b0a22193401b409b9f8a00fc76380911eea0c6418b8241011e4aa47f7808d1c4a3c0418081030b7e061404d82311f29040e7aa8f31092620ba01fc08d1c4a02447ba808f1e02009c7e2830103aa040c35190eb218600fc7498155062a3fbc95486c9052620bc0c291491e6105560478f0103aa1aa485680911eea26047aa403f8602023c78081d50d461a2c049901d011a389401f901e82930ae43224147980e111a0a0d08720ee1e543d781550c7504de8438131848641dc92d40cda1021ed48438701061a0ad4066412d88a242da06dd30d01b5047e31a8148823305ac58540cf8c520d1c1b781f1019d03ee027864081c707c412140cf80b60e12066c2cd245646b481a906908fe067c8dc40cb8c761e4c3cc86df0cea01c68138071205d028e00180b480f7473c502406d87ae001202ec1571a7100ae015856080934b7c2c2402b805617cc2fd848b054214fc2f1403d906242844254037819a033c2f1402b8ad200dc139930d0ac217ec00182c30b062a942f982c7079a378401580cb07560a1c0d8811906c616ac0a040378ad24c34001803d06b617ec157806d1d3a01242e684a31be2160c0f8823300ba138c03082e10a82157409c84fd0efa022c1cd82bb023e000435f8e6b006e399a036c5fb007a4c340368d3702ee091c271406d826e458a01ec5690b0615a42c2803d026215a4036853701c612bc0bc406d8ad201b48f8812c807b15a46f885fb0b06402c7a6806c804b05ec012843f00f600f40a385b302b205dc05180fa804b00941ac835b023100961ab80250872024c89a854f0a5105fe21880de82f70d640bd843f134e07b40f5817f0762061c3a385f2830f05ec21f917482ff0d5c012417b869e462a0bcc51f1df614e474c913482eb012c3598194822f167c08b8fd5081a36320b8c16500c905ae3388793072e19020b4d307160903e60488073116221ec80b88910706010c21580f91edd0256286844c80ab025402a4133859a07a485b4109821204ca0b3c943038a230a0adc26f21461b820aac1f100b5047e12f892b1396047c560413d827a0dc209fc13f0bb5054e8c4831081bf303c06f8a11037e25a20a6c28724ed037e06f835b177d037e0a9836100062c1406f8cd9250642820a2d0db1e49037e5478003160a188c60790a12102192c1f781f10e361c3c3bd848116da05146788003160a37c42c28ceb0aca037a0a2c14d05d205140aa9110828b303c1b58145098243dc451414582b6099c54783610289056e607836b085905165088623181e0514325415982f206d20aad04d1609054e0018b05059e284437a811f12d105360018b048267131494640d38c3e034a092cab911e2039e0e58af280cf04cc2c240118022054c0018acb18b2013c07380591be207c457a8b3a8023054c62c8003159600445c882cf00ce07c490f406782a631640338c5b0486004a008c01106b62752033c153233e3162008c14d00ce054c62c81850022027404fc1f10c21019e0a98c59030a004404e81f1009e2cec3d7907702a61ea462c4011813e311c0088569150a054c62c8c2b024a019c02787411675019e0a9806718b100460a98c5900b20044033c067185500460a98c5900b2027c6238185002204740a9821718b1027e0a985750026061462c8065013e316a0a9d11d066a24d459d80031596413493490b724d630aa0a6c003159505261c08660800f006400341458df61c3c0c3414185c60d5209fc9fb0aee07045fd413d851a07042568bfc824318b426b812123cd04de2e685f2826b3c3c2f9413386b604b60ef825b1e9a25c496d40c5818e03141c541218366088a08bc41508123622087c01b0abd03e633788b081eb273c14f89fe81e30b7422940e589ee022206fc623059e09247b885a106ca14ca06dcd071be2165c1e4824e81af289455285428133026480940d38c42188c56d40cb81f617ca060c249154d02a6054920281730d8403240a5a12e0202032c00300ca0d6406980b9236602942c680ca817346cc052858d06f502962188de11aad01968d980650aea05641e081bf0bcd019605c91b30b2215d417884311bc2029406980d701b6019491a81c519a10196060901100ca0c9206dcde10c3e2e0c608839517e210fc86c925117cd035e8d980d71541029606991b301ae163406d8a1b136a02944e240db942601944e140d78b1a10c406b8de106f5035e05c85910aea0bc44d2843101b610fc06b827d16de2c6c5a881bd022d035e06080d681b7436406bd251168d034e8d9843101a6378494240d3a3662a849428b0700ca2ae2065c5a3151903061e880c08173000c05c40c18a060a5a05cc0b906a6027205cc0d30172163494284310b3626545508085105a032c06040d3813a2ae40f8861d15aa2ca205cc09d03e2340a04ec0030862035c06d816501a6027412180b901be0274121923c81bf027412189a3242e090c6f083c08173037c77380b881bf3b9c50540db81ae0274121827081af035c8b680db13fa42d206dc243013a097206bc09d0486459c06b867315b6048447740d79326232428989e481a7))) (q (q (ReplayFast.packedGroup 6 0x2bca018d1af00620ffa01ec0af1e1200f2029d0810c961ed403b404982022bca022c16501bd00f606f816516723ca406f40398c460212014c431000a00a4704800302ca378431c8039007a0f04928809a807b00e403282fb089100e60328270805300a400280a280530a142b48633261a00a4050804923d6127a014c5690c664c340248583093e0d3419740278416090a002c35b02ca025c1d3800506c210c4986856904860a74221824f0a924a22002c36102ca025c1d38165086215a40018027029e18cc8d9805b000a07c47a59221010e09cc0448af50612164c5b54027886218cc2eb802706822e6a013c165012e0e9a012c003021500660128362802b019c0a6400f8006003c00a8553002a00b41a2800f22be135c31692fb232a15242948019004e01cc003813b00fa2c3c47887d30f861f54414812c802b00e4014800f232a151c00a4039a32a036400a4029801e00ac28c40158536003e2fd91df0006289416382c1068a0374280862f223a08c40308df10b16185430b856b134e04d427a810925b2049c3608355001e065405a400f807a00ac2fd82c705820374317850109f644740308615046215ac09a84f5068a049c3608e390c2e477c5128df1134e4b641aa85210006162c08483b70aca03dc014800f039e17cc89a80d7030a16e423580fd002a026449981811b22057473a401580d2014c0068189030202dc38581ab039615640e480d100721abc06081d9052602fc72280450029014e08b893300a615646c6815d252900f601585fb058e0b0406e862f0a0244740308615046215ac09a84f5068a049c360861723be28946f889a725b20d5429080030b16042411580f7023e003c89a846b01e604a477281171cde362401e8fd2825300340c080b7239615640ae8da281e73d146d3900d1e3a3bd47ec8099034603ca08fc5fb01ba140488e80610c2e477c51282311be2269c1a2862f0c2a15ac09a84f525b20b0416381270006162c0848195023d049e90591e7049a009c6d6411f8d820d5405a40f7846608dc15e40dd9df208c432440d1982a2cac1b98b848183188433d82530181022630e90870f2a03ec1874077a45646b423f836f059a1c7c37d867907321ebc83480ef033e047a035c55305464b72029cc8115e62ec40918076805b01ac0168e8724b207e4035802b086200b49318e8724b2058c029807310ea2244458889910f610ac24a901880a718cc09488df23a23a1c068833d01ba06cc093865e805300a407b8f7b0b1500b61ee806b005600b474380890d22014c90e846080d715a42c187a723d6172c0358569261a00ac319814b005a0c8477e82a507160f8412c849e819b07c403f4085810a0332079c08501e504ae0428530823f02148dc4115810a0a0a089c0850f19040655f8ad6802718b432184ff0025036e118864480df01bc0e081bf17d901be48d81c5129901560d781b123cd004e4a78ca503962fc2008c0bd00aa01bc0098cbf002214246538bf303962542009c0bd00aa01bc06d8013232a32c4448800315da0b7c32586fb0a562d54530804314f1036e01580db07e62f2a06dd19501bd01be0a78cb680ab010c05e80db00aa01bc5fa800314f20b7c0a28ca906b607144fa406f817a015407c8a731866047c089824303e201bc21885691a0e09cc080828880df18d416e8381085e01bc1ad86eb06a901be36b82a70c3636bc08a806e823f047c2468cad0862090c5cd81f1020309145a881310dc2409c5f8405581b6037c06d80f9186601540808113891a32b2080d27914e1015602a80598486037a02ac1f100b229e45d58bf50566056c02a8cbc80b3090c0f881fd00b2184202ac1fd0ad20154683405980b200142b48055853a0f4c02a40f980062b9a06dd195179624b40e58f09185d02f605e8101198102f606d861d01f232cc05e804f026e2d5a05ec0f9196602f461d91b502c631fa07cc043012629ea05ecbf712aa03e44aa80bd037e27da05ec1011982000c05e907f0f261bcc57781131966090c0f8911106b62eb2089c10101c23302080c9551e122fdc07cc1cb1955036e0018aee81ab442408992b28177072c64040b9802e266a055c1231901025e05c8093000628a45498a3481273b9c0498eb1206602ac320409393ba000c31c91b300b216346f0811880a70bbc04b40399ee6396c76a8d7300723da201ec50f020100de85088f0805b14ac01e860d005a0d14039850b006d00f61a2803c805b00b42ca802d232a00f698683830126000c07c824303e200f2016c053005a162a029c053005a466a029d195000647ec0f8805311e22bcc840879301f6072c55d4053a3f6014c1ad807f07f247d203fc04f0c21014e18180532142094c489405395c242845d0402d82aa0f6c1e4807f00a615b423b802c80a70f6c1e484010c6a0eb40a884b3066204bc110833c805b00b402980bb0c6a0f6c1e484010ada186c03f80db01aa47a4100831e80a700b41ed83c9080201fc09580db02ae014c1cf41578c6a09541bb415580fe04ac06d8635018e0dda095d1d101a101fe1ed83c908020e0403f92a108a6035405d80db214d01fe1c38365000646541eb91fb07b60f4c31a8615096e15a42c08151048604bc2938549067a01fc84087ad0e361d7c1f182af07322fa45fa8c1302562f7a081c4af043102fe6a78ef70816) (ReplayFast.packedGroup 6 0xd2a054c0151e12023a053cf09002901b62ce82b100da063434640a380d20d2a049c1d10e0502460558af2810f01ac0368da2807b00f403f806f0116365a01ec0a31b3e00f46d44083a01e021c6dc402b81060244015809900d6024c6a840999ff2143c776402b80fe01bc0154091812201fc0378d9c812336dc0358ffc8107024425a80830131028e04180851fed028688e8014811f2f9c05d808e813f01a403084de813b00bc640409ba1d22f9a04cceff2042143c80c40979a5a3a3c0388e7c812736ac2878db6803f007c05640919b7a16946a9405d80fe022c02e403d880600f2045c4090079021e203803c810b102c01e4083882200f203fc415007901c6206803c80df103c01e406d880a00f2035c4130079019624d803c80c3163c01e40598a1a060a002c525000900fe0b98004806318cc0354029891200c200fc575014d005e00f801700470d1400a401f86b6382409f401d800600a200bc0150c5a000c8ca86431d0e007400b84cf1bfa031401781e509661864258802306863d943168645001e382400f81a507c9007613483fe802f00543168017232a00f432285fb046e09ea00bc015232a00bc316800f0006488408783eb003a0b9c9208de1002d00be9318014803f00f48ef827b046e08d40258175003e0242014d22107d5008e00a802f004607e431680030106051a011c015004618b40a440238052008c00a862d056e000c2fd919301b63f8429483630456092c0548152805300a401bd195002900a61b082be804700bc00a862d095e008a00cc4950079005606f801902ca00a43ff8014803300dc02c803f1e5205944d18b590382006201fc165005200fc00a405b8a92001201bc03702ca005201bc059000600dc30e802900b60d6c843907702ca18e4923811d236648fc0b4405b86b610c46f0803700b2016c0308065246a2ef2032c03700b600a4061806180b2000c18d405b8ffe00a201bc163005300dc030805b03e20c0c0144061806e00a404f8242806f059402c8036809f1d045ac40299dce00a40018ae302ca000c5344045877200f2016cee90009007e022801f081e100c70b8f1f04da3e1a00fc01f005a1024708826d1e310116022804f080a3dfc78b826d1c1d013e7c98f2d04da388a022ce151f0a09b478d400986b60022016cf1504da3832015cd4b0a1e366200fcf8108123df200ccf2911fd005e00e801f0ae5005600a801703e2000c31c803d0606071c08c40178486011200ac431008a15a48f880451a0e013c2b48639005a00a400b8003011600542dc8029181637c40f88d07076e00ac00c907f000a1e4c3c8874f206e019200ac5691be200f42fb8061002901960148681190219440d0404f808a090c102802d0052302c83f87930e7e3b9c01680290c720114015824303e2005c01e8003009e0c0c373802d0052011431c824303e2000c18180b8805b01140168d56809f2f845f38a4b139230041dc849504e9011601e80e1074d00de0148202802b08cc15d4011806e2442002cbf10006004400288f11e12004407340138c46014a008c94f039600445a8801500260014652850500de058200ac0150022004c0228b4c8027001400980bc808b0b341b78045039625047bc86ff0e361ed49669069073246b4145852d022a041407f8756808b0dbc4428c81129a49a409186f10de604cc81b871b245646b41cc8299033e11fc013c0ef02550056784800480230d14002c065002202f400280de8023004406f80650c9a10c4013804504ca00540018ae5246a037a022c087004e037c218864d0022019400a8a70804f011404b80de802305fc06f8027002232bc043809314ed004606f80270006004402180848023037c027801124fa010c539405982ca025a027c0271959004606f804f004e16345a7800315ca2fbc2c980390021009e00180df0c3a009c5598059019a01b2013c0df0486037c04c807116a603ec3c986f300062bac2b48027261a07c40fe82eb0596114a038c0df00ca001402c81fd03e2037c04c8071017a026c15980cd08ae01fc58a409b81be15a4013930d00ca0d84518804f211203c451e407180ca0d840018a9d144603ec02787930f321b7c33a80e300e1026606f806506c2000c31480990022090c0f8809b0b26032c7c88a228137037c12181f115ea2baa04cc0df00ca000c04c8aeb02621c243db922b0b722e6c122833f06b62ea204cc0df000602640678ae6813301941b082b314e502260f9861f210e2b3c13040158ad20052043c36100c901fe1ad806480ef125c01e406f8de240dc0b691ac80cb01940378f0901bd01a61de803c80cb059407c861d00ca01a4036c137164501a607c806900da01dc4cf9251168901de07c8069005200e405e406d80de019401580f90aae03b430e806c80d305c4001806f0aae03b40348ae5005601dc5754069810e022404e81f100fe022404e81f100de00ac034903516a501a6034861081130394037408782ca01967948065169d01be1d9806f17da06fc4a6406f876601bc043800301120b340e287410f9a04749338be680df0ecc03780991645021e1d9806f010e2fd47948b22810f021c04cc1c51699021e794808680df0594037834513e902260e28ab2810f071465440859446024c57240779f5a01a62c9806880db05045a9406980da00f2033cc81118e)) (q (ReplayFast.packedGroup 6 0x1c704809d03960042002c007000a382400689610396330a006c01700463824004806900ea027c4b3400580460024003800d002a226c4b08b610246072c0968004802b00240348015011a240200ac00d000e004c004400d8012336c5b7800d12d500460178946801f00bc5a3400b805e3252003c037008600bc0038be700d200bc5f38009011a002a003c91d005e001c5f3400d82460b34051400784a20022000c00f014e008c0178007001a00044ba801100064b24478805312050036000800712d600bc0088001000e000c96488f10086008c01c88d311fa3c940e2800d06b622ea008c007123d002e04488d4800f000c0048007014e00bc0918be703960242004c0a70249001e001800701322ae4003c02f013600bc05381cb21d23202002d0b70de61c6c37886fd206e4b3409991ad24560dbc0a1847f0532009c1cc4001806e001c017800500aa00ec70481030012016c000852702be0edc846808e8013008c96c803500c601e427a4007800a00041db8e09005a28ac00a4005805e000401d8023006a00140168047003a01ac00480070aa2135c0058fe10956004406b9241023615a40c9809508c90046017803b000200140238023006a00741ad8003000e135c26a806b0c2e0b9c2c28097021a07c402e8010801700bc011803506b60092003c02f000200140238023006a007403580070013000c25884b304362c3c0194007804600d401d835b00ae13d4000914121e100160028055004600d402d803f0335001602a8001000a002c0178035021e15a483c4005800201540118003006a001c1ad8005033648841694007805e01540009067001500160c88464800300bc0018e09000a00ac0258009000e065400a8023011601fc042801915e6019c0148001003601a40378e571ca2398c022805e803706542ce834b059a268200cce09000a00ac0258009000e065400a808b00fe021400c801b1e7e3ffc7bf8e0f1e2e075c981828b0081006e034858b03b90066704802b009600240028007032a019409e4015805e023a003c02f000600d48d8803d03324852002c02f001200ac03f804b0006016c0028195023a01342c580a501a60064001905320fa00bc0699086800b00bc01d8e0909aa016c29380090056012c001813900da001400f8469005e04e40398029010642140334005805e00ec70484cf0012001426b80030272046c015804b09aa01b40388527000e01fc1e180730052156c0334009805e001401d802b0096008c01a815f25b201540048615033213d4293805b002a006c04080c7006215a4135816f004202a2018c02f00b6149c0258003003e129428a875d20fa12ec25c80510105007e017800301a6012c0288019805e38246408be70a4e072c064855a802b021c02d400b86b60162004c055004600d430d803d099e00240814005805e000c01d802b00fe186430b858701a60054021803d000a10a400c852700b6007c08386bd0016057c28b400b80fe012c0428e0900da065403d800b116e25e40e5897c803f00bc01d8e090c32185c00a8019005600f4025807f0046161c44e8195011e04f404f81dc803300d46fe809309e9001630c801900b6018c00240198056012c231807f0c2e161c16580190056185c00a803d0c3200c400f8028807b00bc0018035252246c200fc617009600bc08e8003034e00d40ca835b20f2016200ac02f000600ec704802b00fe185c2c382cb0c32012c01184d500c6201c002846300320054030801f039600f45794019805e382401180030192012400c81cb007b02ac048804e805700ec01e84d109aa06643e78063100e00ac00240639bfa008c01a835106f1006600c8bd900ee2ff202ec05d00c602ca02ec0b300ba01f204cc0a701cd025e6a180a081270354050408b845e0282042c237014101fe11a80a0807b108401e406380c6022c03f8d2880c734c40428e7e807b00f4031408780aa01641ad817c8107007c03480450f1d0066032801917b901d609181cb06960b345ad407381ea006403289de80e31884054406b83fa024a031c063010e020a031cd9b1ffe01c47fa401d86b60072030cbe700d201145ed401581323ff2007c00f0029015602a801480af048400a403ba2be005201ac62d002900a6050803b1cc23a3c014822f046a3954727828b03ae00dc025800100824c0a014c015232a005401d8e611a5a03ac031802900e63a3c01780a1066a3a2c03584db09aa39dc7198e8d074641bc1f2818f035229d401a805706d2113c8d78e4f00023a44136828f1f150106020826d0d96440c36286ed03ee0184868403b802a02841158e550462393c0eb8237066a000c01d867d219e4314317807300ea38cc0888e73016623c48778e45016206bc488927f232a190c1a8807983321f3a03ac07309b63a2a01dc03b014208dc0748d2c807702841188e4f046e34b401d807900ea3a2c04b84db016500a600a862f005201cc26d864280e7005404b8501084900a600a80ad0a02025c00a8e3301420cd47308e8f1a5a03ac031850109aa3a340d480731caa089c0148e4f1be23a4414785e908fe044c13282670da2396a039c0151d1e34b4280806b1cee0e8c7308073042a08f412780fd002a0a2c7478d2d0a0201ac73b83a31c6602cc08a846b07fd02b682b801480a3014423440ab990201a46408af30122) (ReplayFast.packedGroup 0 0x6e000c0008005001a002c00380090046004c007400d800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27733 : (runProg 6 (evenMask 217) (s27733,get4 s27733 0) p27733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h44 h46 h51 h54 h61 h64 h76 h84 h94 h96 h104 h107 h115 h116
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s27733 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4092,(R Z7815 u116 116),(R u1 Z4 1)⟩,⟨Z899,Z5040,Z899,Z899⟩,⟨Z1818,(R Z5637 u96 96),Z1818,Z1818⟩,⟨(R u57 Z2939 57),(R Z6992 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z189 u76 76),Z4576,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u94 Z1116 94),Z5294,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2016 71),(R (R Z5769 u51 51) u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,(R Z7158 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4808 u51 51) u76 76) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R (R Z5408 u51 51) u115 115),Z1341,Z1341⟩,⟨(R u107 Z2276 107),Z6377,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3575,(R (R Z7393 u44 44) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z650,(R (R Z4932 u51 51) u115 115),Z650,Z650⟩,⟨Z1592,(R Z5515 u96 96),Z1592,Z1592⟩,⟨Z2596,(R (R Z6843 u28 28) u104 104),Z2596,Z2596⟩,⟨Z3823,(R Z7710 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4264 u96 96),(R (R Z7846 u104 104) u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z948 84),Z5196,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5664,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7026,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z271,Z4688,Z271,Z271⟩,⟨(R u71 Z1165 71),(R (R Z5322 u51 51) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2054,Z5788,Z2054,Z2054⟩,⟨Z3422,(R Z7228 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z453,(R (R Z4834 u76 76) u96 96),Z453,Z453⟩,⟨Z1379,(R Z5433 u96 96),Z1379,Z1379⟩,⟨(R (R Z2344 u110 110) u125 125),Z6725,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3620,(R Z7552 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z716 7),Z4959,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z5549,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6863,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3868,(R (R Z7739 u28 28) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4374,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5235 u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1911,Z5691,Z1911,Z1911⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7061,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4739 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1215 84),Z5353,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2166,Z5837,Z2166,Z2166⟩,⟨Z3471,(R Z7281 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z493,(R Z4860 u76 76),Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),Z5458,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2434 107),(R Z6762 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3675,Z7612,Z3675,Z3675⟩⟩,⟨⟨(R u16 Z771 16),(R Z4985 u96 96),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1735,(R (R Z5580 u51 51) u115 115),Z1735,Z1735⟩,⟨(R Z2847 u51 51),Z6885,(R Z2847 u51 51),(R Z2847 u51 51)⟩,⟨(R Z3988 u76 76),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4452 u51 51) u96 96) u115 115),Z88,Z88⟩,⟨Z1074,Z5264,Z1074,Z1074⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5713,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7123 u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4785 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5380,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2228 107),Z5859,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3530,(R (R Z7358 u28 28) u44 44),Z3530,Z3530⟩⟩,⟨⟨Z609,(R (R (R Z4889 u51 51) u76 76) u115 115),Z609,Z609⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5494 u51 51) u115 115),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z6812,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3750,Z7654,Z3750,Z3750⟩⟩,⟨⟨(R u65 Z845 65),Z5010,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z5607 u96 96),Z1757,Z1757⟩,⟨(R Z2876 u115 115),Z6911,(R Z2876 u115 115),(R Z2876 u115 115)⟩,⟨(R Z4036 u76 76),(R Z7783 u44 44),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4104 u51 51) u115 115),(R Z7821 u116 116),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),Z5045,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1824,(R Z5642 u96 96),Z1824,Z1824⟩,⟨(R u57 Z2946 57),Z7003,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4630 u51 51) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5300,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z5776,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,Z7162,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4813 u76 76) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1362 u28 28),Z5414,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2285,Z6489,Z2285,Z2285⟩,⟨Z3593,Z7516,Z3593,Z3593⟩⟩,⟨⟨(R u16 Z654 16),(R Z4939 u96 96),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1598,Z5521,Z1598,Z1598⟩,⟨(R (R Z2611 u118 118) u122 122),Z6849,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3829,(R Z7718 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4276,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z999 84),(R (R Z5203 u51 51) u115 115),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1871,Z5668,Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z7041,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z291,(R (R Z4703 u51 51) u115 115),Z291,Z291⟩,⟨(R u71 Z1172 71),Z5328,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z5821,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3428,(R Z7249 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z462,(R Z4838 u76 76),Z462,Z462⟩,⟨Z1389,(R (R (R Z5438 u51 51) u96 96) u115 115),Z1389,Z1389⟩,⟨Z2403,Z6741,Z2403,Z2403⟩,⟨Z3641,Z7556,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z723 7),Z4963,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5563,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2758,(R Z6867 u116 116),Z2758,Z2758⟩,⟨Z3876,(R (R Z7744 u28 28) u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4403 u51 51) u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R Z5245 u96 96),Z1032,Z1032⟩,⟨Z1921,Z5696,Z1921,Z1921⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7066 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4745 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1232 u96 96),(R (R Z5358 u51 51) u115 115),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5842,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3498,Z7313,Z3498,Z3498⟩⟩,⟨⟨(R Z518 u43 43),(R Z4866 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u94 Z1475 94),Z5470,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u107 Z2439 107),Z6770,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3691,(R Z7618 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u16 Z776 16),(R Z4990 u96 96),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1741,(R Z5588 u96 96),Z1741,Z1741⟩,⟨(R Z2851 u51 51),Z6890,(R Z2851 u51 51),(R Z2851 u51 51)⟩,⟨(R (R Z3998 u76 76) u96 96),Z7769,(R (R Z3998 u76 76) u96 96),(R (R Z3998 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4468 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5273,Z1079,Z1079⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5732,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3318,(R Z7131 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4789 u76 76),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1288,Z5393,Z1288,Z1288⟩,⟨(R u107 Z2235 107),(R (R Z5863 u51 51) u115 115),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3545,Z7370,Z3545,Z3545⟩⟩,⟨⟨Z625,(R (R (R Z4896 u51 51) u76 76) u115 115),Z625,Z625⟩,⟨Z1556,(R (R Z5499 u51 51) u115 115),Z1556,Z1556⟩,⟨(R u121 Z2538 121),Z6818,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3759,(R Z7673 u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z853 65),Z5019,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1761,(R Z5615 u96 96),Z1761,Z1761⟩,⟨Z2885,Z6924,Z2885,Z2885⟩,⟨(R Z4046 u76 76),(R (R Z7789 u104 104) u116 116),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4120,(R (R Z7828 u44 44) u116 116),(R u1 Z16 1)⟩,⟨Z910,(R (R Z5049 u51 51) u115 115),Z910,Z910⟩,⟨Z1831,(R (R (R Z5646 u51 51) u96 96) u115 115),Z1831,Z1831⟩,⟨(R u121 Z2956 121),(R Z7014 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4644,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5306 u51 51) u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2036,(R (R Z5780 u51 51) u115 115),Z2036,Z2036⟩,⟨Z3378,(R Z7166 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4821 u51 51) u76 76) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,Z5419,Z1369,Z1369⟩,⟨Z2313,Z6714,Z2313,Z2313⟩,⟨Z3608,(R (R Z7526 u28 28) u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u94 Z686 94),Z4945,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1603 u96 96),Z5529,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2680,Z6853,Z2680,Z2680⟩,⟨Z3858,Z7722,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4296 u51 51) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1007 84),Z5214,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1894,Z5681,Z1894,Z1894⟩,⟨(R u121 Z3048 121),Z7047,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z296,Z4716,Z296,Z296⟩,⟨Z1184,(R Z5342 u96 96),Z1184,Z1184⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5826,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3445,(R Z7254 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z485,(R Z4843 u76 76),Z485,Z485⟩,⟨Z1393,Z5444,Z1393,Z1393⟩,⟨(R Z2423 u43 43),(R Z6746 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3647,(R (R Z7562 u44 44) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z746 71),Z4971,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R Z5567 u51 51) u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6872 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3880,(R (R Z7750 u28 28) u44 44),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4420,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,Z5251,Z1049,Z1049⟩,⟨Z1925,(R (R Z5701 u51 51) u115 115),Z1925,Z1925⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7093 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4750 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z5367,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2217 107),(R (R Z5846 u51 51) u115 115),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3505,Z7336,Z3505,Z3505⟩⟩,⟨⟨(R u107 Z535 107),(R Z4880 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1485,(R (R Z5483 u51 51) u115 115),Z1485,Z1485⟩,⟨(R u107 Z2444 107),(R Z6774 u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3710,Z7622,Z3710,Z3710⟩⟩,⟨⟨(R u16 Z782 16),Z4996,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1749,(R (R (R Z5593 u51 51) u96 96) u115 115),Z1749,Z1749⟩,⟨Z2859,Z6894,Z2859,Z2859⟩,⟨(R Z4008 u76 76),Z7775,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4506,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5286,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3331,Z7139,Z3331,Z3331⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R (R Z4794 u51 51) u76 76) u115 115),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5397,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2239 107),(R (R Z5868 u51 51) u115 115),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3563,Z7377,Z3563,Z3563⟩⟩,⟨⟨Z632,(R Z4900 u76 76),Z632,Z632⟩,⟨Z1563,Z5504,Z1563,Z1563⟩,⟨(R u121 Z2551 121),Z6823,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3780,Z7677,Z3780,Z3780⟩⟩,⟨⟨Z864,(R (R Z5031 u51 51) u115 115),Z864,Z864⟩,⟨(R Z1787 u43 43),(R (R (R Z5627 u51 51) u96 96) u115 115),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6953,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z4059,(R Z7796 u116 116),Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4236 u51 51) u115 115),(R (R Z7835 u104 104) u116 116),(R u65 Z20 65)⟩,⟨(R (R Z940 u20 20) u51 51),Z5054,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1848,(R Z5652 u96 96),Z1848,Z1848⟩,⟨(R u121 Z2963 121),(R Z7022 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z267,Z4668,Z267,Z267⟩,⟨(R u7 Z1148 7),(R Z5314 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z5784,Z2044,Z2044⟩,⟨Z3386,Z7182,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4828 u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z5425,Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),Z6720,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3614,(R Z7544 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4950,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5539,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2691 u20 20) u51 51),Z6857,(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,⟨Z3862,(R Z7735 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1017 84),(R Z5222 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1899,Z5685,Z1899,Z1899⟩,⟨Z3071,Z7056,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z309 7),(R Z4735 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z5347 u51 51) u96 96) u115 115),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5830 u51 51) u115 115),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3456,(R Z7276 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z489 u76 76),(R Z4849 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5449 u51 51) u115 115),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2429,Z6757,Z2429,Z2429⟩,⟨Z3665,(R (R Z7593 u28 28) u44 44),Z3665,Z3665⟩⟩,⟨⟨(R Z754 u80 80),(R Z4979 u96 96),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1723,Z5574,Z1723,Z1723⟩,⟨Z2825,(R (R Z6876 u104 104) u116 116),Z2825,Z2825⟩,⟨Z3886,(R Z7756 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4440 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1067,Z5256,Z1067,Z1067⟩,⟨(R (R Z1945 u46 46) u54 54),Z5705,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3254,Z7112,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z331 71),(R Z4777 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),Z5375,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2223 107),(R (R Z5855 u51 51) u115 115),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3521,(R Z7353 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z548,(R (R (R Z4884 u51 51) u76 76) u115 115),Z548,Z548⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5488,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u16 Z2463 16),Z6806,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3733,(R Z7641 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z817 1),Z5005,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R Z5601 u96 96),Z1753,Z1753⟩,⟨(R Z2872 u115 115),Z6898,(R Z2872 u115 115),(R Z2872 u115 115)⟩,⟨(R Z4028 u76 76),Z7779,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4540,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u94 Z1107 94),Z5290,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1993 7),Z5752,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3339,(R Z7150 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4800 u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1326 94),Z5402,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u107 Z2270 107),Z6005,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3569,(R Z7384 u44 44),Z3569,Z3569⟩⟩,⟨⟨Z644,(R Z4924 u96 96),Z644,Z644⟩,⟨Z1578,(R Z5509 u96 96),Z1578,Z1578⟩,⟨(R Z2581 u54 54),(R Z6839 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3801,(R Z7691 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R Z888 u20 20),Z5036,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u107 Z1793 107),(R Z5632 u96 96),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6976,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨(R Z4072 u96 96),(R Z7803 u104 104),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4096,(R Z7818 u104 104),(R u1 Z5 1)⟩,⟨(R u84 Z901 84),Z5041,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,(R (R (R Z5638 u51 51) u96 96) u115 115),Z1819,Z1819⟩,⟨(R u57 Z2940 57),(R Z6995 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z194,Z4580,Z194,Z194⟩,⟨(R u94 Z1119 94),Z5296,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2018 71),Z5772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R Z7159 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z398 1),(R Z4810 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,(R (R Z5409 u51 51) u115 115),Z1352,Z1352⟩,⟨Z2279,Z6425,Z2279,Z2279⟩,⟨Z3579,Z7495,Z3579,Z3579⟩⟩,⟨⟨Z651,Z4933,Z651,Z651⟩,⟨Z1594,(R (R (R Z5516 u51 51) u96 96) u115 115),Z1594,Z1594⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z6844 u28 28) u44 44),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3824,Z7712,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4265,(R (R Z7851 u44 44) u116 116),(R u65 Z26 65)⟩,⟨(R Z969 u115 115),Z5200,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1868 u116 116),Z5665,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7029 u104 104) u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z286,(R (R Z4695 u51 51) u115 115),Z286,Z286⟩,⟨(R u71 Z1167 71),Z5324,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,Z5817,Z2055,Z2055⟩,⟨Z3424,Z7232,Z3424,Z3424⟩⟩,⟨⟨Z456,(R (R Z4835 u76 76) u96 96),Z456,Z456⟩,⟨Z1384,(R Z5435 u96 96),Z1384,Z1384⟩,⟨(R (R Z2346 u110 110) u125 125),Z6731,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3632,(R Z7553 u44 44),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z719 7),Z4960,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z5550,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6864 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3873,(R Z7740 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4380,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5240 u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1914,(R (R Z5693 u51 51) u115 115),Z1914,Z1914⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7062,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4741 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1221 84),Z5355,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2171,(R (R Z5838 u51 51) u115 115),Z2171,Z2171⟩,⟨Z3472,Z7282,Z3472,Z3472⟩⟩,⟨⟨Z499,(R Z4861 u76 76),Z499,Z499⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5459 u51 51) u115 115),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2435,Z6766,Z2435,Z2435⟩,⟨Z3677,(R Z7613 u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u16 Z772 16),(R (R (R Z4986 u51 51) u96 96) u115 115),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1738,Z5582,Z1738,Z1738⟩,⟨(R Z2848 u51 51),Z6887,(R Z2848 u51 51),(R Z2848 u51 51)⟩,⟨(R Z3992 u76 76),(R (R Z7763 u28 28) u44 44),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4456 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,Z5266,Z1075,Z1075⟩,⟨(R (R Z1973 u104 104) u118 118),Z5714,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7126 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4786 u76 76) u96 96),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 Z1279 121),Z5381,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2232 107),Z5860,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3531,(R (R Z7360 u28 28) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z620,(R Z4892 u76 76),Z620,Z620⟩,⟨(R (R u94 Z1547 94) u96 96),Z5496,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z6813 u104 104),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3754,Z7659,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z847 65),Z5014,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R Z5609 u96 96),Z1758,Z1758⟩,⟨(R Z2877 u115 115),Z6920,(R Z2877 u115 115),(R Z2877 u115 115)⟩,⟨(R Z4040 u76 76),Z7784,(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4108,(R (R Z7823 u44 44) u104 104),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),Z5046,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1825,(R (R (R Z5643 u51 51) u96 96) u115 115),Z1825,Z1825⟩,⟨(R u57 Z2947 57),Z7008,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4632 u51 51) u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5301,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z5777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R (R Z7163 u44 44) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),(R Z4814 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),Z5415,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2294 u76 76),(R Z6545 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3594,(R Z7520 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z657,Z4940,Z657,Z657⟩,⟨(R Z1600 u96 96),Z5522,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6850,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3830,(R Z7719 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4284,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1001 84),Z5204,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,Z5669,Z1879,Z1879⟩,⟨(R u57 Z3031 57),(R Z7043 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z293,(R (R Z4704 u51 51) u115 115),Z293,Z293⟩,⟨(R u71 Z1174 71),(R (R Z5335 u51 51) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z5822,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3430,(R Z7251 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z473,(R Z4839 u76 76),Z473,Z473⟩,⟨Z1390,(R Z5439 u96 96),Z1390,Z1390⟩,⟨Z2404,Z6742,Z2404,Z2404⟩,⟨Z3642,(R (R Z7557 u44 44) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z725 7),Z4965,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z5564,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2761,(R Z6869 u104 104),Z2761,Z2761⟩,⟨Z3877,(R (R Z7746 u28 28) u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4404 u51 51) u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,(R Z5246 u96 96),Z1044,Z1044⟩,⟨Z1922,(R (R Z5698 u51 51) u115 115),Z1922,Z1922⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7085 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4746 u51 51) u76 76) u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,Z5360,Z1235,Z1235⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5843 u51 51) u115 115),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3500,Z7314,Z3500,Z3500⟩⟩,⟨⟨(R Z519 u43 43),(R Z4867 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u94 Z1476 94),Z5472,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u107 Z2440 107),Z6771,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3696,(R Z7619 u44 44),Z3696,Z3696⟩⟩,⟨⟨(R u16 Z777 16),Z4992,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1743,(R Z5590 u96 96),Z1743,Z1743⟩,⟨Z2853,(R Z6891 u28 28),Z2853,Z2853⟩,⟨(R (R Z4000 u76 76) u96 96),(R Z7771 u104 104),(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4494 u51 51) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z5274,Z1082,Z1082⟩,⟨Z1977,Z5736,Z1977,Z1977⟩,⟨Z3319,(R (R Z7132 u28 28) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R Z4791 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5394,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2236 107),(R (R Z5864 u51 51) u115 115),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3546,Z7371,Z3546,Z3546⟩⟩,⟨⟨Z626,(R (R (R Z4897 u51 51) u76 76) u115 115),Z626,Z626⟩,⟨Z1557,(R (R Z5500 u51 51) u115 115),Z1557,Z1557⟩,⟨(R u121 Z2541 121),(R Z6819 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3763,(R Z7674 u44 44),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),Z5020,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,(R Z5616 u96 96),Z1762,Z1762⟩,⟨Z2888,Z6925,Z2888,Z2888⟩,⟨(R Z4048 u76 76),(R Z7790 u104 104),(R Z4048 u76 76),(R Z4048 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4204 u96 96),(R Z7830 u116 116),(R u1 Z17 1)⟩,⟨Z915,(R (R Z5050 u51 51) u115 115),Z915,Z915⟩,⟨Z1834,(R Z5648 u96 96),Z1834,Z1834⟩,⟨(R u121 Z2957 121),Z7016,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4654 u51 51) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5309,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,(R (R Z5781 u51 51) u115 115),Z2038,Z2038⟩,⟨Z3382,(R (R Z7168 u44 44) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z427 65),(R Z4824 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,Z5421,Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u61 61),Z6715,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3610,Z7533,Z3610,Z3610⟩⟩,⟨⟨(R u94 Z695 94),Z4946,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1604 u96 96),Z5530,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2683,(R Z6854 u116 116),Z2683,Z2683⟩,⟨Z3859,(R (R Z7725 u104 104) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4300,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1008 84),Z5215,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1895,(R (R Z5682 u51 51) u115 115),Z1895,Z1895⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7048 u104 104),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z297,Z4724,Z297,Z297⟩,⟨Z1197,(R Z5344 u96 96),Z1197,Z1197⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5827,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3446,Z7259,Z3446,Z3446⟩⟩,⟨⟨Z486,(R (R (R Z4844 u51 51) u76 76) u115 115),Z486,Z486⟩,⟨(R u84 Z1422 84),Z5446,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2426 u43 43),Z6752,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3649,Z7572,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z748 71),Z4972,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z5570,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6873,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3881,(R (R Z7752 u28 28) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4422 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1058,Z5252,Z1058,Z1058⟩,⟨Z1928,Z5702,Z1928,Z1928⟩,⟨(R (R Z3233 u61 61) u64 64),Z7101,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4769 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1254 57),(R (R Z5368 u51 51) u115 115),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2219 107),Z5850,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3506,Z7337,Z3506,Z3506⟩⟩,⟨⟨(R u107 Z538 107),(R Z4881 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1487,Z5485,Z1487,Z1487⟩,⟨(R u107 Z2446 107),(R Z6777 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3712,(R (R Z7625 u104 104) u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4997 u51 51) u115 115),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1750,(R Z5595 u96 96),Z1750,Z1750⟩,⟨Z2860,Z6895,Z2860,Z2860⟩,⟨(R Z4012 u76 76),Z7776,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4507,Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5287 u51 51) u115 115),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5742,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3333,(R Z7140 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z344 7),(R Z4797 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1319 94),(R (R Z5398 u51 51) u115 115),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u107 Z2240 107),Z5869,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3564,(R Z7378 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z635,(R Z4901 u76 76),Z635,Z635⟩,⟨Z1566,Z5506,Z1566,Z1566⟩,⟨(R Z2556 u115 115),(R Z6824 u104 104),(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3795,(R Z7679 u104 104),Z3795,Z3795⟩⟩,⟨⟨Z882,Z5032,Z882,Z882⟩,⟨(R Z1788 u51 51),(R Z5629 u96 96),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z6957 u116 116),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,⟨Z4060,Z7797,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4240,(R Z7837 u44 44),(R u65 Z21 65)⟩,⟨(R (R Z942 u20 20) u51 51),Z5055,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨Z1853,(R (R Z5658 u51 51) u115 115),Z1853,Z1853⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7023 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z268,(R (R Z4673 u51 51) u115 115),Z268,Z268⟩,⟨(R u71 Z1158 71),Z5315,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,Z5785,Z2047,Z2047⟩,⟨Z3388,(R Z7205 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z436,(R (R Z4830 u76 76) u96 96),Z436,Z436⟩,⟨Z1376,(R (R Z5426 u51 51) u115 115),Z1376,Z1376⟩,⟨Z2332,(R Z6721 u28 28),Z2332,Z2332⟩,⟨Z3615,(R Z7547 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4951,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1659,Z5540,Z1659,Z1659⟩,⟨Z2719,(R Z6858 u104 104),Z2719,Z2719⟩,⟨Z3863,(R (R Z7736 u28 28) u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4352 u51 51) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5223,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1900,Z5686,Z1900,Z1900⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7058 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4736 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u20 20),(R Z5350 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5831 u51 51) u115 115),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3458,(R Z7278 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z490 u76 76),(R Z4852 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1447,Z5451,Z1447,Z1447⟩,⟨Z2430,Z6758,Z2430,Z2430⟩,⟨Z3668,Z7599,Z3668,Z3668⟩⟩,⟨⟨(R u16 Z761 16),(R Z4981 u96 96),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1724,Z5575,Z1724,Z1724⟩,⟨Z2827,(R (R Z6879 u44 44) u116 116),Z2827,Z2827⟩,⟨(R Z3974 u76 76),(R (R Z7757 u28 28) u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4448 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,Z5257,Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),Z5706,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3255,(R Z7113 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4779 u51 51) u76 76) u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),Z5376,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2224 107),(R (R Z5856 u51 51) u115 115),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3522,(R Z7354 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u16 Z551 16),(R Z4886 u76 76),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5489 u51 51) u115 115),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6807,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3735,(R Z7646 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5007 u51 51) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,(R Z5602 u96 96),Z1754,Z1754⟩,⟨(R Z2873 u115 115),(R Z6899 u116 116),(R Z2873 u115 115),(R Z2873 u115 115)⟩,⟨(R (R (R Z4030 u51 51) u76 76) u115 115),(R Z7780 u116 116),(R (R (R Z4030 u51 51) u76 76) u115 115),(R (R (R Z4030 u51 51) u76 76) u115 115)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4548,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u94 Z1110 94),Z5291,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1995 7),Z5761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3341,Z7152,Z3341,Z3341⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4801 u76 76),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1328,(R (R Z5403 u51 51) u115 115),Z1328,Z1328⟩,⟨(R u107 Z2271 107),Z6029,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3570,Z7385,Z3570,Z3570⟩⟩,⟨⟨Z646,Z4925,Z646,Z646⟩,⟨Z1579,(R Z5511 u96 96),Z1579,Z1579⟩,⟨(R Z2582 u54 54),(R Z6840 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3806,Z7699,Z3806,Z3806⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5037 u51 51) u115 115),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u107 Z1796 107),(R (R (R Z5633 u51 51) u96 96) u115 115),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z6980 u116 116),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,⟨Z4076,(R Z7806 u116 116),Z4076,Z4076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4100,(R Z7819 u44 44),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),(R (R Z5042 u51 51) u115 115),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1821,(R Z5639 u96 96),Z1821,Z1821⟩,⟨(R u57 Z2941 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4621,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),Z5297,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z5774 u51 51) u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,Z7160,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z402 1),(R Z4811 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1358,(R (R Z5410 u51 51) u115 115),Z1358,Z1358⟩,⟨Z2280,Z6457,Z2280,Z2280⟩,⟨Z3589,Z7506,Z3589,Z3589⟩⟩,⟨⟨Z652,Z4937,Z652,Z652⟩,⟨Z1595,(R Z5517 u96 96),Z1595,Z1595⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6845 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3825,(R Z7713 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4266,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),Z5201,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5666,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z3018,(R (R Z7032 u44 44) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z288,(R (R Z4696 u51 51) u115 115),Z288,Z288⟩,⟨(R u71 Z1169 71),Z5326,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R (R Z5818 u51 51) u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3425,Z7242,Z3425,Z3425⟩⟩,⟨⟨Z459,(R (R Z4836 u76 76) u96 96),Z459,Z459⟩,⟨Z1385,(R Z5436 u96 96),Z1385,Z1385⟩,⟨(R Z2347 u125 125),Z6732,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3633,Z7554,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4961 u51 51) u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5559,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6865 u44 44),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3874,(R Z7741 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4392,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5241 u96 96),Z1023,Z1023⟩,⟨Z1919,Z5694,Z1919,Z1919⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7063 u104 104),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4743 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,Z5356,Z1224,Z1224⟩,⟨Z2177,Z5839,Z2177,Z2177⟩,⟨Z3489,(R (R Z7285 u104 104) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z514,(R Z4862 u76 76),Z514,Z514⟩,⟨(R (R Z1472 u30 30) u61 61),Z5465,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2437,Z6767,Z2437,Z2437⟩,⟨Z3689,Z7615,Z3689,Z3689⟩⟩,⟨⟨(R u16 Z774 16),(R Z4988 u96 96),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1739,Z5584,Z1739,Z1739⟩,⟨Z2849,Z6888,Z2849,Z2849⟩,⟨(R Z3994 u76 76),(R (R (R Z7764 u28 28) u44 44) u116 116),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4460 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5271,Z1076,Z1076⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5715,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7128 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4787 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z5391,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2233 107),Z5861,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3533,Z7363,Z3533,Z3533⟩⟩,⟨⟨Z621,(R Z4893 u76 76),Z621,Z621⟩,⟨Z1553,Z5497,Z1553,Z1553⟩,⟨Z2507,(R Z6816 u116 116),Z2507,Z2507⟩,⟨Z3756,Z7667,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z849 65),Z5015,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,(R Z5610 u96 96),Z1759,Z1759⟩,⟨Z2878,(R Z6922 u28 28),Z2878,Z2878⟩,⟨(R Z4042 u76 76),(R Z7785 u116 116),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4112,(R Z7824 u104 104),(R u1 Z14 1)⟩,⟨Z908,(R (R Z5047 u51 51) u115 115),Z908,Z908⟩,⟨Z1828,(R (R (R Z5644 u51 51) u96 96) u115 115),Z1828,Z1828⟩,⟨(R (R u57 Z2948 57) u61 61),Z7009,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4636,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5304 u51 51) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2032,Z5778,Z2032,Z2032⟩,⟨Z3375,(R Z7164 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),(R Z4816 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),Z5417,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z6597,Z2295,Z2295⟩,⟨Z3595,(R Z7523 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u16 Z663 16),Z4941,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1601 u96 96),Z5524,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2677,(R Z6851 u104 104),Z2677,Z2677⟩,⟨Z3833,Z7720,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4293 u51 51) u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),Z5208,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1885,Z5670,Z1885,Z1885⟩,⟨(R u121 Z3045 121),Z7044,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z294,(R (R Z4707 u51 51) u115 115),Z294,Z294⟩,⟨(R u71 Z1175 71),(R Z5340 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R (R Z5823 u51 51) u115 115),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3441,(R (R Z7252 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨Z476,(R Z4841 u76 76),Z476,Z476⟩,⟨Z1391,(R Z5440 u96 96),Z1391,Z1391⟩,⟨Z2409,(R Z6743 u104 104),Z2409,Z2409⟩,⟨Z3644,(R (R Z7559 u104 104) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z742 71),(R Z4966 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z5565,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2764,(R Z6870 u44 44),Z2764,Z2764⟩,⟨Z3878,(R Z7748 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4408,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,Z5248,Z1046,Z1046⟩,⟨Z1923,(R (R Z5699 u51 51) u115 115),Z1923,Z1923⟩,⟨Z3211,Z7089,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z325 71),(R Z4748 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),Z5361,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5844 u51 51) u115 115),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3501,Z7325,Z3501,Z3501⟩⟩,⟨⟨Z531,(R Z4876 u76 76),Z531,Z531⟩,⟨(R u94 Z1478 94),Z5481,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2441,Z6772,Z2441,Z2441⟩,⟨Z3707,Z7620,Z3707,Z3707⟩⟩,⟨⟨(R u16 Z779 16),Z4994,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1744,(R Z5591 u96 96),Z1744,Z1744⟩,⟨Z2854,Z6892,Z2854,Z2854⟩,⟨(R Z4002 u76 76),(R Z7772 u44 44),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4496 u51 51) u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z5275,Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R (R Z5738 u51 51) u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3322,(R (R Z7133 u28 28) u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),(R Z4792 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5395,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2237 107),(R (R Z5866 u51 51) u115 115),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3547,(R Z7372 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z629,(R Z4898 u76 76),Z629,Z629⟩,⟨Z1558,(R (R Z5501 u51 51) u115 115),Z1558,Z1558⟩,⟨(R u121 Z2542 121),Z6820,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3776,Z7675,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z856 65),Z5029,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,(R Z5625 u96 96),Z1763,Z1763⟩,⟨Z2897,Z6926,Z2897,Z2897⟩,⟨Z4056,(R Z7791 u44 44),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4224,(R (R Z7833 u44 44) u104 104),(R u1 Z18 1)⟩,⟨Z917,Z5052,Z917,Z917⟩,⟨Z1837,(R Z5649 u96 96),Z1837,Z1837⟩,⟨(R u121 Z2961 121),(R Z7017 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,(R (R Z4655 u51 51) u115 115),Z247,Z247⟩,⟨(R u7 Z1145 7),Z5310,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R (R Z5782 u51 51) u115 115),Z2041,Z2041⟩,⟨Z3384,Z7179,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),(R Z4825 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5423,Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u61 61),Z6718,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3611,Z7539,Z3611,Z3611⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4947 u51 51) u115 115),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1605,Z5531,Z1605,Z1605⟩,⟨(R (R Z2688 u20 20) u51 51),Z6855,(R (R Z2688 u20 20) u51 51),(R (R Z2688 u20 20) u51 51)⟩,⟨Z3860,(R (R Z7728 u44 44) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z35,Z4316,Z35,Z35⟩,⟨(R u84 Z1010 84),(R (R Z5217 u51 51) u115 115),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1897,Z5683,Z1897,Z1897⟩,⟨(R u121 Z3057 121),(R Z7049 u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z298,Z4732,Z298,Z298⟩,⟨Z1202,(R Z5345 u96 96),Z1202,Z1202⟩,⟨(R u121 Z2126 121),(R (R Z5828 u51 51) u115 115),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3447,Z7272,Z3447,Z3447⟩⟩,⟨⟨(R Z487 u76 76),(R Z4846 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1429 84),Z5447,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2427 u43 43),Z6753,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3651,Z7582,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z749 71),Z4976,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z5571,Z1706,Z1706⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6874 u44 44) u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3882,(R (R Z7754 u28 28) u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4424 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1060,(R (R Z5253 u51 51) u115 115),Z1060,Z1060⟩,⟨Z1931,Z5703,Z1931,Z1931⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7102 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4771 u76 76) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),Z5369,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2220 107),Z5852,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3517,(R Z7338 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z540 u76 76),(R Z4882 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1499 u125 125),Z5486,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2451,(R Z6796 u28 28),Z2451,Z2451⟩,⟨Z3713,(R (R Z7628 u44 44) u116 116),Z3713,Z3713⟩⟩,⟨⟨Z811,Z4999,Z811,Z811⟩,⟨Z1751,(R Z5596 u96 96),Z1751,Z1751⟩,⟨Z2865,(R Z6896 u104 104),Z2865,Z2865⟩,⟨(R Z4020 u76 76),(R Z7777 u104 104),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4508,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5288,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R Z5743 u51 51) u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3335,Z7142,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z361 71),(R Z4798 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1320 94),Z5399,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u107 Z2241 107),Z5871,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3566,Z7380,Z3566,Z3566⟩⟩,⟨⟨Z638,(R Z4902 u76 76),Z638,Z638⟩,⟨Z1574,Z5507,Z1574,Z1574⟩,⟨Z2560,Z6832,Z2560,Z2560⟩,⟨Z3799,(R (R Z7683 u44 44) u116 116),Z3799,Z3799⟩⟩,⟨⟨(R Z885 u20 20),Z5034,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1790 u43 43) u51 51),(R Z5630 u96 96),(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6965,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨Z4064,(R Z7798 u104 104),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4248,(R (R Z7838 u44 44) u116 116),(R u65 Z22 65)⟩,⟨(R Z943 u51 51),Z5056,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1859,Z5660,Z1859,Z1859⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7024,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z269,(R (R Z4675 u51 51) u115 115),Z269,Z269⟩,⟨(R u71 Z1161 71),Z5319,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z5786,Z2052,Z2052⟩,⟨Z3390,Z7209,Z3390,Z3390⟩⟩,⟨⟨Z440,(R (R Z4832 u76 76) u96 96),Z440,Z440⟩,⟨Z1377,Z5429,Z1377,Z1377⟩,⟨Z2336,Z6722,Z2336,Z2336⟩,⟨Z3616,Z7549,Z3616,Z3616⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4953 u96 96),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u1 Z1663 1),Z5545,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z6860,Z2735,Z2735⟩,⟨Z3864,(R (R Z7737 u28 28) u44 44),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4368,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5227,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1903,Z5687,Z1903,Z1903⟩,⟨(R (R Z3093 u28 28) u64 64),Z7059,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4737 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1209 84),(R Z5351 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2161 u46 46),Z5833,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3469,(R Z7279 u44 44),Z3469,Z3469⟩⟩,⟨⟨Z491,(R Z4853 u76 76),Z491,Z491⟩,⟨Z1461,Z5452,Z1461,Z1461⟩,⟨(R u107 Z2432 107),(R Z6759 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3670,(R Z7601 u44 44),Z3670,Z3670⟩⟩,⟨⟨(R u16 Z764 16),(R Z4983 u96 96),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1726,Z5576,Z1726,Z1726⟩,⟨Z2828,(R Z6881 u116 116),Z2828,Z2828⟩,⟨(R Z3976 u76 76),(R (R (R Z7759 u28 28) u44 44) u104 104),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4450 u51 51) u96 96) u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,Z5262,Z1072,Z1072⟩,⟨(R (R Z1950 u46 46) u54 54),Z5707,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3257,(R Z7118 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z333 71),(R Z4782 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),(R (R Z5377 u51 51) u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2225 107),Z5857,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3524,(R Z7356 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u16 Z557 16),(R Z4887 u76 76),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5491,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6809,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3737,(R (R Z7648 u28 28) u44 44),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z840 65),Z5008,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z5605 u96 96),Z1755,Z1755⟩,⟨(R Z2874 u115 115),Z6900,(R Z2874 u115 115),(R Z2874 u115 115)⟩,⟨(R (R (R Z4031 u51 51) u76 76) u115 115),Z7781,(R (R (R Z4031 u51 51) u76 76) u115 115),(R (R (R Z4031 u51 51) u76 76) u115 115)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4568,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u94 Z1113 94),Z5292,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1996 7),(R (R Z5763 u51 51) u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3351,(R Z7153 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z387,(R Z4806 u76 76),Z387,Z387⟩,⟨(R u94 Z1331 94),Z5404,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u107 Z2273 107),Z6209,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3572,(R Z7386 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z647,Z4930,Z647,Z647⟩,⟨Z1590,(R Z5513 u96 96),Z1590,Z1590⟩,⟨(R Z2585 u54 54),(R Z6841 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3808,Z7705,Z3808,Z3808⟩⟩,⟨⟨(R u84 Z894 84),Z5038,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u107 Z1802 107),(R Z5635 u96 96),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u57 Z2933 57),Z6986,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4080,(R Z7809 u104 104),Z4080,Z4080⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4103 u51 51) u115 115),Z7820,(R u1 Z7 1)⟩,⟨(R u84 Z904 84),Z5043,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1822,(R Z5641 u96 96),Z1822,Z1822⟩,⟨(R u57 Z2945 57),(R (R Z6997 u28 28) u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4628,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5299,Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z5775,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3359,(R Z7161 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z405 1),(R Z4812 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1359,(R (R Z5411 u51 51) u115 115),Z1359,Z1359⟩,⟨Z2282,Z6469,Z2282,Z2282⟩,⟨Z3591,(R Z7510 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u16 Z653 16),Z4938,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1597,(R Z5519 u96 96),Z1597,Z1597⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z6846 u28 28) u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3827,(R Z7716 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4272,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z998 84),Z5202,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5667 u51 51) u115 115),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z3019 57),Z7037,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z289,(R (R Z4700 u51 51) u115 115),Z289,Z289⟩,⟨(R u71 Z1171 71),(R Z5327 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5820,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3427,(R Z7248 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z461,(R (R Z4837 u76 76) u96 96),Z461,Z461⟩,⟨Z1388,(R Z5437 u96 96),Z1388,Z1388⟩,⟨Z2401,(R Z6738 u28 28),Z2401,Z2401⟩,⟨Z3635,(R Z7555 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z722 7),Z4962,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R (R Z5561 u51 51) u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2757,Z6866,Z2757,Z2757⟩,⟨Z3875,(R (R Z7743 u28 28) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4396,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R (R (R Z5242 u51 51) u96 96) u115 115),Z1025,Z1025⟩,⟨Z1920,Z5695,Z1920,Z1920⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7064 u44 44),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4744 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1227 84),Z5357,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5841,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3491,(R (R Z7288 u44 44) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4863 u51 51) u76 76) u115 115),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u94 Z1474 94),(R (R Z5468 u51 51) u115 115),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u107 Z2438 107),Z6768,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3690,(R Z7616 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u16 Z775 16),(R Z4989 u96 96),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1740,Z5586,Z1740,Z1740⟩,⟨(R Z2850 u51 51),Z6889,(R Z2850 u51 51),(R Z2850 u51 51)⟩,⟨(R Z3996 u76 76),(R (R Z7765 u28 28) u44 44),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4464 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z5272 u51 51) u115 115),Z1077,Z1077⟩,⟨(R (R Z1975 u110 110) u118 118),Z5730,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z3263 u125 125),(R Z7130 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4788 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1282,(R (R Z5392 u51 51) u115 115),Z1282,Z1282⟩,⟨(R u107 Z2234 107),Z5862,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3534,Z7364,Z3534,Z3534⟩⟩,⟨⟨Z623,(R (R (R Z4895 u51 51) u76 76) u115 115),Z623,Z623⟩,⟨Z1554,Z5498,Z1554,Z1554⟩,⟨(R u57 Z2512 57),Z6817,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3757,(R Z7668 u104 104),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5016 u51 51) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,(R (R (R Z5612 u51 51) u96 96) u115 115),Z1760,Z1760⟩,⟨Z2884,Z6923,Z2884,Z2884⟩,⟨(R Z4044 u76 76),(R (R Z7787 u44 44) u104 104),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4116,(R (R Z7825 u104 104) u116 116),(R u1 Z15 1)⟩,⟨Z909,(R (R Z5048 u51 51) u115 115),Z909,Z909⟩,⟨Z1830,(R (R (R Z5645 u51 51) u96 96) u115 115),Z1830,Z1830⟩,⟨(R u121 Z2955 121),(R Z7011 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4640,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5305 u51 51) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2033,(R (R Z5779 u51 51) u115 115),Z2033,Z2033⟩,⟨Z3376,(R (R Z7165 u104 104) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z422 65),(R Z4819 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1366 u28 28),(R Z5418 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2310,Z6713,Z2310,Z2310⟩,⟨Z3596,(R Z7525 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4944,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1602 u96 96),(R (R Z5527 u51 51) u115 115),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2678,(R Z6852 u44 44),Z2678,Z2678⟩,⟨Z3854,(R Z7721 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4295 u51 51) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1004 84),(R Z5209 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1893,Z5680,Z1893,Z1893⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7046,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z295,(R (R Z4708 u51 51) u115 115),Z295,Z295⟩,⟨Z1182,(R Z5341 u96 96),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5825,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3443,(R (R Z7253 u28 28) u44 44),Z3443,Z3443⟩⟩,⟨⟨Z484,(R Z4842 u76 76),Z484,Z484⟩,⟨Z1392,(R Z5441 u96 96),Z1392,Z1392⟩,⟨Z2411,(R Z6744 u44 44),Z2411,Z2411⟩,⟨Z3645,(R Z7561 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z745 71),Z4969,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z5566,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6871,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3879,(R (R Z7749 u28 28) u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4416,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1047,Z5250,Z1047,Z1047⟩,⟨Z1924,(R (R Z5700 u51 51) u115 115),Z1924,Z1924⟩,⟨Z3231,(R Z7090 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z326 71),(R Z4749 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),Z5366,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2216 107),(R (R Z5845 u51 51) u115 115),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3503,Z7326,Z3503,Z3503⟩⟩,⟨⟨(R u107 Z532 107),(R (R (R Z4878 u51 51) u76 76) u115 115),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u94 Z1481 94),Z5482,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2443,Z6773,Z2443,Z2443⟩,⟨Z3708,(R Z7621 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u16 Z780 16),Z4995,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1746,(R Z5592 u96 96),Z1746,Z1746⟩,⟨Z2855,Z6893,Z2855,Z2855⟩,⟨(R Z4004 u76 76),(R Z7774 u116 116),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4505,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5276,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5739,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3326,Z7138,Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4793 u76 76),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1312 u28 28),Z5396,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2238 107),(R (R Z5867 u51 51) u115 115),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3550,(R Z7375 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z631,(R Z4899 u76 76),Z631,Z631⟩,⟨Z1560,(R (R Z5502 u51 51) u115 115),Z1560,Z1560⟩,⟨(R u121 Z2550 121),Z6822,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3778,(R Z7676 u116 116),Z3778,Z3778⟩⟩,⟨⟨Z859,Z5030,Z859,Z859⟩,⟨Z1764,(R Z5626 u96 96),Z1764,Z1764⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6930 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z4057,(R (R Z7792 u44 44) u116 116),Z4057,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4235 u51 51) u115 115),(R Z7834 u104 104),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),Z5053,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1846,(R Z5650 u96 96),Z1846,Z1846⟩,⟨(R u121 Z2962 121),(R Z7020 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z265,(R (R Z4656 u51 51) u115 115),Z265,Z265⟩,⟨(R u7 Z1146 7),Z5312,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,Z5783,Z2042,Z2042⟩,⟨Z3385,Z7181,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4826 u76 76) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z5424,Z1373,Z1373⟩,⟨(R (R Z2319 u46 46) u61 61),Z6719,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3613,(R Z7541 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z705,Z4949,Z705,Z705⟩,⟨(R u16 Z1614 16),Z5536,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R Z2689 u20 20) u51 51),Z6856,(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,⟨Z3861,(R Z7733 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4320 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1013 84),Z5221,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1898,Z5684,Z1898,Z1898⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7051 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4734 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u20 20),(R Z5346 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),(R (R Z5829 u51 51) u115 115),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3449,(R Z7273 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R Z488 u76 76),(R Z4847 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1435 84),Z5448,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2428 107),(R Z6754 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3663,(R Z7591 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z751 71),Z4977,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R (R Z5572 u51 51) u115 115),Z1712,Z1712⟩,⟨(R Z2771 u125 125),(R Z6875 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3883,(R (R Z7755 u28 28) u44 44),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4428 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1062,Z5255,Z1062,Z1062⟩,⟨Z1937,Z5704,Z1937,Z1937⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7105 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4772 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1268 121),Z5370,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2222 107),(R (R Z5854 u51 51) u115 115),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3519,Z7347,Z3519,Z3519⟩⟩,⟨⟨(R u16 Z547 16),(R Z4883 u76 76),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5487,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2454,Z6800,Z2454,Z2454⟩,⟨Z3715,Z7637,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z814 1),Z5000,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,(R Z5597 u96 96),Z1752,Z1752⟩,⟨Z2866,(R Z6897 u44 44),Z2866,Z2866⟩,⟨(R Z4024 u76 76),(R Z7778 u44 44),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨Z163,Z4510,Z163,Z163⟩,⟨Z1103,Z5289,Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R (R Z5745 u51 51) u115 115),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3337,(R Z7147 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z363 71),(R Z4799 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1322,Z5401,Z1322,Z1322⟩,⟨(R u107 Z2269 107),Z5872,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3568,(R Z7383 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z641,(R Z4903 u76 76),Z641,Z641⟩,⟨Z1577,Z5508,Z1577,Z1577⟩,⟨Z2576,Z6833,Z2576,Z2576⟩,⟨Z3800,(R Z7687 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R Z887 u20 20),Z5035,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1791 u43 43) u51 51),(R Z5631 u96 96),(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨(R (R (R Z2927 u104 104) u116 116) u118 118),Z6973,(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩,⟨Z4068,(R Z7801 u116 116),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4260,(R (R (R Z7844 u44 44) u104 104) u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),(R Z5195 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5661,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7025 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z270,(R (R Z4676 u51 51) u115 115),Z270,Z270⟩,⟨(R u71 Z1163 71),Z5320,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,Z5787,Z2053,Z2053⟩,⟨Z3413,Z7221,Z3413,Z3413⟩⟩,⟨⟨Z452,(R (R (R (R Z4833 u51 51) u76 76) u96 96) u115 115),Z452,Z452⟩,⟨Z1378,(R Z5431 u96 96),Z1378,Z1378⟩,⟨(R (R Z2342 u110 110) u125 125),Z6724,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3619,(R Z7550 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4958,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u1 Z1666 1),Z5548,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6861 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3866,(R Z7738 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4372 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5234,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1905,(R (R Z5688 u51 51) u115 115),Z1905,Z1905⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7060,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4738 u76 76) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1212,Z5352,Z1212,Z1212⟩,⟨(R (R Z2162 u44 44) u46 46),Z5835,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3470,Z7280,Z3470,Z3470⟩⟩,⟨⟨(R Z492 u76 76),(R Z4856 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5453,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2433 107),(R Z6760 u44 44),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3672,(R Z7607 u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u16 Z770 16),(R Z4984 u96 96),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1729,(R (R Z5579 u51 51) u115 115),Z1729,Z1729⟩,⟨Z2833,Z6884,Z2833,Z2833⟩,⟨(R Z3984 u76 76),(R (R Z7760 u28 28) u104 104),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4451 u51 51) u96 96) u115 115),Z87,Z87⟩,⟨Z1073,(R (R Z5263 u51 51) u115 115),Z1073,Z1073⟩,⟨Z1957,(R (R Z5712 u51 51) u115 115),Z1957,Z1957⟩,⟨(R (R Z3258 u125 125) u128 128),Z7122,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z334,(R Z4783 u76 76),Z334,Z334⟩,⟨(R u121 Z1276 121),Z5378,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2226 107),Z5858,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3528,(R (R Z7357 u28 28) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z599,(R Z4888 u76 76),Z599,Z599⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5493,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6811,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3739,Z7653,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z843 65),Z5009,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R Z5606 u96 96),Z1756,Z1756⟩,⟨Z2875,(R Z6907 u28 28),Z2875,Z2875⟩,⟨(R (R (R Z4032 u51 51) u76 76) u115 115),(R Z7782 u104 104),(R (R (R Z4032 u51 51) u76 76) u115 115),(R (R (R Z4032 u51 51) u76 76) u115 115)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4571 u51 51) u115 115),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1114,(R (R Z5293 u51 51) u115 115),Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5767,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3352,(R Z7156 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),(R Z4807 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1338 u122 122),Z5407,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u107 Z2274 107),Z6269,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3574,(R (R Z7390 u104 104) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z649,Z4931,Z649,Z649⟩,⟨Z1591,(R Z5514 u96 96),Z1591,Z1591⟩,⟨(R Z2586 u54 54),(R Z6842 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3818,(R Z7707 u104 104),Z3818,Z3818⟩⟩,⟨⟨Z897,Z5039,Z897,Z897⟩,⟨(R Z1814 u115 115),(R Z5636 u96 96),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u57 Z2935 57),(R Z6990 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4084,(R (R Z7810 u104 104) u116 116),Z4084,Z4084⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27733 ok27733)
