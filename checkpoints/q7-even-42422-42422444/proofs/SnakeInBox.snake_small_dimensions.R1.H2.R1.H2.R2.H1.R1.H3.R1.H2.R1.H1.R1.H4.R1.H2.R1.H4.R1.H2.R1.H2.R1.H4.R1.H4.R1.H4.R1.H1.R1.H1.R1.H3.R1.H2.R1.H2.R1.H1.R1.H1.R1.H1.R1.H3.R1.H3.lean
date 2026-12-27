import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s38528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342687) (lf 7453367392674450538516) (lf 57349)) (node (lf 55528894341157) (lf 8486457122796149047324) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 17046683706) (lf 1728707) (lf 1728707)) (node (lf 1621361843598311496) (lf 138001058578458) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 42334217805837) (lf 94561892663307) (lf 828755800930730020) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 117659287601196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167996941) (lf 868424) (lf 5167996941) (lf 5167996941)) (node (lf 2007253) (lf 1103509463463952426) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 105560230330379) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 116560312827956) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647124) (lf 139652607492186) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195139) (lf 7674512142180183867400) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 6641602571436743295004) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 9150566945342316298294) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451415) (lf 1103473177566429196) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 6125012663782550487052) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3359091) (lf 855785094336987158) (lf 1204363)) (node (lf 99517413499013) (lf 123155772080156) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 8412679173491640680512) (lf 125908377182341) (lf 125908377182341)) (node (lf 876589) (lf 16845832224) (lf 876589) (lf 876589))) (node (node (lf 139271) (lf 954862086377865268) (lf 828759099868315690) (lf 139271)) (node (lf 3288702989) (lf 1116987273641803820) (lf 3288702989) (lf 3288702989)) (node (lf 990906280989720716) (lf 13691076684) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16712130743) (lf 138001461477438) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626117) (lf 13691347020) (lf 99516339626117) (lf 99516339626117)) (node (lf 169328347742228) (lf 125356405981236) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134423) (lf 9372063007504822370404) (lf 14430134423) (lf 14430134423)) (node (lf 3195149) (lf 882780298318970888) (lf 3195149) (lf 3195149))) (node (node (lf 990878240020267148) (lf 98966515908636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 69823350956087) (lf 105557948629050) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 1130485979774369812) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 828755799320117260) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 882790193923620890) (lf 4630814725)) (node (lf 15503646887) (lf 7527082324569524437036) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 1026926275271098432) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452463) (lf 134702523777060) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695903) (lf 954863182198259723) (lf 936859785516154954) (lf 1695903)) (node (lf 3154468903) (lf 9371765743541136310324) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 126458065109076) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445854497302812360888) (lf 1103509464806129726) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 100615985488019) (lf 1008926169741606923) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512780695877238806) (lf 100062672142390) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 137997836353544) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 101164197330952) (lf 3408153) (lf 3408153))) (node (node (lf 10671579287) (lf 918820090991296540) (lf 10671579287) (lf 10671579287)) (node (lf 1144019871287656622) (lf 1008918473160097850) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13134550210374361710628) (lf 134700107284500) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3227973) (lf 6272586620770541846548) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1140924421) (lf 954848892238331932) (lf 936842186350477344) (lf 1140924421)) (node (lf 15637880997) (lf 94565114003500) (lf 15637880997) (lf 15637880997)) (node (lf 99740291233317385855918090) (lf 1144030862041055304) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 138001058676774) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 119856096297018) (lf 8560226109981379395658) (lf 14026940557)) (node (lf 1450033) (lf 9371810779537410097204) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 139652339056726) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 1103509466014089296) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 50029725442067) (lf 15301959780) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653868811560468630) (lf 8043699250522946633782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 1103496267042521096) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 5534689831825006821388) (lf 3277089) (lf 3277089))) (node (node (lf 87046201075363972919820304) (lf 105563585773596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197744817) (lf 119853881704506) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643239) (lf 138001058545686) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490133) (lf 7674584206371291693076) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548869) (lf 3490145) (lf 8560226080294565445652) (lf 548869)) (node (lf 11611185315) (lf 9371900838335818137628) (lf 11611185315) (lf 11611185315)) (node (lf 1613893) (lf 12885491776) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 1130517866014703642) (lf 16712016101) (lf 16712016101))) (node (node (lf 95117487743109) (lf 981879282806915079) (lf 7674701308757696561188) (lf 95117487743109)) (node (lf 783720904639398026) (lf 9150566939844758159404) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12248998395249496195084) (lf 8412670172889455689804) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8121147495) (lf 138001058758704) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 1116998270033264704) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 117659824472116) (lf 3959840803) (lf 3959840803)) (node (lf 14295916693) (lf 9150612004428334268512) (lf 14295916693) (lf 14295916693)) (node (lf 3285391) (lf 828744803935240200) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 774704904928591900) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559221) (lf 1026920777712959542) (lf 12953559221) (lf 12953559221)) (node (lf 105785658228184424664121374) (lf 1103478675124649996) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391797) (lf 7231817308207136849932) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1044936278686892054) (lf 1597587)) (node (lf 8412526040113556504708) (lf 125354795368476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 9371909865326282195008) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 138002668584992) (lf 1957999) (lf 1957999))) (node (node (lf 647175) (lf 1026919677798285323) (lf 936842187290312746) (lf 647175)) (node (lf 103915728511141) (lf 9372062976718496792620) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 8043744303011894837332) (lf 7449747535) (lf 7449747535)) (node (lf 16577781975) (lf 134704134553680) (lf 16577781975) (lf 16577781975))) (node (node (lf 810733704834072708) (lf 1026937269984591883) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 12080463924) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255893) (lf 9372063008604333998182) (lf 15101255893) (lf 15101255893)) (node (lf 3326221) (lf 828752500516749320) (lf 3326221) (lf 3326221))) (node (node (lf 990895282651824268) (lf 7084369465202851627036) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 69823216705583) (lf 1008911876090232890) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504023779) (lf 1130493676355878932) (lf 15504023779) (lf 15504023779)) (node (lf 3211583) (lf 909828289194442764) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 828755800259641370) (lf 13221568645)) (node (lf 11208532105) (lf 98967589650476) (lf 11208532105) (lf 11208532105)) (node (lf 1477237857751474244) (lf 1035933474525855808) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 139654017433774) (lf 1103489671851704356) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1140957193) (lf 1026920779927552054) (lf 130854232637534) (lf 1140957193)) (node (lf 7449468967) (lf 1008905279020417076) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292496) (lf 139652204838996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056413) (lf 1103496271069052996) (lf 2056413) (lf 2056413))) (node (node (lf 117658348609682) (lf 14630469639) (lf 117658348609682) (lf 117658348609682)) (node (lf 105015777091735) (lf 7822284278442500816950) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224209946) (lf 1130494775062216712) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162395) (lf 7674701293364533772296) (lf 3162395) (lf 3162395))) (node (node (lf 2214846493) (lf 1026906483658801180) (lf 2214846493) (lf 2214846493)) (node (lf 1144019320927797406) (lf 1008922871206674490) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 128108474179749) (lf 1130534358286712852) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195211) (lf 7453178241490100633620) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9731907717) (lf 1008892084880637963) (lf 114361557975072) (lf 9731907717)) (node (lf 15637815433) (lf 864785693569187884) (lf 15637815433) (lf 15637815433)) (node (lf 120410282221763) (lf 1144031961552699464) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 1130517866820010022) (lf 2023651) (lf 2023651))) (node (node (lf 936845489248239752) (lf 9329000506) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1369121227842879504) (lf 12080185396) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698586323) (lf 9150593986731289870426) (lf 14698586323) (lf 14698586323)) (node (lf 1153061709118619838) (lf 138004279394398) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 85231410240267290920763402) (lf 15435874315) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 112162400469046) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 1103509461182251016) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 6124985642184786214924) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 85769021095964) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231151792) (lf 123152416636986) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040911075) (lf 1103496267982045206) (lf 16040911075) (lf 16040911075)) (node (lf 3424599) (lf 8560036929110215540756) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 792716001010778134) (lf 286739)) (node (lf 125905692565667) (lf 8265123215508996046876) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 8412634137495366893632) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459531) (lf 134701180551200) (lf 7181459531) (lf 7181459531))) (node (node (lf 95118293049477) (lf 11543863340) (lf 882806693175001126) (lf 95118293049477)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 9371927886321861476428) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800663) (lf 1103496269726875696) (lf 8523800663) (lf 8523800663))) (node (node (lf 3557007381) (lf 117653516124167) (lf 3557007381) (lf 3557007381)) (node (lf 12282388643) (lf 119858847760436) (lf 12282388643) (lf 12282388643)) (node (lf 14295802005) (lf 139653010145376) (lf 14295802005) (lf 14295802005)) (node (lf 3449251) (lf 6272586614173472079880) (lf 3449251) (lf 3449251))) (node (node (lf 1279038238836817932) (lf 7084360458003596869660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058205) (lf 126456051843126) (lf 12685058205) (lf 12685058205)) (node (lf 53332689952801) (lf 1130507969470382092) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 101164465258508) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3449251) (lf 8560145016600784257046) (lf 872488965)) (node (lf 10846928735012479320070) (lf 126454307012636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503843523) (lf 119859653066816) (lf 15503843523) (lf 15503843523)) (node (lf 69826438324303) (lf 138004279394336) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187979) (lf 12080021515) (lf 882809992917844030) (lf 1187979)) (node (lf 846773498580123788) (lf 7527091336166825705524) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448523) (lf 9150566961834990714964) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161192) (lf 134705745166440) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7822230220957683957892) (lf 14228217940) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 9372062981116543303732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354475983060) (lf 1103458883646619656) (lf 136354475983060) (lf 136354475983060)) (node (lf 3260687) (lf 828755799051681800) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 8264961085922410414108) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 1116998268757737530) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 1103478675661520916) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 6272568606372032331796) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 810733704162213916) (lf 882806692369694746) (lf 11074183301)) (node (lf 15637815463) (lf 7527091331768779194412) (lf 15637815463) (lf 15637815463)) (node (lf 50032947060803) (lf 1116998268758081600) (lf 50032947060803) (lf 50032947060803)) (node (lf 974931) (lf 137999715909668) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 1116992772475125814) (lf 8560199081786545356862) (lf 2214731785)) (node (lf 12819243183) (lf 1144013269854797876) (lf 12819243183) (lf 12819243183)) (node (lf 123159329751244) (lf 123159664394326) (lf 123159329751244) (lf 123159329751244)) (node (lf 2105533) (lf 1130534361507938372) (lf 2105533) (lf 2105533))) (node (node (lf 1543675913) (lf 1144034160575987723) (lf 1543675913) (lf 1543675913)) (node (lf 100617327796375) (lf 8412580088802280210486) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020867820241098) (lf 134702523547656) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293467) (lf 882780300064096264) (lf 3293467) (lf 3293467))) (node (node (lf 2214830097) (lf 1144000075715264540) (lf 2214830097) (lf 2214830097)) (node (lf 175926223028272) (lf 1117009263874179130) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099004218327990436) (lf 1103472078725873686) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457357) (lf 101165002129428) (lf 3457357) (lf 3457357)))) (node (node (node (lf 221195) (lf 85771235967004) (lf 936853181466918944) (lf 221195)) (node (lf 1044931881714614408) (lf 8265060173910305767468) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 981897982156300426) (lf 1144034160575987784) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403))) (node (node (lf 5570207763) (lf 136347495383047) (lf 5570207763) (lf 5570207763)) (node (lf 12953460911) (lf 918833287144243252) (lf 12953460911) (lf 12953460911)) (node (lf 14430134467) (lf 125358956118106) (lf 14430134467) (lf 14430134467)) (node (lf 17249067233) (lf 5460866824533992112136) (lf 17249067233) (lf 17249067233))) (node (node (lf 120407194837147) (lf 1138794) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184565) (lf 8043744286519220420662) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034767) (lf 1103463281961631756) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 7010429357724455305228) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 8412634117704157593628) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 125351439925306) (lf 5033730115) (lf 5033730115)) (node (lf 16577781927) (lf 1103509462121775126) (lf 16577781927) (lf 16577781927)) (node (lf 3440987) (lf 8560081965106489327636) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 936831191234117654) (lf 1138821)) (node (lf 15369347237) (lf 9371927859933582409756) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182403) (lf 8412670166292385923136) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 138000118136864) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 98960878764043) (lf 1044936279760633894) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769924) (lf 1026932872340865100) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7986667575) (lf 1130531061630828592) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 981896874993221643) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 123157382692916) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672278) (lf 1117018059967381604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178761) (lf 8559982879317617229832) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 8264952078723155656732) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356244535) (lf 1144014369366818870) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305041) (lf 137998105296908) (lf 15101305041) (lf 15101305041)) (node (lf 3473719) (lf 936825693675978764) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 747682203089240090) (lf 2483134469)) (node (lf 12282290339) (lf 1144000075715657756) (lf 12282290339) (lf 12282290339)) (node (lf 15436726466) (lf 1008911876761583680) (lf 15436726466) (lf 15436726466)) (node (lf 13503516619794991923246) (lf 1103475378200330276) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 100064886734902) (lf 936856486981271620) (lf 1302667)) (node (lf 3288719403) (lf 8412535051706494795828) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 8486529211176512684116) (lf 16040714443) (lf 16040714443)) (node (lf 16712130793) (lf 1130511271360757822) (lf 16712130793) (lf 16712130793))) (node (node (lf 3691241495) (lf 1008923970718318603) (lf 3691241495) (lf 3691241495)) (node (lf 34638307581975) (lf 981884780365168694) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644833494) (lf 1103464381204840456) (lf 16644833494) (lf 16644833494)) (node (lf 3211543) (lf 855785093397463048) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 100066027552796) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117023) (lf 589882) (lf 140200686117023) (lf 140200686117023)) (node (lf 55531981545509) (lf 1130507970007253012) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522881) (lf 7674521155976508391444) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 864776899690758172) (lf 8560172040397571784730) (lf 73735)) (node (lf 12416589989) (lf 9371765739143089799212) (lf 12416589989) (lf 12416589989)) (node (lf 58829979639883) (lf 9372062987713613070400) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 1130496976098770982) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 112159514787898) (lf 7674755369545411149892) (lf 5436088337)) (node (lf 16040452267) (lf 8412580087702768582708) (lf 16040452267) (lf 16040452267)) (node (lf 123159329751184) (lf 126458199326806) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153058959936684220) (lf 1130531063375659082) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 153933775552520) (lf 1117015860944044043) (lf 153933775552520) (lf 153933775552520)) (node (lf 9076653869361651925158) (lf 981884780365283382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 1103489669972656136) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440925) (lf 936823495592640520) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293661) (lf 8043645193033766928412) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421881) (lf 14362001466) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808365607) (lf 1130496975025029142) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342673) (lf 936830091722489876) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1269899) (lf 1116978478823964700) (lf 1044942872669356064) (lf 1269899)) (node (lf 1400875) (lf 9150503889449974857772) (lf 1400875) (lf 1400875)) (node (lf 5436448843) (lf 1035953265466703944) (lf 5436448843) (lf 5436448843)) (node (lf 1728691) (lf 1130507971483648042) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 954868679756480523) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 8043735278220454035508) (lf 12953460881) (lf 12953460881)) (node (lf 8043744303020015894674) (lf 14630600794) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248821441) (lf 6493920521460625080328) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043492070650799079562) (lf 16643981319) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576115755) (lf 8265123229802647207990) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701911) (lf 1130488178260787212) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260715) (lf 666609716973174796) (lf 3260715) (lf 3260715))) (node (node (lf 12013887651) (lf 9150503880653881835548) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 15435874362) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 1130493676758532122) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162463) (lf 101165002637332) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 7674728321559367811092) (lf 90117)) (node (lf 55528894275589) (lf 954848890023739420) (lf 55528894275589) (lf 55528894275589)) (node (lf 1859779) (lf 1144050653250650170) (lf 1859779) (lf 1859779)) (node (lf 136904835916005) (lf 1130507970409906202) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 80999653353768227677749252) (lf 918828891312324652) (lf 828759099465662500) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 8412697176895033917484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 16643981384) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007221) (lf 1130531061228175402) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 12885426187) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 9150539922645040398388) (lf 3557187619) (lf 3557187619)) (node (lf 1531270608053633044) (lf 9372063002007264231514) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3219847) (lf 666607517949919240) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 7822194192156302082076) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814563866) (lf 9371927874227233570870) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364451407) (lf 1130494775330652172) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260721) (lf 6272586616372495335436) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335435) (lf 3391859) (lf 882806692101259286) (lf 1335435)) (node (lf 125906229502117) (lf 9150593952646429409308) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839618) (lf 8486466149786613104704) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 827469) (lf 138001460477984) (lf 827469) (lf 827469))) (node (node (lf 253969) (lf 963869282075574283) (lf 936849888971980842) (lf 253969)) (node (lf 97318390292645) (lf 1144008871808679980) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1117004865827848268) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 134703329247300) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670533) (lf 1117004865827602443) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973740181) (lf 9150611980239078457396) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023639) (lf 15435907174) (lf 2023639) (lf 2023639)) (node (lf 3244301) (lf 936823494652723208) (lf 3244301) (lf 3244301))) (node (node (lf 990895282651873428) (lf 9150395794262824747036) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 69823350956079) (lf 954868679756480570) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181475939) (lf 1130488178797658132) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 7453250294686092181516) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 909811792090497050) (lf 9463472261)) (node (lf 1035927981531652258) (lf 7822230229749414133804) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120437257) (lf 125357211287616) (lf 44535120437257) (lf 44535120437257)) (node (lf 139654017630414) (lf 138001058660388) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1695919) (lf 963870381587218443) (lf 114361558089808) (lf 1695919)) (node (lf 4228243499) (lf 864790088797077556) (lf 4228243499) (lf 4228243499)) (node (lf 53331750363153) (lf 14227947604) (lf 53331750363153) (lf 53331750363153)) (node (lf 2089211) (lf 1130531062570352702) (lf 2089211) (lf 2089211))) (node (node (lf 118209782145171) (lf 1026940568519524363) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 12214288438) (lf 105015777091763) (lf 105015777091763)) (node (lf 50033349713947) (lf 1103472077786349576) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424537) (lf 1044936277747367944) (lf 3424537) (lf 3424537))) (node (node (lf 12819095707) (lf 954848888547131420) (lf 12819095707) (lf 12819095707)) (node (lf 1144019871287656606) (lf 112157300195386) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 128108474425541) (lf 137998642167828) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424585) (lf 828747003763834900) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4899020805) (lf 963856087935844363) (lf 855780690384781344) (lf 4899020805)) (node (lf 15637717129) (lf 11543199788) (lf 15637717129) (lf 15637717129)) (node (lf 99740291233317385788735498) (lf 981902372551442504) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 1130507971215212582) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 123154631229498) (lf 1044949469739335760) (lf 11879456905)) (node (lf 35737416605713) (lf 981883680853655604) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 8412724223781565628506) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 1103512764549021776) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 50031738724379) (lf 1117018059967332363) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719541) (lf 8412634131997808754742) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 1130517864806744072) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 5682263784414951669772) (lf 3178789) (lf 3178789))) (node (node (lf 1335331) (lf 9150449837458353291292) (lf 1335331) (lf 1335331)) (node (lf 869299194305118384) (lf 14630469690) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 1130507970141470742) (lf 16040927463) (lf 16040927463)) (node (lf 3539285) (lf 8560027921910960783380) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286727) (lf 3514795) (lf 8781587009179482718228) (lf 286727)) (node (lf 12148056227) (lf 8486466129995403804700) (lf 12148056227) (lf 12148056227)) (node (lf 46734143692867) (lf 1116998268757803072) (lf 46734143692867) (lf 46734143692867)) (node (lf 136355080093924) (lf 137999044821018) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293082253) (lf 981879286095626284) (lf 828755801064947750) (lf 95118293082253)) (node (lf 95669055742090) (lf 9371927868729675431980) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724082885) (lf 116561923440716) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147479) (lf 1130507971886301232) (lf 8121147479) (lf 8121147479))) (node (node (lf 3556941843) (lf 1144019866924613639) (lf 3556941843) (lf 3556941843)) (node (lf 12282405043) (lf 8265123228703135580212) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 126458870415456) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 7674521149379438624776) (lf 3293443) (lf 3293443))) (node (node (lf 10477894764999764770828) (lf 94568469331996) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559213) (lf 125356540198966) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424395685918) (lf 1130500272888872972) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424565) (lf 7453178237092054122508) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3375481) (lf 1071957876451164182) (lf 1597603)) (node (lf 1368103) (lf 9150611967044938924060) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 8265123235300205346880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324327) (lf 16442441760) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385055) (lf 1026919680415924276) (lf 882806693846089776) (lf 385055)) (node (lf 97318390243469) (lf 819754092120686644) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 117661971955796) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 138002669437008) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 116555346771979) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103915996881045) (lf 1144013269855191092) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711868629) (lf 16643981418) (lf 16711868629) (lf 16711868629)) (node (lf 3162383) (lf 828753600028393480) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 819740898920677404) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 1026926274868150330) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789635) (lf 1103473178103300116) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 936849886958714892) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 774704900767711243) (lf 7453250302382673575962) (lf 10000375941)) (node (lf 15637733541) (lf 9371756731943835041836) (lf 15637733541) (lf 15637733541)) (node (lf 1477237857281671176) (lf 126456722931776) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1144045712428351662) (lf 1130514568150859812) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2214731789) (lf 100064887128118) (lf 1071984267011932264) (lf 2214731789)) (node (lf 7449600047) (lf 1026919677798334516) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502259728) (lf 8412697199984778100822) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056381) (lf 134703328510020) (lf 2056381) (lf 2056381))) (node (node (lf 117659959222418) (lf 14630469643) (lf 117659959222418) (lf 117659959222418)) (node (lf 101717107859607) (lf 7896071254737473241142) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 1130496974085505032) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 855758702299824136) (lf 3195163) (lf 3195163))) (node (node (lf 35736342749213) (lf 85769020981276) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 1026937269984591930) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004484) (lf 1130488178931875862) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3260747) (lf 7674539170375017906196) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9664798852) (lf 1008892087766876188) (lf 12348801056) (lf 9664798852)) (node (lf 15637880969) (lf 105564659515436) (lf 15637880969) (lf 15637880969)) (node (lf 120410416439491) (lf 1008926169741606984) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023635) (lf 137999850127398) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 475143) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430800) (lf 1116991671688036404) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14295916739) (lf 9371954915616207143002) (lf 14295916739) (lf 14295916739)) (node (lf 1153061709118554302) (lf 138004682096734) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 85232590831888008332066826) (lf 15436177510) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 8043735279319965663286) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 1130531058946473992) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 6272559594774731063308) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 10469572636) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231119024) (lf 15033172026) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007335) (lf 1130517865746268182) (lf 15504007335) (lf 15504007335)) (node (lf 3490135) (lf 7674611227969055965204) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548883) (lf 3309929) (lf 101165136347158) (lf 548883)) (node (lf 125906229436579) (lf 8412697168098940895260) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 112163071557696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181459499) (lf 137999715434528) (lf 7181459499) (lf 7181459499))) (node (node (lf 112710479093893) (lf 1116987273641295883) (lf 909828290939273254) (lf 112710479093893)) (node (lf 26941055131685) (lf 8486529189186280128556) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 8412724216084984234060) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800631) (lf 1130517867491098672) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704491029) (lf 119852807815179) (lf 5704491029) (lf 5704491029)) (node (lf 12282388627) (lf 9150566944242804670516) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 9372063005305799114848) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 828747002958528520) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305586188) (lf 7822230220953321111580) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12684992669) (lf 9371981917422762115126) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818512) (lf 1130514566540247052) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359031) (lf 855760899175350284) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 8560172038198548529174) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 9371981903129110954012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503909059) (lf 9150566950839874437184) (lf 15503909059) (lf 15503909059)) (node (lf 69826438324271) (lf 138004682096672) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302673) (lf 1116991671687872523) (lf 936853188446388286) (lf 1302673)) (node (lf 846771849111306380) (lf 7822239241346715402292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712335) (lf 9371927890719907987540) (lf 1712335) (lf 1712335)) (node (lf 206716307161192) (lf 138004280049768) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954862087519248516) (lf 1117009263874179083) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857884217955877012) (lf 864791188308705334) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15034138836) (lf 1130480481410842632) (lf 15034138836) (lf 15034138836)) (node (lf 3293455) (lf 7674611221371986198536) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 8412535038512355262492) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 1144019866924613690) (lf 106115691372703) (lf 106115691372703)) (node (lf 1035953273856082082) (lf 1130500273425743892) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408193) (lf 6493929535256949604372) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 85765799510027) (lf 936849887898239002) (lf 13221666949)) (node (lf 12416508041) (lf 8412535047308448284716) (lf 12416508041) (lf 12416508041)) (node (lf 58829979623499) (lf 1144019866924957760) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 1103509463061299236) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 1144014370239397942) (lf 936853182406590526) (lf 3288473609)) (node (lf 16040468655) (lf 7822284277342989189172) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 1026938369899003990) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007261) (lf 1130517869235929162) (lf 2007261) (lf 2007261))) (node (node (lf 2214780937) (lf 1144034161448697946) (lf 2214780937) (lf 2214780937)) (node (lf 105015642742935) (lf 864791191127326774) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126020867820241050) (lf 138001058430984) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326235) (lf 8560172030501967134728) (lf 3326235) (lf 3326235))) (node (node (lf 4362346525) (lf 864776895194464284) (lf 4362346525) (lf 4362346525)) (node (lf 175926223028256) (lf 1144030862041055290) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099005867796758692) (lf 1130493676490096662) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3178833) (lf 855765297221861396) (lf 3178833) (lf 3178833)))) (node (node (node (lf 352267) (lf 10469212171) (lf 104459913379872) (lf 352267)) (node (lf 1044936279761125512) (lf 8412634126500250615852) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 981897982089117834) (lf 15033172040) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056371) (lf 1103478677137915946) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 136347495383051) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 112162266251316) (lf 12953460909) (lf 12953460909)) (node (lf 14430134419) (lf 9150612001129799385178) (lf 14430134419) (lf 14430134419)) (node (lf 17249067201) (lf 5534689829625983565832) (lf 17249067201) (lf 17249067201))) (node (node (lf 120407060603027) (lf 136347495776267) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 8486466144289054965814) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 1130484879725854732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411))) (node (node (lf 11476983971) (lf 8486421093999130017820) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 15301640250) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394278) (lf 1130531059885998102) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473755) (lf 855785094202769428) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1044917583901622294) (lf 1204357)) (node (lf 12148056197) (lf 8412724189696705167388) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 116561118134336) (lf 125908377247941) (lf 125908377247941)) (node (lf 13355938164155175485482) (lf 134701985955872) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7526974222789667537028) (lf 918833285130780683) (lf 1071957877524906022) (lf 7526974222789667537028)) (node (lf 3020251173) (lf 1035922479409578028) (lf 3020251173) (lf 3020251173)) (node (lf 936861435992506508) (lf 125358016593996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114800375) (lf 1103512762401538096) (lf 17114800375) (lf 17114800375))) (node (node (lf 99516339626131) (lf 981896878281670732) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347856932) (lf 9371954894725486215220) (lf 169328347856932) (lf 169328347856932)) (node (lf 1540295949585891350) (lf 1144039658134257764) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3227913) (lf 792708304429383688) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230797) (lf 8412526031313100505116) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356244527) (lf 136351656640566) (lf 35738356244527) (lf 35738356244527)) (node (lf 17248821457) (lf 1103509461450686476) (lf 17248821457) (lf 17248821457)) (node (lf 3522871) (lf 828752500785184780) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 765696601867157530) (lf 4630618117)) (node (lf 15503515811) (lf 136349911810076) (lf 15503515811) (lf 15503515811)) (node (lf 15436792002) (lf 123158187999296) (lf 15436792002) (lf 15436792002)) (node (lf 13503584176538449985582) (lf 1130496975964553252) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433739) (lf 864791188308672523) (lf 107764488323140) (lf 1433739)) (node (lf 3288719399) (lf 8486322028001467220020) (lf 3288719399) (lf 3288719399)) (node (lf 1958095) (lf 1026937270387376212) (lf 1958095) (lf 1958095)) (node (lf 16712130745) (lf 1130514569895690302) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838725143) (lf 14362001419) (lf 5838725143) (lf 5838725143)) (node (lf 65425170161687) (lf 1008906378532044854) (lf 65425170161687) (lf 65425170161687)) (node (lf 16644833492) (lf 1130485978969063432) (lf 16644833492) (lf 16644833492)) (node (lf 3227927) (lf 882806691161735176) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 9150404801462079504412) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833775) (lf 136347495497786) (lf 140200551833775) (lf 140200551833775)) (node (lf 7047258149) (lf 1103489670777962516) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 8559964871516177481748) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 918820090991050763) (lf 8560226083593100328986) (lf 188423)) (node (lf 11879620745) (lf 864785690750566444) (lf 11879620745) (lf 11879620745)) (node (lf 58829979607107) (lf 1026932871938015304) (lf 58829979607107) (lf 58829979607107)) (node (lf 1666396739890462770) (lf 1103478676869480486) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436219409) (lf 116553870163979) (lf 8560199085085080240196) (lf 5436219409)) (node (lf 12819226791) (lf 864790091615698996) (lf 12819226791) (lf 12819226791)) (node (lf 123159329734800) (lf 9371981935014948159574) (lf 123159329734800) (lf 123159329734800)) (node (lf 2089087) (lf 1103512764146368586) (lf 2089087) (lf 2089087))) (node (node (lf 153933775536136) (lf 1144037459110920203) (lf 153933775536136) (lf 153933775536136)) (node (lf 9076653869361651925142) (lf 12214403126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1130511267736879112) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 8560226073697495678984) (lf 3490077) (lf 3490077))) (node (node (lf 4362346513) (lf 8265006121918684200988) (lf 4362346513) (lf 4362346513)) (node (lf 106115691421873) (lf 1144031961552699450) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012188368994) (lf 1103478675795738646) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3375445) (lf 81370168950804) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1400971) (lf 1144000075715018763) (lf 114355518177312) (lf 1400971)) (node (lf 32438747504683) (lf 8412670155297269645356) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921869) (lf 15301640264) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056518695862450) (lf 1130514568553513002) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 963875879145439243) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 8265096207105371308084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 1117012562409242714) (lf 1744981) (lf 1744981)) (node (lf 1157564758855778496) (lf 828743704423596040) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 981871590655615114) (lf 16643981323) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 34638576050203) (lf 8412697182392592056374) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 137998104789004) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309867) (lf 8559955859918876213260) (lf 3309867) (lf 3309867))) (node (node (lf 15235113123) (lf 8043735265026314502172) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 868410) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 1130494776270176282) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211615) (lf 1044936278552674324) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 7674755343157132083220) (lf 155653)) (node (lf 10773132750418740527108) (lf 116558702215196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161633475) (lf 981890277923422272) (lf 14161633475) (lf 14161633475)) (node (lf 15638257893) (lf 1130511268944838682) (lf 15638257893) (lf 15638257893))) (node (node (lf 81000833945388945089052676) (lf 954857684640038923) (lf 936849888569327652) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 981879283881033772) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436448781) (lf 17046683720) (lf 5436448781) (lf 5436448781)) (node (lf 2023543) (lf 1130534359763107882) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 12886040640) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 9371900851529957670964) (lf 3557187603) (lf 3557187603)) (node (lf 186922681532436) (lf 1026943867457142880) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227907) (lf 8559955857719852957704) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 8043555121041219354652) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 123157516910646) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364418639) (lf 1103475376589717516) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 828747003226963980) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3424627) (lf 936849887629803542) (lf 1597579)) (node (lf 125905692565637) (lf 9371954881531346681884) (lf 125905692565637) (lf 125905692565637)) (node (lf 954875284410613892) (lf 963875880487796800) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 827437) (lf 138002265882656) (lf 827437) (lf 827437))) (node (node (lf 647185) (lf 981883680853491723) (lf 8560145027595900534826) (lf 647185)) (node (lf 97318390292621) (lf 136350985551916) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 136353133035596) (lf 5436465227) (lf 5436465227)) (node (lf 17114783959) (lf 138001864130628) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136348821) (lf 963886874261880843) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996995733) (lf 9371972909123995729972) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761431) (lf 136354877866086) (lf 1761431) (lf 1761431)) (node (lf 3260685) (lf 74773099184136) (lf 3260685) (lf 3260685))) (node (node (lf 990895282651873420) (lf 9371756723147742019612) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 69823350956063) (lf 963875879145439290) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181492323) (lf 137998641659924) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 828759097855049740) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 936833390257373210) (lf 10000343173)) (node (lf 11879637157) (lf 8043591158634331406380) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 9150611986836148224064) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017630382) (lf 1103486373316771876) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 927837191354318986) (lf 981884783653765174) (lf 1044949475108126800) (lf 927837191354318986)) (node (lf 7449468971) (lf 954862082686664756) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 1144030862041235540) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056411) (lf 1130534361105285182) (lf 2056411) (lf 2056411))) (node (node (lf 118209782210711) (lf 119853881704459) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 1116992771199549494) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275530) (lf 1130493675550572552) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490073) (lf 1071957875511640072) (lf 3490073) (lf 3490073))) (node (node (lf 12819095703) (lf 981870486714007580) (lf 12819095703) (lf 12819095703)) (node (lf 1144019871287591070) (lf 13690830906) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 128108474425509) (lf 1103509461987557396) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457353) (lf 7010456383720266088468) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899086345) (lf 981870486713761803) (lf 104465953177632) (lf 4899086345)) (node (lf 12416589961) (lf 1144008871808286764) (lf 12416589961) (lf 12416589961)) (node (lf 113813212455107) (lf 1008923970718318664) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 1103489671985922086) (lf 2007219) (lf 2007219))) (node (node (lf 14026940553) (lf 125353654517818) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 1026919677798449204) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151171) (lf 1008926170412744794) (lf 5839151171) (lf 5839151171)) (node (lf 1153061709118619886) (lf 1130534362313244752) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 50031738740763) (lf 1117018061242564708) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 8486421108292781178934) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 134699301978120) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 666609712812425228) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 9371810766343270563868) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545776) (lf 1117012562409111610) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577798375) (lf 1103489670912180246) (lf 16577798375) (lf 16577798375)) (node (lf 3359063) (lf 828753600833699860) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 693636808134836246) (lf 155659)) (node (lf 15369281699) (lf 963856089278496796) (lf 15369281699) (lf 15369281699)) (node (lf 46734412161093) (lf 7822338327135587500096) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960523) (lf 1130531060154433562) (lf 7449960523) (lf 7449960523))) (node (node (lf 112710479126669) (lf 1008900880973791243) (lf 828759099599880230) (lf 112710479126669)) (node (lf 94569476931722) (lf 8412724198492798189612) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301387) (lf 117661435084876) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147447) (lf 1103489672657010736) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465171) (lf 1144019866924613643) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170915) (lf 8412697181293080428596) (lf 12148170915) (lf 12148170915)) (node (lf 14832804037) (lf 15033253984) (lf 14832804037) (lf 14832804037)) (node (lf 3318163) (lf 675614717204676616) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305635348) (lf 6715425576528734748700) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559197) (lf 9371972910223507357750) (lf 12953559197) (lf 12953559197)) (node (lf 105785658223678075989245982) (lf 134702523580428) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473717) (lf 7674539165976971395084) (lf 3473717) (lf 3473717)))) (node (node (node (lf 873787397950750852) (lf 3408249) (lf 7674701301061115166742) (lf 873787397950750852)) (node (lf 56628540137507) (lf 9371972895929856196636) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026937276964839556) (lf 8412697187890150195264) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076833871) (lf 16845094944) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647215) (lf 98965375500340) (lf 936849889374634032) (lf 647215)) (node (lf 846773498580123812) (lf 7084369478396991160372) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731147) (lf 8265123246295321624660) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 16443179102) (lf 16577650871) (lf 16577650871))) (node (node (lf 954862087519248530) (lf 14227767303) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424759972) (lf 136351522422836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950551) (lf 17046683754) (lf 16711950551) (lf 16711950551)) (node (lf 3211535) (lf 7674593206973476683784) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 7822239228152575868956) (lf 2214846491) (lf 2214846491)) (node (lf 96114251527134608856825886) (lf 105560230330426) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15369789603) (lf 1130494775867523092) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 1044936278015803404) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074117765) (lf 810733698323546119) (lf 7674611231267590848538) (lf 11074117765)) (node (lf 12416589991) (lf 819749694074175532) (lf 12416589991) (lf 12416589991)) (node (lf 1477237857751474184) (lf 9371981922920320254016) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 1144045712428351662) (lf 1103496268921569316) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473613) (lf 12214255627) (lf 7674728344649111994430) (lf 3288473613)) (node (lf 11879702699) (lf 12080070708) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 119861129461846) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105589) (lf 1103509465208782916) (lf 2105589) (lf 2105589))) (node (node (lf 117659959279767) (lf 14630871130) (lf 117659959279767) (lf 117659959279767)) (node (lf 135802102669463) (lf 8043645207327418089526) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287405265141786) (lf 1103478674856214536) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244315) (lf 8560145008904202862600) (lf 3244315) (lf 3244315))) (node (node (lf 53328528793629) (lf 10469457948) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738356162593) (lf 116555346772026) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099005867797004452) (lf 134700240994326) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293515) (lf 765693303332274196) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 1026906483658555403) (lf 127555697704992) (lf 1138699)) (node (lf 828759099600830600) (lf 9371810775139363586092) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8043708269824413548682) (lf 14630469704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 1103509463195516966) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 475147) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 1144013269854912564) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 8486529214475047567450) (lf 14295916691) (lf 14295916691)) (node (lf 1148555360443678910) (lf 1103512766159634536) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 85232590957989897477251082) (lf 868359) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622839) (lf 116560447045686) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 1103512759717183496) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 6493920523659648335884) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 1116978477548503068) (lf 11476967587) (lf 11476967587)) (node (lf 1153027620096901296) (lf 1117015860944044090) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577847527) (lf 134700241502230) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 828759098391920660) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 855766396733489174) (lf 548899)) (node (lf 12148121765) (lf 119857237147676) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289283) (lf 8043735284817523802176) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181262891) (lf 134701314785312) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552835717) (lf 1144008871808172039) (lf 936849888703545382) (lf 112711552835717)) (node (lf 26941055131661) (lf 1026915280154820652) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1008918473831350348) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798679) (lf 138000521216048) (lf 7986798679) (lf 7986798679))) (node (node (lf 3556941829) (lf 1138760) (lf 3556941829) (lf 3556941829)) (node (lf 819754100241744018) (lf 9371927873127721943092) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1761367) (lf 126459138850916) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 7231817306008113594376) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 7896017197248293535772) (lf 86322065875085) (lf 86322065875085)) (node (lf 864795044384964764) (lf 12214681654) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 193520556818464) (lf 1103496267310956556) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408183) (lf 882782497342226444) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 936831192174034966) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 10469851164) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503909071) (lf 9371927879724791709760) (lf 15503909071) (lf 15503909071)) (node (lf 69826438291535) (lf 1103473179177041956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 1144013269854748683) (lf 1071961177267748926) (lf 1433745)) (node (lf 846773498580074636) (lf 8043600170231632674868) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040730831) (lf 8412724220483030745172) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 134706147819630) (lf 25233924214) (lf 25233924214))) (node (node (lf 1237015) (lf 1144030862041055243) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 954863182198292534) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354475983060) (lf 1103463281693196296) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326223) (lf 8560054936911655288840) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 8486322014807327686684) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117047) (lf 119852807815226) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876069) (lf 134702523645972) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 828744804740546580) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 85771235573788) (lf 1044936278955327514) (lf 13221798021)) (node (lf 15637880999) (lf 819749697295401004) (lf 15637880999) (lf 15637880999)) (node (lf 50033081278531) (lf 136352327729216) (lf 50033081278531) (lf 50033081278531)) (node (lf 811091) (lf 1130531060825522212) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 105557411708939) (lf 8560226103384309628990) (lf 5435957257)) (node (lf 11745452199) (lf 8043645206227906461748) (lf 11745452199) (lf 11745452199)) (node (lf 114912791199888) (lf 125358687682646) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007229) (lf 138002266046538) (lf 2007229) (lf 2007229))) (node (node (lf 2214764553) (lf 15033171979) (lf 2214764553) (lf 2214764553)) (node (lf 135801968320663) (lf 105565330604086) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820175514) (lf 1103486371437723656) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3375389) (lf 7674755336560062316552) (lf 3375389) (lf 3375389))) (node (node (lf 6509830173) (lf 7822284264148849655836) (lf 6509830173) (lf 6509830173)) (node (lf 1441187619047604256) (lf 981902372551442490) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 1103473178237517846) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 882786895388737556) (lf 3211601) (lf 3211601)))) (node (node (node (lf 614411) (lf 10470121500) (lf 1044939574134423584) (lf 614411)) (node (lf 1044936280432230536) (lf 918828889097732140) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1679437) (lf 1117015860944044104) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 1130500274902138922) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 136348770959418) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 9371864822732938641460) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 9371972930014716657754) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 5682263782215928414216) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407194820755) (lf 136348770959466) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711688377) (lf 117659958689846) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034719) (lf 1103464381473275916) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195179) (lf 7453151215494289850380) (lf 3195179) (lf 3195179))) (node (node (lf 12013854883) (lf 918820093004709916) (lf 12013854883) (lf 12013854883)) (node (lf 11880144581317376901187) (lf 1117018059967332410) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1908841) (lf 1130534358420930582) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 882806691967041556) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 828752501456273430) (lf 1335429)) (node (lf 15369412773) (lf 8486511165991677591580) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 9150539929242110165056) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 138000520839200) (lf 876645) (lf 876645))) (node (node (lf 7527046280383705464964) (lf 918833289358835764) (lf 7674728331454972461094) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 126455380754476) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989769868) (lf 9371972922318135263308) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130791) (lf 1130534360165761072) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 112159515033676) (lf 117108525670547) (lf 117108525670547)) (node (lf 169328347856916) (lf 8486529193584326639668) (lf 169328347856916) (lf 169328347856916)) (node (lf 1540295950055694358) (lf 136354743648356) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 3293449) (lf 101164196823048) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 8486313007608072929308) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244511) (lf 139650191573046) (lf 35738356244511) (lf 35738356244511)) (node (lf 140752589652176) (lf 1103512759985618956) (lf 140752589652176) (lf 140752589652176)) (node (lf 3359035) (lf 828753600296828940) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 101165404782618) (lf 2483200005)) (node (lf 12282355879) (lf 139648446742556) (lf 12282355879) (lf 12282355879)) (node (lf 15436792014) (lf 9150593972437638709312) (lf 15436792014) (lf 15436792014)) (node (lf 13503584176538181550126) (lf 1103478676735262756) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695883) (lf 864791193341919286) (lf 1044942878038360132) (lf 1695883)) (node (lf 4228259887) (lf 819754095341912116) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 125358553464916) (lf 1712209) (lf 1712209)) (node (lf 17249018041) (lf 1130517868430622782) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838921751) (lf 14362435670) (lf 5838921751) (lf 5838921751)) (node (lf 11437512784544503578662) (lf 1026920777309962294) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1130488177992351752) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 909828288926007304) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 9371765730346996776988) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833759) (lf 139646433034298) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731139018789) (lf 1130514567077117972) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359043) (lf 693635708623208468) (lf 3359043) (lf 3359043)))) (node (node (node (lf 319495) (lf 954848888546885639) (lf 101166075904032) (lf 319495)) (node (lf 15637815461) (lf 981879282807029804) (lf 15637815461) (lf 15637815461)) (node (lf 99739700883462732043010058) (lf 13690830920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 1130500274633703462) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 117653516009483) (lf 936856480941473860) (lf 9731940489)) (node (lf 16040452263) (lf 105565196386356) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 14362165334) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 1130534361910591562) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 15301640199) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1116992771199664182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 1103492968507588616) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 1044909887320735752) (lf 3522845) (lf 3522845))) (node (node (lf 6510092321) (lf 8412580074508629049372) (lf 6510092321) (lf 6510092321)) (node (lf 106115691389105) (lf 1008926169741606970) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238713586335782) (lf 1130500273559961622) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3391829) (lf 1044916484389994516) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1663115) (lf 810742494416699403) (lf 1044949469739221024) (lf 1663115)) (node (lf 58827831877675) (lf 954857686116761644) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167996997) (lf 1117018059967332424) (lf 5167996997) (lf 5167996997)) (node (lf 2040053) (lf 1130517867088445482) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 981890277923356683) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 8412670159695316156468) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1144034160576118874) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 7010429355525432049672) (lf 3162371) (lf 3162371))) (node (node (lf 981870491076804746) (lf 16644137080) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 32439015923739) (lf 8486484158687564480566) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701855) (lf 1103472078054785036) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178801) (lf 8781316788803793485836) (lf 3178801) (lf 3178801))) (node (node (lf 1351717) (lf 8265096193911231774748) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 139646433312826) (lf 15235326147) (lf 15235326147)) (node (lf 66527500738633) (lf 1130496975293464602) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 1071957876316946452) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 936830092662407188) (lf 286725)) (node (lf 10773348923200854310916) (lf 9150539909450900865052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235375299) (lf 1008911876090298432) (lf 15235375299) (lf 15235375299)) (node (lf 16712016103) (lf 1130514567479771162) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000834017446539126980612) (lf 963864884028997643) (lf 101166076379172) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 119858310889516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167947789) (lf 1144050653250650184) (lf 5167947789) (lf 5167947789)) (node (lf 8523817079) (lf 134702523875376) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 1116998268757737479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 8412679166894570913844) (lf 3959873587) (lf 3959873587)) (node (lf 14295916741) (lf 125359358771296) (lf 14295916741) (lf 14295916741)) (node (lf 3252619) (lf 6493929528659879837704) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 8412490002516081475612) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834533905444192282) (lf 9371954895824997842998) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 105784551419033653416149022) (lf 1130496974353940492) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375413) (lf 7010456379322219577356) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3506547) (lf 101165136855062) (lf 1335443)) (node (lf 125906229436549) (lf 1026906484061798428) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026932878448541828) (lf 117660629778496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 630829) (lf 134704133701664) (lf 630829) (lf 630829))) (node (node (lf 385035) (lf 981883684142137396) (lf 7674755355251759988778) (lf 385035)) (node (lf 95119232770189) (lf 139649520484396) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 139651667968076) (lf 6376005711) (lf 6376005711)) (node (lf 17114783927) (lf 138002266783818) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136283269) (lf 981901273039798283) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 126455917625396) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650839) (lf 139653412798566) (lf 16577650839) (lf 16577650839)) (node (lf 3293453) (lf 1044909887320227848) (lf 3293453) (lf 3293453))) (node (node (lf 8117414155484147122316) (lf 819740897981153308) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823216705591) (lf 981890277923356730) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181459523) (lf 1103472078591655956) (lf 7181459523) (lf 7181459523)) (node (lf 3522875) (lf 882806691430170636) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 828753601236353050) (lf 11074084997)) (node (lf 12416508069) (lf 810742498040643628) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874249) (lf 9371972915721065496640) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407076245678) (lf 1130507971080994852) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187857) (lf 1008906378532012043) (lf 127555697705054) (lf 1187857)) (node (lf 4228243495) (lf 981883680853540916) (lf 4228243495) (lf 4228243495)) (node (lf 12396576851988690042896) (lf 136353669906516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105595) (lf 1130514570298343492) (lf 2105595) (lf 2105595))) (node (node (lf 100066162565266) (lf 119856096428122) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015777091751) (lf 1144014369366425654) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275482) (lf 1103473177297993736) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522841) (lf 7231979435594699227144) (lf 3522841) (lf 3522841))) (node (node (lf 104464276209814) (lf 1008892084880883740) (lf 104464276209814) (lf 104464276209814)) (node (lf 9371810785588483047582) (lf 981901273039798330) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 125909316706469) (lf 1130531059751780372) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162443) (lf 7231817312605183361044) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205138888510980100) (lf 981870490002604060) (lf 107764488110112) (lf 9740205138888510980100)) (node (lf 15637881009) (lf 8412580083304722071596) (lf 15637881009) (lf 15637881009)) (node (lf 120410416455883) (lf 14362001480) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 1130514568285077542) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 7114014731) (lf 14027202705) (lf 14027202705)) (node (lf 1369129474381430828) (lf 98963160629300) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 123159932829786) (lf 14430150867) (lf 14430150867)) (node (lf 9445881521099734106302) (lf 134705744511070) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50031738707987) (lf 15435874311) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297269) (lf 918834386655871030) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304989) (lf 137997836861448) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 6051198665889813790732) (lf 3227941) (lf 3227941))) (node (node (lf 2885984291) (lf 1008892084880998428) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231151800) (lf 1144034160575987770) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 1130514567211335702) (lf 15638257831) (lf 15638257831)) (node (lf 3408215) (lf 7674593213570546450452) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 6272586621870053474326) (lf 286731)) (node (lf 99517413499043) (lf 117658213859356) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505183301) (lf 8265060184905422045248) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960491) (lf 1130534358689366042) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552868493) (lf 94567328989228) (lf 855785095410728998) (lf 112711552868493)) (node (lf 95668988559498) (lf 1008900881645305900) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724082829) (lf 119860458373196) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800679) (lf 1130514568956166192) (lf 8523800679) (lf 8523800679))) (node (node (lf 1946329093) (lf 1144019867797536832) (lf 1946329093) (lf 1946329093)) (node (lf 12148170899) (lf 981883681927544884) (lf 12148170899) (lf 12148170899)) (node (lf 14832803989) (lf 136354475212896) (lf 14832803989) (lf 14832803989)) (node (lf 3350935) (lf 8559964864919107715080) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635340) (lf 810733698726395932) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685058221) (lf 1035927976967716918) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 138001058463756) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 765688905285763084) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3424633) (lf 855766398881218582) (lf 1089541)) (node (lf 56628540203047) (lf 1035913683316555804) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430101699) (lf 981890278997311552) (lf 14430101699) (lf 14430101699)) (node (lf 61030076833839) (lf 134705744511008) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81605370723245044590002182) (lf 12080021511) (lf 1044936280431722544) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 819754093060210740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 119860995244116) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 16845832286) (lf 2039929) (lf 2039929))) (node (node (lf 954862087049461892) (lf 14227767307) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 139650057355316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950549) (lf 139654620758136) (lf 16711950549) (lf 16711950549)) (node (lf 3244303) (lf 8560036922513145774088) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 8043600157037493141532) (lf 2214846487) (lf 2214846487)) (node (lf 96114251522628260181950494) (lf 12885426234) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007363) (lf 1130496974890811412) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 5682272796012252938260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 810733698323546123) (lf 765696605356900378) (lf 13221601413)) (node (lf 11879637129) (lf 7084369473998944649260) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 12885770304) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 1130517866685792292) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 12214951990) (lf 8560172060188781084734) (lf 5435957261)) (node (lf 11879702695) (lf 1116991671687921716) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 8412724221582542372950) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105565) (lf 1103512763743715396) (lf 2105565) (lf 2105565))) (node (node (lf 2214780949) (lf 1117012563684425818) (lf 2214780949) (lf 2214780949)) (node (lf 105015642841255) (lf 8265006136212335362102) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 1130500272620437512) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 7453367386077380771848) (lf 3277083) (lf 3277083))) (node (node (lf 4362346527) (lf 1116978477548388380) (lf 4362346527) (lf 4362346527)) (node (lf 1441187619047604256) (lf 14227767354) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9003056068993060733092) (lf 137998775877654) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342667) (lf 792714901499150356) (lf 3342667) (lf 3342667)))) (node (node (node (lf 106507) (lf 1026906486276390940) (lf 130854232637472) (lf 106507)) (node (lf 1044936280432230564) (lf 11543314476) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 927853687049044106) (lf 1117012562409111624) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 1103512761730449446) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 1138746) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 8412634130898297126964) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 1026940568922259546) (lf 14698602707) (lf 14698602707)) (node (lf 17249067257) (lf 1130534363923857512) (lf 17249067257) (lf 17249067257))) (node (node (lf 85232590957989897410068490) (lf 868363) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 9371900852629469298742) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034775) (lf 1130534357481406472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 828743704692031500) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 1144000075715379228) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 1144037459110920250) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 137998776385558) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 7674638249566820237332) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 882787994900365334) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 9150566931048665137180) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311491) (lf 8265096213702441074752) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076801067) (lf 137999849668640) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112711552966797) (lf 864790088797028363) (lf 101166210596902) (lf 112711552966797)) (node (lf 3288703019) (lf 125355869110316) (lf 3288703019) (lf 3288703019)) (node (lf 121509793800333) (lf 123158993305676) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798647) (lf 1103509463866605616) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704687637) (lf 963882476215304203) (lf 5704687637) (lf 5704687637)) (node (lf 1482805) (lf 8412724202890844700724) (lf 1482805) (lf 1482805)) (node (lf 1540295950055694418) (lf 15301689444) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3383707) (lf 7674539163777948139528) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186389) (lf 8043591149838238384156) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 1116992771199942710) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 1130517865075179532) (lf 193520556703776) (lf 193520556703776)) (node (lf 3424567) (lf 909804095509102604) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 8560226081394077073430) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1116978477548781596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14362984642) (lf 8412724209487914467392) (lf 14362984642) (lf 14362984642)) (node (lf 69826438291503) (lf 1130494776941264932) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 100059450884107) (lf 909834889216999492) (lf 1695889)) (node (lf 1433647) (lf 8264961099116549947444) (lf 1433647) (lf 1433647)) (node (lf 1695947) (lf 123159530176596) (lf 1695947) (lf 1695947)) (node (lf 25233924200) (lf 138004682702958) (lf 25233924200) (lf 25233924200))) (node (node (lf 5838659603) (lf 981902372551442443) (lf 5838659603) (lf 5838659603)) (node (lf 1499191) (lf 963870381587251254) (lf 1499191) (lf 1499191)) (node (lf 16644751572) (lf 1130484879457419272) (lf 16644751572) (lf 16644751572)) (node (lf 3162391) (lf 828759097586614280) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 819740901202378780) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117039) (lf 7114129466) (lf 140200686117039) (lf 140200686117039)) (node (lf 6778806309) (lf 138001058529300) (lf 6778806309) (lf 6778806309)) (node (lf 3506497) (lf 7010438369321756573716) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7231862348606289805445) (lf 864776894657298443) (lf 7674728324857902694426) (lf 7231862348606289805445)) (node (lf 15637733513) (lf 100067101294636) (lf 15637733513) (lf 15637733513)) (node (lf 58829174300739) (lf 139650862661696) (lf 58829174300739) (lf 58829174300739)) (node (lf 811059) (lf 1130534359360454692) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 105562444922938) (lf 8781695118660283990078) (lf 3288604689)) (node (lf 12819226795) (lf 8265006135112823734324) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 9371972927815693402198) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1810621) (lf 1103509465611436106) (lf 1810621) (lf 1810621))) (node (node (lf 153933775552532) (lf 15033524320) (lf 153933775552532) (lf 153933775552532)) (node (lf 7010591510958326464662) (lf 9150449851752004452406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 1130507969201946632) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391773) (lf 8560199052099731406856) (lf 3391773) (lf 3391773))) (node (node (lf 35736342732817) (lf 7896071240443822080028) (lf 35736342732817) (lf 35736342732817)) (node (lf 175926222913568) (lf 1026938369496236090) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 1130494776001740822) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 909808493555613716) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1155211) (lf 1116978477548142603) (lf 936856480001851424) (lf 1155211)) (node (lf 1044936280432214152) (lf 112161729380396) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535388921925) (lf 1144037459110920264) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 138001058709546) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 139647305891898) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 7896161325630509187124) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 126458467762266) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 666607513789169672) (lf 17249018049) (lf 17249018049))) (node (node (lf 711654513434574986) (lf 139647305891946) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1116998273120780468) (lf 9371909859828724056118) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332690001999) (lf 1130485979237498892) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244331) (lf 7674512144379207122956) (lf 3244331) (lf 3244331))) (node (node (lf 15235080355) (lf 112160655638556) (lf 15235080355) (lf 15235080355)) (node (lf 1614019) (lf 1144039658134208570) (lf 1614019) (lf 1614019)) (node (lf 66527500755045) (lf 137999044313114) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539291) (lf 936849887495585812) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 828753600967917590) (lf 1597573)) (node (lf 15369281669) (lf 1008892085552283676) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311429) (lf 9371900858127027437632) (lf 125907840311429) (lf 125907840311429)) (node (lf 876621) (lf 16443179040) (lf 876621) (lf 876621))) (node (node (lf 7527046286980976582794) (lf 954862082686615563) (lf 8560226090190170095654) (lf 7527046286980976582794)) (node (lf 3288703013) (lf 11543593004) (lf 3288703013) (lf 3288703013)) (node (lf 990904631520952460) (lf 126457528238156) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130775) (lf 134702926594110) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136283283) (lf 13690830859) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 1026919678201331764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761491) (lf 139653278580836) (lf 1761491) (lf 1761491)) (node (lf 3178765) (lf 855758700152094728) (lf 3178765) (lf 3178765))) (node (node (lf 846763051944411276) (lf 810733701947621404) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823350956091) (lf 9372062982216054931510) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 1130534357749841932) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7453232280287582666764) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 855768595756744730) (lf 4630683653)) (node (lf 15503581351) (lf 7084360466799689891884) (lf 15503581351) (lf 15503581351)) (node (lf 126458200178882) (lf 9371954901322555981888) (lf 126458200178882) (lf 126458200178882)) (node (lf 140203773452495) (lf 1130500274499485732) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433759) (lf 918834388870463542) (lf 1071964475802632260) (lf 1433759)) (node (lf 7449485359) (lf 100067638165556) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412361) (lf 9371972926716181774420) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712016057) (lf 138001460740158) (lf 16712016057) (lf 16712016057))) (node (node (lf 84023517546408279781031942) (lf 1144031961552699403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 1035927976698921014) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905947) (lf 134699301470216) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 936849886690279432) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 864776894657544220) (lf 6375858207) (lf 6375858207)) (node (lf 864796144030826654) (lf 981896874993221690) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778560549) (lf 1130517865612050452) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 6125012668180596998164) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 954848888546885643) (lf 101166210138144) (lf 1122313)) (node (lf 12416491657) (lf 1026915279751823404) (lf 12416491657) (lf 12416491657)) (node (lf 99740291179273090748661770) (lf 14227767368) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 134702523793446) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 119852807700491) (lf 1044942872669569092) (lf 11879456909)) (node (lf 16040583343) (lf 9150449850652492824628) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 136353804124246) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 138002668699728) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 50029859676187) (lf 15301640203) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653869361651826838) (lf 1144014369366540342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 1130514566271811592) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 8781695088973470040072) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293649) (lf 864776897476165660) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197744825) (lf 1026940568519524410) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257891) (lf 134702523662358) (lf 15638257891) (lf 15638257891)) (node (lf 3424597) (lf 828752501322055700) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155085) (lf 819749693805658123) (lf 828753601907441700) (lf 1155085)) (node (lf 58827831894059) (lf 116559775957036) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 15435874376) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 138000118562858) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 1008911876090232843) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 954862084163272756) (lf 3691421747) (lf 3691421747)) (node (lf 186922681647172) (lf 136354072559706) (lf 186922681647172) (lf 186922681647172)) (node (lf 3187075) (lf 7453151213295266594824) (lf 3187075) (lf 3187075))) (node (node (lf 981871590588432522) (lf 17046683659) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414164371814629418) (lf 119858981978166) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909938767) (lf 1130493675819008012) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211569) (lf 5682272791614206427148) (lf 3211569) (lf 3211569))) (node (node (lf 55528894275619) (lf 8412670146501176623132) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663171) (lf 16643981370) (lf 1663171) (lf 1663171)) (node (lf 1621353597059760200) (lf 1130500273828397082) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3318163) (lf 7674701299961603538964) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p38528 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c36191c4a3731b14554c07902f52a2e8e8818500ee367a444c3c905a20fb21e1c6c31c660f0c74e83dd07820d246fa826502a635ba1e1d1df1d0a0f0c1498e57111238cc12f8d6f155207145454aa98d860f241a48a8b82a637d2544c1c3236922261e191df1d0a02fc1688e9d0526395c4448e331496097c6b74a4b82aa054c6e48df5112b03d40a34889a3be3a141e182d11d3a0a4c72b83491bea097c6b7873d82a638ca384c73d10361dba2d1c8390e310f0e36185a30e1222541e083c30d861b142d18a8b0e1222541e282db078247748ef8e850ce6199c1cb8df506ba46e41b6869115121b8487b90f28e131b14445888923ba477c74280b3038a070c7758df51c1e03cc38491ca912b0f2c8ef8e850d8a168c52e8a8504fe22248ee807323de47ca2e5c47508b9168e44a86c307820f0c8ef8e8523aa479c36183c505b60f045518a6523ba172c54b86730cce37d41ae91b906da0d942718aa914961a2c87983010b4620ac4208820912b477c74291d5112a474e1ee8eb6912b0f2c8ef8e850d862994551827f112a477403991d2a3c31b2c36383c906d20fb28efc07b23bd4756775807323c20f2c8f691e723ba1b0c8e691d507920cdc1a98e7100ba07a416082310eda1c1c39780af018e38cc06580d91b3e3b9403b91d9018a383c25885411db947c6021806aa3ab473436280bb01860adc16d82d123b239c474e8e0f00ba475c2a091d5019a47c476e51f5891e11c28f0d1e123d947c62388ee5091e367a8f6d1f11dd546e68f680eb01e646e28f9c6c323e547c66fa805b23ce477436286c30b0247a403a85411c1e01e40bf91df01d63a148f683cb23e247ce1e483691d6d47c68ee82b723df0b448e9ce9d23a638ca8f6c05b0d860f041e28337056e0b6c09f8e710e7e07a411891eb8e1a1dc28f4c6c52395479e36281c31dd6383c8f2c5412395478e3b880af0e1a1cca8f0c6c307860f028ecc6c523b1477e16b828aa3bb38cc8edc1ab0d8a06b40d78e0f1bea01e48ec51c183d208c28ddc3c31be9172e36191bb078247242e580bb017e0adc16d82d105ae39c474e8e8500ba01cc8e08eeb0d8a06f40dc8df51c1e476607e817ea3830f2c77591cd23ae034c6b791c100d5475e17280af0efa20e439551d58d8a036c172877d0dfe1cac05784a52395474e06b82e50efa1bfc39580af130b473477545cba376472436183c10d961b1c362866f0cbe0f2405c80c1035607140e1828b1dd637d47078e8500b603cc3848edd08e60fe42e585d104c21f2e12e83ec8e13383c71991d1239a01c436586c90d8a15045428a5d04fe26140b581a503461d2c3a7804b013a1c0c38484750e5a1f2c22e80af07e2036476884951dc947460c08183030a37246cf91cf809602628e6c6c50956472e89b8edca3931b0c8e3c0b3237f02d41e451bba3761b1c333865f0c120db436051bba37646fc55251c5816a038c8e1c3ed07894706337865f008e01242e851bf872e17d487d86c3154d46f687b86b0a3772a945378eef0bf62a743378667048217ca8dcd1b51c1d46de10e9134a36b1b148d9c07902fd43ee34390faa3630d1c75b43c386923ada1e0c3c3017e0f023cdc0c107891c5638a879aa35f0c748b5d16b0f3907d60fa81f70cf546b628087138fc21ad43898834a3571c5c8bc51a98d0e467438bc717107d469e0ea8594a34b023425051a38d1217ec35851a182c606328cfc7e106021c4c3c7831ca33b1a1c371515fa2be1e728cdc31d233320b48cbc83d0f11465641686b4a31f1a0c8c747178e2e20ac35a519389be14028c8c6950a2d463e185832ea31b042418e518b8cb20c728c4c6870d69461e0f8802ca30b07642ca518383ba16528c0c7170f6145fe2ca84df100e45f63ef8500a2f7202438987b707a545e634986e2a2ef07741e951758e2e1ec41e951738f621e4e4208792a2e3164c8b7c7dd107a20123c5c1d907a51c463c583d30e221ed28b6c83f22d721043c3516985fe0c728b3c13d067d2096412865aa2cb1d643efc8310fbd1fb63f688410ea91d163898744a2c71f6c8b0c8410fd9457e420882aa2bb1c443cb833ea2b7159c0d247e590821f928acd1530cf5455e3ac915590621e2a8a9c027005216ca8a8c699027a14628a7c38d0db1453616a8288a29715a420d8498a293164c26dc82f1062201a268c4d1016e136a8a3c67f0b95451637786c0a2871a4c1d0833ca283137c27f513f80f607b489ec2d7051144ee19380f9025144e61ff846ca26f01f425b83ff08e544d6341836f07120cb2899c2e922631da4897c8390ef944b636186f322570e2c36c512988721aa421b5127896e179621c85df8bbe179433d5125817a00b20f8c1ef03e219ea891c4b7086d44862b2849c8ff320e43fc511f81ea04aa88ec5650941446e3618bfca23320e43e9446d80fa12dc23651179abe15046b351158d0608742e95113896644461fb8438a21f12cc26c510d896610e2885c0e500d544262598436a20f089c109802ca20b15b41c986d8a20715b436c510185b20a2a407c83d101d43fe338866321fb159436c45a38b46196a87dc6b321f31b8487bc82b21eb210441f50f38d161ad2878c68d0d6943be27584ed005943b68768621043a2ca2876c219043a2922875c30707320dfa874c1f305aa090a873c56f09c61512872c4c10891) (ReplayFast.packedGroup 6 0x34c0668d4b23e2361a8e4c1c51cfe15040dc807500ba478414891c9015e031c06980cd1a96361c913d223244d4726148807500ba1b0c396872f0e061c1c3a587c90eda08d41198337002200548e483c902d6117405d818108ea020404f8d86a43b01ec16b828b243a48e68f69237808648aa919c07300ba07a474c9231850648be3b5883b0ee918e61e180a91b1e071431c520d80e60714362913723c2381c7338ed5037207a4257922f23612066906876c8c73478415f9231095a186431c88190e0e1db49198e6b246b017474c52338d8a25b467c8e990a8237ea918c0730d8a44dc15f8e6700ba3a643b687070e5e1b1489b91e11c0e0afc76a84af037202bc917c0d71c49476e8ed8d22a45b1cac41c871ea43b01ec16b828b243a47b2915c0dd00d548a6066829d05d1489e03b8043013148963628cf717f2058c518522380d6488636586c9008601140d351f5896247d2387c0af0e1e1cd290fc72f015d487603b81c50d860b5c14583c9054e0d24136521b83c60a3a74cc1e90465363e6c78e99018e47c490d51f580ee1b148fa521b9a9e485e0688e1ca3b709f45fc51d98d961b1c36186730cce0d741f683c09d33363c03b83c3243202a472e82c900ba476405f81ab038a070c6ff8071015e1cbc383876d1d12485c74c85d70466078c0f4828f1ce947666c78077015239741e1921d23b639d490f91d92435487e36291e11bfe44dc747861923fa3a528edc0770d860b5c14582a7078a0f241478369003a476c035826ca43b01c40398dff1cea46d416b8027051d486e90c82c900ba1b0c057872f0e0e1db490d833707923a2416b8e7503d208cc2eb8e99242f09ac90b521b80ba08c48e081e31cea0b5c14751d980ee476470e4d8f878648640548e5d059201748f68d8b23be01bc73a921b243e48746c780aea3b306b40d78dff23b2377290fc1e900de0b2402e86c50e5a1cbc38187070eea1db411985d71d3244dc747861905060a6471f82611d11486e90d8d8aa43b01bc0d580af2437032c70e52198d8a12b4902d1371d1d363e6c791e11bfe06e474a51e180f247626c7cddd037a3a52054c6c305b602a40d591e107891e163618a9d1b1e2a7a054c3c3240a1e140544d8f8c562a9a054c6cb0d8e1b0c05483ed07820d4c74482c500e6363c14a80cd1d5e3784257805b149702bc39586ff0efa0ba2054d1ed23be0b6c3618247068e094c1e083c9079607140549217149635ec6bb81531a65485e70e8d4f2413054c6ee4a4b80e60a54066920881531b1405484ad226e292a902c78523da477c16d83c30d8639dc1a392050791485689b8e06a4271864753521181060b948e1c7210eff20ec3bf4a859686295c13e8b948f0b2a141238a850f0a071412491c31bc11cee414873aa41f1cec906c8290e5d470e6a981531c411e1616d86cb0d8e1b0c8e1470d8e1a1e12905d20b1c1606f46e5520b836a06e46f75209857e1b1417291d70efa002c02d86ff1bb21dcc89b82830c32379a903c07100e637f2542c2db0d961b1c3618a85078a0f241a383ec8e6f20e439b4a85838a2a146e98e1302a6390c1298d44950b07145428e1d1bba054c6a782531d112a161e182db00ee47fc90281e7058a01cc0e181c50356030436582ad0d8a1b0c1498a85240e0d1c1e083cb05ca1df489b86ff0ee60a0c30c8de700b6292a903d207150b01dc36280a101ae036c5428e2923ea3892903c2c500e6481c3be86ff0e563784757805b095e02ba903c2c505d148160e181c5035639d46fe8dd91cfe386415f807100b612bc06b80af0e561bfc3be8e77057e1b0c1a3920387820f2c175520190361d3a542c2c500e61b142568619150a0a0c3ba87030e5a02bc06b8df70a8238b28fec54119f1476e36586c70d8602cc8e14a4b858a01cc7478e4b1c4a3b5414980d7095e475a1e1c6cb0786476c03b8a4b130a0b6c8fe82ad23ff07cc14751fd930a3adc8fdc6c307ba47761a383c0930b47744c251d3866e0f2c8fb5131a2620b924c2ce71130a3a748fd83c323b60a9474282c100e601743618eeb239a02bc39787070eda470419b91d2a3f70f0c4c28e9d1c661b0c0688d6f23f207148fd91d3a3a60f028fdc6730cce09941ae51f985a21b0c17983c4930b292c72b8e7103ca476c03b83c305221b2c17082ad05ae0a3c0138a891c1e01c44c291b101ae38ca8d8c2bb00ba1b0c05791d70e5e0f2c38383c10eda0cdc1184a4ba3b60f0c14886c3054e0aac7428e9d00e60ae452581ab038a3bac6fa8e33239a016c06b80af0e5e1c1c3b691b11ce2475c8ddd1c107960cdc1e051b1949606ac8ed83c3054e3a1403982ab1d3a0ae477591cd038a37d402d8e3301ae02bc39586ff0efa0a4417286c3079646c41e045a38b461da2525ce33149647e46b74a4b9496054c8dd51f984be3ada8fbc2e5226208c28f9c8390ed1476e8ed80b923e5476e1e191ed1c661b2c8ed82b323e607146fa815323ed47ce1e191ed05a21b0c8f951f784b635ba8f9d1d3078947be41d874aa3b7367c1e191ed1c66032c8ed82d100de0a4436286c305460a3c72b8027005600e45448e0f030a020c38f86ff0e9247bc1e280c1038a11cc7758df51dba03cc2a0816aa3df0f0c8e991ed8d960ac415a807b05ae47528f3c2b523ab07b414751d18e96472e41d872c87870f0c75b51c58d96)) (q (ReplayFast.packedGroup 6 0x1b2c32f867315b62d4c1b2832c86f30a4436286c31bfa01ec146828b003a00ac0f681f3016a030c15b82cd05b211cc6fc8dfb1bfe383c703829d00ba08c403a84ad1af21dc404e87ff08ea1ccc3e6845f07e2381424a8e0901b602bc1d58d2c84f709ec1bc8b2b24f60e7c9428e0124ee091c12c8d3d1bf637fc02c80d323821da4943c8390efa0baa942cdf9052637fc70092838cbe19bc13385cd25022d4c5c4820124994a061b4836515b608046204b2b86f20e5c36586c30d8e0e9c1cc8c531656380468dc25907d12cae32f86730cde1b0c6fc913505262cac6ff82011a3617341338e0086f30de493fc3a724f71b0c6964a858f221eec41b90f086f347841bc83970ce6199c93c839f24f607f4542824706c22d4c9268375172e0c6c343927c950b478414886730cce2a1293dd1e1052219cc333927b150b0d6c542527b8ce649ec1b2913516a549ee8f092790d96197c33786c724f62af45a98375172e1a1c93f82011712173413383e8a4ff0c6c93ec7910f7620dc35a527b8cbe19cc337866706c20da412a85cd0c4a310293cc65f0ce619bc33386c317320d6c1b0824704aa17343128d1aa4eb0e041c18307060249b693692751b1e34f4700927784ca097c6ff82931bf149d67018d5723c2378c93a8d9124de36e40a78e22a4eb0a6414a8e4704b63a2a936d26d24e7380c938ce2323c2054c6f151e183824782937c0790d8a03dc0ca817ca4db1b0c9358d8f24da0f140e28dcb02a637da936ce01249b0da41b78abc9b1f49ac36181c3249a363c1e2526b85be0b441734d8fa4921b2c32f86731b1e0f741978b289b1f070c36586c71b1e0b7c91c83eca49b070c8f086730cce1b0c17082e705be48e41e4924d06b949a618383a70701499e0a981511b494996361926385be498625a8648907f210441f919ca4bf37f430c8e06a38b02cc8e25117a22e34f292ec2e105ce496e16f92598d86495e25d8648a4ab1b0c3245253896a0312928c2b905763962927c5d50c8949361208644a4971b0c0e283490791492607b8a88a39f02cc05c91cea48f491c9248d73030635e2924c189030a368a923cda51bee061c6bd4da99b52053c6e9524585be1b0c91c92438182192291cc6c3247148f60e2923ca47f0b84173523d8692051a8e5c301247938ee14180af23961dd26bfce3b1afe361a907c6c5226e39ea8d8c07b05ae0a2c147829103c646c2906c0af103247028f6c8290ed938ee14e82951c751c6e414871aa3b31b1489b8d5e8f0b186473346ff80b602bc907813e85cf02a436286ff241a0b9c05491d90dfe0b9c3c2825f0e0e47b291ec31b243b45ac1c0520390821e728edcdd91cab054c70c47858dfe363c05483c30d9619bc333921d0be6480c7258e55247a175c1568e3b23b61e12901d20304e148f603e86c50d860b5c147802b08e6030491cc3c506d20f22901c6c5226e480c91c8784a43b1bfc17386c504d644dc8f6d1ed1bcd480e148829323be39ea8f6cd5f2377054c7124e31a26e379a6f9c0c107911c1e36291368e07035c0698d408dff363c05483c3243a48f48f686190dfe035c0698e3104d6350237fc3c323da18646f9923d243a12b403a8d8f057e02a438381af0dfe0a4c71882611c251bfe0f4805d0d860a0c3b987750dfe1c0c3be876b23760b92718c66f0cce17cc91f8e308e0f017415f86c3015e1cac39786ff0e0e1df43b69203238147c68cc86b2a3db37cc91e921d00ba0f0c25680751b1e0afc8f691df23e238640d780af0e5e1c1c3b681531a9609ac12f8e831c76175c0f28232a44b150473f51f1a3be47c28f6cdf3247a487402e83c3095a01d46c782bf0d960a448f682ad04be352c0698a4b035e38628f6d1ed00ee0a446f9923d243a0f0c25680751b1e02a4362866f0cce0b5c147802703c62a2492191b101ae034c6fb8d4104d617cc71885d719ee48946918453012e327a921c1af036a37da6f9d23d243a0f0c256807505ce363c0548df31bb201ec16b828b051e0a4401381e31b9e2a2406b8dcb035a46c26f9c075057e18640f48df304d6098469d8dd301a60a4c14192418eea1dfc1744df38cde199c2f98df3247f175c691523d81520b9c8ec4d7f852635fa90ec0a91cc202a490e8e16a3370c048cd86b2a43b0f0c0548d8f05ce487472c8dd700b612b403a82bf01ae06bc52582931c6e097c0a98d48a43b375c02d84ad00ea0afc03d82d705160a3c1488027151237ec0da8e170c73035c52542e78152487405486c505ce18e4906d1371ccd1c8641d87208c730f0c054863905ce48f46c786c50bae44dc9068ed90526392c1308ea6a3fb0cdc8e042e7a47a07148f083c30d8a1b0c30c82e71c1633e469685810a4a3372173c3c3247a186405482e71cd61b148fe42e7878648f40e291e1240e363c14b81e900ba186415f86c305061dcc3ba86ff0e061df43b591c1066e0f041e582e6a47b07148f092070c720f0c6c782bf01521b143618e591bfa017489b91f11cf639fc25681b90a8202bc395872d0e5e1bfc38187070efa1f243b6923d0462480e19b9202a47b1b1489b8e7b095a1b0c00a84630c56340291dc0e12393013404c4639838a47841e18d8f057e02a436291370c72487472c8e7f1bfa39ec257807523e2017473f86c30372472405791d70e5e0f2c38383c10eda0cdc11a51f1818e) (q (ReplayFast.packedGroup 6 0x4b1e0e1833924ed4b1674583391bb94b0e36182d1172d1dee3ff877aa58307141ac52bf9c7e39d48eac07b23a94af61a4927ea5774aec70752a783da4a9a95dc37b1d091f0641487c0a57307b415852b7859a396291ec0f524794ad603b82a505154ace1698648a56348b405752af8e5a02ba8e8c37b015e47440b45119815e132c88c872aa55b39d41bd8e8aa3bb1b0c8ee52ab80f60b52954ca0307ad4a9e03d82a305194a4e0a89292a50319bc33386c325012bfe06880c91c3a384c57f8d7aa54b0dec14052a389c615bc2a352a18d864a7e0e1929d85a20f1294dc07305014a660e18360a52f46d407b81a8a52b0e7c1e8479f907a1e7a3bcc81b0ef1499e8da80f723c2499c6d0929382aa373a8e4c7d90f5e1ca2393c77b0ffe1c9a57fc07701be0aac8e44a03905e1ed2387c70f0fb10b560f982d5051d267e5018aff0226267a501c111022e280a948c7ff0e154a3e8f086c3018219246f786dd1be94a3600d8043035205f2945c81b0e614a1627091aca507136c2ca527f8d860f741e051758d0e1aca3f7c83d0fdd1e768ba879c905f20c441752458e6602ba8ffce0323c2378a6c7d1e11c012e663f5880b108d1f7641e87dc86f3053c18e427b86020c720bdc6c504f60de4922928b1b1e47845cc8e8b1bc6016c71180d7035e05ec05f80c11d7e49fc73c828f23fe00ac731847305763aec03a84ab149549fe361927f0c923b1293fc4af250905ee8f08b991bc6388c0d7805b1d164a2c36586c90d8a05fc0bd8027005203dc0d492831cf249fc92c8ec5250a128c25684731d754a1615c80730c7149fe7458e7905724a2c36286c3018611cc75d927f05ba398c55e9232a4ff3a2c73c82b900e6035c93f8ec4a50747846f181af01ae016c3628309051e025c06182b705b211c47628ebb00ea49fe2568a4aa46309ac761512f851e39e25ccd1e10d961b1c5cc923125161b2c339866706c20d6c11e91ff048e0da41568aa297334a2c36586730cce0f2c5518b9906c20d6c11e91ff2505363e9228e031b1e4a145ccc3cb173249fc88d47738ee644bc17252858d8e1b2c1bc92451c06363c918c3e9251d363e94283791bfe491470182bd04f619cc33386c3066e08f46fd835906d248c416c8e0f1bee0f346c78c5295471b0c5308aa3073e29a2918c05d1bfa481c0f4923123814a16922837904f61b2c363928d07d24a12946ce0325161b2c36186c723fe4a349488a6115460e7c534836907c94a463659290a51b380c365928d25230ab41238e00a51f2e645d6528d8d864a34530528b8d9601ec03b82b1111d4a166fb92451bf601741bc8dff1c060af413d86c303620f3406b8bad1202314c17291d7074e1e0425188290eda08d492a86351c1d49161bc86c324d60b9c9229243078949161bc82e70d961b1c92283eca507091c156437984f61b0c941926b06f2070c94283c486f309ec94186c306f20f04944c3dd1c010de613d928504f64a0c6fb926b0ce6199c36183c5038a372c944835d04ca0de2944d26b0d860f140e28dcb1bee093c1bc528397f61b0c9418e0325160e7c696528397f619cc33386c323c24a0c126836125122e64179928d95460e9c52a4b998d862e641cc83a718a52e663618b99073e2d4a944c66f0cbe4a0c12c82670b9a47843398667049a0d847238ec325164a242dd8b88a5132fec170830725120e02945d285189d4a261e89181a3021e72942c2f3153d4a0e8f08bfb0ce6199c361835b25060bcc551928514a94a0e339866706b62fec361928316a6314c942c3a71d414a0e339866706b62fec3618ea1073e0e645cc5281a4ae17ca93fc3a1168149ee122835884f709ec5fd526da3320c6a6c7c6dd1c152cae143877710521db474c8abd8baa190a3d8c1c506b909ee33986670d862af43ce88410f0e09ec93587b116564784628835d0482363c32282e69b1f197c337824504a217346c7924d0402345a595c7b11c011f3634885790dc51ec613d926b0522477c91c924b038637dc6e587cd1bf909ee595827b157a1e7442087b124da3a2c93d82591c8e0f44941527b84f63a82936cb2b04f6380c14883091cf22af43ce88410f0e0a4c936924d86020c6a595c27b249a2caa938cea1048e093472382931d15493619b8c5105220c2473c8ea1249a0a4c745826524e2355a93cc7071d7549de0a98e22a4eb3aec2568ec4861301e4184524d9d4201e41488e4704be09646ab8e8b249a364414a8e7903da0a32926d1e11bc649bc702c1511b713146361926b172f070c1e44b2b866e09ec14886c31c06477c93583c91bfa07146e58df71c021f3693b837982a634f213dd27f04f50c26146828b004e02fc8da427b84f60e5c55e879d108220ac3c382910d9619cc33386c706122cac1cf87cd06f201e48f0835b16a60f94178828b1ced0de61488dfd06f201ec56d4b2b84f60e5c14886c312ee49e48f08dfd06f22b6e0f1828c8f9b197c33786c30f9a0da41b6836518a6314456d86870d660c6c2fa81fd0b9a4a023e6c65f0cde1b0c5cc8b53249a0dd418d8b9703fa080434386b3171217d42e6430984f60e5c339866706121f3255ec6730cce49d41cb827b070a0c2418387cd86020de48f09279073e1f3455e8247249a0d845a94abda3c21b2c33986670d8e0d6c1f38b528f9b19cc33387cd249a44d41ad8abc8f9b) (ReplayFast.packedGroup 6 0x2fc32480a907d24aac93c927118ae2ebc627827d1d0a39e436e8e7ea4e34aac1e692711cf149e603092ab01821b0c05f864901524a4c36386cb07d21cf40d5805924f2481c36191d718ae2ebc627863125763b1293cc3cd1d8a4bb42569278a5db1cf403092ab240e06ac973c05914954b1e39580aea57f0f341bd8a5aa5274b2c15e8e7880c3030405f86c30c9201828f2c6c5095648528e6c0bf0172078c0f492c6a25f0dec5ee4e578d8a12ac89b8eba80c301840e28e571ddf3bbc16482cb1cc53bbe73882c71d89395e9498061038a1cf40d580bf017201648978e711c1e38cc7628eeb239a01c4057872b10721c643b191e51d0a0a3c14581e303da0a4472b803323c6019c10385d50b6a17e475b8eef0d7e182a8f2c73d1c1e01c40d58059239a02bc396883b0eea1d2c05986c506f607a41408291151647940b6512fa52601840e2873d0d8a44bc7358ebf1c164afc73f837b25ce4ba625692daa5cf4afc73f81e90e7a382c03881ab00b21b14057872d10761dd414392dd8c324b6e89b8ed4a57f1cf470580710356030405f80b900b21b14147802b03c611cc76a84ad25c944be9498061038a1b2c36286c30d8e4b6c1f492dd25d24b9c8978e171cc6399c72e86dd25d94a1e1e68c34a25f4a1c36386cb038a0fa405f80b90d8a1b0c0f181e5225e0a3c95f86dd1c3239ec976c3cd0a8230d2943c4af0356016403880af0e5e20a43b6872b10721df436386cb038a0fa4118833725de1b7497692871c4a150496252ef817e02e473c8e8b05160a4417452ed8dba4a1c1e692ed25894a1e03884af0d8a1b0c61a928725db150474752e98d8e1b2c03081c507d212bc39e81ab0d8637ec7018df71bfe1b741e6890d250d4b7603081c525b612bc39e81ab00e64b746fd8e031bee37fc1e69286a5b712bc949873d0d8a4b6c0bd8dfb25d244dc92f52e98e7a06ac06080bf0172016414792b50056078c6bc806f25cb4b948f152db895e4a4c03081c5035602fc05c805900e202bc39787311052206c3b687fd25ba4b9c96d8e171c46389470c86dd0a820a3c2c6802725aa145419b814aa5b712bc94981ab00b201c405792dd25ce1cc440d87fd0e5620e438f8061038a02fc05c92ed0dba4ba42a08e7b05164ad414892db1b254bb603880bf017239e414592b505224b6c6c852e98356030405985890b1e164497492eb89b239f2974c73d017e1b2c36486c50d864ad40d281d514314b9e06080bf01721b14227847300560a3c90752dd895e4a4c0d5805900e202bc396883b0f921dd403081c50d8a44dc03884af17fa398c8978ebb0a824b3e30c92dc97fb1b0c36e837b0c1e2ff2718c6c51c62388a964c61917c14a4e03081c50e7a02fc36280d101a6032406a8df71c4638b47198e1d1af638a495a91f51c3238c6712837b0c3215045f0406180c21cf40d580bf017201646e58dd71bde01c49498e31259e3764147802b15fe37d416492e723c6034c06492c91bb94b9e06092e58baa10e28f1d1e304654b3e03080c1017e1b0c96780611bae0b046f78e3125261cf46e58071035601643838de70a8218646e780d1015e1cb441d87750f924b76141862708c14a4e05f80b903c607a41478dd880c34b740305277a52602ba030c06124ed4b8e05f8648a59b186473c52878592016406980af250e1caa57fc0c1017e4952030c1531c5a1cf46fb8061018202fc3618e2107ba2bfc96652c7851e386257fc62905cd208e41e88230cb501869638153018202fc36183c1066e018416492cc80c3016407987071c4a150425580710356030402f92d50ee21ffc399870b0e7e1d44057813f02d61c0c030851503022bfc0f2843707de005a96ec39725b94b1636286c3258a0e641d08be6a5c31b143618b4d186a0e9c5d352df8e361e02897c0bf0172078c0f4912ea5bb04d439e81c6a5b700c40c28082a5b33a149538e56a5af01cc03a920ea5970b0c15c8e8aa43735ec9378da49b43030405f86c3095a368477548bb8c323b5239ed21b11761cf4963c1531c2d4a3e1658e849cab0f34175473d8e7a486c3628153226e389239ed2ab243605740bd873d0c32395239ed21b018202fc3618da10e79486e45d815d02f647846eb92ab1bb21c1c6f386191bea030405f8de38d8636862f7864c9177070c8f081ab017e01646d092c71b9e378c6f780d1058e38c445d92cb015e1cbc414876d017e02e48e082312436376245dd1e103864b1c6f182c71b9e03446d086730cce08ac1b0815d02f6016436586c707d237741e688bb251d4b5605f80b9238208c490d8e18a58f4b1c969c1531c594b4625791cca58f4b1c6d091e1038619cc333822b06c21b0c0a992d11739206640c8234a5a3030405f86c30dba4b363248e32a58f070c93b52c58d8a1b0c5c1839f16714a4e398881b0f553686963815d02f6070c8f080590d961b0c3638dcf1bc603441638da107d24b141e6928f11aa0e9c486528fa3c2373c0e18de3079a37bc71881ab017e1b0c8eb82910612376413e928f176536868f08def1c62070c6f182c71b9e03440ae817b0356030405f80b900b21b1436192cb015e1cac41c871f259a35dc01892931b4203dc0be8181010a020c23a829108e20c246f38dd90c324b3e3248df4a59b47846e7926f02aa3682965c07300de3764964d2b51aed38c636284ab1c61)))) (q (q (ReplayFast.packedGroup 6 0xb14769854102ce39ec5958bfc82cf0b1415b8b2b0a823b7496881b900e2016416b82cd1d763a3c36e80d3015e1cc440d87ab02ce481c1d6416796564b4403881b9058a0adc02c8541059a3a3c06980af0e5a20ec38080bb05aa399c76e82d71d761b74061863b02ce46ec2ea91131d8e00d421e84390a2a0fbc00b822d0a4a1bfc97e51bb815e1ccc3ff881d0c790b1659585411dba46ec73d82c525a206e4038805924b202bc0688e24a4b32cac2a08edd237639ec16280610d864c2a903c3cd1c4946ee59585411dba4b440dc80712376481c98851bb81a6032474792b51b2518ee5958541237618ec73d92591da749ac75d463ba5a201c40dc8ed301aa016415b80af0e661ffc40e8edd05ae0b3475d8e8f0dba18ec3108a4aa377150476980d516563b7496881b900e2018402c86c3261e4c4473d82c5015e1cb4397883b10521dd43b692f326063aec1e4835323754c0e76e837b0dba3b4c36486c30d8e1674712859117dd4bce16280610d86399c9798ebb07920cdc98152f39cce07a4162807106f64bcc140531180b201ec16a828f1cce00ac0f182c925c94c3e2a08ed301aa2cac76e92d1037201c403080590d86481c73d82c5015e4c2e39788290eda496497d83c9066e4c0c73383471d4d4c0e02c91c0a4b315045fecbfd1db9481e05e8b2b0a823b7496881b900e2018402c86c305aa0a3c733802703c60b24057872f10521db41188337028e0f2497e83391d752cae36291372606481c03880590d863b5492c84b526160adc16982dd05be0b6474a8e6b1d7e39fc06981e9036e4c3c22c8b2aa61f12d4986c05925ff1b0c97f530ba5de49669818ed500e201643618edf01aa129492c80c3056e0b7416f82d91cd63afc73f81e9036e4bfa983c3dd1d5d0a1602c82d5051e39ac0f682c7050a3942981d2590a8206e490380710d8a44dc16c82dd05a60adc06180591cf63a3c73380d303d21b0c32185d523c6160c60044c78fa6131a97fcabd23c54bce3108286a5a7364c15892bf852a4afa925c6cb00f60a2c14780c503da4bca903d24b240e4b4a977c4b524a9481e90392ef05be4bea977d3030a82492c8ddd1bb25f9492e0b292ff25de3afc16f924b1d5d483676f8071094a4c1c73f82c124194c1e76f84a500e201ec14591b105e63a52977c0710d860dec73f807b05aa0b64977828f1cd63b540f182c7260e4c269308edea60f016436180d5094a493c8f152ffa40e4bec16f92fea60b12e432452ff8a824bfc981c4b924a94bfe75d82df25fd4c0616f8648a5ff492c75352078a82059403886c306f6489403d82d505b20a3c0f192ef24c2481a979c0e105694bbe03d82d9051e00ac36284b908e5481e02c86c31da6399c25d80d5094e0b1c3268e318baa478a6f1c4b51b431b0c39ec2d90c910a16057803325e5018636180bf01821cf414280c901aa01846bc8e0923ea19249774061850a034c06880611c3a36848fd8e209b430a1406880c91af6035471491f500c24aac70c8aff1c6638c4716428580c2030405f86c5050a44dc6f192ee852f37d414b8ec495171b743068cfc852f03cc1bd816e850b0184955828515fe02fc06092dd07860b1414b91fb1ced0a1657f8061052e3684142873d2556481c0d58059015e2a2c8fd81c51bc12a2e398881b0ffa1cb441d87c90eea1d2c90381ab018202cc3628a8b02da05ac00992ff06f63b1489b928f1d754bfe398881b0ffa1cb441d87c91cf2483c70c8e7f1d0a117436e84750b12163c2c884d31cf92a2e0d580b301721b140c092ff15164c0471191370306061475d8db91b221864025846108ea026a980c6c50d860dec5f38be1226e22ee36e88ba951738cc7628a8b06f60a440b7801105014bfe73c8e191cfe3a1436e81d50b111cd639a80ae88bf0dec30c911b08bd4bf66f785411bcd4be6775854123d14b7696e82c3058a378c76252dda55639e46f19208a39f482497c4285850a473c969d2d31bdd473e14286c50a8244dc71281531bcd0a160308da12556489439e92070356016436281c525f60dec16180af050a1cb441d874b0eea2bfc0b4801105020a1c14891cf25ba3baa8e7c73d00c24aac90381ab00b202bc398881b0f560a5c05980bf0a8247a436e83ad07960bea6d0c0c1017e1b1492a92d11b424b6a142c18100c24aac91281c525f60b0c1bd873d240e06ac02c86c5015e1cb4398883b10361dd43d58aff25fa3bac71691370306061476a8dc31b3218648e7829105094bf697d82c306f61b142a091e90dba0eb40e991371c614bee3628ebf226e150475d5225a44a483a97cce79058a3b126f0ce2102a6378297bc6dd075d4bd605792f38e5620e438c8066a5e3144429d52ef80c24aac39e92ed82f6497c707528f8c32118a93cc1851cfe286636286c30dba150450c52718a821632904c2c3251d0a5e14b92711d1607149048e1ca4e30a5c06080bf0d8649c490c86491d3949c603092ab052e39d4161873d1bfe0dec90381ab018202fc02c86c5015e1cb441d874b0eea1f2489b8e8f2236378c74e861908bf0a14313845ea2370b0c1bd8013002a05bc22d8286852f030405f86c30c9249c471980590e7a018493880a925564a4c71182970c1e386214bd20702f638640d586c506f6446c36e92db095a02bc396883b0eea0a5c14252718d8e1b2c03080c10d86) (q (ReplayFast.packedGroup 6 0x473c93a873110361ff400492ab02c21b14361912f0dba2f9c2c4837b0b2238628e7ced124b2002248dc47b12353b4600482cf00c21b0c7688de1879247ec1a98de09da3117c00492ab0976473c0b0807100b21b14057872d10761f2476892759cf20eb489b8ebb0c3211e42304ed180124aac25d91cf00e2016405781610d8a3b446728e7f19fb0dec5f14ce5a5561b1436186dd17ce33f41bd860d241d117e0db81b91d7d0026030800908be128c98592b305a20f0c96884ad1dbe18ec76a445f80120584672845f25660f0c16880610d860f141ee86c51d5644dc0738ea7018a01ec4a386191ced117e672800902c21b2436286c7097a167422f8e171cd61644673445f88a20b44361839708be19241d64ce599ca002416880610d860f141ee84b31d553396228800909760f0c16880610d860f141ee8e6108bf3b1c25e80610d860b441e483370d921b1c2ce8ce508bd3b1e03086c305a20f141ee8e2099cb01c402c82c902c21b14361859119d633943158819903202ba228c1b908a1081616091c080131b14102800909464acc89b92748013081475f8009040a3af40738e6302c201c403080590d8a06e476392b31dde0eb4057872d10761dd43e491371d7647a406282cd1cf207a496751e98d8a01ec96689469d8f002410288bb89663af2102c2050d8a22ec96892e91dd522ee25192b2840b00240b080610d8a1b0c10292b3117639ac7348e710dba039c5f38953018a0dec95b48bb836e01c402c8009040a4acc77780af0e62206c3fe81610d8a1b0c89b8ec723d20dec5f088bb17cd47a63629137036e01c40308a8b23d2483c166931095173b7c73f80e7151547a60db816100c21b1436186dd12a616242c791e9018a0b3497551e982ba1b2c36480e701be4b6471481a52237061450c4ec7836e01c402c80af0e5a20ec3e487750e9605843628ee51d8e47a4073837b03d2446c22e88e102da0a0423a808103020a4404f8d9e840b06dc004816100e2016436286c3017a030c25d8eef015e1cac41c871f0ec612cc76f8ee50dba2f9c1bd8e7d25b24a9c147828b0062393c00e802703c60a441028083062e04440c081291b7d4b9630a8be0a49f1b0c92751bb90761f22545c07b059a0312238c07d08e100260b0807100b21b14004930b23763afc73181b9226e3aec9598eef075a02bc396883b0f924b94545530b8d8a129c25292daa37706dc004816100e201649598eef015e1cc440d87fd237639ac73886dd0b12164470b51bb8d8a44dc03881b700b202bc396883b0f92058436191bb26164c541bd8be7262e06dc03881610e5a20ec3a5837b02de03ac0308297263714940a453158e62206c3fe872d10761f240db816100e24c54763530b80e206dc02c92e587de005497251bb8d8a44dc396883b0f92058403886c323764c2c1bd8be7225e4c5e9479318a6171b1489b872d10761f240b080710d863b1c98b930a850b0164057872b10721c64033800723c500260b0807100b21b1405e80c309460a1475f81b9226e12ec75d8eef075a02bc395872d107220ec38f87750f922a2c004801526364b3c73c531b96560a2c6c8829108f6021a545d28f08ba39e423d8b2b1b210a16251816100e2016436286c3036e12ec77780af0e5a1cc441d881b0f921ff489b82851da22a2c98a837b251e2f9c98cc6dd1da94c5625e86c90d8a1b0c98586dd0b12130422e8c91241e2cac24e530b9daa39fc22e8b2b08f63662545c05902c212ec2518071036e3bbc0578ed100c21cb441d874b0e62206c3fe86c5226e2a2c39788290eda0fbc009801502de0dec985851508761754119530b836e128c06180bd02ce4c546f78e7f051e14949854ed18e5a20ec3ba874b036e01c48f48ec722363b42545c6c50d8639ac7338a8b1ce10a1636291370e5a20ec3e481610d8646ec7688285262f1b746384285836e128c06180bd02c201c41424ed18e5a20ec3e4874b036e128c05b80bd02c201c48f48ec708ba0dec23a847708f605b47688d9f0302013c04d4285850a3b549478e7ea62b1b742c651bb8e5620e438c91baa6271b74680512f897a1b1c364859d02c21b147758e331d8e1644897530f9b222cac73c530b804e0522983c6c3260106b60ae86c3035a482c711835307914c0e362847380fa11ca979c2cf01894b666cb8b2b1cf94ad67428b2b1b3d4ace36192b29d8b1b0c7625259859e4952903c6431c6301647184167836e01c40b351bb80b200240334ed38a2a1bfa763c72f10521db4742807b05aa39c41cb8eef00c2016496c82cd03ca0a3c1188027066e0ce40a38df49d8b0b743244bfd857a0b1c72e416781e60ce437f41618d8a44dc0b3816101a238b2595c2cd256905860b38ed502c23afc595816705ce117e03086c305a24c1c1e24451835a38b20b0cb2b02ce3bac256807100b206dc16580af0e5a20ec3a587750f920584955845f1cfd058659581671dd612b403881b700b20b2c057872d10761dd473581611cfe18641bd81e9050d05860b38b2b1dd612b403881b700b20b2c05781611d2a01ec1658a4b05220a340f6829f1ca1058603d872d10761c0439588390e3e059c0388059059a4ad4145828f1b320a440f18031058a020c2288161002d1eae19b83c88c7701f425880e701890eb61e18ec482cf1b1489b8166858b00c404341678a82) (ReplayFast.packedGroup 6 0x2a2a3a5c1610012034c06480d5013e12cc31dce931d7a3b9496c92b71dbd027e04f84b5256600242e5c0d3242d027e00480d50192034c06380611d26365c1698077002712ec06240098012027c173809f0026128c983409f8026058436286c3013e172c968863b06f62f845f386311dd51cb61e68ba68c77004c2e592d11d7d172e00985cb05ba1b0c25186488b97004c2e58e571d7d172e31d86c502c2027c1bd85cb00c239ac3968b39067237bc292814c8e5b0dec0b086c50ce6199c1ac8369174e0f34716463b813e0dec0b086c50d862f9c009858517aa002436586c70c760fa414b463b8ce6199c29283608b9700240098adb09563a5214bd2c525c1027e009809f25a23bac256816685030f3497041678d8a4b6a077d2191d39027e0098015241e12ac73f401589463682009c00900260b9c361801305be2af400a926119fa39a200ac63b002a0ae403086c300260b7c1e48337157a01c402c91c10ee21ffc39980af03724c2200ac63b157a004c16f926500c21b0c1e48337078a0f2c02c8e7d00f60b548ef828f1cd20a440f182bb23ed004e31d8abd0012058403880590d8a117c0b392ab252602bc396883b0e961dd43e480ef05020a5c75e83ad226e3aec8f48619251e1184009801508ea05ac141818105220a546c880e1013d0a5e1bd86c517c50a0607781672556058436286c31d0a39e498991ce81df2af422f807100b218ec004816725564a4c057872d10761dd43a585cb01de0a5c75e40ef85ba2af40b080710d8a0dec470816f02da0044077818105020a4414a829325de36fc6cb8e4f1d8a014405b80988b974aac73e8297896a3b120b3cabd08be18ec0b0807100b21b146c18eef015e1cac396872f107220ec414877d0e961f243b68167052e3af473183ad226e3aec74c928f0baa0fc48898eb8852f058477786c506f62f8438382970f0a39c214bc45f00e205841bd816f01d61b143618be700c201648e08e99066e48140a3829682cf2af422f807100b2360c77780af0e62206c3fe872d10761f24004816100c21b140b38ebd1176398c73c913724963aec05a85cb22263ae41f8845d08ea10f426985150b1e161c75f45cb815e1cb441d87c90baa172c8f14167957a117c03880591b063bbc057873110361ff4004816100c2059c7388e591cd212cc735924b0dba44bc2c4416788be01c402c8d831dde02bc39588390efa18ec0b086c50d8647ec6f08ed1018617540b38d01240b1b14315920717c1059e0b3843ca3f7360c31d800902c21b2c36286c30d8e3a148e786dd07d24a1c70c4ed180f602bc39588390efa20648f1833703c64b14146829105c9378603d8de10c7538de0f1828d0522292a6f0c28f1da20a2a6c1c45f001201c436184bb1c6e4b2c8fd8d831bc2398a6c1c07100b202bc396883b0eea1d2c25d863b02c21b141bd88e102de05b4008818105020a4414a8293261a360a8fdcabd08be01c40048e37259612ec3618de11cd138de25d8e371b4239e271bd1fb08be12ec31d82bd1b42483c72c807100b202bc396883b0f9212ec0b086c30c92190c05a8e310b97135400a85ca9b07360c91d8e36a3f718ec55e8e691cfa3af4163807b05b20a3c14581b71da3078c14891fa8c77002431d82e70c762af400492651d2518ee55e80091d2601c402c8e8b036e3b4474e82cb015e1cc440d87fd09663a2c74e81b702c2018474a863b0dba39d42c4924b225f163c887c0b5221d3b4655e80091d2612d40b086c515b6368473a92ad25c92af69858abc99cb0dec19c8b3895b71b149024abd80122af41738abd02c2339422f8abd1dde3b440b0807100b249441d68e63225e251c03d85d51496478c1488adaa4a32af4777807100b202bc39588390efa3b440b086c50d8634045f19207873e0baa0b3c5150a4a059c6fa4ce5a5563394897c6c5075a39e489b895299cb4aac55e816102ba1b148e78ce5225d47ee0388059015e1cbc414876d02c2475c1188337258944be95d8be29da3002455e81610d8a1b0c7458e9d26263a52714c6dd0c792af692d8abd19fb12ec7624abd88be38a425d80710d862af47318da10576378473c4abd9c520af40b086c519fa1b0c25d86430c920b6455e85e3088e3a0a714c00900e21b0c74581b7097636847628e751cba2ff46f0c1e9240d2af603886c31cb22af414249539d76186467c49478d8a1b0c6808cf90c5633da31dce8b256e3a720d6d25105823972004c16100c21b14361800925560b3c0d684a326164954968863b075a3b7c07380c512a618c44a3463ba5a247ea0d6c1ad00120b3c955816102ba018436586c90d8a1b0c6f083c906a63b4492a83c323b638a4073863b018a01dc4a381a50c32219c71281851b253b462598e299c52054c6f54de1835a002416792ab02c20184768925524ea49646f0912ea4eb3af41d680e70c7649d40624de18d8a0dec95b88e11bc144be36286c31d0a39e473e86dd01ce254c0624ed189763b4489788bb2593473c95bc6c50d860dec36e8be6a25f12ec2598ee49da312cc73e4de1818a039c77241ad80120b3c0308de1036e06b26f0ced10012018436182cf1bc13b467688009225e3b1492c8ebea4eb47a475d5259a55647ee0b091cf8d8a39fc775913706f64b2476a512f80e201647688009059e4b74057872d10761f2495581610d8a))) (q (ReplayFast.packedGroup 6 0x28c05980bf0172236491188e9003a010c14788ba91d302cc03548bb8d8a23a41bd891b239e4adc4e288bb1c65246e2a092f91c5a366430c8185139523a67428d8724f2386246cc0090d961b246b791171ace350495b8d4b1656069445fd11b1a651e1657f80a28b9736647168edf030a11ec4e041678d8e1b242ce80090d8a445c6b38d631a8216445ee40ab80121f22051c0ab0012028a055c91b001202ac6ab83ad117e4bec4a340ab80e2246c055807b059a0a2c1488b2b254e09e433986670d8606dc55e87850b960d8445f826911b23b647338edd02ce175c36e8d2691b31b2424e88d915b62a2c474894695171b0c5458b950c562e7256dce7106722b6a45fc66f0cce22fa56dc6c51dca4ad497c847b16c11e1600487851abd2af607384b30189172e055807b059a172c1474785801235bc2568d4900ba1e12545c6c516fa2e3c2298b64923702ac25d82cd24a92366364849d0d8a1b0c97e8deb1aee11ec5df8c91074e2d822e5c0270ce6199c2e54785801235246b18d451a660b1c01c847b019e18ee958808681570024055863b25da1e143e486730cce0d84361837b11b2399c6f38edd06724c645a348d986f619cc33383610d8a236448d8be1157a186419c8e7092372364474c54125fa0ce473548d986f61b1459c8b410a82232e30c8eea8f931f246ab48c5934e0e844df47858c764bb4339866701560d8473c8e591bb23a1419c8784917f09a42f947858d8a1b0c73f92250dba2e0a31dc63b1b5a381a31dc0ab0c7612ec0b082d30ce6199c1b086c90d8a1e1407180c500ee127445f8ebb25f63af448d8d90917f1b141bd88b911c223a446c92fd08a60ce473347c984ca3a823c2c6730cce0d8400486c51a9234ec6ab911719c918ee0b082d30ce6199c1b080090d921b146a58e791cf639646ec80e3067212ec06280771196231424e8453117d02ae05587c925da1e14292863a917706146cf45cb8b96051a3c2c0090d8a355c6af8d6f06f6186488b8be08c7719cc333814d0b9709941ac41ad8012350406c8d62815700246a582651ced028e69e82651c01027e2a08eae80c34a0432240099176027c2e5863b0012027c173809f0d860b7c9824009917618ec0d680a30156027c004806100b21b0c6fd8dff0f0a01ec8ef82d7051e0a441e283c903c6474a3c2c09f0d8633f416f9256835b1c1c45d809f035a172e03086c305b60f241a380091c0106b604f86730cce06b43c291e10b96254e95092c307ba0d723c2c0d1001237da0d6c09f00c21b1433986670d861e1415b83c50792254c03c91e102fe0d7401383dd051e06b48ed4953813e018436182b7078a00246fd82bb251237fa3c2c7851177018493347858c7600246ff8e071bf61e142558e0a8f0b00247038075013e018402c86c3015e46c43978cfd1bfa20a416f876d23fa0f2231dc09f0012018433986670d860b441e283c907ba363c1ae409f801249cc362913712a6027c9558cfd0d8a01e4030817f01ee47843c28953013e4aac67e86c500f201840bf80f723c200240bd92ab0c75027e004809f1176254c7778adb0d8a01e4030817f01ee47843c289531dde22ec56d8be7151612ac2568eea95170c24362807900c205fc07b85cb23c2360c03a8a8a9b0737740a88db297cf1b1403c806102fe03dc8f08de11b2d2b6e0048e0f19fa37fc7038dfb00ea12b404f80d300f6002402c80af0e5e20a43b68adb1b960ce471b823095b7002456d80f51b4605546fb4adb80c24c6a31dcabd0c7618646c14abd97ce37d2545c29125cd254e25d8ec5151612ec6d0807923c20184362817f01ee254c45d84bb1b4201e48f080610b961b140bf80f724aa0b645fe8abd1b862b6c3c24dc38d86190a56dc1e900e638c42558ada9b43002470380091b4236b66fe861502f52a2e004809e92a7375c0a88dac9177002403086c51176380c8ff807912a522ee36291370f922a2c0308dc311760b34362807900c205fc07b91e11b921e146f0c6c500f201840bf80f723c200240bd861915793726362807900c205fc07b91e11b2d370e0308cfd00f60b341458dbd85ea031245dc6cb0d921b1445d4cfd80124bb2545c0091516030c05e87c900c21b146de84b31c112a2e06180bd0f92002403086c5013e370c955920919fa47840bf802701ee2a2c2ea92ab2412002404f80d5094605ec02c85e71b9201cc05787330ffe20746cb86191c52059a6e4c6c31d0a39fc74186dd088e32126e1c009013e1f2477780c3017a01843628cfd1b7b47840bf802701ee0a3c89b800902f62af46cb86190f09365e6fa8d8382a2372267ec0d50946030c05e800902f601643628e0f226e497c70392a716560a2c03a8df91af20a44057803308f648b404347858f0a379a5f3c6191bb1131e057872b1072131a56dcdef02a2370a55ec63b1bb12a2e3398667048609341ad495382fe03dc70248bb80f246e40bf80f70e9603123e4c6c305a6495a3c2c1511b791d2e06f81a88c7705446d74161896a4aca04fc1bb037e37bc8f08e0a8013002406880d31c3a027c00480d11d8d027e3a581610012034c06480d5013e18ec36287851b220eb48fa89528f0b1d2c13c8161013e4b24362913702c21d2c1bd809f17c2185476e474b8012034c90b800901924c3c00480c901aa027c95a806102c21b14361874b2626) (q (ReplayFast.packedGroup 6 0x4af49058075002a08ce9538b2b23be0a4413280091a7a350488b8d451a6603cc01c81850196020c0b5871f035b20e43a4401580260b4436183dd078a02e495e920b04ca00246a48d4b0582186400a8d6e82ff004c95e800904ca34ea040d1c104fa44c2009c01301021f240bf80b30eda004a0bfc72f00f21b2c36486c5237205fc07b80afa45606a2040c013035a02040048d5f04a6399c12f8e4b03ca3aec5fe91e11bce016c19c82310ed220e43be86730cce0d84747815d02f61b2c36383e91c4a035c1e68b3305ca09f414883091cf50206140825304d6097c8f0872b00ea0574361808123fe398c7118e8b1d86391c0d782bb01ae079405791b5017e030475f8e5723c617542eb864d075902be0f282bb00ea05740bd802901d603dc6dc803d015e478c1198457138102be03a85d50bae0eb425d910d11763af2040c6c70d960fa48f0872b0ce6199c1b0807502ba05ec5fe829708b2116c22982d50376246c05f80811c3a385c7098339239a4b543b887ff0e661c2c05780cd243603b446c408183762ff48f0872b010249bc485408188be02044e583cd1afe475a4e5cd8b1c7e39d414c80390c75246e8f0872b17fa0b5403c86c502fe03ac07b891b1c2e384c6d2833903ca00f411889c1802e4a443b8491b8d8a01e40bf80f703762ff48f0872b1217242c06b83cd23ae0a44184814f1b520a4c6d7490b829e36ca16ad1e11b9e37746e981b101ae0f348eb829105260c246ec428180ea05740bd91e100f2002436586730cce1b1c6ab8d4f1a760af402d81bb07d21c0c6a0890b079a0c2416a829106c2475c22c8280921747840048d3b1a82242c0a78d36921700246a58d4f0d9649bc69982b1052a185455141ad801206b4126824f1aa5232e4658e7e91b300f400b47c98012354a0d6c0090f92004c8f086730cce0d840d64785a4263ada0d6c1ad01c61db6035872f808a01e436586c90d8a4a32030c6c300c11cae02d805d1bad06b60ae817b23c201e400486c50d8635246af8d411a760174163807503620ce400a8d6f095a18646a58309254e2cac1488d451a66032c01c863b08a62e0c36e8d66802b01d402e800905a605846b181ad094a02bc39788290eda005411b81e303d20a3c6a5401585a6493a009c0090026005469e82531c01005600980090e56004c95586cb0f0a236400a825304920ab4753837b0d8a3a24757854114ba0a4c721401591b20dec3c28013255600244748015048e354a00ac0091a9e1b2c3628d45055a0052474c009222d236600992ab0012352c1298e768f0b004c1278009049a354a395cd5704a63a8222fc0d70196362a051c07b2201004e05180131c0637ec5fe8dff1bee035c70380750362017470591e5015e1cac41c877d1ca9004e05180131d76117c3c248bb83ca036c25282bb00ba4bfa22fce6300e2117c75f84ab0a823a840048d570cbe19bc12f88bb117e3ae42e88de31c8e3a2c0048d570d961b1473c82ad05262a0c2de9230917f012488548bb9d1600246ab825f1c8e079415d805d0d863af406d91e30baa22ec16c864491773a2c06d8e471cf20a4c52547858012355c75f85410f0a09ac7504785875a19bc33385f3128d03be16c864c802b0a4c52e40138d8e1b2c05183e9002600547478e25079a3b540048d5f1dba1b2c36486c50d861b7461a8bb302c6279491080aba456069200ac0a3002603bc36386cb01460fa40098015246e002436286c31ade350488b8d67079a1b7461a40158d8e1b2c1f486c90d86069405583cd002a22ec02e890b0dba39aa055c6cb0d9206943c286c707d219cc3338e331c5a150450c80ab052e491c1b0804501ea0d940944015879a22ec25680151b32061430689de91771b147758d9f0a8206144ec4785801235bc6a088bf1acd03be36386cb07d2397470e80ef1d3a017400a8e948e630174119408180f61b2c8f3828a802b2ff40db80710d8a1b0c2a086dd186a07740ed8589015e4a2c3fe401381020b6403d828b0522028c5fe81b700e2004c7338e8f1c4a01741e680d7002a475a009c0a301020b6436192430d9601ec16c828b051e07b415a8291002a1b1c36583e917fa06dc03887310f0a03740094785801235246a0870300ba0f348eb473180121b2436286c30d8e353c70e8e9501ba150406284b50b3a3a4c2c88c2b17ba0e7c67545cb81824b8a040c0a3010200246af86cb0d8e0fa471285cb01ba010c004806b1abd172e73d8e8f0d964b4a040c5cb01011cb639880ae8b971b1c36580a307d2172c396804322151cb636586c905620694396837b0f0a22ec2a08e2d257e366245dc6c5174e29741e682951af51e163628e1d1b163a540c2854113891cb63628e751b0e386473f8185079a15044ec45cb80121b146a58d4f1a82445c1bd872c81571b2c33986670d8e0d641f28296810302ac91b808082cf037491340818d8e1b2c05183e90d9212740d286cb05621b2436286c70b3a059c1bd85cb0a8227145df8bdd174e297404081d91af5059e36386c90b3a39d46c38e191cfe39f423d83cd0b22303a055c0091a960dec0b340a3814602e405f80b3018206ac0558e031c0e37ec03a805d058e1e149768e0f254e2cac14584ad1bf235e41488039117618ec0658df6917711d423d84d51c111e1606092b2815702ac3c280091abe099475347858f0a) (ReplayFast.packedGroup 6 0x1b626e7c30b0661372e20d85d09b931e848aa827a9b871f7c3d04db98fba15e440285929b6716b401645498ae615226d7c07100ea355c6d6c4e11b5345f43f84da583ba165a6d1cd990639368609185129b3f16b42d5802c9b33194c35a4d9789d215426c8c66b0aa1363e33f86d89b17280c1e94d83824a0cca6bfc2df0c8d35ee3ad8d79823206426bbc39707a535be90187549ad70c041c24d6783da0a226b1c07100de357e0ec818e9ab720bc35a4d5789c2152a5cbc2d7172d1bb635286ec9aa701d425687c69a9f1b5c24c4d4b87ee10da6a4c37b075d3516238847307f2447239bc7370e3d350622280669a7b159c0d44d3b8086026a69bc2d31a6712d43234cfd89de1542675c1c101fa05da672c0b7016a1922648c10302ed30be0e0814697fb17242134be789de156c2a84bc182ee2aa4082855090330a4c0f38818869b14940a5834d221117b62f485ed0cf52e0e2d9867a96fb15ac36c4b65817e191a5b0c2d105f50d361a2834d1657100c200867a95ff01cc16191d095b70e4419645a38b461cc2551c12f0ad60692545c52502952a0e33486c094e30c2c1964a5d894e1f1a50cc3f70a4a44224e5c1c50189270635289858de21ba24a9c3dd077d20a616081e900e6017490f91ed1051251e2b486d88eef079c1418777040d246e095813301f20cb2485c055084923660a48029086d232e180837e9177120c04244d38966134a1efc3df0db1222e1fb8424908300ac213483d8576175c899873090770b7c3254839804e08a2418c11b041600b240ec81d077d20a61188337077d209e0f88228904b12ec88848218d0619f41bb481f87820efc352881d85be1b9240dc1c51129206615c924105051ef63de865a902b0fdc21441a180e60a4c0f381a090271ee41e943fb87fa0fec33d481183721f1a405c6f110131a9437248018f261e1a3bbc7670eed1ffe3e7859286bf0aec0668039053a1ffa1abc3570cda0d7a0bfc1bf02fd020602e808083430ae40d047ff80de484231dc06f0c751ff602e91e28feb017440c47eb87fe449a3f4c07325491f8615e8e54858b01bc162406780b2019a0b4c07102d108c602e8230810f01bc043428380e60a0a0b5c07102d505be038816e810701bc041416d80e205b211bc05d046d08d602e8234827f016c09f445d80ea1172230c07508c10216037808488c701d423147d9906220923e8c8310fd11f0e41887c28f2f20c43cb474390621d0a3abc83d0ead005e41480168ecf20a43b347c790724b1a37ec8390df91eee41c87c68f731eec3dc47a78f761e9a3c8c7bb0f211d763dd875c8e8f1eec3a347cf901620223e2c80b0fe91ef640587ea8f5f202c3f0475b90161d6a3d6c81f10291e2640f88108eff207c3e84779903e1f12382c8410e090fd642083f48eeb1ebc40047738f5e1f623b8c7ff10391db63ff88128ed3206c3fe476190361d82380c83b0e011d9641d87648cb7209c32d47059042196a1fac7bd07e9005e38280168e031c0400b46fd8dfa005a102c05d04091d3e93592388e9301ec8a6473f80f644f2399c67d22891cbe028913a813b01dc04e45cd8cfe1732198c68306610cce341833288df01f4237428f80f60a3a144c07b05110a2e03d828a851b01ec14646ed8d861bb2375c6c30dd51b9e36186e68dcb1b0c37246e98d861ba22a9c6c50aa5155636285548aaf1b142ab45518d8a154204dc0770135026603b80988ba719fc2e945cf8cfe173a2e8c67f0ba1144e3408512865f1a0c19743358d060cd2196c68306591b0633e86c082f301e40bc417780f205da0bec07902f915663628558802b113c00a472b80124762385c3ff224515fe0048d6688bf00246b1445b8012357a22cc0091ab5115e0048d4e88a300246a543eb801235221f1c0091a890f0e0048d40875b002469d437d801234f21bcc0091ad506863b98282833f068436b819e85ab0e3c1564287850e06140c18f74850f3e5c0c38fd685030af406b83cd05c908ce3bf877482c301c40b0417f82ce1bfc09f85830e7e027c1d741678b0215fc93b83ae82c305bc14387790e9d027e3ff87ac80c30fac36883e2802b004c3398667002a47844a940158026005493f8e010026005493f82d10d860f243e480c10cde199c03082690c920a02030c01324fe027a00ac01305a219cc33386c3002a0d740e283c500c20bcc8ef406182fe004c00a816702c205ec168866f0cce096c13480610be60f0c1198541128d08ce7358e7f1b32394477482c10532175c91941678cce19cc1ae8167002607148fc41618d92004c16886c30cce19cc00a835d038a0f1436382331bee382c6fe92ed1af2058424e8e090b3a164423d8bc104fa0bcc538423380260b4436186670ce600541ae81c5078a08cc05e82d51c321864324898485ab1b2c36481a50d8a0b542a0886711c206146c3827d05e6222a16ac0bd0d8619244654233802605fc07186670ce600541ae81c505a203141198e190c3212ec4c242978f5e1f3a119c01302fe0b443338673002a0d740e283370cde08cc1348061050317cc4a383c284670b4422886c3078a150473588cb1b3201740b080cb241905fe3e48015802601d495e920b02fe08cc1328337002a05ec0bf801307ba0b841cb80090d8a350488b8d4b185e2f841be83d10f6620f43c4836506f22c3a00ac17f0026))))) (q (q (q (ReplayFast.packedGroup 6 0x11f6344868d0de224f44e0880b05be11f44b88bf911de2d0c31f83bd018a2fec30f91ff178925c62b287c4920b187c5b447c5978a187c5fd447d8d122414691893d13821a344058905172a0ef48ad83970ca6194431f8cf9193e28d40b183810f421e943ef87c50a9625c42b18565198611f465049719382202c16f8971018a1bc43288529198611f48ff8ca088fb11f427f4c9f9382202c16f863f12e2031437885670b3a133c90689219942189c54f4905a2b624f44e0880b05be0e5c37886890d1a194c31089051722233c5bf8a570c7e187c5b4856512420ee40e18b55193e26e404b83930349327e0b181d30f3a0e02490c5652409241649085630aca159c4828c8a9263187c64f4921927a202c3788921096a1672490c93d0a5227041de8653072e18848ad880b05be1bc43618651240e482400c802500ee22444a689310c3e248424f8409085219fc36c84ff07261f6c43a9203225d4826378893d1382202c16f915b077a188490292090b3a24f44e0880b05be14a46458905241b03140708e4aa413187c53b4c8b8c3e322a725c393034a34f407b91b2920b24f44e083970d121a3432986512416044c72585011b862412725d20903a6392a905c61f13ed482632887dd0a02187c08989f6a40f01f42389205818a47fe267859ca2b7156c378859d127a3e3c701880b17ce12e44e081c305be0ffc06284cf08dd2a0625c840708dd24f637886890d161a343428b75127a33648ad8ccd0dd21b941dd83bd0c7e031466e855b0d161abc3108a810c3a187c66a8c8d099e023c250841b0a6d456e344868b19b21a345ba91ff07760ef449e86f10d0a1b9431f915aa3ff1a144c2515b818a337430f8c8d099e337429e86211502023c6a29120920b27041cb890522b63ba45bf8b430ab6380c0ae8380a2b727041cb8c310ab6380c0ae8381175d24164e0880b05be0e5c8ff8c4b120a2d5431f83bd018a313c5d7837f070209f40ae816314d6456c4f051ff9382202c16f83971dd20ee45c888cf168618fc1bf8381018a2e5413e815d02c6295c4dc915b8726022c8ad51fda3fa044408b89fea3fb266c0898afca3f7151c3f6c7ed031d47e635186e4a3ef139c8f4c6ad0cf544ae37c912a9f1b19443298f8ca3cf159c2ce4ee98d4e0ed477451e589de37fc2a851e386ea473a8f0c1a50346012c04e51db8b3644728ecc30f023e0cca8ebc393012e0ac28e9c3a107a5474634e91cf8dee1b028e0d1c11dbd473603b807b04460aca8e0c07700f60bcc8dcc215055d46c610a83348b47168c03351ab80ee44828bec113232545761c4832ca29b0a747d0514580fa01e42b085549d8b02f4058807d00ee3b1289ec65b0f5e13fa89dc56d09392476313891ca25f058c1c04fc39fa23f0c0c28f6ea24f156c7c7488f905a465c13d4883911e220a891c1171dab49f418e488f8c3e223a487c8d31daa0dec487511b84320aba88bc2ff02220c72880c38d00ee01e48ad4a85950a09ea81fc3a721f5243e03b8079121e3b5281cc82d232e49327c7c07d00f21552469c07b11a63e3c0c281871f993e3e469807700f63dac0c18f8e9f8b02ec05c807d0d860f240094fc18bea173248ec62112393dfe2708500914301f403c855d1efd2186430811302222282430c851022e21827dfc69922cd3e5e3c787af23253e4e27081171f1b14047c3c31d1f031e443f14aa380ee008400c80791546067a7bfc4e90aad3bbe03b807b05653bae12c82b0921f243c19c8faf201a06247bf4ee98de61ba276cc38f1db1243e03b807920723efc0c48f8091a701dc03d80791f0640ec0c48fc0917b243c469839f1179243e1cc83a7121d3b9603e807909de156276fc9710c42224276ec2f3056125864b0861d12e13b6610a82b29dab01dc03c8e959d263a52763c68d1d8d3a4e7498fd3030e3e4a768d15d10893a5674a903e9d8f0cfc35a8715106d374e3418dd29d8b136424e4ec38ae6151a75fc07d00f23af627785569d771a34183831d10020cfa75cc0210172051a753c18903063e323ecc7d910893a761c58e0e9d331b5c1f64e959f8a06247c34e93830606147b84e8f8ae623820fdc64f0caa145a0fcc1f903f619ea37ec05d03ca1bf2745c46f08e63a262af8e029d0b01d425587c69d070b1c0df921e9cff1a3c3704e7d897610f2151c2a31acd39ee023806a9cf317f463f4e758bf617dc63d483f907e20aa738c47b08ee3dca735cd8b21e139a625d86e49ccf100c37285e90871206630c88189cc7150422e4727852a1c9a72ec051025d1c9e0418727253539662f782429caf1bd436c4e5180f60b5c0624e4f820646ca725c7b307a5391e37886e49c7f16bc71bc6ab0cf538ce17b838b011e0ac2119c2b905ca08cc94d4dff896e37fa718c30b07220cba716c529084938a606f809c9c4b45543da4e23874e46aa70ec56d012e06a270cc2d10791385e2ca8e138f9e211a707c2f307d9382e10a832c9c131bdc36c4e078ac61b62702c6872509380e2778552826703dc0bb412d8266006c0964dff87fe10e2216c0970569108e211801f085937f6070809c9bf7013c24883f9084937e633485cc9bef19dc2e84df58ae616522a6c5810a9937be27485129bd70e7c1c14de784460cca6f1c41b0a253786356835a9bbb15e42ca4dd98712087419a4dd785fe0e8419f4dd38712) (q (ReplayFast.packedGroup 6 0x154a578caa10c4e328a539c61f0c3a18845394a47948e189c57853ad82324d0a9d5c04d0135322630f861d19114d3617082aca6873e349a64c9587424d0a649cc931a0a188c64a4c938c3e18746494407880e16ca9d4c669228d4e9e258846ea7431a9c374518ba316140a8bfc57922fd2c7e9d08b1f0c462bc29d2c3ff096e11ba9d1c61d0c3e27c29d0c61f0c3a2bba9cfc62b1cfd4e7610c82aca7371d5c3d9539985fe49b29cbcd79272b35bc96c5393823236ba9c8c96f271f18744af538d8d861a9433d538b896213629c4c27b063a0bfc59e538785e64e160358270a64f0e2c9934b418d6e20b48cb827b063a0bfc5a05383a6721ad29c0c11d00594dfe99d90faa333466435b537d8bfa2ba29bdc5fd13d54de623984b109414b6e03e802d02524b6a9bbc1d513b94dd606083c689b7165426d86b0a66f074c9b34ae7a66e2b9a6d0c569083a36829b9c7a11ab71a1c6ad5371871638229b7c0f702514db6640861d18f54c8e9918d2aa6d70e6473553698dde4c1a9b3c3a11cd54d9615382a504d94d8e0138029051e030c239534f817e03049a7536183860f129afc15d1ad54d76014801f025d33b63158ceca6b7187468f53598d0e4a1272bc67d1cad4aa695486b4a50b045c94253578d260e843705355880e11ca8fcc6f123f14d4e37986e4a4af16943449256a6a309ec8cc9174a69f0a3c015847282f3070407e8178a69b1ad49a5c82d2693465c3ee92e6a68f1964280534583fa49b435b53438e2245a298bc609262d4d063019286a6270bcc9894c7f8c5631fa99fc62b1a154cf63158cc0a67718ac5935339a4a220b28b1c4f30cf513fe2708d5722c613fa99bc61d15c94cd61eb8a030d65306630e8c18986f187461b4803a2c2200a999c11325094cc632e86d8a35b137c8d647138e261412997c61d17e5382633e8e08a2d735ac8b5924ca65b1694315861aa6570e7c5fa532988224502993c2f305694ace08c81d92566464a409c8130fc54c9630285cca647187468e51ad8d1646b2990c0550941496e92d90f0a63f08942e8531d9fe63ff436e8ff8a63308642e853178432174a98ac2190b994c4e10c82b4a6233fdc7e885911ff14c3e0ec818ca61b4bec627530b8c3a3352984c0b501660a3c0138176a60f1a6c37452ff83b2315297ed2f714694bee30e8c42a5f30bd415a52f78c3a28a2977c61d1a0d4bb630e8a1aa5d7187465e52e9964e18ac59752e7a3161402972c82f0eb14b8e590861d1651392e2b38e4a800b0af40024e678a46399a711c6931c452ff602a8bfc9063086c4184aff836e2bfa970c4b91d15020e06b80829d0701747414d4985863522944c039251148260dc9208a3ef1a048fb4e798bee39e245dc0cf11751536271854c8fc3035c3f0445d894a117294dc037253549062b692408e4f03f43934e5985ba39626ecc3a122f130be07e8c2e858b0dbc6ec40c981920b1290ac0710d8a01d490a52df8d8a05f40148aa9018211cc0e18012800f1bcc00351cd871e473296ec47108de13a496dc3f90a254b6603880731ad54b568ab831ca5a718241ba8732800f0ed400352d18cf20d72967c39903b23f4a73ac0510261328664d8d170c46328264dc61f0c3a326a694c6950d161a446944c7d8d5a1aac21d4c7998fa39d463c4d3b81ba34ea966c045223d4b2e2748552a593033c254863aa58f19ec1fd92c58b6200b28dec687237a1b7a961c3f7221111761f8847708b91d262f1816883e707cc3a44413808211042de8412a41f0e3c90752bf838a0f1a322c1eb0485190e32180c30c89446615e80db22314af6024806aa57715b40d440838312020a391c7230ece081a95bc5690a254ad627084fea5671f744028596a54b4a9441a47178e2e1b7a950c26725414ab633f912a9f3f01bc03a8f9ea54b1f3c2cb45318c1214c2041c29d01054a8612c85cca51713ec29945998b324a2a94dc18901960212949d147252319d4289528f8a7614e4946c56909ce144a945c59b0db14a2614e8086a50f16a48a3528182a63d92387c70f099149fe0f28230a4fb07642cb527983d21ff291ac2c1246920fe41f9174a4ef0a745255275807218ea939c68d24cf47c48b45265802a116a92fd27d04f5496e416919722d149663ee85049f733ee40a98fd8a4af1ac4382882aa4ab16a42e652138d06484a928d1970641493e811815320cd354e1648d52a49719643298516a48f139c6f1c5691bc5490e34386dea483025c250517383ca45ca8cec39f233948ee8cb831a911f223c35b47338d361cca91cc6a106d6473a919c1170a0948c696f82e8a45b0e5c1b0522b829e3c22913d22702a605547da52279fa205448095225846e1c2409f4f0b9e16053c7804f2582a641aa786cf0d1e4a053c781484786e604ba3ffc6e30ffe211a911c3a122f248861e8921b8f72212270ec3931c3948668cb831ca42f054c0aa8fb8a4270e4488152118ac21b62907c2231bef37dc196520d822e464a8b9c2bb0ff91fa68b983d28ef7040c07c81a28e4f070498d4725a24a10e20b4c4bb0871001e35386e6800b0dec14a800702d200140088726800f1d44900877b0e4a1fa40038082a41315040b75207837e0b2c97b472785721c9a902c1b501e604fa8adc05b037a4912897c4070cf5327e0ca813292e3157c2338cfc927b0774477cd8b0d6d) (ReplayFast.packedGroup 6 0x6a40d2811b229953d61858e3ea457489c78e922b1df551862739460a4bb497422b54f388361282a78c29307a153be20c94ed89d6144a8b1c6a922c5453603c802ca1431b440d45081a142453484054dd80fa5372526c3a1073e2932a75c39f070153a61cc8ac0a85f19aca1754e7a90e1c2aa48c173292147a627791e8a52f1b6494b81a489af02cc26b54e583820522a71c055228d22ee01d88baa9c3070c8d954df834a06a403c8a8901ee4924029801329bb0fe4016446d88da16ac1fc85d0a9b70b5c1474a898056009c36291b315120304981d303002507ae28985290cd619e427690ef03d653661ae835929af07140a447118e220c6a29fc79f104614fc1c051078722441a6ebc6931bad53566018399173d534e1cf83d2a24b13dc2b0949b0aa611bc0b99124900329e44008dd6a99f05c42a95107a20e52fca6754b98d5652f433d54a9a95252e2a68c2cf0be5533e08d832ea99b0fdca5f54cb86ba5326080867aa98f02d405983c4a98b1ab48b154c38b9a19dc2d585ad0666530608d802ca97f0c34187802ca9770e4420c94baa97b0c44a5e45278a4e148433d464d816a02dc32654bd862600b287cc68721f11c5e3438716a9770494a5a502783ba52da792cf411e4a409aa5ccbb1074e2d5aa5bc4c10b2d30d6614856f186952d68ec8333061a00b2a59c125066952c635684f3062619eaa57c09722752cde1cf83a1166d52b618a867aa9572e8c1d38b48a9530e841cf8b44a94f32142608ca6a94b1e5c42254a38d42527a72bc5671cad528607c80fb0cf5527e1898358a93b15b424f549b8ac21542a4cc30105fe2ceaa4bd03922e9525607b81a4a927022c0d24e4b818a022c725549189ee154a66dc68919b5523e55683a71585523657984c115d1522e1c9809704320acaa44c4f508dd51c60109470a90f1aa42f9548596a604f461254838d0e1a2c67054818d0e1a345ce45f78bee2c9aa3fc0b501660f1aa3ec3f7087551ee13a8e7b04dd51e62fc8d248a331a4428c547797261ac26e9c6f91ba551d6a2f832ca8e70e841e85471803204bca0d44c9a3921322a37caa504022cb2a36c24b06b951ae1b883e6a8d3486c3705467899e133406252c58d5219ec916c5af258914663f290f509c6160428c86e3026a48b2a32c4150a25518e348813d1bb22e665cc8518a8c31aa49634d5b8f9a356c422545f8416086c016545d89e238fa68cc62118812a6654c86211a312a7e312861d153d1eee3dd871e9543189430e8aa0a8b7036c15f8a4aa78b1a349e2465b8d320bfc32d53afa75e3412a2cc72d0ed2161a95dc0932575515e03e80c4a67f4cfc688545585fe045c18e4e179c2e1b8aa29c051107147461ba91d0a7d34fa4310861d152d51462b985791999513e6ec916d14f1513620892b4a89745dc712ce25063951268cb8740a88f0074013812ea7e7042428252a389c615bc9f992a29f0f045c7c3544583460694025812ea8870bfc7c95441822e4f0287cd0f90d6950fe16c86f30dd550f6080814a89af030426b53efa7de439aa1dc4f10cf545060908227066536e66dc9140a8731b0434f8532a86f0e5c9b45435809e069a8a8c4e30ade4542a19c60923c54ec608b93b0a86310348a0542f89de5012a16c1171efd2d9e2d485ce94a307741eb4a47948e189c30f8a54948f2d9c3108a5094832904523542b803a00ac2125429809209c271bc67f0b5238da761c4e11d85509e661862114fd50962b6801f0126107c9bc542388e612725c9c6870d1a1a245c9542182920d5aa0fc5ad041a1742a0ec4b91931346e68d83e6a83701e403b81a6a6f34de424f541981c21362a0bc3f908dd50563438ed4a827091c36049219242187c3108a76a82333e43108a8695e334ac3108aa494eb29d4578540f8c42295aa06c6ab048216a430285f2a31b137432c918ca817500468654098b5a16a439254078b02490aa02c5f3280712ec21b5221a6ae0e84910518da31a144aa00c62115214ffe30386c0a3a3181c8e853fd8d5e28d49d68d2aa7f71a8c96353f98c121cca9fbc11106414fd62bc91a6a7e71fc43e89150a7e30fe423653ef8fa21fc264cc6ef19314fb668b85fd19014fa668b8625153d46668cc8320a76f20b48cb93b727d218949f5d11714a94fa688b8b88a7cf07540c64a698c4a29a29f2c3a10f99325608881d319294f8e35585b10cf54f7e2b493dea7c301ac13b53df8126107425053dd85fe3b5299ac1d926694b5617f811125aa06429edc5ad041a173299cc6b503fa4ce29ebc6a90cf52c769eb8b1ca7b3035c8b94b638c3e2d8a9ebc6ab258d4f560ec91d2a7a7157427493d180aa4f3e0288512a29345248ba51a58ada46929e6c1170a014f2e02a8428a793188452253c78c561a3c36f53c585fe208c8ca53c3822e4d0a9e0cf870a094efe2bc86de8bb717ec35a88330f12176a9dec2ff0d2e1c126d9c5a50c56176a65dc5d30b9a107c6d94a7b94f64ef43128cbaa77b188453dca7b0c3a29f29ddca79053e0f429dcc6ab06b94ed630e93b4a76f26243128a26a7334e6487853b58c4a26224c3c61d0c42261a9d9c07f03254ec67c3920ca75f1884546512f86da1b0264cc69b0dc92a561008a7985fe0c6a202c405225d29d630f862114f12906310861f148129ce5398a950c4a188c53a4a95952a189c64c4ca38cd6))) (q (ReplayFast.packedGroup 6 0xdcc36086d12c5e5892469c07d00f23f4c7ed8fbd2a163f5a42ac0bb01720f1403c8faf1f622152435c07d00ee01e477f8ef51dee3bc47798f031dfa12ac065818500b603cc57f485980f6234c7e6885903ba21aa45cc0bb01720f1403b807911a63a5448788bd1172235a42ac18510a945fe0ee917eac6702f4012897d0a5a10dab18c27304ea58be10a82faac5b41940a99020a01b05447f94faf80be3ebc0a8815520193ebe7d78fbc91730e7c1d088b89c4b0c047124fb7817602e41df4fb19f620dec7db4fb180f63f340a98fb09f6f3edc7e94977817602e439983c4921f23dc13e897691cb02ec05882fa919301dc03c819f119221bc48788e4ac573d9c2de8f72ac53126c49056278a2210a2b12c0bb016201dc03d827705660bea76ec07700f63b7c1c58edcac47480cab7496592ea18744b256219bfe443424e561f805600a418a52918ad2106c9488dcaac3b13d42a8531f88424c7ab0dc2b32c33037c04d56178b5a08446e55469873e51a4a69410d860a043418e560988865822b0ac22b04d9584e33f867d0482182ab08c67d0d0214da2fbc5f7164148ee407923b0cae1702b07c0d501a63a42b06d2f30be547c634691f114f1571e24780e12b8d582e06d82e4ac133b34b03c0552bf53a6e16482bb1d3558160f2960385761cc2b00c2611aa110ae248842aabff090c13655318d1a54c2afec049102957ee33f8681102957e61b48358abef281c08b89a2abeb1aac1b0534d873243ac1e8827926992df6340839316f957cea50802cabe304244474841803a2102a62d4c5005944be350912eabdf1a9437455ed86060c720f0c59103c157ae35f92f0aabb1a04362955cabd315cc9214b998d222e6437155058dae0ac2021c0432a09578698183f900253e161d3830706fd354eaf08d531f09579e07b80fb0aa557962b58512abc70d9453855e183123e12aefc683065e1b2c33d55dd8dd2190aaedc2d9051d5766259843cabaf0da4aeac24104dd574e37995230dd157463cb87d120830cfc32c851a9f2b486c8e94f899f12061c0c18f949f133e240c490409f8f3f1c0c28fd49f0b3e440c18f849aa7061c81e472380720a7439192888f070e2419483ec8ebf354c3af476183c21d843c155cf804e04a2ae6d4a1025105ae079816aab970e340d254178916505aae4c5c92b35571e25884d4aa9f14a4961954e9f77054c7dd4fb782a63edaae2d2df06f9570e16387c6ab83187464055bf8166030426a54178962505aaa7c6f92a9d56f60bb8fb3803656f2783c30707013be67d98f071df13ebe7d781531de93e0e03980711f0508ce0f38293046506867b68f6703423daaadec029084d56ee0158029062a0feaadcc5d503ca1cc2adbc48b09a956d62d486030b99539607e94e4ab67011409755b1829a052c05995af803601aaad6c4b707fe10fa4ebc1dd03aa275a512ca25187e07544f24a2583ba074c5124593895e12a42c953258b524c92ad5c05b00ba0d02ad4d23704d91dde3098776ab4f156c2a955a581ea052aad1c1c50299568608b9218ab3f455c8d0559d8aba380a918c0d32462019a99cd3390ba5566e02a822895070dcc10e959b065a1b4454185ccab3719dc2e6559982261412acbc1251c611f663ec86e2a9eb1a0ca7a47fb8b0e05ac8f787faab2b1614396558f8712563aac9c389043a563aac8c363231d563e1b18a70ab1b0154a6e5437a86e0f4a400c69310013b463498ed122f14bd602c92f4ab1711dc2094fb382aa054c7d95589aaea1eca965c55d2595561e3799585871a1a045be4f979f2e09eaac1c3970dd14a0e94190f28eef16dc3bb55818d223b443e6557f82ba55baabed157031955ee90d94d2aaf30e64ab755778d5e14e2abac79f2add55ce08c9168aae30bfca95556f86020e0228bc4df0a2d55b60ae9268aad7158470455698f3e0dfaab3d2832345559608c8504aac7053c1e94f2782a2053c79355618cee19a41ae555f86021c12aaec55d0db1556e18383990679556694885d0a62707e4147408387164c4a01bc037010535260db8d48a93b025ca4e514187224502aabc6f923cd4a260669288a60f1bbc98355558ab6380aa48c5612921554e89b801282ff016c0bf408184fe0202aa8c047230d0bbe17b82ef0189553e2b1859caa9b1bc4aa5c55b0b393e1e90683011f0d55260e99524a60f1a6c37282df260d551e1c98e56aa8b086492a5543808a01aaaa0c2150569382e1c78e0aaa7f1a8c32086e6aa7b34dc375553b823209eaa9cc38f0db154de0298424a32b1a2c8ca5535a34254ce8ab827aaa63362c359552f8de21b0c36c552d860254ae0888ed4aa53119c2a855278de21b0c703552589c2044c28091652341548e1dc83b70189389671294d2aa4334ac30f8ca4aa3f0ad415982ef051d54762b99178aa37013c029819eaa3301e4a8bc0770349545603b807d093d544e03c807d0aad54466ff910d0931543e0a1835caa1b0d6c1238360a98b52f4a62550b86f6150447055098836451aa83c6ab04825012a82c0dd0139540e2d58419228d001606680049e0f05540a78f06aa0319dc334835aa9ff0e3469e54fd81ca09d2a5dc421297553ee2d682110b9953e60d481a501ee3972a6ac053025d50ee18991b2a593535462c403b80764b22694c6ad2875336e6948cdaa20f089c88354f78722) (q (ReplayFast.packedGroup 6 0xa8c15b85ef0c8d0a8e7b482c11ed60adc142c027051d078e0de8f78814f12a4165921e80cf0aec7b280d7097606bc02e802f0baa10e46ff83ef07ee3dd47bc8f731d0a39c413587bf08263dea017c2bb01ae06bc0f287310ede47ac3b48f79094e456c2c880751eea1c2c89b85150a7a161a008c2d324a5000e7bc80031de200bc0088f77015a44647b481ab018202cc2538e7b00d63d9c00f804908723dcc2ea8441014e45cc72a4003805e00447bb80c10886111c7b98f7b2222178c0018f7c805f00447bb8fb900ce3bc40088f771eca3de42c880ad005e029c88c8f69035603040598e7b00d63d9c00f804903ca45cc21b8f730ffa3db416482691efa3dec15181e2814f00447bb80ad22323da4060807500e2029c7ba8f6307fe07040e18f611ee2003c28a843680cf3d9403380711ec607047eb4067a2323da403380111eee02b401791191ed206ac14240ad81b23d92017c5d5005e02b477842a387fe44647b482c71ee2070c97041e380223ddc88c8f6900ba06ac05f8f751db20fc426287d70fa61f043e3958b05820aec7b38f6b05463db2056c0c1016610e4052c01f00d500be2ea81ab0182029421c8dff07ee3dd47b98075005d029688c80671ed100be01a92f4802300bc7b680111e063bc2017c0b322323da415d80a51ef6004477880bf117e01ac73d962b003a007c0178f6703ca02b4398876b0eca081c148829305123daa056c5d52219029600887611de100469408f6100223dec0608400802300440688f6480cf0b1c8af4011a2323da47bc80a5035635cc6b880671eea01d40018f7d20863dc474191ed00223d84292940300520d347b74011858e0ce43fa82310baa00447698e7c80cf0ffc88c8f69018202fc6b98d711bfe1c2c89485d5282e3dcc01a844500ce1c648f992351ed644dc2779312814b03040598f7909563dd405284452b6e3dca052c0a51ef202b438c84ab1eea0ffc033802f006a3dcc385848b1c5a135a056d1f3015a44647b492250baa48d43988f6b03c602fc14752259ef212ac6ff8f74a2333d94a0d81ab02a6000c7b08f7d1ede07140e08255049a3dc47b18f791ef63db4038922522323ddc2f785252bb1446602c8447094e4462912cf79018202cc2c7859109b23dda7d7c0d71ec90bae15f82ea9cab3ebc7bd40039eca03047e480031ef6054c7b084019ede1afc2928d4b086e14e429b84011433158c28940039caa3da47ed82c903563d940688a190005395602c805f0356502491290431ec23dc40e08f631eca01c406887c71ede1df472a4a19888a111c7b98a191eed506e11b8ef0a81308dc995d2811de14b267b69279849a3dba72ac24d1caa3db2912cef10596457e7b89043838a3f6e7b28fd782a63d8211bc2531edd003e0dd805b0672003490f86ff23da004411b400d801a003c9124709846e1c249024fcd9efa3f262578f789f8b03fca644fc39f723dda7dec1471ec13ee62538f789f6300cc7ca4faf84d23db27cac0d500cd3e2e7b68f0384ca3dba74ac0db0995354e1a58f6e975701cc93c428b8bae2eac039800f1ed620f416b829105152eae15d805d0ffa292c0f181e905221cfc7b540038bae000c74a45a384be3dba001c003001e168a3b0c26b1edd0a066e4956e83630a041e681b10ec1022e1c9808b035129b66a98fc294cb4cac6224a5b971a311c1cc8bf694b329645a883a7175529661d0839f1679293e291851f0cf529365268a4f14b60e9c5364a4d949a29641cc8a649dff52a49644a43969e0e9c5d44983983a278c08c8ade9303290c4c181171301290e088811314853bf62b094ce9def15b424c4ef5a49e3cea779ce7120053b6676c900508fe3dda76cc48308ee3dd275ec6d30d9a19f4340859d0a7510ae027867f0d0210aa098c053026110ae1fc842a9d2b0b241424da98386041a263c2c3098d30a602795fa97b7587c33d4b77822e044c4d24b3b89c236a42a2497d873e0e8459d497781ca550a4b5cb6f17a60e6460f490f97b62ddc1cc8c2891af0074015842891a707648d048c989ce4f5a453c125114d211e4238960917302ec0589630908f211c76f48ad848209d2423c915108e17d42fd954512d5229e1c8856b2835227610e932491231384089850090a343c48af90ea850f01dc03d8ed88313229c428889d115a114c03e807700f20a1c448904303123e2a448c07d00ee01e41438fc890eb15a420d951490e307f4992486f8ace54ba435cf951bb121864508077004a008400c8023025604bc2b094f690ab01f403b849c908f25f401280210032008c39285f50d3a215442c86c110aa006405e8025086e01dc03c819f004214ac42348598d9e1b44a8c4855817a009421b852b23a202f401284370bea21541b6824112ee14941ab4855a3a258cc42a80b90042051c00c812b016201ac05e85f509b2216454183730e6609dc10a8891117221c430e886e90b30064010812b016201ac43088591f72111c48a485980ee01e477a8ef71de2061443a4855a3a202ec05c83bf2c66474400c8021025617d434e80b100d6235c43088590172051c7e280bd004a10dc33e807d00ee008c03c8315121e093412c851f0cf64da42ac886b11a6502442a84292c56232257fc07700f61b44159490f90b21a7405e80bb00fa01e439986c10c921b3c75e88d3263a289246bc0bb0162) (ReplayFast.packedGroup 6 0x3f5e82f901f02a63caa7e6c26d14e30b6c121436786ce29c26b7c16303a60e648d08d6f1e0d0f560ee83d49f930c1c411415980b601640ac4fc3a07246227dec60f2ad13ee616c85f29f5f0e7c3e64c5b8882316a7cac02b28093e2e17c83ec9efb044408b89d49ef749341908f798222045c4e14f778fea16cc8a9801d02513dd637b838928d53dce3518f718c7e1b927b7c55102f93db6029935d08513dae03f829521013da659584369ecf0074013812a98b7120c2de8c5a9ecb009c015942b197610a27b1c121023648b27b0c3291cb93c0e303912e9de31a8c374481d903a1ba2731c4ab1cc53b4e0d2804b03453a160ea94b69d07367c11185d09cf30e3c11194b48137012c04d4e718222055ca2491689cab2cac21d4dfd8c3e329a6f3c683297e4c0c33d4b4b966e2d2a5cfd4a9173d200e2ca88030a8903f607e8de70bfa17ec68a4de7a8f2347267acf37215a110c8554cef9b3e173a676ccf519da33ba6c1c39903a654c26b9ca7922da4d5a6b8c38f297e0cca6a9c41d256d33ee36784a098f30e24ac780512b212eae0e988ee961f0e4c0d14af98d6e055c3a28834905320a43438d0094bb563ca634953871e379a46cc38f042a578a1b1c3890616563c1b1927b07c920a623e8ce68feb00a400f81288fc3044c08b89988f831f04089811713411f06502811116011efe3d589fb02222be23d5c113022e265a3b8ca3b02222cb23b7d0251fee054479f47658ade33823b0cce728a23402386c6d707cd18f65fd8a35165254b469545a38df20e341f3458b85822eaa265c119233e141225bc38f061e046c6f344a38d8a157c231c6832a711186361926b078910fe1c88d8288030bfcad091948443088409383328673126424f82eb81c2026216cc6770cd20d620cec6d722ba0cd407c804b033a026c2b4812a856f086499242a3825a48aa145c49127e1019e06b8066850b0e341f442358d9e4282119c1c3033d08c62478dfd003e4e9a0f1c0d914b906861c4959081fb31e473c8c8281d7013ca6e402f8b22162a006c03508863e52001c0031ec200bc9954003801a000c98d4081896256da033c2bf243d00be7c585a30ec23dec0338f7d108e00bc7bb80e5000612cc0628f67046a1d847bd82b71f5e3d942eb81e50e6220f48f682930f023dac3f082d71ee1019e3b08f7b108e00bc7bb80e5000612cc0628faf05c23d9400682dd05b20b7c7b48f6b1ee20f342d18f67034208cc040833706723ef2017c235001a000c017931b1ec100be7b281af057601743b08f7b1f5e00bc7dc92450e1a1f847b88f6f0516097c7be80671ecd00be03a8f75096e0ffc7b287611ef6211c0068d731ae21c2c6ff91290a3e1754aa8802f1ecd02b61fb87488023039c008400d81fa3d8402d82a31ae635c400680ad0baa03ac0f18f690bde3df41188f6300e206d414292450e1a1dc42008f7124f23db417583a10c79100605681e31ed217bc11f85f1001a0cdc0018236850b02b40f18f69047e00840018d52846f0efc9a983c88463040c082841283c703f47b081e301fa3d8400683391ee20a8c05685d501d608c419b80031ede08dc4a98f6c846f0a8c7d780eb015a17545d58f6b01fa3d8400683391ee20a14118c2d105ae3db47b58faf175503ae1188ef1001a03f47b080eb1ee20ce411ac2371ed103ae1188ef10946008400180eb018a0b7c7e640eb81ca3f0a056c029087203f47b0801b016e01ac995400d81fa3d8415180eb0052003425184b709663de47ba8f77037a01d405686ff0a2a10ec0068f7901fa3d8425181bd09663ddc05680eb054612dc7ba80750dfe016c39a8773248a1dc48f584bb1efa02dc00d85d500d63bc42008f7b0bce08d47b44401888e132c2bc863c801b006c0068f770462442c778423181fa3f6a006cf79015a00a421c85d5086e13cc28a80fd1ec20a8c0758d731ae206f425386ff00e200347b18f690206104a0b0c339046103f607e80c30006149446c41018a7a11ca07ec4011eea058407e8101005238b2200c161005210dc20086db08c23df425680210006058406280c70eca3da402e80fd1ec601c415185151ef206e42a0872d0ed21632200c00308023dc421f8143079110fe2308f7d095a00840018161018a031c2008f710eca3da407e8f63054600a421f85d51ef201c40dc87ab0fe91186010800302c2031406387651ed203f47b18101054600a40138f79037238b47ba84ab051e3dac5d585d50c8d05863b28f6908c60a147b581e9094610047b8805d01fa3d8c0388101026a0a8c0758003096e12ec7bc85591eea3df40dc85410c32491439a87fd02c220a48f582970bae08142308f7b058a18245878ebb19f5118e05687c088c3128c014801b08c611841f88475084e3dca200c0fd1ec603ac01387bf0ede480472a84b908023de272ac7bf020203fc6b98d710bda191c3df44019eea48241bd84009c5b11cc237855f0aa51dbe3df80fd1ec606dc03882a30eca3da402e8e2d0e5a128c3b780270c8e175491a84009c5b008400180c7015a031425a8f768f7f008400187bf1aa7031c05680c50f8312cc7bb47bf8f7e1494014843a8f7f17547be80fd1ec606dc3b28f690546009c1478f6b1f922eaa3b2cd53020203fc0138d731ae2090c209c5eb0be219ea200c28f1ed50a8e15184011efa0afc96444018976)))) (q (q (ReplayFast.packedGroup 6 0x1afc7ee433b87820cec5a38ad1131e2b245628aab074207645dec12d02263f4a5a3c3c1025a3de469083770d7e4cbc5a38bef177a2894a89d1691fba4d6e98f878ea65f3de496d8fd307422d0a98fc7450f9e056c2238596a5b707740e989c69a430f047e88ff3144a07744be433b878214b41bb833b15562cd45a28b519ef24d0a19dc33b15a2263c99b8ace867704b417f8f791f6a3fcc19d83a12c5e300a565cb510c3a2d4a515c5e90c8d18f69ad8d2c82eb2e2c30e8b9481d314acb21897107261b5c36a86d101d2399cb1a40e98dae590cb1f931f09de03a496d855081d31b5c27785512c8613bc31e92b709161244b1f8d530dae0e4c5918a2b07161ab4adb9513297a05d4a6380e904a60d820bac6d507261b5cb2195b709de354cb1f9513263e52f41c792e316460e2c365806b09de380c8f2815d0fd60904afa8271072e07f48e5932f0a5205d45f44a2b8d5a590c4b886d72b6e13bca8982ed05ea0934a5e80c506c2070c701463d87264c7c2948109071e0e2c31e861d1456296c6908791106e593a52dca5b1595348613d8bf2945728ac690463d87260e3c31e564f8c3a34748c48d1eac7f0e3c1c5837707161b44b1f959d2c971a94374964583862072b1fc38b07261b5c591931f071e0f04b1f96452c933fcc832814f204158fe1c5964307261b5c591931f2b6e0e3c88c963f078241bcb22ca590c3a18f66958d2d0d0e18f296dc6d707261b2c36a95b72c8a4b6c59185290d5a13bca89964b2c920c4c6a9802cac931b4436a86d7072613bc3568b232c9619dcb1a89712b6e544c1c586cb223259240169187012a1284b268357298e1362b26c25125560abab25c6d50d9619ec1ae85e1080d592635686d50d9603e4a58835d0bc2454a96dc6cb0daa1b5c1c783932c8a2c8c96d96478482479296dc6ad09de0d74189962d25b6354c9e9804504e5591635684ef062207d4591835cac874c7c65042c3858e0b0c845531f9b2e4c7c20d93a4ac7b01ac9154161857607948ca8160a63f13bc1c9838f0dae144c98f86692c794c7e36b84ef0a264c7cb20c5a923c94c7e1c9838f0daa1b2c98f95ccac7f1b5c4bb923709414bfe68792ff147558f698f95e702512a065408550ac77060ca6953fda7fa330ab1cc409099558de1cf91a8ac6b13bc70186a50dd24e340e18c909a1328a45908cbd275a3472591cceb1c05296e5928b23162d296652c8a5a988b05742a94b23abf62b62532c39f2add28ae5158a6502222c8a532cbf5188a34245328b230602512ab19c66d0cca19cc33c9312a6f74dec51456318cee19b4339867903f24aacaed85f2ac5f3b54568562d9ede155ab15c10302f9589e1d39178ac4b108465055fb83ba54e20b0c2c702c14efe34893be91931a0446455b788d25872892c027224956864538aa2a85f19d4a174005836e00127d8c4471f612eb63308bacab23039c9044221871e0882a32c56928c9562e2ad95288e7b12e439e4cdb8d5e336a8ffc56523fd55a63788f729b2f15746cb4f8380de3e0a541c6091505557636184bb0d8a44dc9808012a8c31a04a3041eb8ac607aa9fdc6c327f5530e1c894c2a9970c4ca65551f8716547aa2dc4a928b5554634585daa24b006c892542f89ea50baa6fc6cb29bd50fe1db943ea3d31b148f44cdb8d0e336a9f1c31127c547fe37c91fea9db0fdca764c6398c631c42bc8c6aa99f1c2c961849ca30f01448c34351805200ac1a88147029602fc219824286a30d441aa8b2aa5a3013c1fc8491084d49de066927687c30f6c1f086d89ca319ac9684bad8cd219dc3378e548947048c08e922c87ab054483282651e3d05d69f481750a5214ac37d855d1c0605746cb93a509462ca48e58bfa82eb139c2ae8513081214ac45086811c06365ca0b83f9299e55144b8841b0922354c5d68b29297e4e342cf955122a605d42f48e670dda1b441cb91d9065e07f412f83d505c24fa40748e5105610f5669593ed0d6e20b441b880f0f7217041ea8c40aaa3139c2ae85131b2e0fe445094bf0d8a1a0496291e4aa8b15749d28d96975b15748f294cf0aba0c5caa2852b09ce144c6cb83f9282e380c0ae88a10d8a1a0420d8d5327da1adc416879f2aa21bb41cb956f127a2eb2aa8d551297a17b2aa8c3770bc641b486385912189533e2ae8e030d4a1b1434086f326a6533c37481c323ca05dc2f48103149d55162958d2aa99f1bcca675539a9a6280c8c447ff8af21ffaa98c3992811542e0ae8e88a7cb1e5c19e4e138af24f947099184a9ef507432354cf871a557257cc13d15f153261c68f8aa8f304f4a09546b83da576aa24c5730ffd506e83e86bf20d1504e1d383072b0150261838fbea4371a441cf929524361b8a9f9c5652a5d4f5e2d48dcaa73b10249f9532b8212387297ac69d0b52180cada941328094b8615b8a40a59319fc87e528183862aa28d6c113235933be1068ceea4f7074c8798a0329a549e61c582f32739494e08c818ca44b108c214804f2241487e680816314793496692862b1a5541beb168f38a05741bc81581531e8948462af8469082e127a904c4b509b146568f68781245129a630e8a68a2db307c08c89e4a2bf14447b64e3b80e638ea88cc0532c4d442e2d493d6a157587c59550a18d8a4842821c22b05c209ba81cc1d51ce304f4738431f86020c7a7edc6092471) (q (ReplayFast.packedGroup 6 0x44456e49bd87320c1c735814f1d8d241e1e98a0322e9231669d82ae90bb187c579481396ee28240888b048dbf187c5e2461383fa49522c1c6770cea151e0a181068a8b058c08c8b568827086465043cf80aa172440a43a983a223121d2c209042e00b20e8c9bd03a227921bfc1f50826090418a41d1874e26a20e4cad52a4a2b4a0b2c0e907260e3c148852d0a5207241d481d11342059450b8bbd140e0c7c4e741658d0e1ad441691971ef605945a889c282cb1a1c35a88370f7220b43cf919706020e7c13d87e12a7258dc94a837f21f2045c3df816503b6160c15f81e710ba14fc3098e3a83a30ea40e4852d071e14a40748515074a074c1e78545159e0744563454583a65494a9c8b12879f2c0ca9c8ac4874b074c0888e25079e32541d183a50a8e2f4446d8bc70d0e1ad4a0a92a9105a20ac41a8659060a1d5c3f790f50e8a064c0ab80cd02fe1bfc92184ad0a89151e1d283a3192a04440e98e2526863e344798bbb17ca3dfc3ed87e321ea1d1c3c8815b02ae0434032817f0dfe1b7c2568b3a879f04440e989070f560f4c5f287b30fba3dfa1d4c1c90a5214b4074838f0da20ea42a38adf02324d0c58a86a50dd20e5c08c934301d2074c4098c6f17ca132c13d84110f0e1e3c8cb8cf324061d6c3d988cb03260f3c13c807f05c2446a409c1d30232204c7bf4b15980655246814adf920e0e5c4e0811117a632cc568c27b03a6567a483c1d302221eac5e8953519611eae1e987b30f6a465c4178da28a8f2c04089854715a22b1c35286e903a622441cb88128a8f163c3d586a50dd20e5c2a3954916251eaeaa48b148a8f151c41486b503a6362a2a3cf7f02c61f6c3d79203106a36641c043a987260e3c4d0838f0a5a0e4c29480e9075228244e18a070f8211f492f43a98b1e0ea450b89c510521eac92f43a987522d444e743a9863e4f0c5de431fa33e3dfa0e4c5290a5a03a41c9838f0716072418f89d513c64f0c4c8431f8a521b441d4831f275a305460f8ba302221a94240c6e90602058c13d839724390ea62948ad515c22b4c56184e10d4a1ba40b18891072e1f6c8b092030a960e0c30a8b28863f14a429686d1186630745de8c5917623dfc35286e902c61f6c1cb962283930e2c1c78393181e0a440e48ad515a62b7c0e8c1131c0907266078c37186630745de8bb1120e058c27088912a4a1f6c3f181c903a24584901875d0f22152c2a3956f1af20c7c25583a9090249d261bcc0f0d0e044492f93431745303e4ec89d513c64d644c84bf584f6074cabe4bbdabee044c0888b0297670e84555c39f15552e86a748ad0973f04444cd4b49820e48b239bc737010d2cc6814901d0b7a408a58bc3991e0d26f61cf839913792b2e607840d180d28ae0ec94d2944b3f74793901a934b32448ac81769337074c712498fa076403c0a98f1087ab1044265433b8d5e14ea074c0e90dae0adc8f240e981d20cec1c986d71c0633ac1ea964706ad1f869b98a6481d30cec1c980e9071e1f82426cb171336076456c47eb8daa1b2c20983608fc30db49718d090c3a4ff469543d5867613bc1c986d71c0605742a883d501d20e3c1c586d50d961b441cb94c7253e4d840e182db192205dc00d87e10fd601ac89792e304e207f48e58f7b0f2220dc42689838c3a2fea426cbf723122fd23f0c6d50dae380c1c981c3192259048f443d58d5a13bc36b86d50da2202437496350776154425c8a2a86770e2c36b86d10676592c701433b81d20e4c1c7838b0676260c1ea87e107320e7c4de896b02324d0c5cf8b5f09961024208931714b11f861c5838f072603a41e086d716461f842968377025a59223f0c7e107160e4c51287e107aa260c1c5838f072603a419d86d703ba0c044268e0302ba55e43d091550f2e0c740a78dd6909b074c4d847e187160e3c1c980e906760f544c184ef0dae0f4c3d9879f188a55ba1eac98307160e3c1c980e906760f041ea8ac1131a0e7c3f08ab703b226345de8ab28fc32634559852d025a263a1eac98307160e3c1c980e906760e641ea8e6b1596074c4d243d593060e2c1c7839301d20cec1e083d5160a2694598852d025a2ddc9678b1a87ab260c1c5838f072603a419d8399078204b41ea852d1346263c58143d5871e0e4c074812d13060e2c19d839907820f5457d899903a61f847e943d5871e0e4c074812d13060a441c5833b07320f0436b8b2316920f540ec901507320c1c0a894d31e3e1ecc91b879f1d2653aa1eacb490d260e64427884d03ba534ca34901507aa1edc09c90630f9e516c2cb4b49873207747e9498387160e3c1c980e906760f044c18ae1155a264456983a716922b7c296812d15ae044c0ea8fd296930e3c1c58983155a2b841c980e906762b2e34986d70d6a20b4701879f2ad9263e1bb81131fe5260e1c5838f072603a419d84ef0dae263c4c1838b0dae479415b8aca93070e2c1c7839301d20cec5a4852d18b252a44c14b498dae380c0ae838f072603a41c5833b1692307c4f28117144a2d5ea99925296930e4c1c592690f4245547be827a966730dc61c4983871603a41c9838f13062d5c18086d71c0605748d78f06931f263c4d493ad1691263e34686b524be20b48b6879f188a49a219dc6d716460cec5d98b330d262e8c56189bf02320bfc096952b22d22ec43c7852d17422ea40ea931f1fa2) (ReplayFast.packedGroup 6 0x2b4c56a899115ae2b0c475c1d52a4906261c783810a5605940748189159a2c6458888eb16010e061c78179165907261c7817903922cb41c5817903920e0462a48d3a32e2ec23f5d53311a50e063f5816502f203a40e483810d522ffc368827b0f0e1e3c8cb92030eb61ecc4cb816319d207645158d0304f6465c3d986d11357560c1e94997aade299498783970dd2344a3f5c111070107264cb81c907021fac0b2838b135604444e9852b063e305a4e9c27b0f1e1d6c0ea91a093571fac1c0899703922b441c081110391265e0e483810fd605941c58baf02222fac2958bcf03b236bc7bf87e30fba1ee43a3875d0f2220148bb83d702ae064c0869169230a0af4066817e83930e3c0e48acc91d70764a9241c987020594074838f071623ac56b852b03aa0722475c38f02ca0e043f586d11e0614ac475954915f523ae0b181d90f3a5494559479d87321e7458b47eb8da20e040b280e907260e3c7818607056e14ac09687bf0fd620345638b0b15c62ad40ec83991fba0f4c98f87b6901b20345ee8bb516720764a89480d860209ec8cb87b3109a23ac1ea8c6b101a2d62475cce316f622ae1cc9176909b0c046568b6b101b0e64a2547eb871e0e2c5d38ad5180a21341ea8c14870305e40b280e907260e3c1c586d10702271450b89d91422265c1808f03135e14ac1cc87bf28950e061c9817914761b4478183808b07270ca698a0887030e3c1c989a107160e3c1c9816502f2160c1c087eb139e26ec18083990ee2512a3f5c38b071e0e4c0b281790b060e0429587eb134e510c4e147eb86023e4c4d683990f82512a2c1c9c71332288c295847993fa0e7608b831e870326fc4c889e3060226447c9852b13a905e61ce838108f2160c0bc888f0bf617f43f5880c909b0adc616480d8716312a3f5c38b056e310a328c6a507ee39a421c439d8da20e4c074817908f2160c1ce87eb04f61e1c901916102ca497c328882902c635ac2a586151a191fae13d91970f661e4441b878f0eb64624987878b24be0e5c34286e9243d0e7623c81790b0609ec3c88837070205941c9839d143a1ada1cec47902f2160c13d8791106e465c1c083930da2462492f86b723461a141ce8bb114650e761c98b76870311e42c1817901d20e4c3688381073a2a143f5827b232e1ecc4d591770d5a0e5c1cf86e913dd1fae13d91970f661e3c3ad86d10f1628ac469839716b22cec638439d81d20e2c1c983810b0605e44e9839d18090e060b2838b180e11e42c1830102f203a41c0880d02c61faa406c1650726279a3f5c8291da90e0623c81790b0609ec3c3920306020e041cb8a6502ca1b44af78c768e6f4a248e192288b0705942c18bea8ca71f3c242c1d502b6055c0c681930b2e03540199205090a1cda2c1c38b175e03a41c9816508f205e43688583138a4b6c3d583970ca63b5434286870fd5194e32982ff0d6a269c41a86ad0f9e37d43f5c6e913a1160e23c817903b2160c1eb92a90f66194c90c458383b21eac1cb86d10b061fac9c186850d0e1ba460047eb83b21eac15e85bb0fd61ad4329831d0f1e1d6c3e7818d0326358c8c28597036e129c242927700161c8a3f5c82d106a1d5c8cb87cf032657b42cb84850e45160e0ec87ab057a0a4435b9199105a20d43ab87cf031a064c8c28597036e00e406684a7090a23ac31d44c783f20aba23ccadf03120594074838f071605e4368847915ae2c2c0e98d6f23422adc3ad86ad0f6e0f4ca6983970dd22c6a23cc18902f20e741c780e916210e760ea816323421d643aa875d105e1d0c8b09203101a1ad435b815902b6469c2cb86510ca6111c06a85750ae2152c1c0838500ea11e42634179871e0e4c0bc87c083130e4c1c789a082f30594074838f07260e745818a0702121abc1c586d70d9606240bc8ab7155e2ad455c898d155a07645ab85fd15821a945a841798d961b5c1c5838f072603a40b286af0212281c581839d0312139c2898ab1082a05e42c18ae682f31ab4b158aa902f203040e187eb0871160e2738d530dae144c20a86ad0daa1b2c594861d15b2213452d88ab297a2d448fb85fb0b062c72558c38b071e2c0c1ce81650d5e03a41c986d702121b2c5038189163d135e30f8aee8313139c28994ef248e108426b8189181d135e55b8aaf156a2ac41bb898d155a07642608163207a41a426b8aa8981f139ca5e91f71c6e367c2c18aa9018210e21cec38b07260e741c78a02920f0e7c4834bd19916330a5d8c7b32b0645da5d1c5a90ba12dde15b937a96af15ccb1b4b518da22c56ac188ee943b17f42fd8a1b056e28724f9d58907a50e76581839305222c5408881dd13e60e749bd88ee873b0e749bd86b6873b0e741cd81dd105a20d441b879f0e8a1f3c3dc92d902b2165c2ca8b5107ad27ce08b8b1503ba0444581829113e61a2435a92a9105a20dc3cf87b925b245dc1cd839d03ba1a2435a88350e8a05643e785970b2a2d4606d84a7149527ce1c9810916a2491c15b89f30c3e28ba5a8c393056e280259dc6ad0dd12c561c9816502222882581c39315be04444e64adf871e2b32564c59f0ba1281e1c5838f0726281c56281650da22b244e381dd1cd64d9c1cb95ef13a12b261c5838f0726281c562833702ca1b440888ac903b239ac9b383972bde2e82562c9bf02222b0a503c38b071e0e4c4de8a0393c2))) (q (ReplayFast.packedGroup 6 0x532ca6c4d498af21c5a69ad45f2b1d13c627892c49a53060c8c94b51860e04f47df8ebb0f2a04245a84c6598c615cc2c08c648393229c0e44d258726348604b856d034933ce1d3920319e5344e09e958099e733cc7834d03827a16047684cf382ba4b2a674c2f32b524c9a671c6f9050932ce1b786fe8b170e9c1838687090a43c49b5882d105620dc71181b30f3e1e4c3dc84af1f0a0cf494a80d70b1532c62b284628fdb1fb42a54cad83ba4daa648c6f31675322eaee86e698e3139c9624c6b85da36f2634c0b505ba4e1262cc6790cee51946a98de698970d3c1364477989611ec23b8fa6989742dc2418fa8987b1b0cac34c399dbe548a61bd4e1130930ce3528f70985b46ccae54bdb97b611ba615d32b22d1307e8c693c4983b326498394f71b2d305eadd842690230eec40847e9873207743f49408982b14e494784e708661074a5e94610286041c1b0815d072e27ca58ec393163908ce11a881d04661ba2137c273180e09ba607c27304de0124603c0e300d53016a7281a2980730bc0d14bf5ac3e3da25f6d1e7018a038469e4be58386068a5eecf6706652f260e98e70976b02541594bafab4e52242aa4ba99b22391a5d3c4ef13823bf440f4b8194de2dee3108c8096ef0d24ad14b458dde2d125acc38d0d8655aa5abcbc10aa92d463cf957f03452d2635195692ba52d1e0fe932685af0a3caed82d70dcd22460b188911b863c1a2a2c1d30a892d16361921296770dbc1c48e0e963b025c1594b1b87160fb2585d0df21b6150482c4b0381be0bea57dd1e50a6d2b9e8bd859695c70484a604adf81ea052256ccfc502912b5e2b38dd295ab088c15a4ad38aca374a568c6f9071a0fb2565c11724bd2a6654c8332958b049421f86792bc92b0e78e8f410b223cfa560c153029e34d255bc1252bc92ac62ae8dee955f191c3724aa190de14ea54cc6790a252a1610a843e94b70bfc9d84a33873253c48754a2b8dde2df2216c3930859288e09283912bca287633c832e9413014ca1a41fb8fa207ea503c2d72c6528065dc84c1178927f60ed92a901a6056a4f7c41b0ad24a4a4f3d0d721a2186485249db805208bc41895e293b315b4250418793b2061c0c28fd893b3000c0c18f9893ab4aac15649d1a7da34aa4e3c40d15dd00160c2800493871b3436a83ec934f0a4c7cd494780720ad2478c0b90789234e252847b098a4724043484da1de144a3d4cd29298906de0db8d4906f61ea48f7816c90231bc4a9f480d89ee13d401648078cea2d22401d20b14691fae73a81310ba11efe304912e8eef1dc45ff8c55165a266c697428397e6310c8ce8d1e83d307a416082828e8f54bc29c4743a01a3ce237fc38f23611a5e99f8d0c8ca707cc8ef83588c7712e4237458380e220421d4c0b3018213620e8c3a903a227422b8c5730ade31a2281c681128d121687890f726ad11e602295f2828f07140a34455ac56157cadb94be873b039c26c43819a4a34ba117c3651c61072633c84eb09da517c21f41898cda19dc2f9417f812e4de20b2caa11531057e0fe924c822b1a9c4c240e9877654fa01cc115072605e451d816502f203a408a839d031200e45f6811115a233a201cc39d02f203a408a81890072057c1808111045e512c1cc8b8082bf00e41ce817901d204540c486ad03b21b44088822f04f638948cb8bb11a0500e6074811502f22f941ce81890a2a1b4414881c90cb20bfc1818305168a1ab408881d907020c8401c84790f6d00e608881d907020c8447888f322ee0f5c1cb82bd090a201440387570e8606340c9815702be033401c92050dfe05fc39c880308aa1c02242c1d91bea1ba460144798e8a1d6c32943818f1e465c3e78bb11bea300a0e4c11111e2076418e944b0f1e465c3a2875b0f9e1ecc0c6819307ae057c06682bd17763a148c2815b0ae2018c31d4115873a06240b28393071e0e2c295838108f204540ec869f0da204b40888fd106da07241178b35192a45a44698bd2845f04443f541c991d650b43ee8bb1168d045623c838107261b441c781c90a561a7c1ce8189052204b428182ff03ba3e4c50089c30d2e0e64242917728961c443cf87b50f6e045487587970f9e556c2ca822f0eee14fa281ca051f260c044d38f7906da07747e8448583ba1ecc5d8858288f30e741c080e907260e3c295818908f2271418089fb025a077408b944b1fa20e641b689ae88f30e041c783930a560e740c4816501d2076423c8bc7025a1efc426836d1fa111e61c783930a5604b40c4811907020e740ec816501d23f441b686bf101a12145f1438181d205941c9838f0a560e740c48381142232b45ee8c6b07aa121467143818a5611e44e38bc9023204b40e98fd106da52641c0831c88f311e40b1811117e90e760c4817902ca03a41c9838b0dae0e745d48c2b13b630f40b1852b182e54ec08c84e10f0e1e3c8b0875b0f5e355c6bc8503089e01fc204849f15950e76074838b072606240bc839d186627645d3852b182a1d1c61683d518091d1e1ce80e907160e4c0bc8c330a5630545d389d903121216b1c9316873b05e41c58c5507160e742958c1a873b0a441c5838f072606241ce8515158a3dfc3f187dd0e8e2014a218484932f079c71d4485a85a1f8c3ae8791022e09ec1908485137d0e067c08f7e831305940748393071e0e2c1c0852b0312) (q (ReplayFast.packedGroup 6 0x158c1068847043e43bc35386c30cfe17d4a81952f18d252f41ca811d0b8e144a7d4c13522f60f7c6f7822f0bea1c5c8a783b5072e42942b18fb90cfe211c9ed85cd0ba63e6ca97900d21de19dc1a98395023a041c0ae86b5105a1e7cab78bf90bf62ee238bc7172aed171e33f85c71f512a0633a8a811c8d46261c98d8ea2f71c5c8b6c6af0a6d453e3788c8aa1a302dc17d50a588fa08ba534c22f026a17d435382410e2e3f145345059a94204aa80dc04d00a206a27e2c5a907ee5012702c85d1651297613b834704e11c5e09a871721a229746fcc41b1a933524498c9311a45322e3538c8a94bb04d438b90d114ba086449085f50ad2540ca884a5da0b204d21a9c34906a6303a38bc1350cfe08bc36185a9296210cc852422f8e2e08bc09a85f51bde29747dc4d19959a2cbc68c8adc9bdf0d9410e8dcf0a22087482c4a69826a17d49434717845e04d438b841b14d235262fd917a94d31c5c1178a691a4637bc09a4717a03608bc09a8df90bf632046338c850c56352438b8c730b02158c6368ab12bce3f126fcd01b290629a411781350bea348c6fc8a31126227be2b585f513de174c08e8e04a03708bc09a901b0bf61a24640916d0836453a8bdd14f190145b611784e7026a17d46fc89eb2bca042492f8bb8a03729a411781351a4637bc5348d270d0e08bc27381350bea37e451895e50212497c5fc4df982224ce26f7c41b126129a611781350bea29762d48def2a06541a117c1350bea08bc1b2830b2b26087446c8dcf15b617346fc911500a604ac07a950106ba297411e82fb27c108be09a90d1045e29a47dccb270bf62ba25b3c621149129a62fa85a91f72541a117d3c3045e190c18b90d11992330c99e8cab1a9232dc87c839714d2306c1cf8bce94d30da42d1812d0f824c72117d0d129060c5c09a867f0bea16a4120940d2aba12ec324901b05fa2d9c1178a6921e5446e2b3911aa29f187c62e511b8df2453a87bc80d0aa143ae7dc8c68a1bf0874af150d1826a437c6f790eb0bf6320457488d921a143ae59388d91539437e09a90df026a37bc2fa85d3081243ac2fd86890d6a20b43ee923318bd43ae9e18cc0a1bf086486dd3c3284d435e5798b2908a62c42868c62114dd37be33f85a9281a10ccaae94b1214931a610f820d00592d9e1698b671bde31a2852c8470bea4c949ed821f0059418e266859ca0b317d42e9501d8b5616b46e14a9d9a46188454e501b8d56172c9808ad92be93f066fe8d2c87bf16a47e043d987b20f7a807cdc31cf1403600d84211f8b3e6c702c5f52a0619fc42391470cea19bc3348e049cd739ac0094fc3823a5792485c3f712153ee61fb91469217451c48585cc9f53141c33d4fa7a7560ac27cdc8470bea174c2e684211b3d267e4c08621133d3e6620b91469977174c20b8cba9f0337fc886849a9ef7454ca504f798d4e0ef43744f7183a64aa27b4c4df2abd2a4e3108a929e23454ca584a9b8c4a187454d4f0783f20ab2769c55b0db1027600d809c9d8f3b4c04e95ca9d772ac4ade92ca9d2713a42ae962d01ee155a711ce2306b93a16877867a9ceb05140e34e718d021b14274867a9cd7499492e4e3b808a144a71bc68121de52e2718c0390565388e1858349029203d41974dc3824e370a707d02502a63cfa702d1870a2537be02a94289bcf17f46424aed95da17f45924c6198c217f465f4a6983fa49b2533ca6914cd36f62598f6885d31e041744d358c3a330a565c47d290504d609a82838bfa4db2117ccab16122b2c5ec415f8c3a337209ac6af01fa04d40af822f0d5e14a46cc8d08845f04d40af822f0a522c8465e81170506347c3438c1595962fca141c47d24be2fca09acc151bce04d47748d1e826b379c66a86ab0d160a0c51488470bea09041b48bf32a5a2c841858d35026a36f46784de799aa1aac1418a2902be310c87981d3106e1ee41e98397130a310c1418a2919aa347c93d8bf29b87047c0164dbd8d8a50bca7a49db964a54b45fb41358b02138c1ac835d072e04d45cc48318d560b441698fb885071abc07e815f050655a466a868b0ace09041178b211062276c5f9925f197a0424a7684369063057c35585f5130a50bc1cb8bf321e6569c41687e182ba55d2141cd1f19aa1a2c0af88470bea09041178b2105060e341b486f907ce0fb45f9839707620ecc17c8301018a20c467884e30b021f642cf84312a0d0a0e1178b21048233540af85670bea43cc415828319e250bc3f04283a1ea347c2c082828fc3310c68f8bf3188a1f824edc9db0d164f0c58349dba5c62b2c9428bde9063159ca17846b8aa2562caab846b274d057e6838d9902bd08be35583910616211c11789db06ca578c120883106b20d7421994d682bf057c60ac6af01f9057e1208b2102be17d460a83691dd2347c5f9868706022b2ca0a8dbd1f8632f40848cd503fa139c60795e4982b0904355815f0d5e211c62181dd2aee10cc6e18d1f0d864f0c65e868109ce32846d094b9094630545f94dc3abf62fca6dec6ab0af21c5c8d48629072e3ee26d1c11d109934661cf90f894cf3464533415f82be4bdc513415f8d5e03f40af8bf31a0e310c0ec8d9916420c0463d811126b60c726ccc8d927d1057e2fa8bf31dd2347c8c493e9105a236417991971642057caeb4d358616068469a80f506b9364617993e89b17) (ReplayFast.packedGroup 6 0x3a4c23780c102664b2a29ad3f30a69084e742921f042a0e3c3418b3b050e084c37f8e0b2c622ed458e801f1235084e1c786830d5e084c9f9853a842745b43578179071e085492f82b708663e541438bb506663d8c109853b22660acc04a8fc2a2670a3c05a82ed2a8627527b1c287042a10b4a4e8f6305da4c14a734fc38aca08541c783330d062c7416a812b04ca03dc1bc95550b323f0a5dac38f0d0658c45da94be9f2b0e3c3418429012a014c159963106653a1690f9133243e0e3c357868316760a1c74286ff1c16049c33994bf082a3e5421985389f2b15a429485990e161262742c2870ad20e3c10a91d90d06497c92186c30d46142c54c8127064648b46388f951d09142e1c791d90d06105420e94bf27f6142c6b85243a4be0a1c2b4838f042a236435791d90d0605e41e092531532049c191922d24b2139c92192c4a4b315a4284853924b2539c00985990931497e10a92ab049a0b5292ccce500d60de42f65253850e085420a841d0a2235c2921d55d290d48a691b82b49d77030475d4e858d461b0c7424b3b9676487e44e93e8a43b19e427684eb28be0cc290cc3a11755484e5d581d307422be46704e85a45a3a12905c391296523c605d88f09d7f1b1475f84ef258947be6238bab145947a618586ab06ca09041ae868302865174a2f51c98436014c19a51c38cf246c6a329040a35f370ca2f8334a0830c346e18d53297d169e09e904086a7159ca7f80f72b950d0668b8cbd06a62c82085c10b0f2604f47df834103ca0b1c398876b0e02169c2728704a3534fa4650868d26564f728d3c2f312412b1636882ac844f187c60941df824a2b14af2822703bd468e68b8d151a3e467e3158484a33b1bc48f3517ba5d22ca28a7c13d1bad38a61558e28a2831bcc891513386de0e24341821505e6382cb1882aca247140c65050eda61a4bf40e981750d1a403408990a5a5d6330a806c6b5255220b4170875727660ad27e1d13709313ee6647861f19f13ea615b89209f4f54f41f44df983aa165a6bfc4b5046d2f764e08d7f10152dce646861f19b92d4617f8b4296770adc65049d593aa09c2571c68916e52a0633a8fc31b3d2956090821b04162952090c39115b60cd409094be94ab0e4457194bf065d294e5408a530c3a2952540c6210c4a2e22389c0510059084e1868bdc82f31abc42385f502f22d4407e8a8104261a3459d94fb262a445433b85ab0812254c0848dc30e26317a540c1790d5e03f45a88107108e17d42fd8b91150253ec98a91150cee16ac204895321e204246e1882d24b233026a4d4c30b9a19dc8a04b738d161a345b94b5182f217d45a88d4926da3e9c10c8df90ba53e9e6a48b8093df106c4f74d4982f217ec2fe8d1516a217d454082190ba6106c4984b5182f22cec5a88fb918be05e49b682190bea174c2048fa713d6084c92d81091c3a35227d3c2131f370bfc64e4a698ab629a276acfa705592d4659d81790bea17f42fd8d15164e08642e9840916a1327608c93c096a3041c5c8868d19821ad441687dd24652cee5c08a818bf605e454e4a698cd22a02109c10716b505e664e82b702f24db20efc21321dd05e664e82b7193a05e40ef85fd020e2e2c59d8c430a523354878882b0f2654c45f9495d971643c4416879f232e25744af829114d2347c36186f108c62c845f9938926d6060cabc4b3b820e2e2c679856307161be41798b3b164255c45148ce3072e14a466a8b5117e537be5948a4915ba09f45664de79a2e2e2c54b8bf304fa310a679c47d2901327649085f502f24fa464dc5a92a11077e0ef82b70bea077c0bc8c918b525424490485188320c346e141df8bfa17540838d171716341c9f482911922310c0ef8bf284ff387465041dfa1e220dc3dc882b0f261a341cc885126d6556c1e8827f246a077c8994c918bfa041c5c5868d02f2326c68f8c9116421bcc361957116fa28a264dc5fd020e2e2c878882b17e643d41d3951d19e633c2638c68118e1322e91b827098c303849d543df8d1a55c20bcc179056e0f7a61bc67f27e5305661b817110392e9e6868c3b170a2a4413e8bea96bf04b40014aed938247fca9143df87be07f40bc810721da27469cc940f17290f7e1ef817888034ad4588422b8ab658b20bcc1070d5e4db42fe89d1197a2e2c0bc8c4321e220b441b879f0f724fa41a98b21071e08545af417984564db42fe8107171632f40bc8cd527d232442004a698742121457691a888031004590427d84fa21420bcc22b26da17f408393e902f232f45c58a69042a3244878882d106e1e7c3dc8c4317162d7e9a68bf294d32e2c3468c1516410d4e17f868d275a3b5451481091c3a326a141c6f1174d08ae534828306a64fa40838b8b042a43c4415879304552bb63198aec8457041c5c586870baa17d45f98307074e43e419e86290456062489a858b18852bb687888370f721214257936728e606cc31c435386a631845768b5f020e08bc5c64b5f820e17f45af822f8d1a08ba1a9c687020e0a0c1a94a699bce347a38bc40d19390d4e5908b8b197a08be17f9122826b092412f835c820f45ec11786a70d8604d42fa8a69056e086498a85d31f3619d433b841b0e2e158c3788f79229e2a045be8aa906a614440834a69845e3ea438b8a69076a37ba534c22f0e2e1bc45348c8a9bdf04d48bd8def045e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26662168c88930f0b3c121493d8226233e0e9900c8c27072455b45db873224f213fd169021209fa2dcc1d31331042e08585db0c2616e40ba940f119e51f42d245db82162e522d2c2190a3715ac2e89559283e16ac09193808217261c28d85db0b4a042c2dc856b0c262b8c0bc86b116ce51f450549878a36042c2dc81df0c3a379a2edc51b021616e43098ae30bb625a40bc86b11056336451c8b268bb7077c30e8a928a37042c2dc86130a362ca492d8a9f021215ac68b94ef0875146e9f481df843a077a085c51b0216302228dc1790c2616e4085851b0bb62b7417f898724ae137461384e318621c2ca4d49878c262b8c0bc86b10b72042c28d85db15ba20ac4b48a391845176e10a81df25f5146e57181790d6220ac3f287930d5e52146128c490b4e146c28e83970caa176c31486dd18a6277c375410b82161abc0bc861315c61ac441587930fca16e44c3899d06ee15ac57181790d621abc4f489f5027a26dc30582192c2e3a124fac5a516121874505841b19a927a60bc86b110561e4c5b995310dbd26de81495a529da10ea085c9b70c2625a40bc8ae30d6220ac3c987e50b72261c4ce810b164d277e3788538821720b48cb882b14f2042c8b449b78c2633624cec21503be187466a8bf30732169a4c4c2ad056a43a4ad449878b72184c57181790d62261c5948cdd027a15ac41587e5105a465c28d947d2319261e4538125150a085437f81df0c5f0c8c65045b98c262b8c0bc86b10b7228bc31789b9105a261c8cb882b157e2e442d28a53148e15a420d918d2abe2d0a4c3c6af06ee2b8c0bc86b1106a1d144198789105a465c5948b8f16a60444a9581d3064226dc0ad86570bba07f4170805f2c2918be2dc8a2f0c262b8c0bc86b1105a465c4c389890c5e0f7c3108a3e8c5f18bc4c385b9145e184c57181790d6220b48cb898902f2187c358882b0fca20b48cb911703a6267420d8b09027a2be4084851b09ba4ada4cec82d232e445c57949899652262475f939924b607f408492910c4e27d24c3c6af0a72158c4c3861315c605e4358882b145e277c4ce85a513d2106c4d08a0b905a465c415918d277926764b4899d141628e69cc810b24b527a62dc8920930f184c57181790d6220ac4ef85b9130d277e35789e913be14e24fecdcb10ea27f2517c5b90c5e0874506cedf1242372c4fed01d2521277e3f2879313be28bc506813d0a36169c32a83970742554451c86290de21baa4dac10915f118be2dc93e88c5b27840ee8a208b7316e43098ae302f21ac441a874510561f946208e79136a16945ad8b55157e26e45ba88cd0bb62eaca9681d32a560444925862d240e18bc0ab89fd013e456a4dacabb136a54b459f4e7982f21ac44158793105a465c73c9117141e2784a9889cc9cf32b744d08d83159931065948a99972a0f7c51a49f587be27d22dcc5b90d5e2a6429c4221871e476450d85d10cee088254cc2190ac62a6460fc4190842144473c4a99871e476450d8127153125768e6950329f6174c210900e8b73184c57181790d6220b48cb86af188214e42b185b9171625745139117165116e635786130c1631041bb8ae302ea05e4358882d232e187435781790a72158c59485b928fa42f22dcd399081216e460f4c4182ea1abc29c838f0d02158c620861d2a5e313c51a93370c793106620895d92ba310a620c179144e31046c18bf09ccf39a473350418cf24102892c6f10b3920c61678830a20f0e2ca4946518ca251f25a0c6652c612cee0118b40805f129c01741e181b207820efcb3b114e077a734c6a51cd143b62af95b69f8700a48924f998d92537a7cac6f11ef13dc62d58f989ed713aca324f658d960aca7b1c2bb23293a0e34c95d08ff706e43fd4e79a39a39e2648c2e11ed52d0600e8f6483c706cc0f1402f836600ba007c2c7001d06c606b81b09667111cb0441e18366078250dd1cd1d05048688381208c27184c0ba8605056e3242309c1c71666286c30991a896674b8c594885d0c0a326a309c6050c264e62085c03d0f260bfcad5810a94372d048b649dd93ba074c9bb8b3293bb27740ee8a1a933307744cc4ebf82f24edc35b4b4196824fa43028c9093134fac4c44b4182f20adc35b882d232e3afc5a0861d2712044497b4b41838e2d0408892fc9d7f071c15b92e2968305e45a08b28936f2ca492d8b531ee226da659c05312352cee45394ba88cb08fc176826c88ab023c97c4213803e02540299378838f487c10a8213038e0dbc65982f308ca012c022964d04d9071e109921f056e2cec0e384550a1708541c786ff1c160c34742891b012a0ace15a850b05653a1658e842d0a170bb4147445591b208541c78267085a43b20e3d21f16760a1c3578215071e47640e384e708aa1b0c285928d024e31c4219904088cb085416a92ab1d09115646c838f0782115470586730a0614a437d44558ad20e3c10a91d9050e1a0c19182211d7e554c63841c79676487c357838f0d06071c9f98538838f487c1c7821523b223640a58b3b050e0adc10986af02f2071c1338323085a0ccc084930d25fa484c0ba41c791b20f042b48287042a0e3c34186ff1c16482c09386790ce6410422a8503082a1bec8ed808f0b3212640e3846528ae08fc1768e8492bb257451443238cf20c8c8d84e859c160854136923700d646e405a9632976b) (ReplayFast.packedGroup 6 0x5d6113833f056e05d219fc17904fe042c01c82270d6e20b48cb833f16aa2afc4dc8b85172204440ee868920190cfe0fe82190c3a26cc9fb8ab884ff042c13f833f038e089c0bc846528ee20ac87a8b5516862e445ce839f273d0cfe113827f0d5e1bb40ba427f844e503c113827f157e4f0c5b6427f84fe14a4085427f8d5e14ec0858039154605e4113827f0d6e20d43e782d50b4a106c5ad8b69204e2e1216ac22702e909fe5aa8227821605e434682270d6220b48cb85c104fe0cfc16a8b29038e12141a0880b17ba1bc425a859d0aca2482242c179146a4864696433f84fe1704113868d021600e419f8215090a330c49e8a34890b042c29482270682170219fc27f044e05e434686b1105a465c59482d5a22e28d213fc5c1044e05e434686b1105a203c085827f05aa071c25b834108ca330c2c7818102f21a34358882b0f2643d441687dd0f3e14546918bfb1a5a0c1c1cc8b171bb2121419f89bd0c6a03cc7bf87fa86832fec6568d0c85ab09fc2e0822702f21a3435888370f7220d43e7882d0f3e465c0858b2914f245a408482d5068228cc9e18bcc84ff09fc10a810b0072170411381790d1a1ac441b87b9105a1e7c9a68bfa84ff176c08580390b82089c0bc868d0d6220dc3dc882d232e1abc1bb8b2914f207f413f867f056e262417094730a7621bca2a8cc484ff05e434682270d6220b48cb827f1651176e2e0822702f21a34358882d0f3e15ac2ed821503be04944538a8524160c8c4db8b1702ba2c3a2edc56b0216139c01c822702f21a34358882d232e1abc1bb8b29185629e48b481fd0212300caf28ca1056e10844c482f52c7917061138c4e8b17454c9c644b782f2139c0ef8529096e34142ed8bf0896f184c20488a7024a077c1c88a731b421054a5a81fd0b82168454d4341a8aa29f216ac52905aa2a545198bf117d22edc92381dd296e2f0a16aca8f1156298213ecf7b025508be089900c844f1a340858179045e1ac44168757044e09f416a868d0c42509c490898b2666074c08994112a16063216ac22709f509f616a827d043a2834113c1790d1a1ac441b87b905aa09f410e810b0072089c416822f06820a4441590f50fba071c30f84b70c5e0cec2c5920f0ba2099c33b8ad512a6012c0848a1b01ee555431c8f7f1a0230dc6474639933230dc5e8458b821609f40e381790d1a1ac441687dd068208bc113833b081211942c59599133118be10e9315222a19dc2048953021214144678a048b17071c23289de844f0d04085868d04fa071c117833b044e278460d856526664794618434185aa09f4143810b00720874110842108321444a5a427d845e0b54085827d02f21a34358882d232e207c0bc868d0d6220b48cb86210c3e0d04524427d84fa05e434686b1105a465c11782d50216086401c858b0d1a1f048b488cf1341162e0bc82d5045e09f408582190a5200e434686b1105a465c30f8341134216e442e900d0212491a1a0d1690212491c08889f684fb05e434686b1105a465c1178add140645a2117c2d502f208bc1a081c70c5e18e413e919f0b162fe213ecc0104fa2a9a31cc17902160b541178341038e18bc2328179174e18842ed8a628c5f08741c8868d0d6220dc3dc882b21ea20b43cf86af269a18bc1488c01096f3764242919f26ce51cc3188633036625a44b38638868308bc08584b7068205e434686b1105a465c36f881e933333248cf8cc0903f1884a13945514911b7e29481790d1a1ac441b87b90c4250045269176868312dc0bc868d0d6220b48cb8341284e51546f74341896e0b540858341124112de3578377045e05e434686b1106e1ee441590f5105a465c16a810b04320adc01c898905c212dc36f8c2b28e637f236fd17b26ae2cba25bc6af0072086434686b1106e1ee4416879f269a19fc437853b06821b7a117c17905aa042c11784fb03be08741c8868d0d6220b43ee86af133a1bb460d84b704ce37dc9ce8334896f12dc0ef839115aa024450d84091bf64ad45f38c308ddb077c29d462f83be0e4433f8aa0845f08bc27dc62114d50d06273867f10ea491c6d0841b023a507c6cf8315271908be1a08c1b045e2b721a0c1790d5e0ddc085803905aa086415b898906822df457f85a50836089a1a0ceb304d21f2216ad3e925f618741a081c723460d040e382d509f6042c357853b08cb27043788bdd0182207a1a0c61d05aa13ec1a042d585aa29ec16a817908ca18bc30e89ff1b062f2a317c2d5183111962328215071e0b540e38683183243c441b87b90c3a32e43178cb510de467c65f462f83ba0f5c170899885ab119416a93e8887f191c37642d58d1a042c0bc86b1106e1ee497d861d087e14a40e386af0c1608541c789dd07ae0b8416a82b521d2322a21fc2152416229c317843e93bf28f48cf8a3089af0b9c009446588ca29ec232810b14ce05e434686b1106e1ee430e852909ae188452f44d784fa0e648bb8a8c88cb05e434686b1105a465c232861d15fa45a408491fd1c3a3222232c10b02f21a3435888370f7220b48cb86af06ee4bec4ef861d09ae4b8c2738681007205e43578a7922d207f408484551aa614a403589dd0f9241b41eb860b05c21aa423293130559135e26b83df2745277e0bc868d0d6220b48cb861d194230ac59049b797e2188c5e1499da39a3522085c10b22d9)) (q (ReplayFast.packedGroup 6 0x2fc05982fa87130becaff41218242262c5318a7f152223ac543437184ba01821b7c6c71e210d8e65286231a390b167a1906d02a640a2122ca3b198e33fc5ff88eb1a1d04863128a291a0e2fcc65e88eb19e1005600a8120838f39ec03580450669005633986c7002a0e241b79135065e096c3c1412186de00541b183890d060484ac78c7906161ab4124835d00d6050c0588b2b28e9048609091c114aa007c00a838900d602d405982f907da018437983c88243048400a8683238246dc10e82c50cda19dc1868479008a416420c85d082434fa400a8389042a0bcc914401587121a0c1b780150242563c63c81c72202159c37c8ad10b460ecc1d892971c52519caab41c7824200541b795972b1e14ec1b89238824300541b7838902422b440e38673065a09143839264838f005456b8121a382048400a836f0712295410a82f30056482c0e34121a7d22a0c00a836f27d2048429d41c787ca14ea0cec743204100561c4836f033a19cc19680150e0e06761b7819d13ea071c0ce86f906de0d8c1c486831c0e1ab4185958f07122664122835c838f067437c836f07120fb43e5819d043a071c4ae8ad3084525760ce836306de1f2c51f838904ba257410e8ad326da259cadf84d5096a202c70c4a3f871206741b786f907cd1f2e0ce836f13ea0bcc3e549f587121be41f647cb86de06740e38389066a457433b866d0d0629f42e893e8838f14a41b1419d86de1f240ce41a18d921b1400995e1147d0056009845b24ba091400a419d838e2a0c1b781c703424fa41c49371042a4c9c22a819c838f071c46c81c70712437c9f445af84ee179c13641c78a7606841b184e706de0e2434191c108ca148c947811f038e16bc8c38327165516be1b7915d13fa0c343058a9505e22cfa0e3c4330b5d06861b7836307121f2cac7830b0d5a06842959239133251b20d0c7cb06160d8c3568683165631e40d0958f0416071c392811f0a75071e1c490df2b1e0d8c8f481c712c91f2e3e589f506c60dbc34f91cf06e309741b849f586c60dbc34f91cf0a560e2419a891b003e1d249a98b0f23a210e23e5c53b0f9647041c4836f15fa082c10d89f507ee087412e84d1151d2bf658b87cb05e247041b7838922ba2cfc33b8afd0ba2182a59fd15d04e60c341214b17a3820dbc1b18389086614ec2d7c5af11920c3c18691ae8f9714ec1b7836307121f2c19a82c504162c5c1c48335043647041c4832f086652fa3e5c36f167e0c34193826d0f962cfc09391c1297e10cc1b14b3f823e049c8e0836f06c60e2419691b718e2082c58bc60b15292c3e4db8f7495fb4724a664af98a823d5a512ca2502aa3eea467c8cf1e1d13c68b184f100592b5676c8ef320012aee0148428957341e47a9815320652ade4ef902a9543134438584b3093e023426c436386de0d8a54dcf271e1d280ea918fa6919f40dc221903286c7233c1c4836314060be44ae83710a712a5613a87cb94e201821b1c8cf06c6158c3e5915d0ce6374a3e5c8cf06c6158c3e58a9504ea1c2c9328dd2952b1be41c4824507d91f2e1b183890df21f2a549c21d27d10d8e29c8363119d277e4ef8c8093eb52fc4fa4a1d943a144a547c96726d92a362b4849e950b158c8954a81a18a42f42418fac87cb1bdc8e883e486e30e241b886f707d929f6029905894c3014c214499d933a41a252fc48d274d233e467853694a72a0c9f44a3f894211c251cc029003e04aa517c91b0669288e2829426943726dc1d491bf09b12836259839c8ae33194631857118ed0f967e683e48c333d5c79a86191ebd282e123940492cf259c505844708823cea505cf43088642f2501ce7b00d6049c19a495d8df23e2a232c511082a11923b2c1e51ec6580a1b1c95d06c51d863b2876086c70d8c7ba49ff8a1e38221b1d1d106c626dc21e495d87120dc437b895c8b5f19dc2d785b113eb370c19749e99cfa32624f0c55b175d277e63f8c84937b1304652476199a234442c087608ecb51443b28760936f030c6f9499d8886419a4ccc32d065e014488f498980a64464014812a86c748e4350830b2b1e1bdc1b8838906c60ecc1258e2292cf431479f844521712576361912312ba140c490495d983e483a4a9d20f044624f66598334919f2a0c1b886f7071236441f648ab8d3a0dcc9ff486f8d8a15846c7481f9b3e52f48fb40e190ea106c540404da52221d420d856929de4de4026884d2c2e026405b80e108e6452a407cf950d4e156c7238b57097211bc5d787fb805205da36fc42d163a0b34989417399fa380c2348173005918e621691d7248252bc0f6958d29224d8a317ca652c7609ea309c163075d176e7bf8b108b831bc460a44fd8b3e13f49e244b7988a4c3a107c20f1ae1121620d8ab0889320cc3bc844888cb410419743418c3a2d8a19fc3c11d410b562d488c884ff074c31641219446229c20c8120845f4a446e58227824604746cf4221a4825374a57410b844e042c5ca4175856e08644c4410b844e503c0ba827f044e042c01c8221042a0b545aa861f137233cc5b481d313fa40340898b6c844305d4085803905aa086413f822716aa2afc4dc8cf30222233a0bac175044e503a0bac22704fe042c01c8175038e085416a8b55044226e45c28b9116da0774344822e8443473410a803923b225741108421083252fca3a95eb1ae1) (q (ReplayFast.packedGroup 6 0x82c50e411b843a0c8c341838f13124fcc1fe811b1c160c3437f821511b20d9451780450c160e2208dc99d02350ff600a88d914490d961c789fd12a50ce636b87a9005a101c1fe8338866703141de8e748647014c57842458d9e202210ec6c313121a0c51f86a5148608742af897109de380c4d281c3017e10fa10ec683043a0e3c4c493f300a6091400a821d071e2624143821506ca014c191833302121d1a521c683043a0e3c4c493f3042a27f429d4a3f802a1a0c10e838f13124fcc1b28a2580a62342197d0ed09de16cc9c6421d80a60cbc10e8164865f0cbc0298164865f28944c489fd06ca014c29d8565138247941cb832e944b2a344c44a238492290c035487985be28fa428d3070c8d0cae058806a845713bc36b8a3f164637820cec19d1f6608aa034c069061628941ae832b1331046e37f81091c160e3c10a88d900a60054295812710f2214408d4327808a1a94193881c931332840298a832a41046e185830d0c16046a2c5c4f30b15253e7c48fc70005242690b8f0a8dcf21041fd85b28147028c8ef86e691eb014ca9048d197fe31545cd8cdf0fd2343a3a3ca3b17fe1d1c62a487990f223d446889091ade253a3a3cb9b1ade33fa1adcaa903861ba2029c01500a6236408542eb9df23f3c78d8151202103ee286874680a74fa410e801513120d9486f830b1b9e2b6c36b892113fa0bac02985d10cea19a42d58099144a08f451f835b19d6154a029d3e9043a26241b28dcf124227f4029830b15b604ac07a82eb002a03ec2e19501298e2d849f040fba7d208744c483651b9e24844fe805306162b6c09580fb0812042486f86cb020e1a0c33d86850d6220b43ee8a2285d74fa410e892113fa262486f86d114fa17443578e670a6d02669bc804b05d6026424c80b726a929f69f489890d5e248410e83651b9e0c2c35389fd21be1b2c3688adb0d0629f4733821d151b27f429b4a558d4a14da521d4c706b128961858adb06ba4b045124a3fa6c2154a512c30b06b200546e7929d06ba4b341364a1dabbe144c1fe85b293eb10542028a8d05d6353a0b9cee502e506b60d6816e93cf2fcc3128a62933b15748f24989802a042a4bec1d3031923de47b897d1485261e78f815120291c5e38b936c92eb37fc6cb496592ea259410e806906e600540858c551a5e2e6c1d0838126ae21243dc8af12a420f441e982e103a610b451d4975913a259600a810b00d20dcc991495d8c4a2a9a462c2651189246e77e80c4921f054c81848b98186090a448c511131111963548536866b08540b2432f97fe28ec5cd8cc7112233fa196ca2515363c12187d5430711047e9d78625152101a60348a83061d01a600a8069071e047a187c069071e4fa20e3d38b093d06769f88ebb25b901ee8a2880d0aa501a603d8a8300d2382c9f44069865a01a403d86731cad01ee03d8643002a042c1e0846482370e24137895d038d01ee03d806902360cb418788b9065d01ee0ce832d061e01a400a833514aa02f405d810b0c9201ea19ac11b065a0c3c0348567066a53b429b433582360cb418788b900d10c3e37a88aa833b046c303890f066a098c00a810b1dfe0c3c0a583c10339243e0348607023622e6092853682370cb4034856711722b6c197820b0436046c2198a55229a545a45cc069065a243c186852d002a10cc52a80b1038e22e472c810b00f5243e00a832d0a5a1814034843314aa042c4b246ed81864dd2196c0690dda2954a8c856d065901ee423807d00f60f044ba8eff13cd1bb60158069121e24f43768f7127d11bb6034890f005624f448d8a530dd925ae664933d198524f610a8e84923710cc48780690ada246c1fb8aa109311bb6376860a921f243c00a891d82165482196c2870659246e03e83ff14a9243e5418ca091ef2fbc61f8399170d2186430890e91071a4c37093e5108921865a583a7166e2e923c1d61b05591d0e4b594ab073e0e8459a438984ee261c139432d923a220a193c0bf01660e2208fc10b15e101a608f81c700d20c9c5178215023e071c0348327152628ba193c11f038e48dc0719541023e071c3a180e5246e0c9c196832f043a1e0a193c11f038e02dc00a947f0cda02c403494bf0e86158c1938c5929de29ca193c11f038e039400a947f246e1d0c2978511064e1e0c5d1810b19ca11923c1c51114e6158c8ed859c823f047c01280bd003200843c1812b0e8614a421b411f823e218437f82151236007c3a188f70a5a1bd4455843a91ef1bfc10a893d1c1619cc4a9801507821d0c29b899d196223dc292906e933b246c02583c10d9e166c25088e320de23de52c862311e32da465383a71789238e292853690c3294c43048bd8d8a3b4a430c11f002a0f049f4821d127a2e8c321810b08cb3bfc1c090b4823f047c3a180150a5e1bfc29495a50782042c77f906e823f1d0c2b1811f066a287410e84651941047e2888127023e4fa410e8d9f0ba11d0e00a8743016223c40e3878310c23ae48378f25117a238c74788f68f073ae49154743933a1d0c285895319411d0e4ce86ff1c160c346e182150e861bfc28789f50a56382c187814b07fe3a4c3c149f59c1619cc00a86fb08c526764ce8a530a7526765498335065a4fa4428c67710a217424aec0b504851f2e06190d08f071d847924743838e48dc383c0e3056911e64ce8f1c87cb) (ReplayFast.packedGroup 6 0xd4c15648d18852298495d48cb8ada024c9904839812e0e4c2b68e1d10720692455c70b1ded229e444810a913b082410b8da307492226029883b82f220ea235c66b08d50f2693583c890b322241f3483b900e1a3454f86b7105a3874084861d012e2ca45a39250907303dca6a48278cce4cc2404d01b0451201e2da8ca087f713a4198409d87f602748d946ff82c63b0a346c10b02f2014c30e86ff100e1a3440485690d0244b431ec5b50c79202659485b525fa4eb4661468d901218949da87fb14ae1a34a95480d94fe0ce44c548098c4a292237fc61d00a62ca48ba882d232e1bfa403c5b500a62c7c311879b03fa4e645b447ff80a220e409447fb86022d423f5c82d106e465c3cf87b90c5d0a1e14382b28f8b09042d947bd82320c842df918a8f531e548cb85bb14f11e6e1918ca08e8f271c57246ff946a1b7e88b8b948daf0be41788edd018901ee2b0807a8047007401146998df2552a054c46101821b0c1e08241107602a412791dd0f910dfe029837e8b4f1a642d345db80a6209a011c02319dd14d634887fe8a371fec9d3450b8d4a4d4a242c1a901ee53821b7cca326a50cc6880856708d6246a0cec56309d20cc40ce836e88db587c20243fd871a4282191cfa9012103ee36288a109d252e2048c6af0122121419189210a160e4cad086c30a36108420c94bd0d4e05e433f85110a0e19ec2d685c31b3e0acc07d923702860cb2191c3fd090a0c8c35786fb0a1624841c98eef08da144428d446d8ad60e4c5be886f08da004c9358be50789142e35783fd0a7513f637886e51a66479a1fec3fd090a24841c98eef0a3614a4a3e44d7819e234a1fec05307f91216498868900a63814401952d0f890a1e025828688d32cbca968c0088c7138caaf443f97a2381419c88028803030c3cd42278cea089caf243fd97a24f0c70242d78842106440f409d813a0b5a1fdc567071a3b1a1dad4a10fd50c8e8d3832286df0cc455843678c0a5752191c09106460e3449082ad056a0da491b8353a55609b2191c09112420e2c15682b5255634ec1b4826c800f0ed4aee800685af159c1a98c2c81d7156c8f24091812224145ca409185ae05e433f8921021602442b5912d24f209e434686b3105a1e7c3e28f851f810246048868d00a605e4359882d0fba381493380531c0a2f441b7840909fa1742048c92102160244965815d02f21a34359882d0f3e014c93c827906461f12048c92105ae3f0c085839310de2bfc1b385d10ac250aca8f80eb012243da1c8c2f305cd0e3e0298a4086e730ccae9436f97a24ad47dc43678b5a367c048951e86cb1004580433982323e349a586b0866b29fcab9898a86631fd45da42d78d5e0b5c29d82d7021624841c5805302f219fc12287c119e61ac441691970fba0cc48b4831d268e2db2198c5db16010b5e085892100a605e419883350d6e0b5ca408a99120a187c17f952b13ed0b5e93c943f0de620cc3bc882d0f3e09e4179838b051e507c20482d707d20e5c465433593422bcc58c8ae90d6e13040ea92a486630bcc15b838b0cfe2a14122952708da190c26b432f8dae0ad2193cc8f0c4e2a1a192c1e50e450c8e6b58385060e2afa16bcbc517d643945dc42878f06026c05a828e84fb33ac94c8132848b1be445e421b8436298a11ec3fb04390816a3383bb130907a6102922f03d108ae25a86ea843b07c45c141df8d32077a10dc6271789085636181f905ad083e33b88068417042402641df8f7a4542026c485009904ae2b194ee82433dfca134069877205da029c0690242014c1b988ab0d8e1b44377852b12ca0c2c12093b906ce266442c91e880a7014c0348323056e4c8a090c06902420dcc455869d0da21bbc4b2830b04824ee48c7812781ea5362090c06900a6049c00a805311a2014c0908069024f227446c8164824323d403489650d861bc46588053113a059208dc04f056501a608d8a831b32046c03481df131101a6090820f12ca082c10a811b024e1a7c1b9806915061a0c10d824b02560dbc897412182362a0c105820f12ca0c2c10a88d9024e1a7c1b98069047a005429695e30456048210ac11b0a56049a105c20f12ca0c2c46c811b06e6049c2968a8313121a0c8c78dcf0d961b5c105821b1e223b1419c420f8236049c295820f1ece085446c8989150614b4295868306160cbc09042158236049c295820f15061b0c34f8683042a086c13e42158236049c1b9852b041e1bbc51c87330d86085423187490489085608d812706e614ac1078f670dde1b0c34f8a83002a1a0c193827c841f046c1b986ff14a5049e08d8a831b322624093811b03bf2d144b241278236049c46c8a52824f049c299896502362a0c36189890dde32c49f4412792ca046c34d8015041e077c08d85091506224409389890dde1b0c2b484630d361a0c28183250cf627d460e8098841f1a6c37780b91039077e4c4856902360dcc54191c3243a08720e4d467224105fe8b2917c8237014c08d83910662077c0e48989023615b434186c30d4a0c8c10a893d050e10b436f801d0056083c285826709de530c530817e83bf046c1c8805303be0cc64b288d921be0592186c80d08d2526a0efc1c902360e444c486830a69072602989890236077c45381250392354c1c88f6b066a52d208dc11b12ca23641914141828236a4a86421d8662)))) (q (q (ReplayFast.packedGroup 6 0x32144e3852b16b6319c1d38d12927b1fa46428301073e0774a258117127a317a4fbc5a90c061a7450547e98fd22ee24e9c11726922ec23f4c93118e6014c57483010d361bbc9b687bf0c122d6c8f18c090fd20e64633944b0a56045c62f49c7938e3214408936c938f271c4988c7313a630244efcfdb27d1271e4988c73138e4db44fb8c850f7e1bdc4ef49f78d8628aa4efcc0913a7077449ec93d0a56319a4e3c93118e627ac0ea81112a6a09ec636878f0eb613a42ae86c513d64dc425b8c08927b55ec7d749318a5a319c498852f18bd24c60298f8715d122460298ae88f7b1f748cb87bc90f304444e948118dde1efa317d5691f2a2044062432b80320caa316c34306ed08963dc87910f4e18ba108c225042200b22b8c67b03e2040cac6448d857649fa0a0c141035109fe31681d504fe30ea08dc055023511e625195e488d33cf47a085411e25113e38595d928fa12621fdc3c100250dc65fa843686cf178c73e4355891a1b621a8cdbd0b390d3e36183c10026113c39542f5880a4e9a12ec01b157508e67ec8f2302a24062110c43d087602dc05241b18c1603f483641a5949210ea04dc09b034a14e43778f02834b026c4f4853882835254ad9409b8136020c29c85330d4206947818a430c0e1b3c43c8141024e19dc0c4940508624c020a0cf030d9e181c35089f70106144c6078a57126200a41898fb302824a7413a947b246e22fc05b9422834b020c04d8539087a030c06083c513f9026e120853927d227a429c86a103621b043688221048214e40d886a10d821b3c0d284d1013608e48af89671526277a11cc5390d421b0436786d10c95026e29c85330d421344041867d04721fd4448896704ba271c04d84690749026e162827705ea026c1b389dd1662054c79485bd1e7509761aa857113ba431c85d8f250b7a03d41d29086847309742688afd06e106c6299825704a2092c1fd893d072606c415a8195259506c611c8083048214e40d2825704a20fec49e811d024600b40c084d105221a8433e915f0c86277c23c8cf516560d441a7906f20563c941e681b10dba30d249ec533072615ac325cc0524550fee12b8241145e0fea234c4e901210fee29c867d08760d44915425d938e48aa0d2c5390d4208e412e86c1034a0fea110c24f049248a20d2c5330d9e14e4350867d08d2048c08e915f005a08841d481a488d3025c11a43fb8a662894120843a86e30d542b88f4102aa3fe212ec24104a2092c2168a2f0a66092c12b82390ad2097449e8b1684bb0904128824b085a289429c86a10cfa08e412e4367a0ba3e448338c5b20d10d563b0906a84bb10742838091005907ae25a864a81230c4c8ac408395ae3f6c29b836906aa2b5c546808306ce02440f58e7b016e10f20f5c36901062a3456b8ee906aa158c54d83670122097410f827506e20fecaa78a2f03d50dc633f8b132a1102462b18b2301222cd44bb841b246e447212eccdb020e0da40fe821f04ba172456881eb02120dc43588397105a465c1908b2926fe11a259ac67f06d209b40488dcb16270f8416c435596262b5a041cad706aa095c12482411fb648dc29b80831fb62b6c578435595ae3f6c29b8ad71fb619fc1b485390df22a6c1aa838d22060fea1aac241145e0d5256dc0910b8f106c2e9435595ae3f6c29b824104722b5c1b48b130256158c54681071646087c125884d297a171c1aa8ada96474a440484b1780ae2132546cad706d22c4c54d8a8c96273f6c29c4b0f82a6377a4fac66b13e92bfe3678e9895b73d0c81481511ff50d8e3cd836295af0da456d86f915ad2bf6a3e896695b72b6c29c4ae5820e43ea4efc64313be15c48644adb86d21bdc56bce9d27d12b4e03592bd1c750c3630186c0834b0e4c04b949d061a0694a1d840490a3214464c4187830e41140c38ea71f952aa62b991711efd2a9e362855f26e12a865508df488ab490422a81c6954345bc7bf4a398d5a28e254dc21924f24aac6744a9990724902234c4691479151e1898546952b1a8437a86c0952756b4b0e843a95231bd43df4a8f840a5532546c6f90f7e2bc2003c6f3000d1bfe08c8dad0dfd0d9e7748366950b18142d48f712a0d0d9ea0684bb06ce0bc43244367848216a4355867f0c0a5034aae94cb21d60d9a541cbad28fa451a113c5c3044d13ee27d8c4e94fb1a8430186c12682495436385a90cfa0904a6583f718d1295e350852b11a627dc114959b279d107e20b841f2979049e355812694a7455c0c941c7838e1342524c7f529d9290e35082410c0e0d5ca5182d90be614942e58148934b058c58942738482014c4d28e5d2b6609ca51fc6f71d3928e6189950e945f1fd421d4a258fea3daa504c56b02462824af24a1d85e605924fed4a328410ece1c683b307cd0fee37c8ad10b46532417883b307f6027243cc6c5048221e4a72855313ef1a8433e89f58cea19e46c549c7a9ca4b2a43cc24127720d5c7288879031126f612b835c934b0c4c07a8970933b1c2ca67849e8e1b1b3c38649999a1e26f4641498983f21e0a4b8c241277125960288228824f049c9dc4953a6762ca23a5c74b05f5151e2798546927b02544264931a9da0e92102cf950d4e081248dc26904c610b2207c411081e3032482c019004a10a4a8a48f58b6a4c3246cc2092b1a46ac1d248d3804e0c4411c94d886a7) (q (ReplayFast.packedGroup 6 0x6de0ec8b14834f012c07b8195025105b62b68393012e069c58e41678056007c11441498bee2cb2077cf4d121e41d206fce4705be2612065c0b505a65832042c525280500fe2608486806312c41ff93a52b8e3a2c52f899c805f417c01780311e5600fc80f814f2a863f9201fc72700623cac01780df2b5e425c7f2802f257a424401f9047030648dc0358f9d003e032c04290931cbe39842928149029603044fa8e2c81bf00c4795802f2a8500c602f81551fae3f9407a80310a4a2a2c0a48127018210f2058c053025901ee23a879a8063017c84b81551fca3f5c07a80d100f63e7401880b1061628ac848852529ca411c0c280850e16424a058c05f02aa3f947eb80f5151501ee02f81551fca3f5c07a80d100b202c454581c1208e071484780bf009601dc84b81b301ea0cdc188830b297a0514094818100f6037c84582c306f603bc5ea854107fe424a077c37b00e2059c1bd807102da06dc900959481bf4d9414440b19fae03fc98d4037827a26a2017caa7212a425c017859120bd00be5539095212e129c01b802f21260ffc0588f9d01ba037c795908d057e03bc84d87d70c761c6c24881e28163425c5539095094e02c4394877301de42340718a928163425c01b802f21260ffc05882a71e56038c846905f057e0ae484d908b0c7611d489b92892536157c83f8fe52bce07b438942a7a0be0a9c0aa8fe4854f017c0598366805f2a9c84a84a7016600bc3eb87d50e3646ec39082a7211a037c0718f9d20be11ec94d8fe506cf29bc7eb42a7954e425472f8e61057a0afc15c908f2136422c1538f9d08f64a2483f81ed084a424402a83670f62417a212c45d117614f42a081812502411a1b3c0b701620fdc0168439225217a4a5042a7a1162a9c84a80dd1e560d9c84c8fb120fe0a9c89f4367a1362a9c84a80ad03c70034848402f805e2a9c84a80c7098a11ec7ce80df1d2a423201bcaa7212a425c25380371f3a037406f908d01de3cac02c8aa7212a129c06387d30b063f5c393904681df00bc5538e95212900de5539095212e129c01780c7016e01bc01b901f00b606f43e387350fa61dd42628475090611ec8489093227214f42c385151a9500de82f806f154e425484b84a7005e02d401b851501de078c02c80011e56038c846870b2126135c148829d052a41fc6b3908a81df00bc5539095018e02dc3e984c50906352c8484037a12e06cc0378aa7212a129c01780c7006e1f1ca2c87d30a7a131423a847b01dd00de0178525122100be5539095016e397c730802f2132111c2208f2b2122038c06e83f71a9642347ce905f08721454292851f212e16440d9901f00b60d9c15f909b006e17b21b3caa7212a129c03780c70e1e516423a847b0a7a03be89c9092806f0ae45a0908a805f2a9c84a80b7006e02b41b385e30a2a14942cd8dff203e425c07180dd08ee3e7c02d908d1f3a417c41f871f0ff2078c01782b90db603bc8454037816e426c84b84252122352c292901f00b606f47eb8aa7212a12a406380e301ba42347ce905f057e01bc9588036884b425c55390950952031c2218f2b01c603748468f9d20be120c41f8591099100de024883f08ea11ec84983f9006e10942888fe4907f4a24131907e806f20fc01b85c920fd2a9e0728a939e56417c0598fd702aa3f94537c52515bd20fe213911908ea1ec694d8fe48b373cac84a8443222242422a7cdc71b8a1b6213cc67f2205069e0d3827926bd14c6995888e892f08641914465820e20fa216c42d28d6475a202cf7118d232ea1c8c69d08c90b9e15b821905ce174c1c8803928f90e4633f828b04320b9c2e994fb0db2125c15942e785ce0adc2d585c307221594a8843918c120e4401c85388723182414585030a750b9e10c8dcb0c120a2c33f853b21fa00e429b428b8d8619bc36286cb056e086498a86430ba202a4009828b045f0ad413482670f9102a633986670d860e441738461078202a413387b0842319fc04b8211220a19bc7cc93188423522c53786c71c3a0e4c69080f700f2025c33f822f0422105c908949d080a4d3c727422f9c3a0e4c69080f70b3610b416683931a4201e470e80f7197608bc53786c7012e19fc0b8931309de153c0e4853094df0e4c69080790cd608642168a6f02e22a4c2338c6a952715b42a84a6fa9160e4c6908e1d01ee166e8d980b301824d3ca57859b14dd2a369a791b494df1364a574a538222445c0ea8a5294b30da474e4a57a64e4d741d24a43a3fa229c5de4a2f9dfe229c52c47bb8aca1bc4331865d0aa6391c37481c305be11fea33954c87e3014c594408587e211fc73187bb010928ae28894d494172d9c59449fd803a573a4f5c6af020e22241bb483b973620ec5c549c78c1603f47fd4915871a19fc36186f3220522460fe9042890f22442438179190522462438c8300a62ba45dc8301268a121c0298ae926da22444f58c83122a0c8c5c0822f18be4cac9a1493d853e0f5a448c891090e320c49e879b18ba188c3138c7b043229ba49ed5c118f606042438c8302f224f40268109111e2ee249ec487190605e419c8c5e861b1a7418644879122121c5dc49318d260cf4a5291788fd30bfc1d0944a890f24c4180867d18e624f460486f70fd2317c08b93c11f2609ec636878f07fa1d6c5bd89eb14de07545538193090e31723f4c3010fd2) (ReplayFast.packedGroup 6 0x519c075803100a64d7429b93a717cd03ae294870b1b2d00c60408607010255a437891f90c8200c4893954d28ce27842ad852d0cfa3bc435180690d8a1ccc07594910b820d0c1a840eb810200c4893855b23f21904aa694672ad20702018c0810de2552c2ad8ef1038600c42aa4081810255340ce885081bf28c42fc8a288103014c115954d033a05c403491270d8a02047ca86a7022a2a3c00880df14d2031407280eb0a6e1a0427492cb1b2e2ac473885710c5a312a040c08104560b74aa6819d0c8d0206029806906ee08ac0b8954d224e156c169860b15f602040958d971562004424588bf17fa09b2169c22b2a9a06745b282d2810302cc57d8d9701022ac2169c05300d20ddc115954d033a449c00882d329fa0312169c1712a9a156c06f866b0aa2505c50c8afa8457156c4058e470cd656b42a8419d8ab612c425a8ba882e305c4aa686f1045613340ce866b2b4e0b4c37581c302650b4eaa6822b0ab613340ce866b0aa2505c4288053224e08140b8897700d234dc32382dd15f60ddc212826c845705c4aa6822b1c8e12d40ce422baa9a156c335855100a61fd49d3419d81be191c72341718de2156c0b8866b2b4e065c413417181be13f204ecf7d132101a604e80690de2156caa68171033a0dbc37583b9187247fc1b3419d82e2553404e855b033a02cc8ff81c186ce27820cec1712a9a027403491270ab62d2461c95d326d219ac2a895a7033a02fc0998367282e4adc57d419d813a449c5a4864682e35534378817119c6261437582d301ce07020b8c171224e0edc1c6809d0de20ee45f68069187200548ff8c3d2a9a4d749d34171aa9a01a404e8c3901ce2b446cb8be706ea14da04ec0691dd21bc42ad80c3016e0304aa684b1099a08ac25a809d16ad01a689386f10ab61b141c58d8f08fa05c403484830aa20bbc7b9941d00a6067457d42ef82e2449c241846e82e305c4351897506f505c62ad84910aa2449caab847d02e20bbc1db838b0de23ba42358bed193e0054a338a6929221b145ed868114ad1246893955708fa05c417783b71dd211ac00a86c50cc619ac277837088d7156c2358d7e8907156c3dd912c88df156c378847d00d215441c5846f005205dc05986991692280a034c66b09ee01a4374447d87161bc42ad95a70aaa0dbc27a90ff0c750bbe3788ce304560bba23dd3ef22a111de6e5832288a748dcae5442589d2154c55893d326dd0dee34d8a5486cf146c5e043658ba6451c2d58c68868b0d140a54331a32648cc2068c6685c328dc50b845313f10b7ea7185cc858716ac2e842a18cfe442a11bcb97056107b60298abe83c72ef45af41d782260444559409d846e02740e0c66b066106de91b8140821f05e459481c1159a01fc58081b71622138442e82a7021e26840b181d70d6620b43cf87ef1aae185430883831f920e5c9d08abe83af070456681b7162201fc580847d11d62c620e0ca0b03822cbc0bc9175105643d40db8b112bd2501c58c8b09007244dc0eb41c1965e05e48ba882d0fba2ca4971807f160206dc5748365081a2bcc108860d0381075e9718b2f159a06dc33f90f9072e0e7c0098add03ae446c86b81c083af4b8c33f90fd0df234620e5c211092d07065978687159a06dc588807f160226840b18d570fe21fdc41787a70d6649a416141b7a5c606dc0e08322836f2b340db8abf060e042c0bc8b2903962cbc8ba83a7105a3ef487d41cb9652157c971867f225a2d9a0dbc1791652157c971867f054e26845b381cb1632075c597810f0d4e44b40db8adc83af072c58c807f02f21adc41682a7134220d43e787570abe07546ee8b091c0605743e0818c83972ca403f8acd02f21adc41682a713422d9c41b87b90fba1e7c2af92e30d8a14f433f8b01115e22c42c7912b15ba078c5978d192c6e241c1cf86310c66183c0eb81cb070634a4a2c41e3822a07b46bb41c18432290203fce0525c60a9c03f82a1165215a434086c516ce44ac0e0407f854214a4565817900fe4b94358407f96220134084841b134215a4512937900fe078c0c842a1809a042420d8179134215a458c8a2503aa1adc416875727ce064c0ae807f25964de20e0cadd03822cbc4d08529161249ec56641ed83a626820e0c9a103a6070458c81ed0a522c2433586690d4e2afc4538b210836542495b85f5136907b60e08b1908fa043c35a88370f7226aa0f1c163159907064d0810f03b2070458486a515d206dc2fe85fb0bea2c8464d8b2683830f2c08790f3106e1ee41e983972742042a087c475115e22c436d86cf0de21bcc58c8add03da078c19b81070d6e20b441a88370eae1f3c3dc81c1134207648c288ef0b2e0f5c0df82bd094e036c922872d255e027c3b48721075e043c2b78b1109d212dc10592e2821f07642c691a102c6043c6af82a1010d07060e081ec8587041c55f41ed83da0a9e59492e304222d9a0f6cb01134207b48d68b0883db1b6c36786f30de22c640f689a115ba13bc0bc86b7105a1d5c3e084b683db2b744d081d9115e22c4588810b066e041c35b88ef105a20d441b87570fba1f3c3dc836524fa46141eb8409097a129c06d8575057a1284922807f013e184c0c741e38de6042a0e0c6ef165a07049be89ef164107063778b2d0de22c643798add03ba1adc41a87cf0b2e12f441b87b907ae0b84594863916cd))) (q (ReplayFast.packedGroup 6 0x46c13081350236012c29582a1009e098405880a90ad61ab403b804b0072014c551889d0d022caa09ac23d016303f4058411b80960a8427386810d5a01dc023804f026902a6027804b054214ac03b86ad09ce1a04054811b026b47dc201821c82371ab4294804704be09841e180b1020e4bfa023c6c3008e1f22054c04f002a02a4079c6c714b102a602582a100ee1ab4273868123ee08f47bb80a881633acc12f83788153139c28986cf14b1013e0258217048201dc02780a901e6008408d80b1086a1a04356807702860d842b48a3907b214a402584e701ee008401c85031c7e07c429586fb0ad2012c0b983bb26f2023c199411b80ee013c8fb86810d5a012c27381f1015200e4079824102860d842b48a39026a00841508513041e046c9408cfd25a23baa09ac11d1c3903ce02780a90ad201dc63885291d8902a61508ca0809f1b1402580770d5a10cc21a91372606149409a87c9068e39aa025c04b009e14ac946879b2a41013e28680390152013c15a923713a9013e01c8eef05421a04117923725a2013c36c87c924ca0d1c009404f81e60a84968804f00ee012c35684e70d021b1c71f92c7084e050c2a3809700ee1b1c8fb86ad1b2e17ac9408360845f139c05480f30a520a8435686811c620b349898e310cde1b147b292ab290e210489b9591093902a602582a10072139c14386c90a2608bc19b82d70d864b4400984610b9602a216bc29107960bcc15682b5255648dc1f583e308ae123415d870322610a1e079803900960a842958eef050e0ab41b1807723ee178435684e70d024a346a992c704ce28e2143c0391dde03cc03b91f70bc2139c34093e3054214ac025811b18e2354c1b141e984ce0d6208dc6ad0286536c1b040f3854214ac30580f30072139c02582a11aa6135c295852501fa0cb2079c04b09ce046c28986c901e5046e02582a10a5601dc0f480fd023507a635686810dce47da08dc03909ce1b241bc85130092135a079c04b054201dc356803909ce1a048fb86e72bca2cac16b404b807203cc00e804a81e70a8403b86ad09ce1a0407991f7050e046c0fa87c482370a1c079803909ae14440f4807723ee0a842d9843509ce1a042ef80391dde00b408e80f70a52046c506827082371ab401c84e70d02143c7458499023507a629286ad00ee03cc8fb82870072135c28882a10a560cdc27382910d0216c40fc8dff02d244349b6860b01fa233c0f4830b157107a679a8f2f0c3207a2185c44302a641f2143c0f300ee100c8fb40f38a4a00e426b8511066e14541f18459075a010402d828700560fbc159926f242a0df490280f30e721c040f281e707d64aac2284287850e1f243628169226e004c91f834724ca115a143c3ad0f921b1419b85150baa44dc009834724920fac932837d03ca115c15d8708816347dc25180b08237046c14342e183f238c2109c56904250a86292807709ce0a2c150821905c22c8c923852b2a410b8603b828b0a5200e410c82e10a561ab427386810a1e4bc46c785d304aa0da413383610df62b141dd931285c301dc14591f70b5a00e4273821905c2108418585130097012c159430b8a561b3c2b4819d2a410b8603b84e705160a848fb85ab00720864777881f0a52050c51c84d70a560b8412885d315b6171c288899909a21dba170c21906a50b5e2d9821d023700744c440778cee01dc98c811a830b0614170411b86160c441898077194215a4a8a8051251a00b409483ff293901de08d8311062613d403b802d082a19cc16b8ca089eb14a408d85110a1a13d47b58ec5297913d618883130236537401c85110a1a06a429584e71ede0acc10c84d109ea26640c3880289eb0c2c17e84f482370c4401c811a80a300e427380951aa6014415944f780c21bea27ac1070f361adc0fe926d163d135e91b870700d513366378aeb177631d443c89ec81631444058417380a64f4c0b9842489934c8ca90821115e1131652184b79b6a36dc36c4345a87a0d1433d44b1a072296c65b449780ba570a0ebc1d7135a045c4c64491887610f401588b8891f335c5eb839f1841120e524843689032fdc2318b248133289404c447b80a62c620efd2a308f6150c0ef403793ae075401b447fa02e3c840a88fd486ef014c1bb447d86da014c295809a88df0dac3e4446b8ace46221dcc7af0cb50dfe3628a8c86df0e4ca49434581fe0d120b5c1b502d50d9e2af95288047009c0114351821e2cb2023c04714450d0e3bb8a3a85eb17c41bf40fb8d0203ea177c25f118905ce2af817285bb046424042d382224f9a141cd130cb2518a119c1070d6d08ae926827b038307f408493251645067610c82e7064505c619c8cb682570db453e41158da21b3c3a540eb82a23d0a040c6bf1fed01a6697839f18a900c607580690062365c558848b2a9900c6034808123f219043788ef1224e00c4ad381c308fd00c601884ef0a6d01a608a803100d2203c48e4115810247e432091270ab6467408a86790aa23bf4a3393a4822b03ac04086a3224e4674034811502560814247823282570454040919d01d647e432086f11de255a435191270d8a278417a81c30daa2fb208ac0311b2e2f9c29b40eb80a603ac095812d09d20452095c0eb006201a4141811509d214da08ac0810de23bc435180692c8a569a075c08123f219048938f952a9a) (q (ReplayFast.packedGroup 6 0x1c4037884b0252221a0b9d2df242905ae33e88bd00e201bc08b8daf066221943f1875d1af1051e2b29370828701c4037885b122e04a60bf8d78824b02c44bd852f002a04a444f4123802a14bc091889f024a04a642f8111026a236a092c0150a5e0a44094412385220054296852f0cfa048c0a1884f22360e342b381b70249050e296801502460a442978117026a214c094c38d0ace06dc72b812580e6485418484508247048c3ac91550fbe049408c92e6824b45f4451412380e201bc089819081630494058897b00a604a40a188b100ea01c40a3854b0caa439c2a4806f02d614cc49f8c3d1dd2048c431416b80ea01cc29589350a16236c31492d90f461eb430d892a828f1fc43fb87d10f4e4b648e88969028e237429588da828f138c2b79190828701c403a80731aae13fc6d787f308121eb40638113109e0e340a1889b0ada382459486c30c3a22d4454932d268225a20a1c07500e213fc20688988253229409489370a56249c08b88df026b372496c4129914a1bdc03880730252249c48988df25b245ac3d087a30f4a07f48aa877f0eb609ec169810910ca04d494889450c3a250a09ac56b00ea01bc48c84c109121024ac286710a2504a67c388de824b02c44ac8941024a24e4271807100ea014c2a58b190fee1e9c96c8bea824b00542958b19196e031e08b8dae816302c4063897a8247294c46140c78dee19f4362806d12fe255447680c7119a014c091892f0a56020a091c07100de22c496c83fd0f4a35ec43940c780e201cc18383a7070e1e843d3915510921f3449d80150a5622c4a2a892e816301c403780530162031c45988f325b21e943ad812310ee35e40c8893302122ac409286810aba44b444941258c4a258c313841b1245048e09189630c3a25ca091c38d0de621ba063c053018e22c208dc0531161031e0638b590246046c77488b68237031c5ac811b00e203ca091c11b00de294a08dc69b0c4a50cc43640c78cfa1bcc1fe88730d8a01c4063855d26e22204079d39505a5031e038806f01e60644063875881e7046449740c78fbe45548b4831d0cb2140477488c08163014c038806f12b22c645ac88691dd24b54463407791fa243401888fe80a31a0429d404f812e328201dc03b0ad600e40d18051009601dc02783c080ef01dc027c04f007600e42738a09024a047406380f305e602c2079cedd2459031e76e804f0ad6144401d91070072139c5048125023a14ac02586810236148c855802d230e07d49c340b1809600e427386810d52232418a81ef1e0d01de2888529007215ac01d84e7141202ac0278125021214ac028804b0d020ddc0858eff21623ce403b844321660dbc26984b30a4642ac716949c80ef302c6438c7516ba1fa4575404f8a5600ec2b58051009614a4288804f06ee042c77f833e809f441c229845906fa1b140c08525226e1cac1d688e9293a05ac269875308be0a5c22e403b8a5601dc0928195023a048c03c804b09ce1a04027803b0d5248b40588c070f92232418a81ef05c102c601c804b00a201dc0ca804f007602c408583c1018e3bfc75040c780f201dc091811d245a1aa409281950096139c34088c9062a07bc26340b1846e018201dc04f00ee0654091804b185e01e402880390522190c058811b018e03cc603817501fa432c8148fad215e41b485e8a81218a016c0d782bf007503ce05880c7009e012c6178051025203ca063c529009e01dc0ca811d0ad6014402580390752134406391b523ae140c5cb84f6825301e4058811b009e259a08dc5a50c1503ce3218ab6818f039c0e340b18a2201da027c04b06ee01dc0ca82f300720ac4025837700ee0654179811d00f200e4993804f074a10cc14780bf12ea46ca03bc4e72bca0fdc27395e50a5614a40258e1d00ee109c10c84d1185e00e419184d713320226484823880ef387427396252bc90146295804b0d8600e4028810b0de6140c3cd82190096014408586c300724502028c4c909ce1a9402886f300ee1a0410a86c300721bcc28180b101120bcc76a40b189ce0bcc157950527a101de028804b00ee0bcc36180390de6140c1e585290d4a014c36d84e70a2a0a4434082152a8a0bbc93c835b226e133460b912d0f063b541588c6104c2091c05b80c7133242ac21c85250a1e175405880f302360b0417282ea823741847f581551e6503ce3c0877d23da1fe491a90a920c2413485381b3095649c2058d09f213a111479640778d8600e402886f30a0614a4352954506b644dc4cc84d107da586482990c100ee06147d540518a52012c1bb92ff00ee012c1bb852925fe02c402880790d4a014c36184e70d0215a451280f3025200b47b79247251a07c40fc92d11c6103ce029852925fe0ddc07b87711fa10146294801d00a201da058c52925fe012c1bb959d016203cc294821300ed02c635280530d861a0405886772b9a03ce029852900960ddc058959d25fe40f47e880f3246e046c08889a5159d046e1bb89bb13c6273c915839901fe051c83240f385fa29b44d189bb13c6273c1cc871120ca07f45038e30816314a497f804b06ee014c05880f3144a06c42b4841b2a2103ce97f837700ed02c636182d5264501de268899920d1013e95c82b48097012c15080770d5a139c340804f016203cc595821c8163013c02582a10a5601dc35684e70d02) (ReplayFast.packedGroup 6 0x1b4387422380da456a10ec06d0df908560368700842701b4396420f80da1f1a00bc06d002d082e03687fc83f301b452541f594022faa0f8c539009614ea0d0c0b7238a06820f7c1c326d10736680852d036347444f4419b8362066c5bf8053162214b42978ccd14b632ba0cdc1b116fe34040298b11033633c4377869b0d86339c0e68c3113a62ec46579197222e45a453c8a15021207f45be9291064d07360cd8cf125a634020d8cd0103362044678419b80a62c44243819b195e1044a20830117c5066e2da8d010d862534297847d0a5633345bf8d010a5e014c5888ce72072285437786c316fa50420ccca15032b4eb46574191950e1894678418f8c3a33e20c2c6b3105a465c0c78321041606120c7c6b3105a465c92689c5275a2f1a0c2c1790d6620b48cb924d17c2187c5df417f816a02dc72541758c4a2c32070c323284a038423b4173822e4d220b6c521287905ae0b58299053a39ca0b5ce39052a38f20a3d08119220a6484141438d9a1b541f48820810b149404280292c220d3209ac5e30c1504a67b0832928a504961ff8e2c806b00d46a0412390420d1208dc179264503ce32c8b98818f4e6452340a5a21a039405240b1812e53fa03bc10902d901ce281812d012e53e2037c1cd0afa1652036c06f00da1adc0bc806c80e3014c1a8406f91da014c416879f25b2043c036c0b1120601cc03b806d00a621f2036c077024601cc4bd806f062e01b444681d90222294c43f836d00e201bc7c8903d034e3f42036c07700e625ec036852f0a5a04a4442407780a622c409181d300ee01c4037811103161d643ad91550f6e0c844aa829f14a101de08d812312f601c403781d3022218940c5875922aa445c4668a9112bd01d68c0929480e725ec036807500ee014c09280c70a5601cc4328869109e218c87387f70f4e4b64429407392f6031c295812500a601dc058814300e6250447e8d630eaa480c09a4073816204944bd80c70a5601c4037807311fe23ec2b784e303aa47ea039c073024a25ec063852b00e201d4037814701e624e20a3cd6303b21d6c3db9436828701c403a806f114a225c58c88a303b2138c3f640c7824a014c03b806d016201c403a806f018e229444b884f163205ac27081d90fd9031e092897b00e61bbc34d80770162031c0a18927196e21e446d4143a72625044e988fc818f01dc03680c710c904964bd852f12f601c403a81250eaa458490181431aae152c271852d1249050e0298077114a04d696c88de824b014c03b806d00e201bc09a812510ca22946bc8926826b01b4058807100de215c44b8d7911f10496036807100de051c029884f018f031c42f407380ee01b4058807100ea01bc039895110f624340928135126904964bd807300da21ec058890d00ee2544038807500de14ac49f80f389c60492039c0f300ee25ec0388075024601cc4a08143196e05cc3aa91610a9a14ac49c417381e601cc09180b111fe01c4037814783a6063a0a1c941016223fc038807500de04d6270812583a61fb2039c073102e1e9c058814280e725ec03b807100ea01cc4a5852f1aae24ba039d3910fee1e9c058807100e604d40928900826b01d4039932d056e25a2079c0f3024701b443940f3816201dc4bd807100ea01bc0798951121a07643f684e109c624d4295893e81e7014c03b807100ea03cc6b1875522c215244a540f380ee02c40388075112e23f42a487f70eba0b4a03bc12312fe01dc0188beb12f61bbc34d80f300ee02c446a8d630eae2ec2079c07700da214a03bc06d024601dc079887b00a6213c96c879f006221a44bd86ef0d362ec2079c12312f6051c07981350a5e256a09ac05300622c6409a803100a6044458c40f3828e01c403780f300a600c458c9397196d03ce091807100de24d40b987a50eb635e4079417382464b640794147824601dc4bd807100e6358c3aa920325b20e0c1cb814682d7014c44f4147a6d203ce02988b480ef14f403680b100e201dc42b805301e6225a091c96f0162048c0a1c07100e623b46f58902824701d403987a30f5a18749968969024622c40a188ec824725ec091895e8287257c4bd807100e656d40fe916a824b37ac4734123844656d2036c97b0162048c03640a3822e1fa2036c90312aa01b4476839f00e201cc1c1879f0f660774a69406d92fe049433e807100e61b0c029869b0dde050ca0e814726d24c1c0518f83209e01b4236903b1c5a08c47458473209a13a42c88cb71632231c52d893880db0ef403680c500e201cc7c1904901ba0d244c741478dde1a6c09280a3028e01bc0399369260e070c1df836d1f41050e09286ef0d3601c403a80730286028c8254143824a050c0a3c6ef0d8619f40cc819b0db1050e377869b00ea01bc03980a31f450496092896f04224e3a092c91f0c3e25ba091c1230726395c03a806f00e61b1490a81431b0e04946c94143a42a2a24362809725ae536c1478013018611c2091c0b100a61bd4297852d0286048c44f41439162045c09a88ec824701c403988f9124a221446d92d922d61e841008797125254c43df88c0816302c44bd852f002a048c1c68567036e01d40398e570d8a4854228845b024b4d8c1bf4123816225ec0918015024a05cc0a1884f10fa4dc4089855b1b5e22920a1c173024614b437c81290716051c0b581428253))))) (q (q (q (ReplayFast.packedGroup 6 0x19f407488e507ca0044133800f01ce2af45b0953f0615003e064801104d2094413380e90176175428a86d30cfa3aa40288d51005e03540e28e9f0bc6149475a8ddf0952003a008c0e9019223941f280cb05f6038c00880bb090e20840f4ceb11d52111c6a840cb8cc2197406180ca80230f9447286610cba039c00894d105f507161f282d116c20f1c073912481d302ec06486d30daa1b3433e86810d0607a47db82ed038607141bb80511c3e377c2ce95bf029e34940744327864e377a176c2ed18d630cc1e341e983d202ec41041e981921b3477880bb1d3e19f40858efe817f19f402840bb8176051405f80c90da6198433286cd0cfa1a0412089711ef2099ca43853b24c2167205dc0c90cc2197433283290176030c16882cf03d2032a194c67d0652014436986cd0b390ca6369867f0d02039c55e80bd120a1352064c0c9059b19f433f860a81d304b425b40c98cfe19f40648a1d019203a416682a58cfa190c15243279aa2054c70f42cd8cfa19fc07e42a587023bb2074c3270cfe19f415289c1101603f475880e904ca0ef40088320854b19f434080c90cba1b343418cc706a2343c4e98c5481931a0401c867f0d0605e43218eed06524a9c1668e5306620ccc45383371d62188c30e8b29040209341b482651cda35a4164927f0ed61c840648d9b054a2c0a199cd170c56347a198c67f1a2a187469143298d0200e40bc86431dda25ac0bc8e810c1e1a0c9e18b28864f19fc4b043219dc235a4243882508863b32189cd39158234fa185ca2f1d3d0bbe9ea939b261d0b9634883a722cd0726a468b18838347c40e09272837f48dcaa18d3c82e31be4145846a800f05c466185b526da06fc208805316520dec8e89441000e1fea0dfc0391a5505c666185b500724c8c0298b290b6a4bf49868d0d0f7a07643d994368073067411988370f7220d43e78171039200e402682e1183632dc0bc8cc31982281449686210d1207643c59335057a121cab38597037e129c06d81f885c3014c9e1810e85af08cc4169197021e49344f3428f80a61f020b8c6af00a60d442438039009a06740bf8233106e1ee441a87cf02f207241478171275a306c0ec91850f160f5c2cb81bf057a130c25f892d198618840fc428f82f228d431082b7101908a6465822884370a3c53141c980a604840e5817f80a61abc1a893c3214900e601c819c81d30ddc758403980721bc40748053072607240188f9502fe18bc8b68e6917b907262b3947081d3014c01c90db054e2902063c1fd043500e607486f1009a00e402986c3018e0e5496440e9833a08cc41680530072043c07493b50c4a1ef453f40e98d5e3422063c0c700720e3a063c05300721e6c0fe80c7046620b48cb899f0641031e01c80c70f3500e6029819d020e45b421f89c1077600e47ca86f10aca30dc07494670b3903a62b28904811f55a437880e91f2a00c43179467011e35140e440c783fa031a160c6f105cd0676026810a828f014c08741338d3650cc650404fa102051c4d38fa4809b013c379819d1dd20132090c6af21b60d42026c2c112423b7c02686f30aca418c576404d9242013c02681330cfe0484160850b05ae452c19d42d789720bba026c2c1009a4824285404d8242013c49089150d5e0b5c026853a85af0484379804f016e02d42d48aae8583013c490891502663ba416081fd05c10b0602980990581013633f80530d8611dc026820d29421424a5642c182f2014c160887105c102669eb84770ad22c8c20d8098850b16a444591468243014c09986a702f21a14358882d0fba19a402782d528220a140fe810908ee0482142c82d0fba1a9c334804f00a60b5449081fd122a4a442e8840905ad013e9f4804f05ca1bcc1798284809f0b9402782e502660c2c17983b7071a54148ea82b486170e3424295ca85cb014c774888905ca1abc07e883b1452014c08783098d6e20b48cb911685ef2224357810f10760f7c51442e5a7d225841c582e52ad21a8c37982f707d2548c8ff8ca085ef0bdcae942e5a7d2014c3798ee911121b0c1c5833b0a060b92183c6af0c150bbe02986c308da11ca172c79b03fa0b92175c0310a710b9658f939905dd04ce17282eb0266328217ec1790f3607f48f882ef86822e22175c6f30abe44b47c786630cba0d9c2a986e926a6548c17b8e33085a4c22172c13327d1086e10d8a4085c3014c16a42c18d5e2b8c358882d1056465c170840905aa509c1a88a9d05ca07f456482c085cb188419a940e85832fec1608cdc85c31ac441687dd05af1abca13835105ae55943108a3485af1abca1383512aca262a16ac6af13a20d42099c1330d5e00c429d41338de619fc1fe855d0062014c96582d5156210940d3813306460ea4a7942d588365512160c6951ed10ac61cd81f885432b6c113847685331064161429784825394afa4287950a0a1a147c62117f50a1e1438233105a465c147832303fa49345e2428f850e08cc4169197064607f4926828f0fba2f3c5ec9431090d0a562b2828b25590a3e14385a908ee0adc14a8569051d0a56119882d232e07f410dd24d04350a3e1438233105a465c2d4847703fa0c8408485a929de1814a83428780a62a1497040478ce6011c721423d8cfe0ed2036c06d092d08e603693d880cf01b403340a780da029a11bc06d28b508c60369172845f) (q (ReplayFast.packedGroup 6 0x3e33f867d0c161754006826304d6095c006800f246e3904743802f0eca3632015c1730e8100460158011001a003c36986d50cfa1a04341825f246e06dc15a8bbd0066078c6d38db1053a2a92015c02b017d00e665b8117163100ae34080390022003400786d30daa1b34341859d01ca550c12f826b04a648dc0df92bd056a1e6c03d849f0e7a01444c08db11b76153c6d38dab000616f41924011801a19fc34080111d52121c01584412bfa3a8a015c00f1d0e003433f867d00563ac2008c00d001e3a1c33f867d002200ae131860b1c82095c2ea802f0eca48dc6c640118cfa19fc75880fd001a039400785ef28f50036243800d0022003c33f867d00aa351c0158d5900e609c46a1860b0baa1d946148d3080e719fc3408055005635641fb93ca805700ac02a8d61088235a4b00802b00aa35842208d690cfe19f430585e31ada12a42ea800d01b600446a38d43017608c469c81bd1ac901560158055017637a40a98e2680ab0034008867f0d02110c22380551cda39942118c29079e02b423a8d811c6a021473740558886015459982611d461a041e74055801a110c008802b001e19fc33e868104e2182c02a8e4907ee02ec5308dd102a2369a02ac5d50576110c007960f2c0a1dac8f5872100aa178c05d8ecf1bca12a41118eca80ab19fc340842308ea4a2434086830cfe3db421186d318522674001852502a235d2006c0110056003c33f867d0d023a446a68e5b001a1c648f984870886111c7468e97079e02b43058e3d1d3656e2019c6810d0604b2006c00f001a3a34369867f0d02108c1fb8c2914c226746d8852502a2376a008c02b002219fc33e803300aa03f4770405584aa3aa2019c073019600cc14881f30522095433f867d00aa05e40b24055801e3a5c72982931d0100ce065825500e6003c02a80110daa1b3407483cb06d243a415680d51d2e394c74080330572079cb0587810e361d9c00682071d9a222432882a481d3032c12a8073001e0154008867d01d243a452e834b023605e409a812918aa39141e68e10826b003c0e241298cfe19f42dd8d1c8237003c01580591d2e3b046f881bb046e0c8477640e981960954039800f00560154b0780110daa0ab406a8e971ca63a041908dff1dda206476b40d58cfa05e455240cb801e01cc00882cd04ed01ce02a824b1666121a02ac055048e354202ac01101d235a40bc867d0cfe003c6a6802b1ac234744bc86830292036c36a82771a8601cca378201056a0ab421590e91aba29741a584a51aaa34e415e81bb03f1004602a80110056032c2f385ef1dc23bb406a8e53048e3ac206ac2bf0cfe1a0406a84431d9a108c61484750e6e366a06ac033057e0a7c91840cb802204a202ac011001e179c74b401180aa003c00882471d0d015600780111a9a00ac74884470bea175471e8fb10e3a09dc3b680548023032c015801080ab18042ff868313d5004633f8681090e00442238ec9102a17bc2118c2900aa3b8c23a8d95010a3932065c02b0cfe1a0424380111ab2108c61488150bde11d469880551ada350c042c2bf0e6d01ce6a185bd1ab10146007816b1b1235f41498d84805700ac33e867f023500ae0428073001e19fc33e80510c1629741388a7100564432028c16700a2050c042813500e6003c2ea80d50196270c136961305b64afc19340cb801e095405d80cb038b386c0a98dda8197032c0e284af095639bc76d87652b8e36720e2c0d3038a38546e681bd0461071606981b30462054c6ea40d59c5e02ec06a416780a2498c0424051810a01cc007865d0d9a1b940b3805114b9059e32e86cd0dca01cc02884b5001e09c42f78e59005610e20a1c085026a3ab4715815502a6370491e8dec826b35a469f8d6501d206cc33f867d1ad2182c2ea80731a86003c6a68d470eca08e469884ab2b8e3572094cd6901d309546a8408581d20214039800f04ee09c4120800f028503a60428073001e02ec32e86650bce16bc1b08142819737440a98e10817719f434088e2810b0b340428d690da638bc074844e810b1b341668ec1001e3a5c36a83e91c5e0f343408c1b0cfe444c7668487081a103c6084073ac0e01ca003c61d000d01ce05d826100e635a4130800f1d2e034c02c84b30cfe198432e8683048e39b415d80851dda17cc6ff843d221a3b5c29281671dce12b46f88291037a07e2042c65f010a37c40a98e2e80e712cc05d865f026a021424380bb0da619fc36a865f0d9a1a0434180cb1ec204a4096807301ee0dbc26a41358cfe198432e867d0bea03f412385f28193111424340bb8cfa1a0429b8525064d014633f867d0269004622284411ac1003eb08800f0cba199400880512bf2003c00883b10176051419440bb80a2004400780c90cba19941ae83dd2be9014600882410191004600780c90cfe1b5434082f900a2004412682511aa23ac4423843525e6071421984872b7e111405d88d11d4507160f484868023032421a800f0dae02e4028800f05f20bc436a86cd002207141338d5107ce387c4e58b0e838b01446b48e2f01d3149406ac1531be10046064800f05f202e400886610bea172ca4340cb8196111418940cb88fe35640aa8dba80a3003c17c867d04ca550c05d8051246e53fa05dc6d30cfe1b54366867d0d021a0c09684c4802319743668372801f02ec064867f0d9a) (ReplayFast.packedGroup 6 0x51c4538233105a465c415802b130649340af85b70359057e0df88a7153e012c0af41bf914e08cc416802b0fba121ca268d34837715a4a8a884c82d705ac01541b58aa200aa0d8d2cb005506b6345846282e3103424340b182e202c4650419d8ce6194c73b419b9d1200aa08cc119050101d603a8a6481af159406b4199a17642dc2a09050832b1bd42ce4193897605ba0c8cf150a823d3a0c7c39329f1037e06f8486831b14b437a818b2ad227a20c5c69b00a61b0c4f48f0302dd01de926827b03fa01da018c031005500360068f7a830b00348554183801a36f20bac00d06a905be006837081230034048416b801a0ff20b3c00d04890596006858a82c7003472a4159801a149a0abc00d09e105260068f10828700342ed413b801a2b6209bc00d27e504d600682f4825300341f04121801a293a08dc00d2b75043e006910481fb0034a5840e9801a528206dc00d0b31035e006912a81ab003489640cb801a179205fc00d0cf502ee817907302a63d2a056c48712ce0216259848280770214029803b03fa086416a409f933a12cca0c408580760c8c042809f08ee171c43a8226813f00ec1918085042202660298120810b00ec191809902f21abc0298351010a07045a1409980a602643578351140a0f7c5b6409980a600ec0bc9325033a2e4c35888330f121abc1a88339146a28c46d98a3c8117157c015403b821600ec9f4404d801a446a01dc03b002a0bda01dc04d0d5e14ec01d8538809b027c05885670df2013404c810901160bcc67189b709aa167204cc179015a0264444935117e502c600686f9071602c488280971a4a2a249248d1b056502b6444804d1a3d027e04c8889009a05e404f8b8d061228b204fc1790132027c184800d0132027c1c580ad048a00ac2b2912b25be22240bc8b3d02c65714706826b1c0102b644482fc813f05e444489b3144e0bfc8ba882d105643d4006879f0d0e0e2c12289c9005640fcb1383a71f0a185c29f40999112005459040878d421b0203dc6f7071a09e4333943280c7137c1dc920c80b3077470b402b831e00aa02ac2ff07421c42015ccf10056015454382111f710156148941080a34d7421d40338822121a015c4870056014467f402b942a00cc08880550b1e20a4015805903a64e0c3d592a90d6a0f7ca96952b03fa0af4416882b106a0c0c182807b0eae1f943a2815902b6055c39180650376062c0b7874d0ea2480439d809f042604fc1d78585249500ae02a858f10522854019811100561a342fe8233233620b441a8757232e18949288745021a07f4101807b00c6074c618406382b6055c0328193031a021c0da81ad0e3d0146028805903a6285202cc02b1861014601980550a5e0144029812d0a5a3f4435f8059195205cc3a0815b06da2dc417f93c1088a3f7202cc02b00a60154297812d006601447e8858f015a0164031806506da02643a087b30fce055c09e813702762d345b589af1f0e48349d88f8d09be1f6c3f1865706061d744be816f0e9a1d4c90080170eea102c1fa85170956162410983a307a502b602980550a5e04b401980511fa21afc37a815b0e8244bc04cc051232e45a43ee920d16d5020e06b81f880ab00ac0298ce718622c4450a894917c6076402a8cff275a32bc04181fd0f3602140c88cf105221a34119804b106a20dc66687cf0f72121c94185970f160f5c2bd857709860ac2042c1792be24a42041c301249a1c443c88399106e08cc5bf405580a62c445f1802b186228545cf819a805750440c780ad0106015467f804d1a0200ac08380848107015467f8083052a1e6c0fe804d1a021a1c0158107030902165ef8a1302224d42041cce70056015467f8233105643d40268d010132020c04293c7031e33dc1438cf0810702642c7805519fe01343b0802b00aa33fc083804d1a0246f423282cb01060a4411988350f9e20b43cf868700a62c445f18a1512920c049a894970756452426d8593030603644cb8384810b02642c7805519fe01343b040838176014c05f8085010502fe9e48b288177014c05d8a87013200ac02a8cff046620d43e7882d0f3e013468081070c4a2f7c5098ccb06024d44a4b8ddd03060a6c1c240bb82ea2912056c055028e33fa04cc05519fe014c087802b0106012c0c8808580aa33fc0268d010d0e00ac0838053030a07f404c879a810701540cc8cfe80ab00ac37b803300aa1efc2438be3142a32bc1ea8cf080e705cc4024055805614ac02a836b0dee1efc774894d0ec23abc23e405580a62c44015852f090e073436d86f70f7e3c0c3218053025a14b41b580511b6e3ff40418ced195e219c1ea88e080a3044408b89fa805700ac0288cff0d1a33c2028c02b19fe00cc5bf8a1502f207040ca403380a62c42015c053162200ac2968ccd0066296c5bf4033805614bc657402b805614ac34f8053162200cca198cf08067121c5bf8caf05fe1044a20402b999a00ac0d88d008057014c0158033156a04f4a098ac6806700ac0198111135e51e44e240338af21a4401989af027a45a43c387e50a3900ce81c93f5100a465c13d8b388057014c58c8a1116f20bfc88b87870f260b945f5401181ae06cc0fc400d81760032007c02b02b50036008800d0cc219f43408ebd001e00cc29b8253290e0292019c6cd1d7a003436986d51bbe25dc25b814f1c3d))) (q (ReplayFast.packedGroup 6 0xc5c09b407d80fa07a207fc1cd043d03ce07f90c0814f05b401540138026029c04740cfaa861f22053c013014d033606780cd1fdd02c60588ffa802714bc1ba80530026159c1c681b715a2168c3e48128802714b429791d106ea014c009812d01623fec0798ff5021a5764040410d8422088477d40f3a3a214b4a3e40b1816251f47fa40b1840a57647fb40138026014c08687c0809b03cc7684013821253fc05886f90ace16741c681a3009a0574361866702f647d400981c318a20ec43a7819d24c21e12086c1090a5e060c1198053021908ce294856329fe0e3491b864a83071be42b1859d021214a41198a190cd619c433c818284670da4084852f0a0e08cc6f1805684671be42b1859d2b7e08cc026824a84ab3d7457c8f188497014c297810c848b40940a7906881ff430c2a09052805b211c28385a90d3a106421085f50a563f1411d802d048a02fc07480ff24aa27dc124922a848b1b1c97a4237846e14ac961423780ae106c88982b7012908ce36194170792004a0e5c1cb036908c62bc83a1050508ae7418844844f14dc37a82258a6e0e44360422382ba00aa10fc1bb0055086e2258486842f113424342138986121a108c443090d019603284868413111c24342058882121a101c53d09f1080629e91b28057154c01541f18aaa00aa0f4c5570055078e2ac802a83b3119c01541cd8ac200aa0e5c55d005507162ad802a837713bc01541b98d8a00aa023c667008d06861538e0481bb03740d041ad8d860fea0bed5430a2614ca0a3c0530d86051a0b3c3150b6602fa0afc1850871051e08d842880d306140b44017802e01a209bc0170685049e00b8bbc821b005c3b8410b802e337a083c01718a903ee00b8a3a81b7005c68740c7802e34ba056c01717fd02a600b8cc6814f005c03f8295264502660ae82d2812b005c53a408f802e2bc203fc0172a41015e00b93228097005c264403b882e0b0a00bc04b0216005c119882d232e00ec0a340178096005c02b8233106e1ee403f803b00a60e540478a6705ae04dc4ee893d152d023e0258233007601fc02981ad021a279a02bc233105a465c063803b8076104c3cd403b813201fc01d80a900ae0864abb80a70de2085c0298a250ad2025442a94bd041243bc0478261048e113c63e870b2a0e15442cf81d8814f026401d807f0ad20254054859d2aed025604c807f007602a402981ca811f026403f803b0152041c02b82192aee085c2b480530d5e0254759808f099e036c836806b055202b47a188ad0a2205544e3408f813200ec03f80a90ad2113c04c803b00ae085c029807f144a15a442a94bd074a025408390c501520864abb82910d5609049dc949f005e023ca72839700ba41540f1846515ca06e411b90af0556267204ac09500ae08641834095813200ec02b821700a601fc5128569014e2154a5e80a9043255dc10480950376236412586ab2772527c04794e5072e0712053c09900ae082410b807f007602a410c824b04c61f24abb8053144a1abc30589611c6e08140f482d8812b092c01d807f0d5e1cbc093860a80af02642b4803b00fe02a42278099014e00ec03f805312c2015c04a8a252979025604c803b00ae19e405381071aa604240b340578076029c4b086af01f602540f880990ad2107425084cf003e00ec12086ab00fe057c9bc805709d209f4ad340fb813200ec35781f100a601fc51280a70096005c12086ab046620ac0548201245a03ec015817d011e07340e2864f091e14641014201813200ec35781f100a601fc053804b002e090435580a9011e07a414b81c5091e1a2c100820393b628b2100c09900761abc0f8807f09da023c054804b014e005c355824103d20a5c0e2848f046620ac28c81ffab4e00aa0e2c017046620ac083809903c64b2c0158519038907a6029807f013228940258401086d078e03f804b002e47ba0ecc02b039b005c0e282331056014c00b868b0a3212020e5ca252211057e04c85692a863dac558923726f1029e04c803b00fe02a415b8299087501fe05381cb27d2057c04c803b020e014c298807e8397029c00b8bf2838b4c2c66941c1a92200aa0dfc3331a2905fe1c9809708a905e6274802a814f057c04c803b020e014c053841b03fa083410f81bb0212466403f4167802e02640298bf3111e01fa0afcca1039624820a3c09900a61abc0b3404b807608cc41691970096026402986af0436057c9f440c780a6031c3cd404b8076051c04c804b15ad051e1b48a9a81330b840bc81470132223c5e74099813205fc0e5828e835b005c68f41678436057e1158350821b005c3578a2906a21fac62140e1aa1600aa053c0e106464f5c45082a080ef2ac4015406f88f202fa00bc807028e229c119882d0f3e465c54f861d002e01dc5fd4017802e16d497e40178c3a051c4538233105a2a7c00b804b0f7a330a00bc61d19ba005c4538233105a051c3cf9197153e16d430e8bfb00ee4bf200bc8a7046620b43ee84872652051c8cb861d1986005c084806e802f051c30e88a7046620b48cb801700df09ec5fd4017914e041c0a381ad046620b40af8ab1081248ec2db81ff040618742439197021a1a2c41a87cf105643d441b8a9f06321c142728bfb044a23d41c581671a1a25b46ad806f1bba4efc224801701b2029a0d6c51502be1abc175863c82bf) (q (ReplayFast.packedGroup 6 0x14ca039c1d300e5005600a8caa80e704447e84015802e0054039836d16d901ce00b852d00a60032030c52d002d005600380171836005464a91171956465c34f8cc90dde06345d88cb6802b014c5804013992a2db2007c36d002d003600387c10131001e00b8375002e018400a80130232001c006810700a61bdc09694390c121f040078a05145228c44dc8a3d0c4a00cc34785a105fe262c6db8ff5227a108c270808a801f005c37b8013002a50e43048061020e01ec65e8d071716075403982ff001e084464e407b802a34d4019861d002a014c00687c10a0a1f8c3c8810700c21b7a039c10700e637e2030c0171fb601844c18bf280c3005c029800d002a04b4030808f1fee02a47ed80911b6e041c13d878f0e8a1ebc06a80d91fea1414312842300f6022c53f40d98422042a06ac107002a32f426581d5018b084400740a9802e00340298015025a023c6db8fdb0026041c0548cb6811f0054006828e80c3004c00b8007001a005437b84d10752023c249848b018a216450d86cb178207c4a1c801723a201840068053002a1ae413486090236097446b85b3062a059c10181590545031600b84d1011e124c7628495075200343509239018a11bc9b884b3073a018406a85c3083e02fc8ef80d9020a05da06ac061001a005412e88d702ee1cfc06a40d9801a014c00a80d50b92170c027823d14da262a06ac00d00a6005412e88d702625724536804f1315031600b92390dee09a458d89de811f005c37b8e9d021a4fa203dc879020d001e003807b001a041c0298015022207540474091820e014c00a89cd1452281418080330f824f0203dc07b001a4bf203dd3f9002d001e00b818d001a01ec0038a1e80f7001c00b818d0d360034a1992ec800f005c003818d002a2fac0838cb70d361bdc16e80d50265001e00b818d001a1ccc0038609275d001e00b8015031a001a021c609002d003600b838d0dee0fb41798017001a1bdc1c683ed002a01ec02180e32a8634f4134943880472cec011407b802e01ec006801309a21bdca6491d1071a014c00a94390c12108c048812f01ee47840e68dff033101ee00b800d0026134437b91d1071a0f9c1f68181002a0f2c00f94390bea18241288423012201ec40d8ef501be00bc10887491bfe3c9402e8f1d1e8a3cf40d981e101b21d7a03dc017002a003430484230dee004c26891d1076611bc6ff807b03320472048c0150a661494915407b802e1a8408e8201020a0242006c0170ada0e3437b83ed07ce014c00a8013036e50e4128800d0d8606e42378c5124ca26dc0d1935d0201003600b807b0dee53248e88015002614cc34f8053071a15b4a3880c50ada0e34029801503460034a2240c5802e1bdc1f383ed05a2070c0628127040206ec0ec81b4824f005c37b83e703860524081816510b1047e07b81a70402076424d411d802e1bdc0b54119a3a2005a086c017286618249d44107820e00540098532821707540ad4107802e014c34f943325c5035e36487c91d5648dc06b40fba10a0d7c85640df802e506c70786bf1eb6054c81b40db8ae606ea06bc8bf01ca071a056c573039a37fc0da4015802e00ec00a91d128f9005600b80d70c12181c0568015007606942b48ca081af005c056801524720dd48e891e30e6619ac33480d701b6018457f91470a26471c3ff89fd061d036e00b91e30cd60dd48e89239015a0054297803b05f2036c60395b104b6550c6a985d309a202c412281c90222037c51090c70b2241b206dc01706ea48e401d80db2b4648ac00b80db07b6478c33389fe81b7005c06b91e30cd219ac8e88375247202b400a870d0a26451c4fe87ff0711035e00b8375147d021601d8084819f00ecad2943d0a2502b600b83750159025604a80c7019e035c06481291e2d035e86c854120ad033e10482050321031e0638209040a3d42063cf590192437204ac2551616084404a40ad802e15ac1c686f7015a209c36040ad802e1bdc35f9585002e02b42b586f70ce2144ca6480ce815b005c2b5838d0dee382405686bf29924af43e440ad802e15ac1c686f7104e478a054c01717d60c7c649811f0117022c9b8409980a609fc047c12d1fa1003e08b800e80ff2c2456e8b2f04622afa016c017005a4d0203ec0170d3a180c7e2934080af51f4aec90b1042242ca025c607002f014c00b86db06a2012c0864017802e00ec29c8057011e031c160807e80eb01e403e4071a43601d42c0815d0361012e0098017007614e2018c1790395005e03f805700e20264083804b01f602a400b85450159005e08580990096022c05681bb01f602a401880170446046204cc08f00a60d4401880c70516035c06d805306a2012c07d80a9021602b4a9d86ff0f1e022c0dd875b013200aa085c0ad0096042c054805306a2049c7cb40318a7602a40568117063e00c2037d5e500de047409a818881ab022c06a419981e60664108846883071c2c24c809f813e13420bdc6770cda12ec2f9410d8096043209bcf39026e08440609111216104de8328f3920de055444a8ff2807714ac01d8056812b416c871854121c100ee295803b248e01fa01dc50f012a106c01d8c9b1ee2544201dc03b026e1cbc2e2826304c21f2409040958a56025410c803b8a1e05ec20d93d7007654420bdc52b00fd04de295804a82533d542a08f58821b) (ReplayFast.packedGroup 6 0x384c68f40b180a600ec00640ad825e012c06f86cf00a63874048915f0076060a04cc01d25de3432048c0971072063c0bf405781b602b200ec091003a018400b8221087a26dc02b8f38803b014c00b807b003a0264096806101623ed491592370006098c13482571fbe3fb40b0802e8133204c0eb83a1013a044c08d401d803a07a404c80cb00a6011491540cb843e0266048801d03d201ec0a480530132037c33481c3228e48aca23896507110266048801d00863bd403d80170c8602648154049a46e01ec45f80490845024603d8090803b01ec0308149003a09a46038225003e10ea00ec017020e48dc2b3807b00a6032c4bb80e5028201ac73d8393003a59240c8828d009d087e03d806102920894a3e41f382e200fc65b41b58e1606d2082c199018207ca081c105020602fa06cc0d9174203e20c6c56f0b023442011c043041a008a086c043080901fe01981710219001e003807e813b001c04e4017831a005a0c5c18b002d021e0438016808f001c02341ef83de005a101c007080100de0038036835b001c0d64115800e04520ffc47d002d07ce428801683d3001c1a741e1952a005a0ecc30d002d074e00384fa825704ac00b41d1800e23da0e5c00710c1071e4f480168387551c00b41ab8f7e005a0d3c00725390696003827e8347001c986419d800e07420ccc0071039065678180168323001c5264181800e1d0a0bbd307002d05ae00394c682cf326400b4165a62e005a0add369002d0566399801682ab1bbc00b41498dea005a09ac6bb002d04ce350801682631a7c00b412f8d3a005a094c69b002d049e00389a88247001c4f2411d800e309a08dc007183504660038c12821b001c608410b800e2642083c007078104060038c4281f7001c17d40f9800e2b8207bc007189d03d6301801681e7001c5aa40e38d7e005a06fc6c1002d03560038a6a81a7001c5a740d1800e315a066c007188d02ae0038c4c814f001c61f40818d7a005a036c007137d00d666b8573199d009e00280271fde01b4804803504a6097c7f38fe10576079491b8003019a0a748ca883d2c0a402c2ea8dff104a2b5439b4035814e00d2036c081002d00d600b8005006a1afc8044035806a005c002836d1e02032406a9002806b00141298fe704be3f840f280271fde0aec1359009246e000c066829d107a402c8ca96050baa39f2013c017000a099c013852d0a5e0994780900901560324385900307ee4892013c00504ca029c00b8007000a09347f382591fc200d438c91f301a20794132836d1b7e034c0a6814b16ee06ac01390071ffe01b416384ab0e621aec0558123200a175420340d3800a09940444035802e034400282651e02099c804836d006a034c801803b01ab352c060814d0111034600282651e0203447ec40d3800a099405385328157005c78080050d7e02ac7f780d320121aec064870b20064014a3e8fc5056e17bc12381f320163f8440c8fea815702ac00285a9254102ce00387ca8157001413290091e020324801947d014f1494044401380262812045c017000a0db402980d9011602cc0558fff205a053c838408b81aa02cc029808b014e036486940a7800a15cc0e680a681ab001c02980a90156022c06f8991131a0e8406a40df83aa044c7ec40d580a6022c2c785b915cd02ae00b80070156005c002836d00a604b4084808b000a03540e680d9014e40b406f8197034e41c40a081531e91037e00b805301b20014096808b021203540e686bf21aa14d40e0802b14563d8433a81bb219a173c84485bd160d03565548ab301aa1a4ca24408b80a6022c58c40d9800e2ecca47408b800e005c06c800506da022c5558aac81b3005c003800501160e841b6948e81ab001c60d83a11565022e00b852d0196022a053c01706da30bc053408b802e001c002812d06da1b6c0458b7728fe1bb4044806b003e10da045c017000a04b4045836d1ffe044c0eb8995027a40b40268c2f02da16040ff40cb802e159c0ca40b3802e001c055c00506da1b6c1e040a98026264a045c017000a0db457b86f50116479c4c9404993b2012412e88d729ba44ea04cc1bf006625aa048c0170a5a181c113408f887a10e401d935c808b28ac8af80170d72170c0744005a0d2014c0028f3f02aa383c7fb85250e16539456f80f3018206c49ae8436800b005c0038053011e09147fb804520d2550c91b8c07016a02cc7d590ad0122063429795b3288e04b407b856720a602ac1c983c5051242cc00290a28123023c1228ff7012214ccaa180b7016610dc3858029006208040794091802e014c04782451fee00ec296812d012250e436786d1036d0246029808f048a3fdcaa180b7007656cc07c84f326ba3aac065408f800e005c0299069011e3fdc048803b0d3e14b401c923703aa07747d5809d046a1b0412b826304d203ec01740918122014c0478ff729ca48dc0cf87c08123005c00394e500a6023c834852f246e067c13f408f81ea56cc01d8adf0166550a03dc52f002d00560038adc802701ec5b680531602004c2588014802701ec00a8013002e06340298b0516de001c5e48c1a8117001c0298c1b15660e8409e81d323a63a0c3da401380a601ec0038c1b00262c0203dc0071836014c03d8b010f82266c5e7407b800e005c029807b025a0db40c68c1b00e62c1203dc0150a2a)))) (q (q (ReplayFast.packedGroup 6 0x6e03d814900a6254c75b810f084642fc01987468013001403d8009002600140a4800d032a01ec0d5864312d63adc00cc10f194100260028149001a01ec0d58a7a800b0064002800d0482012c4568831001225c40c4817b0c91002600680050482012c00c88ad0f9200240d3801a8013003402980b9028a002200dc00d02660d5c16c852502750066002801900360034029832b004200ec0ca86c7013500860259237001a021c13982348033006400281a50162039426c80bd00360034710928b03fe004a00cc0050162006200dc00d03b216a407a93250d8e0b7c8a3824900fa048402b832b083d00660068053065614cc01480098256026a002c00d00a6006401d8005001248dc13180870d9e1b440a080b080130024006801b1df6006428a83370a4a37fc7848f411e7a016c07681bd027e12ac39d8021141a443c0f58f371e3a019c7a240218012190c010401b8032003400281fd008e00ec0298e5d004603f2002c019001a04cc292801b000a1b1c33987c9137a021a00dc0190a4a0034201956103ee10e405e80b7004601ac95e825700360d942d94023880644340b480090041001600c8009001a03f40908311004600140168f2880470064292803b001a02f406180b7096610bc25d820306ae00bc91b9543049e095c4a38289009e4af47c08365004500be0048f4115863d1479c86dd1a2100b600c800d0a4a002428a833700a64444047843907de001479d8f091e823bec020805b037a03b409f8739042a07940f3802f25563cc2002c0190872007c029808f222237fc292803b246e01ac052849b0c9a05ac0028093039207d4b24931d022e0e7c08d400980320024886803b00a64d7429292268013006429280050422493c00c800504121494004805f00a648ac02282c48047108c2688023000a07cc53b4023a0463fd40a7906680432b0c34b8f448033008c2998029004216d4006813300a6234c00c809a805319c436487c901ba2b4a011c533004216d40068053097a134406b85691d8a026a010c02100862a0a010c00d0266014c46980230032026c757818d0069006600c8021004a1c92011c533001a014c0dc81b100f2026a00ec17509a10036006802302960534014801c80471494006401d818210da006c00d0086018c0ec85a9228e1b3c363812f00b2008c28a8159003a1c2c6a58431017a31a408181f1031a14cc01690c680c7018c00680590432008c28a8043092210f4059827480c7008c28a822080b30034021932527b60212011c00d0046047402c93250119016600682190046074a02bc03b0509008e0068043004616a48a39325025e015c01d802d0a223f148148ffb049203aa02bc00d00464c94106804303b216a416f86d10d9e1b1c00e805301b602c4551828502ae1dec0864023803a014c0118cd90076015c6608b91164e028c6854057801a010c0ac8d2680470034021815900ae3384006804302b20074029803b0262008c06f80930d8e1b3c3688f711d8a043400d8059011a024404b80630c89025e13a80b30871024691b9620811b0034021803b004602162e98c0f0712090c05a92bc80b30034021821909ae0e2202bc68f0122014c006803b003a02c402c8b6d157e2e140b98057100a460a02cc0b100860e8402c808d010901660298b1900ae0162046c0b10086056404680570d2d0246006804300a62dd458480850c563372042c2ff074248846b988911105003600e8099170a0264048800d013e025c04281dd0156029c2ca88050fba014c5b68abf171600cc91940ab8132025c0298b6d022e2afa04cc091013e007400680850d260e8404c81dd1c2e015c0584091803a027c05881010c4a035431180910231029e0298057025a0a8c0529310813f007429980978076021411080530076003436d80852456457c77a8097000a084421e8e7d1e823d144db86dd026d025e01d80852bb101a60aa8e690871018e061815e801b003404281290d86014c0348166801b003400e8d1103ba025c0318b9c812f347c00e8093001a34440ee8ce1012e2574048c03b0121025e01d8053025a204c7e840939a221344a53800481230074029856d0121018e09e9012801b0074031811d01a200ec08081550d86014c312862301aa0034087811880c703cc28a8085003a071c02985150156029c07c80cd05fe40e42d0812303be0734031811b02f206d2046c2ff0742513c911889112610216650808d010a0074056803b025e012c06f86cf013e00ec9ef809300d6039c45580b31a95024e097804b01be4f7c36886cf016a469428880af01f50236042812f0096037c02980cb097a025c06d8093011a46948af823481f704540734093897a04bc02580df00a6024c46b959b257a303c8af80e7047e0452049c4bd025e012c06f86c719f648dc04980e701f60b3c28f814304dd039e025805304ea09dc11d8228812f04bc02580df0da21b3c04b9241295e0fe488c81a88197021400e812f0096037c367805301220074002910f010a04bc02580df0da21b3c02980cb036e09d413b823b1011032e07380fa810b0264097804b01be1b3c0ac801d00a6044c04280b10196004c01981611b722c245078f9b16e9058651e80d1165e4acc6704085800a014c04241138162069483682091e3a48dc4ce40cb8196040206dc01d0a65032e5148b8b19aa) (q (ReplayFast.packedGroup 6 0x4e0068b19025a3f4c0ee81d50215004602980051415003e006805316322cbc5808b0922fe0052002c00f000a0024079400f8022003c002800916ea3e1c5a14011800a00340048b6c801f003c00881dd1c4a00140048b428023018400280091709003e002800300122e72002c00d000a046c17f93c10812074c0b281a2801713440134005801a000c002800b001e1fa465b80611955003e0068003000a3322005c00d22d21e1c3c9813d2a62375c5e94005a2d21e3c3d78f7f0f9e0bfc90693cd2782137417f8003000a018400580330022003c688401183ba03146d2400f814632544ab8c971a0e28840e08404800b0bfc0018005038a01d4005803319c2323466a8c95080a070450740058032028c6704003801a005c29980030022001421181551cce242a002c00d002e14cc0cd8005000610240aa812900360b9c00780128037003402980090006005c299825d11ae0c5436181551cce0482002c00d00060044a8d80050ada222a002c00d001204a40018011002e14cc07f951b028e0554361918908120014007d2b50fba502c5d881d2800b0034a134003802e000c1d4800902aa04a40cc4003801a014c00b8533003648dc007801d033e004c0048005004a00a400f8b190072009c0018021006608147f48fe31fe205c41924021833e253c9e082ff1361007e0068053002e056c1cb8533003648dc007801d033e007c0138187013a0694573401f801a005c299801b246e003c00e819f00a606943e08fd5040a3f72009c00d002500760aa8e670039003e006800f002e14cc0aa8e6703de1b0c09480bf020608040dd401d801a014c361812901d256ca007c00d002e14cc00d80250cf248dc014800f00220abcb1481551cd2049200dc1551cd2147c0088125012a078a008c00902aa04a40f78198801f1b0c0aa8e670242281c0ad400d8022003c010803b001a062a008c00f025200840048104801f002401d801b001e0394035801f2211003e00d82370076006c008800f0b1e041c0ee81d5023a00b401a856b003a033c2b780ba806b01b40919479024d00b601a819c802300b402983c3002100d601d81cb003600b4007858f003a15bc2bf803180a6004200ec021037206c40188077032e007200dc03b005a008c0078107006a19c433a86790a0e14240b6817909d6006c0e5856f006e031c196401b803600de002940502c500d60118053001e041c01a856b0ad2143c2868037003600a491b8025065e174c539403781b2067447881d5022200fc7ec4035805a008c01d8053001e163c083870b035a05bc05b80c1029a00d401b8511257a022407780bb0412164478f4037804600ec0be801a806b00ec01680530e1606b40b780c1029a02dc05e8193006200d4011800f0b1e072c2b78037007e23c401e851302fa047c04a403d8046144495e832d04123c3201bc02d004600ec83d903503ba053c01b80270a2201ba01ac02d0076014cad6843b035a0612007c00f00f60742007c07b0076003c6684011896605ba007c07b08f601eca4c8beb1a221a440088071001e1a44271818d0fb21b8c0fd8844801f344418b8beb0362057400789f32ade1e843d3879710921b8437184af000206cc11c955b170900460698d031f7e06c43f08794801705c4a204001800200243158b948003000431583f08003002c01a85d700ba00f400086350c6e1a3c1d080111bae01043d987b5232e1f0c53c91690b7e054410d403580020bfc00591430f5200d201ec62500030004005c62b01ed000631585d50db60004005823128aa1a5c03d896a80030bfc3c391550f2600048a1400b99ba515401d896a800318dc31a800100ba002c6eb85d707420bfc3da884507a60f446ec81b305c6189c14f831b0f1a1de40a99177045e085a005c3a10f2a1e5c8cb87b52775000631580f705fe18dc34783a1007a016c000800b014256ac4008797040e1ed43b382e907a100f61d082ff0c6a18dc34780112286375c2ec822d0bae010c0de80410f661ed48cb88230f860c7453c80f1007a081c3b1820f043a01941f9821a80830f4c02083d0808721ac9118041835e020a008c7150f2e21243da86e307a600441e840358b420bfc1d0868f067a1e643c485dc805f0bfc42188451092465c3cb87b9063a558c6eb400584a60012016c135000900a61328004804b097c002402381c60012010c0810009006e00d8021040a08447a640219e92032486a401ba19a3d1c10490ce8033296c668400f963207448e58bea801b18fc0b34009801e0016004803b000a002401d8025017a10da002c005002e0554361800d00a606ac04d4009800a005c29981551cd200240bb81670866191a004c00502b201a42f18166800b00240068005029206ac00d8a728013003400281e10292002400c891b004500660028149001a06ac6504009803200240068005029206ac03d8053025a204c00d84231fea00cc38b401b801a00140308149032a008200cc019000a0524006819500360184010c565089d006e0298005001a01ec0968009029206ac00d803302e201fc4f8807315dd006e002800d029206ac03d842300a604b43e08ff4803300240068005029206ac0ca86430036008401980291d4a0062014c07b0292012421180238f92043a010c005029200340ca8643001206ac03d806100a606fc08b80511ff9) (ReplayFast.packedGroup 3 0x2cbc5938b09000204f41158e7e800f2c6400381dd0029001e0058005021200440039237033e057400a879d1599004600687c0800f2c640058003000a0cdc59780070d26385c2b981cd037600ac0838c2f130d002e0048abe800b00140048053157e003402980051602014c00480050006036400591930fb61e4c3f285a68017002c0308053000a2c22005c003000a002c029800f80120362005c00d0012000c009800500a62c640088a1b00162a6405481ed165e005400789a1034a2a8407082ee8017003400280531632000c00581c926ba022ca9b8b0501f22bd40ee817120ed004e00280530342004a005c1c90015))) (q (ReplayFast.packedGroup 2 0x84c573400f801a00140038117023600bc9ab9179095e0bfc49687950f2e465c3cf87b506360f4c1e881cf03b60afc0fc8a33179d002e0068007000a045c0018180800f001c001800e800f0034005833700060014003814900c2004c09e87c1165e0044026812f0b02479c0dc80308027001c0308b088023) (q (ReplayFast.packedGroup 1 0x140038117000633240068007000a045c08d800b16da0bfc01793570d2645e400084af001e375c8a7833d029e04e465582c900aa01840f280390416) (ReplayFast.packedGroup 0 0x8c0298009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38528 : (runProg 6 (evenMask 217) (s38528,get4 s38528 0) p38528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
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
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3757,Z7146,(R u1 Z3 1)⟩,⟨Z882,Z5016,Z882,Z882⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6256 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z267,(R Z4199 u93 93),(R Z7502 u28 28),Z267⟩,⟨Z1044,(R (R Z5282 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u54 Z1934 54),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6486,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4455 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5379 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5836 u56 56) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3319,Z6743,Z3319,Z3319⟩⟩,⟨⟨Z652,Z4921,Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),Z5486,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2413,Z6050,Z2413,Z2413⟩,⟨Z3547,Z6919,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R Z7248 u28 28),(R u65 Z28 65)⟩,⟨Z907,(R (R Z5039 u56 56) u120 120),Z907,Z907⟩,⟨Z1758,Z5619,Z1758,Z1758⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z6312 u28 28) u80 80),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z303 7),Z4276,(R Z7633 u28 28),(R u7 Z303 7)⟩,⟨(R u54 Z1092 54),(R Z5308 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1976 u118 118),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3048 121),(R Z6536 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z483,(R (R Z4544 u56 56) u120 120),Z483,Z483⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5405 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2219 108),Z5862,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3373,(R Z6785 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4949 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1560,(R (R Z5509 u93 93) u100 100),Z1560,Z1560⟩,⟨(R u57 Z2509 57),Z6104,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R Z6972 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R Z7299 u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),Z5197,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1830,(R Z5639 u117 117),Z1830,Z1830⟩,⟨Z2869,(R Z6362 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z331 71),Z4331,(R Z7754 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5326,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,(R (R Z5780 u56 56) u120 120),Z2041,Z2041⟩,⟨Z3119,Z6594,Z3119,Z3119⟩⟩,⟨⟨Z531,Z4623,Z531,Z531⟩,⟨(R Z1365 u28 28),(R (R Z5427 u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R Z5972 u80 80),Z2310,Z2310⟩,⟨Z3433,(R (R Z6845 u28 28) u111 111),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z742 71),(R Z4968 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1601 u93 93),(R Z5535 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2584 u58 58),(R Z6158 u111 111),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3635,Z7056,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4084,(R Z7429 u80 80),(R u12 Z152 12)⟩,⟨(R u84 Z1011 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1895,(R Z5671 u100 100),Z1895,Z1895⟩,⟨(R u121 Z2951 121),(R Z6412 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4392 u93 93),Z7835,(R u71 Z364 71)⟩,⟨Z1182,Z5351,Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R (R Z5815 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6682,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z606,(R (R Z4684 u56 56) u120 120),Z606,Z606⟩,⟨Z1393,Z5456,Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z6010,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,Z6884,Z3472,Z3472⟩⟩,⟨⟨Z782,(R (R Z4988 u56 56) u120 120),Z782,Z782⟩,⟨Z1641,(R (R Z5562 u93 93) u117 117),Z1641,Z1641⟩,⟨Z2643,(R Z6196 u28 28),Z2643,Z2643⟩,⟨Z3713,Z7090,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z7165,(R u1 Z7 1)⟩,⟨(R u84 Z891 84),Z5020,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1712,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1712,Z1712⟩,⟨(R u84 Z2707 84),Z6276,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z285,Z4221,Z7534,Z285⟩,⟨(R Z1072 u117 117),Z5290,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1946 u46 46),Z5711,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3020 57),(R Z6496 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,Z4464,Z440,Z440⟩,⟨(R u57 Z1253 57),(R (R Z5387 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2166 108),Z5841,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3324,(R Z6754 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z663,(R Z4933 u117 117),Z663,Z663⟩,⟨(R u126 Z1539 126),(R Z5495 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2425,Z6058,Z2425,Z2425⟩,⟨Z3564,Z6924,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7255 u28 28),(R u65 Z32 65)⟩,⟨Z915,(R (R Z5044 u56 56) u120 120),Z915,Z915⟩,⟨(R Z1762 u100 100),Z5624,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2825,(R Z6332 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z313 7),Z4291,(R Z7679 u111 111),(R u7 Z313 7)⟩,⟨Z1113,Z5312,Z1113,Z1113⟩,⟨(R u7 Z1987 7),Z5753,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3058 121),(R Z6550 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4567,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1328,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1328,Z1328⟩,⟨(R u108 Z2269 108),Z5868,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3380,(R Z6796 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z704 u80 80),Z4953,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1568,(R Z5514 u93 93),Z1568,Z1568⟩,⟨(R u121 Z2535 121),Z6116,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3608,(R Z6995 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R Z7333 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),(R (R Z5205 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1839 u35 35) u44 44),(R Z5643 u117 117),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R (R Z2875 u117 117) u120 120),Z6370,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4348,(R (R Z7767 u28 28) u111 111),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5333 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2054 u56 56),(R (R Z5787 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3198 126),Z6610,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4637 u56 56) u120 120),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1373,Z5433,Z1373,Z1373⟩,⟨(R (R Z2319 u46 46) u61 61),Z5980,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3441,Z6851,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z759 12),(R Z4973 u93 93),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1605 u93 93),(R Z5544 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2602,Z6168,Z2602,Z2602⟩,⟨Z3663,Z7062,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4095,(R (R Z7448 u28 28) u80 80),(R u84 Z179 84)⟩,⟨(R u84 Z1015 84),(R Z5243 u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1902,(R Z5679 u100 100),Z1902,Z1902⟩,⟨(R u121 Z2955 121),Z6432,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4408 u93 93) u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5360 u56 56) u100 100) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2115 121),Z5821,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3260 u111 111),(R Z6704 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z620,(R (R Z4699 u56 56) u120 120),Z620,Z620⟩,⟨(R u84 Z1425 84),(R (R Z5461 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2391 126),Z6022,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,Z6888,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4998 u100 100) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1656 u80 80),(R (R Z5568 u93 93) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u99 Z2651 99),Z6214,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3719,Z7105,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R Z7191 u80 80),(R u1 Z15 1)⟩,⟨Z897,Z5029,Z897,Z897⟩,⟨Z1726,Z5602,Z1726,Z1726⟩,⟨(R u54 Z2725 54),(R Z6294 u80 80),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z290,(R (R Z4244 u56 56) u120 120),(R Z7589 u28 28),Z290⟩,⟨Z1076,(R (R Z5295 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1957,Z5731,Z1957,Z1957⟩,⟨(R u57 Z3030 57),Z6514,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4477 u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1276 121),(R (R Z5394 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2177 108),(R (R Z5851 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3333,Z6767,Z3333,Z3333⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4939,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R (R Z5500 u56 56) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2463,Z6068,Z2463,Z2463⟩,⟨Z3570,(R (R Z6936 u28 28) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z7263,(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R (R Z5048 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1803 99),(R (R Z5629 u56 56) u120 120),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2839,(R Z6344 u80 80),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4303 u56 56) u120 120),(R Z7733 u28 28),(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),Z5316,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2007 71),Z5766,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6562 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z491,(R (R Z4580 u56 56) u120 120),Z491,Z491⟩,⟨Z1338,Z5417,Z1338,Z1338⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5954,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3386,(R Z6819 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),Z4959,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,(R Z5519 u93 93),Z1584,Z1584⟩,⟨(R u121 Z2548 121),Z6126,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,Z7041,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4060,(R Z7354 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1003 84),Z5211,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1876,(R Z5648 u117 117),Z1876,Z1876⟩,⟨(R u57 Z2940 57),(R Z6392 u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4364,Z7785,(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5339 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5799 u56 56) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3203 126),Z6628,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4647,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1381,Z5437,Z1381,Z1381⟩,⟨(R Z2342 u111 111),(R Z5990 u28 28),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3447,(R Z6860 u111 111),Z3447,Z3447⟩⟩,⟨⟨(R u12 Z769 12),(R Z4978 u93 93),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5549 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),Z6178,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3675,(R (R Z7072 u28 28) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4108 u117 117),(R Z7456 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1019 84),Z5261,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1921 u117 117),(R Z5686 u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2959 121),Z6448,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4413 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1213 84),(R Z5369 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2123 121),(R (R Z5825 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3293 126),Z6713,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z629,(R (R (R Z4712 u56 56) u117 117) u120 120),Z629,Z629⟩,⟨Z1433,Z5473,Z1433,Z1433⟩,⟨Z2403,Z6030,Z2403,Z2403⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),Z5006,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R (R Z5573 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2659 99),Z6226,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3737,Z7126,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R Z7197 u80 80),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),Z5035,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1746,Z5611,Z1746,Z1746⟩,⟨Z2735,(R Z6304 u80 80),Z2735,Z2735⟩⟩,⟨⟨Z294,(R Z4267 u100 100),(R Z7595 u28 28),Z294⟩,⟨Z1082,Z5301,Z1082,Z1082⟩,⟨(R Z1971 u118 118),(R Z5739 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3034 57),Z6528,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z459,Z4523,Z459,Z459⟩,⟨Z1296,(R (R Z5400 u56 56) u120 120),Z1296,Z1296⟩,⟨(R Z2212 u44 44),(R Z5858 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3351,Z6777,Z3351,Z3351⟩⟩,⟨⟨Z686,Z4945,Z686,Z686⟩,⟨Z1554,(R Z5505 u117 117),Z1554,Z1554⟩,⟨(R u108 Z2491 108),(R Z6092 u111 111),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3577,(R Z6941 u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R Z7294 u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R Z5053 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z5634 u117 117),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R Z2848 u56 56),Z6354,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4316 u93 93),(R Z7743 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5321,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5774,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u108 Z3105 108),Z6572,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u12 Z499 12),Z4595,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1358,(R Z5423 u93 93),Z1358,Z1358⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5962,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3424,(R Z6839 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4963 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1589,(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),Z1589,Z1589⟩,⟨Z2570,Z6136,Z2570,Z2570⟩,⟨Z3619,Z7048,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4072,Z7375,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),Z5221,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1885,Z5652,Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z6404,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4380 u93 93),Z7803,(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5346,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5808 u56 56) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6668,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4667,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1389,(R Z5446 u100 100),Z1389,Z1389⟩,⟨(R Z2347 u111 111),Z5998,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3454,(R Z6875 u111 111),Z3454,Z3454⟩⟩,⟨⟨Z774,Z4983,Z774,Z774⟩,⟨Z1633,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1633,Z1633⟩,⟨Z2626,Z6188,Z2626,Z2626⟩,⟨Z3696,(R Z7077 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4116,(R Z7466 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5266,Z1023,Z1023⟩,⟨(R u54 Z1927 54),(R Z5693 u100 100),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2963 121),Z6460,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4431,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),Z5374,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2131,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2131,Z2131⟩,⟨(R u126 Z3306 126),Z6737,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z647,(R (R Z4721 u56 56) u120 120),Z647,Z647⟩,⟨Z1458,Z5481,Z1458,Z1458⟩,⟨Z2407,Z6040,Z2407,Z2407⟩,⟨Z3522,(R Z6898 u111 111),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z854 65),Z5010,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z6240,Z2669,Z2669⟩,⟨Z3750,(R (R Z7134 u28 28) u111 111),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,Z7147,(R u1 Z4 1)⟩,⟨Z884,(R Z5017 u117 117),Z884,Z884⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5586 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2694,Z6260,Z2694,Z2694⟩⟩,⟨⟨Z268,Z4212,(R Z7512 u28 28),Z268⟩,⟨Z1046,Z5286,Z1046,Z1046⟩,⟨Z1937,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6488,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4459 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),Z5380,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5837,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3320,(R Z6745 u111 111),Z3320,Z3320⟩⟩,⟨⟨Z653,Z4927,Z653,Z653⟩,⟨(R (R Z1471 u30 30) u61 61),Z5487,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2415,Z6052,Z2415,Z2415⟩,⟨Z3548,Z6920,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R Z7249 u28 28),(R u65 Z29 65)⟩,⟨Z908,Z5040,Z908,Z908⟩,⟨(R Z1759 u100 100),Z5620,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6316 u80 80),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4279,(R Z7647 u28 28),(R u7 Z304 7)⟩,⟨Z1103,(R Z5309 u117 117),Z1103,Z1103⟩,⟨Z1977,(R Z5748 u117 117),Z1977,Z1977⟩,⟨(R u121 Z3055 121),(R Z6538 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z484,Z4547,Z484,Z484⟩,⟨Z1317,Z5406,Z1317,Z1317⟩,⟨(R u108 (R u99 Z2223 99) 108),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3375,(R Z6788 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z701 u80 80),Z4950,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1562,(R Z5511 u93 93),Z1562,Z1562⟩,⟨(R u57 Z2512 57),Z6108,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z6976,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R Z7301 u80 80),(R u65 Z62 65)⟩,⟨(R Z969 u67 67),Z5198,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1831,(R (R Z5640 u56 56) u120 120),Z1831,Z1831⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6364 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4335,(R (R Z7760 u28 28) u111 111),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z5327 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2048,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2048,Z2048⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6596,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z535,Z4627,Z535,Z535⟩,⟨Z1368,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1368,Z1368⟩,⟨Z2313,Z5974,Z2313,Z2313⟩,⟨Z3434,(R Z6846 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z745 71),(R Z4969 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1602 u93 93),(R (R Z5538 u93 93) u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2589,(R Z6160 u111 111),Z2589,Z2589⟩,⟨Z3654,(R Z7058 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4087,(R Z7435 u80 80),(R u12 Z156 12)⟩,⟨(R u84 Z1012 84),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1897,(R Z5672 u100 100),Z1897,Z1897⟩,⟨(R u121 Z2952 121),Z6416,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4396 u93 93),(R Z7846 u111 111),(R u71 Z366 71)⟩,⟨Z1196,(R Z5355 u100 100),Z1196,Z1196⟩,⟨(R u57 Z2095 57),Z5817,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6686,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z609,Z4687,Z609,Z609⟩,⟨Z1421,Z5458,Z1421,Z1421⟩,⟨(R u126 Z2386 126),Z6012,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3488,Z6885,Z3488,Z3488⟩⟩,⟨⟨Z811,Z4989,Z811,Z811⟩,⟨(R Z1653 u80 80),(R (R (R Z5563 u56 56) u93 93) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u99 Z2645 99),Z6200,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3715,Z7093,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,Z7166,(R u1 Z10 1)⟩,⟨(R u84 Z892 84),Z5024,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1714,(R Z5596 u100 100),Z1714,Z1714⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6284 u111 111),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z287,Z4224,(R Z7568 u28 28),Z287⟩,⟨(R (R Z1073 u93 93) u117 117),Z5291,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1951,(R (R Z5714 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u57 Z3021 57),Z6500,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z443 12),Z4465,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u121 Z1265 121),Z5390,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2171,(R (R Z5844 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3325,Z6759,Z3325,Z3325⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4934 u56 56) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1541 126),(R (R Z5496 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2426,Z6060,Z2426,Z2426⟩,⟨Z3566,Z6926,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R Z7256 u28 28),(R u65 Z33 65)⟩,⟨Z917,Z5045,Z917,Z917⟩,⟨Z1763,Z5625,Z1763,Z1763⟩,⟨Z2836,(R (R Z6338 u80 80) u111 111),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z314 7),Z4292,(R Z7689 u28 28),(R u7 Z314 7)⟩,⟨Z1114,(R Z5313 u93 93),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R (R Z5758 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R Z6552 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4575 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1331,(R Z5414 u117 117),Z1331,Z1331⟩,⟨(R u108 Z2271 108),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3382,(R Z6808 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z705,(R Z4954 u100 100),Z705,Z705⟩,⟨Z1569,(R Z5515 u93 93),Z1569,Z1569⟩,⟨(R u121 Z2541 121),Z6118,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R Z6996 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4055,Z7337,(R u65 Z66 65)⟩,⟨(R u84 Z1000 84),Z5207,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1842 u35 35) u44 44),(R (R Z5644 u56 56) u120 120),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R Z2876 u120 120),Z6380,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4356 u117 117),(R Z7768 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5334 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2055 u56 56),Z5790,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3199 126),(R Z6618 u111 111),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4639 u56 56) u120 120),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1375,Z5434,Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),Z5984,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,(R Z6853 u111 111),Z3443,Z3443⟩⟩,⟨⟨Z761,(R (R Z4975 u93 93) u117 117),Z761,Z761⟩,⟨Z1606,(R Z5545 u93 93),Z1606,Z1606⟩,⟨(R Z2607 u118 118),Z6172,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3666,Z7063,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z4096,(R (R (R Z7450 u28 28) u80 80) u111 111),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u84 Z1016 84),(R (R Z5244 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1908,(R Z5680 u100 100),Z1908,Z1908⟩,⟨(R u121 Z2956 121),(R Z6440 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R (R (R Z4409 u56 56) u93 93) u120 120),Z387,Z387⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5361 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2117 121),Z5822,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3261 u111 111),(R Z6708 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z621,(R (R Z4700 u56 56) u120 120),Z621,Z621⟩,⟨Z1427,Z5465,Z1427,Z1427⟩,⟨(R u126 Z2393 126),Z6024,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,Z6889,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1657 u80 80),(R (R (R Z5569 u56 56) u93 93) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u99 Z2655 99),Z6216,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3722,Z7113,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R (R Z7192 u28 28) u80 80),(R u1 Z16 1)⟩,⟨Z899,Z5030,Z899,Z899⟩,⟨Z1735,(R (R Z5605 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u54 Z2726 54),(R Z6296 u80 80),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z291,Z4247,(R Z7591 u28 28),Z291⟩,⟨Z1077,Z5298,Z1077,Z1077⟩,⟨Z1961,Z5732,Z1961,Z1961⟩,⟨(R u57 Z3031 57),Z6516,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4483 u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1277 121),Z5395,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z5852,Z2187,Z2187⟩,⟨Z3337,(R Z6769 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4942,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z5502,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6080,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3572,(R Z6937 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,Z7270,(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z5050,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1805 99),Z5630,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2840,(R Z6348 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z320 71),Z4307,(R Z7736 u28 28),(R u71 Z320 71)⟩,⟨(R Z1127 u118 118),Z5317,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5767,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6564 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),Z4583,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1339,(R Z5418 u93 93),Z1339,Z1339⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5956,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3388,Z6824,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),Z4960,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,(R Z5520 u93 93),Z1585,Z1585⟩,⟨(R Z2556 u117 117),Z6128,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3615,Z7042,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4067 u93 93),(R Z7357 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1004 84),Z5216,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1879,(R Z5649 u117 117),Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z6394,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4368,(R Z7788 u111 111),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5342,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u100 100),(R Z5803 u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3205 126),Z6656,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4648,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1384,(R Z5439 u117 117),Z1384,Z1384⟩,⟨(R Z2344 u111 111),(R Z5992 u28 28),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3449,Z6861,Z3449,Z3449⟩⟩,⟨⟨(R u12 Z770 12),(R Z4979 u100 100),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5550 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u118 118),Z6180,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3689,(R Z7073 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4111 u56 56) u120 120),(R (R Z7458 u80 80) u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1020 84),Z5262,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1923 u117 117),(R (R (R Z5690 u56 56) u100 100) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2960 121),Z6450,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4415 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R (R Z5370 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2125 121),Z5826,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3294 126),Z6731,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z632,(R Z4715 u117 117),Z632,Z632⟩,⟨(R u84 Z1435 84),Z5476,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,Z6032,Z2404,Z2404⟩,⟨Z3517,Z6893,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z849 65),Z5007,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2661,Z6228,Z2661,Z2661⟩,⟨Z3738,(R Z7128 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7200 u80 80),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),Z5036,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1755,(R (R Z5614 u56 56) u120 120),Z1755,Z1755⟩,⟨(R Z2745 u61 61),(R Z6306 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z295,Z4271,(R Z7596 u28 28),Z295⟩,⟨(R u54 Z1083 54),(R Z5303 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1973 u118 118),(R (R Z5740 u56 56) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3045 121),Z6530,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z472,Z4524,Z472,Z472⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5402,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5859 u117 117),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3353,(R Z6782 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z687,Z4946,Z687,Z687⟩,⟨Z1555,(R (R Z5506 u56 56) u120 120),Z1555,Z1555⟩,⟨(R u108 Z2497 108),Z6094,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3579,(R Z6949 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R Z7295 u80 80),(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R (R Z5054 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R Z5635 u56 56) u120 120),(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R Z2849 u56 56),Z6356,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4319,(R (R Z7745 u28 28) u111 111),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5322,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5775 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u108 Z3107 108),Z6580,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4611 u56 56) u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1360,(R Z5424 u93 93),Z1360,Z1360⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5964,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3425,(R Z6840 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),Z4964,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1597,(R (R Z5530 u93 93) u100 100),Z1597,Z1597⟩,⟨(R u54 Z2573 54),Z6138,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3620,Z7051,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4079,Z7390,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5222 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1888,(R Z5657 u100 100),Z1888,Z1888⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6406,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4383 u93 93),Z7806,(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5348 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2082 u100 100) u120 120),Z5810,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3211,Z6670,Z3211,Z3211⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4671,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1390,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1390,Z1390⟩,⟨(R u126 Z2377 126),Z6000,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3456,Z6876,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z775 12),Z4984,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1634,(R Z5558 u93 93),Z1634,Z1634⟩,⟨(R Z2634 u35 35),Z6190,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3707,(R (R Z7079 u80 80) u111 111),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4119,(R (R Z7480 u80 80) u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,Z5271,Z1025,Z1025⟩,⟨Z1928,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1928,Z1928⟩,⟨(R u121 Z2964 121),Z6472,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4435,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),Z5375,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2136,(R Z5833 u117 117),Z2136,Z2136⟩,⟨(R Z3315 u120 120),(R Z6738 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4723 u56 56) u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1461,Z5482,Z1461,Z1461⟩,⟨Z2408,(R Z6044 u80 80),Z2408,Z2408⟩,⟨Z3524,Z6899,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z856 65),Z5013,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,Z6244,Z2674,Z2674⟩,⟨Z3752,(R Z7135 u28 28),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z7158,(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R (R Z5018 u56 56) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5590 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2696 84),Z6264,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z269,Z4215,(R Z7526 u28 28),Z269⟩,⟨Z1047,(R Z5288 u117 117),Z1047,Z1047⟩,⟨(R u54 Z1940 54),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3018,Z6492,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4460 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),Z5381,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5839 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3321,Z6746,Z3321,Z3321⟩⟩,⟨⟨Z654,Z4929,Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5491 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2418,Z6054,Z2418,Z2418⟩,⟨Z3550,(R Z6922 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R Z7252 u28 28),(R u65 Z30 65)⟩,⟨Z909,Z5041,Z909,Z909⟩,⟨(R Z1760 u100 100),(R Z5621 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6328 u80 80),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4283,Z7658,(R u7 Z306 7)⟩,⟨Z1105,(R (R Z5310 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3056 121),(R Z6540 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z485,Z4555,Z485,Z485⟩,⟨Z1320,Z5407,Z1320,Z1320⟩,⟨(R u108 (R u99 Z2224 99) 108),(R (R Z5866 u56 56) u120 120),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3376,(R (R Z6790 u80 80) u111 111),Z3376,Z3376⟩⟩,⟨⟨(R Z702 u80 80),Z4951,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1563,(R Z5512 u93 93),Z1563,Z1563⟩,⟨(R u57 Z2518 57),(R Z6112 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R Z6982 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R Z7302 u80 80),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),Z5200,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1834,Z5641,Z1834,Z1834⟩,⟨(R (R Z2873 u117 117) u120 120),Z6366,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4340,(R Z7761 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1145 7),(R Z5330 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,(R Z5785 u117 117),Z2052,Z2052⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6600,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z538,(R Z4635 u117 117),Z538,Z538⟩,⟨Z1370,(R Z5429 u93 93),Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u61 61),Z5976,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3437,(R Z6847 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z748 71),(R Z4971 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u93 93),(R (R (R Z5539 u56 56) u93 93) u120 120),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2590,Z6162,Z2590,Z2590⟩,⟨Z3656,Z7059,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4091,(R (R Z7444 u28 28) u80 80),(R u12 Z159 12)⟩,⟨(R u84 Z1013 84),(R Z5234 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1898,(R Z5673 u100 100),Z1898,Z1898⟩,⟨(R u121 Z2953 121),Z6418,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4400 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),(R Z5357 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2097 57),(R Z5819 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3258 u111 111),Z6688,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z615,Z4688,Z615,Z615⟩,⟨(R u84 Z1422 84),Z5459,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2388 126),(R Z6018 u111 111),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,(R Z6886 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),Z4990,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1654,(R Z5564 u93 93),Z1654,Z1654⟩,⟨(R u99 Z2647 99),Z6202,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3716,(R Z7097 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R Z7173 u80 80),(R u1 Z12 1)⟩,⟨(R u84 Z894 84),(R Z5025 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1723,Z5598,Z1723,Z1723⟩,⟨(R u54 Z2722 54),Z6288,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z288,Z4227,(R Z7578 u28 28),Z288⟩,⟨(R (R Z1074 u93 93) u117 117),Z5292,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1952,(R (R Z5722 u56 56) u120 120),Z1952,Z1952⟩,⟨(R u57 Z3022 57),Z6502,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z446,Z4467,Z446,Z446⟩,⟨(R u121 Z1270 121),Z5391,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2173 108),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3326,(R Z6761 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4937,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),Z5498,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2427,(R Z6062 u28 28),Z2427,Z2427⟩,⟨Z3568,Z6927,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3859,Z7260,(R (R u65 Z34 65) u67 67)⟩,⟨Z932,Z5046,Z932,Z932⟩,⟨(R Z1764 u100 100),Z5626,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2837,(R (R Z6340 u80 80) u111 111),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z316 7),(R Z4300 u117 117),(R Z7692 u28 28),(R u7 Z316 7)⟩,⟨(R Z1124 u118 118),Z5314,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1993 7),Z5761,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),(R (R Z6558 u28 28) u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4577 u56 56) u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1336,(R (R Z5415 u56 56) u120 120),Z1336,Z1336⟩,⟨(R u108 Z2274 108),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3384,Z6813,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),Z4956,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1577,(R (R Z5517 u93 93) u117 117),Z1577,Z1577⟩,⟨(R u121 Z2542 121),Z6120,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,(R Z6999 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4057,Z7338,(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),(R Z5208 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1843 u35 35) u44 44),Z5646,(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨(R Z2877 u117 117),Z6382,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4359 u56 56) u120 120),Z7771,(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R (R Z5793 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u126 Z3200 126),Z6622,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4640 u56 56) u120 120),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1377,Z5435,Z1377,Z1377⟩,⟨(R Z2321 u61 61),Z5986,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3445,Z6854,Z3445,Z3445⟩⟩,⟨⟨Z762,(R (R (R Z4976 u56 56) u93 93) u120 120),Z762,Z762⟩,⟨Z1614,(R (R Z5547 u93 93) u117 117),Z1614,Z1614⟩,⟨(R Z2608 u118 118),(R Z6174 u80 80),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3668,(R Z7070 u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,Z4099,(R (R Z7451 u28 28) u80 80),Z194⟩,⟨(R u84 Z1017 84),Z5246,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1919,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1919,Z1919⟩,⟨(R u121 Z2957 121),Z6442,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),(R Z5362 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2119 121),Z5823,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3263 u111 111),Z6710,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z623,(R (R (R Z4709 u56 56) u117 117) u120 120),Z623,Z623⟩,⟨(R u84 Z1429 84),(R (R Z5470 u56 56) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2394 126),Z6026,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z6890,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),(R Z5000 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1658 u80 80),(R Z5570 u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u99 Z2656 99),(R Z6222 u111 111),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3733,(R Z7118 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R Z7193 u80 80),(R u1 Z17 1)⟩,⟨(R u84 Z901 84),(R (R Z5033 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1743,Z5609,Z1743,Z1743⟩,⟨(R u54 Z2729 54),(R Z6298 u80 80),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z292,Z4249,(R Z7592 u28 28),Z292⟩,⟨Z1079,(R Z5299 u117 117),Z1079,Z1079⟩,⟨Z1963,(R Z5734 u117 117),Z1963,Z1963⟩,⟨(R u57 Z3032 57),(R Z6524 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z454 12),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1282 u93 93),Z5396,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2189,(R (R Z5854 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3339,Z6771,Z3339,Z3339⟩⟩,⟨⟨Z683,Z4943,Z683,Z683⟩,⟨(R Z1547 u93 93),(R (R (R Z5503 u56 56) u117 117) u120 120),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6082,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3574,(R Z6938 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R Z7284 u111 111),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1808 99),Z5631,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2842,Z6350,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),Z4311,(R Z7740 u28 28),(R u71 Z321 71)⟩,⟨(R Z1128 u118 118),Z5319,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2013 71),Z5768,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6566 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4587,Z493,Z493⟩,⟨Z1340,(R Z5421 u93 93),Z1340,Z1340⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5958,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3390,Z6827,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),Z4961,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1586,(R (R Z5524 u93 93) u100 100),Z1586,Z1586⟩,⟨Z2560,(R Z6130 u28 28),Z2560,Z2560⟩,⟨Z3616,(R Z7043 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4068 u93 93),(R Z7360 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z1005 84),(R Z5218 u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1882,(R (R Z5650 u56 56) u120 120),Z1882,Z1882⟩,⟨(R u57 Z2945 57),Z6396,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4371 u93 93),Z7789,(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5344,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5804 u56 56) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3206 126),(R Z6664 u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4663 u56 56) u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1387,(R (R Z5440 u56 56) u120 120),Z1387,Z1387⟩,⟨(R Z2345 u111 111),Z5994,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3451,Z6869,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z771 12),Z4981,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5551 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2613,Z6182,Z2613,Z2613⟩,⟨Z3690,(R Z7074 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4112 u56 56) u120 120),(R Z7459 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1021 84),(R Z5264 u117 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1924,(R Z5691 u100 100),Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z6452,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4416 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z5372,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2126 121),Z5827,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),Z6732,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z638,(R Z4716 u117 117),Z638,Z638⟩,⟨(R u84 Z1438 84),(R (R Z5478 u56 56) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2405,Z6034,Z2405,Z2405⟩,⟨Z3519,Z6895,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z851 65),(R Z5008 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1680 u35 35),(R Z5575 u93 93),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2666,Z6232,Z2666,Z2666⟩,⟨Z3739,(R Z7129 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R Z7205 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),Z5037,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1756,Z5615,Z1756,Z1756⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6308 u80 80),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z296,Z4272,Z7607,Z296⟩,⟨Z1088,(R (R Z5304 u56 56) u120 120),Z1088,Z1088⟩,⟨(R Z1974 u118 118),Z5742,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3046 121),Z6532,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,(R Z4540 u117 117),Z473,Z473⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5403,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2214 u35 35) u44 44),(R (R Z5860 u56 56) u120 120),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3357,(R (R Z6783 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z696,Z4947,Z696,Z696⟩,⟨Z1556,(R (R Z5507 u56 56) u120 120),Z1556,Z1556⟩,⟨(R (R Z2504 u80 80) u111 111),Z6098,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3589,(R Z6961 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R (R Z7297 u28 28) u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R (R Z5055 u56 56) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),Z5636,(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R Z2850 u56 56),Z6358,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4320,(R Z7746 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z5323 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R (R Z5776 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u108 Z3116 108),Z6584,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4612 u56 56) u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1363 u28 28),(R Z5425 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z5968,Z2295,Z2295⟩,⟨Z3427,(R Z6842 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),Z4965,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1598,(R (R Z5531 u93 93) u100 100),Z1598,Z1598⟩,⟨Z2576,Z6148,Z2576,Z2576⟩,⟨Z3621,(R Z7053 u80 80),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4081,(R (R Z7401 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1009 84),(R Z5227 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1893,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1893,Z1893⟩,⟨(R u121 Z2949 121),Z6408,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4387 u93 93),(R Z7809 u111 111),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R (R Z5349 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2083,Z2083⟩,⟨Z3231,Z6672,Z3231,Z3231⟩⟩,⟨⟨Z599,(R (R Z4681 u56 56) u120 120),Z599,Z599⟩,⟨Z1391,(R Z5452 u100 100),Z1391,Z1391⟩,⟨(R u126 Z2380 126),Z6006,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3458,(R Z6881 u111 111),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z777 12),Z4985,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1637,(R Z5559 u93 93),Z1637,Z1637⟩,⟨(R Z2637 u35 35),Z6192,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3708,(R Z7080 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4191,(R Z7481 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R Z5273 u117 117),Z1032,Z1032⟩,⟨(R u54 Z1930 54),(R Z5696 u100 100),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6476,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4439,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5376,Z1235,Z1235⟩,⟨Z2145,(R Z5834 u117 117),Z2145,Z2145⟩,⟨Z3317,Z6739,Z3317,Z3317⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4724 u56 56) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1464,Z5483,Z1464,Z1464⟩,⟨Z2411,Z6046,Z2411,Z2411⟩,⟨Z3545,Z6900,Z3545,Z3545⟩⟩,⟨⟨Z864,Z5014,Z864,Z864⟩,⟨(R u65 Z1695 65),(R (R Z5583 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2680,Z6248,Z2680,Z2680⟩,⟨Z3754,(R Z7136 u28 28),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R Z7164 u111 111),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z5019,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5591 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2701 84),Z6272,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z270,Z4219,(R (R Z7528 u28 28) u111 111),Z270⟩,⟨Z1049,(R (R Z5289 u56 56) u120 120),Z1049,Z1049⟩,⟨(R u54 Z1943 54),(R Z5707 u100 100),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u57 Z3019 57),(R Z6494 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,Z4461,Z436,Z436⟩,⟨(R u57 Z1248 57),Z5384,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2164 108),(R (R Z5840 u56 56) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3322,Z6753,Z3322,Z3322⟩⟩,⟨⟨Z657,Z4931,Z657,Z657⟩,⟨(R Z1473 u61 61),Z5493,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2423,Z6056,Z2423,Z2423⟩,⟨Z3563,Z6923,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R (R Z7254 u28 28) u111 111),(R u65 Z31 65)⟩,⟨Z910,(R Z5043 u117 117),Z910,Z910⟩,⟨(R Z1761 u100 100),(R (R Z5622 u56 56) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6330 u80 80),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4284,Z7673,(R u7 Z309 7)⟩,⟨Z1108,(R (R Z5311 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R (R Z5751 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3057 121),(R Z6548 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z486,Z4559,Z486,Z486⟩,⟨Z1322,(R (R Z5409 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u108 Z2225 108),(R (R Z5867 u56 56) u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3378,(R Z6791 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z703,(R Z4952 u93 93),Z703,Z703⟩,⟨Z1566,(R Z5513 u93 93),Z1566,Z1566⟩,⟨(R u57 Z2524 57),Z6114,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3596,(R Z6993 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R Z7322 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),(R Z5204 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1837,Z5642,Z1837,Z1837⟩,⟨(R (R Z2874 u117 117) u120 120),Z6368,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z334,Z4343,(R (R Z7766 u28 28) u111 111),Z334⟩,⟨(R u7 Z1146 7),(R Z5332 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u56 56),(R (R Z5786 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3195 126),Z6608,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4636 u117 117),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1372,(R Z5430 u93 93),Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u61 61),Z5978,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3439,Z6848,Z3439,Z3439⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4972 u93 93),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1604,(R Z5543 u93 93),Z1604,Z1604⟩,⟨Z2596,Z6164,Z2596,Z2596⟩,⟨Z3661,Z7060,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4092,(R (R Z7445 u28 28) u80 80),(R Z164 u20 20)⟩,⟨(R u84 Z1014 84),Z5241,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1899,(R (R (R Z5677 u56 56) u100 100) u120 120),Z1899,Z1899⟩,⟨(R u121 Z2954 121),Z6428,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4407 u93 93) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5359 u100 100) u117 117),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2112 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3259,(R Z6702 u111 111),Z3259,Z3259⟩⟩,⟨⟨Z618,(R (R Z4697 u56 56) u120 120),Z618,Z618⟩,⟨Z1424,(R Z5460 u117 117),Z1424,Z1424⟩,⟨(R u126 Z2390 126),(R Z6020 u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3491,Z6887,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z817 1),(R Z4995 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1655 u80 80),(R Z5565 u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u99 Z2649 99),Z6212,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3718,Z7102,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,Z7176,(R u1 Z13 1)⟩,⟨Z895,(R (R Z5026 u56 56) u120 120),Z895,Z895⟩,⟨Z1724,Z5601,Z1724,Z1724⟩,⟨(R u54 Z2723 54),Z6292,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z289,(R Z4240 u117 117),(R Z7588 u28 28),Z289⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5294 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1954,(R (R Z5729 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u57 Z3029 57),Z6512,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z451 12),Z4468,(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R u121 Z1271 121),(R Z5393 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2175 108),(R (R Z5850 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3328,Z6762,Z3328,Z3328⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4938 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R Z5499 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2454,(R Z6064 u28 28),Z2454,Z2454⟩,⟨Z3569,(R Z6934 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7262 u111 111),Z35⟩,⟨Z935,(R Z5047 u117 117),Z935,Z935⟩,⟨(R u99 Z1802 99),(R Z5628 u117 117),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2838,(R Z6342 u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4301 u56 56) u120 120),(R Z7695 u28 28),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),(R Z5315 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R (R Z6560 u28 28) u111 111),Z3071,Z3071⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4579 u56 56) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1337,(R (R Z5416 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u108 Z2280 108),(R (R Z5872 u56 56) u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3385,Z6816,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),Z4958,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1579,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1579,Z1579⟩,⟨(R u121 Z2547 121),Z6124,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z7037,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4059,(R Z7340 u111 111),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),Z5209,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1871,Z1871⟩,⟨(R u57 Z2939 57),Z6384,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4360 u56 56) u120 120),Z7774,(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5338 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,Z5796,Z2071,Z2071⟩,⟨(R u126 Z3202 126),Z6626,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z547 12),Z4644,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1378,Z5436,Z1378,Z1378⟩,⟨Z2339,Z5988,Z2339,Z2339⟩,⟨Z3446,Z6857,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z764 12),(R Z4977 u93 93),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R (R Z5548 u56 56) u93 93) u120 120),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2610,(R Z6176 u80 80),Z2610,Z2610⟩,⟨Z3670,(R Z7071 u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4100,(R (R Z7452 u28 28) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1018 84),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1920 u117 117),(R Z5685 u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2958 121),Z6446,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,Z5367,Z1210,Z1210⟩,⟨(R u121 Z2121 121),(R Z5824 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3291 126),Z6712,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z625,(R (R (R Z4711 u56 56) u117 117) u120 120),Z625,Z625⟩,⟨(R u84 Z1431 84),Z5472,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2402,Z6028,Z2402,Z2402⟩,⟨Z3503,(R Z6891 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),(R Z5001 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,(R Z5571 u93 93),Z1659,Z1659⟩,⟨(R u99 Z2658 99),(R Z6224 u111 111),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3735,Z7123,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R Z7194 u80 80),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),Z5034,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1744,Z5610,Z1744,Z1744⟩,⟨Z2732,(R Z6300 u80 80),Z2732,Z2732⟩⟩,⟨⟨Z293,Z4263,(R (R Z7594 u28 28) u111 111),Z293⟩,⟨(R u54 Z1080 54),(R (R Z5300 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1968,(R (R Z5735 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u57 Z3033 57),Z6526,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z456 12),Z4519,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1288,Z5397,Z1288,Z1288⟩,⟨(R (R Z2210 u35 35) u44 44),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3341,Z6774,Z3341,Z3341⟩⟩,⟨⟨Z684,Z4944,Z684,Z684⟩,⟨Z1553,(R Z5504 u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6084,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3575,(R Z6940 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,Z7285,(R u1 Z40 1)⟩,⟨Z943,(R Z5052 u117 117),Z943,Z943⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),Z5632,(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨Z2843,Z6352,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),(R Z4315 u93 93),(R Z7742 u28 28),(R u71 Z322 71)⟩,⟨Z1129,Z5320,Z1129,Z1129⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5771 u56 56) u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6568 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z497 12),Z4591,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1341,(R Z5422 u93 93),Z1341,Z1341⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5960,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3422,(R Z6829 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),(R Z4962 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1588,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1588,Z1588⟩,⟨(R u54 Z2567 54),(R Z6132 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3618,Z7044,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z87,Z4071,Z7372,Z87⟩,⟨(R u84 Z1006 84),(R (R Z5219 u56 56) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1883,(R (R Z5651 u56 56) u120 120),Z1883,Z1883⟩,⟨(R u57 Z2946 57),Z6400,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4372 u93 93),Z7796,(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5345,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u120 120),Z5806,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3209 126),Z6666,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R (R Z4664 u56 56) u120 120),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1388,Z5441,Z1388,Z1388⟩,⟨Z2346,Z5996,Z2346,Z2346⟩,⟨Z3452,Z6872,Z3452,Z3452⟩⟩,⟨⟨Z772,Z4982,Z772,Z772⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5553 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z6184,Z2620,Z2620⟩,⟨Z3691,(R Z7076 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4115,(R Z7463 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1022 84),(R (R Z5265 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1925,(R Z5692 u100 100),Z1925,Z1925⟩,⟨(R u121 Z2962 121),(R Z6456 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4420 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,Z5373,Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R (R Z5829 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),(R Z6733 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4720 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1443 u76 76),Z5480,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2406,Z6036,Z2406,Z2406⟩,⟨Z3521,Z6896,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5009 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5576 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2668,(R Z6236 u80 80),Z2668,Z2668⟩,⟨Z3741,(R Z7132 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7217 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R Z5038 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1757,Z5616,Z1757,Z1757⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6310 u28 28) u80 80),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z297,Z4275,Z7625,Z297⟩,⟨(R u54 Z1089 54),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1975 u118 118),(R (R Z5744 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3047 121),(R Z6534 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z476,(R (R Z4543 u56 56) u120 120),Z476,Z476⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5404 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u99 Z2217 99) 108),(R (R Z5861 u56 56) u120 120),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3372,(R Z6784 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z699 u80 80),(R Z4948 u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1557,Z5508,Z1557,Z1557⟩,⟨Z2507,Z6100,Z2507,Z2507⟩,⟨Z3591,Z6965,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R Z7298 u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),Z5195,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5637,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2868,Z6360,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z330 71),Z4328,(R Z7747 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R (R Z5324 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2035,Z5778,Z2035,Z2035⟩,⟨(R u108 Z3117 108),(R Z6592 u111 111),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z519,Z4619,Z519,Z519⟩,⟨(R Z1364 u28 28),(R Z5426 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2308,(R Z5970 u80 80),Z2308,Z2308⟩,⟨Z3428,(R Z6843 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),(R Z4966 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1600 u93 93),(R Z5534 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u54 Z2579 54),Z6152,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3632,Z7055,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z4083,(R (R Z7413 u28 28) u80 80),Z141⟩,⟨(R u84 Z1010 84),(R Z5229 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1894,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1894,Z1894⟩,⟨(R u121 Z2950 121),(R Z6410 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4391 u93 93),(R Z7815 u111 111),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5350,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R (R Z5814 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6680 u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z603,(R (R Z4683 u56 56) u120 120),Z603,Z603⟩,⟨Z1392,(R Z5453 u100 100),Z1392,Z1392⟩,⟨(R u126 Z2382 126),Z6008,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,Z6883,Z3469,Z3469⟩⟩,⟨⟨Z778,(R Z4987 u117 117),Z778,Z778⟩,⟨Z1639,(R Z5560 u93 93),Z1639,Z1639⟩,⟨(R u99 Z2642 99),(R Z6194 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3710,(R Z7085 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z247,Z4195,(R Z7491 u28 28),Z247⟩,⟨Z1038,(R (R Z5274 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1931,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6484 u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4443,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5378 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5835 u56 56) u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3318,Z6742,Z3318,Z3318⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4727 u56 56) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5485 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2412,Z6048,Z2412,Z2412⟩,⟨Z3546,Z6901,Z3546,Z3546⟩⟩,⟨⟨Z873,Z5015,Z873,Z873⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6252,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3756,Z7140,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38528 ok38528)
