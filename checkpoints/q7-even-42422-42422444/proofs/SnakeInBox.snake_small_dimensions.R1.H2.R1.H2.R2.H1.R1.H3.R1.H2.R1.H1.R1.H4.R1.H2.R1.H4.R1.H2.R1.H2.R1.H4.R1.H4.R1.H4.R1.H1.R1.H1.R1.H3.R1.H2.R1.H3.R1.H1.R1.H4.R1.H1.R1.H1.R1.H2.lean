import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s26989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026940568519524363) (lf 57349) (lf 57349)) (node (lf 10773132750418740527108) (lf 864793389882146874) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 999900281742016524) (lf 117111747289221) (lf 117111747289221)) (lf 16712130743)) (node (node (lf 13490135177) (lf 1116976278928293912) (lf 13490135177) (lf 13490135177)) (node (lf 103915460010125) (lf 9150539935839179931724) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996941) (lf 6494019608349008805910) (lf 5167996941) (lf 5167996941)) (lf 3391773)) (node (node (lf 14161191059) (lf 100067101294636) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 1103489671583268896) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839052823) (lf 891800694129475616) (lf 5839052823) (lf 5839052823)) (lf 3260753)) (node (node (lf 828746454143238280) (lf 9150485879449511854132) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738356244535) (lf 7305766411889671651336) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047258211) (lf 999903577860980798) (lf 7047258211) (lf 7047258211)) (lf 810742494416699403))) (node (node (node (lf 1597573) (lf 1116976278524887064) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 12483280954) (lf 1368103) (lf 1368103)) (node (lf 118210990497987) (lf 828747003763834900) (lf 118210990497987) (lf 118210990497987)) (lf 210015244697694)) (node (node (lf 94567664820356) (lf 12214255644) (lf 94567664820356) (lf 94567664820356)) (node (lf 11215908654132681342992) (lf 981901275455766612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280989720716) (lf 855766399552307222) (lf 990906280989720716) (lf 990906280989720716)) (lf 3326247)) (node (node (lf 99516071190661) (lf 900814490319781932) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 5534689829625983565832) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120885333) (lf 882806693175001126) (lf 8120885333) (lf 8120885333)) (lf 3342687)) (node (node (lf 18143888236557) (lf 136351522422836) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 5903624713299868942348) (lf 175926223028256) (lf 175926223028256)) (lf 57731273498697) (lf 954862082686615563))) (node (node (node (lf 2483200005) (lf 6863008534118911098904) (lf 2483200005) (lf 2483200005)) (node (lf 12416491657) (lf 116561118134336) (lf 12416491657) (lf 12416491657)) (node (lf 5436416069) (lf 7453250299084138692628) (lf 5436416069) (lf 5436416069)) (lf 3383707)) (node (node (lf 1179782) (lf 105561572507676) (lf 1179782) (lf 1179782)) (node (lf 3959873587) (lf 136354072559706) (lf 3959873587) (lf 3959873587)) (node (lf 114912656949392) (lf 828755800259641370) (lf 114912656949392) (lf 114912656949392)) (lf 3522869)) (node (node (lf 84023517546408279781031942) (lf 136350985551916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622837) (lf 675614717875765256) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 855785096081817648) (lf 121510733373595) (lf 121510733373595)) (lf 3375481)) (node (node (lf 6375858207) (lf 105565330604086) (lf 6375858207) (lf 6375858207)) (node (lf 9445602263833815416992) (lf 6493929530858903093260) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 17248690353) (lf 900822184887795723))) (node (node (node (lf 581639) (lf 7896125281440327368728) (lf 581639) (lf 581639)) (node (lf 102266125508770) (lf 9150503904843137646664) (lf 102266125508770) (lf 102266125508770)) (node (lf 110514207752328) (lf 7453178242589612261398) (lf 110514207752328) (lf 110514207752328)) (lf 3293455)) (node (node (lf 10805715081) (lf 835612) (lf 10805715081) (lf 10805715081)) (node (lf 103915996995749) (lf 1103490769484300296) (lf 103915996995749) (lf 103915996995749)) (node (lf 1744981) (lf 6494019613846566944800) (lf 1744981) (lf 1744981)) (lf 3522881)) (node (node (lf 1677910025) (lf 102266661453876) (lf 1677910025) (lf 1677910025)) (node (lf 105015911276699) (lf 6272631650169745866760) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913148743045081579550) (lf 107764488405060) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 963853892201398296)) (node (node (lf 2885984291) (lf 117659958689846) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 8191075021639542636556) (lf 1613893) (lf 1613893)) (lf 2040053) (lf 954875276826345483)))) (node (node (node (node (lf 548869) (lf 1106022) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 900822188511789114) (lf 15369281699) (lf 15369281699)) (node (lf 7822338331541218279556) (lf 8191210129628363997196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 206716307161192)) (node (node (lf 352267) (lf 11543085084) (lf 352267) (lf 352267)) (node (lf 846771849111306380) (lf 119860458373196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082885) (lf 7010555464011580047382) (lf 114912724082885) (lf 114912724082885)) (lf 3178785)) (node (node (lf 12013756563) (lf 7527109346167288709164) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 134703463465030) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 828753601907441700) (lf 122609976631447) (lf 122609976631447)) (lf 3490133)) (node (node (lf 50031738724379) (lf 8412634130898297126964) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956079) (lf 7305793433487435923464) (lf 69823350956079) (lf 69823350956079)) (node (lf 6778560549) (lf 999906876395864132) (lf 6778560549) (lf 6778560549)) (lf 918828887084204043))) (node (node (node (lf 1335443) (lf 7527046284777389129752) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 1116994970625966138) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117661100425350) (lf 6272613642368306118676) (lf 117661100425350) (lf 117661100425350)) (lf 2105593)) (node (node (lf 112161729912964) (lf 954865381221548060) (lf 112161729912964) (lf 112161729912964)) (node (lf 1450157) (lf 14228111444) (lf 1450157) (lf 1450157)) (node (lf 5302214727) (lf 999881587628425238) (lf 5302214727) (lf 5302214727)) (lf 3309867)) (node (node (lf 810731505810817156) (lf 112161729380396) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076626847213796245654) (lf 6272559592575707807752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120885273) (lf 999900283486847014) (lf 8120885273) (lf 8120885273)) (lf 3359079)) (node (node (lf 1279039888305635348) (lf 1116991671688282164) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691389105) (lf 6493920523659648335884) (lf 106115691389105) (lf 106115691389105)) (lf 1621361843598295112) (lf 12080701492))) (node (node (node (lf 11074084997) (lf 819738703521300504) (lf 11074084997) (lf 11074084997)) (node (lf 96768164659336) (lf 119859653066816) (lf 96768164659336) (lf 96768164659336)) (node (lf 4899512329) (lf 855785094202769428) (lf 4899512329) (lf 4899512329)) (lf 3260681)) (node (node (lf 3288473613) (lf 109959619084316) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 15301853284) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 8191210137324945391642) (lf 6107619411) (lf 6107619411)) (lf 3522871)) (node (node (lf 118209782145171) (lf 1116987273641771052) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622809) (lf 7453178234893030866952) (lf 16711622809) (lf 16711622809)) (node (lf 120410684874907) (lf 855780693203468336) (lf 120410684874907) (lf 120410684874907)) (lf 3473785)) (node (node (lf 87045020344130017658339344) (lf 7527172402059630149686) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 6272586616372495335436) (lf 5033746499) (lf 5033746499)) (lf 679987) (lf 963872580610506763))) (node (node (node (lf 1630343) (lf 116558433779736) (lf 1630343) (lf 1630343)) (node (lf 3288703019) (lf 9150539933640156676168) (lf 3288703019) (lf 3288703019)) (node (lf 99739700883462732043010058) (lf 7010483406417541988374) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3227925)) (node (node (lf 14027071633) (lf 136347898544156) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759972) (lf 1103463281961631756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 855785095008075808) (lf 117112149942421) (lf 117112149942421)) (lf 3162439)) (node (node (lf 2214797321) (lf 7379562419573154644020) (lf 2214797321) (lf 2214797321)) (node (lf 855787295844221082) (lf 6494019600652427411464) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1827034) (lf 936859785516154954) (lf 1827034) (lf 1827034)) (lf 94560953008139)) (node (node (lf 12013838499) (lf 119858981978166) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342723) (lf 828753600296828940) (lf 112713432342723) (lf 112713432342723)) (lf 2023543) (lf 1026932871938015243)))) (node (node (node (node (lf 548875) (lf 1106046) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 918836587021303866) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167501956) (lf 891789699013197836) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 140754200461496)) (node (node (lf 80999653353768227677749252) (lf 918833285130780700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 136353133035596) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301381) (lf 855785094336987158) (lf 121510062301381) (lf 121510062301381)) (lf 3326241)) (node (node (lf 29139004497941) (lf 837764097147093036) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 134703328591940) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 792723701350400036) (lf 135804653068439) (lf 135804653068439)) (lf 3293529)) (node (node (lf 85232590831888008332066826) (lf 9150539922645040398388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935583414) (lf 7674737322161552801800) (lf 105565935583414) (lf 105565935583414)) (lf 134155788370084) (lf 11543830572))) (node (node (node (lf 1089541) (lf 9150359763266782461976) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 9150485886046581620800) (lf 11879637157) (lf 11879637157)) (node (lf 57729259987013) (lf 720657311219318804) (lf 57729259987013) (lf 57729259987013)) (lf 3195139)) (node (node (lf 647185) (lf 102263037575196) (lf 647185) (lf 647185)) (node (lf 12953460881) (lf 125358687682646) (lf 12953460881) (lf 12953460881)) (node (lf 12396576851988690042896) (lf 7010483408616565243930) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3260721)) (node (node (lf 954862087049461892) (lf 8412670155297269645356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639157) (lf 666607518621007880) (lf 12416639157) (lf 12416639157)) (node (lf 8120770585) (lf 891803992664358950) (lf 8120770585) (lf 8120770585)) (lf 3342697)) (node (node (lf 2214846487) (lf 7822257256844736544822) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 7305577262904345001996) (lf 141300197744801) (lf 141300197744801)) (lf 15235375275) (lf 864791188308672523))) (node (node (node (lf 13221601413) (lf 9150422813661565763608) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 12885934144) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 891794097059708948) (lf 57729796874249) (lf 57729796874249)) (lf 3195149)) (node (node (lf 5435957257) (lf 112158642372636) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 1117018060370149476) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 6493992592248802672672) (lf 14698586323) (lf 14698586323)) (lf 3522875)) (node (node (lf 963870386017198214) (lf 7084369478396991160372) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414164371814629418) (lf 6493974564656153624584) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 990912328639266970) (lf 909831590682116158) (lf 990912328639266970) (lf 990912328639266970)) (lf 3416479)) (node (node (lf 106113677861009) (lf 7822338321638029361206) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161584323) (lf 7453178237092054122508) (lf 14161584323) (lf 14161584323)) (lf 2007251) (lf 12885426183))) (node (node (node (lf 79791760533807327459983364) (lf 963853891597418520) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288702989) (lf 125357748158536) (lf 3288702989) (lf 3288702989)) (node (lf 13758980291) (lf 6272631657866327261206) (lf 13758980291) (lf 13758980291)) (lf 3277079)) (node (node (lf 1543675923) (lf 8412526040109193527340) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 1103478675661520916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 936849888300892192) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293511)) (node (node (lf 88520954929289) (lf 8412580087702768582708) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559227) (lf 792708308187611144) (lf 12953559227) (lf 12953559227)) (node (lf 6913040483) (lf 7674728344649111994430) (lf 6913040483) (lf 6913040483)) (lf 112155286536203)) (node (node (lf 15235080355) (lf 12214845494) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 828755799320117260) (lf 125907840311491) (lf 125907840311491)) (lf 8121147447) (lf 981901273039798283)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954846689523630104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 117660227125306) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 828744804740546580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007261)) (node (node (lf 95117487743109) (lf 98964502642716) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 112158642585676) (lf 1450033) (lf 1450033)) (node (lf 990906280989769924) (lf 101165136936982) (lf 990906280989769924) (lf 990906280989769924)) (lf 3211559)) (node (node (lf 83418980732527781374738436) (lf 864785694911365164) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 6493884492663606050824) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 8191246171619522560036) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211615)) (node (node (lf 14631002258) (lf 963869283149594676) (lf 14631002258) (lf 14631002258)) (node (lf 12819316918) (lf 936823496263729160) (lf 12819316918) (lf 12819316918)) (lf 13208400238713586335814) (lf 819754091852234763))) (node (node (node (lf 4630585349) (lf 98966247473176) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 112163071557696) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 738671709728833556) (lf 44535120453641) (lf 44535120453641)) (lf 3293443)) (node (node (lf 647199) (lf 963875879145439260) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 1026938371241181270) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 7305649328194964455450) (lf 14027432137) (lf 14027432137)) (lf 3391797)) (node (node (lf 47832447000599) (lf 963864886713696300) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 828744803935240200) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224275482) (lf 909828291207708714) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391859)) (node (node (lf 4228112411) (lf 9150422830154240180278) (lf 4228112411) (lf 4228112411)) (node (lf 7121298999747529801888) (lf 666609717644263436) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 630829) (lf 12214919222))) (node (node (node (lf 7231862348606289805445) (lf 9150449835259330035736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 1116998269160849472) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455614601) (lf 5903651740395191353366) (lf 114912455614601) (lf 114912455614601)) (lf 3162383)) (node (node (lf 9731940489) (lf 116556688949276) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 1103472077786349576) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 738678306798600224) (lf 14430134467) (lf 14430134467)) (lf 3375425)) (node (node (lf 13745439023113) (lf 9150404814656219037748) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559963) (lf 7305631303900850290696) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832804045) (lf 891820490707484740) (lf 14832804045) (lf 14832804045)) (lf 3441023)) (node (node (lf 12886220944) (lf 8412634131997808754742) (lf 12886220944) (lf 12886220944)) (node (lf 15235342531) (lf 6493974566855176880140) (lf 15235342531) (lf 15235342531)) (lf 1859795) (lf 954873077803057163))) (node (node (node (lf 13490004101) (lf 136349643374616) (lf 13490004101) (lf 13490004101)) (node (lf 103915460059301) (lf 1026930674659786824) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 738672809240461334) (lf 1679437) (lf 1679437)) (lf 3244315)) (node (node (lf 5570224147) (lf 7084369473998944649260) (lf 5570224147) (lf 5570224147)) (node (lf 65424633159703) (lf 134700107366420) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151175) (lf 7305793446681575456800) (lf 5839151175) (lf 5839151175)) (lf 3342667)) (node (node (lf 101715631349909) (lf 7822320306140008218676) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559213) (lf 936849886690279432) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 891817186803892286) (lf 15369789603) (lf 15369789603)) (lf 229387)) (node (node (lf 1351717) (lf 7379562422871689527354) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 855785093665898508) (lf 125908377215173) (lf 125908377215173)) (lf 7986798679) (lf 981902375571374166))))) (node (node (node (node (node (lf 90117) (lf 119855223881739) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 9150449853951027707962) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 101164465848332) (lf 125907840311429) (lf 125907840311429)) (lf 16577650871)) (node (node (lf 7379382255801213173892) (lf 819749693805658140) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 846773498580123812) (lf 117661435084876) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388872717) (lf 7453250300183650320406) (lf 44535388872717) (lf 44535388872717)) (lf 3440925)) (node (node (lf 10403111059) (lf 8412535047308448284716) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503480342) (lf 134700912672800) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 47834326425623) (lf 909815092638990368) (lf 47834326425623) (lf 47834326425623)) (lf 3342673)) (node (node (lf 828750302635278472) (lf 900818889976905780) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 69823350956091) (lf 7674701293364533772296) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806309) (lf 7674737355146901635140) (lf 6778806309) (lf 6778806309)) (lf 819749693805658123))) (node (node (node (lf 1204359) (lf 6641602569237720039448) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 9150611983537613340730) (lf 56628540203047) (lf 56628540203047)) (node (lf 963880284776317062) (lf 7010456383720266088468) (lf 963880284776317062) (lf 963880284776317062)) (lf 210015244697662)) (node (node (lf 112159850864772) (lf 100064014286876) (lf 112159850864772) (lf 112159850864772)) (node (lf 1369129474381430800) (lf 125358553464916) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5436465227) (lf 7305793441184017317910) (lf 5436465227) (lf 5436465227)) (lf 3162411)) (node (node (lf 117108257235077) (lf 9150485875051465343020) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 5682263782215928414216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167513) (lf 891813892429758502) (lf 5839167513) (lf 5839167513)) (lf 3514795)) (node (node (lf 15944730714125) (lf 12080627764) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 6051198665889813790732) (lf 175926222913568) (lf 175926222913568)) (lf 66527500755017) (lf 963869285364187188))) (node (node (node (lf 4630683653) (lf 7084369463003828371480) (lf 4630683653) (lf 4630683653)) (node (lf 12416589961) (lf 9150539929242110165056) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874309) (lf 765693307493105684) (lf 57729796874309) (lf 57729796874309)) (lf 3178761)) (node (node (lf 1187857) (lf 13422362652) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 14630764634) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 7453250302382673575962) (lf 1728595) (lf 1728595)) (lf 3359031)) (node (node (lf 100615582834835) (lf 11543756844) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526425) (lf 5903651732698609958920) (lf 12953526425) (lf 12953526425)) (node (lf 122610245066955) (lf 999900284157935664) (lf 122610245066955) (lf 122610245066955)) (lf 3408249)) (node (node (lf 1318945) (lf 8412580088802280210486) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 828744804203675660) (lf 1597507) (lf 1597507)) (lf 17181573296) (lf 918836583665713163))) (node (node (node (lf 1122439) (lf 112160387203096) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 918844283602698312) (lf 1417261) (lf 1417261)) (node (lf 114362699792520) (lf 6051252714582900473878) (lf 114362699792520) (lf 114362699792520)) (lf 3326223)) (node (node (lf 11879456905) (lf 16643981340) (lf 11879456905) (lf 11879456905)) (node (lf 99517816152213) (lf 1103496267042521096) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933397) (lf 765699904562872352) (lf 5704933397) (lf 5704933397)) (lf 3547567)) (node (node (lf 18143619751945) (lf 8412553066105004310580) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911211163) (lf 6493992579054663139336) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357382309134366) (lf 936857586492899398) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 10201653272)) (node (node (lf 2886000675) (lf 8412679167994082541622) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 6272631652368769122316) (lf 55531042054213) (lf 55531042054213)) (lf 2007269) (lf 981896874993221643)))) (node (node (node (node (lf 548871) (lf 835595) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 112162668904506) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 855760901994168332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140754200477940)) (node (node (lf 614411) (lf 1026915279751708700) (lf 614411) (lf 614411)) (node (lf 846773498580074636) (lf 9150566957436944203852) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082829) (lf 7305703369191469744150) (lf 114912724082829) (lf 114912724082829)) (lf 3211553)) (node (node (lf 14161240211) (lf 102266124582956) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 16443179112) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 828755800930730020) (lf 118211661586583) (lf 118211661586583)) (lf 3539285)) (node (node (lf 50031738740763) (lf 918833288486420532) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705591) (lf 7674728314962298044424) (lf 69823216705591) (lf 69823216705591)) (node (lf 13134550210374361710628) (lf 936857581124190278) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 954857684640038923))) (node (node (node (lf 1597587) (lf 7895981166252251250712) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 7527172407557188288576) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646665) (lf 6493974571253223391252) (lf 1646665) (lf 1646665)) (lf 17249018049)) (node (node (lf 139275) (lf 12482723868) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 1026937271729553492) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989323) (lf 6051252716781923729434) (lf 6375989323) (lf 6375989323)) (lf 3178801)) (node (node (lf 954846693886673028) (lf 9150503889449974857772) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 6493920521460625080328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120868937) (lf 101166210678822) (lf 8120868937) (lf 8120868937)) (lf 3424615)) (node (node (lf 1279038238836817932) (lf 98964503052340) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389089) (lf 828743704692031500) (lf 106115691389089) (lf 106115691389089)) (lf 1859787) (lf 1026919677798285323))) (node (node (node (lf 13221568645) (lf 7084387477402337886232) (lf 13221568645) (lf 13221568645)) (node (lf 101166211170440) (lf 125357211287616) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259970569) (lf 882806691967041556) (lf 57729259970569) (lf 57729259970569)) (lf 3293449)) (node (node (lf 5435957261) (lf 13690830876) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 16643981414) (lf 12550856883) (lf 12550856883)) (node (lf 5839151171) (lf 855768598575562778) (lf 5839151171) (lf 5839151171)) (lf 3359035)) (node (node (lf 819738705199775878) (lf 94566456541228) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9150449853405433594008) (lf 693629116385280008) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 999920078253867210) (lf 8191246178216592326704) (lf 999920078253867210) (lf 999920078253867210)) (lf 3539321)) (node (node (lf 10625473221738958618640) (lf 109963377180726) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5570617411) (lf 828747003226963980) (lf 5570617411) (lf 5570617411)) (lf 1666396739890462770) (lf 981886979388424203))) (node (node (node (lf 1122313) (lf 8412670144302153367576) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 954873080621727816) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175202411205714526218) (lf 7305631311597431685142) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3162391)) (node (node (lf 14027202705) (lf 7379508371979579588652) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759956) (lf 1103490769752735756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 882806692772347936) (lf 121510330671253) (lf 121510330671253)) (lf 3211591)) (node (node (lf 88520954929301) (lf 7527136372163099492404) (lf 88520954929301) (lf 88520954929301)) (node (lf 855787295844155546) (lf 7010528434717234380808) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1827030) (lf 999913478834339920) (lf 1827030) (lf 1827030)) (lf 98959536390155)) (node (node (lf 15235063971) (lf 125356540198966) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853827) (lf 7010510422517748121612) (lf 117111478853827) (lf 117111478853827)) (lf 8523817079) (lf 112158642372619)))) (node (node (node (node (lf 286739) (lf 125352782102539) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 116560715481146) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 909804097522712588) (lf 1630279) (lf 1630279)) (lf 2105589)) (node (node (lf 81000833945388945089052676) (lf 12080021532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 13691240524) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 891813891356016662) (lf 114912724033677) (lf 114912724033677)) (lf 3195173)) (node (node (lf 46731190542357) (lf 105564659515436) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 5460866824533992112136) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 855774096133701668) (lf 135804116066455) (lf 135804116066455)) (lf 3359067)) (node (node (lf 85232590957989897410068490) (lf 954862085505450036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935583414) (lf 8191246156226359771144) (lf 105565935583414) (lf 105565935583414)) (lf 1099004218327990436) (lf 11543085067))) (node (node (node (lf 872488965) (lf 774702707247513624) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 900825487046672448) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 6272631656766815633428) (lf 40136939708425) (lf 40136939708425)) (lf 3227907)) (node (node (lf 253963) (lf 900825483422728220) (lf 253963) (lf 253963)) (node (lf 1581233) (lf 14362132566) (lf 1581233) (lf 1581233)) (node (lf 12396576851988690042896) (lf 7305631313796454940698) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3309873)) (node (node (lf 954862087250813060) (lf 954857687458938924) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107974297) (lf 5903633718300100444168) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549285556453179416) (lf 828759099868315690) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3285391)) (node (node (lf 4228128799) (lf 102266795671606) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 7453151215494289850380) (lf 106115557171361) (lf 106115557171361)) (lf 15168258218) (lf 918834384642424843))) (node (node (node (lf 11074183301) (lf 837753102030815256) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 9150611986836148224064) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047028745) (lf 7674755343157132083220) (lf 7047028745) (lf 7047028745)) (lf 3244301)) (node (node (lf 3288604689) (lf 14227767324) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 1103458883646619656) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 828752502127362080) (lf 14295916739) (lf 14295916739)) (lf 3244351)) (node (node (lf 963870385950048390) (lf 7379517383576880857140) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814629402) (lf 828750301493461000) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999919527894007962) (lf 936853188446388286) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359103)) (node (node (lf 105563922038928) (lf 7896125297933001785398) (lf 105563922038928) (lf 105563922038928)) (node (lf 15235326147) (lf 693631315408535564) (lf 15235326147) (lf 15235326147)) (lf 2023651) (lf 12886007872))) (node (node (node (lf 9740205138888510980100) (lf 119856968712216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3020201997) (lf 13422608456) (lf 3020201997) (lf 3020201997)) (node (lf 14698520779) (lf 6493992586751244533782) (lf 14698520779) (lf 14698520779)) (lf 3293463)) (node (node (lf 1812111379) (lf 9150395803058917769260) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 134702523645972) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 999900283084193824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3342663)) (node (node (lf 101715631349911) (lf 9150449850652492824628) (lf 101715631349911) (lf 101715631349911)) (node (lf 12685107381) (lf 855785093397463048) (lf 12685107381) (lf 12685107381)) (node (lf 6778806339) (lf 882809987549134910) (lf 6778806339) (lf 6778806339)) (lf 116557292929052)) (node (node (lf 12013887651) (lf 1026920779055136822) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 7305676342096147333132) (lf 125908377182403) (lf 125908377182403)) (lf 8523800679) (lf 14228185172)))) (node (node (node (node (lf 1106053) (lf 10200776728) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 125356808634426) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 7010438369321756573716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2007229)) (node (node (lf 112709673787525) (lf 837769590141796380) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622125) (lf 1117004866230616140) (lf 35737416622125) (lf 35737416622125)) (node (lf 936861435992506508) (lf 7305766419586253045782) (lf 936861435992506508) (lf 936861435992506508)) (lf 3227943)) (node (node (lf 99516071190675) (lf 7527172396562072010796) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642742935) (lf 7010393326728413020168) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 828755801064947750) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244383)) (node (node (lf 14631256219) (lf 119858847760436) (lf 14631256219) (lf 14631256219)) (node (lf 1581121) (lf 999873891047030792) (lf 1581121) (lf 1581121)) (lf 13208400238713586335782) (lf 837768490630152203))) (node (node (node (lf 1409392645) (lf 8412526029114077249560) (lf 1409392645) (lf 1409392645)) (node (lf 12416508041) (lf 8412634137495366893632) (lf 12416508041) (lf 12416508041)) (node (lf 7047028807) (lf 828753600833699860) (lf 7047028807) (lf 7047028807)) (lf 3318163)) (node (node (lf 647215) (lf 12885426204) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 1117010363788755030) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 6272640667264605274138) (lf 114912724066449) (lf 114912724066449)) (lf 3424565)) (node (node (lf 84022336846697872777953286) (lf 119858310889516) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622839) (lf 7010438362724686807048) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 101166479114282) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424627)) (node (node (lf 6375596059) (lf 7379562420672666271798) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545776) (lf 5903633720499123699724) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2105553) (lf 12214255627))) (node (node (node (lf 73735) (lf 864774699795087384) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 112163608428616) (lf 11611234467) (lf 11611234467)) (node (lf 114912455598217) (lf 6272586621870053474326) (lf 114912455598217) (lf 114912455598217)) (lf 3211535)) (node (node (lf 10805715085) (lf 14362001436) (lf 10805715085) (lf 10805715085)) (node (lf 169328347856932) (lf 1103478674856214536) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134419) (lf 828753601639006240) (lf 14430134419) (lf 14430134419)) (lf 3408193)) (node (node (lf 1677910037) (lf 819754096684089396) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648923) (lf 7674566185375712411656) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510666338508) (lf 909834889216999492) (lf 121510666338508) (lf 121510666338508)) (lf 3539327)) (node (node (lf 105563922038928) (lf 918834387998048310) (lf 105563922038928) (lf 105563922038928)) (node (lf 14161633475) (lf 828750301761896460) (lf 14161633475) (lf 14161633475)) (lf 1859763) (lf 13422362631))) (node (node (node (lf 10268844169) (lf 10201579544) (lf 10268844169) (lf 10268844169)) (node (lf 95119232770189) (lf 109959619330120) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 828753600967917590) (lf 44535388921925) (lf 44535388921925)) (lf 3277083)) (node (node (lf 10134659219) (lf 7822239236948668891180) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 1103489670912180246) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6376054855) (lf 882793494874718240) (lf 6376054855) (lf 6376054855)) (lf 3178833)) (node (node (lf 101715094446217) (lf 109963242962996) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 999900281473581064) (lf 12685058221) (lf 12685058221)) (node (lf 1859779) (lf 909831585313407038) (lf 1859779) (lf 1859779)) (lf 125353386082332)) (node (node (lf 55528894275619) (lf 7527136375461634375738) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111478853765) (lf 882806691430170636) (lf 117111478853765) (lf 117111478853765)) (lf 7986798647) (lf 14362402902))))) (node (node (node (node (node (lf 155653) (lf 15301927012) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 109963645616186) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 7305766414088694906892) (lf 125908377182341) (lf 125908377182341)) (lf 136356019486902)) (node (node (lf 106507) (lf 900814488306286620) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 9150548943038434689100) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436448781) (lf 765694407004733462) (lf 5436448781) (lf 5436448781)) (lf 3490077)) (node (node (lf 12013723795) (lf 819749698637578284) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 134702523793446) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641372183) (lf 936836690403262496) (lf 52232641372183) (lf 52232641372183)) (lf 3375445)) (node (node (lf 828750302635262088) (lf 7896125296833490157620) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738356211759) (lf 8191210127429340741640) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047258149) (lf 891820485338775620) (lf 7047258149) (lf 7047258149)) (lf 837764092583575563))) (node (node (node (lf 1335431) (lf 6715389545532692463640) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 1026922978078392378) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 109964519030918) (lf 693635713455046676) (lf 109964519030918) (lf 109964519030918)) (lf 1720444884563509310)) (node (node (lf 918828891648401540) (lf 864793387331960860) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953460909) (lf 14227914836) (lf 12953460909) (lf 12953460909)) (node (lf 5436465223) (lf 8191246163922941165590) (lf 5436465223) (lf 5436465223)) (lf 3195179)) (node (node (lf 117110136316053) (lf 900814491930394668) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 5903624711100845686792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120885321) (lf 909828290939273254) (lf 8120885321) (lf 8120885321)) (lf 3391845)) (node (node (lf 18143888187405) (lf 1026919677932896308) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421881) (lf 6124985642184786214924) (lf 106115691421881) (lf 106115691421881)) (lf 66527500738633) (lf 963869282075574283))) (node (node (node (lf 9463472261) (lf 100065759117336) (lf 9463472261) (lf 9463472261)) (node (lf 828759099600830600) (lf 954868682575216704) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 828759098391920660) (lf 44535120437257) (lf 44535120437257)) (lf 3211529)) (node (node (lf 1140957193) (lf 1026930672914726940) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 15301656676) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 7453277323980437848090) (lf 5839167571) (lf 5839167571)) (lf 3408183)) (node (node (lf 118207768879251) (lf 9150611975841031946284) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711688377) (lf 6272586614173472079880) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 101166881767472) (lf 122610245066907) (lf 122610245066907)) (lf 3424633)) (node (node (lf 35736342732825) (lf 864791190858891318) (lf 35736342732825) (lf 35736342732825)) (node (lf 4765294659) (lf 7010438364923710062604) (lf 4765294659) (lf 4765294659)) (lf 974899) (lf 954865384644313146))) (node (node (node (lf 1237127) (lf 8412634115505134338072) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 116561655005256) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362699776136) (lf 6493974572352735019030) (lf 114362699776136) (lf 114362699776136)) (lf 3178773)) (node (node (lf 14026940553) (lf 1032220) (lf 14026940553) (lf 14026940553)) (node (lf 101716973625493) (lf 1103503963624030216) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704818709) (lf 828759099197227040) (lf 5704818709) (lf 5704818709)) (lf 3195205)) (node (node (lf 2214797333) (lf 9150422829054728552500) (lf 2214797333) (lf 2214797333)) (node (lf 102816351084699) (lf 738665112659066888) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967062742) (lf 999907981276201030) (lf 14967062742) (lf 14967062742)) (lf 10200743947)) (node (node (lf 11208532131) (lf 9150548930943806783542) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 738667311682322444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2007253) (lf 13691314252)))) (node (node (node (node (lf 155659) (lf 16644104312) (lf 155659) (lf 155659)) (node (lf 125906229436579) (lf 8412634134196832010298) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670170696942895236) (lf 7305793435686459179020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1153058410315284664)) (node (node (lf 1155085) (lf 94566456066076) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 125358016593996) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849541) (lf 8191147084731138834454) (lf 121509793849541) (lf 121509793849541)) (lf 3244321)) (node (node (lf 7748434236364146507923) (lf 8412553061706957799468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 134702925938750) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 7453250307880231714852) (lf 135804653068487) (lf 135804653068487)) (lf 3227993)) (node (node (lf 50031738707987) (lf 116560312827956) (lf 50031738707987) (lf 50031738707987)) (node (lf 96111964126363120197550110) (lf 882780300735184904) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 125909316706469) (lf 999907975907491910) (lf 125909316706469) (lf 125909316706469)) (lf 963864884028997643))) (node (node (node (lf 1597603) (lf 94568200896536) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 109964048269376) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 828750302298767380) (lf 44535120453701) (lf 44535120453701)) (lf 2105537)) (node (node (lf 253969) (lf 1026922976333217820) (lf 253969) (lf 253969)) (node (lf 12953460909) (lf 116556689096788) (lf 12953460909) (lf 12953460909)) (node (lf 6375989319) (lf 6272613645666841002010) (lf 6375989319) (lf 6375989319)) (lf 3211569)) (node (node (lf 954862087250813074) (lf 918828890439909420) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653868811560468630) (lf 828743704423596040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5704851481) (lf 8191210143922015158310) (lf 5704851481) (lf 5704851481)) (lf 3457383)) (node (node (lf 1279039888305586188) (lf 1116991672091082804) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 141300197744825) (lf 7010429357724455305228) (lf 141300197744825) (lf 141300197744825)) (lf 1859755) (lf 98964502642699))) (node (node (node (lf 10000375941) (lf 7822257240352062128152) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275464) (lf 12885737536) (lf 101166882275464) (lf 101166882275464)) (node (lf 7047094345) (lf 101165002719252) (lf 7047094345) (lf 7047094345)) (lf 3326217)) (node (node (lf 2214731785) (lf 1026932871938015260) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 1032294) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 7305793443383040573466) (lf 6107586627) (lf 6107586627)) (lf 3391803)) (node (node (lf 963853893275631750) (lf 1116987274044571692) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 6051252706886319079432) (lf 1531963) (lf 1531963)) (node (lf 999920078253867162) (lf 891809490222497840) (lf 999920078253867162) (lf 999920078253867162)) (lf 3187075)) (node (node (lf 10625612834976808796176) (lf 900819987877920822) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 7010456379322219577356) (lf 13356277955) (lf 13356277955)) (lf 2023669) (lf 1026922976333217803))) (node (node (node (lf 40133852209157) (lf 9150539907251877609496) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055082509) (lf 117661166649416) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500754599946) (lf 8191075027137100775446) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3211543)) (node (node (lf 7674638256168252833928) (lf 7527082324569524437036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9002839869819446395028) (lf 1103472078591655956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 891813892027105312) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227975)) (node (node (lf 84122774184073) (lf 8043645206227906461748) (lf 84122774184073) (lf 84122774184073)) (node (lf 846779546229620890) (lf 765686710423339016) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967062742) (lf 122058139566174) (lf 14967062742) (lf 14967062742)) (lf 100059182235659)) (node (node (lf 11476983971) (lf 12214648886) (lf 11476983971) (lf 11476983971)) (node (lf 125907571876035) (lf 7305658327697637818380) (lf 125907571876035) (lf 125907571876035)) (lf 8121147495) (lf 963886877550231636)))) (node (node (node (node (lf 548883) (lf 810731499300290584) (lf 548883) (lf 548883)) (node (lf 12148056197) (lf 9150539925943575281722) (lf 12148056197) (lf 12148056197)) (node (lf 56630687899719) (lf 5903633724897170210836) (lf 56630687899719) (lf 56630687899719)) (lf 2105565)) (node (node (lf 81000834017446539126980612) (lf 1026919677798285340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 9150611993433217990732) (lf 4228243499) (lf 4228243499)) (node (lf 121510062301325) (lf 936849887629803542) (lf 121510062301325) (lf 121510062301325)) (lf 3227941)) (node (node (lf 46732801155093) (lf 8412580083304722071596) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 6051162634893771505672) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 7305793448880598712356) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3391835)) (node (node (lf 120409073868947) (lf 117659824472116) (lf 120409073868947) (lf 120409073868947)) (node (lf 12886466746) (lf 891787499989942280) (lf 12886466746) (lf 12886466746)) (lf 134155788124324) (lf 1026915279751708683))) (node (node (node (lf 1409359877) (lf 7379508360984463310872) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 7822338327135587500096) (lf 11208532105) (lf 11208532105)) (node (lf 5436416071) (lf 6493992585651732906004) (lf 5436416071) (lf 5436416071)) (lf 3252619)) (node (node (lf 385035) (lf 918839882200645660) (lf 385035) (lf 385035)) (node (lf 1450129) (lf 136353804124246) (lf 1450129) (lf 1450129)) (node (lf 1513254010252492816) (lf 7453205266386399789082) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3326257)) (node (node (lf 1237015) (lf 117659287601196) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 6051207670890045292552) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 792726999885283370) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 6375612447) (lf 8412553067204515938358) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 7674512144379207122956) (lf 106115288670369) (lf 106115288670369)) (lf 827469) (lf 954863182198259723))) (node (node (node (lf 13221666949) (lf 7822284261949826400280) (lf 13221666949) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 1026926276613275712) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455614661) (lf 909808495569223700) (lf 114912455614661) (lf 114912455614661)) (lf 3260685)) (node (node (lf 5436088337) (lf 1026937269984591900) (lf 5436088337) (lf 5436088337)) (node (lf 6863008549520194945170) (lf 1103463281693196296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 7453223284083444187168) (lf 14295916691) (lf 14295916691)) (lf 3309887)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (node (lf 1414164371814563866) (lf 7010483398720960593928) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853205) (lf 999903583229689918) (lf 14832853205) (lf 14832853205)) (lf 3383707)) (node (node (lf 10805772432) (lf 8043699250522946633782) (lf 10805772432) (lf 10805772432)) (node (lf 13624729795) (lf 6051252709085342334988) (lf 13624729795) (lf 13624729795)) (lf 2023635) (lf 12885426187))) (node (node (node (lf 9740205143287027277830) (lf 125354526933016) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292645) (lf 136352864600136) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 828752501456273430) (lf 14698504387) (lf 14698504387)) (lf 3162395)) (node (node (lf 5570207763) (lf 810742499382820908) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 1103489670777962516) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653250196) (lf 101165808025632) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3162443)) (node (node (lf 101715094462601) (lf 864790092957876276) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107373) (lf 882806691161735176) (lf 12685107373) (lf 12685107373)) (node (lf 1876195) (lf 7674737351848366751806) (lf 1876195) (lf 1876195)) (lf 117656804573212)) (node (node (lf 15235113123) (lf 100064014680118) (lf 15235113123) (lf 15235113123)) (node (lf 117111747322053) (lf 765688909446594572) (lf 117111747322053) (lf 117111747322053)) (lf 8523800663) (lf 1026937269984591883)))) (node (node (node (node (lf 1204357) (lf 1026904284635299864) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 12483084346) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848774) (lf 7305586274501646270484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1810621)) (node (node (lf 112711552868493) (lf 864791188308672540) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 117661971955796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280989769868) (lf 7674701301061115166742) (lf 990906280989769868) (lf 990906280989769868)) (lf 3260711)) (node (node (lf 117108257235091) (lf 109962706092076) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322663) (lf 7305541231908302716936) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553853078) (lf 828759099599880230) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3277151)) (node (node (lf 119859250946194) (lf 125356405981236) (lf 119859250946194) (lf 119859250946194)) (node (lf 35738356162593) (lf 5534689831825006821388) (lf 35738356162593) (lf 35738356162593)) (lf 108203214755541699262988326) (lf 864790088797028363))) (node (node (node (lf 2483134469) (lf 810731502655930392) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 9150503900445091135552) (lf 12416589989) (lf 12416589989)) (node (lf 4899528713) (lf 6494019607249497178132) (lf 4899528713) (lf 4899528713)) (lf 3449251)) (node (node (lf 81605370723245044590002182) (lf 1026926274868150300) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 828753601236353050) (lf 14027432081) (lf 14027432081)) (lf 3473717)) (node (node (lf 84023517438318590189256710) (lf 9150566939844758159404) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526453) (lf 7305586267904576503816) (lf 12953526453) (lf 12953526453)) (node (lf 122610379350219) (lf 8191210146121038413866) (lf 122610379350219) (lf 122610379350219)) (lf 3539315)) (node (node (lf 4228112407) (lf 7527136373262611120182) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 6051207673089068548108) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2105521) (lf 1026920777309929483))) (node (node (node (lf 188423) (lf 109961363914776) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 8412634141893413404744) (lf 12550774955) (lf 12550774955)) (node (lf 936859236700815496) (lf 828747003898052630) (lf 936859236700815496) (lf 936859236700815496)) (lf 3244303)) (node (node (lf 11879456909) (lf 14630469660) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856916) (lf 134702523547656) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569923) (lf 7674593220167616217120) (lf 14698569923) (lf 14698569923)) (lf 3440961)) (node (node (lf 18143619768329) (lf 7084387492795500675124) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916399583387) (lf 8191075019440519381000) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 936856486981271620) (lf 1826911) (lf 1826911)) (lf 83571943637016)) (node (node (lf 1335331) (lf 116560447045686) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 7010483400919983849484) (lf 15235375299) (lf 15235375299)) (lf 1728691) (lf 13422878792))) (node (node (node (lf 110511187435657) (lf 9150611964845915668504) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460059277) (lf 116561923440716) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 7305658333195195957270) (lf 44535388921869) (lf 44535388921869)) (lf 3326235)) (node (node (lf 10403094675) (lf 7896026213243641315372) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 1103490770423824406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7986733143) (lf 7674737335355692335136) (lf 7986733143) (lf 7986733143)) (lf 3211601)) (node (node (lf 720660063086346376) (lf 8412616116499787612212) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 864795044787683500) (lf 101164197412872) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1859747) (lf 8191291221909447508030) (lf 1859747) (lf 1859747)) (lf 125351036682251)) (node (node (lf 55528894341157) (lf 105565599039546) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 909828289194442764) (lf 125907571875973) (lf 125907571875973)) (lf 7986667575) (lf 117656804704342))))) (node (node (node (node (node (lf 286725) (lf 15301640203) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 9150485882748046737466) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172896167502018) (lf 7674701295563557027852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2039929)) (node (node (lf 221195) (lf 918828887084204060) (lf 221195) (lf 221195)) (node (lf 846773498580123788) (lf 963882478899740748) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5167947789) (lf 828759098526138390) (lf 5167947789) (lf 5167947789)) (lf 3522845)) (node (node (lf 14161207443) (lf 7084387488397454164012) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 134703329247300) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 999887085186564128) (lf 122609976631495) (lf 122609976631495)) (lf 3391829)) (node (node (lf 1269787) (lf 112162266251316) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 855758702970912776) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731139018789) (lf 936856481612562500) (lf 57731139018789) (lf 57731139018789)) (lf 900814488306286603))) (node (node (node (lf 1597575) (lf 6862963498122637312024) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 102263037935674) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117661167575174) (lf 6051252713483388846100) (lf 117661167575174) (lf 117661167575174)) (lf 210015244501054)) (node (node (lf 112161729937549) (lf 918836583665713180) (lf 112161729937549) (lf 112161729937549)) (node (lf 11879686289) (lf 136353669906516) (lf 11879686289) (lf 11879686289)) (node (lf 6376005711) (lf 891795196571336726) (lf 6376005711) (lf 6376005711)) (lf 3244331)) (node (node (lf 117110136283269) (lf 7822338316140471222316) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 6051198663690790535176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839069209) (lf 936849888703545382) (lf 5839069209) (lf 5839069209)) (lf 3457381)) (node (node (lf 10477894764999764770828) (lf 9150611980239078457396) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691421857) (lf 6272559594774731063308) (lf 106115691421857) (lf 106115691421857)) (lf 1621361843598311496) (lf 981883680853491723))) (node (node (node (lf 10000343173) (lf 8412535036313332006936) (lf 10000343173) (lf 10000343173)) (node (lf 101166882275492) (lf 117660629778496) (lf 101166882275492) (lf 101166882275492)) (node (lf 7047028805) (lf 792714905257377812) (lf 7047028805) (lf 7047028805)) (lf 3227913)) (node (node (lf 2214731789) (lf 1117002666804314140) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 136354743648356) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 855785094605422618) (lf 6107603027) (lf 6107603027)) (lf 3424567)) (node (node (lf 118209782161559) (lf 1026915281496997932) (lf 118209782161559) (lf 118209782161559)) (node (lf 136902151184537) (lf 7305604282303086018568) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245001371) (lf 8191210149419573297200) (lf 122610245001371) (lf 122610245001371)) (lf 3449251)) (node (node (lf 35736342732817) (lf 9150449851752004452406) (lf 35736342732817) (lf 35736342732817)) (node (lf 5033730115) (lf 7305586270103599759372) (lf 5033730115) (lf 5033730115)) (lf 811059) (lf 954865381221548043))) (node (node (node (lf 1368199) (lf 9150503878454858579992) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8412670170690432434248) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 828750302432985110) (lf 1663051) (lf 1663051)) (lf 3195157)) (node (node (lf 11879587985) (lf 125352782102556) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 134699302060040) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531270608053633044) (lf 792721502327144480) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227973)) (node (node (lf 1677893641) (lf 837768495193604148) (lf 1677893641) (lf 1677893641)) (node (lf 855787295844221098) (lf 828753600028393480) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967062742) (lf 108864000032838) (lf 14967062742) (lf 14967062742)) (lf 83571339624459)) (node (node (lf 11476967587) (lf 963870384271835190) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 6272640659568023879692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2007221) (lf 13690830859)))) (node (node (node (node (lf 286731) (lf 16643981323) (lf 286731) (lf 286731)) (node (lf 12148121765) (lf 9150503897146556252218) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 7453376395475658784780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1153058410315284664)) (node (node (lf 42334217805837) (lf 864790088797028380) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 13691043916) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 792716004769005590) (lf 112713566560397) (lf 112713566560397)) (lf 3277089)) (node (node (lf 1220629) (lf 9150422824656682041388) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 1103490773510832196) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976533143) (lf 765702103586127908) (lf 122609976533143) (lf 122609976533143)) (lf 3277145)) (node (node (lf 85231410240267290920763402) (lf 8412670159695316156468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405495) (lf 7453376393276635529224) (lf 106115691405495) (lf 106115691405495)) (lf 134155788370116) (lf 981879282806915083))) (node (node (node (lf 873787397950718084) (lf 8412490000317058220056) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100066766635142) (lf 900825485436059712) (lf 100066766635142) (lf 100066766635142)) (node (lf 4899528773) (lf 7010483405318030360596) (lf 4899528773) (lf 4899528773)) (lf 3187075)) (node (node (lf 385041) (lf 1116994970222805020) (lf 385041) (lf 385041)) (node (lf 11879686289) (lf 1117009264277127252) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 828750302701420570) (lf 1712209) (lf 1712209)) (lf 3244337)) (node (node (lf 7822230218758660702340) (lf 116559775957036) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719541) (lf 7305577260705321746440) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120868889) (lf 7305793449980110340134) (lf 8120868889) (lf 8120868889)) (lf 3309929)) (node (node (lf 2214846491) (lf 7379535399074901999670) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 7231790286609372577804) (lf 106115691323553) (lf 106115691323553)) (lf 1663147) (lf 837769590141796363))) (node (node (node (lf 11074117765) (lf 102264782405656) (lf 11074117765) (lf 11074117765)) (node (lf 101166882259080) (lf 136352327729216) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436416009) (lf 855765300040679444) (lf 5436416009) (lf 5436416009)) (lf 3178765)) (node (node (lf 3288473609) (lf 1117004865827602460) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 16644030584) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 6272631663363885400096) (lf 14430150867) (lf 14430150867)) (lf 3440955)) (node (node (lf 7896026202252887867526) (lf 6863008549512073887796) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576050203) (lf 6272613635771236352008) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253801626) (lf 891817192172601406) (lf 999920078253801626) (lf 999920078253801626)) (lf 3219847)) (node (node (lf 10625612834976808763408) (lf 900819989488533558) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13624713411) (lf 7305604284502109274124) (lf 13624713411) (lf 13624713411)) (lf 2007267) (lf 102263037575179))) (node (node (node (lf 9739988966106397196292) (lf 117657945423896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288703013) (lf 119860189937736) (lf 3288703013) (lf 3288703013)) (node (lf 120410282221763) (lf 720658410730946582) (lf 120410282221763) (lf 120410282221763)) (lf 3227927)) (node (node (lf 1204243) (lf 98967589650476) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 1103473178103300116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 909828290536620064) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260743)) (node (node (lf 101715094462613) (lf 105565196386356) (lf 101715094462613) (lf 101715094462613)) (node (lf 855786745484361882) (lf 7010555456314998652936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 7305793463174249873470) (lf 1859683) (lf 1859683)) (lf 102258473926667)) (node (node (lf 12013854883) (lf 136351656640566) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 7453232280287582666764) (lf 117111747289283) (lf 117111747289283)) (lf 8121147479) (lf 981901276059746388)))) (node (node (node (node (lf 548899) (lf 837753097467166744) (lf 548899) (lf 548899)) (node (lf 15369412773) (lf 954865384040333370) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 6493929535256949604372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2105533)) (node (node (lf 81000834017453136398098442) (lf 1116991671687872540) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 1026932873683042380) (lf 4228243495) (lf 4228243495)) (node (lf 121509793800333) (lf 999900282413105174) (lf 121509793800333) (lf 121509793800333)) (lf 3162407)) (node (node (lf 46732801187861) (lf 864785693300752428) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 6272523563778688778248) (lf 105015642841239) (lf 105015642841239)) (node (lf 999917328870719638) (lf 7453376408669798318116) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162463)) (node (node (lf 12483518610) (lf 8412679166894570913844) (lf 12483518610) (lf 12483518610)) (node (lf 12886466742) (lf 909801898499457032) (lf 12886466742) (lf 12886466742)) (lf 57731273252903) (lf 94566456066059))) (node (node (node (lf 2483101701) (lf 7822230218754297856024) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 7896125303430559924288) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874311) (lf 828752501322055700) (lf 57729796874311) (lf 57729796874311)) (lf 3260675)) (node (node (lf 385055) (lf 954868679756480540) (lf 385055) (lf 385055)) (node (lf 12953460881) (lf 14362329174) (lf 12953460881) (lf 12953460881)) (node (lf 1513254010118275088) (lf 720660609754202138) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3375413)) (node (node (lf 30238650343447) (lf 9150548925446248644652) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 6493929528659879837704) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909840411) (lf 855785095679164458) (lf 52232909840411) (lf 52232909840411)) (lf 3359091)) (node (node (lf 2080595991) (lf 837769593094619190) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695649) (lf 8191020978444014092300) (lf 141300197695649) (lf 141300197695649)) (lf 827437) (lf 981884780365135883))) (node (node (node (lf 13221798021) (lf 105563317338136) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 105561572819008) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 110514274869385) (lf 999880488116797460) (lf 110514274869385) (lf 110514274869385)) (lf 3326221)) (node (node (lf 5436219409) (lf 1117009263874179100) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 1103464381204840456) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 8191093047033168429088) (lf 14698602707) (lf 14698602707)) (lf 3350935)) (node (node (lf 18143619768341) (lf 8412535051706494795828) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 7231844327605877866504) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853197) (lf 104465953521726) (lf 14832853197) (lf 14832853197)) (lf 3408255)) (node (node (lf 12886220952) (lf 112162400469046) (lf 12886220952) (lf 12886220952)) (node (lf 14161600707) (lf 6272613637970259607564) (lf 14161600707) (lf 14161600707)) (lf 2023603) (lf 918844280247222279))) (node (node (node (lf 10268778629) (lf 10201382936) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292621) (lf 13422805064) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860459299010) (lf 7305649325995941199894) (lf 119860459299010) (lf 119860459299010)) (lf 3195163)) (node (node (lf 1812127763) (lf 6863008545114027376684) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 1103490770289606676) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 8191210140623480274976) (lf 1761367) (lf 1761367)) (lf 3195211)) (node (node (lf 88520954912905) (lf 7527172400960118521908) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559221) (lf 891813890416492552) (lf 12953559221) (lf 12953559221)) (node (lf 15369789635) (lf 8191246185913173721150) (lf 15369789635) (lf 15369789635)) (lf 119852807454731)) (node (node (lf 8338730055520019054755) (lf 1116992771602710582) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 792710507210866700) (lf 125907840344261) (lf 125907840344261)) (lf 8523800631) (lf 116556688949259)))) (node (node (node (node (lf 1335429) (lf 83569729044504) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 136351925076026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 675621314945531924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140753864720572)) (node (node (lf 112711552835717) (lf 918834384642424860) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369121227842879504) (lf 119860995244116) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 990904631520952460) (lf 8191210135125922136086) (lf 990904631520952460) (lf 990904631520952460)) (lf 3309863)) (node (node (lf 117110136283283) (lf 8412616112101741101100) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 630578721601978376) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839167561) (lf 855785095410728998) (lf 5839167561) (lf 5839167561)) (lf 3318163)) (node (node (lf 18143888236565) (lf 12080431156) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 5682263784414951669772) (lf 175926223028272) (lf 175926223028272)) (lf 66527500755045) (lf 918833285130780683))) (node (node (node (lf 4630618117) (lf 9150395792063801491480) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 918839885556187200) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 828755799856988180) (lf 57729259986953) (lf 57729259986953)) (lf 3547567)) (node (node (lf 1187975) (lf 1116998268757737500) (lf 1187975) (lf 1187975)) (node (lf 3557187603) (lf 14630568026) (lf 3557187603) (lf 3557187603)) (node (lf 14027399313) (lf 6494019610548032061466) (lf 14027399313) (lf 14027399313)) (lf 3506485)) (node (node (lf 84023517546408279848181766) (lf 125355869110316) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416622745) (lf 8191029983444245594120) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350171) (lf 855777394668585002) (lf 122610379350171) (lf 122610379350171)) (lf 3252619)) (node (node (lf 6375596055) (lf 7822284278442500816950) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933327044768) (lf 6272568601973985820684) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1712305) (lf 100064618659894))) (node (node (node (lf 319495) (lf 9150485864056349065240) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 918844281992085576) (lf 12550758563) (lf 12550758563)) (node (lf 936859236700815496) (lf 7010456384819777716246) (lf 936859236700815496) (lf 936859236700815496)) (lf 3260687)) (node (node (lf 14026940557) (lf 15301640220) (lf 14026940557) (lf 14026940557)) (node (lf 169328347742228) (lf 1103489669972656136) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569875) (lf 747685506053357600) (lf 14698569875) (lf 14698569875)) (lf 3506497)) (node (node (lf 2214797335) (lf 7822257255745224917044) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276715) (lf 720650714149552136) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451415) (lf 999906881764573252) (lf 69825364451415) (lf 69825364451415)) (lf 864774695634010123)) (node (node (lf 2617548835) (lf 8412670160794827784246) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 7305631306099873546252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1108019663920054450) (lf 109959619084299))) (node (node (node (lf 13490069641) (lf 83571340263448) (lf 13490069641) (lf 13490069641)) (node (lf 97318390243469) (lf 8412670172889455689804) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 8191102048734865047574) (lf 42336231399437) (lf 42336231399437)) (lf 3375389)) (node (node (lf 12013707411) (lf 8043600165833586163756) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 134700241584150) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376054807) (lf 8191246169420499304480) (lf 6376054807) (lf 6376054807)) (lf 3244369)) (node (node (lf 828750302635278484) (lf 900818888366293044) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564735) (lf 7231979435594699227144) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 936853183077679166) (lf 1876069) (lf 1876069)) (lf 8455946251)) (node (node (lf 55528894275589) (lf 8412580091001303466042) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377247941) (lf 936849886958714892) (lf 125908377247941) (lf 125908377247941)) (lf 16712130775) (lf 1117010364392734806))))))
set_option maxRecDepth 524288 in
private def p26989 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18de39b85ca803318dc00c46338c660062318c63100313b161a781b9052a0e32710c05f1c4138ee07b805d1c75377e1b98dde9b97014c6e546118bc218422c8c5e30b210bb62f382ec85df179c177422f80ce08ba277c5e509dd0546032815082a701940a9408380c6020a0a7c065029d0536032814c8b2b178c2ca45938bc6164a27ac5e509e913c62f284f089db179427644f38bca13ca175c5e705d50bc62f382f085d3179c174460f8bc2183a213c069084d36ee2f38dba9b230f54211469d80ce36420b5c06502d61a72761c169039501d622780749d8315ec0174ebf81f6052e032814a8c8f191c39f86af054539760678e5c9d7b0de4141460b8bfe182a150c29101a60e741504ebb8736075a214c06908513ae62b4856b1d6f135c2a846d58e3e1b521dfc6150c3a0eea1dcc3bf0c2e0ee237cc6d70df11a7e25c84988ceb1d3433a4639803218e434f4eb581e2055c09d4eb38056103a758c0670622052a6d0c14302191a9635282568cbf012c6d0422780be089a05ec65f0179229644d838711493aa63748642845708ac05e4e2185263882722c0eb01811bde3a786f68ddb0abc060465d817a391409e4659817a196432e874d0e7e190c3768ea9082d3abe03380c09d5b1114258407580ea3aae73581ce9d53002403948b3873a22ca753c2f71c5d3a9601980949d4739a43534ea18636093231ac0cf095218d274fc0dd0b853a7625e80c08cc7198c05e4e9b817a19643a6864300e53a6602d815d02793a5e73486fe8c6b10fc02d86349d2b196405e4e239c46089a39cc7510e72172a746c05b1d193a4e73486ae9d230334747c05b00e93a3601b806e9d170574066828f1c5d3a2602d8039089601c2726c39d054538be02d8e430e3e1a7c1128013000e38ba721c05b0c9619cc726422b9c8608aa719c0bd1c66073a743c66f0cf11aa638f86a88dcf1cfc37346f38dae1bca32dc65b017936ae05e84b51b561962742c05b018a02440388e839cd2194a129c08904a53a061c1839e9cff1d5c366c7510d9938c638186d70cad09fe06e827f1c6118e638f86389cfb17ac3044e7b8eae1c563a887148e8b1d1c3a246618cc202f2383c7510e0d39e60ab82dc8d970af416e4641873e19043654e779c0e0b6a73ac2bd05b539ce15983ba9ce30b041c583529cdf036c70d47538eaa1d4c7054e6d857a0d4c36587550e82182231dc0d90c753996032830d029538de15e8e648d4b02f471b86a48d471d34351469b8e7e1a6a735c68d1cd31cfc3234e5d80be3972733c05d017a39140a04e6585b637941a94e638eaa1b2a730c2db1cbf381c3044e478d4a391c14f4177808e05da72ec03500dd396e70486088ca31d3c3284e598d32395e3a786a49c87390c34d4e4f80be393a71fc0df01411a5e064826d053d18ee02280a08c5f1a5c34f862f0c76190c3788e3e9cab197405e4635817a196432e862f0c6a190c3768e3f9c7e01ca729c73f0dd93946359829e9c9f078c1134e4d80de001409d4e4b81220a74724c6511c8f1d3c3564e419c8202f2337c73f0cdd39163378e438e7e1972720c65f1b7a04ea359c63b0d6538fe00484188cd71d343354e1d80de02f470e86428cf71ccc33d4e3d88aa102a715ce2b0d2d38ee0db813a9c731d3434b46778e9e19da374c74d0dd138de3a7865a9c6b1a240e54e339c3a1a22718c04f01411a7607d814a8ce319c4399869c9c5f04ec0378e2d8cd638ae3a686429c531a2c333c74f0ccd389e15983c09c4b18ec34f4e238d3e02f431d86609c43078c1124e1f8206067270ec74d0cb1386e02680a09b3717ac6cd46c98bca0fd42ac84ec8c7f18fc3644de59bca1b2a70cc1ef03e2177a70bc2b31c2b18b42e14e1380f6060a708c3530b9214e2707c147065138360c481a89c1717ac3124dd99bb21b2a704c2dd1c0f1d0c35cc7510d7137f62f38dfc9c0b12fc060463d8e8a18f436e839e9c070a641cf4e018df612ca6ffc0e903b137f616182ea9bf718a43008dd69bf3043c16e460d8bc218a43064df78c0637d62f086290c1537ce2e482dc9be336e401746418c821b626f7c6df074137b62fb86249bd70e8417f86d90d871d543614de98bc20d2430746bb8d760e8431e86dc9bcf1d4c6f2c7550d6d378e15d82dc9bc302042314ddf8bca0b1409282ea9bbb155c30f4ddb82720bfa39dc73b0b951c4e3aa87129bb31d543a04dd78bc2182a6eac63d0d8e0bfa6e9c7470d75374615b80c09b9f155c23984988b1f178c2c74dcd8bee0e1c17e427983ce09e41304dcb85c603fc0944dc987aa11da6e3c0fb025137166df8b9908762e42355c29f0d2e1d343554dc386ea0db26e0c3790c3d36fe2268435172905de03180e102ee020a6dec7330ce136ee1b982c505d136e60f481eb0bbd145e28b842580d21092211c069084536de034860b0bfe10a26dac0e102e2074a6d9c5d30bb21462308c62b0c211c5e3a687169b6303ec0954daf817e07626d6c5e10c2136ae3a686fa8a3b14742ea85169b53179c10b85949b4f369428b4d9f879e367a6d2c06908aa0f342124da380c611642124da180c6039422d80829b3f122423b421d843a08340174d9d83da0982392c7510e49366e30486230e8236663aa87528217042c0cc4d9789a613540174d958b8a0b6a6c9c2c107020d426c8c1ed045d363e52385251459) (q (ReplayFast.packedGroup 6 0xfb41fe802ea00b0cfc04081809d6700747595003870e0e82800c05101513cc679880729fff321c68e82f71a813ff6040824e9a7734ec60182671a892fc61368bf0984330b461081a117553fee15d811105b93fae3a186b91ce9376e2fe8dda985f157429c4bcd979a3fac61781a317b93fe66ea8758979b2f346584ff7806601c474187329feb17c416082dd1d2a0bfa7f9c5f105820e046f54ff18bfe183a7f7c72b0eb13fb630e83c0984718ac3074bcd984606945e64feb833e06845d64fe99c5a04ea0fac1f303ea177a7f3c089051a19827f2c12105e13f8e0b0813e9fc30d8c0cb4fdf8be6188a7eec0e701813f6e13a8fd983ce09827ebcc03007631327eac04901053f4e2db89488ea71d4c3a04fd1884200ba7e6c0651f993f3e0b08b9c9cf739ec29c4fcd80d21472181c0e901b62ed217dc2fb0b8a0c0a7e5c53708d13f26029812e9ddb010c7764fc786c20e4a7e2c0f101ee2e7a32ec05d0cb93f0e02b802e9f830aac1bc8fbf813a0a1a7dec28d03c2099412a439186c60e427ddc36304c13ee66e986dc9f6f0d143084fb5841e0ba2099c4d70a9904b6099801d02593ece2ba8fb187ee163a7d7c4ed1f5b17642c74fab89a21b227d4c3d5084910461098f68880f101c01084109f4f1784314861e9f4b037c0524fa3879e10227d0c1f91ed13e7e6eb85d30b213e762aa84d109dd3e6e26884f29f330e0c1aa4f9787fe13ca7cac603064d3e4e26784f09f230aec1c382fe9f1f17642c8858f00ae0f442044f8d899e13ba7c5c2c305d93e261ff85929f0f1b3c6e986ca9f0b180c0a383269f0709746e14f8186fe0da27bfc55708e6152a7bec603028e14627bdc5751ef30fe42c74f7781021192713c62d1c4d3dd637286fc9ee718b430f4f718af215dc0174f6f8bc6187a7b6c3750c3d3dae08b81aa9ed315d42c84f6784ba0d9a7b2c2bd06ad3d8e15283ba9ec3131c29d4f5f80be1bc47298e251caa003c1134f5d81b603027adc61d09313d662ab85509eaf01440514f558ca21baa7a9c1c1037e32226a3cd47037a32327a8c4191d5201ca7a7c0e901810e36148839d07193d36148839d0cc21b541c64f4b808a028a7a4c02303313c3e08181968a8b1514085409181223c3c0e54f4782120b140cb4f458672054a7a1c1bd05ee04ea751c0cf0526078c7514f41830a052a79fc0fd032d3cf6065803f09060252728ce510ce53cee179814a9d8315f47604f3981f6143c0a641d3875e074a79bc3d907ae177a79ac6f3082d1a960448295069e1a92799ce5704ad3cc671582269e5f133c2764f2d83be3a3471582249e570b0c1744f29894e1bd270dc0dd1c353c9e0198445090601c474180929e4b014c07d82e51e4705bc0944f218342072a2dec5bd0c3d38d63358e349e3f15d42c745c18b82187a78ec0c5006601ba77dcefb00dd3c6e2ac861e9e330e5c165836c9e2f133c3644f15878a105a789c0fb02a53c4603280c09e1f19443454f0d9d321032785c227002e1062784c5750b6519a633486529e0f199c08c4f059d2e12c275ace690cd219bc75a80709e070af41a84f018906024a77fc55909dd303e60785971825006609e8dbd00313bf62278e8e9df73b943244ef981be12540514ef7875a187a77ac02d08153bce30b85c29de31aac1134665827a19ac3324eef8052087a776c4e502313bae0698e469dd30b1416981289dcf04f474381909dcb1a3c0e54ee38b6615d42be821e9dc30f342144ea384ce00cc751418f869a063a76fcdb9043d3b7673480729db70f342124ed98c6e1ada76bc1010d913b5625c85c285030a040504e47851a391a769c0f7035e194c32786550cde19d4347813b031e07241798ed1869a0e6c1c84ecf9cd201ba766c63f0b953b2e06f849301493b261e6840c9d8f39443254ea384aa3a8c0374eb58232147c09e4ead81d20752742c28d1d093a9637083a09d330f4c1e885de9d2b1b0c35b4e8b851a0994742c1e11c8f391c12a4e6d8c5236b26dfc28f019200f41368dbe9c9703a42604e239c46053271dc15d1c75388e301832486571a6c11243238646175c195407580b601d26dfc0851c9536de02f8e228457017c1154d8f8be239b231ac08b0c6918be030862e8eab03447564751894e12d23a7c2911c991d360428e848e8f17846db473f9b1e293a39ec1b11d691cee0348e448e6f06c474c473583623a2a399c0851d491cc62278dbe80e7016c039406f80b601ba038c05b00e1063e043818e844b017c1124095810a025212ac08904a9064604381908327021c0c9441b80c2106a20cc06108310246042809088d7022c235441780c2105a20fc061083d1076030841c8453017c114414180ba050209ec05d027904fe02e813e8277017409d4469811611a2049c0850125025e042809684af022412b446d811611b2305c5e10c151cbe0b98eb08e571d1c39d47238e8e1caa363c7470d8d1a063a886808c671cfc319470d8e7e1c3234ac73f0d2919a639f86688deb1d3474a46e38e9a1bd2370c6e30dc11b4637186d08d831b8c36046878dc61a1a384c7230e111a1639186848e5b1cd439647278e6a1c9a31bc7550c6d1ca63aa87288daf1b5c39847218dae1c82381c6d70e051c7e38f872e8e3b1ccc38e470f8e661c3a347c7330d1d18c63a786308dcb1d3c37246938e9e1a4a2e5c73d0b95) (ReplayFast.packedGroup 6 0x2c3e2208483007e032c29183e51eea12c257ec5230a522a9a575c7f30a421fea17ac5710b3e416c304428185020bd421e806500c610ec5a047f98ab213ca3f7c54703311fb60d880d30cb91f1612986a91fcd1dee17983908eeb0d340cb476180ca01a4398c2f90a390d1e783866c85f33e742b442f5850241bc17a82810a02043c21580bf09821fec03480650a3a412c2ae8d8a85030bd403282f90502018c087818120610be6140834700d21cc417c828105ea0d1c3b080f102b201a40338c5108a634c472e86430cd63d0c6bc83ab1bfd1d8603480650ec11cc61da8dae85030d1c034828108a63402140c2810e611d762ab849c8cd306c40668b2e85030a040d8834705ea01940348163019a00d421580bf098211e4653844b194601bc2498645178e19443324281868e0bd40b180cd006a10ac05f80690046130423c82810eba1dd433487730aae12440cc8bcf0ef6112c3e286530cca30423e2c163019a00d4767477b80d201946068ca3199a19940788ed30ca635bc3378f428cd310ac03480650bc6417457e8b0f15d603c40d2866907c61dea3bac0bf085613040348493092a41b43b9c5bb0c3d1d7605f842b09820d1c03482f500ce1d745f684931a5e112c698475d80ca01a40338c7d01e202fc260847902c6033401a81a50cca3ad43294281850210ac05f84c108f20d1c17a8163019a00d4034806f0c8a1944332845318210a0605f801b050202fc00d9053055202821a3c06900c60bd45bb9023068d19960d280c70125125e301832c868f02fc24b852b0cca07640ea834710191996031806900ca2cf40ad810f02fa1d8a24bc06300d2043c0119075092e06645a3449780c601a40328b3d02b6043c83a8665163a03c457080bf003606dc09e866d0cee028c050875d0ee6125c3ba87ed0ff213d40c4901b171e405c2b28b928eeb412c3f781890f8a0dd430f83b71b5d125e0348063092a125c5ca47738eea412c3b9475d80c601a40328b3d02b6043c5ac817d033e1d72332c06300d2019459e80f11e922d1c0db866520d541d67ce87f2a0d700ec0d18118a047018c034806520462cf282bc58f208f1764279502389fe14942d3880c9df7165c14780d31ebe107c008801720452e565c48b919722110c5ca4d599ab22e342168b989ab310dc82b4d4d85ee1cd2597c15d1df51ffe13680948f471e8c5bb84491ab11e8e21e842f16e90bd6835843d20d601a403382f508a634c217ad06b00d2019417a876188a6329a17ad07520d601a417a82f988a6353217ad06b02c20a3c83580cf165e06fc823855d1f9a38bc17c82f508a613fc3b08349067e1ffc72d87a2a0f3033c14786f50cba190c002806ea08f411c835d06b165d41de21d8447171141d62df8730a0d715747e6806900ca018c835855d1f9a41ce27d87faa0e310f42278d62a0df01a4031843d1b89361622484531b0941b62248b0ea0d72cf4833c4ff0ff51cc603480630e6241ac8338b90a0d710ec21e8b98a0d3008c00d837b0251393e1498e4ea0cf01a462847538ea639f2832cb77086a2de2829c06720a5418e34986aca0c32e542178b8ca0bf17c472f8de2a0bb009c00d85e50bc61032597cd8b0b4e203440485a3165d362e2d3880d0a561fca597c5a7101a2cbc29885250ec61fec09287fd0f5220443018e7d0f721d0c35c8de298a3113c2298d8a965f4174031806918a22cba82ec43d00c610ec598505b8c6e1d0282cc6ef1ca636f472a800d0279415e2188b8aa0ab17642e9851aa0a7018c1245051852e3a9a827c62d201d413635c82de98a3114c628504b8ab23e32824c0331c39411e0348453087a359a659c4331ab919a60d28668979f2f3c65981a317bd2f3e0d2819f179d41162678f978ab23e5a821c5eb0c4141061c18e0aa07f0f24234503d8d720b6a334c0930cd2046281dd03916ed3d4635d86ca98470cec61146e5802e001c7a843e7807201c41f386e50c8940e621c84451ab140d632186e9082d3d567aa8092994b10e46b24b3f869239b22d3d0350b4d1ff60348065099e146a38fc5ff0ad5169e81c87fd207640f41a48b3f00ca01a4652843d017e076c63680cd02d201940348ca500ce31fc3038e8f1952192c2cb871f0b4d40f61a287fca07740e459f81610ec60d243fe4b3f80d201940318b3f0a022e4a81cc06500d214743fd47fda06a1ff281bc50118fd1ff603280690a3a019c6b28c971a5214043fe85971ad940d603480650ad615a42ff84d70a352ce60af8b38a067055c59c4c19a06605740b18c18a06730b40ac8c66a06302fc0ea502f8b7e0932611c06700ca0c8c300832918460b2c1ca502d870e37b4815c39f20531b843ad50278d720b72812c6490dde10e420b800900e10e360d9838ca0470a3c6db462f8c5e089a6f5c1b7037237aa810c3c5085e105a76ec4b11dba1bfa80fc04501b2020a80ec021004e00b46cb84f0a037123c80cc3cf08ed405e29b8192828306dc07b81408cc301740df8660a02b036c050501387ba177a808c0bf079e01540174ee780aa118c205498f837a050246ac1b701ee067c0ab8ee6912b10140298592903b22544c7881d022a23524c7c111022e21aa44ac83b112a044c4c7500f86e2187a806c4cf2017180c2ef500988521182803c6030a3109e613c8f089f4716442c780571f450ff6301851487db))) (q (q (ReplayFast.packedGroup 6 0xf6c23b44d98bc646542f1908109b11aee35d82daa33b0194017519b8bee3e42514ca29070227da8ccc3830741465e2ba85b303ce463a8cac2c32015388e71183229d2b431c74a8f90a2e713042e149c7a2e6271a4d7c383135d464e1949191820e177a840c6032101463e13085b2a31b0b1c164802ea24b0b348924ecb80a23b2a892c2cf005d41e68928a649407017c83c49c794060e2c4e35123a2462a9a8c5c51102f9462630184db059e177a8c3d1870c45442e35c910aa2ff2b3c8bf8aa8a30f425c1c189b29c1f180c7075185942e39d44c943258bba0c928c1c3831ea60d528c0ca4f148214ac516517f8a5629da8bec38306a1214e1c0885296e72dcc624816319d145ee54e855f153d45e643991778abe21ba8bac6050bbd45ce1c38383137145c63638758a2df03fc08085de93cb17ac4f2516d859e0c9282ec2bd057626ca7f5cfeb1cf91a960f186a49357182473e89aaa087417482149798036009c0318069081e118241bc8370a6225e28b5c2d909cd45a60a5851aa2cf08b41944dbf873a36fa8b2c33d1c4d458e8a782e8a2c31d6484b49e58bea17dc4f2515fa052188a752c3871d4a425a8aec87522b714a455851598b6a24b234fc3f50d3d455e2908ab6a2ab157c49a4f818abe3e028a9c3ef09e53e063a187410e2a36647c085389ce70cd473951518972385a739c62d1ce5453e1038215005d453615d85f70e55452e1a18e26a257180c89551499c6212c23e2c28d0f89451e297852110dd45162fb85fd156d1c7605e871d0ac139ee2fa84c90abe39ec31251439df245066f390c69f733ee416e513f80d2030289ecf37085144ee2b48518a27301340975137847e164228fc51f14da148c42e44d989b2087289ac107029d44ce26c842107bd44c626c85de8a3f147c296886ea25f0fb42c7512d872e0da2895c3391c1d125e0a38496a25308642ca5123a24621e2893c52b224b14bc42e51238a5a29d2890c2bb0be20bf24d5c5ed1355447e4d0911d92f614ac4c6511b93ba14ac4e55119a21e0d9a88bd11b2232445a88dca9d154e149453251198a4214ac536511794ea147c55a51158bd617c42f689f4a227443c1b45111a22214a42988a6ca2232174292886ea21f0b44169802ea21b0d9c2d685de9c13382473e4df39be614e26fcc4c30b9237e2885c2b905b540ae81586229bf337e4279510983f23982883c63b08bd44161ff858ea10f04440e29086a207157c55a50d98596436407e836ca20317942ac904ea1ff020422f50fd85963d0a87dc44d088e10ec6c150f98abe2ac287bc5db06cd43d62928ab0a1e7155426884ed1f3a43c61e790ef80aa102a876c10f1bc543ae2bc82090b2143a6268855509d9439e51f808f123143962bc820b0b21438e02684a09bdf1a146f750e1821e3e7286fc55509a2015c02984f29f03382c0c38f808c7b18f430450dd872e0d9a86dc05708194366165819906d93c660cc8f1906d51ca63948740a1af0aec2fd8636a1ab0ad42e14e0386fe380a869c1f90b2143462ff8df4a19f0ad406050cd838a20e285cc5ed2171432e02780a8a19307f4863c2bb05b5404e1ed9012a18b0dc4165838f06d1430e02780a2a17f0aec85f50c185320a0a843c387210d42fe0fc82daa17b333414550bb830e04ca85cc59f0c1142de6f984e69d4b3a943ad4f1983323c6285ac1991b8542ce14087dca16339f415d8e76a15f027c14350ad8c5a0ab42e150ab838a21d283ac37920e9428e2ac90a2a15329c42988874a14b13b41e790a5005d429e07e8128a14b03f427750a387fe13b2850c1891ec9427e0158021025d42762e4853aa1371364017509985520a2a84bc5f7070e188a84ac117212537661c18e7d1bb23c0a849c6cb1c0f381c73e43dd87ba0f3c2c7505da0ba1d6276cc2bb1db2378a848c5d90ba61452847cde3211b379c311508b833e0e82844c1030331421e35d8de284eb093413a824aa10b090c1455083805e0b4c840c4db0bbd41fe2af8ab2a0fb18542e1507b9eca379473a5075854a0a2a837c3791ee541b6201906b8436164a82ec7451cf9416e02b828aa0a70aa476a50318b462b12812c115022e206a811c2130b29405e1098590a01b02040be4fe781fa04c27bac2a90b850a9e153828a9ea739fc311495b8bd617c44ad4edd81a23b72048c0c701211a960dc86a480eb034403a4f4b81a24092761c0cd1d85158e2538562876b039c1da41d381ce074a3ffc03d0ffd361621e8d849e9306ec80b4f438bca4032780c0cb1e01351e7a98d469e4f032c7934f0781aa1d423a7c0d30e9d1d36019874c978f128c5e3427781ba09da332c03b0cc93be61c38dec9da7037c051473d80ba1cf2399c0c50e653b3e0268ef89d6b1f34743c08701123d9272ec3491b5937162ea8dd69b5f03ec00e802b081a412c20543b5876a0762372c6e50451362e2ee83289a63037c05342a184ca0a82317c6e50c5d3146029813094cf31446e248c592fa299c08b88c498a310f46284d2f83be0a5c1124ccd81b23d2a651c04701f605b40954bed89a215325e7c3cd08452f1e1e3847b08d12e561cc839706e20db25c9c5470ad12e3e0328321063238642ef83dd005d2dde0f2822e968f09741414b2f8b7212ca0c9ce87032509de13b80a180a20282587c4410906032c25283c5161e408472986ff0961) (ReplayFast.packedGroup 6 0x2f6c0cf8bcaa41f068c6574b3982d22ce259ac16902be2cd2906c0290251482e07b813ca41345bc094520783ea0982902c5472031480e29a8198a403099c146829c9d273a4c14e4c5f8366317a8ffc455179d3c8e07d8f22a3fb00cc03851f7803a47da59bc2c106a51fce3f98b37165547ee0448087179147e62c68ff8a3ef00ac20551f581c6170a8f9c02d00560b5474c51f182ae2eaa8f7cd2305ee353a8f6c0d5039547ae081814c9b8f011c6e3412f808e04ba8f4c3d50851479e7af84191b6f004400b8db6a3c7294447281c510f5464e21a84b0a1670de415282828c67197c2e144cb8cde18cc26580f0a0e711cc7ac506782de053e07d814ea04f051c0c15021824a0bc2763c0cf1d8e01ca7fcc057043d3fbe8c6802f02360baa177c37305dd3e4610b8f689d373fbc3124e958bba175c28c4e6b905a14bc49747198ac2064433b87189cc3286c1c589ea9a1715642504c938b1e463c2448d0a98ef187427748cb86ee31da315c8bb1f6e22ec31587411b321d0c35c88e30bd6232c46f8c9311560dc4311837f0c5a0acc7b483bb042e0cd444990bf1141324e46588df117618ac3a186b91ed207e410b8c929197232c45d4c9788ea152a465c2b30c5a238c2f5862b0e8236642e1862306fe232c2db888891970acc316837918460eec074834303a918ae315888911c218b41598fb711c639f42d188c31daa16e44654c939cea224a63fc4db0a3518ae1bc82a50822237c31588e321722382315c01b068a18ac1e08f4f0b8531f61978dfc98ef0cbc7954c2386f20ab431683bc983b015c8cf4c1793aa45fc8c0911f0bee3a525f6c5f71ff237b2575c05b1d3525e6252850120412046072880d80c60302404c4a90792105a402c0f3035e06423fec1b51d850ec608187ee874f0ec41d3861e8ff70f1421784e507c91fce0b1815d182d1e463c886da8fcb15545f647dd819e01ca3e9c64900e11ee66f386ca8f530ce419147918d9a1d823b1c1171bc51d8615e8352860303340e48e6b00e1076e2ac84ec804f0d0c0c1401b86021ee401387fb0c06076c406806900ce019400d802520aa146c3fe85d10bba1fcc8c983390a5e1d8a180c0270ff601a4033806305021f743c8846308c20c0425c82490fca1f4c40287a9042e0b943b08978900b07e401387fb1f9a15748a188108fcb07e414087dd03b6203440485ed06860cf43b187a9057614bc3f983f9100a167c730479180ce018c126830185521e4414087dd00d2018c23184b90b721f92013c80903b6203427b82810fba0c0401388048603076c40685ef15d630743dc83010f520aec03380631cc207e40fe824905521e42180c301183a1ee409c876300ce018c19f824b042e083c40285b70f212bae0ed880d0b461f742cf880509ee009e031802715d60fe48044c1d83b6203460e8339184531ae0ac815716bd307660e806700c6093427b82a90f2231ac2db880498d7076c40691e32165307603380650bb6174c1944b3d857a18da180c1db101a01a40328c7d0a521d8c27b8aeb0a4a0c042f78c9306862cf40878c7e967b1d8c032806919260cfc3d483390f720aec1a187d303b61f740318b3d101a307416e81790d6e1b0463586c30e96033417f8e8f070a0e743218c8b08c238e411e83f918ee20140ef90b9044d31f663e8f9106860ce419f87d30f721ea415d84fb18fe043c16e86b71b323be44084c7f817e019403181d902f931f603284f709f615ac64b430180ce019463d8f9100ca01a40338c7d03b620342f784f706720cfc3dc87a905760c0436286b905ba043c27d8aeb1f3a159463f4f9183b62034611c5290ec5169e2aa861e83b701a403380650b4e15740ed8fcd0ff6308c27d8c7c83b7076c611c5a70aba3f3483341db8b4e1574034806503b6147483941db83b61d8c1a4806900ca324a0edc1db0f520d048f341db9846479c1a287d302aa02fc0ed87b9057601940318811072e17dc1c38f91167631a43628163204d479e03480651932324c2cb8808a3cb0b041c082fca3c7163c1fc8aea9ecf0dd47b3463983be18e46974f4b894a3d2a8f0c15723c145961bb91648d3f156434f51a38c523b525a3c375168d1ffe06487fea33b0dcc8d14e4180ba39026f5c1af1bd53d360d98f4ca0b3017482c51938c06464c1948e29233947860d880f0a3bf111401c8070a3bb01246f851db8552083c12751d9808e020a7dac37b1f69475e26481890a7147562c790eb07d9474e08b86caa3a30dec30f4fb99f7246628e7c081239b051c0c051cb829241528e4c149238f109428d51c5a23e46048bf914313a9470e1938233065942068929080a383050c19451bf846a0ca28dec5d50bae04328ddc4032251029606c80a4a37315dc1f9858ea36f16542c8857708112cde0b18157166d46d62029128a36708dc19651b18bb6174c19351af845a07da8d6c4c709cd21061c18840a357180c0a3851a9a1715d47d18d0aa35301ec12649d5a23627ba47fc8ff0b722752898c4d109aa0672846d103158128a65148a58a0670b2c7074e298c0644c260cc383211a39d2596cc1916a640cc5964d339c520462685d1971ed12fc66998bf11a1523de1c3838311ed469e1c18352a34b4494805c4d720153c0601f8f00a3470b1417551a18206052a8cfc3cf005d4656502852b142503c6078813c87b7)) (q (ReplayFast.packedGroup 6 0x49b4117528ba4da1a726d5c4a71b554a2621580c3176a0c0c0728ba11e662c4a338cbab04662e8a00ac015002e04f433882268ddf1bbc3788dbd1c4a04f40098226a50f10e493d86e4a50b018c07180c0a507022414a8e54a50305c4940817382e62eaa7a2ce45175105c60b892831e8a2ed2941c147094a128c5d891e917654a060a38ae9030a0c541848f45176a12949374f45828e050c78880e51e8949fe5d5831117493f0e74c8fc28063019c5748e8d00de2e8c01881e5007200bc74c8baea4fb2eac1888b9ca4f7165c5dc5279886a49de01b927581a201ca406c0e1101949ce5d482431755035e06b84b4a4e30c445d5526fa27a2ec2936c30b17550e465d38391173d457e252915990222ed2799c1691d1d3cc638184b49d4f03b406044b38006003c79843b1973a3f3c75343a788f20e9c5d681b9037a2e7c1d88b9c874f02b405b8ae9074e0e542d7834d09662e9c79986fca24f08cc5d5512388762ee283ccbab02ea3e1e21e8b129c8f3e1c3b04c219e7e13ba15ac2b50b8603941274bcba246289e83c91270a6221a2432c2e91bfa014c095482f944e20bc2dc886494ab16dc8ac4a278b6e16d44144a25899e14624ffc52f154527d6154915e936b2f2c61048f791ee26d42db89b6938b2714513838113e926de4f98a55070228924dac5b71233241c4e1838b13fd241e1c38383136923e64e28387070626da47bc8f711f2241c1c5891891ef23dc48283811221141e283850d1c31216e06b8e4690a72104429885a90932ddc127484190822122935cb5302c2319a639cb3919d128a641685b910c5271e4e38a28982b27041c589fc978316e47354bbd82c2059c0b48c149487290c13582651781290e5de826718e525ce4b78117117522fe52188bf022e25ca495c5b5125539ae7358940a4d3144c2ef5267a24a3e52629d26718a611fc5da5267890611ec5d9526582ba04fa745c0d31d15498e01681f10b22103a930c4a5086a12d292fc057081d3fde0628ff6a4bb0134098525b80aa04c2421c65d20b2005420b48419082210a92cc5db0b5a2e5292bc2a903f22d1a92ac383070e26ca929c109032d476607291d8935f0e1c4d752518b72249238fc6290e3e375a927c97b0d96281248dc5b70b6a246a1acc35907293e8e7d184068a7b123429e9018a42b11542c752118566093a7dcc61509393d160c28f4502f930d61fc8f2e96c7484477c46d784d6099c61a45a9806616a490b86d70c992c6615e8fb8962f068435d4b15962e2d8c58a826516312d8e133826b16c52da6379921496c30dc41b54b17962e2d841368b68a49b185c7ba427f8972187430b83f70942165413f8ed485ab00b401582d4a49704740a28180a08f15641ff90471f113d6601584dd032e3d62784c02f032a444a6e1c02b04ba0b4c7848dc3032a11da835c40520d5492612e8375168e491e14480dd014549162bc820b1f11457e1bd820f050540f61c1915f23313aa67418732918b184c2e1486b8e4a40f42e3858a90cf0eac1cb422983be08a240fc5f11cbe431a40ccea9101120562da886685eb179417a9245102a044446948158bca179c4c642f5918a179c41c88c510d60bd408b85e510d10bd62f285e70bc620742f088191042205427284e3103e15c42f6860905ea1d0c16c87250b1549162f085e70a5e491291bc5b5130d18ae31588e4a46b299408b88c28927124c7ab52338a1e47a27aac0cb101211f47aa40f1837a03c28efc0d123bd435623e8edc918b21ac91a85e50bc2445c91b90d511892c3607485c294d3179c2f085e5223e178c4a081fd158d23162f085e5021e01ec88b88c513aa186c5348b0d230147362958aa2982f2a9c08b88e2961b45fc1cb8387161929a60e8914a918b0ce48e6486b821e178c30d85e50bce48cc91a8a6910d6491c924923700f603a40c2817d118a452c19c81350bc217942f38585182d492630985c3056a48da923c5e30bca14ac571c5a5154521ae919923514d2179483c85e30bca14ac4354a698bc21794534844d08a6111c8918ae3246f48dc0604ae38bc6179403d8adf15c612f42034a698bc217942f38a691302045c463486b8a6216944355245822a2682921c5e3248614bc920859f10e9490e2f185e5154a167c55152418a5e21da46bc8d7022a225a91fc07f018148f60a5923b805208ba91cc5b5151d473e19c91cea1ab184c25f90d4a46b48cc91a92378b9a174403280690a3548d63098e05219e170a3fdc4bf0b85010e02187faa46717942f388db132a045c54e5179a2f221ea918cd2b19320bdc6ab510d86ca1514886522f81fa1fba860c251218148b679f8f589deb007c77a522b81c20752914c10f1f194206840802ea44f091c12480810695418e26b83da853b033c06980d716b50806067828d03c200dc132829d20c60802912c05b019e0a3405e4e939d263a32911c4cf2355169e2f285a6814b18741434045808a0292910c4cf1ef9486e02a84eca41f0e2c16083509797486c9078bca8d5709b406486aaa43f1abc14f521d81fa04042a64f2b86623caa90dc1a51795388e6a785971a3d0126024816d01f608d4120814b1c460b8c09443258baa0c9290cc0fb0299479e1478a018b2e479a4e2ca5714020e2c4e25217818a01ca90ac1b301aa198a320cd9307021902909c55909e9484681490029797) (ReplayFast.packedGroup 6 0x2e845d48b1302ba1fb209bd2bb0cba1a945d28699176202f45ce82ab026e2e840d881d3a4f6107a09bd2ab257619743528ba50d322ec405e8b9d00ba0aac011880d1fba10d45898ba90cb2074c37886f31c4a193411281371d1d074e34c8bb1086a074c5db880d162602f45ce82ab00ba197495d92ab0cb219dc5cf802b1012105c5d98017078a151c23b8baf091a0e9a352c0bd173a0aac077802925761974955822f05e6399c0de928d1759197634c8bb1017a4aba0e9c02325721a645d880ef017a2e740e981bf0a0a0aac9558e6683a7074c5d280bd173a06fc34c8bb105e64a845d48bab254e08ec119865d16262e8c01b86a48cbb08ec7c341d38fa62ea405e8b9d037e1a645d88505055603bc95d92ab0cba399c597815505ee2e840e98bac965f1f4c5d492bb017a2e740df86991762141415580ef0cba05748f8824316251f4e05e8b9d037e1a645d885050fa62c4c4068ba11df62ee23e9d2a7255602f45ce82ab037e1a645d8850501de3f3c32e441f9ebe36dc20f46778cee1f4c5d280bd173a06dc043869917620aac07780232576030494280e701d62c4c5d08bb502ba12945d58e4105e60bdc9484677817a2e743e98ba5165e0bdc5d682f3030e00ac00e8023172a02f45ce8ae9030e46f45d48b2f05e61f4c5d282f7175a3a245db92a7036e0aac043805d1c9a196c33b80ef073216bc1a692b69d13008c015801d005249641cc90830ad5393605e8b9d0fa62e9459782f7175a0bcc0c38699176200ac00e802309522ecc2d78b958732443c5ca4b2f97521f4c5d28699176202f45ce8023165e12948af80c106062c4c39a8ba0965f2ea49538b2e8fa71f4c0618eae8fa7021c05e8b9d036e0aac0c38e4d0d322ec40778029045e0bcc3e94e4d8d322ec405e8029095a2edc11782cf021a137c26d856c965f1a645d880bd173a021c0db80ef05561f4e2808e668df34a6c5d24699817a2e74077802b0852109427b87d3176a11645898fcf0df202e4058813d1c5a1a6237cc7d3176a008c7a2802b084a1f4c5da8459162602f45ce8023254e1be40d88ba1060603023e9c02b084a02f45ce82ab00461f4c5898fcf1c9a02e40d88ba11fba2ea458992a508563a3c325864d0d661c0c597829e9c9b00ac21480bd0fa62c4c7e792a5084a10ac27b8b9d01de1f76956813c8fa700ac212880d17424a147538ba88df300ac212842b085213dc05e8b9d055603bc37c813d0cba36f400187d28df302f47e746ad86c62e9a352c2ab0d3a2e9c0448aea896712cc5ce469988aa3f3c5dc8e89175d08963ee8007044912ce95a92a8845712cc115446da5422e921a7cfcf1d1d0506117842905e613dc0a0431f85ee089212bc453177102f601180c1018602f45d69127174a017c0818b9f010e041c08282ab00562ba41a78bb3063e49a42ef85ad24b22e9c179814903c6388434c869b1cae1bdc72a8257031611b218fcae90206041408380bd175a0d3c5d980230182030c5cf82ab01de0c7c1cc8397069a0e6c6e88ba905461ab433b8f4924662eda1a7c5ab0b5e0d3c2ef446d88da10a41e48bb08cf70c345d5434f863e2e5205ed2bb02062e7c8938ba5020e04140159269017a4a245d940bd805602f47268bb12576040c5cf8087055606e48938ba500be041408392690cc61be41e4805f15d211b429a834f0bbe16b4352434f8a2215b205ed2bb02062e7c04382ab0372449c5d2805f0056041408392690cc61be405e867b01de2ba45db92bd176614dc7a4834f174e16b42ef846d07922ec42898428a57b2e7c944c05f0b5e1a963528ba6a4d32ba49448bb7095a12ac5d88bb3085216ac934528995d239345d8928909522eca944c5ab0bbe48ce288856a9c9b143c21440bda576040c5cf81b9224e2e9402f8087055600ac0118649017a03049448bb71c9a12942518bb124662eca726c2ab2576008c06086b1176a0c0c7228e4d17414a2625384ad17624a2421252bb80464ae606180c0a24f49c491d42ab80520aac11782ab25422ea41489126a56f3d245d942ab974a0a4c5d38297175a0aac1b1802b00460074887802915d216b495b8bb70ad6136c841851102194ade5d28293174e16bc5d98297175a0aac1b18b9f069a0a3c5d492851626008c7ee8ba1017602dc077802b0a6e3d2433c867d1cd21be4390846d0ac200241e484f71762108c215905885572e941478ba9052e2eb401180c105262e9c014826105560e5274bce9701ad36ae0da8daaa47f03bc0cb8fc49d4f01a47538069247d3a9e0e184af05323a9a82cc0cd18a705a40384811a0b2105a24dcbb9084a0f541e68baf1022126c6298bb50886296a95ac80d02be2e82959c64d25631c0c78352a581a2035495252ab8112022c9558ba69e2b10b478a52af8a022e72956ce2d1d1d4aae2d78bb2a5533f3c58952a781a6033c952cba1101a2c4a893d26d17593a4e5898bad073a0a44066912717463a4c13292a38d3a2e9a950c237175539367268ba8a53f034457546e5887e165c372529d81ce3c421e3c4a3078e11aa94dc23b17554a660d881b3173a0c6c5d65191820a464294bc0eb176a128c25284a717662ec49198bb69c5738ac039529595d2128c25284a717662ec45db850723d14a4e5d59291975a4a3e1d483969da305540ae814b1739094e14682651d263b44129528d8052)))) (q (q (q (ReplayFast.packedGroup 6 0x4ee09d8e2d1d1907be0b9800d00060bcc00b8b9d037a00540618171162607bc5d480eb01ce2ed45d0844502ba3fa403841ef82e6021c5cf800d05e6005c5ce81bd002a05c4589802303de0c0c5d0815d027619cc36a831883df0a641798017173a00540618171095e03b40f7866b02760554115864b0d663aec151422b82e20ec458941ef82e22c4c32183b082e70bcc00b8b9d037a005406181711626016c37a8e550c8619bc0e9817307622eba0e9c017173a005406181711626016c0118bb5060603ac5d08ba91c763d343ba8b9e82e7005c5ce81bd02e22c4c00a80c3017e008c5748bab060e0c4c0b98ba3006e113c575417383ca3f0a074c017173a2eb40de8015018605c45899051015f12cc00bc01502e22c4c00b80e7174205a411580af1c72005400b80eb176a05cc061817116262ba407482f30c06074c5d282b11c4207bc5d382cb0b5a177c943850b176108ae00a9297002d07be0e98ba5015e38e407482f31c422e9c00b8fdb174634bc1ca8bac83a749c4074c01708da008c0a580af0e2e005400b80e7174203ac5da817309ee030c0b88b1301d22ec42878185176e06d42b18343047a0e5c03a8ba3175a0e241c38f2c81d302bc3748015002e03ac5da817309ee05c45898439094a49ec20e40af8c86005400b80e7174203ac5da80c302e22c4c033c44f1e65005e0b88b1304ae05cc00b8bb10a1e2edc0b88b13175208ac5d28015018602bc34686ff00ce1d445da406782e6005c5d8850f176e2ea40b88b13002a030c0748ba102d206d40e78bab07360e745d6830d072d005e5d4822b174a0a3c0b984f700ce190c3748e39224649ec11380170835019e0b88b13002a030c01180670296055483c8e8e80cf05c45898ba904562e940b984f7002a030c05f802315d20bcc30181d3176e142421e81ef00e63a3c5d1803900ce36e47e18bae83a70a3c0b88b13002a12b40e981b517420c0c21a838d044a002479a86a083a7005406181d28457008c1159271029508ae0aa8ba9002a030c0b88b13175608cc5d182531d1905ce011815324fe05cc5d8927b04562ea41478171162605cc5d8802302a605349408015018641e4317422b8046054c115867b175908ae0b98bb10046054c0a6928105e60c245d2927b002a030c0b88b13052e039c5d081b301d62ed421c822a8613008c938815282e7008c0a9814d002a05c4574817306060c220b9c02302a6053400a817115d205cc5d480e70613061418a8309227905ce0b884af0046053400a829902e603b21d8c039088a49d21a7c1b11741019e011815502960c245d5401580ce005405c834e802b3abc5d2927b002a0a3c0b88b13254e10f4317434f9e2200547578ba5051e05c458992a71772165c21f8635176616bc5d38e4f1c72190c1a743a78a7e066200ac01517510e3621c9274802b00545dc42299da22e82034c44f0719005623680150b2e019e89f8bb0802b03040328067173a2e9400a87bf05ee4a4a00ac0c102e22c4c0348bb1087e019c5d28065002a0bcc1148ba3047a2eaa114c229006e38aa1c6d2751e6219320b8c17124e50c6618c819682e3456437c8bb9101a2e84011838d173a0e9c5d883b10d6a1c0c22680d71e0e2edc287815302e205321d8c80d1742008c3a78bad175605d473243a7851e129421b859701ae1bfc729869b1e150e3614792a7177220345d081b1071a2ec4252843714010e364068ba11d4e126a008c4a50362057c21a8501071a0044421438d82be10d40d8850110210a86950844f00ce0a840604319869a0e32018c31925320bcc5d492a7004649b45d683a717560c441898307173a00c491f8fe8874f0c6494c82f3254e008c1a682cb071a1b4c36a8e691c8600c41908b9c8633057493e42a18632008c5d48bab04a605547588fce84a708cc5d1864b0d66190c351802304a62eb41d38b9d06221cbc15081b317410e9e32186a304a62eb41198ba30c961acc3358ae9037a0a841798313060e04fc27b850124dd0a8606183a7045e1a7494a8ba706060a845d0425384662e8c061830b045e1a740ee8253174d0c6633881ef806e030c03940b183de0c6411740af851e4a9c0118e690d363a3c11281551e763f3a056cb9d037a0ec200ad2a717524a945da873b17622e742808fcf173a4a9c5d492a5176a1cec5d8843f016202b40578e4500ce2e942cb80150dde10621d3c05b0d3a2ddc5d38ba301120a5401b8e1c85573f845cf413780d2381205ecba11626057405880b9017602f40338137174a2ea45d582ab175a4a3c1798e2e855702c405c8067032741445d240bd9c8a02f209bc02300ce01a45d28bb10e6a353425482f3175a2ecc3f783991f8a2e7c1a68136817b2e845898ba9018202f45d28193175a0e9c1798ba1073a2c4c09a80b915d215ac2b482ab09ee2e7c93286730daa3b145d385ad20160c1c5d543a79626057474942ab95d215ac155856883272e8458980bd174a030409a8ae90ad615a40c982ab97262ecc2548bb10a0e08bc0be8f9d097e37ec5e541939f8a2e7c09b834d24da0e6205ec7351a9a2eac1798bad072e0e641d6834d017a3f145cf8137817215ac2b484f70a6a064c39b40bd95d215a429f900e80471a645d88677173e008c25684a9176e2e4c5d94023817a2e7415580ef0046197495580c1026e2ed41818e4501ca) (ReplayFast.packedGroup 6 0x158e31685629753129478a4ba78ab2454a5d2c16d1b8d07ae0f591f8974703148fe4ba18066485a402c19f10092e7e04291fa8927037c249406380c6477203ac16900e92e761b89112909321241264b9581b63d5a5c8c45509812e260298df09673031c7904b2f825204b402a90e8965706dc9054b2988b22c4a593c3211e6d2c4e0bd91d885df014c094406580ca079c07d8053005e09841af8ebf05de053257ec051079e123c20543a781fa0e9a574c5d51b152a7654e843d1ab12a7654e844917212a766c1844f17112a2e81d8d62948b0f3471e493d870224f2364c6c90baa37d2521c6c705f91fee1b290af221d0ade31682b70ff51fb63f690ac940712fc500c4651dc2118a4c7c12307f613c249ec2c11bb524de8148624916f0fac276486787ee408a429c5ed0c11212e0c483830d41210e1bc862d1ec52106042805b018a4122408ca45022e23023f6c3791e9e389a3e9cfdd0b85147e28f8a6510d2149c54e46998d32290c5df47bf85aa3cda3bdc51b01f645a20fbc25f03ed1dd666d8c7b02ba2d9a3a8c39319d1136616184d885630744158474f89ae3dfa39dc70722d61ce2397c8fd1bf624da38bc0bf0bb241ca37cc6e123311bce5f687570eb61ae436686e10d96466446a91a68de31d6c31240119a3e349c66d8d231a3a31ec14880108ddf3b042d942b185620f02372c1b103951b560b291ec8da7176c16782cd225d17e60888115116d172e2b885f90b951ad62688473245a13ca356c3f70b291a9680383fd02923f42350ce0b0eae1b3438a8e108d37015484f840c8d3302345218c7104da320233dc08d04ce2fc233bc01f005204aa339d1f5010519c606d80a68cbb2ca45958265164d19661c0838b1465192e2558fca871b0e3425290348c8f08b470746358202426a317c1d11c25169e12e8dc32169158e1bc85a68a7f3cfc75b450b809a3b4a283c0db009a028a259c4df09ba0872257c5e7231a177a24dca8b0b7224f2144c5b320360a22246d08d159d11b60168260883f15f405f441d84ba0dd4144441b8422426220cc38f218a040c19a8326876347548758f7107da44a21d4d0c70723379c84b438988021fe21a7c3771196014c63e433385860ccc09082ec86330b0c1998f84862b0b0c1998e0e86270dec1078f2a861f00ac01081288613044c08a8892860b2bf4182852f15390c1e9208aa48047008c5fb8be504ca2fd2182cafd15690c0e43c914710d10bbe2bd8e2885572ce493542a3899e428a150c5570bce474212bc3f52425094e7d684f084570cfc8ed42298ba63de2113c4c91f0108962da8a0a83df16d450d41ed9bce37b20e9c2ff09fe37b20c9c5b513ad05ce2da8ac882e316dc4a1413f84ba16ca09bc02f0afa097c05f40e9824e437c03340bf88e616ca05ec615093238fc24f40af894e070437a40ad81fa0662036cc5d03422f0a018c84110a60e1c1c5884a8047008c69a826b1a21008e13682671a1d005e06a8f28802b0ddc63e401380262e94950802280272eac0098297175a0a3c5d4928f00262ee400b8b9d02e22c4c0188ba102ba0054061806d17463a343218e390cd60a5c5d680bb016e2ba4179830f060a04fc37284f724dd01b6009828f047a2ea2018c01501ce008e5d4801305222eb41468ba7051e4a2c5d24013802e00540618171162600c4009830300462e940568bab10ce2eb2009c01302e202f400a80ed00da2ecc0578bb1026e3ea2036c017173a05c4255806c817b00c400980b9002e2e7400a80c302e22c4c07580e7176a2e84011815d174a2eac9479051175900c600982f300622e9405c8017173a0054061817116263f3c7174031802a05c45898023176a0c0c0758031174102be00b8b9d002a05c425284ad176a0c0c036c0bd176d019e16282ee802702bc00b8b9d00260d3c0338ba5002a0c0c011c17105422c4a009c01300ce2e940118017173a005406181711626016c70e8005006e39045d182f316ed008e0118089010e0aac5d34067802e05c45898fcf002a030c0338ba900da0e6c3238015018605c4589806f01d2000c05f406d8026005c5ce806d017e06dc5cf80e90c8638e41cb82f3072a388435640e9802a005c5ce81b117420c0c06181711dfa2c4a05fc0671752005c5ce8015018605c4589805b0dea395470e8a030c861a6c00384f71d1e089c2158415084e2ec2036c017173a005406181711626022404380b3174e2e7c3bd8e2e80cf004c00b8b9d002a030c0b88b1301ce2e840d88e2f17560bcc1d480670112021c1c84067802e2e7400a80e7174206c40758bb5018605c4589805b0dea190c0334013802e2e7400a80c302e22c4c5d681bd00262ea40738ba102ba07b40c94013802a030c0b88b1300b6005c5ce8bad037a03a472a869b0cde1bd432180bf02e62ebc0f68ba505ee4144112831f03a601b4009838d131e2ec427b8ee083db02fc0b88b1303da00dc5bb8ba283db02fc00b8b9d175a06f40b88b1300b6005406180e90dea190c0118e1d1da22e84115830282e705c45898039002a030c0b88b1300460ec40378303045103a600b8bad002a030c0b88b1301d202b45d240e9817e022495140bf975a03a45d2817303de2ebc0118089174e07b40458bb3002a02fc60e8ba3001a0bcc00b8b9d037a030c0b88b131f9e04ea115c17116260054061844f00e5)) (q (ReplayFast.packedGroup 6 0x941bd8379023225bc4cd81c51c1a1a1436f9199134507861bd88928267168c4cf411983c20dec0998607223e0dec09981e10232263418488388233205c1bd8133023225522fcd125005e15f47a14133821e18747c683790266046408786070bf2199c4df8855239e460213cc2791ed1199e1bc813306f625ca099c667021e0464099861d1f1a045c0888869239e2772333c10f0c3a3e3409981191142234c8e790248267187408786671f1a04cc08c8607004a27540a392350a562a7c46981890d621a4c33646b18c3a043c7c681330c0e0e0c8bf469383860ce40bf466d8f220e82333c10f0c0e18747c68bca8c6322ac088884e826718741ba837b0232043c7c6889b232a199c4af91cf026504661bd8375023218c4333c8ab022e2582318c61d06ea04640878f8d142504661bc8119021e0dec30e8f8d12e629020f0c61d245104661c082c10be2043c27b837b0c3a098c7c682950d9a364c59b8991058217c41c082950d9a2cdc6f58d930c0e05940cf881b02320bfc36386dd073e034c146829f1dca1ac208cc19f02ca070c07980890d72043c02e813523c223540be866d0cce1a4c0408eed223e431c02081e1040618c408c8583099a1cea14ac381058217c436286db05fa0bfc1d08295073d26461d08ff30dba056c59586c70cda0bf472b82938526078c12a49678be20e041608ff505ba1adc35c86c31cc61b6c8908b3707420e7c1478deb01ee057c0698e51027925460af8b20929f00ac010813091af052408648a5a3123d0c09488a5224922a62129054914b0f3491146a183121a8244dc94f1136045c4d848a392ce22c408b8a1690db1aac4524867840a084401746ab8d5623041c5889c835306a4341867f1ba61c4c6f948219042235c0898111132120864368821022e20fa426c95d1ce2254240bc10f239d125e70c84968e6b410473f8c5c8de30e0459b46ab87060e0445144d7986231ac637431f8bb60b3c89742978a5e29f2012cc71004901b665f8cad1976316c39a8b44804b01b430184d7004a051c28d861d06ea0a5c7d48eb6852f180c30d92531e6e1092012c02500da185c5e5833b1fe107b61f09022826704cc4548115102d04ce08b8111109901b601286f106f60dd41bc806d052e04cc0f68a0b21a209fc88f82bb063e1aac16e86f3822e22aa355c39122fd0c7e8ca8a1483db27ec868827f230104ce14b806d06ea0de430e80250de20dec18f86ab0de60e2c51a896b116a04cc08b855d03da1b2a379c29706f20dd4378802500da0c7c355838b0582135c23789bd0ba6219c21290550de614524ded01700d91bce2ae813517d91aae3798a3e863f0a5c03683750c3a0094378853509ee0e0418f81330aba1aac54986f384fe43448bf46ab87020b043798ef8826704cc0c38f0f1c6e36cc869431f8de20dec4c3837b00da4344012827f223d0a5e378802500da275c30b860b04fe2752036c29700361bb403642978de22a4c1bc837b0de200941ba861d052e26f451a896b116a27ec15d811707160b7435b8d991cc637b4738855d21750a5e3788a8d13ae1bc41bd8987070e13dc13182bb0722431c16e8585063e157477c87590eb61b1c3708296863f009437884d70c3a0dd40998f0f0a3217fc6cd8a81022e233a14bc2bb070e466c81683a11b9a0b7414ad1e101a60a3c728406d8c2e3a742e1402586ea009426b806d245a412a036c473004b0dd430e82971f3a043c30b8f2f07f60fac305806d0de20dec1bc831f1a1e1bc41ba8a9114161bc43558a8d0d961b043a590b90d6e366401286f106f2186c2be91a5052a161454c85eb0c4630641c589bc8d570dec4c3431f9f3a043c597921d0aba2a444c38a9314161b2c35b8d99208228e214bc06d06ea187487984d70a7e2efc8fb84f2852b0af48498e5b0be2276a036c61d20460fcc03690e51a1d077e14b82951a3501b630b861d06ea30d481183ff080a0dec30586f106f2186c7ce8b2f20d2075c014921d01f603f42ba8d11231214341c9834b10c608bc1558ccd0cbe020c10986ed0186077c008815f190e2f0c648806d1b7e31d20efcce518ce33a466d8cd317b60a3c0ef86ab063d34461bd861b20d64822687cf8d18fb006c5db451789ae04cc78785168f731ee48204bf7833e46624dbcda520a91bc62088c7d1a2214441bd801b0c3a0de41ba85b517ee1bb43788eb70aba37d450d89b7028e2b1c40e899d0d961adc6cc8a4b20822b224dbc6170b86030425f8d0e923324644db4d1198e231f426b861d0de23adc5fb8475238e006c376855d0bfe180c687c37b06f2185c06085af0b86037c14281f9238931c600d8c708de331f42ae85b506f60dd41bc8187143616d437881729903185c30546f1933a292c1c18c5d158a1b442f986f098fb135c30e83750266152c787851d07aa10947e68c71818212fc9264bf78c3a135c2768c710aba2fda638c61d06ea135c0998f0f1b4e493262ec3830ec12fde2da837b06ea0de47ce810f02e6286c525899d21a20e0c56387b91c152fc6082815297cb0e2c8474bbf832e15424f3c5f10bd6279a5dcc9e50bfa27da5dbc11d024600ba59cc1af1671106616784188c5f0d0c317431f852e0c7a5dac1b124c92ece06a926088df11bc7ac4bb1819248025d7c08924492eb60678e8e895312a481f43c788f60f1a5d5c45124ed) (ReplayFast.packedGroup 6 0x3ed26b1c5b514b5247e2dc891e9ab307140888f5085430a848e988c285432474150897a945716d451545cb8d82172a503d195140d35362db8a709a971d0c85c472b858217c43954d35803615d423985b304be34d48dd87909a6b006c23985750b66097c8398cd31a220d7420183f11e1134be20081369a23006c74e8dce99a7006c839819508e60d8c37780c1097a026c3ae4cbf84ba43dc09f4cbb880a22542794cb18152400402684f2995b02a4800804f0b29327e19f8dba992f006c3c88c97005d04de00d840b20e6065409b4c878bbe320600d8ec098eb046c638c01b22c531862ab84731efe153c26f819698bf04947ce4c5b87de076a62cc50702523b5c096413b819e04ea61ac363033530be8c8814c87cb0f141f24bf38c5a1a1a5e8c5551f352f0e5a8816118c92ede58a81610d312c8607b8b20968b129420b4b238a6a11da590c53503212a7e045808718c12a6615d85f7070e425c3ab87591d4a1ae43638e7905fd206e40d8c9e952b17741754a81a3de326a51fc25f06d92836268810a93cf177c1b2920685630d0c15849bfa40e16ca4decac70b6a2a42486ca0d0b7224324dbc5b50b6e24224d8c1ef1415266e1ff855920ad26460e28c3092e70fe46eb86151f5d25b63148f9e89d317948b784e91711119e167846692bf15e40f2859092bb24d4290892e8e6711f4399492b91ba236c2af88e491ab115c76d4543810a022c5e843db8a860f6a452c1891cf50d9e1ba83669137180c28d90550bba0c12447c5ef13cd21b6251847d096238c404a48559b2e13ca182ce2921010c0e18283029083140427f8d4a903713fc2808d76902f31bc650839d191d1f765db84f08f23137c26e802e8e2712948f3471182c21f72385c70b036e06c40de8cb08e171c2c0d781b918d11c2e62f8c588e0b0dd412e82868dbf06641b746dd82b2210236bc1950d67137c086436186c2494a355c86d0d5622c2358c61d078207440604697a1f22b22349c57b0afa2eda343c5e51e351a16295891c8cff1b5c009406f8726443c8964035806a03340b1806e8cdb02241468e548ccf444453a4539811202145f944e789f613fc64d40a1893a028424c4497892e2a542dc8944892f16dc49544818b6e16d4494428183f239d20e3c25b0afa46ba0ced0a30bb23e22046c2cf1b4100960468c8111c602340128c8109020a041ba8a1f0c3a071c5538497021e067224bcac10312078436589ef0d7e1a1470681c504fe21e20e3cac10312474c35b8e63038d120604683790c2e182c527428199020a0218fc96d111e06244ae4281811a0dec4d041e19bc6379437841c798ba2b3a0cecf8d154d04662678280811b06740f081c7011a04641bc831f0b46293218fd09314a10a062768edb2445067604681c7057a04640ce90931cb617b4566419d823202340e381e10502098c27b89670c3a168c2d2852b0a622b1455289ed10ee43940ce427f899e15a47be41ed8102409a0f0c37903c207b45168379004a292430e8c351482131c0e3808d023229342f682bd0d961adc31b856f202d07b60f0808d038e046401284f70c3a098c13f81ed031229bc61a8a9f0a5e259c43989e9028e405c81189b7249907b60468119038e1b2c35f870903c2009430e88c311ba30d446984c703da139a13fc08d0232071c36586b71cc6317418f827f11c90c7e0468119038e1b2c35b8e63057a0d4c1bf86f103c2006c012861d14de27a461a8a9f0a5e4394439831f08cf051c19c8f9484ff023408c81c70d961adc7318c5d0d7e1a1438981e10c3a06ac53b8c3504fe12047b08aa884ff023408c81c70d961adc7318c5d1f662a4a0f0c08d038e0464012837903c2292c46f8abd03121b2c35b8e6318ba2b220f0c5b5011a071c08c86170d961b043a590b9151e414c53941c786ea071c502827f0b4628720e3c1c706ea187461a81e1143509fe1ba842b04fe286c2da84671415121e3ff8e490d2d119e0e384cf00360dd4046811906f6187430d8f8d09da10041f7846720ba22942fc84252395119e1ba8e5b0bda287213fc1c7099e02341ba801b02320dec30e861b1f1a13b42028575114a288482e8e08838f0dd4012919503c2286c13f8a0b038e09e680c8f1e83c30dd430b85b520a6282a0e3c5b504f2286a0cec4cf1f1a488c5db83cd09d904ce4d78a08811b0dec1ba89610cce0784012837b0c0e04641ba861d04c6266c0c48133131a131c0ce81c70cfe1c140d584e7011a447c2438987097212820e3c2630c3a0dd41bd802502320de40f0866712de04cc0ce899b131a131c0c487131cc63d8429c86f108ce15744aa81c70e861a040d5808d0902127c4c341c7a23a3df426d801b133e42e41d8899c833b266c4c684c70312055430383e109ce1c1438587130d0e3d8429c81ab08ce12042ae808d130e12740e38497033a447c2958ff708b62c8a24bc4db028a369a0e3d25b09b603ec6d3413383c200941bd899b03120de44b7801b0cce055408c84f70c3a186c13184e1099e3e3408e84ed0246125c33681c70d261b1436d8743073e1ac445289550be20b0417e8609051e04cc299829f0d661c42358c01b1ee2267485c899e8d271b3438a8b3706a625542e48c2f1ef919b66f78e0c892f006c1bf838112aa048c2678603244622941e685db092e2eda333c37b10720dec1ba896103c2))) (q (q (ReplayFast.packedGroup 6 0x212c21283cd0b1d226e07d812900a6226a48fd0c3050d24568dc858f0bb215e43ee489b8b2a16442028dee9117226c4459110919b0ffc7d690a2911702c487591bb111605240178def07e2163a44dc6070162226c88b91b907fe266c2c7857918f9226e05881471117178c425858f07e2100c87584251135212e2bb88a8897b12f406046f98b4625f236fc91f14b91a964a385b9152d02a646685b91115011680080450152117c01084288d2f24c42dc8a7e877724542dc8a3a863740040228464860f169481841f58972156434f83f520a606a68f49107094102c618383bb0b4629c418d8a4b109617b4058887503ae456c46f8875038a133c78b8a8d035226741988313127e023c5ed8d311c9906a626788df10ea071456485e505ae044458c8a1b0d2e06a47ce8f9307f615a41658603200e1a940a4830d03ea1b7a0d4d0fd059621d446f811105ae3c5c54684cf0df2157449b8abd0352061c7c187b8926f155459780fd0b563ae237cd00706223c945d28e0904911a5e16584cf185a12fc71d8937025102c618d83071496237c1dd85a314e2212c2f28339164e29e40408e49133a2a3437c82cb0d2e29cc1168e0b0ace383472a8181028602c425f83fb1eed395654680ad0a0e3e0c600808f127d383604083390bca060c0c28143024602c2705cf9d1c1a43a2539c24d05521ee62dc893e8d2f157434b8abd09a215547ce90e90a960fac8f48e548df3237c5648a1b070629cc70587350f721d6c0cf86f894e7157434b8a731579399e1548b469cab12fc773484b860e212c728cab10a422a8a6b1c5b91519212e1dd85a3060e212c5388aa31ac614bc43a4a2599020c12425c3bb0b460c1c18d89ff14e2289443a43bb958a0c1e42583bb0b3e0c1c43b4e4fa3d2117a183c3070a522acc78b92389c9b38ec054484b8776212c6b1859f1566148455285b5151e392625c83f51eed358e16583390c06051c59391cf20663e1411684bf1bc23ddc2108055081e18d4669913a9097167c566831b077628942cf8a4d156614845528a79133e28744708d6310961ee48708abe9ac715742af8a73157d29e60928a7907d64072539cf9d0fca155490e8196944b020419c8b27239e409c1ca831908ce365c92d8f768777167c2d28a72871f0dc41c78e72863718b4159831b22ca365c2e1431b856618b418d85c280f30fec03c845e8637181c31783bb063612fc888431b866a1fb4159862d1c92170c26786030182039415a824d1ac60c6c2b48a249c930acc31685c3097e2f2a1ddc62f066a0acc1dc8ead077518be31682b31c92170c19b80c10c5e03947504e4985660cdc1dd8d970771391634b8abc9c87130472580eb0771390691b899c877718b477983ba8aa313442aa8bbf01fa154271ec5e509a2177a71dc3fb08ca011c27844bf897e030271cc615093138c6026828a9b6f38746db4e0f824e383a717c5591c5a13bc27683ef18f938b62ac84d31b0631f420084f49c5704440e28c2c9c4b155c3ae854b01361e4270ed21b09dd3866297852b1069384e15e81f91ced38462688d62964f133c19c80812446492c4c79027084200bc6d9822d049902c611680b1005e0fac5938460966f161473a49378c0600a40a486a5064e15741bf8937074129e619c808114f20ccc59b802f02364012707c11f005d38361f58c7c9b830b3c8e04d638bca437c76f4b3781020ccc59b4d5b81f60ca259bca79028600ba53cc22d040e092a199c2150665281e6e3830493f303f4095474588e202f2395c2bb22111a860fc83a88b0329d4150c6a1054229c431685b50b6e296c48e83790d0d0a8653c89cb0d4218b44618a0714e229941c585f10b0229bc4fc86b90b6e0a846b14581898e062473886cf0e8a1cac2c08e7c94f31a8453c917f0bca18b42da85b714c624942ac8dc08d43196459b89cb14ee281451685f1118638340e2885d1ab61574350862514de1d5c7ce86b9021e04949274d5b9c1e356c7384e0f830e06243f28a6e966f19644e5917f232a29c446185b514b62cdc6adc6cd1ab52cde9078b3704a2061c0c4871714dd38362f8903c9ad309448594d5d94de157c5364d5b8be227e63ab8622935f04e42af8bec8cd30e2c0c485851c6d0a5636682948cb304cc32c89ba806f00dc3344659826619644fc413382660e044d789ce98c716dc48e4bfd9b0613ba5fdd21d165d2cd659a8bfb02c2318a5fdcb3516992c365868bfd08fa11ec5fd4bfd9ab6120c5fe4b0d97fe35a423f8d5c89d3092c12380e30105075658681d4814f0374053401b803613a242ac01b10a9226e00d889a8f23006c3c8430580360c123eec01b0fb91ac600d86b08d27006c34945f9803617e25c4c01b1711219e00d8866973b006c5ce406f803601ba3e9c01b0fa51fee00d87fa8fdb006c3f64e098036433a377c01b0ddd1b4e00d86d28967006c2594635803618d2352c01b0d4912be00d84ae9c0b006c7e14c1d803630726f9c01b24cd37c600d8f089bdf006c7b84deb803644626f3c01b1fdd0ec600d83b09bcb006c8cf4dd18036469226cc01b09b1373e00d918c9b8f006c8924dbf8036453a6ddc01b221d36de00d90a487db006c1f64db380363f72376c01b0dd9368600d8f5c9b2f006c7a74d8b8036374210ec01b0439030600d80c0805f006c0174d838036365a6bbc2c5067e) (ReplayFast.packedGroup 6 0xdde2db882c85c73dc4107833d07260ddc10b804903ae23dc7bb82e291f3120447c42e398e636c41718b729d1307145274b99806223e61c981d71dad01267b88215040e0ddc19e8e6d173208fc74482eb023e012470783eb21d23d42024c3771ee2081c10a8e6d173208fc74482eb0092360c7be40499ee20ddc10382151cda2e6411f8e8905d63c5c107833d072639b40eb8217009223e401884811daf32fc6744c919a7e35241338c0a91f30e4c0eb8ed711f233a40af8c9091f3246447c89c69daf0e4c76b4e898bba0b8c54a84ef08b641f25ccce8905d6179c7078d8307d63cdc5cc84609efb383c1f584ed0c2a36b47be4e8985c63a2454a4f7d8bce383c2bd91749ee30ddc1748f711eef01fc0604ec59d8a26fa7b8c2c7049708bc125442d885a35ca6b8c437086235c251bc2c51ee246724e9ca8713a60e1c51b4f71825603f48964f4f886633b21bbcf4f041e476c1bb901f01c60a2a7a7ce6d1e9e2f2a7b1c42516e93d3e7a78215042e081c78a87451cda3d7e7af8c6398c629c27afc82f0a6226f27aecd571a9f353c21b8d528e8b0fbc3a286869eb316d44314d6b9ad62d4a7abc02b0aaa11d45df4f51833244b27a7c2e90bae3d3c3068bca9e9f0ba417882c7024e08bc2744f4d88e216ca79bc3eb08421182790c52f10f505ce0b98a929b0f16d45494d858ad6153264acf37183f2df467a815d19312ab65568acc97330f648ba4a838a522a0a5cbd1150c110dde7ea8083008e0bc219ec33d06ee2e3615983c18c5a0f0217bcc951aa60bdc6934b8b8a6e2e5a26bc4d702c6057460f444f889e114c223844d17152dd66c2907716e911165c68f21086611146ba4b8d9ae22dfc21c8d6e96db2d945b8826516d9113e227844908822e62227cb8d089e361a7a4c02b081931ae6358b409e8b0e2c16089ae9e432e042168b829d8b3b141e78f1495172a2c2c046679e42199a78acdcf1e293c868888f20952b2a542784f3b8ace3cde8bc8d6c9e6b156424f4f3388e231c25ffc16118f5031694f8aeb018a2ffa798c4750ab53cb62dc89229e53015453f4f2580aa1032719c491080d35ae6b58cf0818f031c7194d5d884e0f7a659cd5d14ed2de606681ce96eb36148304a8b95162dd46598b789e4321e42938ab49e3741c48324f159c1e0baa5bad039085a2dd26b5c44519d532966528d6a9b630ba417580531b6131766f78dc71e851ca6394860897ef31745fb86ca80d3129c0344f0ba08e0ffc922821b10a93c2626781da972b2e540c24c9f842e327a783c4c921ad09661ba825884570204115425985a2096477ec0ad06d90f16128920e871b0f141c64947928e268a77dcf171389011669880449127433444946d39f121b4c8234cbf91be42ac52543d788460f5c2764c75858a31d2150c60705412ee62f78bb897e3079477e4ba781aa3bea0e6c0d5039921961ba8cbe8a87021c2a147fb862e2fc231cc4d3174d074e2fa81d289970d8c88640f981f2132a02fc05f0c710d6e1ad87fa81a30b0c432406981a201a238cc1bb0e310e3621c838c8cf70a6433d46b58aae1ad200bc1b5002d3bf600f9262984344c46104efb894a464a0e6c1b503993bde34289409ddb0dd486e46858d0a24ba773c09f08350a9e04e82a69dcb177426a84d31b7e0bb276bc8f71aad3b4e3038e931da316dc7354ec5842a01541784c71867e373c6f3802918e13b0630b828298eb0cfc1b98c7523393aee29089949d6f061407d81829d630fe42ca4eaf851e3b1a753c3fb00a613d245bc4ef116e31f247cc59f11f12716154837b138a27d2597cccd0491271634e820f165d23e647c89c49d430d2c4244e9d908a14bc4ee4aada0fe2afa1f6c5db058e0b241f6858e90ff02c474e484d955a14bc43f431f863e213274ec9ed0b3e27aa0d4c4b91e2e15641fa81a90d3d1b5e16986d69d2727fc43a4e8f81020d0c746c2b310913a261fd83eb1b9d0f062e18d9707810c6e698831a9cff0dec4fa820f05521a741458249048e0cfc80f4e7b81b60a1a739ce7322e5101620283f3005d15462a88f9c9cef10ec5c04e7381be0a1a72ad01f0491393606f90c29c77133c2ac8c5b1a1d28a62988a289c1b16e44eb4d639ac624fa702c5eb0c45247e48f8282974b12fc2e14b2fa17a0922593ce09235129fe8b7812a94bb027424e4107820e0c9a4bbc24f06160922475c4db11150f4630185e30aea3da478f8a73202e43ac44d8c1d1c0a0f4416589be913743ac10c802e8da715dc2bc8e0e87630e9477b417f91d616e44bb40b194ba05fc05883b1003a43ac6c183f90da6050c6d4889b09e11b4e52e817f01621b4c1d8802b07f200748758d831ef2174c53f8f2f0aaa44ea53cc0810672093a52eca5d0c0e29e41814a7f8b2a4024120858f0b2a40242e991be94f305fc05883b114e700ac00e90eb0bc615d45034a5d82fe02c4040833914ba0aa4109824e94bb02c40bf895d8da60ec400e85e321d615d41828fb312ba16e453e85211505266e8ab8aa8928f25841c1896e8c5f18bc526432b853e001c19586ae922b0fe448a417f82fe02c48758607179644448dc91b51b0600bc445c603239118be47081c510ed05fe05890eb067218bc44591b9236a31f4017814302fd24de9288a6282ff05fc0c0807b03b124c652d85b91239222e058860711163e3c88b81472356)) (q (ReplayFast.packedGroup 6 0xcfc8ce8dfd0c2e0ba42078121152a0b8c81783de82430204090824c881f3acc51b840e85d30cfc15a80671bfa185c11885c305d20ad41188067067e37f433bc617174916fe1618f2b1f16179c2df86770c06187435285ab060a3ca487144e9845a13a23a2c60706051a9630e8617093a3d6c70d804d1daa3c322dfc4b923b216fa15ac0671e56185c19f82b488db29543524333990211b4017431586660b0c2f38315045a28922dfc5bf049d1b7e01784750ddd1b6e63b8dfc8a5305241ca8f9486371bc418d8d92867f0cc403342ff8b6a2422160c373024e1d1470740e9838a2222033cf91067a019c26e80e913ea09440248341067a019c1608acf143e27bc47b8a4e858303a44fa825100920cf4033833f0dbe0bfc510887b13e217c416042ff867a012419f806701d227d412886df04b617ac42488f90a520b0474e89e110622712160cd9305821b3c36686c70db60bfc0af83a091f3211447bcd930da21d6c84b484981d2019c024833f0682213c29485310a5e28642c08efb14251b7e52889fd138217ac7a9920e89bb137492a8c148daf16dc4a0431b84a2061c38b40e980920d0419e8067067e03a47af88f707260c6c24081d7197e2f7449f88df011e2a3222fd0f30aa103a6024834101d206a436b8049067e03a40d48ed286ef3a2447140e9867a019c1c98049067e0d0407489c7152a16045638fd30b422f2c333904b1af210f421a8b87162635fa074c06700920d042c0833f215214c41bb406788be3e44162837300920cfc1a0833d21ba097c2d686df00ce03a43338831090242a2418c4cf18b610b6707904a81d301241a08497067a01241a08373058a43742d686df00ce0cfc0eb85af0d3a0e9c2f385590d0e16f42dd842d05ca090456385b7129220c449185a10495019e19e8373058a437412f80490682179c0748067042a08f46c185df0c0a3e3430a8ba48daf0cfc36b442d8492170c31d8fb881d30cf4074842c8dbf01241a0833f1da61b5e7688ac68c47320471e44d789720fd4685445f858a0cf4164c25d1dd903a619e8049067e0dcc16283a701d2019c5e886d707d636fa074c4d101d21554162837300920d0419e85e7023e32042ef86051e5e0b2412f90dc885b0b141b9811f1ea10e9e8d0912c86f70e9c89642e185c205a40af8b3a85c32d540b08c6885930fac70742c78d32056458a424b89ae31ac5984049809223e40408e09109104862df8a1108bd0126736833d00920dcc1bd86df137e290c47b8581024223e41c985e7152a092c10a82e10c4612f4216424b85da176c16382c908da00bc03b824a937f01241738f690dbe01241bd89be885f16dc77b41218242012447c842f00f60dcc1bd8a43067a1b7c2c088f7080e0e4c5b9442f80920dcc1bd812114860cf436f842e8243012436f833d11f20dcc1c9837b05ce04848db84070b022a7403d88f716e72a54260842c953b01241bd86df067a0dcc217c393080e160447b842f152b3ea4212891b805a0baa171c23f05c523e602486171236290c47c8a951c123b5254ac0490c2e36b45e586df8092246c30e86de9487085c2c885db05d928de60e82ea91f301241bd8373067a23e2508d1e9085200b41ec918e9237012430b82e7056b0ad40604083856a020a47cc8f711f119ce025865f0ce51b7e77284ee8d2f404c017442f885e1a5a311cf0d0c46101a34bcd6f087a2dfa217c449085e2e02311c40d0ba611b2221cb531e9e33aa216c42d1ae235bc2218d74885b35e42168d7e88db11b47a644dd944229441c089f085d31304725807b0309083e2fb862314861d62024c33d0092083c6bb891b0d2e31d426e83cd0bce0ba4162802b017a1b7a4dfcef70b6e29c48e68ac68dbf37747a844dd92361a5c107804918ea0cf436f802b058a3d442ab84dd0ad6152a493c5710b151b7e02486df00f6030236fc33d00920ba41078d7718ea1a5c36f919d005a18d448d802b058a3d442ab854b0a22060c80a8dff0eb9246e34b804905d23cca36fd19d005a18d416285e720263a6428a80bd225a0e9c30f43df953a0f7a34bc049167e1a5c0248081041e31d4016822f1c12093234bc049041e327c6ef8d7707be111429584968c1b2dd41ef44458d2e16d42db892687bf246c36f42f188ea0f7a115d2470505083e1078049045639fa175c57b231d0ba610a8fe4841f1114024820f05d2081c10a8f330c1a174c8c742e985e20ba409085dd0bae176c175420f8092083c5088207042a379a107c4450bce083c4df4a1185e20ba408d8121058e00ba4dfc57b005a18a48c78f310c3d11162228049137e08541038a10888b26fc1078049088a020410a82070bce379c2bd802b231e379423a83d508be156c3b94445937e08541038049088a28467998a95231d111619e89bf042e0854103820f0726012447b8a952196085c2038581042a081c2f3918f1f5231c423a855b146e111411f85af1dee43ec64848b1916228440478910952b15ec6f34a378982170403d8848937f012417482c7137e020412549bf85d2176c2eb85dd00920bc41078591137e04841758496937f16442c08ef70a5616dc55142eb8bce3ccc4df420f809204948108207041d0b8e03d9172841f0bac2ed85d70bba179c7628a94809339b410780491ee2085419e8a36841f0cf40248f71041e085c1718ed11731) (ReplayFast.packedGroup 6 0x2a42228f6903c2074c306893e83a73da422288df1592241c4f5899d0576286c55881d30d6e1b646f19003021e067c7ce8e450e69074e6cc86c303a50d063a1874b0d721b343708bf683c33da42228e5101530124443840f0a7e3da422285b903c202a43dc8ac90c1a02c42228f691cfa0a563a1874b0d721b343708bf7143502a605884451ed202a4012860d1115078646884451ed224fc56488e7210e18342228f6909ee286c43a8341157a062414a81e091cf11147b489ea91b311147b4893e8a7f3da4222899c881f3da422288870a7e103c468899d159202c473e87430e961ae436686e117ee22d450d48d19ed2111446f48b5859620c244ccdd921823a02445c8ad11ce0e0c2f58dd9218218f229fc887088a3da42dc840f11be26744f58aa309ee045c4b38e6714350a5614a8e708683183401284cf0aaa3e74874853f1c3a04741a08de4910f19dc7b48445149521b675d898c888b0124222886d0c1a1202436cd870b6e16d443680b10cee222c4c380b11cfa1d2c37087430d9a1ae45058bf7147111160248d870b6a21b405886771ed217ac73e87430b6e1ae438384451cfa1d2c37087430d9a1ae44458899130e2fdc50544458596111444348319ece380c5a344459062399c22288a7822e0b7c2c490b69063399c41848878cee22d44438f67168e0dfc14c863c913328d44b5909513f5222e73e874b0dc21d0c35c88b5114e224474091991bb239d40698e8490db16d44368a930b4a19dc0248f690c0e275c51c8987057616dc49482a91cce160436d82211b9a1b1435c8585218d21b62da8a930b6a275c2f886090e82366484b8a390cef3da44368a8d0cee3da43dc886d890219de3f683350ced21261a187ec906f386441b48318b6e16d447641ed867207b20fbc57d03ed20a62688f568fe700ac47547dd89ee2ee23a2c57b1e99132e2698c5a845308a44b9435d86ba132a36dc049244d03e602e80f883eb3c5c0fa46d380923b7a358c6150d611a962fb8be481ab03546d54697809a316233bd0b30d3a0acc59790748ce715545fd8f9c8c1b49241608319003a00845e885bf0bb606647c145bf88ee04fa2d6c8f10b722622297cb69082d14a644c808f131510be303842e89d303948b9442d80424022053c0a71a62170a207c5b50f71101e301814909b644ea065c0cb10d9100e26787dc87e308b40fb433397ee234a198ca1713262a8485088d886530cd442142f185e229da191c4cf1f1a3874187888b02510c4e8b6814d06450bc62928ab685db1ae487642eb86ea097414442e99d523c72160d24900a21072149c8d10b722232118c9030b72276210bc25b051108567278f5a840f388472c8292825714bc427411f99b231e40ae8b6480cf3b3449e4049809237ec0334049823e019c1b98f2b042a081c2f382c502560c141988dfd0626012416082e913f20baa095c0670662012408f831306e63cac1038dfd058208c2093c25d1df9047e03381270c06047c198831300920ba410b812b0b7d049e08f82310091047e0338313009206a419882ed023e049c0928333040e13a2176c06706623e2c103821505e102f634b80bc842f085c36985e71b5215d41f8840314fe0bb42ed8dcf0806164a068c6730491012619480491bf60ca4024831301a10f7e23b918e86b301fc076433f8b422b2a194c33f06510d0612d822a867f0cc44e24329868203460688f91092d0346068831300cd0c66924804d08390c563f98c2b16a2056463240d19f22034215ac67f186508c61819117097204860408a0081a30cfc15a820701a204848ce82c102420cfc8ce8373056a085410380670586179c1ac83de8243034409082b5042a081c03382c3067e179c20383050af610b4095c21504620c540954231865208c418c440781a20ad410a820700ce0cfc1ef8d830666047c36d40d180ce0cfc15a80d1065204848ae85b70b6a2a0c4144329842a081c16185e70c060c14194857b029236fa1efc1210e89034609082b5042a081c03380b105860cfc19e85e7046a03446c183df06e6467478a811f03ae15ec7a185df0642307c79d85550ad6325a1efc2b5040e08540688d8300ce0cfc09080b10586179c1ef83050af6383c36d43df9b3a08d410a82071b061b6c19e81d71b06179c08f86ef0dbe2e3c2b38c9481a30ad40338121042a081c161833f0c0e179c0688373233a0c0c1acc305190203f4175c5ad06d9034615a8067042a081c16185e705d60c14068861d0b560d6454a85d907fa472c0cb8eb886b30ad4118867701a10c56161833d0a51034603382eb02420cfc19e82c30a520342175c2b5040e0854207823505d611843064121856a08541038067067e0c54090806705d20ad410a833f0c0e0d641b98c751e66382488b84b91daa0fa471c4359842a081c19e840707be37f419981431b8246f41ac8322880f0854103823106320f7e08d8332863337f425e8ef28243019c17482b5042a081c19f8121062b0494178cd830db50ba619e8319062a00ac63a839482430cfc0908b270181048609082b505ce08541038607046208d417482f10b76280488b42f18236320463a85e70c3e170c25f8427080e156c3c882f085d30ad411a812102360b9c10a82070bce103c6ce82eb0c1a43fc2dd82e885d710a48f482ea85d3187c36f855a8243019c15a8215040e))))) (q (q (q (ReplayFast.packedGroup 6 0x392c2b58dd10a2210bc2dd85af1ede0dbc173802506fa23bc16f86b7004e366421886210a622532218c833104a208c3528826885f043c0fc877305ce16e44c382df0d6e36643108a9287bf3c7c1e78575097e3e8c7b4801b0bd2043c0fc853d0aba16ec7b7856b05ce00940bf82df0d6e36643108936878b1874842416182be05845af433f8902358a151c8d70862112c5ac41e783ce012410f428986ea15d412e906d0e8a36ec217421789960a8c5638289042e219c36b421785462b1c36b8289004a15642678e1d0092412c09481db1902085c3dc83de851301244d084cf03b60f8482582a3158e3c5c08e88790cda238c4f78ffb0d7a1c9c19f81f903fa0a244a0433f95960cfc4934289a09604742678f17004a21e433689ef009226844718ffb0d6e398c07e80ff0546076c6d7863d1f0641cc50f8289078a2b3a336cf170fe6133c2ac8e1d099617e2064c0c90cd911ee251847b0ea9033601c807123be033466e48e5952e27641c38a3a9083210464684fb191523665de88d902b6059459948d9977a2544592481b90f621141c3885689cf139c40d48d799f210fc5ab48d1803a3d22463c817073a05745b844f189e213d42ea86151bad22ee46181c51459217e51888c710be38ac4c048a9861e04a46e38d5a914732945bd48998b6e32fa3b1c3350fda1d8a1e0c61d0781223e72f82de91171cec43646dd8c2a3fb2256cd571a8a2df46b38d6d180632646268291095a070436e48878052007410f486d9bf6199a421c0b11b3520461bf8842875f0de41d7881090c70c3c80e48119cf6247a3dcc44505d5041e08385de89870b3c2614763863a1cee316873585662e92342d0eb0bc615d434290eb1ed229cc8cb8c1d1e3d0f7e2ab8473177d0c7687582b3071e18b42e186d9071e0c748dc90eb119a15d41ef431d919a0c7236cc57519250c76159838f0c5a170c8b986d91c86039418e824c811b086410491b918fa360c046889a8d0b0b2c342472b838a236a36cc4d10aaa15d471e88291976371a342c58f0b22015c182467f802619fc1368c3c86b302741ac41c7859a071a334ceff081613c2323c2cb1ecd18f62bd88a88b7b15542de41c7840a071a2dec4d11b090cfe19f8a748b13157c8eb4583859a191a1f8c2cb07e1138e86581e08987136c46b441d9e2e156408c43e99b0622da1adc21f03ce3b8a174cb7d05d2300a18fc47107d215ec899431b9e422aa214bcd83190d0a5614b8862825704ac50942178ab23c247c68e3b0d26081410b42158c760852027c049009d06a61f0858a82e3156471688b6809f0c6c027859f02e206a44f6899f159a16141d441a98b3e0a542db891706ea0974733842f0e8a06a218dc171052a013c20e831f06b6167c261831b143a2b342cf8669157d0c6e2cf8a1d06361b3c6e98b368987167c526435b86b6013a20ec04f0b3e23821adc59f13d90c7e027859f133d06a61698866809f06a40b884c3063e1074271829502e217942ac835b06fe445430487430d7209743a283750b0618f414c8b470e0a07e4027881f05be36ec4f889e9021e089c7c689e086b709743a283751ece0dac2de835a8b07270492b881e89c705c4261841d0b0627c426e88e51442138c561458382e213746cd44e38312363a20ec95b0c121d046cc84e2863f130c0b881a9052a0c7c12e8745222a18243a0874b1b321b842c1858913e2417c40f881103f2027e20e8831013e36ea2c4c171222a18243a186b90d0a18243a08d990e861c1c35c8589114e425c4ee45898c121d0c45088dd11c2234c40f8571098e162439d458382e2138e4d1896f0703425c4aa431f89860c7c436899b02e2223c26e905d0ea6396c8bd811712550c7e0b881a9063e138c4f885f120be182445188110e960e046c788e50dc2422a271c0250db239f43a586e10e861ae42f5905d1cb60b6c0fc858311321ce42718a128db339f43a186b902e21a1652089c10ec622ea18fc9a302e2130c4ad86090e861b3418f87411b32461a306c4730aae16ec19844c3852a1b640d4431f863e25d2217c25d21b90cc624e82a1813a03020d4c331054216dc30488ef0e820a54480905f103e0aec08785830351103e6978d1086630a8430487430d7216dc480888911de1d8c49742a18bd617c430641a98c6e130c77f4171852a05c425e90ac82e305c42d282950afe0cc488081a905410cc6198842e82e301240b84331a2a20a520b8c3310bca05c414a855920dd0cc60b88685052a0cc412e8fc101810cc614a86d9081e27c42f8840f0c121d0c35c833113e21d8c47243318d9a1ae48c2833103f235a236cc55708e6030425e8a5c8d0b103c4d146778b6e23ba0b8c40f02e118362db89048a7f1b8c700444588e604fc43285d919a5103e024840f088a0a5431683790d0e0ab473e87430d9a414c88d881f03f242cc5a38251241e4652222c2950c5a0de4343860720a6447a207c5b7052a39f43a186b90bd645444778901103e0aec6f185830e72043c2618eff0d090a5602485b5052a167c5474295a46e064c2f8872b03c107de0298eef025107867b480a9088a2a320e9c2d103ed02a602481d30b7202a40f08295088a3da4236860d1ca10a567b48677088a02c41658a4b1cfa1d2c370883111b107867b4844503a619dc0588a4b159239f446f82951339074e02488870b72) (q (ReplayFast.packedGroup 6 0x205c01b8b8683e3013c4d241599ed217ac30487411b32013c4b8909712ad008e11983350046013c7b4831c80470cd434e8345068608dc1198049064223cc1328023247a1a62011c233068a0cd4011831b009208ec11b834303e20c840ac83b7058d0996119823b046e0cd434e8343068a012441f832111e604d40f8802302b20edc13282b506360b1e76a8670856b0b1c135c67f05690996024883f026a23cc34e8e6f176d080600f920c82b323cc41f869d07360e2c0ac820102ba2c5402683aa840323cc34e820119a23384135837d17b10806479869d0402333c136837d17ad0806479826704ca0df45ea4159826a0c541d2815d02b2309c1008c28874b04d418a865d02ae2d3c1328b4c871723cc1d2838b045e007c1d5ce3f1c290e2e4ac869d0d3246845b0889712ca2f341c589ac874b23cc34e837d1d7e1a621bec04d05ef48ec094402380920d1419088f303e20cd44ac8343107e1a741cd8237047608cc5b68023075a0bdc1be8163075601344d683a506e23c8c4b2838b19410eb634e88f3004620fc1cd83b31cde0eac0ac83a513590eae61c8c4304ca311a1d2c95907560eb41008d3f074a32121d6c9591a920e9464743ab92b2344c63c83a5871646841b5896486430cd434e823704663af20f8c34500920cd434e823704660e940f8828311e507c61a18335045e00a473283ab068a012441f869d073608dc11d823303e2047c5b6837d064107c61318343066a08bc0148e6503e2007c1d68345009226a434e823704660f7c34c8591063a16844c091511f4a170a1efc335045e07c4119859100920d141a1883f066a0eb41d283ab0d3a08dc11d8233063a0124027839b050623cc1be8ba506350df617b815d16d90c761a28049063a269a190cc850402323a18ec23b06420cd4027869d06860e6c11b8233009242cc316831d05ee0ecc1be8ed50d0e20da1bec04f0b590c860248335009e269411b82330b4618b44be8ed50152262218ec69d00923da441d90b311e205a45b6431b80920c6c0278f690df2269218dc04905fb26a44c08f690b42269a17bcb5f19b2339c1008ce285d702c402742c1845e00b421442938a6a159a134c73b066a0c7210ec02f1b8e459a106c5370e3102f60178e99017907963ae856883c715d412e859505d602fc160417f8bee0bf48b88dec827b1c1c35c88a682430d143f6410786e22e32076c6e10d821b445fb408d8d7239d450240698c1239f42f68a7a80370dd412e8f1880230f7423b83dd0036178c2d5858f0b22015c00881e5046a08bc6e891e900d2118c2044069803638242d58591002207941ee822f046a08cc2c780570bc637448f48f1b1b8e00bc0838321202e170c31483f92196199c046811d172604842564011803638242d585910b1e015c1ee85c30c5201a4076801109a21f9409e820d095e087470786050a2246f209ec01b1c12170c30a86291de616ac2c7801107f20f742d7842500d203b42c880571bd6385480b87e50aba0fe426881f91962137444d8029027a189c3ab86b903c6366c7ce810f18fa0b7c1a58d4f02fd078e35c84811cea268209ec13d03c609a45f58c07180a10dc2cb8a7a84d30df44588e37057a2c5c14941e3981632446bf8485125904f652b88c114b2439c51985a31815004607683dd003638242d78ef30b5616442c780571bd6385426e801b1c1216ac2c88ef31c2a0f742d785c30c2a163c0348057081218a40fc8deb01da004409e90170bc6226c26f854d01023784500850d0a1e177c8b782b9201a070c1348a5115261aec0f142699c12006c7798e150b560f742d785c30c5203b42c8858f00ae102403480111bd604f430a826903f2178c44d84df0a9a02046f0855d1402143431385df22161d5a134c0110b1e164402b84090b86185470a90170bc6226c26f854d010237842ae8a010a1a143c313916f0eb605f437081c30742244c2dc896a83c716e447a413d869610bc18d83df1a8234dc68f8d5303c609a442d40118b22163c02b840908563bcc6f585c30c52185425984af07da08742a686050a22143406084630d66030c070807d05ca1c2c217831b00223ffc1ef8a8105ee1c4c9184121816229d2076c01b1c1216ac2c8858f00ae0f742f18dd100d2170c314813d011a04842044069803638242d585910b1e170c31485e30a92009c2eb8069201603b409ec6671ef20c0a076c3dd003638242d78ef30b5616442c7806900ae37ac78787a880d3006c70485c30c2a18a4779806907ba178c2d585910b1e152401386050b5e015c6f58b930a2d01a600d8e0907ba170c31485e30b5616442c78549004e18145c985af1de6015c6f586150a52487408180c1018603bc21584f71c2a03b46d081d701c2055426e853d00d22e146968c091d4634f2034c069027914f66448b6f1a8e1c4209ecb1b178a06fc3884069827a306c59d8c9d007601a209ec05d037e04f4388866f17062dac25380c881db164480b807f219603b2294c89b0b21120648785b9141d10c62e985db236646c2217ce9d13dd0f7e1c5812b143d0c6e18d8ace86fb14a447a42e7829a37440a5401b897e3da410485751e3e40647d184d100361f942aa8db6804f177c6dc81091839006e25f84c101ca3c7c80c8575097e3e8c7ce83df079e3da400d85e90bae043c38f854700ae07e429e855d0bc6) (ReplayFast.packedGroup 6 0x30ec1658f3e80eb2d9c019808506fa030c57540619a3e070c03a8b6701c6012c1dc807516ce038c68e839d052206cc0398be9010a13dc001837d05ee349c063815502ca057c61d8c7b0a1e3afc6918dc700c20f0c29740c7810a1f440634075836601cc5f4808509ee000c1be80c300b600cc0b4805d20b2190c324866b0dea1a3c0ef838516723f8c65e8c7b06ca3c3a039c2f71a4e036406e80db16ce347466d839d036601d202ec1691d564162001c003001301cc5f4400380122d9c00182f71a4e017469081af02aa2ffc0b38b0f18763ce469141af80ba34840df81af19b636cc68e800916ce0df417b8d2717463fdc32182670dc6346c2d783c71a4901760df81af19b636cc68e800916ce0df417b8d2704aa3fdc1338d1b0b5e01742518d2484ab06fc00181af19b636cc0048b6705ee349c582815517fe059c61d921901f6144428785091d322e2401a8d22837f0bdc2428d26835f00245b3803300060df417b8d2720b205a432286490c9a19443478703167232f40d78d2104aa11e423e81be84ab0df417b8d270186199404984b11876128c18e41af80122d9c019837d20b2193438186450ca20bdc693800309063c0423d86650641010e1888c3a8013000c1be82f71a4e030c06c80e117d2336c0048d210906010c0d281a1187632f418880ad1a4a14d4251853f178d010e06c8be905ee349c0048d2109060df40618f010cae1c0c25b400980122354691400981b22fa40708cdb00060bdc6938b0500863484025800908f211f469283cf07b6406401b8535197a06840d78255100a064461d80ef01ee321c63d851102da053212ac67d0e062eca004c2f71a4e12940708cdb01b22fa4001837d174e1bfc37e8e530dee19443328c3b0206002420b84f70a0231ec0b69218820703645f480e119b6199461d80c30126040c0d08535049b02b465e404381c2336c06c8be906fa0bdc6938483007e2e9c37f8e530dce25e41f2804318f613846518c3a806b347468480351d061ffa0dfd2051a49040e0618665012612a419040d581ba093202ec37d05ee349c0618f051741000e69480031a4601cc5f4805d19b60384064831b1a4903260708b6700660bdc69384a706fa3b740738d1d01c22d9c042806105ee349c253837d01862c1423c84830b5e16ac6908d1b079e406414680c90d4e395c3548e690cb619845d18035037631ec0aa8057197a040c17340c984ce0a3403082551f7a07746848c1d00ca03240dd81bf197a040c63d405d810a018417b8d2706fa035417b8d27094e0df413d8b6701c63474148828d1a3e346c02e86ff0dfa394c37b85af1a4a0f2423e88090c9611a42828cbd0a6a31ec1b18e1e84f70bdc69384a706fa030c06b86ff090a12c206bc03306fa39a482c407381ba0364126403596ce49e468440039a52000c01a8d2500e62fa406e80d680e734a400180351a4a01cc5b380e301af347414682fa80e70bdc69384a706fa017437f80659cd22e8201ac2f71a4e129c1be80710dfe1bf473486f7006a347406e80e701c62fa466d8b670066416201ac37d05ee349c148828d1a3e346c01a8be900ca34845d088d516cd01965e385350a6e30d465e40359a360df417b8d27160a036406d8b6719b634ac5d68bab006a05543ba8d09187609ec032407186fa0bdc69380c3096211f45f480dd01ae3472001c2f71a4e34a4253800b17d2036406d805d16ce336c17b8d2706fa030c0b4805b0dfe1bec7348017000601c202ec37d05ee349c06184b480170bdc6938d29094e0df40618085001631ec02e81bf0dea198c37d8721096211e423e8d251b9214d427f856080170bdc6938d29094e0df4061800b19b6038494e8b671a3a00cc74b807286372d9c01982f71a4e129c1be90d48017021417b8d271a52129c18d84f707161b8c00b800b074a349423e846a874b016c5b3807f1b210e2e1be82f71a4e030c32186fb0962120c23e8d211a4a364422b8b670066314a18dcd29036a021417b8d27094e0df4061838b0dea1c7437d8535096211e423e831a87170df402d8b6700fe1f6a1bec2f71a4e1134695432198760c761888d24863737246924315834a38d48f04311834248bc65e42fd8fde32f217dc5af1a350bde07280eb04990b1e66d8b670eea058c75f8c3a85832be430f42b5898e045c76c4265832a1b7a0f8c81d009e20820acc9c7009e246202cc5fb00b1028e4288881207a216202cc5f313ed00de2a384768047012401b834903e2008c11b91a306761a74868823b0466280c0ac80a300b22fc41174059825a0162051c493085a028a02cd00908c2016401583d50ddd07c601b833b0d3a008c8688349047601246fa85d302b207c423083fb05ee3e746cf85b283e33694214830f09e105661608462806f012401b89a0804700dc119804905fa008c11983490676088402481590b2215e411741598c52182c0ac898312d225fc4a9883514da0e1c09c82fb0c7e1d6c7ef41598c52182c0ac85a11076149c4cb41598c52182c41e85271331047e19c804e806f01244d18049046600dc7b480b103e201247b4859f133900de0248023046e08ec119815906720c2c188896f009220e402485eb0c121d2c37080372332047c4b080490c8e19da08fc5eb0c121d2c37091991ed2258c32388f10746075c137811e806f070c46381c5023e))) (q (q (ReplayFast.packedGroup 6 0x37406d8b671a3a336c5d7839d0d1e2de40aa82c68013000c1b08d1f0212065c1b28d1b000a34a40e082f71a4e129c06180091a3a039c0718cdb16ce016c06b92828013000c0038109032e0d9468d808906c2347c0ef80051a520704061800916ce038466d8035073a06940e78c3b02aa011c774400985ee349c0028d29094e0df4019929e800f002466d80e1000e2fa40028d29006e02dc005831b1a460324692403785ee349c1be80051a52129c0038be90012336c0708b6701ce347401b80030ac213dc01f8c7b0ff6347c1488074806f019438d400985ee349c0028d29094e000c06181b5006e347c0048c7b007e1584390869102be072a01fc00509fe34a201cc48322923c0201bc0051a520bdc6938035039a0e7468e80e30ffa2d9a01ac0051a520bdc693837d25621a42003c2f71a4e001469484a70006030c06c80dd01b62d9c68e8cdb00b6001c0048d1f07720e7414881cd0d121f540574009820a06d43fd831709ee052c2b081550e421a440e5400781b6336c06c80c318f61dd4372868d1cd200d2002c00306fa0bdc6938005006e336c03980071a4200fc5b380b9019a00e432186450cea194402b8cbd00123c041808be901ba159468e8535073a064468f80f700e10026021800880af001c690837d05ee00dc01f80b916ce033432186e30006349c08481990fde0172021c0071a420df417b8037007e02e45b380cd0c861b8c66d80031a4e06840218cbd1a4a04240cc8535178d00fe003803719b6000c06c8be9007e06840d28cbd187604247a38199008e43a4098403f800e348417b8d2701b22fa40018005006e336c0398f010c9e19d401f87fb06c215b463d8b21197900fe17b8d2701b22fa40038d211e02195434780e31a3a000c002803719b601cc2ed85d706fa030c5828d1f077200fc1ce807d11720724617831318f604e444e403f9a3a336c68f83b91165001e01f8b6701b22fa40718d1d0006001401b8cdb00e60df417b8d270186015c0d08043197a349401392530946032c1a683650002001c3e28d1a80af01ac01f8b6701b22fa40018005006e336c03982f71a4e47b4348870300ae018c1e683cf1a46349423e8ba680af0bdc693806b006e336c001800500e647b43458651007e2d9c06c8be901c6347406180910126015c23e83cf1a4901ce0d981b11a3e01c63fd8c7a80c703645f480030bae1774582803d0076342461d80ff00c501ae01b8cdb000a000c2ed85d7160a05540af8c2f18f500fe01b8cdb00d602e401f8c7b036200d4324864d0d1e1c0c76180711a4a010c06a8be880870694021407185ee349c2518070807f01ac01b8005000604140a6818500060014082815305860b34165901124b615442b64037800a000c2ed85d7160a03845b38073007e34846d98d1d1b422fa40708b670006175c2ee837d05ee349c5828ba30c861a8c05d847908fa34941e78037197a015c3a681a3187603fc02a802f171207cc6848fbd1a35015e001826304da099c6848d1b03d2015c6dd826081770df45d186450ca200cc00185d70bba030c5828ff70ffe024c1318267004e342468d8cbd03d2015c3698261034636ec1f982c5129e30ea01fcdb31a3a36845f480e116ce000c2eb85dd06fa0bdc69380c3160a120c01f8cbd01763c9c7fb81a304c609b461d8d0901fe014c5c486d3078615fc1f340bb81c202e65b380050006176c2eb8b0500e705546178bfe807f36845f482f71a4e120c6d98d1d01c22d9c001837d004e00fc7fb405d8a6a02e201fc0c717fd009e00185db0bae1774582826304ce01ca002c2f71a4e13dc0138d2100ba00fc5b391df0c861ba433586e31752348c2878c7b000a2cac68f8cbd01e230ec05685350a8e02e65e38d24807f01740138d2109ee000c1be80c301c60364070803f1a3a2fa466d8d230a1e31ec0d883151876011c05c86530cde1c345958533197a13847a38fe68173000c2eb82f71a4e2c147808f3d0342099c65e8d1b06ba3cfa02ec05d01c2336c01f8d230a1e057c63d403f804e348406c8be9007e0bdc693848309ee2ea437586f70ca2040a02ec4f7004e348417b8d2716ce01746918039071901762878bfe804f13dc17b8d27004e02ec05c84a50946348c692850f18f623545b38bff0006176c2eb85dd06fa030c5828b6700ba336c6d08db317d2347401987111d8e03dc1318267197a01ce4f38d1a80bb2d9c01a86430cd61cdc59580ef05f900d65b3837d1d21009e013800300ba2d9c01a816917fe059c66d831702d630ea02ec0030bae177402e88d50a3501760708cdb01b22fa40718d1d009613dc00185d70bba0df417b8d27160a0c5c082850f22d2348c03e816d1876069401d8f551a4a0f3c6f2806303e619ec1428884806b009c27b800306fa0bdc6938b67006a017463d8317020a143c7a08d2300aa3d2c387853309c20186024813080bb00d466d837d000a36f43248e90800b00d466d81b109ee000c1be80c3176a1cdc59582f3000a32f47e3839b00b900d627b800306fa36845f48ba30c8619ac01a8c7b16560d8465e403580060c5c082814b03a20e5a013c4f70006176c2eb85dd06fa0bdc6938b051a3e01cc5f4806119b603846d98b671a3a0a4403a81b9037a32f463d850f1a46031c5d186430dd22d1440483c31a4a00dc01384790069031e0aa81672342) (ReplayFast.packedGroup 6 0x84c4b640d7819a167c208899c81ab25bc4d180d5134226ac3a08d99070203544d089a3108603341bf8647128d035606a86290c1625ec4ca8527167e20e206acb3f01aa08a43648e4081ab25bc41c889303ae010c09683091861033606489a11f6e03244d08b3f1bf625544d1896f11263a92064c8ef019a032478f40cd8b6e2672064c8ef0192181c1fb83ff223d03262dc8986818f09e48cb40bb80c2078a057c0af01763da410980c9121502be05780b1143a17b430487430d720334021804912c2031c0fc86f305bd031e0248961019a010c06380d50d5a286c09e88aa81ab282c7b481ee819b01244b08dfb143e033406a8a1b01ae1d0c82680c71bf6287c2db890b03f20aa40f0869f03ea16bc76040d7a172287206ac0c71bf6287c058804912c23ac450e81f90bda223a066c04912c2031c0668a1b122a18c2066c10f018e095c11240cb83f20782064c0c70b723ecc50540c7818e01748ca8a1e818f01740218a05167e14b442740bd8ab23c2a05cd0bf1ed1017602e8a1f140a02e4427852721a2286205cc05d167e287a02ec0b9140a14c4292884f1432133c7b480bd1f1a13b408e805c817b02f405c8f69140a28742d180c90412031a064c555099e00ac08e81450192175c2128c7e8193066c08640c7936610147b481f91f2604944b090b1144102f605c8f6903f202c40a3884b09b23d0c4b082b905b61b043a58853143902e65028a1b136202e450f804f017a213c8ca85250ab2046450c40c5838e38ba05eca05017214c450f40b9943626c46fd80b88177286c11280b981723edc4fe804912c226cc51084dd072602ec48581fd075102ee510804912c218a48298a05115628742d090871aae0d2442740b9809e287a05bc379055a39cc85640af9bf6287a054cd0119f610cc5af40a388f202a2050c0491071026e00185d91129025e1c7804e800f35ec6508b871816001c6bc409597c22f7c2828bba812713fc6c6409189ce01c4536407d8be640aa03ac5770b2501ce44085f3014501c60388453087a35e2038ce77170d01ae0358c11087a2c7a035c43b08a62c72032cd1100ca0fbc26883ff07ea103a032c44500ca18b431486170c260124035807104be01cc31d8051202a09dc3c8856b19a641cc6f881951fce0d941e980bd2016462c75040738aae11cc25e849c80e30194239806b04be16ec71280c080d7155c2398717083e16cc13285d9018212f42a5809b03c901962398065097a1d72032c4bd088a155c74f80a080c70dc41cc40618aea04fc105821b1b8611d4017405d87e6226a02dc5ed0e52166a004d0630011015e0168021043d010e02d806100c6017402d8349008624bc02b860e80bb234c1cd805d0092263443481d7025a04444c840638c52016a02ecaa900c60174520406380b6010c090892e80bb016c02e8dfb13b90176024898d00b60ea40fc858512da2a8a02dc05b1546010c208892e80b72a9c0278059954e0164520805b14262aa41c1884280b7010c497864715520dfc421405980b20e3c5094059954a2a9c2f680b10c121d0c02d86cd0d72010c49782bd1cea07e4859825106a20dfc194404380b22774552805d154e013c55185750085017602e80619f6e290202ec05913ba01244c68aa90b6e2a8c3508f6880b337ec5548059142616dc55185b914fa2a9c0588263208634d4342917a80b337ec553805900b701244c6405981620af42db8aa3154a17b430487430d723e8416d4057824218044ee8049131a2aa452083a9212e07e43ab875b1cce1ae436686e10666284a021c049131a16440fc881f0b4629942dc8fb114f900fe1c3902a80732b2c4e38038807717b402c40399c46355a01bc9c719d100d60db8710804f03cc0d1820c802f14d46cf400ba26e170a004cdc90a29000600080c0800f10f428088191745001629a8568800704b4094810109d9000600185d70012336c0008be901b22d9c002815502c60b1c61d82c3009a22a2002c00117d203645b380051a52002466d82f71a4e0df49598e9080030014694800919b60bdc69384a706fa030c04281bf09621bf437d87010ca21a3c00381cd0126000401e8033002e34245b3823f1a3a0a6c04b4007801630ec0048cdb000e0684126400b85ee349c0028d290012336c253837d018600ec0d280391a42002c8a480928017001c17b8d2708f211f480c8d248013001469480031b42039c5f48d1d001230ec0058679006a098c13380271a3632f40dd81f304c2068c079818e806b002c3298da117d203845b38033000e0bdc69380c31e7a1ccc04a8d211a4a11e480c400b801230ec6d08be901c22d9c1be8e6902ce2e8a004c007000a34a40568cbd0376000c00481e91b422fa404280e116ce00cc0738d1d05ee349c0028d29094e0df45d080c50c8a0a4414686511a3e346c1af82610b5e098c3998d24801336845f4808501c22d9c01980e71a3a0bdc69380051a52129c1be8d09174203141368645051a194468d87330b5e3492003c535000e002465e800b17d206840d18cdb18760384073803500a6091201ac0030a6a001c0048cbd00162fa40d18c3b01fe00143f280608017001400185dd0a6a00243f28553197a001c06d8cdb033e30ec07f804d24ba11d46e7400985ee349c0028d29094e000c0848361032e347c1b282cb0382346c0048be901b2)) (q (ReplayFast.packedGroup 6 0x43a40568569014a145400484250f7e0f6409f40a58bae144c1b48a8a80e7008c1cb850b199a00dc012816b02de01cc87480ad0ad23a541b4844f0b0101ce011816b02de00dc8778afd07a60f3428e80370ad204fc22f4051999a00dc0118025099e01cc0b58f9d1f26063c77a849300a20e5c2b4802f03320f3428a85d706d2299c2c04073999a00dc0118073172a3e4a039cccd03ae01cc01e80a50b0229c48ce804f10bd02966b580df098101ce0eb8ccd23ee3bd42498051005e0f340a58b2d00df3c6c42e403d8322013c65f4039804a008482d8402806f00942f280371ee6185439a8037a1a200f4011816b00720fec1f583f9006e075c65f806f1b760b22037c9190ea100de78b90d100e601bc01c803d004605ac1fd83eb03ae064405284eb185a00dc0c881d7004a36ec0b583a718ce056c40a40a5807a008c0b5804900e600e401283fb1f1a04a407f8127006f0e4c01b406f80e600e40248025007a008c0b583fb07d615547ce867303ae04a40c881bd01fe01bc896803680e7008c027403980923e4c01e807300a604a407d830f0106008c79786150c1605ac1548dcb2046030c76780a50d3a09d40b581d71b46147408483930072013c65f891919d1030e79786151ee9020e25f90ac80e70aa40128f2f1e2e3e4c30a8023007a0a0c145869d199a141c1228073077a0c641cc40738c1605aa01ec2a900e63e4c78b90e9006a009434984032266108479785af050e247c767803c806b00b401a407387d6133c4c78f1700e6155401a802f028a18542b48da71ee900d62be803480e70fac267898f1e2e0094687825b040a08aa01ac25b0139008e03980230c0600d4165812304fd01ce0248023059e00d40948035009a01ca01ac035010601447c9409d88ee16ca041c03500e7009420d403580460b34167802f059620a42b4922100460b34167802f0092133c43183cd07f9008e0118f430af615f40128f93006a05240178051083500d601184cf1f263d0c30185e50c7a00741fd8c868047180c0248f430afa15ec01182a9004a133c2f28c7d00e5008e011803480e70c3c5c48e31025100d626790e9029215a4803401d803a05243018c7f08aa00d415488c4806b29cc00e85e51d66173c0a486030052136c01184c30a320b3c01a8fbb017e15a201ac6130c060cb47ca82371749007601180350292136c0118a73003a180c63f8455013a020c28c8eb300e61b4c8e786ed03ae0d640604073803a00a40158a070ade15748e78dfb0292075c46c84c309b6180c7048249227608840ca80c31596064403940c38162016c821884c813b115c63f40838106008c00a84c30c06136c0a4851918fe115422b84190336151c06180c1028202742c685e3231102760148eb31ff202743ae40c382920b3c19a8f948107008c01acf9d080d008e0b081490c0631fc22b802909b61464215808301fa0b3c0118049025a17941fa84eb07f23fe48e181b9006a3e0c1ca40358c06052416791c301de13dc19a91891d7203042d880c3075e2d4c657803518cd06e601181610106180c0a48c7f009204b41fc80291ff2115485680830c060b3c0a484db004614642ae8dfb238606441bf80b10ea6478a011c049004605840a4860318fe115c041812d07ea07840dc8dfb032106e619a8149059e3e540a0cd8b12ed008e0b081490c0631fc22b8455010603f40878049025a0fd41fc8023066a4842011c0231c1225da011c5e52312180c0a4801d005231fc21582cf00560cb47ca84311bf607840eb8023134e294c568887d16322cd45e18a2304de49244a2402383c220541708b3502362f0c1488023053a07f40ff829f1d8e1abc5a18b330cde05020c8c37710f105860418049025a13ac191411b82c206e2041c7f3059e44ac539814900520074041860318fe115c22a802b18fa046c7fc925f046607b43e9860d0321020e19c81490c0631fc46a8eb70182039c127403d81b2117200fc247049e007c11d922b1c4d007e117837906e2367430b81cb047208ec02482351f6e0e6c00f81dd12be020c31d86170392004c1358c37188a30fc626803d17621abc34a82030b0e170c22d8c4a839318740f881c909e9072e0248201045d072632f8ef2838327943ee8aba837f13d40238002837b151470e90a709dd06e65a0816918dd06860dc81a083771034028828a83730c3c21241a1834204b20dbca67179e113a0c7c18f23ed06ce87a8a70835f1b2c05741a38092035a0d0c4cf0ef503a641680e91225067e3148f74832f39d40574191830218d489d418f805238bc468416b80920d2a0b1c5c502a702c4304414d9ba602e2001c00309e902a615180a88247048c08e88291b8e188a098c57d07e1046619c8582821b020417141098c3a0dea082c9ff158d023616580610b4d01a64e58a7100d215d46fd82cb011a3d0c5368105016217bc3048f690e8607e410c82090d72360c16f810f1f2e3da41098930820b15d44668a61202e3cb2046c08d0aea0b2c2f191171c5214a2046ca73222d01a66fd8f6903f229d40588069011a1d0a07bd0e501ed040e0588e7c8203125414540f78aea04fc60e82891b8503c6295804281af035c4d080d5019a10444ce804f01c70cd43f640d781aa048406640d5933e035406680d71342038c4ce85a1055225ec8d1923681c7035c4d080cd01c3) (ReplayFast.packedGroup 6 0x78401c405188f21ae43408051009202348638122811b1c54366801501121eac3cc80dd1b2601843cd405188f2014402486cd002a021c04487ab011a02e63cd8f990f590146025808708f21b3434080851d0e3dac3be808d0edd012e23c86cd0d721fd47b481f90b721e2c02487a1218e3a1c3da808d0f8d00f62db878a802b00f400a8039009e201a00ac04b00720054081803d1025012e01c801500a100f602587d50072385c2088f69017202c478f8d9f1b4a3b2c4058b77007902e63ea841104d2042204ec0490f31014685c880a809700e400a804b020601243d687d5010e02241c787cf1d0e41ec36781f91ba63da43bf91d3013a1fdc0fe85630f2d012e3ea80b900a2012a084c015172e00e2025ce1708223da478f8b771db63b2c405804b007902e601c804f00a2005453887bd0be202e42d1880a80a31f548a88050813b00e400a81031025014600a87d50072027405881030212204c0288f68821316dc19a87ed0f2d02763ea8039009e027440340b98c1200e204ec2b71ed2430c2088e1704123c7c2ba809d1722463c5bb804a80a3021c04580850bc60adc8618c1318062f4c0088541076100563ea87430172042402486cd00a217942b18555002a413c09340158d9a00e400a804e80a31b343408137028201443e38e870f41014601c804f0d9a1a04043808901be1e6c3b580510b6e0d5419b88110f01037e3668681010e021474380de8283025c01c4137810e02143d587f5021b3dac3be41098e86012408681f90d7204dc1c78109015d04de01c8125809e1ef486387aa821b1c543668039024a03fc093804f0c5a0432093ceb50f5503fe38a86cd010e022c06e81271d0e03fa086c039021a1b341bc80158b6e0052093c7150d9a1f1c74380dc824b00e404b83710c5a00e4043808b10023d843fa810d8d0e078205cc049021a1d0c1c784110c5a0dc438a86b90d020274032868701ba02e4091409d8aea178c316900f010e02140448cad024a0f74093809d0a822f22093c5af024b32b47b4857510162ddc78f803d1c2e485476d4123810e02143b68f6b0f69043608680ae822b3da4089c7850e2a1ae4043808b03f20b6c2dc85c90f8614ec8cb84730f95043602481098e861b3474380d681ff3d843e540dd810e022c06e40ef8f8602f43e340df9ed61dba06ec7a11ec21e9a00ac57f0072021c04480970f0a3a1c3c0834f065e232c00a81e71e7e330201cc0dd0072037c3af80490f3a1de440780ef0d06374c7fd8dfb0f6103be06e803901be1d7c024879d010a1de40888087035503ae024878081bf2cfc40740dd901e2cfc3b2804901ae1de40e2880f010e021408881a70d06374c7fd8dfb0f75036602487a0818701243d640ad8b6a1ef2052c04901a901ce3c185b90f6501be08a804280db0304179808701122e7c6608da101b20374186830b00d9017640985b50fd5014604380851ed606ac08988388097202c042808900a2012c2d78be680a3202c01e8085011216bc5fa404b8b2e16bc29c403d811602146078bee80733edc4074033872e219200fc2b30c5a055400f85c306e23ab4713401f82aa184400f80330e762f2c01ac3230ccd00ce159862d03aa1b7200fc1550c220acc31687ed0b863a341e0865f0c763c7c00f81bf1fb204b40f88c45187e004c1338e6a804f06bc06b401b80aa43bc09b84732459002601180270036002401b80391bfe05dc0eb81791e36012a004c037004e006c00480231bfe075c0bc90e9137a013c5388051161a2a3200dc027021e00dc011801b02d605ec0b78125006643a44de804f006a29c46e48b74806b00dc011804f0c7a29c409f805d01ae2b2418390928067006c011802702d605ec01b80250bca13ac01c861f009616ec533401b803600dc01390ef07a643c401c84eb004600942f280a5137a013c30f813f0b760e4c48c8f5c803700cc0138037004600f405289bd099e13b430a90e9024a047401185e503c200d4086801b18fa060c3d185130f7d01466e487a302da15a428e4033804e00dc011803300a2012e53885b50095014601b90f119d6014426080e516a6112c67a405180a233c2019c00917b6009c01b802319de00cc678847d00960146028843519d901466788039088233aa01cc3cd21dd00ce677800917b6009c01b8023004a00cc67684c101d60e5c072828b19d22d4c0298a4519d611fc472804f08922982019ccef00122f6c0138037004600941318039006601445a94039872e33a401c805181ca130201cc4130bca2d4c01c84eb19d6110c23f804b94e2013c53040398b82339467a8291087e3b1a013c0371f260be402880371f2647dc267802300123e7417c814b03323bd4013817500960f3420586ed0071012e01285150bae44b41c9858102b201c2013cf931f3a406401b91f7099e008c00482f90296066477a8025004e37fc6da929d007219a41e685151e36175c8968580804f00dc7c991f71f3a06640118025099e13dc4da8185009619a41e685150bae44b41cc86ab198e35546a88c4917f212ac01340519db61472004cccd006e008c02885070a1601cc0048ebf00de00f46b580a594e2013c53a406fa1de0aac1e6806e80130144039850b199a00dc011800921de2bf41e983cd1e3604fc2c040098046014409280730a0e33340c183970a1600dc01284cf0bca)))) (q (q (q (ReplayFast.packedGroup 6 0x206c038405d80c218a46d68f9f0482434459f8dfb0b86217402e806d9b2e054446c405d80c218a42e18dd70ba6163c6d280e11d963e7c6d682411f6e434459f8dfb0092181c2bf906705de03f409687e519660172030c629174900f60b4803c801f0e4c007405f832e035a02ec1d714da217445d8b5d1a0e16a404a400b8b2208fc274800a80b7250c2dc8a9280a302c40a985ed1cfa2b3200ccd97215900360068018809b003407c404b801a017a01ec167186100e644c80e8806721cc0e28a48802b0bd4579401185ca04b42758053025203f4187801107f2199a008c3f907fe17943f9816b0762084c5ce800f8022465a006c039001a1d0c00781530bda202a007c7bb001a1d5c00a9097007200343a185f10c12202c85c85a310260054007839b1ed23c7c07b87970aea16e43ef8fb10fd5003e01987cf0186022400a803d1b261b3c6e980390c8200343a185f10d8a4794055800f016a012c85c90c91de1012e0448015007a364c367814d102500f602487990112021c83d81f91ed2044a019c0af010e022400a80390bd6460a006c049009607e40198e67001a012c0fc86cd00723da40278126801b012c0fc803d0066003436680390206054c2f7804d1d0e1f3a026c7a100461e92025c00d0072012c026805100661ae402d805d00c21e643d980bd0159018635c805100b6017402680330072431c02787ab0aea02ec8dc85be80bb1e8486387b4809b013402d80330d7200541cd80390512049202dc00d0d7200e408181531b2a1eb2026c00d0072012e02586cd0d720054043804c8097012c0a94051807a00cc3408087010a014402d805d00c201b42da810d0f5501b6043808501d5017602d86cd00ba049c2da879f1d0e1f0a02ec03d042600ca02dc0b90065014604580870e2a3d84270800d0d7200e406e8803218e040c3db403d89c200cc04680b91cce03fa019c033009200f402d85b900a100f60fc8f69006600f42da813680b7003435c80390f02431c16d81630f05013602686f11d0e0272026c79b218e1eba025c6cd0d72021c04485c506ae0b6c3cd4033801a012401c87930b6e201c7b481f90d7200cc40585ed218e054c46680728067032401c400d801a00541cd80a4801b1b3416b8e87001a00cc3c285b7022a049a019c033001a0b5c02586cd00b607e4026819d024d0136025800d00661b347438039009e008c3e4804d07ea14943e0404d8d9a3a1c2ac87150d72021c04586b51bf2013202dc4790d9a3a1c01c82d709c21c5435c8725010e022c16f82db218e043c2e385c90f5e03bc05881270b160f8435a804d8a761f2a019c00d0d9a3a1c16b87c30b721e142da8411024d003602587150d72021c0458033001a013402e81f905be0b6c08785c917a2016c2dc853b0fc5016e043808b00b50176006808c809b0034019804b00ba3da402685b70b6a1e2202ec3e100720b5c35c81f903d6431c02e804d07f201cc87e806d0f0e14943c6406d8b721f9a02ec0390d720b6c2e390c70e4a16dc2c580b10f0501363ca85b90fd10036019803905ae012c35c8085011200340fc90c7009a10041ff83f506b6079c0898afd01622fd2026c04b0d7200340fc82df021e18e416d85c90ab200cc2798bd109aa226c02e400d8096156401986b9001a10042ca8df9009a11cc02ec715010e022c02e404d8ab21ae42008df90e2a021c0458f35009a2f4402ec0df0b6e016e29d878e801b012c26586b900960174019809f001a156402d825f17f9003602e805b04be00bc15d800d0166021c045810f01fa03ec16f806d1cde18ec70d85af196a2a7c5a48cc502ba04ea036c25f005e03f42d7854280b70aec2e38109024601b45cf80fd005e3da402d81128247021c0458089198616cc07e8c8080db123c2ca811300b600bc07e806d06dd044e091803882130aec2e385590072411c0848113091e215402d8123809e1ef2089c08b0112343416c8c40821302140448be305b2004a02dc0390162074c110805b1015027e02587411b321ae416e810f208e027c6c18131002a00e402787bd212e204a04fc04b0d720b740878efe80bb177415c82dd021e18e41c48dba80670054025874b0dc21ae412e805d0e8a027c2228559002a00e412e839b011602240fc82df05b6043c15c8f831ece0dfc1d0839f05321c14506908909e6123c69c8c8300660ce40ab88430ecd017635c804b007202f43a08d9903c207e416d82b91ece0dfc702805c81bf021c045853b100102f60f181f905be0b6c08782b9017a036605d85a680971b3401c804b00a204243f080d90f8e111406f87f50aea3ec407887d881b33a1c06c40df8212012c028874b0dc21fc406c87150d72021c04580df03f2427416d41098096014438a8681010e022c0428f61022602e4024810901b9044e0438681010a012407540df8072005416b80ff116a013a05cc4450092037c3668015010e022405c41099ed61dda028c03d1ed2010c043808500921a0402880eb8f3e3dac3b840518116021c38a8f610d0202140288f6b01ad0146366876b0eee3a1c0328112807b014401e80510b6e03ac0438681010a0422028c7150d9a0054043808b01121fd43f48f61100201944098f990f99012e2da804b00a2048a09bc5b90f29048e0438681010a16e4024878102133dac3b4405188f202340fc8050811b) (ReplayFast.packedGroup 6 0x1840198ac300e201b48438b6321a245e2043cb3f00d901c60308a4880db01845248ac300922b0406b88dd00e201b47b481f9010e01441d489e8810f012406b88dd158201c4036874306821ae405780bd127616e44668a8880db021c00688dd0092035c55e806d0b6e1694028893b0e861d2c1a087250dc202bc12e82cb007e0dd41b690d910622afc08581f90ae206a43fc408791ba012406b8f7b15862af403685b700a224ec1a080af04ba0b2c01f837506da43641fa810b0ff101c6021852b001a2afc0388abd027a352a038c5751f622a242dc9017127501860308071127616dc1348abc80e301840388ac100a21d046cc8ac306520dfc70240859abe2dec2198d6480e337ec030cfb715820184036c04f1579018603680611f6e104424d406d834601840f081f9082201b447f881f1ef600342d18abe80db004c20881e10ab6413c06340619f6615d42089105010d00fe19f80b10c8e0dfc6cd8172805315f4014825f00da02fc0cc401585e6013c525801505e6013c5644015870e366c1798607007e0a64052806104420ea40fc80150db60032030c2bb070e083a01fc5f1007d01561fa84cb22ba020480440159ed2013c818401380aa00541208013011217842f285e700e22082009c5e50bce01c40968e090c36018414580710bc217940098e6a80c31784044807110f2178c2f28085011a01840478aed0b0e0412047c5e50bce04b2030c05500c2005430c861b0c2617942f382c1011e328c581815f15fd023602a8061002a17942f38af5011e328c580815f15f5021602a8e090c2618ca038c07100c3005402a86190c36184c006808502f60274160843b088e2bdc0308af4802738245768af104da004a042c089002a015470486130bc217942f38241203e2084042823b01a2382430d828b0c32178c30985e105822bb45788af50026161c13689448113015440680910112003429282f48113005402a86190c36184c044800d011a05ec29582c10bc61794571408d80aa382480f824101460214578801315da08ec577828f090d022604492430119022600a808501120152046c015010a186430d8613058102260ba900c810b01542f285e702f604b2034c0f10019005603480550102015470485cd0bc217942f385d1060613dc00a812f01f6146c22c88c480e3020402a406996160034034843b161101a60068061010901560488e09118a17342f285e1222e1744038800d00d210f4044851b08a60152044c09d0bca17845e591170a1e2bdc0b78b0880d301a456b809f013a2b540b78adc80d3003409a806901122b7a034c5e30b9a17842f285d1222e027428d806915a901c62e685e10bca174404880710a2a445a038c091001a0254038809100c338242f1861b0bca0f3479290db00c2023404e8aec812312fc048409d8bc2179488b84f705e902562e685d115ca025456b851909fe02742f185e10bca01cc56e811f1569025604a809f9c122b6c30d85e10bca179c04e84f705ea2b5407d91391f922b4c1458ad904da39aa04ec5e10bca0c0a04acadd15ca02442f085e502de2b5417a804309ee13ec272911715c2115456f40919c122312047c1790d2d023600685e501e229a202ac6190c36184c0068071179e023427b805505ea0b02046c5e30bca11547644089888e2b9a038c45300e102162238b0680e73944563407188922c42034c0551d910036034800d139a0224517807114e201244bf85b71242003453d85b514be1a84042400d801a01a66fd8068801b00344e78089146601cc0348049130602341ba88c9141204cc6ac8b3f10b9023600685fb00e229c42b88049130601a42f086291f4e16d45318ddd0ab2232456182b514d502267db8068801b00340fc8069009237ec04480d70752272a044c07300d20034154819f03f218a42f080891eda022e38284951c9902260348073024237ec4dd804912d219648a08fde801b01a402e8a7100e600340908085145500360d1806900ba29c40398dfb0b6a02143eb800d139102160348dfb055218a4042861d01120a1434e85af048e127c1a480d0811337ec154819f0c5209f424585b30ba615f46f4822f1ca90216154819f02023e9a039c06900ba318a006c387057617cc2b88fdf07521d5c3ac875b03fe07ec2c286b90e721b1c39186e10b32378c07a919b07420f2c0ab850303620032038c05d00d301a453a807100d23534039808514e216d448e8a7500a21d2c3a180491186035c5168a5b027a03b402180af00460b2c1ba806514da089c537408580d229d46a68925119229c402887430092260c09e8a6b00460bc2039c07306f229d40348a710c5a01443a180490b6a035c4618a5b027a1a1c021407398c601a62bf804900e60bcc03480d680e701cc208891c80e701244e5857500e6164404281f9223e0ea453b408594ea01cc1318084810f15d42c785910bc6082470b8491209e1b62042c5750b22460451382091c2e0d0c08386d880e715d488285b914b501c60278a7080db0b4451f406b809216b2030d0db0375017638f805d0c523e7c11e8dac80bb18a42e18dd70ba6163c6d280e11d9636b47cf82411f6e434459f8dfb0092018402e806d20ce04b446683970122206c293806b13a624d404788da80db01743148dd70ba6170c2c78da51f3e36b41208fb721a22cfc6fd806d072e)) (q (ReplayFast.packedGroup 6 0x12e025838f0e76003a025c069006600d4268805b00a21d0c36683350092007c025846f0d6a41cc7bf8401030e3c3c2b58df3083a02bc1bf87611071012e039804900b6012c01a81e100ae221c86f8f9d0bf201fa034c05b066a012c036863b00e6138c29a80350002000c0068069083a39142b3842711463b2c042406d809600040368073127d01b602d83350162012c01a82b300e601b400181e11a76079c1e08ea680e71d8c02d406d80b60cd41598535006a0004034827f1c8a159c6a18271180101a600090a880b700d40078f7b009600d4027833e809700d402580010822016c007803722b9016e0258035001e013c152834303c2081410883e907320efa025c04b03f20de401a8bf303c1012e02887430d72012402f40358096104401a404b80023a4c01a841100b6010c01a81a3000201a40368051009622f4421807700e5012e02887430d7200d40d181170a560b7c025800c80db0054036407386fe191c4564069802a00044f985210a562ae4046800c80b70d0c3f68035808600d40d1807305e63da40fc852b001a3ecc02d83a900d23a3c48985b9147101a63038bc10529016e295800d00e63ecc02d403580e600d4058860713aa24047d98e0c806b01cc01a895d00d100d6039808711f616e401a89d0810f01cc7b481f90346021c08b82df1c0e27c2043c8830b7200d444f407380e6010a040c001121901de3a186b9010d01ce04e852b001a012403981e1110e314404040738a56003404e80010c0e01cc03b81ed012e27aa040c0810002181c0398077239e06144f58343002902760008e92812f454400a406d800227aa02ccf630019013e001800e80731d3c01940359f66003a000c5b5006a016451c8097006a00e400080591472158c02480af0066013c02887430e2a00e40008023006a01b44c589850b12224202cc059006a2a4a036c035009e0784709805080b30bac02c81a31cfa0af40368fea80b302bc1758001009e191c1bf8d9a8073013c024803903f202c402887430086035c43584e5209900e60f08035809e00e40008035001a03140784039800200d40278039004621b201ac001054200d2025c1f9055229e201ac03500021854829403589720004926804f016201443a18035097212841f0886b03f242640004039806a013c3038039204a016201cc035009e01443a18001209a07e473380510e861ae4365812a806b0294027800106f20cd4024862d003e028415880c08003012406680390b6e181c000803522a23bda01ac04f00a21d0c35c8035019639d201ac039009e16dc1c782fe800300e402780510e860e3c35c800103c20a044db40018002156401c9151009e01243038034800300e4027838f00a200042db85eb0e82366420e856b18c2027c31040018b6e012401c804f066a007c159838f00a21d2439687430d9a1ae43a080b111ea244441986cb1cea07e44a5888d03c23ff42f6857123a600040068a9512660884911859d082a24e2000c04105e600041038f651e06061c079837f00960c942b99073167a133401940658a9600ca030c7e5006500e62db8889122600e4057804f00a21d2c37087430d9a1ae402480cd17ee250a01cc0650afe00e42da804f00a21d2c37087430d0216dc4898889105a0e841d18291009203340888061209901962db809d00ca15fc01f804e80cb013c20e8339016201942b38d6d013f00cc8aa8942813b010c024804f09c2028a046c1ed00ef01dc04680c101b6039c382408d813e181c0468049013a01443a186b9028e180c1ca833908ce0c9c15c80ab03f2314416d91cf223d02ae04f8077004a078415381d8813f074406040778092027c03b40a38b6e01443a187070d72181c06b8059114e222204fc4790386023404e80f1001a01443a186b90d02055419c91cf0102043c737809f127e035c46f82df04e606b204fc0b10b6e0ba203bc09d011a051c30181e10672221c02b8c51043a01dc0c0409d811a051c3018023099e44ec62f8e11083a078200dc01b000608c2046c09d011a3a3c00d408d809e023204ec04f0736022204dcd1504da3032009c013052d025600983048123004c8f9405580263db2014ce47015d000e36480490122000c78b8029009e0152048ce4907ea1564276809b04ad00a6724887900063c5c0148fab006602bc4f78ab51e8a2b3a014cfab1e2e159c0018091091a440404a825702e209641fa8f17005212e410a84d6812b05ac0c881d719e50246001804f22023dec044407f9e7e16f203cccd7195614dc66a4003897201e41fa8559009201fc00140799e2e0fd42ac849908e210a403c407f8ab20fd419c8e2f09da01fc1168f1115d101fe1fa807f09761192047c5570065003e034801b0822006c04885751ed2441400780130036181c7b48f1f0aea3b6c87591052372226c8da8d831b76177c302808f18fa0514398409180362334031808f94520032031c3431c2e392c72180632295006e027801a811b00544e1401b8036022600a89ea8037022403484d1011a132c874801b1f39022600680f1011a1564044808f1f1a043c019804f220202bc56488df1cc20624723408f809e06ca046c33f009e21248544089867a035a043ce75057a01b2038c3e3001901b63a586e10e861b348cc8e811d1645f2030c487035900ce02480d700da37ec46e89e9010e) (ReplayFast.packedGroup 6 0x35c15e834d06a61b3c6e98000803b004405a85b7003a01ca00ac011016a16dc0398015003b007c0514015802a021c0218077002202d40d180ab057a13142e591d2802b007400880b5097202ac2b8803b004600dc02780510092414c06b8615004a0ad400a4037802202d4011801d0106007c04b80ab007615c425c804920a6035c30a803f1fbe1d5c39c8025098e010a012c09f0661007600880b50b6e007403940238022002200ec02509720c7c7739053038e371c30a802f012a16ac00e8498802310440088fb3222d006e73a801b05bd00060008026803f02ec06086ed0e0a09741b382d306ea0dac43280992406026c6dd4011803e01b40d180050002068c02b80050086378c03986b71b3217dc2dc807f0022378c35f8709235a16dc1f08f1f0169007e03985b707a202d2008c0390aba1882002c00521a20292004c0cf0169001600290d10011002e2da807a800b00447c980111f1a185401b90452372024c01190d1003e00142c6800b007a05f40c08e4b076a170a01ec037002246e47c6809300464344822801f000a05148dc889a800b164421280052121007e01e801f1ed100f60b58074803f18542c6800b0166024c8dc8e17011e392c5918005007a092c8d080ca802300dc8688023099e014c7b480b9016613b4008801f00eb075c0568cf5011e032403a40b980a63cbc1f9811d11363da203ac16b03ae02b46784053806e008c27580530b2601d42e9857918fa383c0d04053817203ec27580531bde163a05cc037109613ac2c740379ef643440018037014100d65288ded1381008e01191b5004600d48dc8c5c806b29cc011cdf70172008c039401b8036045c01a40cf8b6e01ca066cc5518ae14dc61240cb97362e2c5a5400d801a33f468280cb16b5003606680cf001a2d7a066cb59019a3402004c0a100320022032c09300c902c605880d7007e18dc2648086811f036c047800307f202da047c0db011e0ffc03f841101bb16e403940db81b618a46e280dd1f6e037c07080e30c52039c5268049167e035c42b862b057615c41798ffb0b6e1adc48986c31e0e376c049805509b9039e25c8049167e035c7ac82bb070e26bc6ed80930d8a0bb427740e381be037425c8d8681c3037c06e84b90c52182c06d80e10b6a2a1a070c6290c163edc5238049167e035c437908711b5037e7db80db00ba012459f887501ae038456440dd8c52182c02e80db05e6012459f865f01ba037c43a80c515610386525908711bd037e0078acd149a035c43b908711c1036e6fd80da81bb0d1474640db81b601744f5800f0972064a06dcdfb13d9036608780d580b6024c277408f8156003c05a40898112015a019c08f013e00ca006c43700190346219800c819f10e400640cd88a20032065c43f00190326226800c818f14b400640c58a4e003205fc415001900ce2a78032813f11cc019409b88ea00ca049c5550065007e024801e808b18a402282431b59011659f865f09ee37ec024862900ba37d46d68fb709e243a42ea824104762ca48ec804720ce04a40ed8045005603f423b81d709ee159c04980bf155a18bc2808c6c812713dc2b380331082024c04f809b018a345c68c8537197103160eb826d0b0e32fc5ef409f83ae159c074809f19fd030e2808ca0817f02fc2cb84fb0a0232a2049cca70ad6024a05fc4fb206d02062da8080815302a400640bd836e003201fc2bd057600fa02cd00900b100a601480d680cf17f403340bb84ba0dd405d80c1055e3efa05dc0bb0596036405b40bb81060e5a05bc0b50b6a01fa041c08310922f2c00cc0e3003101a62da80688033006405b825d073102de04183790c5a1a1c05b40198032308a05cc5b7016900060008c16816b000456340b3800221e2058c001038102b600081908157000456540a58002085a051c001143d02860008496813b000439740978002271a046c001117d02260009102810f000455a408580022a12040c001147901fe0008a9080f7000446740778002238a039c001128101b600089ee80d3000454d405780022b3a028c00113ed013e0008aae80970004507403f800226e201ac0011429006e00088ae802b0004474400f8b420032000c035001e07840ce8015006a003c0f0804f000600047178119036500560008035001e078400190a8801f01b402580350002003c00a801b00a21d0c35c804b03f201cc007803f006a000c0078001209606ca01fc05100da00fc02b400f806a01dc129800f00a21d0c35c81f9006a181c1fc858d00fe0b6c15c80691e86199a034c03507f2003c2c681f900a21d0c35c807f05b60ae405883391e862f3c03680692196300c03b8fd702aa0afc16f800d23720bcc02584e11136050c64c808119ea37fc060807b1e3502060d283470e7901fe02580a480ef003c02887430d72012c0fc80738092043c16f80d4801f00d47bd800e80db01cc025803500da181c0f0821300120814000807f00ee382c722856701120ce46b6407f809601b40f08213002a21fa03bc0730096075c000806d03c2084c65f82a9085600541318cf519ce08cc1208cdf16be0a3c75780cf065501ce01a804b000201b40f082130c0e00240d9406d806a01a40278003004600040d9406b9996360429b8d7a80d3233401a405b89a200ca02bc0010096015c040846d00ee0eea02bc00100d5))) (q (q (ReplayFast.packedGroup 6 0x1c007800d011e341c08d8012802f001400184270062001400882930006008c003800f001a005c0478d071a0614dc65b400f800a00441498009000601bc032805d00d202fc0078d8c800f002400180110046001400d80a900ca003c02e40038072001400384ed07d6000c214846280070094019800300a2175c027805906e600c40198003000e0154028804f007213bc7bd820103ee38241178248804b001c01c8e1d09da0fac27780fd005e00cc0288011002e174c001825f0b6500460028025002247a401384bf08c5009e0128011012600e4013803b09da122400490f0804f001405e4025800a15aa00cc0330031006e14980a900de01a46c68d8901a22e6a001c01f0005002e003803308b6002a00cd2850b85000e0318009000a000c5598049008a02bc4f08ab701ae2ac48a2807d1fbe40f460c875b01da0132005c05b09d9000e01f8033000a000c005800700323c4c01a4019800e00cc02885d509da115404780188017000c01f8033000a001c02885d509da13bc015808f001500660618d78801735e478980c28007008c0d180af007e138416b905d0016006401480610312062c0c680030abe006c67b8d7d0eae1ae402f80270082059469986d4800700947bd800302e5018666487610abe13f427f86cf1baa27c2014c0070066061c014810f006b016c277401980c203540c3810f0051002e2ae82d7000a0a4c00580350031002e0028293015e41742ae82d7007e002c2fa8625006b1d5c35c80d9004d002e002802513e23dec0188ac9006a2b34005887b0ae204e403384f91935008e0118007007713bc01cc5d500a500b6589802c806f05ec0164023805a05e401b4015805a008c2db8901005a008c01d8015055201cc038802d0072008c02480af01ae22846ac884480e700b400a82a900464954038c03300aa022c5a3404d8ae201c40fd81ff01a606d415d85f7212e1d5c3ac86b90e721b1c6f1919b02ae013434686e480e315c41c382bb0bee450c77c817f17da3a6c5b181fb03fa07fc3ab82230362034c35c8de31cf2013490f406f808a1cac437406d806620ac829886080d7001c27740698abe009201ac007000a10a477084d309d9006600c803480cb006431740638032137202ec019197d0006305800080b737140004059803244b202bd1a30001014e6fa800080a3375c000404f8c020002025c5ff0001011e00c8a4c808b0064523403f80320e4a01ec01910ad00ee00c89c080730d2400040378032075a019c629000100b67368000804b000402e8ac9004a003c5664025805a00140128031967e0002016c001005a0174564804300e218a42db8943033e0154018887b069238cc6b04031818e010a016c01900020174564804300e201246fd84dd0726355c6b983490d3621ec00e8c4e8057001c0028bcf07ad009643d80c5156d008e19d800080434344000401f9bf6000200ec06f01ad00667db8000802745dc43d400b800e053c89a84ee800f000430a8dad000a001c2e1800b048602f2005c0010c2a001c2e18dad04860062003c0010c2a375c2ac8013014e01747db801d03ae001404982930c02175c30e8049003e002c275865f011e005c00383a711b220ba005c0010092004c00e86151b5a024c2ac80051f6e13c4431800b00b22c8c0238045025203f44378001148e01740eb872b052601e4558893503fa035a00fc001000a47fc43187468027000430a8dd70baa004c6d6400780023edc003401d8002185472e4019800a2802009c01300023edc1a481d7067613ac0498615000a375c2e98293002a47fc32f8493002e023c09f80078726001c8f580cd019601ac0b38030802b067c00040138002001427681db0092004c1a488630016016466683c48027000430a8dac8017090402c400980ba0002003c11b0062001a000c00108220022000c0090002233406e807e80130024024801d016a035c00a8009003a02d40348013003a02d400c800a8013007c0044013816a004c040801d8012007c010801d00ae0e0c05740218002001400180130e7d007600f8001000a007403b8057010e2294057401d803a000200dc5f50c4a15742af80608033000400280ed07061d6c2da80850bea229431280930aba308403040158b6a012a009c00100263dec00180148027006c0008019000a233405a8013084602ac00e80890526008417983351aca02fc2db809c8043012406b80010036440400e8023015602fc0028293011223340248013084600841a18d64804700040028086803b001400e4021807e02d42b88001000a02cc03b811105ba1adc058801d8ad6027c008401b80020014333801b0ec6018a00dc001002b0064050401380260d0c00084d3005a005445b82b30d61005600a857b0002134c0028d5d0002005400d838f0032246a00dc00107e6132c00a857b00920014302801b0121004e00a857b004200ac01680490002001444584cb0c0a004c16a813f10c60fcc050401b827e028200ac08308e20f74050401180b60192000c01101ba000403f4011800200447b480b68023000410980b6800300548bf8011000202aa008c01d002a008c0418383230100062f9804901ae008c041801d069a004405a85b70002009431287570eb61ae436686e100361b2c781808d073e46640fd8eea804b061c2ae8033031201da000c01d0092) (ReplayFast.packedGroup 3 0x40028045001e2a6455b4005800e15c406b800d0062001429184c50026004401e4013806221ea008d14d22c1003e0198001006221c402283a903fa16d40364007801a00cc004803101ae000443a8003000e2a645558523157100360068003003e00244ef8031108e00cc000852313c500360018043001e0aa40018053009600c428f80570019003e029804b0b6e007c01888250a4623f2006c5b5003e00544ed400b8722378a003c0030086148c02240058086000e01c8003000a00dc0354005800a000c00c8039005a039432f87f90981001600192850066002c2e140038062000c0158017000a0044149802323d6)) (q (ReplayFast.packedGroup 1 0x12456680070012011c56280d700060012003c03110ed0016005801480030124000400380060072000c0010062000c010851e8003001c006803301ae) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26989 : (runProg 6 (evenMask 217) (s26989,get4 s26989 0) p26989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h48 h54 h64 h69 h78 h79 h84 h108 h112 h116 h117 h119 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4627,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z885 u20 20),(R Z5516 u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1756,(R Z6998 u28 28),Z1756,Z1756⟩,(R u121 Z3048 121)⟩,⟨⟨(R u84 Z187 84),(R Z4903 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1119,Z5715,Z1119,Z1119⟩,⟨(R u54 Z1934 54),Z7227,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3452⟩,⟨⟨(R u65 Z422 65),(R (R Z5215 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),Z6318,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2198 44),(R Z7472 u116 116),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3692⟩,⟨⟨(R Z596 u108 108),Z5361,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1554,Z6849,Z1554,Z1554⟩,⟨(R u54 Z2561 54),(R Z7794 u116 116),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4749 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R (R Z5571 u48 48) u112 112) u127 127),Z917,Z917⟩,⟨Z1793,(R Z7058 u28 28),Z1793,Z1793⟩,(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R (R Z4959 u48 48) u78 78) u112 112),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R Z1206 u56 56),(R Z5767 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z1976 u118 118),(R Z7263 u116 116),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3506⟩,⟨⟨Z480,(R Z5253 u115 115),Z480,Z480⟩,⟨Z1387,Z6731,Z1387,Z1387⟩,⟨(R u44 Z2245 44),(R Z7589 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3757⟩,⟨⟨Z654,(R (R Z5401 u48 48) u112 112),Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6886,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2669,Z4275⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1010 84),(R (R Z5610 u48 48) u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 Z1829 44),Z7112,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z3341⟩,⟨⟨(R (R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87) u103 103),(R (R Z4990 u78 78) u127 127),(R (R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87) u103 103),(R (R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1248 57),(R (R Z5821 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z7333 u28 28),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,Z3570⟩,⟨⟨Z519,(R (R Z5296 u48 48) u112 112),Z519,Z519⟩,⟨(R u84 Z1435 84),(R Z6762 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2330,(R Z7688 u28 28),Z2330,Z2330⟩,Z3858⟩,⟨⟨(R u7 Z725 7),(R (R Z5436 u48 48) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1658,Z6906,Z1658,Z1658⟩,(R u120 Z2924 120),Z4375⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4850,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5661,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z1868 u108 108) u116 116),Z7182,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3388⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z5037 u48 48) u78 78) u112 112) u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1319,Z6002,Z1319,Z1319⟩,⟨Z2136,Z7423,Z2136,Z2136⟩,Z3619⟩,⟨⟨(R u44 Z555 44),(R (R Z5333 u48 48) u112 112),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1485,Z6794,Z1485,Z1485⟩,⟨(R Z2423 u48 48),(R (R Z7746 u28 28) u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z4014⟩,⟨⟨(R u1 Z817 1),(R (R Z5474 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z6943,Z1712,Z1712⟩,(R u126 (R u121 Z2992 121) 126),Z4515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4654 u48 48) u112 112) u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R Z5531 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1760,Z7006,Z1760,Z1760⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4930 u48 48) u78 78) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5725 u48 48) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1951,Z7239,Z1951,Z1951⟩,Z3469⟩,⟨⟨(R u65 Z430 65),Z5224,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,(R Z6542 u28 28),Z1370,Z1370⟩,⟨Z2228,(R Z7491 u28 28),Z2228,Z2228⟩,Z3713⟩,⟨⟨Z609,Z5367,Z609,Z609⟩,⟨Z1562,Z6856,Z1562,Z1562⟩,⟨(R u54 Z2579 54),(R Z7815 u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4773,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R Z5586 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1817 u103 103) u115 115),Z7070,(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4969 u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R (R Z5773 u48 48) u112 112) u127 127),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u7 Z1990 7),(R Z7290 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3524⟩,⟨⟨(R Z487 u78 78),(R (R Z5261 u48 48) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1391,Z6736,Z1391,Z1391⟩,⟨(R u44 Z2252 44),(R Z7594 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3784⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5410 u115 115),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1637,Z6890,Z1637,Z1637⟩,(R (R Z2692 u20 20) u56 56),(R (R Z4286 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4812 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5625 u48 48) u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u44 Z1833 44),(R Z7128 u28 28),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z3355⟩,⟨⟨(R u7 Z337 7),(R (R Z5001 u78 78) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5842 u48 48) u112 112) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),Z7367,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3579⟩,⟨⟨Z535,(R Z5305 u115 115),Z535,Z535⟩,⟨(R u84 Z1440 84),Z6773,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2339,(R Z7703 u116 116),Z2339,Z2339⟩,Z3862⟩,⟨⟨Z779,Z5443,Z779,Z779⟩,⟨(R u1 Z1672 1),Z6920,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2947 57),Z4387⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4861 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u54 Z1080 54),Z5670,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1893,Z7193,Z1893,Z1893⟩,Z3415⟩,⟨⟨(R u71 Z369 71),(R (R Z5056 u78 78) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1336,Z6030,Z1336,Z1336⟩,⟨Z2171,(R Z7444 u28 28),Z2171,Z2171⟩,Z3642⟩,⟨⟨(R u44 Z564 44),Z5340,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1496 u125 125),Z6818,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R Z7754 u28 28),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩,(R Z4055 u78 78)⟩,⟨⟨(R u65 Z845 65),(R (R Z5481 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1739,(R Z6961 u28 28),Z1739,Z1739⟩,Z3018,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4670 u48 48) u112 112) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z902 84),(R Z5541 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1764,(R Z7020 u116 116),Z1764,Z1764⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z268,(R Z4941 u78 78),Z268,Z268⟩,⟨(R u7 Z1137 7),(R (R Z5736 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1961,(R Z7248 u28 28),Z1961,Z1961⟩,Z3475⟩,⟨⟨Z452,(R Z5234 u127 127),Z452,Z452⟩,⟨Z1375,(R Z6622 u116 116),Z1375,Z1375⟩,⟨Z2234,(R Z7520 u116 116),Z2234,Z2234⟩,Z3730⟩,⟨⟨Z621,Z5380,Z621,Z621⟩,⟨(R (R Z1600 u79 79) u87 87),Z6864,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,(R (R Z2608 u116 116) u118 118),(R (R Z4226 u48 48) u112 112)⟩⟩,⟨⟨⟨Z35,Z4782,Z35,Z35⟩,⟨(R u84 Z997 84),Z5596,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1821,(R Z7080 u116 116),Z1821,Z1821⟩,Z3319⟩,⟨⟨(R u7 Z306 7),(R (R Z4978 u78 78) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1225 84),(R (R Z5796 u48 48) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2052 u48 48),Z7298,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3548⟩,⟨⟨(R Z491 u78 78),Z5271,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u84 Z1422 84),(R Z6746 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2262 44),(R Z7616 u116 116),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3800⟩,⟨⟨(R u7 Z710 7),Z5421,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,Z6894,Z1642,Z1642⟩,(R u117 Z2764 117),Z4319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R (R Z5637 u48 48) u112 112) u127 127),Z1023,Z1023⟩,⟨Z1837,(R Z7156 u116 116),Z1837,Z1837⟩,Z3373⟩,⟨⟨(R u7 Z341 7),(R (R Z5011 u78 78) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R Z5862 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z7400,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3596⟩,⟨⟨(R Z544 u79 79),Z5314,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6782,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),(R Z7735 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3875⟩,⟨⟨Z801,Z5454,Z801,Z801⟩,⟨(R u65 Z1694 65),Z6926,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2952 121),(R (R Z4441 u48 48) u112 112)⟩⟩,⟨⟨⟨Z163,(R Z4875 u127 127),Z163,Z163⟩,⟨(R u54 Z1092 54),(R (R Z5687 u48 48) u112 112),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u117 Z1903 117),Z7203,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3427⟩,⟨⟨(R u1 Z389 1),Z5202,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1340,Z6126,Z1340,Z1340⟩,⟨(R Z2186 u108 108),(R Z7448 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3649⟩,⟨⟨Z577,Z5346,Z577,Z577⟩,⟨(R u126 Z1530 126),(R Z6837 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2509 57),Z7771,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4079 u78 78)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5493 u48 48) u112 112) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,(R Z6972 u28 28),Z1744,Z1744⟩,(R u57 Z3022 57),Z4559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4741 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R (R Z5552 u48 48) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,(R Z7043 u28 28),Z1788,Z1788⟩,(R u126 Z3205 126)⟩,⟨⟨Z285,(R (R Z4951 u78 78) u127 127),Z285,Z285⟩,⟨Z1182,(R (R Z5746 u115 115) u127 127),Z1182,Z1182⟩,⟨(R Z1971 u118 118),(R (R Z7255 u28 28) u116 116),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3500⟩,⟨⟨Z462,(R Z5246 u127 127),Z462,Z462⟩,⟨Z1381,Z6720,Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z7549,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3752⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R Z5385 u115 115),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z6876 u116 116),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R Z2634 u55 55),Z4255⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4792 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),(R (R Z5601 u48 48) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,(R Z7093 u116 116),Z1825,Z1825⟩,Z3325⟩,⟨⟨(R u7 Z315 7),(R Z4982 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R Z5806 u127 127),Z1235,Z1235⟩,⟨(R u120 Z2068 120),Z7313,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3564⟩,⟨⟨Z503,(R Z5284 u127 127),Z503,Z503⟩,⟨(R u84 Z1428 84),(R Z6754 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7646 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3835⟩,⟨⟨(R u7 Z719 7),Z5429,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1653,(R Z6899 u116 116),Z1653,Z1653⟩,(R u62 (R u54 Z2792 54) 62),(R (R Z4342 u48 48) u112 112)⟩⟩,⟨⟨⟨Z87,Z4836,Z87,Z87⟩,⟨Z1054,(R Z5652 u127 127),Z1054,Z1054⟩,⟨Z1851,Z7173,Z1851,Z1851⟩,Z3382⟩,⟨⟨(R u71 Z361 71),(R (R Z5020 u78 78) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1296,Z5974,Z1296,Z1296⟩,⟨(R u121 Z2123 121),(R Z7409 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3614⟩,⟨⟨Z548,Z5325,Z548,Z548⟩,⟨Z1476,Z6786,Z1476,Z1476⟩,⟨(R u126 Z2391 126),(R Z7741 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3883⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u112 112),Z5458,(R (R (R Z808 u78 78) u79 79) u112 112),(R (R (R Z808 u78 78) u79 79) u112 112)⟩,⟨(R u65 Z1701 65),Z6935,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2961 121),Z4475⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4887 u48 48) u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1107,(R Z5697 u127 127),Z1107,Z1107⟩,⟨Z1924,(R Z7213 u116 116),Z1924,Z1924⟩,Z3445⟩,⟨⟨(R u1 Z402 1),Z5209,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1361,(R Z6162 u116 116),Z1361,Z1361⟩,⟨(R u44 Z2191 44),Z7461,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3670⟩,⟨⟨Z584,Z5353,Z584,Z584⟩,⟨(R u126 Z1541 126),(R Z6843 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),(R Z7780 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R (R Z4095 u48 48) u78 78) u112 112)⟩,⟨⟨Z864,Z5509,Z864,Z864⟩,⟨Z1752,(R Z6992 u28 28),Z1752,Z1752⟩,(R u57 Z3032 57),Z4590⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4647 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),Z5519,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1757,(R (R Z6999 u28 28) u116 116),Z1757,Z1757⟩,(R u121 Z3060 121)⟩,⟨⟨Z189,(R Z4922 u78 78),Z189,Z189⟩,⟨(R Z1124 u118 118),(R (R Z5718 u48 48) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1937,Z7232,Z1937,Z1937⟩,Z3454⟩,⟨⟨(R u65 Z424 65),Z5216,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1366 u28 28),(R Z6342 u116 116),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2204,(R Z7477 u116 116),Z2204,Z2204⟩,Z3696⟩,⟨⟨(R Z597 u108 108),(R Z5362 u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1557,Z6851,Z1557,Z1557⟩,⟨(R u54 Z2567 54),Z7798,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4768,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z5575,Z935,Z935⟩,⟨(R Z1813 u103 103),Z7059,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z4965 u78 78) u127 127),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5768 u48 48) u112 112),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1981 7),Z7265,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3517⟩,⟨⟨Z481,Z5256,Z481,Z481⟩,⟨Z1388,Z6732,Z1388,Z1388⟩,⟨(R u44 Z2246 44),(R Z7590 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3763⟩,⟨⟨Z657,(R (R (R Z5402 u48 48) u112 112) u127 127),Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6887,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2674,Z4278⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1013 84),Z5615,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1830,(R Z7116 u116 116),Z1830,Z1830⟩,Z3351⟩,⟨⟨Z334,(R (R (R Z4995 u48 48) u78 78) u112 112),Z334,Z334⟩,⟨(R u121 Z1265 121),(R (R (R Z5822 u48 48) u112 112) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z7337,Z2083,Z2083⟩,Z3572⟩,⟨⟨Z522,(R (R (R Z5297 u48 48) u112 112) u127 127),Z522,Z522⟩,⟨(R u84 Z1437 84),Z6764,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2332,(R Z7694 u28 28),Z2332,Z2332⟩,Z3859⟩,⟨⟨Z758,Z5437,Z758,Z758⟩,⟨Z1659,(R Z6907 u28 28),Z1659,Z1659⟩,(R u120 (R (R Z2930 u116 116) u118 118) 120),Z4379⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4852 u48 48) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5662 u127 127),Z1076,Z1076⟩,⟨(R (R Z1869 u108 108) u116 116),Z7188,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z3390⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5040 u48 48) u78 78) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1322,Z6010,Z1322,Z1322⟩,⟨(R u44 Z2140 44),(R Z7432 u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3620⟩,⟨⟨Z557,Z5334,Z557,Z557⟩,⟨Z1487,Z6795,Z1487,Z1487⟩,⟨(R Z2426 u48 48),(R Z7749 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,(R (R Z4022 u48 48) u112 112)⟩,⟨⟨(R u1 Z823 1),Z5475,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z6947,Z1726,Z1726⟩,(R u126 (R u121 Z2996 121) 126),Z4523⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4655 u48 48) u112 112) u115 115),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z897,(R (R Z5535 u48 48) u112 112),Z897,Z897⟩,⟨Z1761,(R Z7007 u116 116),Z1761,Z1761⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4931 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u118 118),Z5730,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1954,Z7241,Z1954,Z1954⟩,Z3470⟩,⟨⟨(R u65 Z431 65),(R (R Z5228 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R (R Z6562 u28 28) u116 116),Z1372,Z1372⟩,⟨Z2230,(R Z7502 u28 28),Z2230,Z2230⟩,Z3715⟩,⟨⟨Z615,(R Z5372 u127 127),Z615,Z615⟩,⟨Z1566,Z6858,Z1566,Z1566⟩,⟨(R Z2584 u58 58),(R Z7825 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z5587,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1818,Z7071,Z1818,Z1818⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4972 u48 48) u78 78) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,(R Z5778 u127 127),Z1222,Z1222⟩,⟨(R u7 Z1992 7),Z7293,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3545⟩,⟨⟨(R Z488 u78 78),Z5266,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1392,Z6737,Z1392,Z1392⟩,⟨(R u44 Z2256 44),(R (R Z7595 u28 28) u116 116),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3787⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5411 u115 115) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1638,(R Z6891 u28 28),Z1638,Z1638⟩,(R u119 (R u117 Z2757 117) 119),Z4291⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5632 u48 48) u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1834,(R Z7129 u28 28),Z1834,Z1834⟩,Z3357⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5005 u48 48) u78 78) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5845 u48 48) u112 112) u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2097 57),(R Z7368 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3589⟩,⟨⟨(R Z540 u79 79),(R (R Z5306 u115 115) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1443,(R Z6777 u116 116),Z1443,Z1443⟩,⟨(R Z2342 u125 125),Z7715,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3864⟩,⟨⟨(R Z780 u48 48),(R (R Z5447 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u1 Z1674 1),(R Z6922 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4391⟩⟩,⟨⟨⟨Z141,Z4862,Z141,Z141⟩,⟨Z1082,(R Z5671 u127 127),Z1082,Z1082⟩,⟨(R Z1894 u53 53),Z7195,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3422⟩,⟨⟨(R u71 Z370 71),Z5196,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1337,Z6074,Z1337,Z1337⟩,⟨Z2180,(R Z7445 u28 28),Z2180,Z2180⟩,Z3644⟩,⟨⟨Z573,Z5341,Z573,Z573⟩,⟨(R Z1497 u125 125),Z6820,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R Z7760 u28 28),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩,(R Z4059 u78 78)⟩,⟨⟨(R u65 Z847 65),(R (R Z5488 u48 48) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1740,Z6962,Z1740,Z1740⟩,(R u57 Z3019 57),(R Z4551 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4691 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),(R (R Z5544 u48 48) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1765,(R Z7025 u116 116),Z1765,Z1765⟩,(R u126 Z3200 126)⟩,⟨⟨Z269,(R (R (R Z4945 u48 48) u78 78) u112 112),Z269,Z269⟩,⟨(R u7 Z1141 7),(R (R (R Z5737 u48 48) u112 112) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1963,(R Z7250 u28 28),Z1963,Z1963⟩,Z3489⟩,⟨⟨Z453,(R (R Z5240 u48 48) u112 112),Z453,Z453⟩,⟨Z1376,Z6713,Z1376,Z1376⟩,⟨Z2235,(R Z7537 u116 116),Z2235,Z2235⟩,Z3733⟩,⟨⟨Z625,(R Z5381 u127 127),Z625,Z625⟩,⟨(R (R Z1602 u79 79) u127 127),Z6866,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R Z2611 u118 118),(R (R Z4227 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4783 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),(R Z5597 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1822,Z7083,Z1822,Z1822⟩,Z3321⟩,⟨⟨(R u7 Z308 7),(R Z4979 u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R Z5797 u48 48) u112 112) u115 115),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2053 u56 56),Z7300,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3550⟩,⟨⟨(R Z492 u78 78),(R Z5276 u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1423,Z6749,Z1423,Z1423⟩,⟨(R (R u44 Z2264 44) u48 48),(R Z7633 u28 28),(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,Z3823⟩,⟨⟨(R u7 Z713 7),(R (R Z5424 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,Z6895,Z1644,Z1644⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4327⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4825 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,Z5641,Z1044,Z1044⟩,⟨(R u44 Z1838 44),Z7158,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z3375⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5014 u48 48) u78 78) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z5954,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),(R Z7401 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3609⟩,⟨⟨(R Z545 u79 79),Z5315,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6783 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),(R Z7736 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3880⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z5455,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u65 Z1695 65),(R Z6930 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2955 121),(R (R Z4442 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4876 u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u54 Z1095 54),(R (R (R Z5688 u48 48) u112 112) u115 115),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u117 Z1905 117),Z7204,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3428⟩,⟨⟨(R u1 Z392 1),Z5206,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z6130 u28 28),Z1341,Z1341⟩,⟨Z2187,(R Z7450 u28 28),Z2187,Z2187⟩,Z3651⟩,⟨⟨Z578,Z5350,Z578,Z578⟩,⟨(R u126 Z1533 126),(R Z6839 u28 28),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2515 57),(R Z7774 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4082 u78 78)⟩,⟨⟨(R u65 Z854 65),(R Z5498 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z6975,Z1746,Z1746⟩,(R u57 Z3029 57),(R (R Z4562 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4744 u48 48) u78 78) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,(R (R Z5566 u48 48) u112 112),Z909,Z909⟩,⟨Z1789,Z7044,Z1789,Z1789⟩,(R u126 Z3206 126)⟩,⟨⟨Z286,(R Z4952 u78 78),Z286,Z286⟩,⟨Z1184,(R Z5752 u127 127),Z1184,Z1184⟩,⟨(R Z1973 u118 118),Z7258,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3501⟩,⟨⟨Z469,Z5247,Z469,Z469⟩,⟨Z1384,Z6722,Z1384,Z1384⟩,⟨(R Z2239 u108 108),(R Z7568 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3753⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R (R Z5390 u48 48) u112 112),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1606,(R Z6881 u116 116),Z1606,Z1606⟩,(R Z2635 u55 55),Z4259⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),Z5602,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u44 Z1826 44),(R Z7097 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z3326⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4984 u48 48) u78 78) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R Z5816 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2069,Z7320,Z2069,Z2069⟩,Z3566⟩,⟨⟨Z514,(R (R Z5285 u48 48) u112 112),Z514,Z514⟩,⟨(R u84 Z1429 84),Z6755,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7650 u28 28) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3837⟩,⟨⟨(R u7 Z720 7),Z5431,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1654,Z6902,Z1654,Z1654⟩,(R u120 (R u119 Z2912 119) 120),(R (R Z4343 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4837 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5656 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1857,Z7176,Z1857,Z1857⟩,Z3384⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5022 u48 48) u78 78) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5986,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2125 121),(R Z7413 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3615⟩,⟨⟨(R u44 Z550 44),(R Z5326 u127 127),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1479,Z6788,Z1479,Z1479⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z7742 u28 28),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,Z3886⟩,⟨⟨(R (R Z809 u79 79) u112 112),(R Z5463 u127 127),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨(R u65 Z1703 65),(R Z6936 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2962 121),(R (R Z4485 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z4888 u48 48) u112 112) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1108,(R (R Z5701 u115 115) u127 127),Z1108,Z1108⟩,⟨Z1925,(R Z7217 u28 28),Z1925,Z1925⟩,Z3446⟩,⟨⟨(R u65 Z415 65),Z5212,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1362 u28 28),Z6202,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2194 44),(R Z7466 u116 116),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3689⟩,⟨⟨Z586,(R (R Z5356 u48 48) u112 112),Z586,Z586⟩,⟨(R u126 Z1544 126),(R Z6845 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7785 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z4098 u78 78)⟩,⟨⟨Z873,Z5510,Z873,Z873⟩,⟨Z1753,(R Z6993 u28 28),Z1753,Z1753⟩,(R u57 Z3033 57),(R (R Z4594 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4650 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R (R Z5525 u48 48) u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1758,Z7002,Z1758,Z1758⟩,(R (R Z3069 u115 115) u127 127)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4925 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),Z5723,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u54 Z1940 54),(R Z7236 u116 116),(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z3456⟩,⟨⟨(R u65 Z427 65),(R Z5221 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,(R Z6410 u28 28),Z1368,Z1368⟩,⟨Z2207,(R Z7481 u116 116),Z2207,Z2207⟩,Z3707⟩,⟨⟨(R Z598 u108 108),Z5364,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1558,Z6853,Z1558,Z1558⟩,⟨(R u54 Z2573 54),(R Z7801 u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4769,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R Z5576 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z7066 u116 116),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z296 u69 69),(R Z4966 u78 78),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1219 84),(R (R (R Z5769 u48 48) u112 112) u115 115),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1984 7),Z7275,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3519⟩,⟨⟨Z482,(R Z5257 u127 127),Z482,Z482⟩,⟨Z1389,Z6733,Z1389,Z1389⟩,⟨(R u44 Z2250 44),(R Z7591 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3776⟩,⟨⟨Z663,(R Z5403 u115 115),Z663,Z663⟩,⟨Z1633,Z6888,Z1633,Z1633⟩,Z2680,Z4279⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4806 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),(R Z5616 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,(R Z7118 u28 28),Z1831,Z1831⟩,Z3352⟩,⟨⟨(R u7 Z335 7),(R Z4996 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),(R (R (R Z5838 u48 48) u112 112) u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z7347,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3574⟩,⟨⟨Z523,Z5301,Z523,Z523⟩,⟨(R u84 Z1438 84),Z6767,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2334,(R (R Z7695 u28 28) u116 116),Z2334,Z2334⟩,Z3860⟩,⟨⟨Z770,(R Z5438 u115 115),Z770,Z770⟩,⟨(R u1 Z1663 1),Z6908,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2941 57),Z4382⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4853,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R (R Z5665 u48 48) u112 112),Z1077,Z1077⟩,⟨(R (R Z1870 u108 108) u116 116),Z7191,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3412⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z5041 u48 48) u78 78) u112 112) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1328,Z6018,Z1328,Z1328⟩,⟨(R u44 Z2151 44),(R Z7434 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3633⟩,⟨⟨(R u44 Z559 44),Z5338,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1490,(R Z6804 u116 116),Z1490,Z1490⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z7751 u28 28),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,(R (R Z4023 u48 48) u112 112)⟩,⟨⟨(R u65 Z840 65),Z5479,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R Z6957 u116 116),Z1734,Z1734⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4526 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4666 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z899,Z5536,Z899,Z899⟩,⟨Z1762,Z7009,Z1762,Z1762⟩,(R Z3119 u116 116)⟩,⟨⟨Z247,(R (R Z4936 u78 78) u127 127),Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R Z5732 u48 48) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1955,Z7245,Z1955,Z1955⟩,Z3471⟩,⟨⟨Z436,Z5229,Z436,Z436⟩,⟨Z1373,(R Z6594 u116 116),Z1373,Z1373⟩,⟨Z2232,Z7506,Z2232,Z2232⟩,Z3727⟩,⟨⟨Z618,(R (R Z5375 u48 48) u112 112),Z618,Z618⟩,⟨Z1574,(R Z6861 u116 116),Z1574,Z1574⟩,⟨Z2596,(R Z7830 u116 116),Z2596,Z2596⟩,Z4219⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4777 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R Z5591 u48 48) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1819,(R Z7072 u28 28),Z1819,Z1819⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u7 Z304 7),(R Z4973 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1223 120),(R (R Z5782 u115 115) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1995 7),Z7295,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3546⟩,⟨⟨(R Z489 u78 78),(R Z5267 u127 127),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1393,(R Z6738 u28 28),Z1393,Z1393⟩,⟨(R u44 Z2257 44),Z7602,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3789⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5417 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1639,Z6892,Z1639,Z1639⟩,(R u119 (R u117 Z2758 117) 119),(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5633 u48 48) u112 112) u115 115),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u44 Z1835 44),(R (R Z7135 u28 28) u116 116),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z3359⟩,⟨⟨(R u7 Z339 7),(R Z5006 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5846 u48 48) u112 112) u115 115) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z7370,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3591⟩,⟨⟨(R Z541 u79 79),(R Z5312 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1447,Z6779,Z1447,Z1447⟩,⟨(R Z2344 u125 125),(R Z7716 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3866⟩,⟨⟨(R Z782 u48 48),(R Z5449 u115 115),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u65 Z1689 65),Z6923,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2949 121),Z4399⟩⟩,⟨⟨⟨Z156,Z4866,Z156,Z156⟩,⟨Z1088,(R (R Z5673 u48 48) u112 112),Z1088,Z1088⟩,⟨(R Z1897 u53 53),Z7199,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3424⟩,⟨⟨Z386,Z5197,Z386,Z386⟩,⟨Z1338,Z6114,Z1338,Z1338⟩,⟨(R Z2183 u108 108),(R Z7446 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3645⟩,⟨⟨Z574,Z5344,Z574,Z574⟩,⟨(R Z1498 u125 125),(R Z6827 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R Z7766 u28 28) u116 116),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,(R Z4063 u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5489 u48 48) u112 112) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1741,Z6964,Z1741,Z1741⟩,(R u57 Z3020 57),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4735 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z904 84),Z5549,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1773,Z7038,Z1773,Z1773⟩,(R u126 Z3202 126)⟩,⟨⟨Z270,(R Z4946 u78 78),Z270,Z270⟩,⟨(R u7 Z1143 7),Z5741,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1965,(R Z7252 u28 28),Z1965,Z1965⟩,Z3491⟩,⟨⟨Z456,Z5241,Z456,Z456⟩,⟨Z1377,Z6717,Z1377,Z1377⟩,⟨(R Z2236 u108 108),Z7539,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3735⟩,⟨⟨Z644,(R (R Z5383 u48 48) u112 112),Z644,Z644⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z6867 u116 116),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,(R (R Z2612 u116 116) u118 118),Z4231⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4787,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z5598,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 Z1823 44),Z7084,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z3322⟩,⟨⟨(R u7 Z309 7),(R Z4980 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5800 u48 48) u112 112),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R Z2055 u48 48) u56 56),Z7301,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3551⟩,⟨⟨Z493,(R (R Z5278 u48 48) u112 112),Z493,Z493⟩,⟨(R u84 Z1425 84),Z6750,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2295,(R Z7641 u116 116),Z2295,Z2295⟩,Z3830⟩,⟨⟨(R u7 Z714 7),Z5425,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,Z6896,Z1649,Z1649⟩,(R u62 (R u54 Z2789 54) 62),Z4331⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u53 53),(R Z5642 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1845,(R Z7161 u116 116),Z1845,Z1845⟩,Z3376⟩,⟨⟨(R u7 Z343 7),(R Z5015 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1282,Z5958,Z1282,Z1282⟩,⟨(R u121 Z2119 121),Z7405,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3611⟩,⟨⟨Z546,(R (R Z5320 u48 48) u112 112),Z546,Z546⟩,⟨(R (R Z1471 u30 30) u61 61),Z6784,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z7738 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3881⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z5456,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u65 Z1698 65),Z6932,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2956 121),(R (R Z4443 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4883 u48 48) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1103,(R (R Z5691 u48 48) u112 112),Z1103,Z1103⟩,⟨(R u117 Z1914 117),(R Z7205 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3441⟩,⟨⟨(R u1 Z396 1),(R Z5207 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1355,Z6138,Z1355,Z1355⟩,⟨(R Z2188 u108 108),(R (R Z7451 u28 28) u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3661⟩,⟨⟨Z580,(R Z5351 u127 127),Z580,Z580⟩,⟨(R u126 Z1535 126),(R Z6840 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7777,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R Z4086 u78 78)⟩,⟨⟨(R u65 Z856 65),(R (R Z5502 u115 115) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1749,(R Z6980 u116 116),Z1749,Z1749⟩,(R u57 Z3030 57),Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4745 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,(R (R (R Z5567 u48 48) u112 112) u115 115),Z910,Z910⟩,⟨Z1790,Z7046,Z1790,Z1790⟩,(R u126 Z3209 126)⟩,⟨⟨Z289,(R Z4953 u78 78),Z289,Z289⟩,⟨(R Z1203 u20 20),(R (R Z5754 u48 48) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1974 u118 118),Z7260,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3503⟩,⟨⟨Z470,(R (R Z5251 u48 48) u112 112),Z470,Z470⟩,⟨Z1385,Z6724,Z1385,Z1385⟩,⟨(R Z2240 u108 108),(R Z7578 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3754⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5397 u48 48) u112 112),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1614,Z6884,Z1614,Z1614⟩,Z2637,Z4263⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4794 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),Z5606,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u44 Z1827 44),Z7107,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z3333⟩,⟨⟨(R u7 Z317 7),(R Z4985 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R (R Z5817 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2072 120),(R Z7322 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3568⟩,⟨⟨Z515,Z5290,Z515,Z515⟩,⟨(R u84 Z1431 84),Z6757,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2323,Z7657,Z2323,Z2323⟩,Z3841⟩,⟨⟨(R u7 Z722 7),Z5432,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,Z6903,Z1656,Z1656⟩,(R u120 (R u119 Z2913 119) 120),Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4842 u48 48) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1058 117),Z5657,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1866 u108 108),(R Z7178 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3385⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5029 u48 48) u78 78) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5990 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z7418,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3616⟩,⟨⟨Z551,Z5327,Z551,Z551⟩,⟨Z1481,Z6790,Z1481,Z1481⟩,⟨Z2401,(R Z7743 u28 28),Z2401,Z2401⟩,(R Z3974 u78 78)⟩,⟨⟨Z811,(R (R Z5466 u48 48) u112 112),Z811,Z811⟩,⟨(R u65 Z1704 65),Z6937,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2963 121),(R (R Z4486 u48 48) u112 112)⟩⟩,⟨⟨⟨Z185,Z4892,Z185,Z185⟩,⟨Z1110,(R (R Z5710 u48 48) u112 112),Z1110,Z1110⟩,⟨Z1928,Z7220,Z1928,Z1928⟩,Z3449⟩,⟨⟨(R u65 Z418 65),Z5213,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),Z6206,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2195 44),Z7469,(R u44 Z2195 44),(R u44 Z2195 44)⟩,Z3690⟩,⟨⟨(R Z594 u108 108),Z5357,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1547 u78 78),(R (R Z6846 u28 28) u116 116),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7788,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z4099 u78 78)⟩,⟨⟨Z882,(R (R Z5514 u48 48) u112 112),Z882,Z882⟩,⟨Z1754,(R Z6995 u28 28),Z1754,Z1754⟩,(R u57 Z3034 57),(R Z4602 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4651 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),Z5530,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1759,Z7004,Z1759,Z1759⟩,Z3071⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4926 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),(R Z5724 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u54 Z1943 54),(R Z7238 u28 28),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3458⟩,⟨⟨(R u65 Z428 65),Z5222,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R Z6538 u28 28),Z1369,Z1369⟩,⟨Z2226,(R Z7486 u116 116),Z2226,Z2226⟩,Z3708⟩,⟨⟨Z599,(R (R Z5366 u48 48) u112 112),Z599,Z599⟩,⟨Z1560,(R Z6854 u116 116),Z1560,Z1560⟩,⟨Z2576,(R Z7810 u116 116),Z2576,Z2576⟩,Z4207⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4770,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R (R Z5580 u115 115) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1816 u103 103) u115 115),Z7068,(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z4968 u78 78),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u84 Z1220 84),(R (R Z5772 u48 48) u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1986 7),(R Z7276 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3521⟩,⟨⟨Z486,Z5258,Z486,Z486⟩,⟨Z1390,Z6734,Z1390,Z1390⟩,⟨(R u44 Z2251 44),(R Z7592 u28 28),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3780⟩,⟨⟨(R Z673 u30 30),Z5406,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1635,Z6889,Z1635,Z1635⟩,(R (R Z2691 u20 20) u56 56),Z4283⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4807,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5618 u48 48) u112 112),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u44 Z1832 44),(R Z7126 u116 116),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z3353⟩,⟨⟨(R u7 Z336 7),(R Z5000 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),(R (R Z5841 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z7353 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3575⟩,⟨⟨Z529,(R Z5302 u127 127),Z529,Z529⟩,⟨Z1439,Z6772,Z1439,Z1439⟩,⟨Z2336,Z7702,Z2336,Z2336⟩,Z3861⟩,⟨⟨Z772,Z5441,Z772,Z772⟩,⟨(R u1 Z1666 1),Z6910,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2946 57),Z4383⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4857,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5666,Z1079,Z1079⟩,⟨Z1871,(R Z7192 u28 28),Z1871,Z1871⟩,Z3413⟩,⟨⟨(R u71 Z368 71),(R (R Z5046 u78 78) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1331,(R Z6022 u116 116),Z1331,Z1331⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7442 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3635⟩,⟨⟨(R u44 Z561 44),(R Z5339 u127 127),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R Z1495 u125 125),(R Z6808 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R Z7752 u28 28) u116 116),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,(R Z4047 u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z5480 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z6959,Z1735,Z1735⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4527 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4667 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z901 84),Z5540,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1763,Z7016,Z1763,Z1763⟩,(R Z3120 u108 108)⟩,⟨⟨Z267,(R Z4939 u78 78),Z267,Z267⟩,⟨(R u7 Z1135 7),(R (R (R Z5733 u48 48) u112 112) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,(R Z7246 u116 116),Z1957,Z1957⟩,Z3472⟩,⟨⟨Z440,Z5233,Z440,Z440⟩,⟨Z1374,Z6602,Z1374,Z1374⟩,⟨Z2233,(R Z7510 u116 116),Z2233,Z2233⟩,Z3729⟩,⟨⟨Z620,Z5376,Z620,Z620⟩,⟨Z1580,Z6863,Z1580,Z1580⟩,(R (R Z2607 u116 116) u118 118),Z4223⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z969 u87 87) u115 115),(R Z5593 u115 115),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R u44 Z1820 44),Z7073,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z3318⟩,⟨⟨(R u7 Z305 7),(R Z4977 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1224 120),(R Z5788 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2030,(R Z7297 u28 28),Z2030,Z2030⟩,Z3547⟩,⟨⟨Z490,(R (R Z5270 u48 48) u112 112),Z490,Z490⟩,⟨Z1421,Z6741,Z1421,Z1421⟩,⟨(R u44 Z2258 44),Z7605,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3799⟩,⟨⟨(R u7 Z707 7),Z5419,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,Z6893,Z1640,Z1640⟩,(R u119 (R u117 Z2761 117) 119),Z4315⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4819 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5636 u48 48) u112 112),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u44 Z1836 44),(R Z7143 u116 116),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z3372⟩,⟨⟨(R u7 Z340 7),(R Z5010 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5852 u48 48) u112 112) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z7399,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3593⟩,⟨⟨Z543,Z5313,Z543,Z543⟩,⟨Z1461,Z6781,Z1461,Z1461⟩,⟨(R Z2345 u125 125),(R Z7734 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3868⟩,⟨⟨(R Z783 u48 48),(R Z5453 u127 127),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u65 Z1692 65),Z6925,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2951 121),(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4869 u48 48) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u54 Z1089 54),(R (R Z5680 u48 48) u112 112),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1902,(R Z7200 u116 116),Z1902,Z1902⟩,Z3425⟩,⟨⟨Z387,(R (R Z5201 u48 48) u112 112),Z387,Z387⟩,⟨Z1339,Z6118,Z1339,Z1339⟩,⟨(R Z2185 u108 108),(R Z7447 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3647⟩,⟨⟨Z575,(R (R Z5345 u48 48) u112 112),Z575,Z575⟩,⟨(R Z1499 u125 125),Z6830,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,Z7769,Z2507,Z2507⟩,(R Z4067 u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z5492 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z6965,Z1743,Z1743⟩,(R u57 Z3021 57),Z4558⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4737 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),(R Z5550 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1787,Z7042,Z1787,Z1787⟩,(R u126 Z3203 126)⟩,⟨⟨Z271,(R Z4950 u78 78),Z271,Z271⟩,⟨(R u7 Z1146 7),(R Z5742 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1968,(R Z7254 u28 28),Z1968,Z1968⟩,Z3498⟩,⟨⟨Z459,(R Z5242 u115 115),Z459,Z459⟩,⟨Z1379,Z6719,Z1379,Z1379⟩,⟨(R Z2237 u108 108),Z7546,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3750⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),Z5384,(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z6872 u116 116),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,Z2623,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),Z5599,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1824,(R Z7085 u28 28),Z1824,Z1824⟩,Z3323⟩,⟨⟨(R u7 Z314 7),(R Z4981 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1228 120),(R (R (R Z5801 u48 48) u112 112) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z7305 u116 116),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3563⟩,⟨⟨Z499,Z5283,Z499,Z499⟩,⟨Z1426,Z6753,Z1426,Z1426⟩,⟨Z2310,(R Z7643 u28 28),Z2310,Z2310⟩,Z3833⟩,⟨⟨(R u7 Z716 7),(R Z5426 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1651,Z6898,Z1651,Z1651⟩,(R u62 (R u54 Z2790 54) 62),Z4339⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4831 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1049 u53 53),(R (R Z5646 u115 115) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1848,(R Z7170 u116 116),Z1848,Z1848⟩,Z3380⟩,⟨⟨(R u7 Z344 7),(R Z5019 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,Z5962,Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z7408,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3613⟩,⟨⟨Z547,Z5321,Z547,Z547⟩,⟨(R (R Z1472 u30 30) u61 61),Z6785,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R (R Z7739 u28 28) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3882⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u112 112),(R (R Z5457 u48 48) u112 112),(R (R (R Z807 u78 78) u79 79) u112 112),(R (R (R Z807 u78 78) u79 79) u112 112)⟩,⟨(R u65 Z1700 65),Z6934,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2957 121),Z4469⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z4884 u48 48) u112 112) u115 115),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1105,(R (R (R Z5692 u48 48) u112 112) u127 127),Z1105,Z1105⟩,⟨(R (R Z1919 u69 69) u103 103),Z7208,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3443⟩,⟨⟨(R u1 Z398 1),Z5208,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z6142,Z1358,Z1358⟩,⟨Z2189,Z7458,Z2189,Z2189⟩,Z3663⟩,⟨⟨Z583,Z5352,Z583,Z583⟩,⟨(R u126 Z1539 126),(R Z6841 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2541 121),Z7779,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4091 u78 78)⟩,⟨⟨Z859,(R Z5508 u127 127),Z859,Z859⟩,⟨Z1750,(R Z6990 u116 116),Z1750,Z1750⟩,(R u57 Z3031 57),(R Z4587 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4746 u78 78) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z915,(R (R Z5570 u48 48) u112 112),Z915,Z915⟩,⟨Z1791,(R Z7051 u116 116),Z1791,Z1791⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z292,(R Z4955 u78 78),Z292,Z292⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5761 u48 48) u112 112),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z1975 u118 118),Z7262,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3505⟩,⟨⟨Z476,Z5252,Z476,Z476⟩,⟨Z1386,(R Z6729 u116 116),Z1386,Z1386⟩,⟨(R u44 Z2244 44),(R Z7588 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3756⟩,⟨⟨Z653,(R (R (R Z5398 u48 48) u112 112) u115 115),Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6885,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2668,Z4271⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4797,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),(R Z5607 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1828,(R Z7108 u28 28),Z1828,Z1828⟩,Z3339⟩,⟨⟨(R u71 Z319 71),(R Z4989 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5818 u48 48) u112 112) u115 115),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2075 120),Z7332,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3569⟩,⟨⟨Z518,(R (R Z5292 u48 48) u112 112),Z518,Z518⟩,⟨(R u84 Z1434 84),Z6761,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2325,(R Z7658 u116 116),Z2325,Z2325⟩,Z3854⟩,⟨⟨(R u7 Z723 7),Z5433,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1657,Z6905,Z1657,Z1657⟩,(R u120 (R u119 Z2914 119) 120),(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4847,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5658 u115 115),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1867 u116 116),Z7179,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3386⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5036 u48 48) u78 78) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5998,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z7421 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3618⟩,⟨⟨(R u44 Z553 44),Z5330,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1484,(R Z6791 u116 116),Z1484,Z1484⟩,⟨Z2413,(R Z7745 u28 28),Z2413,Z2413⟩,Z3999⟩,⟨⟨(R u1 Z814 1),Z5467,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z6939,Z1706,Z1706⟩,(R (R u121 Z2964 121) u125 125),(R Z4511 u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4897 u115 115) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1114,Z5711,Z1114,Z1114⟩,⟨Z1931,Z7224,Z1931,Z1931⟩,Z3451⟩,⟨⟨(R u65 Z421 65),Z5214,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R Z6226 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2196 44),Z7471,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3691⟩,⟨⟨(R Z595 u108 108),(R Z5358 u115 115),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1553,Z6848,Z1553,Z1553⟩,⟨Z2560,(R Z7789 u116 116),Z2560,Z2560⟩,(R (R Z4119 u78 78) u127 127)⟩,⟨⟨Z884,Z5515,Z884,Z884⟩,⟨Z1755,(R Z6996 u28 28),Z1755,Z1755⟩,(R u121 Z3047 121),Z4614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26989 ok26989)
