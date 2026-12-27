import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080701492) (lf 57349) (lf 57349)) (node (lf 88521223381137) (lf 1053947878135644224) (lf 88521223381137) (lf 88521223381137)) (node (lf 98531217821735768159698950) (lf 1130488178260787212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090831) (lf 675621313334919188) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13490135177) (lf 119855828156506) (lf 13490135177) (lf 13490135177)) (node (lf 96768164659336) (lf 16643981370) (lf 96768164659336) (lf 96768164659336)) (node (lf 53331750412361) (lf 137999044624410) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153058410315284696) (lf 792723699068698660) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1812127763) (lf 8855473066865280729112) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 128656283091016) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610245066955) (lf 1103492971191943216) (lf 122610245066955) (lf 122610245066955)) (lf 3490073)) (node (node (lf 10805780629) (lf 963864886713696300) (lf 10805780629) (lf 10805780629)) (node (lf 34638576115755) (lf 1035947769519194202) (lf 34638576115755) (lf 34638576115755)) (node (lf 1099008066820260004) (lf 720650712538939400) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244369))) (node (node (node (lf 1597573) (lf 125356540198923) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 1035945574254035030) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 1103464382010146836) (lf 48933703852041) (lf 48933703852041)) (node (lf 7583965233) (lf 792714903646765076) (lf 7583965233) (lf 7583965233))) (node (node (lf 9731940485) (lf 85772107743256) (lf 9731940485) (lf 9731940485)) (node (lf 1053937981793255562) (lf 1053968763756265530) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981902380672499858) (lf 1130514567882424352) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1720444884563509310) (lf 855780690921766960) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10182728842672787832836) (lf 1116992773615976476) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16174686353) (lf 123159664394326) (lf 16174686353) (lf 16174686353)) (node (lf 69825364451415) (lf 1130534361105285182) (lf 69825364451415) (lf 69825364451415)) (lf 3260711)) (node (node (lf 120407060603027) (lf 12215287860) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216705567) (lf 9150666049822886068324) (lf 69823216705567) (lf 69823216705567)) (node (lf 7584145509) (lf 8781505937789120135176) (lf 7584145509) (lf 7584145509)) (lf 3441003))) (node (node (node (lf 1409392645) (lf 12886007872) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 1080989267109216356) (lf 15369281699) (lf 15369281699)) (node (lf 12175328519692063694858) (lf 134700107169812) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2007251) (lf 747680006213517334) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590002182) (lf 900819991233363992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 119859653066816) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568621101206) (lf 1130525563267301412) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3318163) (lf 107757508804676) (lf 3318163) (lf 3318163))) (node (node (lf 100615582834835) (lf 10470015004) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170917) (lf 15033417824) (lf 12148170917) (lf 12148170917)) (node (lf 53332690018385) (lf 138002265931850) (lf 53332690018385) (lf 53332690018385)) (lf 3326257)) (node (node (lf 103914654638235) (lf 131953475846196) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691323553) (lf 1130484879457419272) (lf 106115691323553) (lf 106115691323553)) (node (lf 1630361895557480490) (lf 5903624713299868942348) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506553))) (node (node (node (lf 73735) (lf 15436144742) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 1053947873035026490) (lf 15503515811) (lf 15503515811)) (node (lf 15839297676) (lf 1130507970141470742) (lf 15839297676) (lf 15839297676)) (node (lf 2023543) (lf 6125057710773940551712) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 126454038577176) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 8486529200181396406336) (lf 7449468967) (lf 7449468967)) (node (lf 123709622509721) (lf 1130534359494672422) (lf 123709622509721) (lf 123709622509721)) (lf 3260685)) (node (node (lf 48929945329673) (lf 11543199788) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322663) (lf 8486484176279750525014) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504023779) (lf 6124985639985762959368) (lf 15504023779) (lf 15504023779)) (lf 3440961)) (node (node (lf 4228112411) (lf 1116991672091082804) (lf 4228112411) (lf 4228112411)) (node (lf 1459205866317692932) (lf 1103489669972656136) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1974509) (lf 7010456379322219577356) (lf 1974509) (lf 1974509)) (lf 10201686040)))) (node (node (node (node (lf 548869) (lf 12214919226) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 13423263816) (lf 123708011454621) (lf 123708011454621)) (node (lf 4899528773) (lf 1130493675819008012) (lf 4899528773) (lf 4899528773)) (node (lf 131407411994831) (lf 6125039689778361270292) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 352267) (lf 1080987064931844192) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 1026938369496236090) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396644407632502259728) (lf 1130525562596212762) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056429) (lf 999889283538534436) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 9150666008041444212760) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 8265105225299742343240) (lf 132503030849709) (lf 132503030849709)) (node (lf 1126021967331868826) (lf 1103500667773452336) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3277083)) (node (node (lf 14563942553) (lf 8634103141776224976940) (lf 14563942553) (lf 14563942553)) (node (lf 1414164371814563866) (lf 9150666044325327929434) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7449927751) (lf 7231871349203642138632) (lf 7449927751) (lf 7449927751)) (lf 3178845))) (node (node (node (lf 1597575) (lf 109960223064122) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 1026940574022533210) (lf 11476983971) (lf 11476983971)) (node (lf 14497161412) (lf 1103472078591655956) (lf 14497161412) (lf 14497161412)) (node (lf 140753663541484) (lf 8781505944386189901844) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 1080992560946430010) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 1130534359092019232) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952545) (lf 999895880608383024) (lf 17248952545) (lf 17248952545))) (node (node (lf 99516339626117) (lf 7379562406379015110684) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 131955757547606) (lf 3959857203) (lf 3959857203)) (node (lf 105785658223678075989245982) (lf 1130522266879852612) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195179)) (node (node (lf 119857170497674) (lf 1116991671687921716) (lf 119857170497674) (lf 119857170497674)) (node (lf 12886466734) (lf 9150639029324633423974) (lf 12886466734) (lf 12886466734)) (node (lf 7584145481) (lf 8191237149027105013768) (lf 7584145481) (lf 7584145481)) (lf 3244399))) (node (node (node (lf 9463472261) (lf 1116998268757737479) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 1080990366620844134) (lf 15369347237) (lf 15369347237)) (node (lf 14698504387) (lf 1103466581167652886) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 882787995034877974) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 1053942378564239384) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 131954281152576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769431) (lf 1130500274633703462) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 118753162035270) (lf 3482023) (lf 3482023))) (node (node (lf 819738705199775878) (lf 1116978477951549468) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103915996881045) (lf 136354743648356) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287299617) (lf 138003205521488) (lf 53332287299617) (lf 53332287299617)) (lf 3473717)) (node (node (lf 103914654638229) (lf 963869284760207412) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953460897) (lf 1103469878763061256) (lf 12953460897) (lf 12953460897)) (node (lf 131407411962027) (lf 6493920523659648335884) (lf 131407411962027) (lf 131407411962027)) (lf 3416479))) (node (node (node (lf 1122439) (lf 16107266160) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 13422362682) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 1103500666028621846) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 7010555469509138186272) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 10201579544) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 9150620994035402981440) (lf 12819243183) (lf 12819243183)) (node (lf 123709622395033) (lf 1130511270018580522) (lf 123709622395033) (lf 123709622395033)) (lf 3211535)) (node (node (lf 10330573015638421438472) (lf 8633941012189639344172) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1499317) (lf 8634085150467459645526) (lf 1499317) (lf 1499317)) (node (lf 15772475619) (lf 666607517010395144) (lf 15772475619) (lf 15772475619)) (lf 3195205)) (node (node (lf 6375858207) (lf 123157516910650) (lf 6375858207) (lf 6375858207)) (node (lf 15369576645) (lf 1130514566271811592) (lf 15369576645) (lf 15369576645)) (node (lf 1941677) (lf 7010501415318493364236) (lf 1941677) (lf 1941677)) (lf 1080947482513244184)))) (node (node (node (node (lf 286739) (lf 1491079) (lf 286739) (lf 286739)) (node (lf 1008911880453062808) (lf 14631223386) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 44535120453641) (lf 1103478675124649996) (lf 44535120453641) (lf 44535120453641)) (node (lf 8855513644349823500462) (lf 7969714097152671875092) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1400971) (lf 1035953267681312868) (lf 1400971) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 1053962166686400570) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1103473178908606496) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 999890383050244134) (lf 2105533) (lf 2105533))) (node (node (lf 12013756563) (lf 7379508363183486566428) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 8855464086054305038408) (lf 12953460909) (lf 12953460909)) (node (lf 745501) (lf 1103512762401538096) (lf 745501) (lf 745501)) (lf 3244321)) (node (node (lf 50029725442067) (lf 9150620983040286703660) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685058221) (lf 1035951068054077536) (lf 12685058221) (lf 12685058221)) (node (lf 131407143526567) (lf 6494019600652427411464) (lf 131407143526567) (lf 131407143526567)) (lf 3457381))) (node (node (node (lf 1597587) (lf 123154362794042) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 119858982273114) (lf 1351717) (lf 1351717)) (node (lf 14497161352) (lf 1130496974890811412) (lf 14497161352) (lf 14497161352)) (node (lf 140753663541424) (lf 8191048005539336503318) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 139271) (lf 819754098428903448) (lf 139271) (lf 139271)) (node (lf 1351104630041640972) (lf 131949851967546) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804653084887) (lf 1130496975964553252) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162371) (lf 8781532989073698357310) (lf 3162371) (lf 3162371))) (node (node (lf 810733705035423876) (lf 864776898818342940) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12148170899) (lf 125358956118106) (lf 12148170899) (lf 12148170899)) (node (lf 1008928926708973774) (lf 16442327110) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440941)) (node (node (lf 2214830107) (lf 8265042163909842763828) (lf 2214830107) (lf 2214830107)) (node (lf 35738356162593) (lf 1117019159881777254) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121000009) (lf 999873890375745544) (lf 8121000009) (lf 8121000009)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 1117002667811340360) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 1117021362663129194) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634058124478159274122) (lf 1103472078725873686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056371) (lf 999881586957221910) (lf 2056371) (lf 2056371))) (node (node (lf 1695879) (lf 1116976278525132824) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 8265123235300205346880) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882073) (lf 137999849930790) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 1071978764487606342) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 100067101327404) (lf 1253401) (lf 1253401)) (node (lf 12819292327) (lf 136354877866086) (lf 12819292327) (lf 12819292327)) (node (lf 140752589668568) (lf 1130534363252768862) (lf 140752589668568) (lf 140752589668568)) (lf 3440955)) (node (node (lf 846764701413228684) (lf 8855464075059188760628) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4765294659) (lf 1103473177297993736) (lf 4765294659) (lf 4765294659)) (node (lf 9224444023324234301610) (lf 7453151215494289850380) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441023))) (node (node (node (lf 40133852209157) (lf 1106046) (lf 40133852209157) (lf 40133852209157)) (node (lf 11208532105) (lf 1117002666804314170) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 1130491477735243802) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 882793493264105504) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879456909) (lf 9150548914451132366872) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1053947874377547840) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867454570648) (lf 1130522265135022122) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326223)) (node (node (lf 119307280507029) (lf 9150485875051465343020) (lf 119307280507029) (lf 119307280507029)) (node (lf 2039991) (lf 1117010363788755030) (lf 2039991) (lf 2039991)) (node (lf 15772442787) (lf 675614715594063880) (lf 15772442787) (lf 15772442787)) (lf 3260743)) (node (node (lf 53328528777241) (lf 136351656640570) (lf 53328528777241) (lf 53328528777241)) (node (lf 1026930679425286276) (lf 1130522262853320712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574823) (lf 7010528436916257636364) (lf 69826572574823) (lf 69826572574823)) (lf 10470088732)))) (node (node (node (node (lf 1106053) (lf 119858982379610) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 15704965226) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 1130514566540247052) (lf 5436416069) (lf 5436416069)) (node (lf 1974385) (lf 747678906701889556) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 126452293746699) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 783720904639398026) (lf 1026943867054456890) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430134467) (lf 1103478676466827296) (lf 14430134467) (lf 14430134467)) (node (lf 1153058959936815292) (lf 7969849217236121141290) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 29138736029715) (lf 981884784794615836) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607917) (lf 9150620998433449492552) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690034775) (lf 1130514569895690302) (lf 53332690034775) (lf 53332690034775)) (lf 3227941)) (node (node (lf 85231410240267290920763402) (lf 1053936879261270060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 9150621013826612281444) (lf 1564735) (lf 1564735)) (node (lf 130857387704486) (lf 792708306576998408) (lf 130857387704486) (lf 130857387704486)) (lf 3309929))) (node (node (node (lf 872488965) (lf 131948912001031) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 1117015865104990304) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 1130507970007253012) (lf 58829979639883) (lf 58829979639883)) (node (lf 1666396739890462770) (lf 6125057705276382412822) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253959) (lf 8855247886883911794712) (lf 253959) (lf 253959)) (node (lf 95119232770189) (lf 8265042170506912530496) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804653068439) (lf 134701180829732) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227907) (lf 972881979022901310) (lf 3227907) (lf 3227907))) (node (node (lf 10256524826167014998022) (lf 123155772080156) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (node (lf 122610177982670) (lf 138003608223814) (lf 122610177982670) (lf 122610177982670)) (lf 3211569)) (node (node (lf 2214830093) (lf 123157382692916) (lf 2214830093) (lf 2214830093)) (node (lf 175926222913568) (lf 1117024657439916144) (lf 175926222913568) (lf 175926222913568)) (node (lf 1925227) (lf 999873890375827464) (lf 1925227) (lf 1925227)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 15033171975) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 136351656689784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15839346884) (lf 1103475377260806166) (lf 15839346884) (lf 15839346884)) (node (lf 9224480056518695862450) (lf 8191210137324945391642) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140957193) (lf 8265042148516679974936) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 9150566950839874437184) (lf 3154468903) (lf 3154468903)) (node (lf 66526426767385) (lf 137999850012710) (lf 66526426767385) (lf 66526426767385)) (lf 3326217)) (node (node (lf 18143619768329) (lf 1053942379906416684) (lf 18143619768329) (lf 18143619768329)) (node (lf 16577388711) (lf 15704506474) (lf 16577388711) (lf 16577388711)) (node (lf 140752589619360) (lf 6493884492663606050824) (lf 140752589619360) (lf 140752589619360)) (lf 3309887)) (node (node (lf 2214846487) (lf 8855491096656953032756) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1103478674856214536) (lf 15235326147) (lf 15235326147)) (node (lf 15906726117) (lf 8781316788803793485836) (lf 15906726117) (lf 15906726117)) (lf 123154362793995))) (node (node (node (lf 9740205143287027277830) (lf 1035945568885194763) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450149) (lf 15301640250) (lf 1450149) (lf 1450149)) (node (lf 14966972619) (lf 1103478676064174106) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 8191327234213792120864) (lf 2039929) (lf 2039929))) (node (node (lf 792721505079361672) (lf 8486529178191163850776) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1450033) (lf 119860189937736) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 1130507971886301232) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 10268893321) (lf 125355869110316) (lf 10268893321) (lf 10268893321)) (node (lf 1581209) (lf 9150612001129799385178) (lf 1581209) (lf 1581209)) (node (lf 6778560549) (lf 693629114103578632) (lf 6778560549) (lf 6778560549)) (lf 3195211)) (node (node (lf 87045020344130017658339344) (lf 981890284097585216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98530627489893313900199942) (lf 1103463281961631756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438291535) (lf 76971183226892) (lf 69826438291535) (lf 69826438291535)) (lf 1053936880133685292))))) (node (node (node (node (node (lf 90117) (lf 12080734260) (lf 90117) (lf 90117)) (node (lf 123705863938201) (lf 1080969475899916352) (lf 123705863938201) (lf 123705863938201)) (node (lf 1646665) (lf 1103469879031496716) (lf 1646665) (lf 1646665)) (node (lf 132507192090799) (lf 7969669061156398088212) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7379382255801213173892) (lf 119856096591962) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 1032250) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 1130514567479771162) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056427) (lf 882795691616272420) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 1035911485635477528) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 131954818023496) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610245066907) (lf 1130514568956166192) (lf 122610245066907) (lf 122610245066907)) (lf 3162395)) (node (node (lf 14563877013) (lf 8634058105779951190060) (lf 14563877013) (lf 14563877013)) (node (lf 34638576050203) (lf 8855491117547673960538) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099004218327990436) (lf 7969714090555602108424) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342673))) (node (node (node (lf 1138823) (lf 128655075131403) (lf 1138823) (lf 1138823)) (node (lf 11476967587) (lf 1117010367546851414) (lf 11476967587) (lf 11476967587)) (node (lf 5436416009) (lf 1130485979774369812) (lf 5436416009) (lf 5436416009)) (node (lf 1657386792661942320) (lf 7231979442191768993812) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 95118293082253) (lf 8043483061248158040088) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 1080990361923141690) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 134700912476192) (lf 1761367) (lf 1761367)) (node (lf 1720444884026638398) (lf 7969849220534656024624) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 86321931657363) (lf 100066028142620) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607889) (lf 125358687682646) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825364418639) (lf 134703328313412) (lf 69825364418639) (lf 69825364418639)) (lf 3309863)) (node (node (lf 85772310036618) (lf 1053942380443287604) (lf 85772310036618) (lf 85772310036618)) (node (lf 11732417495893935505438) (lf 1080989263351119972) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8121016421) (lf 882780298453483528) (lf 8121016421) (lf 8121016421)) (lf 3457387))) (node (node (node (lf 2483134469) (lf 981890277923356679) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 1117018064128245860) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 137998642053140) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007219) (lf 747680006884605974) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 12215058456) (lf 1187979) (lf 1187979)) (node (lf 6936768500368374268044) (lf 123158187999296) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1108007568553951382) (lf 1130534359360454692) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3350935) (lf 999906875724578884) (lf 3350935) (lf 3350935))) (node (node (lf 118207768879251) (lf 8265105201110486532124) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170901) (lf 126459138850916) (lf 12148170901) (lf 12148170901)) (node (lf 53332690018337) (lf 1130525565817438282) (lf 53332690018337) (lf 53332690018337)) (lf 3375413)) (node (node (lf 86322065875085) (lf 136351522422836) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744801) (lf 1103464381204840456) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407546245347) (lf 6051198665889813790732) (lf 131407546245347) (lf 131407546245347)) (lf 3539321))) (node (node (node (lf 188423) (lf 15435874315) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 1080969471201902650) (lf 12282355879) (lf 12282355879)) (node (lf 1695823) (lf 137998776188950) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 7231871362397781671968) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 128653061865496) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 8634103152771341254720) (lf 7449600047) (lf 7449600047)) (node (lf 136903762043081) (lf 1103478677137915946) (lf 136903762043081) (lf 136903762043081)) (lf 3293453)) (node (node (lf 48930482233353) (lf 981879282807029804) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322647) (lf 9150566962934502342742) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772459235) (lf 7010429355525432049672) (lf 15772459235) (lf 15772459235)) (lf 3473729)) (node (node (lf 6375596059) (lf 105565330604090) (lf 6375596059) (lf 6375596059)) (node (lf 13490495683) (lf 134699301781512) (lf 13490495683) (lf 13490495683)) (node (lf 16175177901) (lf 7969687071156861091852) (lf 16175177901) (lf 16175177901)) (lf 963853892201398296)))) (node (node (node (node (lf 155659) (lf 12214288395) (lf 155659) (lf 155659)) (node (lf 123708011454609) (lf 1117002670965456968) (lf 123708011454609) (lf 123708011454609)) (node (lf 40136939708425) (lf 1130494775330652172) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994799) (lf 7010483405318030360596) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 614411) (lf 1117015861950873696) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 117656200593466) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540187664) (lf 1130534358689366042) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056381) (lf 7969849215037097885734) (lf 2056381) (lf 2056381))) (node (node (lf 10403111059) (lf 1116976278928293912) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 981894678385999944) (lf 12953460911) (lf 12953460911)) (node (lf 1126021967331803290) (lf 1130522265537675312) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3293467)) (node (node (lf 7969714099905612644488) (lf 9150611975841031946284) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1414162721943142426) (lf 1080983765792981082) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7449927719) (lf 747672309632122888) (lf 7449927719) (lf 7449927719)) (lf 3277151))) (node (node (node (lf 1204363) (lf 1105978) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 1035947773277290586) (lf 12013887651) (lf 12013887651)) (node (lf 118760746287240) (lf 1130493676355878932) (lf 118760746287240) (lf 118760746287240)) (node (lf 1153054011731837104) (lf 81369229738004) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537246853) (lf 8043555118842196099096) (lf 10537246853) (lf 10537246853)) (node (lf 26941055082509) (lf 1117021358502264890) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 1103473179177041956) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952513) (lf 8191327243009885143088) (lf 17248952513) (lf 17248952513))) (node (node (lf 702645114753925252) (lf 8043645193033766928412) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959840803) (lf 136353804124246) (lf 3959840803) (lf 3959840803)) (node (lf 123710025195735) (lf 1130525565414785092) (lf 123710025195735) (lf 123710025195735)) (lf 3244331)) (node (node (lf 1286173) (lf 8633941016587685855284) (lf 1286173) (lf 1286173)) (node (lf 105565935550638) (lf 1053968765098475622) (lf 105565935550638) (lf 105565935550638)) (node (lf 8121016393) (lf 909801896486158344) (lf 8121016393) (lf 8121016393)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 13422878792) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 1117019163639873638) (lf 12148056197) (lf 12148056197)) (node (lf 15772246211) (lf 1130488178931875862) (lf 15772246211) (lf 15772246211)) (node (lf 2023603) (lf 882787995705966614) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1116992773347541016) (lf 1433739) (lf 1433739)) (node (lf 8707709974640019669132) (lf 136352327729216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348761) (lf 1130507971215212582) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 122052099571782) (lf 3514795) (lf 3514795))) (node (node (lf 963853893275631750) (lf 819754099771080748) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 15301853284) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 141302345490649) (lf 138003608223824) (lf 141302345490649) (lf 141302345490649)) (lf 3522869)) (node (node (lf 103914654638221) (lf 9150566944242804670516) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197630113) (lf 1130491476527284232) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407411765419) (lf 7010429357724455305228) (lf 131407411765419) (lf 131407411765419)) (lf 3359103))) (node (node (node (lf 1237127) (lf 16644104312) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 963880277192015930) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 1130525562327777302) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 855771895499833376) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 8043744270026546003992) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 1035933475868033088) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930329) (lf 138000118366250) (lf 136904298930329) (lf 136904298930329)) (lf 3244303)) (node (node (lf 88520954929301) (lf 109962706092076) (lf 88520954929301) (lf 88520954929301)) (node (lf 1581239) (lf 9150593984532266614870) (lf 1581239) (lf 1581239)) (node (lf 15504007363) (lf 7969660047360073564168) (lf 15504007363) (lf 15504007363)) (lf 3162439)) (node (node (lf 1318945) (lf 125356540198970) (lf 1318945) (lf 1318945)) (node (lf 13490495621) (lf 134699301863432) (lf 13490495621) (lf 13490495621)) (node (lf 1957999) (lf 738667309400621068) (lf 1957999) (lf 1957999)) (lf 1116976279532273688)))) (node (node (node (node (lf 548883) (lf 1490955) (lf 548883) (lf 548883)) (node (lf 1008911880453062800) (lf 15033876576) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5973286983) (lf 1130500272888872972) (lf 5973286983) (lf 5973286983)) (node (lf 1080995317913600174) (lf 6272631656766815633428) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1663115) (lf 1080989262411497483) (lf 1663115) (lf 1663115)) (node (lf 129204361732267) (lf 1080983764853276730) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107619411) (lf 1130494776672829472) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 8191327237512327004198) (lf 2007277) (lf 2007277))) (node (node (lf 14161240211) (lf 100066027585564) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 9150611991234194735176) (lf 11879686289) (lf 11879686289)) (node (lf 794653) (lf 1130534360165761072) (lf 794653) (lf 794653)) (lf 3277089)) (node (node (lf 50031738724379) (lf 1035922480751755308) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 9150639026026098540640) (lf 12685058205) (lf 12685058205)) (node (lf 135805726941351) (lf 765686708141637640) (lf 135805726941351) (lf 135805726941351)) (lf 3539301))) (node (node (node (lf 1597603) (lf 128649974464519) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 1026943872557416544) (lf 55528894275619) (lf 55528894275619)) (node (lf 118760746287240) (lf 1103478675661520916) (lf 118760746287240) (lf 118760746287240)) (node (lf 140753663525040) (lf 6125039690877872898070) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 253969) (lf 7379508360984463310872) (lf 253969) (lf 253969)) (node (lf 1351106279510409228) (lf 136347898544186) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122610110881943) (lf 1103478676735262756) (lf 122610110881943) (lf 122610110881943)) (node (lf 3187075) (lf 104458973921342) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 900805695837372444) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 131956025983066) (lf 12282388643) (lf 12282388643)) (node (lf 123160269373654) (lf 16844980294) (lf 123160269373654) (lf 123160269373654)) (lf 3457325)) (node (node (lf 15944730714125) (lf 8855337974269622157364) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 9150666053121420951658) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121098313) (lf 1071931485487415304) (lf 8121098313) (lf 8121098313)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 109960223506504) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 128655075295338) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906463941) (lf 1130493676490096662) (lf 15906463941) (lf 15906463941)) (node (lf 1859795) (lf 8191327228716233981974) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 105563317338136) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 8486484164185122619456) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769417) (lf 1103492970520854566) (lf 66526963769417) (lf 66526963769417)) (lf 3227913)) (node (node (lf 18143619768341) (lf 864791195556511788) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292311) (lf 15436071014) (lf 12819292311) (lf 12819292311)) (node (lf 123709958062240) (lf 5460866824533992112136) (lf 123709958062240) (lf 123709958062240)) (lf 3473723)) (node (node (lf 846763051944411276) (lf 9150611980239078457396) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 1130494775062216712) (lf 5033746499) (lf 5033746499)) (node (lf 9224435015574619766954) (lf 666609716033650700) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3539327))) (node (node (node (lf 9739988966106397196292) (lf 1008923973335646294) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450151) (lf 14362001466) (lf 1450151) (lf 1450151)) (node (lf 6375989319) (lf 1130493676758532122) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 87966299504672) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715081) (lf 8265123213309972791320) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 1080969472141819968) (lf 12819226791) (lf 12819226791)) (node (lf 1117012018962432152) (lf 1130525563669954602) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3178773)) (node (node (lf 88520954929289) (lf 117659287601196) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581237) (lf 8486511200076538052698) (lf 1581237) (lf 1581237)) (node (lf 8634112179769926238370) (lf 675614716265152520) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293511)) (node (node (lf 53330676293661) (lf 12214845498) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151028807) (lf 1130525561388253192) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324327) (lf 765688907164893196) (lf 69826438324327) (lf 69826438324327)) (lf 10470121500)))) (node (node (node (node (lf 1138821) (lf 123157516910599) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 16107618416) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 134699570298892) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211025) (lf 747678907372978196) (lf 7584211025) (lf 7584211025))) (node (node (lf 9887652990688889487364) (lf 128651317035019) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 1035951066443415610) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 1130500274231050272) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 882798990822244394) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 29139004497941) (lf 1008906382558887964) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833297) (lf 9150666034429723279432) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825498701915) (lf 138001460625470) (lf 69825498701915) (lf 69825498701915)) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 9150666019036560490540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244511) (lf 1035953267077333092) (lf 35738356244511) (lf 35738356244511)) (node (lf 135255434215590) (lf 855758700689211400) (lf 135255434215590) (lf 135255434215590)) (lf 3342697))) (node (node (node (lf 1409359877) (lf 131948912001035) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 123157517156448) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829979607107) (lf 134700107087892) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 6272631657866327261206) (lf 2023669) (lf 2023669))) (node (node (lf 385055) (lf 9150395792063801491480) (lf 385055) (lf 385055)) (node (lf 103915728511141) (lf 8412616123096857378880) (lf 103915728511141) (lf 103915728511141)) (node (lf 1108007568621101266) (lf 1130514568150859812) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3252619) (lf 1071961172301447230) (lf 3252619) (lf 3252619))) (node (node (lf 84023517438318590189256710) (lf 125354795368476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856932) (lf 126458870415456) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843297) (lf 134706147213382) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 1946329101) (lf 125356405981236) (lf 1946329101) (lf 1946329101)) (node (lf 106115691421857) (lf 1103458883646619656) (lf 106115691421857) (lf 106115691421857)) (node (lf 61030076604459) (lf 8191327221019652587528) (lf 61030076604459) (lf 61030076604459)) (lf 3408249))) (node (node (node (lf 13221798021) (lf 15033491552) (lf 13221798021) (lf 13221798021)) (node (lf 1324114368157466630) (lf 963875879145439290) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13557596300) (lf 1130496975025029142) (lf 13557596300) (lf 13557596300)) (node (lf 2040053) (lf 882790194729222170) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 117657945423896) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 981890280339488832) (lf 4228243499) (lf 4228243499)) (node (lf 12691900407449987383320) (lf 1130522264866586662) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3178765)) (node (node (lf 48930482233367) (lf 1116992774689718316) (lf 48930482233367) (lf 48930482233367)) (node (lf 16577388695) (lf 136355548954736) (lf 16577388695) (lf 16577388695)) (node (lf 6913040483) (lf 630578719320277000) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 4228128799) (lf 9150639001836842729524) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 1130500272620437512) (lf 14161633475) (lf 14161633475)) (node (lf 1941739) (lf 6051207673089068548108) (lf 1941739) (lf 1941739)) (lf 774702707851493400))) (node (node (node (lf 13490004101) (lf 1008926172627337306) (lf 13490004101) (lf 13490004101)) (node (lf 11879620745) (lf 15435874362) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 1130500273828397082) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 7010528450110397169700) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 8855464059666025971736) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 123158724870216) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376087579) (lf 1130511270421233712) (lf 6376087579) (lf 6376087579)) (lf 3277079)) (node (node (lf 119307280507017) (lf 131952938975276) (lf 119307280507017) (lf 119307280507017)) (node (lf 2040001) (lf 8634112174264247173210) (lf 2040001) (lf 2040001)) (node (lf 1603336999258325028) (lf 693629114774667272) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342667)) (node (node (lf 87046200935750735069642768) (lf 1008911881861857344) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217785703672605851654) (lf 1130484879725854732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 8191327223218675843084) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 94566456066055))))) (node (node (node (node (node (lf 155653) (lf 963869285364187188) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 1116998272918945856) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453701) (lf 1130491476795719692) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058063) (lf 7010456383720266088468) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 106507) (lf 1026943869403299936) (lf 106507) (lf 106507)) (node (lf 32438747504683) (lf 981902372551442490) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192777) (lf 137999044706330) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056411) (lf 882795692287361060) (lf 2056411) (lf 2056411))) (node (node (lf 10403094675) (lf 8855491081263790243864) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333661712) (lf 136352864600136) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122610245001371) (lf 134701986218032) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 10805780617) (lf 9150566939844758159404) (lf 10805780617) (lf 10805780617)) (node (lf 1414164371814629418) (lf 9150639022727563657306) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099008066820014244) (lf 6272631650169745866760) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359063))) (node (node (node (lf 1204359) (lf 131953610063883) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 117659959017558) (lf 12013838499) (lf 12013838499)) (node (lf 5973286921) (lf 1103469879568367636) (lf 5973286921) (lf 5973286921)) (node (lf 132507192107185) (lf 855765298430066708) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10537279629) (lf 8264843990133075312664) (lf 10537279629) (lf 10537279629)) (node (lf 26941055131685) (lf 1117019159478976570) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 137999447359520) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018097) (lf 882802289357127728) (lf 17249018097) (lf 17249018097))) (node (node (lf 99516339626131) (lf 900805692213379100) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 126458199326806) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 105784551419033653416149022) (lf 138001863196740) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326247)) (node (node (lf 119857237680266) (lf 1116992775226589236) (lf 119857237680266) (lf 119857237680266)) (node (lf 105565935550638) (lf 1117018060370149476) (lf 105565935550638) (lf 105565935550638)) (node (lf 6913040457) (lf 7453367386077380771848) (lf 6913040457) (lf 6913040457)) (lf 3539307))) (node (node (node (lf 2483200005) (lf 1053947873035026443) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 125356540412004) (lf 12148121765) (lf 12148121765)) (node (lf 14698537163) (lf 1130525562193559572) (lf 14698537163) (lf 14698537163)) (node (lf 2056439) (lf 6494019608349008805910) (lf 2056439) (lf 2056439))) (node (node (lf 1187975) (lf 1026920780799967256) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 125357211287616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1777753) (lf 1130496976098770982) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 909834882237677636) (lf 3416479) (lf 3416479))) (node (node (lf 118209782161559) (lf 9150548916650155622428) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058197) (lf 128658162139236) (lf 12685058197) (lf 12685058197)) (node (lf 53332689952801) (lf 1130534361910591562) (lf 53332689952801) (lf 53332689952801)) (lf 3391797)) (node (node (lf 103914386186381) (lf 12080627764) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559201) (lf 1130485978969063432) (lf 12953559201) (lf 12953559201)) (node (lf 130307900137643) (lf 6124985642184786214924) (lf 130307900137643) (lf 130307900137643)) (lf 3187075))) (node (node (node (lf 319495) (lf 16107044871) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 1116998268757737530) (lf 15503581351) (lf 15503581351)) (node (lf 5436465227) (lf 1130514567211335702) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 747685503771656224) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 131951596797976) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 8634112159970596012096) (lf 11879702699) (lf 11879702699)) (node (lf 119311441666201) (lf 1130500274902138922) (lf 119311441666201) (lf 119311441666201)) (lf 3326221)) (node (node (lf 10330573015638421454868) (lf 1053936877918699564) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 135801968320663) (lf 981902374967394390) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369789635) (lf 7231790284410349322248) (lf 15369789635) (lf 15369789635)) (lf 3522881)) (node (node (lf 4228112407) (lf 1491002) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 137997836664840) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941733) (lf 7010483400919983849484) (lf 1941733) (lf 1941733)) (lf 1008889888475185176)))) (node (node (node (node (lf 286731) (lf 105565330604043) (lf 286731) (lf 286731)) (node (lf 864779649611399312) (lf 109963377623112) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 48933703852103) (lf 1103475376589717516) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080995317913796814) (lf 720657308937617428) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1155211) (lf 123154363039840) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 1008926169741606970) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078771728) (lf 1103472079396962336) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2105589) (lf 91264834388006) (lf 2105589) (lf 2105589))) (node (node (lf 12013723795) (lf 7379472334386467536924) (lf 12013723795) (lf 12013723795)) (node (lf 16174686383) (lf 9150593976835685220424) (lf 16174686383) (lf 16174686383)) (node (lf 1126020317460381850) (lf 1103503966308384816) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178785)) (node (node (lf 1269787) (lf 8634112148975479734316) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 1117012562812010586) (lf 12953559213) (lf 12953559213)) (node (lf 6912794663) (lf 747672310303211528) (lf 6912794663) (lf 6912794663)) (lf 3293535))) (node (node (node (lf 1597579) (lf 117656804573242) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 1080983769551077466) (lf 15235113123) (lf 15235113123)) (node (lf 13490487432) (lf 1103473178103300116) (lf 13490487432) (lf 13490487432)) (node (lf 132507124990128) (lf 972858889278717972) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11611119757) (lf 9150359763266782461976) (lf 11611119757) (lf 11611119757)) (node (lf 1351106279510458404) (lf 128651317035066) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 103367511432038939215151174) (lf 1130494776941264932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248821441) (lf 882809985267433534) (lf 17248821441) (lf 17248821441))) (node (node (lf 810733705035423890) (lf 8633941003393546321948) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3959840787) (lf 14362329174) (lf 3959840787) (lf 3959840787)) (node (lf 123710025162959) (lf 1130534361507938372) (lf 123710025162959) (lf 123710025162959)) (lf 3309867)) (node (node (lf 18143888236565) (lf 9150449850652492824628) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819284142) (lf 9150666050922397696102) (lf 12819284142) (lf 12819284142)) (node (lf 8121098341) (lf 74772159971336) (lf 8121098341) (lf 8121098341)) (lf 3309935))) (node (node (node (lf 11074084997) (lf 963880280480464968) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 126456052039782) (lf 15369412773) (lf 15369412773)) (node (lf 15772377291) (lf 1103469879702585366) (lf 15772377291) (lf 15772377291)) (node (lf 2056419) (lf 82468741365782) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 100065759707160) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488437388) (lf 12885934144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882121) (lf 1130511269750145062) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 999917870841004102) (lf 3383707) (lf 3383707))) (node (node (lf 963870386017198214) (lf 9150395803058917769260) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12282388647) (lf 128658296356966) (lf 12282388647) (lf 12282388647)) (node (lf 123710025179297) (lf 138004682096720) (lf 123710025179297) (lf 123710025179297)) (lf 3359035)) (node (node (lf 720662262378037388) (lf 981883683269722164) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933595480224) (lf 1103472077786349576) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9224444023324234498250) (lf 7231790286609372577804) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3383707))) (node (node (node (lf 1368199) (lf 16643981323) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 981894675969933370) (lf 11879637157) (lf 11879637157)) (node (lf 5302214727) (lf 1130534358420930582) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 8781505950983259668512) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 8265105198911463276568) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 8855491103254022799424) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867454570696) (lf 1130514568553513002) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3260687)) (node (node (lf 84122774184073) (lf 8486403088396713525292) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953510041) (lf 1035945570495938646) (lf 12953510041) (lf 12953510041)) (node (lf 15504007331) (lf 8191020976244990836744) (lf 15504007331) (lf 15504007331)) (lf 3211591)) (node (node (lf 35736342749209) (lf 126456051843130) (lf 35736342749209) (lf 35736342749209)) (node (lf 125907571875973) (lf 137997836746760) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856929895) (lf 747674508655378444) (lf 62129856929895) (lf 62129856929895)) (lf 864776894657298439)))) (node (node (node (node (lf 548899) (lf 1491083) (lf 548899) (lf 548899)) (node (lf 1008911880453030032) (lf 15302312036) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 48933166964745) (lf 1130507969470382092) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080995317645164718) (lf 6493992585651732906004) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1155085) (lf 1080990361923141643) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 1117012562409111610) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151171) (lf 1103475377931894816) (lf 5839151171) (lf 5839151171)) (node (lf 2007229) (lf 7010555475006696325162) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 864791194482769948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 1026930674659786824) (lf 16174686381) (lf 16174686381)) (node (lf 191321466421276) (lf 134702925660222) (lf 191321466421276) (lf 191321466421276)) (lf 3178789)) (node (node (lf 50031738740763) (lf 8855491092258906521644) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 1117015861346893920) (lf 12684992669) (lf 12684992669)) (node (lf 135255904018658) (lf 765686708812726280) (lf 135255904018658) (lf 135255904018658)) (lf 3178857))) (node (node (node (lf 7158066364012550996100) (lf 128649974464523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 1035951071812173920) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1130500273425743892) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 720658408449245206) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 8412526029114077249560) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 109964048269376) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804250415255) (lf 1130500274499485732) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 972881979022819390) (lf 3195139) (lf 3195139))) (node (node (lf 47830433718291) (lf 117658213859356) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388627) (lf 136354072559706) (lf 12282388627) (lf 12282388627)) (node (lf 123160269373646) (lf 138003205521478) (lf 123160269373646) (lf 123160269373646)) (lf 3522861)) (node (node (lf 18143888187405) (lf 117659824472116) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028256) (lf 1080992561886003306) (lf 175926223028256) (lf 175926223028256)) (node (lf 1621357445350457416) (lf 909801896888844296) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3391859))) (node (node (node (lf 13221601413) (lf 14362402902) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 1117024661198012528) (lf 1368103) (lf 1368103)) (node (lf 13624713357) (lf 1103473178237517846) (lf 13624713357) (lf 13624713357)) (node (lf 1859763) (lf 7010483408616565243930) (lf 1859763) (lf 1859763))) (node (node (lf 927837190414745734) (lf 109961363914776) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 4228259887) (lf 8634058116775067467840) (lf 4228259887) (lf 4228259887)) (node (lf 53332287234073) (lf 1130514568285077542) (lf 53332287234073) (lf 53332287234073)) (lf 3260681)) (node (node (lf 13745439023113) (lf 12215222316) (lf 13745439023113) (lf 13745439023113)) (node (lf 16577454263) (lf 131957099724906) (lf 16577454263) (lf 16577454263)) (node (lf 1153045214564909216) (lf 6051162634893771505672) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522875)) (node (node (lf 846764701413179532) (lf 8855473082258443518004) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624713411) (lf 1103475376321282056) (lf 13624713411) (lf 13624713411)) (node (lf 9224444022773874507946) (lf 7969660049559096819724) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 83571943604235))) (node (node (node (lf 79791760533807327459983364) (lf 1008923970718318603) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637129) (lf 14630469690) (lf 11879637129) (lf 11879637129)) (node (lf 7449731143) (lf 1130494776270176282) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 999887084515278880) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456905) (lf 9150566928849641881624) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 1116998269160849472) (lf 16040452263) (lf 16040452263)) (node (lf 9150593986187843141784) (lf 1130534359763107882) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3195157)) (node (node (lf 10805780631) (lf 119858310889516) (lf 10805780631) (lf 10805780631)) (node (lf 1482905) (lf 9150593986731289870426) (lf 1482905) (lf 1482905)) (node (lf 1876069) (lf 7969669054559328321544) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 35736342700049) (lf 900825490804768832) (lf 35736342700049) (lf 35736342700049)) (node (lf 56630687899719) (lf 1103512759717183496) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833871) (lf 7010555458514021908492) (lf 61030076833871) (lf 61030076833871)) (lf 981879282806915079)))) (node (node (node (node (lf 1204357) (lf 123157517230176) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 16644489336) (lf 2886000675) (lf 2886000675)) (node (lf 4899512329) (lf 137998105182220) (lf 4899512329) (lf 4899512329)) (node (lf 7584210993) (lf 8191102047635353419796) (lf 7584210993) (lf 7584210993))) (node (node (lf 9887652997286160605194) (lf 128652189614186) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1053937981860438154) (lf 1117015860944044090) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698569923) (lf 1130507970812559392) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640414) (lf 93463857643562) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 29138736029701) (lf 1026920781068402716) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953460881) (lf 1117002667207360584) (lf 12953460881) (lf 12953460881)) (node (lf 69825498701911) (lf 1130522266477199422) (lf 69825498701911) (lf 69825498701911)) (lf 3211559)) (node (node (lf 85232590957989897477251082) (lf 1080958477025542188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956091) (lf 8855491123045232099428) (lf 69823350956091) (lf 69823350956091)) (node (lf 135255904018598) (lf 855758701360300040) (lf 135255904018598) (lf 135255904018598)) (lf 3359083))) (node (node (node (lf 2483101701) (lf 8456192011) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 1035953270835429476) (lf 11611185315) (lf 11611185315)) (node (lf 12175256455500754599946) (lf 137998641971220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056437) (lf 6493992586751244533782) (lf 2056437) (lf 2056437))) (node (node (lf 647199) (lf 100065759150104) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 8486403099391829803072) (lf 97318390243469) (lf 97318390243469)) (node (lf 999917878962176150) (lf 134701180911652) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3285391) (lf 8191327250706466537534) (lf 3285391) (lf 3285391))) (node (node (lf 10256777027746147745798) (lf 131951865233436) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 169328347856916) (lf 131956428636256) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510338129) (lf 138004682096710) (lf 6510338129) (lf 6510338129)) (lf 3260721)) (node (node (lf 88521223397525) (lf 126455917625396) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575601) (lf 1130480481410842632) (lf 12953575601) (lf 12953575601)) (node (lf 1630363545429098570) (lf 5534689831825006821388) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 15033171979) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324114368627269638) (lf 981890277923356730) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15839346828) (lf 1103478675795738646) (lf 15839346828) (lf 15839346828)) (node (lf 2007269) (lf 84667764621338) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 123155503644696) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 8486511185782886891584) (lf 7449468971) (lf 7449468971)) (node (lf 123709622509769) (lf 1130525563401519142) (lf 123709622509769) (lf 123709622509769)) (lf 3195149)) (node (node (lf 48929945346057) (lf 100067101884460) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 16107159664) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181475939) (lf 630578719991365640) (lf 7181475939) (lf 7181475939)) (lf 3375425)) (node (node (lf 6375612447) (lf 1053941277307781172) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 1103486371437723656) (lf 15235375299) (lf 15235375299)) (node (lf 15906726061) (lf 6272568601973985820684) (lf 15906726061) (lf 15906726061)) (lf 900803497418096664))) (node (node (node (lf 10268844169) (lf 1035947770123173978) (lf 10268844169) (lf 10268844169)) (node (lf 1351817) (lf 15704342586) (lf 1351817) (lf 1351817)) (node (lf 16040845519) (lf 1130507970409906202) (lf 16040845519) (lf 16040845519)) (node (lf 16712130777) (lf 765702101304426532) (lf 16712130777) (lf 16712130777))) (node (node (lf 1543675923) (lf 9150611964845915668504) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 125357748158536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107521051) (lf 134701986136112) (lf 6107521051) (lf 6107521051)) (lf 3293463)) (node (node (lf 14563877015) (lf 136350985551916) (lf 14563877015) (lf 14563877015)) (node (lf 2039961) (lf 8855473103149164445786) (lf 2039961) (lf 2039961)) (node (lf 125909316706469) (lf 6125039683181291503624) (lf 125909316706469) (lf 125909316706469)) (lf 3178833)) (node (node (lf 87046201075363972919820304) (lf 1026926280371372096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821732469624815622) (lf 1130485979237498892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110621361578709332567638062) (lf 6124994653782087483412) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 94567329153068))))) (node (node (node (node (node (lf 286725) (lf 1008905281637974068) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 105565331112000) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964805) (lf 1103472078054785036) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192058031) (lf 7969687075554907602964) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 221195) (lf 1035951068658057312) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 1008923970718318650) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750363153) (lf 1130522264061280282) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105595) (lf 90165322760228) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 9150638986443679940632) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 13422805064) (lf 11879702701) (lf 11879702701)) (node (lf 1126021967331868874) (lf 138000521101360) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3244315)) (node (node (lf 119307817394313) (lf 981879285223211052) (lf 119307817394313) (lf 119307817394313)) (node (lf 1414164371814629402) (lf 1053962168028708954) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 6493992579054663139336) (lf 1892455) (lf 1892455)) (lf 3277145))) (node (node (node (lf 1335431) (lf 12214919294) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 1008926175513018458) (lf 15235063971) (lf 15235063971)) (node (lf 119310502109321) (lf 1130491477332590612) (lf 119310502109321) (lf 119310502109321)) (node (lf 141303419363505) (lf 7969849205141493235732) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11611021453) (lf 7084324427007554584600) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131661) (lf 126452293746746) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 1130525562998865952) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018081) (lf 96762392526896) (lf 17249018081) (lf 17249018081))) (node (node (lf 86321931657349) (lf 1116978477548388380) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 128657222615126) (lf 1466419) (lf 1466419)) (node (lf 105785658228184424664121374) (lf 138001863278660) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162411)) (node (node (lf 981870491076804746) (lf 1053941275965210676) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12886466742) (lf 8855491124144743727206) (lf 12886466742) (lf 12886466742)) (node (lf 8121098343) (lf 882780299124572168) (lf 8121098343) (lf 8121098343)) (lf 3162479))) (node (node (node (lf 4630683653) (lf 1053947875249963072) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 1053968768856572006) (lf 11611185285) (lf 11611185285)) (node (lf 15772278987) (lf 1130534358286712852) (lf 15772278987) (lf 15772278987)) (node (lf 2023651) (lf 8191210135125922136086) (lf 2023651) (lf 2023651))) (node (node (lf 1433745) (lf 1035927980054724632) (lf 1433745) (lf 1433745)) (node (lf 8707655931444491223180) (lf 126456722931776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348809) (lf 1103478676869480486) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 999906875724660804) (lf 3449251) (lf 3449251))) (node (node (lf 118209782145171) (lf 8855473069064303984668) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148056213) (lf 131956697071716) (lf 12148056213) (lf 12148056213)) (node (lf 6510223393) (lf 134704670638160) (lf 6510223393) (lf 6510223393)) (lf 3424565)) (node (node (lf 88521223348365) (lf 8043744285419708792884) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557105825) (lf 1130488177992351752) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407411962059) (lf 6272559594774731063308) (lf 131407411962059) (lf 131407411962059)) (lf 3219847))) (node (node (node (lf 581639) (lf 16107044875) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 105561572507706) (lf 15503646887) (lf 15503646887)) (node (lf 5436465223) (lf 137998776270870) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 747685504442744864) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 136349643374616) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 8855473088855513284672) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930377) (lf 1130507971483648042) (lf 136904298930377) (lf 136904298930377)) (lf 3162383)) (node (node (lf 10330573015638421454856) (lf 94566456180780) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653868811560468630) (lf 8412724221582542372950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 666607516339306504) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 6375596055) (lf 119858981978170) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 1103492968507588616) (lf 15369543875) (lf 15369543875)) (node (lf 15906676909) (lf 7969714092754625363980) (lf 15906676909) (lf 15906676909)) (lf 1035911486239457304)))) (node (node (node (node (lf 548875) (lf 109963377696840) (lf 548875) (lf 548875)) (node (lf 1008894837687255184) (lf 14362787926) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5436416071) (lf 1130496974353940492) (lf 5436416071) (lf 5436416071)) (node (lf 1080995317913796782) (lf 720657309608706068) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269899) (lf 123154631475296) (lf 1269899) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 1035947767908483130) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901350691461298454544) (lf 1130493677161185312) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105581) (lf 999890383050162214) (lf 2105581) (lf 2105581))) (node (node (lf 14161207443) (lf 8043555121041219354652) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607919) (lf 8486529204579442917448) (lf 132504104607919) (lf 132504104607919)) (node (lf 794715) (lf 1130525564072607792) (lf 794715) (lf 794715)) (lf 3211553)) (node (node (lf 32437673631771) (lf 8855473077860397006892) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559197) (lf 9150621011627589025888) (lf 12953559197) (lf 12953559197)) (node (lf 61029808136231) (lf 8191102041038283653128) (lf 61029808136231) (lf 61029808136231)) (lf 3318163))) (node (node (node (lf 1335443) (lf 119856096297018) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1117012566570106970) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118760746287240) (lf 1130494775867523092) (lf 118760746287240) (lf 118760746287240)) (node (lf 1153054011731837104) (lf 7010456384819777716246) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 6346382602072256233604) (lf 774702707247513624) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510458380) (lf 1117024657037197370) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311441748119) (lf 1103475378200330276) (lf 119311441748119) (lf 119311441748119)) (node (lf 1157561459784024256) (lf 882809985938522174) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 810731505810817156) (lf 9150449837458353291292) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 123159932829786) (lf 12148170915) (lf 12148170915)) (node (lf 122610245099727) (lf 138002265882694) (lf 122610245099727) (lf 122610245099727)) (lf 3391789)) (node (node (lf 18143888236557) (lf 109963242962996) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 1080990362862747750) (lf 1581121) (lf 1581121)) (node (lf 7584129097) (lf 972852292208869384) (lf 7584129097) (lf 7584129097)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 1008916276754251848) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 1080992565644099690) (lf 15369281669) (lf 15369281669)) (node (lf 129207314800843) (lf 1130491477466808342) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056403) (lf 999881586957139990) (lf 2056403) (lf 2056403))) (node (node (lf 1433735) (lf 10201022488) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 8043744292016778559552) (lf 1433647) (lf 1433647)) (node (lf 48934106505241) (lf 134701315047462) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 1071975465952673862) (lf 3178761) (lf 3178761))) (node (node (lf 963870385950048390) (lf 810742499382820908) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12282388631) (lf 131956831289446) (lf 12282388631) (lf 12282388631)) (node (lf 141302345441441) (lf 1130534362850115672) (lf 141302345441441) (lf 141302345441441)) (lf 3391803)) (node (node (lf 846764701413228692) (lf 8486529193584326639668) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1597507) (lf 1130493675550572552) (lf 1597507) (lf 1597507)) (node (lf 9224444023324234498218) (lf 666609715362562060) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3408255))) (node (node (node (lf 1122313) (lf 16644137080) (lf 1122313) (lf 1122313)) (node (lf 1368229) (lf 1035937872303685690) (lf 1368229) (lf 1368229)) (node (lf 6375989323) (lf 1103469879971020826) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 882793492593016864) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 8412679151501408124952) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 9150639008433912496192) (lf 12819226795) (lf 12819226795)) (node (lf 1008925627905540248) (lf 138000118448170) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293455)) (node (node (lf 10268893333) (lf 8855337969871575646252) (lf 10268893333) (lf 10268893333)) (node (lf 1499289) (lf 1080981566769725526) (lf 1499289) (lf 1499289)) (node (lf 15772442819) (lf 6124994647185017716744) (lf 15772442819) (lf 15772442819)) (lf 3227975)) (node (node (lf 35736342732825) (lf 128655075131450) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543813) (lf 1103500665089097736) (lf 15369543813) (lf 15369543813)) (node (lf 69826572574827) (lf 8191102043237306908684) (lf 69826572574827) (lf 69826572574827)) (lf 900805696709787676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117659959091286) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 15436529766) (lf 1335331) (lf 1335331)) (node (lf 4899528713) (lf 137998105100300) (lf 4899528713) (lf 4899528713)) (node (lf 1076488969238724782) (lf 738671708118220820) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 80999653353768227677749252) (lf 1117019160485757030) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361715875) (lf 119855223881786) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698602707) (lf 1130496975696117792) (lf 14698602707) (lf 14698602707)) (node (lf 1941693) (lf 792726997603581994) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 12215091228) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 8855473093253559795784) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826911) (lf 138001460543550) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 50031738707987) (lf 9150638997438796218412) (lf 50031738707987) (lf 50031738707987)) (node (lf 864795044384964764) (lf 8855473108646722584676) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1108016365720846502) (lf 792708305905909768) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211625))) (node (node (node (lf 1089541) (lf 128652189450298) (lf 1089541) (lf 1089541)) (node (lf 10773132750418740527108) (lf 1053965470321688672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829174300739) (lf 1103486372243030036) (lf 58829174300739) (lf 58829174300739)) (node (lf 974899) (lf 7969714098252183502870) (lf 974899) (lf 974899))) (node (node (lf 253963) (lf 8486313005409049673752) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 8043681241621995257920) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976631447) (lf 1130507971080994852) (lf 122609976631447) (lf 122609976631447)) (node (lf 3219847) (lf 7969903271426765963326) (lf 3219847) (lf 3219847))) (node (node (lf 47830836387863) (lf 119857237147676) (lf 47830836387863) (lf 47830836387863)) (node (lf 819754100241744018) (lf 14630764634) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123160269340878) (lf 134705073340486) (lf 123160269340878) (lf 123160269340878)) (lf 3178801)) (node (node (lf 2214830101) (lf 119858847760436) (lf 2214830101) (lf 2214830101)) (node (lf 1441187619047604256) (lf 1117021358905032810) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1621361844068073544) (lf 972852292208951304) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 14362435670) (lf 11074183301) (lf 11074183301)) (node (lf 1324083581831888902) (lf 131953610178672) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 15906414733) (lf 1130494776001740822) (lf 15906414733) (lf 15906414733)) (node (lf 1728691) (lf 7969714100451206758426) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 7896107267041817853976) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 8855419045659984740416) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769369) (lf 134701315129382) (lf 66526963769369) (lf 66526963769369)) (lf 3293449)) (node (node (lf 48929945346069) (lf 981884785868357676) (lf 48929945346069) (lf 48929945346069)) (node (lf 12282290327) (lf 136355146301546) (lf 12282290327) (lf 12282290327)) (node (lf 140752589668512) (lf 6272523563778688778248) (lf 140752589668512) (lf 140752589668512)) (lf 3277119)) (node (node (lf 2214846491) (lf 9150620987438333214772) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 1130496974085505032) (lf 14161584323) (lf 14161584323)) (node (lf 16175177963) (lf 8191020978444014092300) (lf 16175177963) (lf 16175177963)) (lf 1105931))) (node (node (node (lf 9740205138888510980100) (lf 1035945571099918422) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368201) (lf 15033172026) (lf 1368201) (lf 1368201)) (node (lf 7449862223) (lf 1130496975293464602) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 999887084515360800) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879587985) (lf 981868290106933272) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 117661166649416) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867454455960) (lf 1103486374122078256) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3162391)) (node (node (lf 119307817394327) (lf 123156845821996) (lf 119307817394327) (lf 119307817394327)) (node (lf 2039989) (lf 8855464095949909688410) (lf 2039989) (lf 2039989)) (node (lf 6778806309) (lf 7231817306008113594376) (lf 6778806309) (lf 6778806309)) (lf 3162443)) (node (node (lf 53330676293657) (lf 12886392896) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687883331) (lf 1130534357481406472) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438324303) (lf 792710504929165324) (lf 69826438324303) (lf 69826438324303)) (lf 981879286095626284)))) (node (node (node (node (lf 1335429) (lf 123157516910603) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 1491070) (lf 3422871587) (lf 3422871587)) (node (lf 5973352521) (lf 1130534357749841932) (lf 5973352521) (lf 5973352521)) (node (lf 62129856716849) (lf 6494019607249497178132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887652997285959254020) (lf 131949851967495) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1053936882281627786) (lf 1053967664244621370) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698569875) (lf 137999447277600) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640382) (lf 8191327239711350259754) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 83417800140907063963435012) (lf 1035927980323160092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174817457) (lf 119861129461846) (lf 16174817457) (lf 16174817457)) (node (lf 53332690001951) (lf 1130525565012131902) (lf 53332690001951) (lf 53332690001951)) (lf 3227943)) (node (node (lf 85232590957989897410068490) (lf 1116987274044571692) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705583) (lf 1053967665586847844) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108016365720846502) (lf 7969849198544423469064) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391851))) (node (node (node (lf 4630585349) (lf 900825487650652224) (lf 4630585349) (lf 4630585349)) (node (lf 12148056227) (lf 1053967669344944228) (lf 12148056227) (lf 12148056227)) (node (lf 12175328513094792527882) (lf 1130514567077117972) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007267) (lf 738672806958759958) (lf 2007267) (lf 2007267))) (node (node (lf 647215) (lf 864791194214334488) (lf 647215) (lf 647215)) (node (lf 103915728511117) (lf 117660629778496) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108004270019068054) (lf 137999715794980) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293443) (lf 8781650082664010203198) (lf 3293443) (lf 3293443))) (node (node (lf 10256777031044682629126) (lf 136349911810076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 169328347742228) (lf 136354475212896) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338081) (lf 134703731048522) (lf 6510338081) (lf 6510338081)) (lf 3309873)) (node (node (lf 88521223397517) (lf 128654940913716) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575585) (lf 1103463281693196296) (lf 12953575585) (lf 12953575585)) (node (lf 1630363545429098538) (lf 5682263784414951669772) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3449251))) (node (node (node (lf 1105927) (lf 15301959780) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 1008911876090232890) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129755929673868) (lf 1130500273559961622) (lf 129755929673868) (lf 129755929673868)) (node (lf 2007221) (lf 8191327230915257237530) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 125354526933016) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 9150593972437638709312) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930391) (lf 1103512761730449446) (lf 136904298930391) (lf 136904298930391)) (lf 3244301)) (node (node (lf 18143619751945) (lf 864785690750566444) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 16644030584) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181492323) (lf 5903624711100845686792) (lf 7181492323) (lf 7181492323)) (lf 3408193)) (node (node (lf 2080595991) (lf 9150666023434607001652) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 1130507969201946632) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 6493929530858903093260) (lf 16175177957) (lf 16175177957)) (lf 10201653272))) (node (node (node (lf 13490069641) (lf 1035947767908483083) (lf 13490069641) (lf 13490069641)) (node (lf 1450121) (lf 16107044922) (lf 1450121) (lf 1450121)) (node (lf 130856783569098) (lf 1130511268944838682) (lf 130856783569098) (lf 130856783569098)) (node (lf 17249018073) (lf 7010555471708161441828) (lf 17249018073) (lf 17249018073))) (node (node (lf 1812111379) (lf 1026904286380720152) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 126457259802696) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909840411) (lf 138000521019440) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 88520954912905) (lf 8265105209906579554348) (lf 88520954912905) (lf 88520954912905)) (node (lf 1116998272919437464) (lf 9150621008329054142554) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1099008066820260036) (lf 720650711867850760) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211601)) (node (node (lf 87046201075363972919787536) (lf 1035933479626129472) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217821735768226848774) (lf 1103466580496564236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507192090855) (lf 675621312663830548) (lf 132507192090855) (lf 132507192090855)) (lf 100067638149131))))))
set_option maxRecDepth 524288 in
private def p31269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x261e34285390a66034c10483a893071f143b5497f8e0a25e63e386e892db0ba41e083a88fef030479f870c87e71a1405cc08f0349008e7a38cf50172008c0128069018a033c7998bf7075222ac64583bd19523ce41f98d1281733d1c67a87f7115632a405c8d13077a0e9c1a9835118da3384031821d05b209e413f825719862fdc38d803d01c2056435986cf00e522ae1df83a881733d1c67a80b9054a330c1538c1f00a6023416887f70d0a32a479d827d17ee0fcc0d580af12da06941a98351191631b46708101043a22aa1f9c2d101120eb41d4835306a20ebc6368ce102b208741f947f781723d1c67a8089018e032c16782f305d23384689821d054a0a9c6618c1f00a602bc0d587f7074e0ebc1df8ca9129e259e13e8bf6929f0fcc0a8815f02b2311c636810302910fce0738f3b00ca07e438687110d661aec373871b0da6030412c807907e634f23fbc0c701963d1c67a80b905d2344c1528cc3054e307c02980af05e6338410e82cf06a631b413e8bf7115e32a40df81c70fed22be03282570e361acc36780e31e7622ac0ac800500e522ae032815902721ff612b87fb8df61eac39047f7991604040ef8065188e09f45fb81550076038c3fac13900e61cf637b84938f8a1b3a144c7c70de902e614483a706a61a14249898705120e9c05c8f4719ea0e646368f6106e20dbc335898511561a7c76e8ed885133d941d78f4719ea1a1424989630d06260c14487f70fea02e4044873c892702e47a38cf501121a0c4bf87fb0ffa259c4cc828909260ebc7b2873d818e034c1748d130e7a1ebe1df8ca889270e9c1a98f4719ea25fc1d386831332259c05c87af12f231b47b0837106d20dbc249899f129e22bc3338ed906523b843dc87cd0f653d1e34180911ea125fe0448f53075e25fc05c8f471eab0d4c1d64f47859e0bcc1748ce11a2601947a34f539eaa25fe05c868518da25fc6a88f530752034c177853919ea128c7b0cf611e6b03ec0808f349ea731b403180b9075e3d9416782e905de344c67a80891e8d3c0e0498f0292ff31b403180b90d0a25c4290897f011613fc645808f03523d4c07d8cf51ec20ebc7b18f6586d60eb27b1c08f0d0a069405c80c701a60b3c1748d130e7a3d1465480dd037e307a7b0c06307520b3c179813f19c23d7e37e821d04ae3d76360872292ff146c29085170d0e1a14341864f0c8a351404984c312fe13ec64581a5035200c422880d307523d6e10485569eb31f3c3cfc7c90f3d3d5e39180c10d821bba7aac353074d3d2e3428f4a9ea71a0c7a8c2ef053902e679d8ca90172322c0ef8c6d1e9f0d4c7a6c3bf074d02e679d8ca9016e02cc342808f034a06f40d581bf188e307c02080970dba1adc39c8f3b195202ec05980b907520ebc1e082fd1a253cee34281d703b2322c636808f1e95063e10e8256817302ec05c86850196034c17982e905de3d346708d1319ea354410e85390a6a128c0c783a704ae1c8435e86fb1e76322c0d480fb021604146368c4703b204f465481570a9a353a79dc1df121f0d4c636418f817602dc0598685075e3d3c17e8c8b0e6e075c3598ca90e4e08241458195031e243a3d7c6850f5e0e9c1d78f3b0196034c16782f305d20bbc6708d1319ea019410e80891e9202cc17e87370d661c9c1458f4d1aa214d47a78c8b032a075c0c78ca90412243a7a7c685034a06a4104810b195207646364f4d8d0a079c0f18c6d19163d2e08581a89e930ebc7a3cf3d1a993d1617e8f4381823d0639b8f3f8f8a1b9a79ec0eb05fa1cdc35986e70182119c69e473d8d0a039c17e87370e7a1acc35e86e70e2603044b88d510a6a14ec0fe81ab1e7206946454f3b8f5e0eb279cc1ab035a06bc6238c1f1e6f0144057497188e634f24b6c0c707591ebe1b8896c8d931b243d7496f8a2e155a4b6c6890d0e193431e85810afe25c479b896d0c5225ba4b6c63d0d1219342bf86450b4e16544b6496f87d225ba4b6c3e912d93cde2d585b30d121a1c79c8bf704f63cdc315898e9e73105c69e49718c9a18f434485810afe0fa44b88f3713221a2434385a9133618ac13d8d3d082e2fda79bc64d0c8a099c2cb4f3599163cce3428f31811e06a278ecf1d0e991b3636687ca9e5f02942304f2d8cc61a82795c3291e5319ec19e87bb1e4f1f243a246cd8d9a1ee433d4f2587261a62791c6630cf53c86366875c8e8f07dc1da46c78e8e0ed436387609e3f1f2c78ec7cd0e851c0604084308d971b2c3804f1b8cb61a0278cc2090ab11e163e6878486471efc3a3430f86460c3c06a4f17814a081c0e84f158c9a18fc7734f1385de0a62788c2ed05353c3e7878db7081e36ba787c41f082636b2000c00700020b4c12c82ff1e1b1c6c785c7c50e6d3c261c6869882ff01a4079817f01053c1e3b88f058f561bea113c0cd01a200d2112c225044e1962781c47908a13c06079817304193bfe314863305d63bf623e80d489430424250418781e601a40c3842701053bee3418aac9df303dc1924ef787f2122477ac76b1de71f143be44c185d6185225ec4c10c9212f2778c6870ab13bbe5f484ff17e53bb626b867a9dd70e5434c4ee98c9e1904773c38f0d313b9611482989dc7042408981ce9dc3157431c4edf8d3e3b763dc8edb8f9a1f2a76cc66709a219ea76bc67b0c6e0cea76ac22905da09aa769c2fb0559) (ReplayFast.packedGroup 6 0x3ebe2018fa89f5b1c8c3c787729f5302244c386450c9a167c16b86890d0e18bc05a8fa90f521c6c38f86b30d761cdc3758fab0c3e34cc6428d4b08ea078c0604fab8d062e9c551828705fd3ea604482d70d06336463a8cdd08d6187c0f18ba71546030414386ef0e7e0bfa4c3c06500ce334205ac08905ae1a1434180b508d6187c5d38b7d15460a1c17f87370d661b9c38d80c10f521af60ca8c74816b1a1466c8d330f5211d47d440b181da023420188af0046055c16b8685016202d407586bd130e336469987a91f531c8c360877307f60ffc1e984a31a8211e429c498780d633bc66c8d3305de035423c825d1a821c8c1e986c10ee60fea35ec0eb01ce02c4024808d05ae1a0c4c38cfb0d7a33bc66c82ef1e9709646a4c2170541261e073898719f73d3c653498781ce02c416b86bd0f523d3c64947a9843a096235ec0eb01ce02d405887230d821dcc35e8f4f193d1af620183fb07fe0f442528ca51a4e061c6a44157915e008c664806505c23e5c0ab8f4b01ae1af40358fa519ca08743d480491a0e03a464d81730106100c4c38d0f0b16096439186c10ee633fc1fd83ff07a2129467d81871a15261e1708065130e1dcc360872304b2163c67f49879f2e01944c3847919fe340c2c783d307f53e9e29c84a319fe3e8e2c783d308011ea65ed80e11e9e326a35ecf4b01ae02cc0ab8023115e3324170806518be3e94672821d0f522f6c0708c9b1ede31ec12b81010e421af437d813902a2055461a83bf131f071c10647a9915e008c7d28cc919ca08747cb82e100ca1a2c34486870c9a191413e862b0b2e0b142c582590e3e1aec3d48d070c36263c2fd8f9f850e2a8a7b6c3d3095610027a5c157011a22bc66480231f463e946728f6701a63d2c7b68f9e9e97087417080651f3a3e5463d8f9705c2019438f87230d761b04375877301823d2c0f18c9b1a1e261c6834fa585de3d9a7d1c683010e022463d8ce51e660bbc7d0c02f05413e7e7cb82e100ca030437586bb0e3e3e6e032868304ae063c10b8ce505de0a827b6c08d1e963db421fcf6f1935055e0118f97115e332417080650d0a3b746098f47010a33940ab83a71f363e7c06083ad0196034c7a58c9b087e317c7b681e707e6343c1048534887f087417080651f2a31ec67f81e30b1e343c12c843f1a0d3d2e0eb81d918f63d2c62f4f9f843a0b8403286eb0d761c7c7cec58b04b13e6e0ab83a71826036c1df8c9a9f33013c0414157915e008c0ab8d069f2f11d467f415799923b747a38ce5043a0b8403282570e421af437d871f0d761bac609808501be11ac06081571f2a31ec0f181d71a1e10fc64d4f95811e3d2a21fc08508d61c8c36087730e3a1adc3bc898708f2340c67f85bb07a610fa4c3c46b00ca1a1429a85390a9a128c6858cff081a163c1ff41579992019462f8f6d06de0dac0ec81e71e660fcc1d48c9b1a1e03ec0828987018e30d42518215027a15340ab8d0a933b1a0c4c789950be626727c9c0c10dce1acc39b861d05fd3e4607d81011e6631da7c7c073000a04e27bfc0eb08d63dfa180c30101813e067c0846b17d93e363e387389f0b3e140604af38f6e1be2573c68315e62bb42f98ae69f171a24343862a9f131be47c3c7b70dd53e163768f839e0a04e27c0c2d71ee62fb47bfc0c10c3e0c0637783010e7f1b0439f4f7d8b1217ea7bdc1df03c631aa7bcc00907f53dde2dd8c649eeb021c0448c769ee703ac0718bec9edb31ec0ef8c5e9ec331dc0ef8c5a9e6f02340e38f369ea31f1437b4f4980c600f407081591e7f01cc0608f3b9e7e1b3a79ac61d06051c263d58708894f1a0c79a40238d161a2434180231ea20234253831705e63d941628f3584520a826a7c3bd06a20e9a18bc4a71986338410c806500460a8c3458689062e02cc05d8f3b195225b468982c505de0ea41d78f6a862f008c18b8d1305d20c441d44317894e330c67082191ea20234011868b0d121a0c17c82c505de0a840178f331916021c18b894f01ce22ac65449678976052a18bc2ef0d063d4404682a1004e0c5c23180d4929f0b4c032890f81821bac35d871f04ad129e25388af85e61ebe1a883ac894f1ebc0d583f319163d4401182b919ea0c5c34288af195222ac1df8f4f01a60834636818903be3d846a784a3094e3db2457cf5100460af4689827d17ee0ae467a8ce100ca0b4404482a31e7622bc7a483a68927124c38d47af8f5e05447a8894f19523dbc645896704fa2fdc0308023057a344c15c8cf505a2243c35986f70e36063c670835f18da3cd47b8c1df0271243e3d781511ea2008c15e8d1304fa2fdc0718061129e32a436780730076060462347af92ce3d4401182bd1a2609f45fb80e300c2253c65482b919ea0b4418b87af0752083417981c719c2311c0c7803b0e361acc367807302aa243a3d7c94f0f5d3dbe0df83f292cf253c7a68ca8929f253c4b34f6d8a7235424a7cf5100460ae467a8f6705e6338410e80cf057a344c1688089115e0e9c1d7894e915f3d4401182bd1a260ae467a821d05a222bc4874f6b85fa3c3412b4f698f8a1c6a7b3c3ad06d60ea27b2c2e91ec70ef41d44f538f8e1c127a8c0231dba0ba41d48023077a3b7634586890d060b24166809105de3b8218bc0230d161a2434180c3018e0ea418b8edd05923ce61668ee184460a8276ec0a70045)) (q (ReplayFast.packedGroup 6 0x55e342898c816322bc01186850d061934322815705ae02c435b86b319aa315c7ea809300c6167c66884751f4a33140448947192622ac069845100623ccc63a81df0202030437586bb0df204fc4c6c4a3095614e466e4947811211d403182d70d121a1c0ec862b0c3a16247cf8f42912b03ac06046b393b202c40118157115e1a24343864d0c8a1acc315859704fa08c403282d70d0a0e647b9858b128e2634122861d175e22545be8aa313aa17dc7a18329032a267619d8f1d070d263e3e6874c928f162c7d28f7305ae18744a38065175e22544808f9f0bee2f5c6758c5b1dba055420b8c9718623efc45583bf181e031c4c746b38d6e055c45780230d161a24343864d0c8a18ac2cb86b31f4a18742c582c519623e7c4c646b38c9a18f434485810d161acc7d282c50c3a267415282ab19d6303c2c78b970af2115467446b38432019416b868b0d123f647b08259131a187438d82c50d660bbc39b88ab05fe039c6504f6185460a947a38cec974f0f542304b9d810a0aac04d49d982ae22bc01186890d0e1934322862b0b2e2764341861d19a216245d346c581ce038c5e546b780461adc2dd86c502ae22bc4ec494786f20dbc1d346b7973a1b14032802308e2022c0ab82d7128e3d1c7ef86b7192e076406086eb0d761c7c76e8bd704fa32c42c5821904b13b7603281d901821bac35d871f0dce1acc367815900e6001c7ce46b78046055c058808b08e21b145ce89471fbe3b747a38f9100ca0b5c45786890d0e193432288ab077e031c06983a706de08340d586b71ede06f46078c31055632c413e862b0b2e2f5c30e858b02aa240235bc08b0d0a3d8463b80c10dd21bac35b86bb0e0a1be40cd813f09fe128c29c8cf29fbf3d1c0758cee9dbb3d1c7ef81d91ec23b7464b4fdf80ca0b5c7c94edd9e8e3ccc0828c3107e606ac03282d70d063dbc6078041012e1b6c36e86b30d6e1c6c39c825d05fe17b42f88998928f2e743628065004611c404580b102ae0b5c345868905463b744a382c504fa2f5c30e80e31e8607647b08f6f192d251e76e808d173a1b1401184710116055c45786890d0e1a0c326864505de0a84455802f042e3ccc7ef894f01ce31c431585970c3a162c4a34fdf83b2077c6384b9d8d8a008c238808b0162055c4578683173a316c04882ef054222ac0178217189e3ccc0738c4b03ae253a5cec5bb13b1293e7c682fe93b31a2434386830c9a191431585970c3a162c5d3417f854a3022025c04b02fd24163418a53149e17c45234745807601ca362c023115e055c0588fdf198a16ec1cc890519260efc1d3837106d21a2434386830c9a191431e862b0b2e18745d38aa91766276457385a306520ed45ce875f0b021b1411887450675241601188af02ae02c47ef8cc50b76315c031847101160b5c34486870d06039c0ec80c10dce1acc39b862b0c3a3d0c18182a5075e32b41d3827d06de2f4c0ac89049fbf315c031847101160b5c341809105de0a7415082a3005e3ccc63a81df1156324c7edc0e71f253f6666a858f1a5d02c60588fd91fb53f763e386dc9e873d0c17f4fdb915e008c2c48cd09fb3008c2c580b09faf162c63a4fd581d633627e9c5f10bda2e1a7e8c053015d3f3e0448065043a1ea47e5c28d0e3a3eae3e387289f0f3e1c38f499380ca1ea2058c02302ae22bc34486870c9a19142cf80b1132618743158f9f8d063e7c5d34993816222bc4c386450c9a167c7ca802302ae0b5c3448687132631d43d4871b0d661cdc3178c8501d6187c7d549938d123f2c4c988af0c8a19342cf802302ae1a1c317861d128d3f362f78b80928f02b44a34fcb915e1914326859f00461a243438fcc932702c445789870c8a19342cf8f950046055c16b86890d0e3b747a789931f960a9c7e6c62f13193f2e0448c0b180230143d480e703ae3d5a4c9c46b08ea34ca4c6c683131a264c2f7899c9f93030404c8fb78dce1f1436d40b181623ed45eb8ceb1f6e3f1e2088cee81633ed40584fc581ba0aac17f4fc3811a01240574fc18d062a9c2f78aa0928f1a145be8aa30326251a7d4c06b0d163e64041817302da073a7ccc68b0d7b012402581d28163008c67584751f2a3dd405888af130e1914326859f00d6055c16b86890d0e1a143178cef01d6187c5be8aa3162e1af42068405018e33c4674817b1f3102c645786450c9a167c7ca802302ae1a2c34486870d0a02c476e8f471f5231dc3178cef0c3e2df45518193128e3d3c0e84fbf80721b0403b82590d9e0054359876b07f53ea67ca80b1080622bc01181571f523ef607580dd183902c620188af1f2a055c01180b11f6e3dcc7d44fbb88e211d46974ef18eea1b0e06086c30de11b0638d87230d661b0436787731de13ede4578fb5130e1914326859f1f2a008c7db81569f731bac0604fb78d121a1c3178fae9f6b0bbc7aa4faf9ee60b5c3428f7518ee33ac6778bd708ea187c5be8aa3032a3de606086e70dd61acc35d86cf0ede3bc67bc80768163100c45789870c8a19342cf8f950046055c16b86890d0e1a14341808101623ebc317861d112a2e9c5be8aa3175e17dc77884270d7a0bbc63b8ceb19d206541e880c107f61bac7d9c7b70edd1af67ca83a9075e0c0c39b86b30dce1c6c060825d0d793ec615c829c9de301ac342864f0c8a0d4c7a783ad029a3bc406985350975) (ReplayFast.packedGroup 6 0x3f2c0c742559ece0cb408f87f904aa31d23fccc7d0bf21a0c253872b0ff225944cc839d06d625a23fcc68b0d120ef2395c68b0d120ef4147439b93122982147c68312b1095608f832d0bf2095414783af073517e634586890d06024404682c90ff10e6e1968c7b1ece31f416a811f10661c6c3e28737108e0bf2147cc75065a31ec7b38c7d05aa047c34586890d0617e4638839b12ca20dc41a89ef10661c7c1b787b70e560a3c63b82a104460b3407780ad04190e6e7b38c75065a31ec63e811f0736211e0758c848737019416a8683108e0e741cd889d10661c8c38d878f0f8a1bbc39b82ff0c32232444d80c091931a0c2318613191611ac642483380ca1a0c419484780ca1a0c42382fd0e761edc38f8833831e095c6a48c768bf33d9c63a8065065a31ec63e82d5023e1a0c0ed83b101ce211457882fd1e8a1cec23187b70e3e09747fe85f919151bd64c489ee877b09bc162432d823e0cb41de811f065a40241d4432d865a1a0c4198c7d132a0c5418889890dea0e745da863d0c9a1a24341827906e216044648bb6932b20cc63e832d0d0626641ce896906d625624c4c68314a60e7450048339f2a1944322827306ce2eaa37ac6830c9a18f413c86890b021bd4139864512d22b8c18a8aed0b42166c572474d9e421d3237ac31106f60c7c4ca89890b5a265a196c68312ca0c543418aa90c7a1934322868904e609e42c08a9f0b42166c550411f9ece0cb408f863d0c9a1a2434186f504f231cc2c08a9f046a269c1b489ee8deb3e5432886450d0609cc1b389ee865b047c31e86510c9a191434486831ece0cb47ca86f513de0d9c1b4826f134e32d42c08235153d1bd634186f514c20dac4f746f58d0e1a2434182fb0c662aa2196cc7b023e3d9c63e8683106e3bec151868b0d0a1a1c4ee80c701a60cb463982a5055631dc600829f05e2007c64580af0d36322429a8f8b15520bec530820907990cb608f8f670d0620dc151826f0dea31d463e8c7b05aa1a0c41a8833065a31da4eec2d50d06047c41a883710660a8c14e8c77054a31cc1378c75065b0874148872b0f6e1c7c0c7432b8c32183a142c66b0a3a1a8208fcf6706560cb43a687cd0eba047c67c8279196e0ecc577411f865631f47ca8c6105460e046738285065a1d343e68743054a0a9c60a81a7187203f408f89ab86520cea4d1cd1908e234821c0c08f0d060e0237ac223053d1bce80483ac87030a7c0178f3286570cb43a687cd0e860cac1c0839d13450e061c0839905461a0c44e86f51f2a31dc3798217053d268e31e864d0d121a0c4d1836b06d226ac19d82310b0228da4d1c63d0c9a1a243418a0113460cec118900a86570e041cc832a865b0cb41cc838107160cae19583290de63e5437a839d0d06268c34189ab06d22802379c2a30d0a1a1c344868318ee024414f829d006608a406982cf05ca0bc42288c7518f6322c641806504ae022c23887230f1e1bbc642862f01d6187c06083a117690e06142838113ba0e745cf86f304de09e45e38c7518f60184071818f0e361f1439b83031ddb18846424b9f98e62bbe31e864d0d121a0c2c08a37140228fc11a89a2946f0dac1b489ab046a2b8a4eec63d0c9a1a243418a53146e31cc1b489dc946f1a0c343868904f20dac63d8af105f618cc5da49dd93ba08d42c08b9e919316b45cf43819f2a023c1c083990d161a1432886450d0e1a0c37a839d15de08c4137827906ce28044d1837b06f20f3452888c90676198c0d2874b04121d9c51b87c31dd92bbe7ca8aef1755402e11a8581147d2eae3418a1895df18f4328864d0c8a1a24341836706d60dc41338aef0b022b942d18ae28deb18f4328864d0c8a1a243418a5306ce0dc41378267176e16045d585a3173d0cb61c38389065a0ca4142811f8dea3d9c08f46f384fe09f463d82a518e5047e1518c7d17be3e54630900b182a03b47e181a7037e30e464e81531f2a31840768fc3037e32740ec81a71872018c09c86f70df61f143d586f30e42047c0c78045199609c465b500b85520a9c65b827b19f11bd6342900b18fa023c7ca8c61201e32740d48f6f020a305461c80d902aa1bd2807cf9518c203840ac86f5a01a018403986cf0da21f143e3871b0dea063c665811f182a0aa41538cb704da33e208fc08f0d0a069c61c811f035606920d3c08f0d0a069a806c08f0d0a00e401d8c151872069e08281c3034d402e80483a90d06268e1b5837313453d9e7b3900985ee0ba4058500781de3cda802c15902aa309c7b78bfa8f971f343e58f2ca00731dc2dd8c829ddf3bbc5e350018c66184a7ffc1010d653ff632686450d063fee2cd86169ff30b441698cc49fef0f4c00b4ff588e633427f9c0ed1f853fc60828f329fdf30ac0a98c529fdb0eb41b683a89fd301ac7f443018d06183c30b861908c60c027f5c2f71ecd3fa61a981489fcf06141df80f304192676194899c9fcb325c0eb81d918ee3e5462d4f839f0601943768721018217e412f4979818225e43944cb18f8a1c9a0bfccb102fe303a4a7c09105de1a0c1508217129d3f8e1d783029fc308742c7825e9fbf03047d2cf87031d3e7e3db871e9f23316c6188bd71ec3055409c4edd81c603745de4cb185560a9c65849d98e2226363db86d28e8b01943a249478b76335235dc15903f11ade23a8cd08d67018c0608f89027d))) (q (q (ReplayFast.packedGroup 6 0x34ae342868309f64144049847b08a234e41e783d51a5600fc2058d4b010e0184072846720aa0b3c17b8d1f03c240ba82ac46701ca1a0c30986170c32161c2458ef5209d414e071846d202d414627d84fd1a853c361818f0d031d4136232806107a64132827c061209b10441fd504b831e1c6c36090418f8a161c39b90410c1d330603086830f7a0a8466e822305be40b4660504981c60364609504781c611cc2c6901692bf306416482a712bd41161fc80752087128c0a8814aa08318641814fdf85b23f7a7fbc0870d060e0c67980910f7a0bc481f82a119ba350c10b822305be330401e8d4b00c2039423280c10dd21f1c35a8ff71a7140fe048868305e20a84019868508f6114281ec5871ead40ee1788ceea07301843418ced1a8202443de82f101ca0a842088cd504460b7c65d902d818200f481650379aa212ac63650358c9e1914261868519ce316c6798cf509561a6c5b250338de20302818cc6b09fe3192395cc2b19ce0b7469045299eea1a142948a97033e0404395452995c60e0c62d8cf30d3612ac294502f818240b637387c50d9e01da815cc97035a30c2814c41102aa01d2813c1550275409603081590275408e08f9003191540862dd844298570b6c615501f807e102c03b501d8f8a406e3be848aa0330b6c1c18013002a067c21d8290951712ac34d8a8aa02f105c7bcc0611ef1405627e8a90a02712ac35947f982b21fe27ddcfbb1a7a11b46a250118dce03024afc3b10706257a807cc6105aa339a5dac0c11e861b9c3e28737176a339c1528cb6a0173dd463b821d1ead40262398c809fb703041d88f419e820c0a7e8c411091d3f3e1c18a8c9f970c5414e4fb79f6e0b841718cca9f6f338416f8d209eaf3d5c12c4f9388ea327a7c7c5eb01611ed63e487b50c713e1e34289f89e1701847854f7f87060e8a79dc98d0e7501e603080789e43128c29d85329e1700f40394efb8b0e185a770ccf51332330a43ac6450d0e193c0448c9719d612ac261855719de151443a4d4980c23cfa630c2db05a233e20d3c0390076302c0d38c2e98570b8c67a4bb587620c0a5d5c41707f52e7e20b83f896d3151424747f580c22da43c7872304ae004400387f496d3018436b86fd1f1d25c623b897096b33e1c12e4af18d0a28c41ce89e6919311bc06045f583b20fcc3458685011e06a408281eb03aa03c407d81ab05b2087404481390dee1bec3e287ab0e1a1bb439081fb0182097c29d8685011e06a401284630bea035429a82eb12e23542383c10103be02241c1819911922bcc383472d8f1e1cb2577c683196a33940488ee095db0bac30b4ae395c6322a4ccc22313312b9603584b302952b8e1c18cf4953f1d6c3ba4a53811a1a0c15b829c949f3edc0604a478dd203024bfc383018225fc0cc4a3f89123bcc3734a3785d618a24f7cce5070633e24eec0910f79269e3df83b893331a0c04882b5053d26564ec81f893131934322859a92cb018406c896492d300e401d8c2b17f60af461a4965812e01d44acc98d0dbd23260808138913b0e0c145489b85d20ea2423c089051521161de80c0906b0e741d9483385ca0a823dec6830f79208e3e7874f8f921d3a3fcc06101c207640fc813915e61c420d2c68b011e1a140d28f33020a075404a8f95200a308c0af8c4e8dcb1d6c37247f78e5a1e3c37142bd811a03c415e8fd08f7f0e6c3b046c38d861e0a3dec22905da0a8235fc78f0d7d1cae635869b18d91c9e20885f981823cec03a44a78fee07f21dec7ab0dd90e6e3df87bc865b1bbc060426398fa3e54630425586520cf208fc11f065a3d9c12a8f9504c631841cd8c9d03b2018c67c85f90d161a1434181a9034a00c408281d5077a339c25387271a421cac231847108a23462395c2d101123f6a393cc9d18c2191434386830c9e1bd423e8d1b1a3e155c68b84c30a8a12ac5b446f58d0e1a243419000894f33e467382d10112039c2fc86850d06034c2288d19094e0bd46658fcf043a161c146860d0e52186452744a799f2339c168808901ce34842388f92877b02b41c0439b8bf2098c67c86850d0606a40d28f6f005e04140d58c151872021406e8041012e1b7436d87c70f8a1ce4393839b05420b3c17882ff1a42187c68d439b982a021467c8ce705a20a3410e821b199609bc65b428f99f21a2c34286870d060ebc1e681a9034a3dbc01781050356305461c808501ba010404b86dd0f8e1ce417e82cf05a20a8467342639f2a17e434586850c9a191434386890d060ef4131828f07360f341bd81a91ede00bc16482cd054209bc12482f10b2e1a0c5288a3f0b46291a131c5f90d161944322868906ce098c253826f06d60b1441943bd8bf21a2c32886450d120ebc41986f506ce098c25383bc8deb0ebc34186f484ab3d9c3418c7d0ff209541d786f484ab047c7b38c7d0ff20a3c1968c7b05aa1a2c344825518ee3dd439582c518ea09f410e8bc7051a038c3938f0b05f909561968f6718fa1fe412a8c7b023e1a0c17682f118ea322c032884714a60b5434183a110463dfc642439b8d060e6a3fcc255065a31ec7b38c7d05aa047c1318c7500ca0dac3fc82f1191631ec16a8683108e20d457883a1190a21147bf4847991631ec34386890d06321431788378c3e2aa241ac683073a2d62419c68312ca26641ce89688ff3019463b8f75043a) (ReplayFast.packedGroup 6 0x349660e8a5319dd2a9e1f080e509fa350238ac64d0c8a1a0c8378cd887c32a9c38a83e08ed31a1c344868308d63f1c69e43e181261a1434184fb08f211441ea8d25079e34cc01f8061083601dc36887c70ed20f8238ad07509f62a9c23c87150d0e1a24341847508ce353469382f520ba4002693c0930d0a1a0c23c845107aa349a694c415081634a2693c2db00c23364693803f081601dc36787c50e36063a82ec0930d0a1a0c22883d500521a24173905d01a941d655380930d0a1a0c27d847908a20f5429a83cf0a72128c38a82db010e078403080c10dce1f143be86eb0f6e1dbc83a853b20f2318c2598d331a6b34d42108488a0eb01843de83f90816349a553caa720ea34bc553907520ed2a9e5539082a07b018481e507983c2021c7ff505b88fa34f27e8c4111a812a9e38a82db154e13f47e88d40a0a3187c2454fd18822021c0f0806101821bac3db876f0dce1f1436790511e4301840048076973f14ec2474aa789f61a1c3448683154e2e7c7908d4508fa3f1e17a90009e431c5416d808703c2018406086eb0f6e1dbc37487c70e521c1427d868520323c8406982f50a72128c82d83f8973f1c5416d808703c2018406086eb0f6e1c7c5cf8cd51e8f16343d44b9f8e2a0b6c04381e100c2030437587b70ede1ba43e387290e0a1b9c3e2877d09f61a1480c87bd19d214e42518b9e954f1c5416d808703c2018406086e70f8a1df427d86850d062a9c1738f211a8a11f430985350c32350429d8fd09e431c5416d808703c2018406086eb0f6e1dbc37487c70e521c1437387c50efa13ec80c87bd1e412a9e27d864d0c8a1a0c7a38d4508fa2a9a7a3c71505b6021c0f0806101821bac3db876f0dd21f1c39487050dce1f143be84fb20321ef479082eb1a993c8603086850d0633a429c84a30802161c30b8d4c99d311f46a647bd80c21a1420883f91e42122238ac1e109f6021c38a87bd199a40fc6748d3d08d634ca674c47508ce3532666cceb08ce33ba3dec68508f214e425180930d0611441ea83cf00660e640308ce90f7a40fc1508fb705ca030437386eb0f8a1edc367876f1a5a33348408cd0999b01841fc84010816163c6664ce98d0a11e429a853b01261a0c22883d5079e33ac6748fc708161dac3e2877d091233ba38ac4fb1e8e3eec83c82e303c2021c03080c10dd61edc3b7871513ba33b48428cea9f8f0184342853909463f1c1fc508593ba33bc2c4904c8e2b41e427d907d0e2a420e27e8d2ea103024437587b70e3e1b9c3e2873705c601843418cff21020a8c14f821704ad420617182ff0c3e34ca38ac2e3010e078403080c10dd61edc38f823719aa3f6412e4237810e018406086eb0f6e1dbc34283d3181208dc069853909460fe42088cd8846f024437487c70d6a1b9c3e287150d9e021c0308683053a0a84151801f005e085c1118cad007a005c039823701fe054419c812f185d30261e9809100c2030437587b70ede1a14341858f0802128c29c80d30542085c7ab41918122021c03080c10d060b944cc8a53053a0a84151821703221b9c3e286db010e416460b4191810e018406086e90f8e1ad437387c50db6302401e907f19aa302c1e98190a0ff01848384c098dd21f1c35a86e70f8a1b6c0438061197630241e980390323064404b507d85c6021c0f0806101821bac3db876f19da3314675907b8b1e4134677507989f63d1c6a28fbb19ea02443de83991f6e0784043806101821b9c37587c50f6e1b3c3b78d3d1f630f4c7d8905b882235327d8c09100c21a1434183f900ee128c01c803d0a72307c66180d31f613b8637587b70e3e33d404887bd19c20e647db80611dc2086412b4f4783c2021c342868308fa14d429d905b13ba0bd43098ceb20f218647a3876b082e1f143be848f19dd416e695907320b641e683a8d2f20ef1194699507588da119c6a0507385aa0b7c664505b88fa078404380610d06030437587b70ede1c7c7a38ceb1ff640ee1788efaa03f1a1c344868305e240027fdc0610d063344675809105e23d2a7a3c68508fa14e425180610d0640e41e9840107f2161c208903b0c2d34ae23e8cfb8c9a19143418aa785d63fea27dcd2b09f634e47a3905b154e347c80f8f7b03ae33ea80fcd51203e0b7423a808700c20874838c58f1ead2a9e82d808703c20e0c553505b81ca352a558c6870d121a0c30f862f156217cc5544aa7a0e2354469c847505ba018406086e70f8a1bac3db876f0dd21f1c394877d1a962a9c828c589209d2a9e16e801505222a9c2f7848a9e8f34ac27d8d5120a234e423a8093010e33cc3de8cdd05c2163c82d8f471a3e0784839505b89f633cc071905b05ca343a839d0711ef234e2838cd390822352a837c59f20db163c5504a5385ca294a80fc8af19b93d1e04380610d0602443de82ef1e8e337415083a905460b8410b83af04ae1c8c38d878f0f8a1bbc39b80c105fa075c687896d194d06460c880168bfb407c30f85fd20d7104483385ed0915419e208806120cd41a66a78d1aa0cf0ffc28c8488a0cb25b465250639ec6345a830cf631995417e1ea905d81e2118280fc4110a361222690c0231a4134b60308d3d203e34b2553c6870d1218a4553505b81c603640728cef1a0e294c60e50598072026a82bc58f1ef12a9e3418aad0c9a191455885ed0b2a2a9a82ac061031d)) (q (ReplayFast.packedGroup 6 0x1ba437587c50f8e1edc367877d0e0a1dbc37284a3161625a43ba815102d601d4004803b209e311c2c78c2e8eeb1dd4660c53b091125a606880b5031a01843458f8f029605440b78075039e00f44b44b0b810e078403080c10dda1eac3c586e90f8e1c1406980cd016a06343418529206e330415084ab042e41fc62b46e58dd61edc3b786e90f8e1c1437387c50efa1b3c0f080c90822119c05a808700c20fe41ff8009002601d40cf819b02a20e0c0d584891dc214ec0f8858f041e324a1b6c1e101a603440668467010e0184341836d0dca128c58580c105b60b7c66e8cc5095612941508c5719b600bc0bb814a96171b941b6847b03c2034c2088467016a018403786850d061b9c37486eb0f8a1f1c3db86cf0efa1c143b783e1209e161c3078619091e3ffc29d877502a205dc03a8431000a29b4585851d1fed1dd606483c904291b9623d81e101a603342088467010e01843418ab701820b6c16f9039198a0f4c529829d07f2302c15187750dca416255bc0610dd21bac3e387b70e0a1dbc1f083f886db11ec0f08467010e0184344836d01820b6c16f8cc514a611721b6c47b01a2104423380b500c201bc34286e90dd61f1c3db87050ede0f841fc904f09463ffc7c78fc7029e052c218836d14da2c2c1ce8ab69fff163466e84ab18ad3f1e0688f8f02fa052a7c7c1e101a603340438683005e03ec08182a1033e066c1c1902a87c3078405a808700260f4c0cf8383207102d61f080b501c6039468d8f651a0d02d67e380b51f1e3d9405a4fc787c202d47d7cfeb1a4102d605a83e11a2d2ac60608f89027528fe34386890d0613ee17b9000816b0f8427d80b5115e346a0c8c6870d121a0c7e340b589f606441f080b50162346a05ac4fb016a0f847fe82f71a3513ee0c8868509f602d429a853b0a72128c1f0808700c2119c2088a3f13ba353c69088af19ce33e416e861f091e1e043c187b70eb61dbc37883ff018206545584d4f85ea3bd251fc41108ce064434284fb016a14d429d853909460f8404380611fca34845378d4f032a28fc0604d4f8c8a19342cf8faf1a9d3f96208846700c23bd416782f705e2339c665821d032e0fe41e783d31f8234620cbc6830ed61dcc3e2878f0efa1c8c24782590c32161c306419187c206440cb90689fc30d7c1d6496d93ba33ba0cbc19105ce1a1427d80b50a6a41744ee853b0a72128c1f0808700c2119c2088ef51a42065c68c8ced12da0eb416e8ca106be075c7ff8c64832f018405a84fb0d0a14e425185350a76104423381969deb119c34186130c2e1864556c5871559064605a83e109f6021c0308cfb1a4211d40c88ef515521dbc3db86eb0182075c7f0906519393f864b68d1a955311d434285390946018455483cf07a63f047ec8fd107fd3f0634286831def024c2284ef5859e3d8c7db4aa988ea1a1429c84a300c210042c78cd883230f8405a8cfb1a4211d434284fb0a6a14ec043806108222aa451f81910b1e3bd466582dd12da03040eb8c928323018405a84fb0d0a14e425185350a760f8467d8d21082228fc23a86450c9a167c04381911a9d3bd634286831fb2163c0498451198a00cc4194d4f88ea3f04556c3ff1dea123a51fc475147d2aa620883e1016a33ec69084750d0a13ec29a853b0a72128c030819787a63bda0c8c19501820b3c1709060816b0f8427d847d016a345c05880d307c2418c05ac3e109f611f405a8d1b0162034c1f080b51ec6346a05ac3e109f611e405a88af09fa346205ac4fb08fa1a1c34481970c5e0f84690819105ba104423c8463010e0634030864d0c8a1a0c2cf80b50b762e7c060819515462ab42f88aa8816b01846818fd901692e7e37587b70ede1b9c3e2877d0822018434283d3209a0fe42c784a3199214cc30f8b9e832f0f8427d84791fc2065c6a78d18832f065c1f084fb08fa34840c886870d121a0c2dd8aad1fca2a842f8862915513f9632686450b29065e7f084fb08f2034c1f08193032e13f468c83ad075225b41af83af19421fe46324fe187c213ec0c8847901a63f847f28f631a313f9627d847d0c8a19342cf83e11a42034c34185bb1542163c8304fe187c213ec23e8d2103220b7423180d3010e01840ca80c10dd61edc38f8fe120c106461f0819113ba22bc673419189f611f43438689032218bc20883e11a4211e423180d3019a063432686450d06167c3bf829d054608dc0ca8aa31f5f163c5588cc895473f04551423794de021c03082371a062a9e30f8f4294df0b5c1708cc88eff01840378ce5198a163c7d7419187c206444ee8d4f19cd06461f084fb08fa348423c846301a6033404380610c9a19142cf877f14de2a9c0c88a5319ce33144b682e120f63f94778419187c230540c8896d03ae3012553c689012a1172537c68319da3f6468c829d1f820ea418c8aa28eff0f8427d846301a6021c0ca81930efe10ac0c88a531ec6339a0c8c3e109f611f4690847908c6303c0c88c0a8eff0f8427d847d1a4211e42318ced19aa06461708190885700e41e980990dbe1b743db87c70ede1dfc3de43e187c2039469984fb07c2038406c80e5183a02340718d071a4a0e0c06b806f0d0a19343228aa70a6a41d467d906f1a9a167c6528cd908aa15342c78d29085629ba83ac06d05ce0352553c4fb08f22a9a837ccfb0e2b35046a685bb0e29) (ReplayFast.packedGroup 6 0x5c606880d3156e0ea41d7847b082205ac043806101821bac3db876f0e3e05c4180905519a90c06043806101821bac3db876f0dd21f1c3bc86e70f8a1df420880b50d060f4c826844307f2161c251860f06021864143848f0a762a320b8c0d300c2340c1e983f909563d5462f40d181a62adc1d483af08f60334208816b010e01843418f3705420a74017821704460a8c7e980d105a63354656803d00ee1b3c36987c50f6e1dac39d904d060a161c19540d181a603440b5808700c2340c57783d3007a01dc36787c50ed61ac41fc8017094612ac25280ff18be342c61a817102953f4e34180d3019a10441d483af1e6e0a74151806101821bac3db871f1e8a3e6e0668f9b19913cde030868319ca331416980c116e641043734ab788fa10440438ab719ba347c16f858d16e52ade23d80d3019a10440b5808700c21a0c79b8ab70542088c7e78ccb19f232dc169902c9f9f05ac04380610d0e1a24341907301820f842c38fc78c66183a79bc47b01a610440b5808700c21a0c678cc6101821b9c1f087c50b0e1df4307861909152ade23d80c901a605ac05a808700c21a0c6728ce7198a0b540608b730dce1ba455b85870f8a1f1c25184ab094a183c36787370e0a316c678861900ee0bfc7e3803900760a8c6078f3718613f2e231846708ca41746974f8f8d0a0e0c34d8a969e9711f46a5436d81820db43744f218b7634ba6a7c41100c21a1429c8535094614ec6a74ee1811a2eae049845c96b30f4c8104a8d8d0a2a5c546851d15092c2e0f08d16887b0f4c21e4ad3833e001403b4aa98a7a149a4b4c0c10dd21f1c38287290ef21b92440c1e103c6347a0b5c27302d50f8637587b70ede1ba43e38705209a413c1f08d1882d73d940b5487d96b203020f8c2d9031d05ae0b58d1b02d607c42318cfb0edb34cc23a8d4c83e307c40b5876d03c2021c0308cfb1f6e030437587b70ede35345548d328edb02d4342864d0c8a1a0c06680d308fa11e46748d3319b235042cf858f16f62a3c5c085bb073a17bc83e8ad316fa0c6414e41f182d633640f88cfb02d602d4342864d0c8a1a0c2cf88811a9a163c43e8b7b151e2e041c1869b0bde33cc5858b7c83e305ac0f88fb712d202d4342864d0c8a167c3b68cdd19c21a6c2c48b808edb0784043806101821bac3db871f01a6033405a86850d0635342c78a8f17020e0c34d8f4b19e51b9680c843c83e307840b5808700c211ec6a08cd91a660f4c16f80c10dd61edc3b7858d175505ae3b681f1199605ac05a86850dca14e429a8cfb094614ec6908d170d0a19343228683082214a42c7859f0ed62e045bd87c50bde1df424746e5816a021c23e84791a2e348468c858f07a61b948264d358f8e1de20f8c1f10edb118c233846b19f634f20f8c16b03e233ec7db876c8f7b024417280d48edb1a1429c84a319f6021c0f0806101821bac3db876f0a521b9c3e2877d0a6a14ec83c8c63096634d2294c06108221db20f8c1e102d6021c030847d08f23edc06086e70dd61f143db877d0ede07c46688cd507a61ef20f8c08703c2018406086e90f8e1de437387c50db611e406980cd016a1a0c294841120b634bc220843d0b7600240f84529810e078403080c10dd21f1c3bc86e70f8a1b3c322847d0c9a167c23c80d1016a14a46978f21087914a604381e100c2030437587b70ede1ba43e387050dce1f1436780b50d0a14a41c1819f151e03ec00980050202163c1fc8075208631b2294c08703c2018406090571dc105ae0b58d170a5205ac05a8cfb1101336e07b80d491031a1432686450d0634e469e859f0d362e0454b8b87110217b41c18b8b19d62c2e1728b0a96e7018406086e70f8a1b3c03b80071ead2c2e3418091053a0c6c06a452982d6345c0b580b500c214a44b4c0d3019a02d4342864d0c8a1a0c69c8d3d0b3e1a6c54b8b8717020e0c2f68ceb1f962e2a294c1e108c6034c06680870d0611ec6978cd105be030437386e90f8a1f1c36d87050e521de421e8009203207c66758a53053a305c151809a82d702d404380610d0a1934322868308ce10440b58cfb1f6e167c0f88d1f199634840f1858f01822e045bd86e70dd617bc3e287b70efa1dbc247851d0ed907c60b58cfb1f6e104423380b5010e063403086850d06078406086e90dd61bb43e387b70f561c143b7878b0eda128c0f880f712d2024c228802900620354172852902ea052a4b4c6eb0f6e1dbc37487c70ef21914326859f08ce02d40438969209e2c2c21e8fd89617119c05a86450c9a167c4b486e90f8e1de4043843d1a8925a634283d307ee350c6a287758d362e020f8c06108ce104467d86eb0f6e1dbc3b686e90f8e1de438286e70f8a1df436781e10c8a19342cf80b50d0a1a0c3ba81f1012611441e7848b1fa6413a0f8c6870aae104423380b5010e07c48278fd90b1e110c66e8c930bda2da23bac6870aae02d43428d5119523b842a28fce83e302d404380610d0a002400983d307ee01d40cd8ca103e22dca3b6c3f907fe0f3c1e98fc11fb235120b5c41108ce02d404380610d0a1934322868302d6347c66581e30eda34847db859f0b1e03045c08b7b0dce1bac2f787c50f6e1df43b7848f0a3a0ffa3b6c467016a021c23d8d1907a61b942c6904c8dcb1db41b6c7c70ef210f20b5c41108ce0be4043806103c20db47db80c10dce)))) (q (q (q (ReplayFast.packedGroup 6 0x18434180d10182161c373860f0f8a186480d40d180c2022c778904c816b034407080e3016a1b4c64d80b105ee22aa369cf65016905ae6658d210d0a193432286830b3e345c2c78b7a816b034407280d901c602d46838d1b1a4a0e0c1398d330d0a19343228cd90b1a166c54740d182d60344058831701a108de0308f0c81a31db436980d11a3634cc0b5823708c60644068846d08e635046938d4a915f2bc47c346d38da61db611b80d10ed920be7cb8d128da708dc0b58ccd08c6407a11bc16b046e02c411b83178bd60e647d7423781a2346c18b823701a205ac05a83830da51ebe25185388da71a1454b868315221a1c344862f0da635323b4c69b0c5618745c54317862e27740688cee846f03443d7808700c208dc0b5831713ba403c06086e90f8e1ca4382896d1a3603440b580b5010e1a141c1882f033e067400880ff03560a2c15182a7054a310c60e8cbf0322015c06480ae86db251c670431786da345c1b68cd106da03443d7808700c21da47db80c10dce1f1439b823702d602d434286870d121a0c43e8d3d062e2e1c2f6862b17150c5e34286830be617c418b8a9086db03443b4816b016a1914326859f0d0a1a1c344868319b218bc6a6858f06da2df23b4c0d10ed234ca3d7c1e11a351da63b4816b18c20344043806119b2346c10e81e10b1a3d5a3b4c0d10d0633646778d1b05be024417882a103c2085c3d743e18b2e2e0211bc16b1a0e03460b586870d12034423184670ed218cc233846b1a7a1a0c23189890c1903460b582370162034218bc39d0605034618b80d107c2345c4ee816b0d0e1a2411b862f01a202d43428d3d19d6187c1c18a9287c30c5c0b586870d1208dc31780d1016a0f823d7c08700c2243a3bfc6850c3e1a6c5c543e18c9a191469e859f09f50c5e0b580d119fd08de068823705ee0eb41a8816b19fe28fc043806108fa334469c82d303c6253c0608fa519d508de068816b016a021c0308237062e27740c8900f08fa11ec4408d2f1a2e25a4675431781a22c2c0688d1702d61a1c3448633010e0184068823705aa030437487c70e0a0c5c05a86830c1a0f841c1819f002240f466843e181a208dc18b86830c260bc42118ab6862f021c0308683019a034c23e888119a2345c16f80c10dd61edc38f83170b0e183c30c8f4305460a740c78cea862f334403087a91ff508de0b58cfe81a305ac05a86850c9a191434386890d0608dc31780d1115e0c5c2cf84fb065633242c7836d9f9a2dea068c16b0d0e1a2411b862f01a2104405a80610d0a0db44ee877f07c207844408d210a7214d430f84fb094614ec55643e1846e0db44ee872b016a05ac34386890c5e1dfc208808700c2030437387c50efa29bc11b836d13ba1cac043806101821ba43e387050dce1f143be86cf016a05ac34386890c5e1dfc068841107c20e0c3d743e18d0a33d430f8b8b091e1a6c29d853519e50db60b586870d1208dc31780d1016a021c030864d0c8a3edc2cf836d0182078469084fb19f10db6322864d0b3e3edc34386890c5e104434286e70dd61f143db86cf0ede1c7c29484a30a720f841b684fb8c3e0caa1b6c06106da33821f0c6450c9a167c3428cf91992344c687869b0b1e2e0211bc0d102d61a1c344868309f605ac06881910d0a08dc0f088810a7214d4251853b1fc908de208816b010e018411b8c6101821b9c37486eb0f8a1f1c3db86cf0e0a1c7c3d78383031e332a11bc16b046e0f8483982d319950f860688411010e018434180c1156e40fc1788efb07c12ade043806101821bac3db871f0dce1f143678cc506db01dc0038256846f05ac67c8ce5207e0bc47e740d182d602d434286870d121a0c06889dd046e22bc317877f06da07844408d2119ce11e430f8d190b762e0a1b6c0b502d603444ee8237115e1a1c344862f0efe1cac208808700c2030437386e90dd61f143e387b70d9e1df4382876f06da1ebc1c18a6fa0a234823d7c0b5010e0184569477f8d0a1a0c4f78d1315222a5c369c5ef15250db634386890c5e1a143418ce719ca33d430f8b8b17061a6c2f98cf3209a11e4676423781a2034c23e823711023f847bd423781a2034c3d782368603343c2558c5e846f11ec069841102d6021c030868319e211ec06889dd02d602d4043806119ce339467682d502e30f4c1b640d1882205ac05a864d0c8a1a1c34480d10c5e167c11b817103c23484195861f060233e2195c6850d062e2c5c185f316f90c060308cc91f36163c360417182d60344058816b01a208dc0b88283010e018406086450c9a167c34386890c5e1044195830119ba332c670847907062e7c7ec8aa286570a0c0b58237016a0c046658f8f19c10c06043806101821ba43e387050dce1f1436780b5031a2dcc03b858f000a3484571819e846f3edc537831682e31a24345816b0d06034c066818d08220344180829d0542088c16682a3010e018406086e70dd61f143db86cf0efa1dbc0b8832b08fe08dc7d88d448657104422a848b0c3e34b2180c6450c9a167c34386890c5e1dfc67a417199922bbc689821920fd0346069841102d60184341847d01a202ec0f1888119ba343c1d483af02e2412c679417181a6033434182a1053a085c1518f6a81a311f40b5808700c22adc0688cdd1a1e0b4c0608fa51fa503460b580d1050605c47fc82d91991) (ReplayFast.packedGroup 6 0x13742a68ad3034a17d446084111fa216ec67745f5834a3e5405a811f00c231b467a8ce10bea32a244ccfbb016a01846458c7519062d942c783d313321004639877304321e3c391825881a319141cf864d0b3e3edc1b680b500c21a14341876d01a2024c2288031079e0f547998c7f191632247eb840b08ea1a6c1fd88990ede1edc3758ad301810346322839f0c9a167c7db836d016a047c328864f1f7603445428f9515de0d9c26182e5129e022454885bb1fb2350c632869b147d2a46342808f035203ec7ca80b50eda31b481b86b30a53038406c8aac81a30e7c7dd80b50eda3edc1b6811f00c21a14328864501ca03440478f9503522bbc1b380fb020a0b944a78a910112030437587b70ede1be42948a8f09563dda068c0e51f7602d46458c751906163c0684aef8d161a145774b65816a408a1b6c27306d92a1605a8c8486db0db45b08a851a652d8606980cd016a047c342868319d211e46428d41035216ec01782a119dd2a16322839f0c9a167c1b680b50c9e35346428cd91a96163c7ca869b18ce130c51fc4ab16d9253e322864d0b3e33cc5428a3e86db09cc05a836d129e1db41cf8fb716c1253e06980cd016a047c82d84791e42253a5b0c0e508c6034c06680610d0a1a0c5858f95035200bc07d8105054233ac6318c3d011205547c2490f88c602d408f8061121e022406086eb0f6e1be454785bb18ca3d8461f4a8f80c22a3a487c46301a60334030806f121e022c0608f891f212c2e05a8c808eeb1044072846301a6033403080d1121e319461f8089007605542fc436d873e1dd4139809d81a61a0c0668685035200bc150810501f63e5405a811f0ca219141b3809d08f20db4554c1e518da31944a3c5bb18b50db661580e508c602d408f8061128e2a1404480c10dd61edc37c836d00c2163c547cc6d1ec2311a4a3c6450c9a167c072846301a6033403080d11a8a33544878c65187e08740448a8e813b3e54328864506ce19342cf80d30d06033434281a9005e0a84615810501f60fcc0d5841101ca118c05a811f00c2193c3b684c31522251c81a808901821b9c3e286db0efa122c244853b0a8a2a34143809d155217b4556cca91ede307a554c685170214745b04a91816a1db4322864d0b3e30ac0308d5119e633746358c450112163c10e8a8f82aa3e0c52649479856104407280b5023e01844a38a850112030437386eb0f8a1edc3be876f091241ac28c86b318d92a1667a858f1989251e322864d0b3e30ac0728061147e02244a34a3f99ea1a6c526477581ca118c05a811f00c2322c171877513ba3dd480184790eda3224060869b0dce1bac37687c50f6e1eac3be876f0f1641ac5544775816a322c171841101ca118c08f86850c9a19142cf8c750b1e28fc8018479191225b43ba4a3f816a01845298fbf180125b605a8c8b18ea163c322864d0b3e0b8c072846300c21db4644869b1132251e06086e70dd61f143db877d0ede419a1cfc0b50d161a141758ad3073e31f468d808f07e606a40128105152202d41318c7d0d0a023c0d4810518720554806806108c611ec23e8d191a3e345c1e98a3e873f0e7c4b6868305d6184c4a38cfa92db1a247704947864241d21cfc94715a602d434286450c9e0334231847b08fa1db4547896d190a3d2c6a08f950352022c63384c301f612ac5b28a85073e1aca547c0b508fa1db423180cd15a60bac030894f01120b6c06086e70f8a1b3c556496d84e625b2537c4ab204d25b605a847d0eda11ec23180cd15a60bac3428a6f19aa243c6418d4305be02244b64a6f816a11f43b68463019a0bac342868314de3e540d4802f05422a3c16d8af185be3312547c3d301161044569806101a2030437587b70ede3ffc1fc4a6f816a11f43b6846315a631d416f858d01a1251e56982eb016a1a2c342894718fa346c04783f3035200940828a91016a098c63e8685011e06a40828c3902aa403408f806108c611ec23e8d191a3e29bc68b494795a60bac05a868b0d0a2a3c4a38c8515df023c1f981a9004a0414548ca9101a9251e5698a8f016a1a2c342894715de320404783f3035241d40828a9095df2b4c5478cfa928f1a0c1758ad3151e184c30c894705b6022405a806108ce104467d8d4f0eda2b8e060901d0dcd2b4e05a80e101b203946528c1d1ede3212547c0b508fa1db423d8463019a251c16d808905d6018434280c10dce1bac3e287b70d9e1be45568a8f190a3d2c7ca81a918ce03ec0828ab78956409c6214aad816a01843428c811f2a06a46318105187a2a5e01d8a9382aa01ca547c0b500c21a143698c831a863e540d48c6501f604142559027187d25b67ca81a918ca03ec809494785d602d4345868512da251c4ee8cef18ee3f2c04783f3035204145479075152303c407b81d4951f02d463b8f9518b61a1404781a9020a30c40aa803b023e018423d847d121e33cc4a78a6f887628fe20884ab00ea26261fc896993061b3a455c0b50d0a1a0c63e8ce7011e22aa4a3ccfb12da0bac05a80cd08f611f44a3894f121e1db416f896892db03640728d2492d3022c23182eb016a018406086eb0f6e1dbc3698c851e9616347ca8f6d18cd253e05a86850d0632044558cea928f02d4342868318ea22ac662490f816a1a143418c8319da22ae7d081a88edb07940f48c6b1f2a3222369c08b0822)) (q (ReplayFast.packedGroup 6 0x31ec63a8fd708ea038c80581a51f820f5463f840b16e61b040068258834b02d464584751fae31d434286450c9a167c23c8309190a25b443f4157816a018423d903f1f8200c41ea8f3318fe31ec6408c7518ee00fc20580e300ee1b3c3e2871b1e8d04f605a811f027a06944ee8b651f2a2aa40ab8d2f027a06944ee8b650d0a023c0d4810501a210fc7ca8c2b00c2022c0d38fbb0181069e05a811f13ba1bec03086e70f8a1b3c0d385bb152e30c20d3c6e70f8a1b3c0308a97188d06960ab868916163e540d281e503b6313c7b7845c834b034409e81571f6e2c2c342808f0352041421f8f95113204f47db80d102ae2c2c0d281a708e211946a641a78702022c342808f0352041407d843f1f2a018406086e70dd61f143db86cf0df22a3c1cf842b034e315c5498c2e8857022c03080c10dd61edc38f86e70f8a1cdc15180b5023e0bfc2f6825c873f018462f8f6118690696342808f0352041407d8f950bea14a20abc13d01a202d408f815713ba2d947ca843f06da2aa45b28685011e06a40828f9518563eec03086f5034a33b46328c3f011200ec0aa80c10dce1f143678fd100e90696342808f035203ec7ca8c2b016a047c03086450c9e022c37d80c10dd61edc37c839f0a7214d425184bf0a9a069409d439f9856018404580c10dce1f1438686cf016a047c7ca86fb0d0a023c0d4810507e606ac5b0839f085616ec8028aad076207e237acb650d0a023c0d4810501f63e547dd80b5023e018437a808b01821bac3db86f90df61dd42dd9037204e311a3bac061186229bc67946fb928e31b237ac06119da319461f8d43011205542558ab086db340c67285bb1a25055e09e80d1016a3edc1b68f9502ae1db4369809d16c1055e068813d1f6e0db4342808f0352041407d802f0ca219147ca8367087e3eec32786f502ae14e429a84bf0a9a137427081a5118210447e88d4d19b2022c60485f482af04f47db80d106da023c7ca843f0d0a06a401780fb020a1bd47dd80610eea030437587b70df2055c09e80d11f6e0db47ca8775087e3eec37d47758c9e1914261864d0b3e022c6a28c651a863f6425588788df70184548858f10f91bd634180d30542243a1b6c6450c9a167c7dd80b50d0e1a246458c7b190631d42c7836d0c5e3214551861f07422eba1b6c58f011602d463d80e3202d0c2604880b500c21a0c06982a1042e3d5c12c876d0d8210445b0413d81a204f40c88309027a2c2c7ca86d301a204f41848b0b011e3e5421f86850352041437a82f101f641cc030894f0a72128c3ba8cc518ae30bc66a808902aa04ec37b86fb0f8a1eac36786ed018211941b6494f81a204f41848b0b011e3e5421f86850352041437a82f120e601843ba8cc5034e315c6178cdd011205547fa8f3e8eeb03441848b0b011e3e5421f86850352041483985f998c61dd461e4309827a03440c8813d0bf23e5436980d1087e1a1404781a9020a41cc7fe82f10612226666a8c65187e1dd60aa87f48da702d434286450c9e07940ed876d189e14e429a854d097d10fe07080e3087e4122184c46d011641cc342808f0352041407d8f9500c2030437386eb0f8a1edc36786f90e3e0c2482a815798ae30bc0ab902686131a1404781a9020a3e546188c5b061233122fcc13d01a202d4641819107a611b406880b518f60b54071868b0d0a1944322868718ea3ff41788c77043a17e429c85350da6321c25984dd0a9a0d9c64283cd18e210441d889f48da71a1429a853b0a72128c05a8061082a0fe40cb8c848bf302d463a808b05aa1db48238c88827b034405a80610d0a1a0c06680d308c611f4569876d027a3e540d4802f020a0a8439085f91a5e318c61e808b0076055479f45f981a2034c34180cd0d0a04f40d4802f05421c840828f95016a11f43b685f90b0e1b4a390cc61201e3392369c77519de3504683808920a517e634386890d063f1a1cfcad300c230c462d8cef007640a21b6cad319b2319c621830982aa1d1209ec0b508fa1db4569846301a631ec6418c8519020b5436940d1816a047c03086850d060e7c0688c7d04c6348404781a9201a00c40828c3902aa04f404482dd0b7634642288d1708c611e45698d1b1a3e10440f385f8827b034445582e519cd03461cf86850d121a0c1b680d113ba0b9c5778b650126114482f907481a30db405a86850d06034409e809308a2320401881a8827b03441cf8fb706da02d408f80610d0a19443228b0b011e3e540d48aef06ce03ec08282e5061214e42518529113216ec66a8c65187e08740aa813d0df61eac3908f9c91333e546768c5b03ca17d2294c06118da33d467081e51ebe2a3a184c2e50d0a023c0d4810501f63e5405a811f00c21db429485f519d634e466a8c65187e087434d815513e604e414386fb12ba1eac184872114ae17b412f45f58d0a023c0d4810501f63e5405a811f00c2022c23885bb1862316c0aa81390df61eac37680c101c2036464b8f6f181d14a605a876d0d0a023c0d4810501f63e540308cf51aa22a3c04489710df61eac3768529018103461cf8fb706da02d403086850d06034429c84a30bea024c228803300620f3c7998c8b18ea3f5c23a84010ee61e3c3918833016a01843d48c768beb0db434280d10a72128c29a839f1f6e02d408f86510c8a193c44c8f9515de0d9c25f82e509c2) (ReplayFast.packedGroup 6 0x1a0c06982a11a0e33fc10b80e920e10ef603281e1010e1a1460980db01821bac3db876f06da034c7d3436d81221a2c34486831e720a720d3d07303c2021c34286510c8a13fc34d88af15b60d9c0bc88f703ee07d429380c1077a1e2a0b6c6870d1602f41e680b520e60784043864d0c8a1a240b6862f130e167c1b68383034e17d437487c70e0a1ca421e801109fa067a21ec2910b7632a41d8862114c50db667a8c9719de0ec4180c61f15cd05b6342868306da27bc80a40b5817a02d4178864d0c8a1a1c34486830c660c0205ac0bd02da33b421e818f08a20e0c66a80651a0641cc0f080871a8602d43e386e91a8213860758469018102d604e8be901e6021c3828729016a0a8c7e190070356138461f443d99da0e0c04e8be91a061a2c3428687079a32841d8843d01da0124294847d0aab14d429c819d8ab201a40ce45298d0a2974533809d17d201a43438d430a42146c52d8a5f033a155221ecced1a061a2c344895e885707f4496892b0e2610e4422428b8dda03020b6c0bd085605b41458451198a0e0c2948cdc851705b46628383017a332421580690d161a1434383cd031e324c07680490762297427f843d19b905b605e842b02da0a2c228c47d08a117d6232889488a3193432286870d121a0c319859b0c190a2e032907303c2063c2288383043a14a46a58465051514a60c780490c8a1a1c344864f09fe11640c384bb0aa22a32145c0f3010e343c07580c10dd21f1c382872905160a8c7e1900703563114270c0ff0331114602480f300d241cc0f0808719ca33cc67780eb08de030437381850f8a020c3be8403087f1884245416d817a10ac03490730d161a1434383cd031e03b4024816d087b11f429a85390ab2067627084dd010505b6076806503c2021c21e8383043a10fc37487c70e0a1ca414582a31f8605b40d5819d03320404818443f887e341c6528d4b01ce232221fc465018203ac0748c9a82db03b4034868b0c8a1a243278fc3039e3ea422c810302da109c4b3443d8d0e155c3428ce5192e33cc67783b109fe1514568442ba0e60784043809d17a62fb45eb8bdb00ca03ac2328383043a030437486ed0f8e1eac38287290eae0a2c15182a7054a2ef45e7808d00a610ac80380ef178202bc07f81ab033110ae0f0809d17960ec47bf439f80ca1c1a0c8c4e90ab102f605e8a53031f1a2422e416b949e026a05ec64d0c8a1a0c05e818f2046078468c8ccb19ce34842dd859f1a2e05ac2c781951541063e0c78c7d1a561db20c7cd2b110102f60c880bd031e408a18bc30b01a90c2618680d4831f09fc0c741a78e2a34ca0c7c09d0c9a19143418bd317be2fa45fb83830b76167c8368be4817b33ec04e80bd08fa02740d3818f04fe2fca0d3c09d04fe2fa20c7c19101a23dd40d387c70e3a09fc0c743018b36183a0c7c987013a063c5e941a789fe118c3bc81a7087a345a0d3c4630ef21ca438284ff0dc9069604e8bcb01d22fb20c8c09d04fe2f5a068c0d105b60b6466540d195e2339a05ec27f178d02d61458011043a067c66a84ff19b902c613f8bde813b02d404e80b1062e027205acf65013b02d403086850d06034404e8c7d19f2098c0478f95035210fc017803101f6041405e8d1908a2345c069846308f611e445582a10e56348468f808903ce10ac06040bd816a02741318c7d0d0a023c0d4810518720554068843f201a047c04580bd1996277467387210b76348409e8d4903ce347c0abc47d032104f62368d16817b022c05a809d04c631f4342808f0352041461c815507e606ac068843f201a1d1436887c70dba02f40ec8c9d1ede026460a40bd81a2027467c80b504c631f4342808f0352041461c8155087e1d1436787c50dee1b9c169808b01f60184060813b08c611bc25185391a3d027606880b500c21a1409e809d00da27743908157034a02cc05e876d08f214e47e086d309460f3c1ea8f95096631ec6408c8b1a520fe4642876b1de60e7a0d2c6830d0a024c05a80610c8a1a1c344864f034a34f467f8c8119d6038c7ca81a9011200c4228846308f20304699862f1a72130c373861f0efe1a6c3e28b6f0efa146424641a58d061a1404980610c8a193c0d381a507e606a421f803101f60414228846308f2130c180830908560304044808518b633cc6078f6f10e910ae03086e70dd61f143db877d0df20e7c6338ab71a950e7e20890508613018467a8c6d188e3534044803b02aa1c9a180c1ab016a047c6878c5f060230d46728d131a0e1a6c545803b02aa0224208828712ca26040568c12834b02d4030868518f6312c7ba8c8b01c611d406086e70dd61bbc3e287b70f1e1df43b787ad034a3f041e783d518fe102c1fc84a3095614e464441a7816a01847ca8c7b1eea322c071847501821b9c37586ef0f8a1edc3c786cf0efa1dbc3d681a51f8200c41e783d518fe00fc2059044834b02d4645847518f6038c343868908f232143178c890bfa1dfa0abc47b03210276342813d016a018404e80b3017a1db423c85391f821b4c25183cf07aa3e542598c7f190234a401f898900ed027606890730d0a04f404980b5013a33fc6408cd101c63e540d481050bf10276068813d20e6055c341868501261944322864f034a3e540d483670062114404e847918ce35346a584c30d3612ac51241a5a0e6055c05a80611916))) (q (q (ReplayFast.packedGroup 6 0x9f463985970432162c5d78f5707422a8a0c9cc7b0d0a3214075846518ea019463e907308fa14d429c853b0a9a128c6438c8107a6103477a83f905e2065c10e8c7682db04f405a8c83011602f4644900918fa1db463a806520e631ec04e8bc7190a03ac27086e70f8a1df41f08c7d0eda31ec0328c8909c21b9c3e2873701d60ebc3108302827b02d464180bd18fa41cc63d8c7118fa31d409e846d190104f60458eed01ce076c0328fda816b02f43438689010e02d468c8ccb19f204f40b68d211346346c31780eb03263484665864d0c8a167c68b84fb0b1e06545514193813a2f7c13e8cb704320b4c032852682db332c67c809d17be1a140b6847d1a3614d42a68d1d032609f465b41938d0a11f429c84a30a6a14ec075846505a6019410c8d1707a610340cb83f882db332c04388811a3e11bc67c809d17be09f465b821905a6019434386890d06346c0758f570b0e05b41788fc682db33e40758cb719ce0a943108f42827b02d405e8d19027a13f46908cf90c9a191434386890c56165c30e832a827b33e464e8ccb02da04f404e8bdf04fa32dc10c847d01ce075c1698065010e1a0c7ab903b0325069e17886168327339c07381d705a6019404380c10326039c1698065013a069c5ef41938dd61edc38f847d0325069e13e8bb483270b4c03286830c3218342c387a882db32740eb808719f2039c03282d31a3e11bc06086e70f8a1e2427f8d1b0a8a06c428a40b5810e02f404e81e120e602d40b6819317d233546818d451a82019423580eb0c3e030437387c50e6e1df40d3818501e601a410682151f3214ec1de41a79fc6340a0c9c0bd016a05b40d38193087a0db423886870d1218bc83981e1010e027429284a717a63f5466c806901e6061430f820d042a3e6429d80830806123c3c1875b0de217d441c839d113d129e05e80b502da069c34386890c5e064c21e836d0a4a193432285970c3a162c25345278b163d5a292c64d0c8a165c30e8ae6887b41cc0f080871a2633846a6806508ca03ac06086e70f8a1df4075809d17ee0f860798069030a083410a8f990a7618841dec0830806123a0c9c6870d1218bc83981e1010e193432283af032611c41b683bd0b2e1874326863d04fa1a242c0837b06d60f845dc842b9746168c5d743e1949217cc48243bd813a2f4c7b98bed00ca030430f8f4086db1a1c344862f0c9a191468385970c3613f41954301813a1a0c5eb8bed070616ec41b4193875e1a1404e8bf71a2633846a680f304fa11940758cc30602064c60f82a3054a3f0c67a8209087a14d20d3c0b5017a069c6a28d430d3635146818cd50c9a1914343868907c1069e1b6816d016a02f421581a7077a337432686450d0e1a2431585970c3a162c57384a795460e745d743bd8c9a19143438689077910ae83981e1010e0274328864517ee33846a8806901e601944b884ff115e061413e836719863c0410c82150356095c29d87230f1e1c2c3c6819b0a4a03ec251814a86db02d405e864d0c8a1a1c344836d19aa340c6a28d430d360f8631585970c3a162c5d7436d8d0e02f405a864d0c8a1a241b683e119ba0ef6315859707790f861b681a70c9a1914343868906d618ac2cb861d0b1629221dec6850d0613fc34d832b170e17b45c0436d813a18f4342864d0c8a1a1c3448bf71aa209f427f836b0c56165c2c08a2b145a16845144301998603741558192834f344c68784ff0d36344c66486850c9a19142c583e0833b0a944b1419399c201947a2416d8d0e1a2c05e83cd016a41cc0f08087013a1a140b68be919aa340c6a28ca100ca0ec4073819d0326350c0d3804901da155423185f8834f340c65080e7010e1a2c3428683183207441b681af01a624c449685350bee14ec2534193994235140f080870d0a25c434d80c115b6299c37381930f8a1c340fe85451a8106766818ca107623514343868b079a1a243418ced0706298453385ef0c5e298a0b6c6870d1602f41e680b520e60784043868502da0ef40d3842b0602324c65485270a6a14e4343809d179603b4024819c8a4f01947c980910d06034c14e8ca5054603ac5534301a0e60ec42938ce10c9a191434386890c5e33642cf83008a4f039c1d881e1010e1a14343852708e214a402480ed0aaa17e603280910d06034c14e82a31e8914a60f0808701ce019423880c10dd61edc3b783b1013a1a14294853909463e8c5f245298122027434180d3053a0a8c7c0452787620784043809d0d0a1a1c5fb804901da155421ec06501221a0c0698ce9053a0a8c79e442ba0e60784043868b0d0a07441b680d30a6a14e429d84a30856324c6548f93180a019406e80c10dd61edc3b78fa3193d10ae0f080870762039c21e8c0b035e1fb4215443d83c2021c032842b035e307c23880c10dd6305c3db83d30b1e1dbc200442b8d0a1a0c21541a78d0e1a2c05e83cd016a1a1421e85290762149c67086b719ba13fc42181a68a531a1c34286891952329c27f87688a4f1a1c34583cd0d0a1a0c1d8852709fa2b5456d85ef1f162b5a293c0e700ca41cc0f080871aa225c406086eb0f6e1c7c13e82570432330a21ec09d0d0a2fdc5e58eef17e60ec434d8ada877b1a1c34583cd20e60784043809d0d0a2f6c6648c9b105e344c03281a71a1e0ef402480ed087a1552228c06504b110f60328c9b0122) (ReplayFast.packedGroup 6 0x158c1de455b8ab615ea3aac38303c206623a5c6150c261d162b484388e6b180406a470f83f602647ee870e8e67114400a83fa8def11f437b472f85ee3bf2395c56308711ca62b4859a8e4f175c21c472393b207ea390c32907091c7e1f885e508b91c6e2a481fa8e33031c1d44717895604fa38ac02f04a51c4e1bc83aa8e1b12cc0a647078872158c2b882528e0b0894129470380ee124c0f846fb931a01da37cc65f0cb60dfa37bc2f70c291bd62c686c113250b1e2ed817e85870b1c34b82c28de33e7c3c046ef8bb61a62376c58d07fd1bae1f485e51e2a0ef2080c1f10ff60402374cf5102011b9e1d783a48dcb17541da43d987b20f5c32c46e383c617e236ec3470da7015c09746c58da23f7404c46c19f5a0fea35fc0651ead1ae6032887c8d6f022c829423785a608da35ac0670d811ac60ec8f488d37022444e468788d22da2340c08b16b1194616f907888df11bc7b6416b83b205aa322c1d9204918e6233904e80ef018403b407380c201ca03ac06100e90666043819884af019412b409b810a026a146c0890519066e043819a833f021c0cf43fd80ce0ff21fdc06707f5025e042809687f3019c1fc440180ce10021ffc06707fd096e032825a84bb019412e413f80c604fa09dc063027504e603181388883022c2204099810a0262148c0890521110e0458442836305d40d845fd8f921cba00bc7b7002d17e63e290108a171f1428545f78f8a1e9a2fac7c50eed17563b387648ba71d9c3aa45d18ece1d2a2e7c7670e6917363d887a28b0b1ec43c845158f9a14522c1c7cd0f3916063ad879a8aff1d6c3c145558f1e1e62294c7ab0f0d149e3d587128a1b1f1c28645258f8e1c5a28ac7b30c71005e35c80168a1b1ad400b450b8d62005a0cec0e100c20672284c38303c20b6c1d141f180ca07c2080c10100c63dc2283c0911e2113ee0488f1289c319742c0434b8cbe0d2a253c6830b9d09ae036826a85430244150429981220a6214dc09105350a76048829c887b0244772429f81220a7a21dc6850a1110e634185d2886f1a1428543f38d0a14321f0c6850a0d0536035814c829f01ac0a7408380d2020a057c08d015d052e035814a877b19742bf43a18cba16121b6c65d0b050cae34185d086031a0c2ea428f8d0617320d1c08f034504f6048813c830f013c0c3426380da3b5212fc09d17e1096604e8bec842f02745f441f9813a2f920d4c09d17ad06962f28698829301ac0a4419d932a01ca0a4c1750291065e2b78034832701ac0a4418f8e9206163d8873282ff1aa4319416d80d605cc0a441579f1a1ca208fc54d041d03462a68210818314d429b84970a1902d63c7875881631d6c3bd409f8f8a1c0a022c0b1016a3e5404e804517d234646818c6504ee09f4839806319aa32ec10c82570e461e3c371809f1ede0fcc60c81ab010a03741558043012d027e05a80b1008a02745f4827719aa09f465d82191a3241cc7ca8c6500c6095c38d87c50e6e194432283671a06063408f868b0d0e0f3465080e70762278c17e828705460e046764045831a047c7ca808f0d1618f434286510c8a1a24045816d00d209dc13e836702ae03047b780f3030a0fcc0d482cd035606f400e83810696020c068818f008a05fc04f83af051e022c34281e51f7a3d1421c8956813f18f43228687042a0dfc2738680808b03440ab808b199230d46098cb519ca0114154821904ae1c8c3c786e3013d063e0ab8c5718be314c5fe8c2302fe086406e8041012e1b7c36e87b70f8e1c6438f8739047209642d082fe81833e540ab818d0182098c6658c9d19f232dc0ec80e71e660864169808b031a047c07d8105187201140c78f5704b210dc0c9418f8b1a345a060c6870d160f347ca86510c8a0d9c045818d023e22bc21c843b1f2a055c839818f011e1a140d480fb020a03046498c8f184e086402282570327005c35f872281831a1404781a9020a0fcc0d581e520e63e540ab819301ce0ec40608f450dce0a8c3e283810e1a07e40a98fef054a30c20c9c157199230d465a82190ffa05aa0c7cf95189e317c62981db01ce0ec47a282a3054a0e0462d416d813a2f7c5ed818f05aa05b20c7c08b07e606f40d58f6f1f2a02745ed8bc51dba2ef45e082d500c60794020818f012e1b743e386e90bea2fb20c7c09d05460a9c1c08bd682db3e5404e8bdb0d8a2f145e581e507623fc45e080fd02a602747ca8bc500c6022c34283f3035607e438887130f6e1eac37c86ed02760304251846308de14e45f9416b81fa054c09c40b184e602d40588f6f031d04f634188328163027405880b504fe04f20abc06300ca315a09ec18d023e023c04e8bd317d22f2c03282df0116076c09e8bf708e216ec5eb83811332294c1518bcf177a036c021816a827b022c032809d0d060bac5f681a508ca030437587b70e3e04f412f8217043a0a845eb413d813a16345f240b5813a02d409e8277178d04f605a809d027a02d413b8193070605b405a89dd032e055c137809d17b61a2c3428689179e0b140ce41b180da0d5c0a44157813a055c7774197813a2f6c5f486870d122fdc3178300832702d44ee809d04ee2f5a0b6c273016904f613b8bde817b25e414840b58d0e1a2405e80b518fa320c63d9073011604f40b68c8508ca03ac0c98c8b0c5e187c6458c7500ca02745e3864d0c8a)) (q (ReplayFast.packedGroup 6 0x9400c80e1082e393c0c181d9025e04ac1a381ab1d122a463918f0a94c30274201806b0052009400c815114c20fc4097812b0cba1794792854f0a96298c0ac8e4f08223942531ce77082239d2530c06b14c210447618e490a9a298a530cec71c9615340ac8e7090b7083c42d489788462a5a258c4b100d216766b384231c5512c620b806914c235a2107c40300d214ec2ce8a5f1522083c6b584ed00d235ac0368d611ada359c2018029003212c4204858d1aca0fc438588609123224444b420f8a76083a554c4091b4d083e2ce820e954f158427048918b5616c44484aa38ca6191c25f4a8b804a0064097897f0255083e0de8a5f00d22a2c1078db695430b7c3fa4a8b88062a2a2cec59d037a100c20b8aa09517297c5454aa194be2a2c54bc4251d911ece5378a570f65167620b859c95273c9c19f459d837a38aa2ccc59d0c8e1662537c0c514dd2a4652f820e951f297c2764a6382b239ba2a3c1551c1913d6331869c890f113414741bd8846297c0de820f89a621aa0dec40f00d236c41078481090e100c52f8daf037a05440c181891ace35fc27a84a309d913d6034806b1ae2076407e806d1b16033c46082df05a6366c7b18d96841f01a404580871b5635e42828a62837b103c0348daf00da362c0358d710902121c2018a5f018a13d425185471afe083c10a83bf1b36079416f86511af206fc0de8d5b1ace021407e86b2951b17a405684609517060c27b4a85880613b2537c1890429299e1ce8f2c94c700947984a6180d2103c6b34a5f86e220423c7c015000e1e3a52ec06b00d2103c6b8484d80d2103c6bf47e38bbe0ef23eec6cf13060fe2267c7dd099e21cc26a884c899f132c267884e8fbb1f943ee84c70fc5296e0128019068a04ba52bc0c5042a0e3c1074a538b1a162c7684a4f876628ae2ea87d291030e54440472d94561f7a385c06d0ac2166a37dc2d30d7d1ad635a84508dc3044408381ce880f0f4420383f88d370b8422840ed89121bec3c04049809203b4041468f8c1215a42ca450385e63f820ccc0c9018e185a04bc5031e6100461c182a7012e066400280110d1d025e38587090e5a1b8434d8007012d1fde27f819e8d1f0b443fb463187ba1962316c62d0d1e18c2524c1e5027d28fe222852e9377029422e45838b061d0a49dc9bb1276046c46f4a2b8fe2046c40049f580d6052c01580d4918f231c2d188c493e719dc32c49ef8d5a3c2222fc44d08bd210e2b083bc8f2719dc25d43ed872a17a405682c887cb0f941f680348e8b024c04887448ed3210c3c9471f8ed201da016c093011a00b400d871f08b5223e049808f086d220e16c85f890f7223c43d851d1105223e28c8521111d278e18f8632860310e418085d70c2927762ff862a93b3093427049a38bc23b822c2c5850e912666046808f03a51fce1c7808d011e1fca4cac0cd0126023c4c38537086d262619189aa92f30aa41528df492db1eec79389aa900737a41538e7e8fe708240e847e18fe61f8408d88028ea717343a9479188da1e424b4c96912d92066015814f130e25e440c496992d2382c0d98de492db25b472a497992f214443f949878126023c4c0c49707e525e60158979032525fe32f8f2492f30234047817502de07324b8c08d011e07424b6ce05036a37824b4c1ad035e372a4b3c1b31bcd259639e8138845708ac116865892c7153429b450b80ca0864285495f8b1e0ffa4acc2df03d23ee24abc6690d3d0ad617282b5129f088c14c476187920efc750439b876a1d7c3b08f2707363b5a026c04d0105251e2f0862a926316c42d68b16925b169c2d585a316211f2e3e587b88af715742bd48ab8ce222aa0aecdd502ba36f2495c0ef1ba5211e23384110f1a0ffa3fbc2a7012e1fdc42348ab89be22aa487c039013124164ac809691ef17941de48c98bb6129a1d2c3bf074923060318ab0915f016c01a48ab8d4e3c6a44fc0c9018e184a0abc2d105fa055c423428d85a2086c152828c913b11d42c483fa9133042c0a742ef85de0e9244ac3230ec1220605681d4826304140d1412d82620074096487f8bde1a7a43ec5d70d3121e6352869890eb177c31948459e36191c27048438ba20cea41cc39d071105160a288378cee130a419c6ab063e18aa417c0f70ffb3bfc2a847fb8d521a623f6c6a90ab11f361f484288f9311341f947c78ac60a3a1f0c44d07c11f162b380348f6f1a5c3488628834b19740d247b38d561a623d8c5670aca00d23d6c5570f57081c06a42af85f60aba3d4c32907151e9e1cd867a8f4701943b98fb31eba3ee400684508f3b023407780d48f372e9c77b47998f36077c3cc479b8f3638bc0f38e588f3707940f081e91c611e660f181e11c8d1e461e984170f1f0fec3c6c96900ed11be03184ab08de3c1c09f478b8ad20a3a1d1c2d507620cb405a83a28f1325a403a416d821605b2297c52f0f0f125c1f047838bd2117a3bfc61b1ef906761d881db03391dee24b852b07c11cae2ec872a8173068c05c811307c11de636780768eef02b40e84775807a01da394c6150e52184a0cbc571032d1896312832485830b042f083248edf2a7c1fc476d884601da3b5c08905b625fa05ec08905b60e0c05e4769892611421e5c0fd03e21fec09c43c787960f1c34c47678926095a3b2c17504191d6e2f086270d311d662ed84388eaf) (q (ReplayFast.packedGroup 6 0x3f402f80e705a63e12020c4b1037a036c0c48151013a01a422a82c10082026604c8d808083027402080db096206240a880df109a07640b586c28583036c0428069081e357212cc0cf1fda01120dec0db06d904060da81ad1bc5026602080fd03b2026436f8af30271036e20b808581b6225c04240db813a021408080db00da06f40aa8259077e29bc2a684231d1a3a9c76582d301c62a5a12cc1bd00da108c7468ea71d660b4c0718a5a837b01ac0de41f985f60ee206dc25901b607e212cc3c9019e03142f0885a83f3225c12c83c900d207e406780c500d6009c0c48a6f041a153c34c8395053209e42118e4d1d0e37e474e815505521f6a12cc3c900d207e416080db04b2225a160c0cf018a0b0212cc0c5031229bc106854f03f7072c34c40db8806083c06d4101810a04042118e72837b108c7264101820206f20b5c53b02d506f60de8085013a01ac72681d901fa057c070803b080612c403987230d9e14ec7a886450946133c27741bd813a00940d581ad0202068c72e41018846021206dc41d1a450216034809d020202146bf80db1b5a14ec034806b1ae2054c44840db80d201ac6b8809d020202146bf81d901fa054c09d8af30e2236b4074816b03f606ac0da80db1ab505ae2a281bc81b703a4034806b1ae2076407e815302761bf439f8f0500da362c062805f003202bc0b58d9301b60adc24284831b2e1f64169828a82d703a4034806b1ae2076407e815302762bcc388806d1b16009404482d91182120438781fa81b7031400c80af054601b40348d8b056e365c16980e705fd02660da80db0131021603483c51b5e01ac6b880fd02d636b4537806900d635c41df8d9b03ca01b46c583c91b2e0b4c12c80eb091a1acc32880851af206fc6ad448d8312295c0348be303f2120424188890bc21eca205c5e109c105ae03483c51b5e06240358d710a9a36c40f3816a84b3062403680691b1601ac6b880c5004a047c1068db107920efc6cb8d9b1b5a03ac234865104b10f16034841f1b5904060348dad0202107c6d7410180d236b4205809d00d635c45f181f9020205440a981371afe153c2a68db108d20f1434c85e908d201b40348d8b019e031424685c505a60b7c1708d970ec218946d945c58b8a01b40348d8b019e017c0138fb91f3e07c414c8d928b8b033c03480270112022c6c98dab0b8a0a6a246c0cf018a01a40758d970bc20f2419243c580da01a46c580cf018a017c01383c5041a072c1ca8d5b0532021406f8fdf1b2505ae0348dad0a9a36c4234854f00da362c5f181f90806033c062805f004e0db45588699078a08340d581cb072a356c14c80850082037c04c8d9311061b6a080c0691b5a102c29d84a300da362c0358d710806033c062805f00520064013816b0faa2a142a7854d1b62079c23481010cfa0db453083f1078a1c2c10687e703960e542d48d5b0532037c6c982d90919040603680691b1601ac6b88be303f2033c06280270fd61fa434c83c5041a0e540e082991af204046c947e98b6617843f4489181d22242530c06917c607e420184f30d4e29841b6416b813a01a420581891b5a35fc074806b1ae2076429d805f02d606dc04e4a85813a2a14205489180d201ac6b881d900be22440b5c1fb0e222bcc0b54a8580d236b46bf80e900d635c40ec853b150a2bcc388889103f52a16034806b1ae2017c0b5489180d200940d5870f835a0962361c1b50e1d133e1be84ec8817102c1be8069099e36bc2518a84899f131c2668a5f1115102e20184a300d2133c2778dae86db01a4205836d1b45102e0348aa8813b1b0c2058069013a368c034836d883236b204ec40b0d8601a404e84091ac90276568840b0962027428b8403004a00640c1812f068e16341bb84f3156e0db44488ad780da2b56339859a9553103c5544ad18d86102c03680691b1610246c446c3883a1b0a391c1590e4601ca3d9c7fb0f651b0e20b840b08463b022cec5df1085102e258809d0a2e100c014802500321674558818307e204bc1a384e10306193455b840b0cfe13ca2cec6c30b3a105c0348d688d87103c2ce448d8d8612322cec06915a21672569c21904ad2b4603481f90962027428b84030052009400c8ab103060fc4205812f0cfe0d1c27984e1156f01ac329864709852ab6333867a952f079c3fa4a9181c60b4c2fc88c10d9e001403944b189622a2e20b889690b717a4192409d90b6105c04e4a63843a1afa530cab10d31027604e889710b5264e16c899294b707943fa485b813a12c60348f0e84b3068c6bc420f8052006432e83f0813b027442d84b104b2083a205cab1151509662018069081e10246d382591b722ac42a581831515083e04e885b0962100c0348029003207e46d68db10306152c20c8aad1b45027642d84b1041e0274205841b00d6009400c8ecb1c9a060c2a6812f025639cc1a381ab01c205640ec8a911d0d027625881830962216c1078a630a9a152c54b8a6101c20274201806b004a006452d812f0256197c1a381ab0d322ac456884111c922adc7414ad181c201ac7258e85156f07645484ab1805200642f283f0952f0274201802900322adc73784111ce1298e04e84030052006454b8ab10822298c7638ab783062ab655683f094c7153c5314ab1805200647618e7507e2060c2a78aad8bca2a2a54bca6100d6) (ReplayFast.packedGroup 6 0x2e525c7c39d13d2146c4f34b7f8d46255c5bf851b171d2a7654e850f152929b6056845c828b13dc0a284ec8e1f0e74387838894d729b42908a6a956b2ad45654b2f8cd2292a479cb210a422cba475c8eb11e614844764adf873a27c2411c39d070a208c351410995b2146c56f4107820e042432c4c2f83a230ae0648214984f080406a4b6d93560e7449641cd842a07323bfc5630bba1dfa05ec21d017910ee24f843a960319945b6496b89a223923cdc79b08b922a64b584d91151238e58084d911c5308e2d185ad13a9307e22b81d28b7b15742de4c1d8b4a2eb260cc1eb12dd305e33a85968bfb266c11a89de856317f41584c1589d210ca609c66b14451e6e23c879a981f28ac34f4c0b8cde302635384e71e35301606485389803135c46f4bfd88aa074a5fbc6730cb209662b58258972715b45c94ae795ce0eca3e5c6630f951f462f089e28f4f0a143d387d08ed313244b9457b8ed215ea5f9c23f049600d25f8c67504ce2fb62b5859a97d317842304be5864218b25efc27d06951c560c681ce80af015c38a4bdb97ae3d6435148eb8a3614744754acf8a362b3a5ebc55d0b7d2f4e07981d4979f225419e4bcb82de05d40e7463188f618c477b4bc78c662f1613d842c9783073c0e88bbd80a204ba5dac0c90a6d2ebe76f867a89ab13545824ba789321962128c12904a20d2a5cfc05503a52e761f283bc9733143c59b4b9384c2166a5c5c6750b352e1e2ef8aa69707177c1d04b81809e0a025b5c24f07412cce1f483bc95f3143c57c4b0d9682134c5834ab5956a2b0a4d7c9c31372134c4d74ab589a62ad24dbcb0d172a2e4c5b58b8f07ea17cc7674879888a1162266c9b90a1e26da263c4cd10f2131a4e6c50f166513365908b3f099a2bea263cb2b098e2c124e4c6630cca29324e3c55f0bda16fa28cc9c7139a14644e449c78a3a146c4e34b098a6a2ada46bc4d70992134c46b4971818608544b848d991b2134426c8b0891b3236426688ec96fb073c0e980ef04292b3e28e8ace96f7177c3f54a4f949e1a7a421c5e510852dce2f785bd0c6a1a7a5b8cff308592dbe0c984c296d309d42cc4b658a42146c5b54b618ace09042704b5984c215b41174b3188f618b2460c5df11812c7e2f98a851eb2255a547c5df151d278e35589e2963b28442878a1292eb25d42878976926f24dc2878511127124de5978513126d2b06316859904ea10c254bc2f9152d269e4d38ac096332cd42878b3e962f2cc42878b38873707ac1cd4b13898a10c2588ca370fb52c3e2aa87729617147434e4af184f218ca577c3210c652bb62898b3e8f8b0e8427083ef0f892b9e2f58a928b0b161419f4adb8b622bea51bca370c652b46576863295631584554c67514dd2a5e0f583b886130c841844a9385f218b2318c3db0c612a3e3528628951708d419f4a858abe17cc2de4319863218ca537c2670b352986214804f08611f6e23d86168dcb1b943e9438d871a1f6a42dc85b0cf51d463a887a78cc61e9a428c02710a120fe013883e94bb00bc01882a101a63bda52dc18d0f5100860188021025d295e0178f30934f143c56149798cb61a9c34c4967934e19ea4afc6a90aa1256618a82cc9263045c0c681d287bb0f7477b492d9e3a1c82460c3dd07aa0ef244bc6530c8e12ea421c3e91085224623d8612911319bc2ca48838a36147458f48798992134c57b485b95261eea426c49b0cb1212e26184bb028613da423cb8d17622c745b883f50a323b3241bc49b028e20da3fbc7f71725200e44a83b88fef146c5c247eb8cb621e23f4c6a90aad1f9e3d48f1d13551f2e3e5867a8fb70c4416647d987d611823eac3e908591f1e2f889568f670e744ce478f84920e823bfc24909c11dae013884a8ec308a417682a08e47132446d471186260b32387c8230d3d03b607280ec80230b54008470b83c21daa05ec1e101791bf64bc88028dbf01944ac46db81ca211a237c1e708dd1b3623a877e846f038c11b46c380862e7235ac1e30fed1a6e23a895e8d0f168c49846818bc218ca33ec0e90d0d19b623686808c4b17643e3443d85da10f2307c27f0c5918362c784828b8b021c04487a88aa711f417880d48a0f08d415844ef803a00c41f844cf8caa166a265c5630bb21382258c0e3090512360af803b0339121623d82f10b961842241c78f0d69040608089671cad120633686670cd62ec21e5c0f70aa50f162d785a90b662e621b6ca8b1e1d0b662d085af0b5a2c62160cb13125a2c3a04bc113012d0afe16f825684b315b401a420f8452141a0dec4790a0a14d20b5c10b1fd1037e2ed856f08960a3a06dc60d01a6183a04ec055015d021626584d1167d01062c7869a804f01ac013806901b629746b94027810a105c01340298c8218ec261402786da010420180270962021404e80df02aa00a209dc43b1ded00a6014801907e204ec2b0870b15ae19f4279413b80da01a4430858d1b19037e01387de81331b3434e4041881e0212013c085013a12c406d81bd0082103c0c4815100d2026401340cf8356068a013c4030312054407e806d00d236d46c68d811aba11b41e981d901be3664013813b0dfe2a7c2c68400804f01a412c84a3095636e4547818900d236040ec806d1b1a083c0a880cf004e152c5588699057e0a641e58d9481bf07640348db508da022c0368d8d02a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1974008810f021a19641ad837e8023177c5b089e309ee0f9c1f780c1037a1154270802b06fe2ebc00884a114a6074a008c02b022a14cc22a823109ee06ac06a83a906421e6431980110d22012c28c8b98837b00ac24d814302062df406a869115dd04262ef84e1046201f44f18109037a07164d78ab5161a135445488e314d629a20dec5df16c204241f789e300fa0f9c0608105021606f427b8b99038a0e7e554837e838b177c0c684e1038a07321aac3550cb1073613c862c838b08c42f58199009a085463588eb013222b20dec113021613dc0a1c4bf0cee0dfa084c5df16c20fbc4f1807d07ce0304082810b09c200ac27b8c4b0c4a115422381bd097a30f4584829901aa129c19085eb0c661a445e981d503d62c1c5d38acb16fe29c2060c03516ca023c04680c3039901f63b583ef0bbe2d8408483bd0ca6193432a856500fa050c01a8227011e024c060888e80fb042403e85df08b2177c0c5cc83074104261f785df16c20f9c08486530caa062c0a18ab9006a023c1f94143824610ec0d0811507e6050c2228536831704242b083e70bbe2d8403e815113c60fbc0d5818b019603341d48535109613b4263836f019a14d4065808f053e2064135839f10f6215a0c5c1090afa0f9c2ef87c50316191c32984c5098e050c25f418b8bbe04242be83e70f8a048c32a865313c6062c08a814102862f2c3db85eb173214cc27683a7174e2a720c5c5df021215f41f387c50ac2191c32a864d0ca601f44f183ef16c219740c6810b0c6211740e281bf0d320dbc1d38123098613b4299818b0c4e183c2f58b9909da1b844798c5f15951b8604c89b1171e1b82261c7f705f218b457484c28fef211c5cc8acb12ea31c43fb83b2908f272433d87c30baa287c37089e707651b8662d8a01013118c6085812307ce01f44f185df16c2197422a88c11e0605d431882f9061a130c0ea84ed03d60dbc13588d907721d7476d86e1108e304c4db8adf16c523662768acd11b209fc1b641098bbe3b840844a9d91e62b2c56f8ebc90730c34303862c8fef1d7c3ae874f1db62a045978839050e1fda084c5df09c20424529c69115e128360e2845c82eb3bdc23d87b682130fbc2ef8b6107ce00d40918109093e06845fe83f282130fbc2ef8b6107ce00d4270807d053e278c08484ed098e320c1b781230356294c0e7817502a20e9c299823104f209bc13e862d073e17ac1b68a0d0a3314644794a538246042c13e8abd08b904261f785df16c20f9c27089e30cba32241b7810900691b864e48966821308c413c827d08ba18b42f581090286126c09181bf0312045432584be82130e9c02281430936048c0e786e10316063432c84c50ce6287c529810915be2a744ce89c2991301f4641c27911810fbe2ef83ef16d501f62ef8563077a13843128455088e30f403e836f190501f604980d5184e0c8403e4c3d861a180c31649e38bbe278a025c4550da6012c1b6462786420c3431340119bf63a7c7558e5f1d7a03740084bd386da020c0248bd296ff0e745bf4a538132294c62d46278c4e30f2643c5930cb132161ce88bc8a5f14bc06a4c83804e203a5d3c883013101f603e80f88acf319450e42438ace090c2704b758bfe181c15046d383aa074408286d296cb016409748f396ca23cc5ba49e7873a279a580c677174d12062408b00876f1efc1db4c81833218ba25ec1bd097931fe1438838855b0a1c15645838b0616fa63ec5ff094d31ee1528720909b19cc4264c4b8ac6177c2ff84a714cb10f42cc4127824e0172084c9ad021229946258aa498e30e7454e4a5794ae0a6237ec6fd1d2a37c41558e7a9573024c638484b8ca6191c2b381450986206442549f38d2218aa460c8c116623bda3c9c6850f2525461ce89508f272ebc3c948d991b22ae2092c393024a06840e9443b834210ea3c9c49713e505160a2879298ef0b9417584a698eb0b9414c4b7f8dca2dfa1cfcebd1ca63a4c72f839f1d3d241e0858192915b234448388bb115a0a1c3f34c7383a23fc40ea4c7187aa00d2534ca6914ed31b617b83ac98d7276c7088d6b02b2380a4edc9db1aea057c71b49db82a605546c1494d93b62532633cfc100892d8e350828516ca2d8a632ca1309a62822363c6c706752cbe59786a098c70bdc30b4b09898a12f4263484b8c8e194c4258b0898c30e741da49e793ce143c4f44c4b9e3e26aa312c5630bbe189421c8223189511262248458846f36ec74f8eab046e3a4a62fce791d7a0ec47554c5b93f2146c4fd4b09844e2c2401a48478a66211a535c28716d9146604c8f230a3225b45354c578cea2ebc32c4acf95be281255ec1bf0315294e331867b01321ee428b8edb0f0e30c246ccacf157a294c74948d791ae2362534c4d314d12e665cc8b4098a7043c32c49db93520a1c4ed4c4f8cee2132625c4390c060a62623c4e10caa15942b3834b188b049401a4ae995d211f40d0853498870cbc1988034975f0ccc5d74c3f869e1962454c8a909a92ebe19a8034967f235426b8afa9363198c5d745198a3226c2574c47d01812a9634e86a30cd22a941ce8ae88133198c04c4a9180ca2a42479c51d16c5220e44188f289ab239c26a8b3e987b00d406a847f0a6630e60d083f2940328042f989fe986b19dc24d83350cb130c634f8b8f0d392e5679881d2961b2c345af4847908e) (ReplayFast.packedGroup 6 0xe746078c609183196c5ad47ef8d1a1a4c31947e19846273c2d389d08aa3141429844bb81ca038c682421f8432087c19d425b8432096a22fc3150d01107e28989348827086416984508427117c60d41b588d203b2046c4c511d612ec3f08413083e154408b86950d1a1a4c3198321063e1e74047808d13321fbc10981b48f3b1a3434989590c76190446045518cba16c42698b38883f23ac25d87e1098a256434686930aa228dc2ac841f0a5a1e74479441f92b21a343498551146e1564319852d19b5104e4b98413083e34c24b9c65b1609236634686931dfd1f8646c865d0cb61f8246cc65d11b216c42d98b4691b31974417cafd0b5a2c0a3f0cb4916b616bc58244bb898a23ac4ac897309761f8441789e313b6236247dc5a711f520be262865d136e20bc527c9f30b46300459c49f39676135c47048d991b21f8608b86950cbe26643f048d9898a12ec4ac8b1300fe035446c89e7936e278e32e865b10332d245ad85a116a120260c9802f04d512ee4ac863f0c7619042ca859b097e12ec13382f508fa206440480d493b71a343498a36936f19744db85a713b316b45a149b78cba26be5a389878b462d3a4b9c4c50e01256631d864100d612fa479c693175523ae32d8b2b0cba1a34349865f164626d42d685a316522c9459686290c6617fc18a831f164e25cc55f823514d629ca417c68d0d2620ba471c1bd0c5120be0bf882f0fd9236631d868d0d26190406488c19dfe12ea456c67506cd0f6e1ed85011ded04c609883f289c309242f384e08097012c01a41bd88fa06f2454c5df0c510c0e07186210605223e34b81d085fb0bf4785488d8d0a1a6242bc47d10ad12f62b484bc911711ac3f248878bca0e82442c5ff0f15220e34a81ce90631634418487b8ce62e4c5f680348c1b11d4306487981b201da439c2f1054106d64398c6f036a2ffa439c1b3035a300a0d7cdd51c0e06bc708439f843a11d41cf485785ee184a115c22b05310bf679d82fc90a71634241484f87a611b41fd421b807201d20abc21b054a055a425c03300620cdc1ec430385a20c0a423c3950bba25e238dc0e90e3520fe085814a90631e8c1fd86bf801e005435f48298bbe20ca40ec6970c65202603f8430900f016c12947a789921e9a186c0810619200e13386750ffb15a42cb47f780b62ae2258c2d309611f9607590508fb70184817440781d60bfc245857f0e810f0e23384a9080d0a7623683d307f1066e07f81d7033508b614e8299045a0a3a1ddc3c307761a6238bc1e70e2d189e313875e8f33038c03b47938cce3caa3bcc6e10cf213c2370ca5f10d51b0e1ce88088d8319e41bf463187321f2a313c74f070f0ca41c344c794be222c2638627110d14660348430898f14644398a5f111601ac56b8ab71546145c26284c68a6b158c2ec8b328a2b0ca428a451994be14d4251851909e1189e013884f00d2168c3ea88848c4b00f4076460f894613c2285c03d0a161de22cec46701d914d628c853506d2207229ac06b00d2297c44587e509a214d44ed8667100e3ca419488308a6b031410a836b103914661b7881c89db01b40358675171619541b344c780da16642f580991119130e178822b054112f62eb8c7c84a30e4c12844a18d5a3d6a22fc0dd0d850f762ed845e8487179c12143bd80c63e121d1c1db07450e7e2c786c100810d564018254861b13942184237877a2d841f241c587221a620dfc11b1e5106f61758cda83172f3c630417595a218a2060c56113b101f621e859e802319742ef801107260934270837306ea193432a87fb04a225c43b58c468023177c0088395015a09244ac40118bbe004435489e30c6618a417c85eb018201f441f8851004e214c414866302870e7452740c18bbe1aa451b86290b3a0ef422c85630fb501f62ef801113461aa4319832100fa28dc4f183ef16c20f9c01a80c109e60354296883706fd03062ef86a90c660c841018eff0fd101f635487fc80231dac03e89e307de177c5b08011077a194c2b280c1028605d401a843b10f214da0bac08f01260fca0a1c4f7130e2a8c0de80348183177c00884590bbe0ef42b1818a809b23ac5cc401180fa13dc4f183ef0bbe2d841f380c10022194c2b1857d06fe013421d81a107e6111429b8109828e2a8a026c37f0c8e194c06084f7009a131c084814309ee1174024836d15f22bea0a1c45507ba05d461741098c8e195408581050212050c1b387190752020c1868280828709dc22e836d037e31ac46a410988aa0f740ba8c2b03a901361bf8147097d004603e80110bbe2d841f789e307ce030424f81a107e6111421d802b0cba0dfc3c985368023177c270823100fa278c00881c513c601f41cf85df16c204241f789e300fa0f9c060865d009a043c081810d06fe2df4345835b0cb101361f381430bbe2d84008810909c20fbc4f1807d018200ac1bf8baf009a192425081cd04f20ea417b89f316f907361378366809b177c27084f70cba073438c804d04be0d520e6c5df09c22e6427b85df16c20a7c299827904fa09bc30c81cd033208544418c5f046d050e2ef8b6107de278c03e83e7018213dc0a181bd828e0dfa0a1c49b0285004608485df09c22d841f789e300fa0f9c060802b0cba1a0c3128447187a0a6425385eb0022131c2b3804b975e313a008c5df16c20fbc4f183e70182)) (q (ReplayFast.packedGroup 6 0x374423e8dd71b9e2e3c16780fb005e0a846e382db1b96140c2378dbc80272e3c1678025005600bc06a82a11b8e0b446e4861100262be2308c3210c2116462c88c86971f37145bfc2d31b920b7c6e582cf1ec52d8e1678f54967f0d4c6e54b3385b6371a597c5870c72373a593c46b05c63ee255ec089054a3d0a074c0e501d22af215ac2b51b8d2c3e2b485cb0b2d2c366e885cb05412c2607380e3157b37040798d5293eb0b5c79a489986a2372a373c42301ca11a43ed46b189560ffa2c9c159080b09dc6a9427b84e6372213ac151095204e46ea81d9031237020b9c2750d363722079c2771b9e37142c681731baa061c6e6840907a210146eb847307f61dcc7ae89931b8e09ec13e827f1b8603cc6e441739ba605cc6e743bb8cf213da13dcdd304f6373a079c2f1012203cc0348dd30776035216ec383033d05ee6de835f1b95004e0448dcf00ce035c06480c70186004c6a980f301ea374c6e08dc908ce188416882a51e860bfc0ee87411bae15fc0bd8abd1ba9004e6e780d7007a105c03b86cf0dae004c39f8dc905a20a9417f86211ba5004e6e989f501ee37046e980d71ea2260c01e858701122fec5fc8dcf0db618e425180130d6202ec16d82dd1b9637642c885930dce36f40ac81388dcf0d7c0a7810d18a51ac603086b10bf236f40eb81db1b7e372c1af88988927124c03b42fd82a205640c98dbc82ef0b4415286e705f905b60f381e303ba36f46df8dc102da05dc6a9411185e62fec5fc802f02222c2432c8c4f0ce609aa584c02f05e616441a8826a95fb260c1a882631b9e161c20b83fe95f7058c03c4af984de370a572c5b9054103d603480f495a3124c12e4a639ba627d62338dce915f0d5c6e243d987b222ba37ac3571b79101603480f3030e37346e78dd307a2119c202881504f611f406a82cf05e20bd46e386f51b8905ee0ec81d71b7a36fc0bd8809896620fa37dcdd502f62b921ddc21905a6119c075847d08f6375c6e8808b077637040ee858d0df512960bd8dd48777119c38f83bb0ee63d7412b43bb87a616341fd41778e3e3724075803d00ee1b3c7b481771b8a0b4c56941778e3e3724075803d00ee1b642bf86cf1306118c1dd85870e26376423e847b1bae3744045829d094612ac2528dbd1baa05dc404883f06be36fc6e581e115a10eee23180eb209a374423d8dd90c3e0eec247497381e624ac6a9871f0fcb00f42a046cd807a1e422a0c0e500ed09ee0b98dd5030e37341e88dd90d36186c6e4827b0d9905ce40a80f300d21f94007801507a637444b9854108f605cc2c68dc505ea03520b9c0f30e3e01a423383ff094612a42528dbd1bae05cc41f89f5037a1cbc6df82f51b92372c0f08dc501d61bea3f2c7e512e7376434d89068fcb03cc38f84670a820fec1fc858d094612a42528dc51b7a375c17a817308fa27d22a0c81501e601a43b98f5d0fca3ecc3c0871f08ce11f46eb8541113a241e13f8dc8913b03ac310848e8fcb035416782f105ea371c6e2821d0f131634228471f882210342028d531baa061c6e6451f854a0bfa1ddc41108ea18e482683ff0f12374428f83bb1bad1b362c48dcd12e6102444e8b0f0b690f6e23c83da8bf7022453145f7802a0102229c0eb05c2104430643cf8006003438f43bb88ce17dc16b861f08ce17ec2dc86cd17f62fe41e783d11e06373422985051b7e07840eb81df1b9637046de82f307760d7c1d54789801e0b5c30f80eb08ce019c571469b8b12103c233869b0d9b0fec7d986cc8d37103c233869b0d9b1e043f2469b802a002430f82d701d61a6c17f82a30b12103c233898d1f3e01dc2288d531b8a09c46e182a51b8e083c2dc86cd0bef17dc3be87e48d37103c233869b0e811c4e6e482d701d610443068dc504de3724208846701d6370c01e80770db21a6e2bf87e482f305e40be8d53082a37521cfc4671ba505261cf8dc10292042c6df81e11e9a372a1cfc1d703b636fc6e58907073e37141798712873f22647da8dc71b9e241c0bc8d5302fa375420a84a302a20e7c6368dd8873f0e7c34d80090f112bc60208dce89b30e5427d40a3872a028c0ea44d589aa134e59f84d909a62372577c0af08c10b162f1831505892b3e5628a69873a29e24aec95d148a29342d18a5892bb2b3c4a8c9510b4627f41ce89ea92a329a44ff48cd92a625444ae48bf917e2332574cacf14b11aee07086ba95bf2b7c15482a51bbd2b7e6ed82a71c792b5e5ec83b117b9231e46388ca95a30b543ed4abd88ce1524206848e956f2adc2c5858d1a752ade66f8589199d2ad6207842317c51ff62ff87fc917f321445f4a9d873a27a2538c5d718ee180c3154a69873a27b207ac0f501a921a640a85d70d4a18cc43483211dfd21be00f803307e121a6013880f86e2203a0d7c23514d503062f280c0820304040d7485f849a2e1a40ac9a3102a21bc42f85ad10d1297e2f0862892e31a444b84a5385520a9c70a49e38bba1d124edc5e91dd5274632586550b291d2e3a5832a83170ca40c5486f8bca3b8240ac81506e221ba49ac93513a235541528d5893a30a9c1548d86939f1584337859b04de2a9a4dbc5e5154d133e32584ce92e7370c2bc8dcc86030334065809301220c024acc36b102924d66ab8d85055636423e2c5e50f8923ce0198031066d1fae2f187ea858b0e4412282c491d7) (ReplayFast.packedGroup 6 0x371400e8dbd03be03d46e48b09016a161c00986b881eb055c6ec801d1b7a077c0438dcf002603ec012802b05d614040b880d501ea03dc6a98dc11ba6056423383bc82e3055c6ec801d1b7a077c0438dcf00c6004c231847b08fa40cc6e88dd71ba62a7c1e984ab081e0fe205acdcf073e372405a8dcb1612055c6ec801d1b7a077c0438dcf002603ec012802b0d66128c25584a91bae375423e872f0dee06642eb85370a9618ca05ac1711612055c6ec80d11b8a00746de81df010e373c0318013004a00ac0178a63148e194405a8d35094612ac6e38dd705ba0a8406a85b90b9637441e9844309f230120b8cb0902ae37646e782f705e2372c6e3839f0169055e6e7847501a237142c7801d1b7a077c04380130a021ae2068c501031a055c068801d1b7a077c0438dcf002605c46ec82771aa6162480b4171810e00746de81df0026018c0c6815701a20a2c7828dcf01f61c5c6eb847d027d03466e7801d004a00ac017846308ea11cc6ec8dd705ea09ac06a8335022a127c24d8c04816b373c00e8dbd010e077c07d80130d6612a46ea84ab1bae0ef40a88063065a02d45238f530eaa0e0c28481ab07460ebc0688dc082af373c1cf85010b0e00746de81df010e373c0098277202e354a0a4c2771b8904363cc80bb800e095a059c3cf0d7101061398dc4803b373c00e80b31bb20bd46e282f11b8e08740098789003a02cc6ec82f51b8a01940858dbf05ee372c1788dc7070608741758dc9161201040698087002603ec018871d1f3e3eac7a98fb90522067c23685b9017502ce086871d003a02cc6e482e71b8a0b946e3821d15e104360858dbf003a02cc6e482e91b960b946e3838305ce371410e804101a6004c07d80311f563d4c148819f0b7216ec05dc4f91dee3742059cdcf0166371405d8d5300c2042c6df801d05e6372c1768dc7161201040638087002603ec23a832d0e161cfc0d5810d075e0ec43b28dc0821b2c244fa40bb821636fc00e80b31b8a0bcc6e582ed1b8e0e0c6e580f31b820ec4584815704e2370a059c503161201040858dbf010e004c6e7858f0d71010600e80c7021636fc0098025005602cc0f181d703c2375c6e08dcb0e5e03cc1798dd91aa637146e784170c1900766e780411bb200ac012801d01aa035c05d8dc5021636fc04380130b1e11d40868dc103ae1ae2086c0d701e624ac05ec71f0c1a354a020c02b004a007406a80d7017a372c05d8dc500ca042c6df8087021e04340098bfb17f205242dc81711ba2010453186590b92371c10e81f10e3a3e7c7d58d351f720a440ca8ae4808302f40208dca82e3171c0208658829300ac012801d01aa035c05e8dcb017637140098c630c26161c30c8dcf1ba6119c207848b0de20972020c363075900766e78dd30176371428081491b8e118c032810b1b7e021c009801d1bb211f423d8dd71ba2078c27f8170803b0874231810b1b7e004c00e80410b1e1c942fd8a9f03c60d946eb83d308f237420a4c0bd1b960fec1a9814887f7118c05d8dc500ca042c6df8087002600741968fb920663d747d980b105ba37646e78dd30b1e17dc1b2c46301920fec31c8403081a354c252808285bb118c017847d08f6373c6eb8dd109fe0f4c1b240bd81763714032810b1b7e021c00980fb005e07842c985010d621c2405e846308fa11ec8198dcf1bae374405884ff0d6a0f4c1c18611088502f635887090b2614040858dbf03c202ec6e280fb006200bc5318899017a374436682a11e06371c27c82dc817b164c44c8dcf0a02042c6df80870026078405d8dc500ca04340878a63206602c4358870901f600bc1e980bd0542371c1c184fd033d02f60328bfb17f216e422184f9097219642e480bc897312e429c48998b2614040858dbf010e004c0f080bb1b8a0194018810f14c640cc05886b10e1203ec0178dd71132374427f86b50706371c1508ae58b72110c1e98dce913336fc09d86cd80ca16e42e580bd817a371a358c501021636fc0f080bb1b8a0194043801314c60a2a2c9c5010b2518462dc82a11b8d164e6ec85031b9e02ec6e2858f021636fc043801303c21ae2281c4751b9d02ee1ab80ba859f11d40b98d53082216247bc40bb9b9e2fe45fd810f021a00bc13585911bb2042c6df8013017609dc6a98501059e078c6eb84791ba2374c26187128a0303a46e9436595ca110a167cbf917f6164413b8d531bb211d42c38087202d02ee5fc8bfb021e0434017826b0b22376405d8d5302e6374a05dc02b004a035406b8bf917f6043c086802f04d616446ec84750b0e042c6df80870026405c015802501aa075c6e0892b19b61c4a009c02f17f62fe41678b8f06ca3764281826b002636f4086810f0b21004e167801306ca37640178b8f0a0609ac3048dcf017603ec280813f8e2e04e409f8dd7094612a429b8dd50a9a164c6e04501859e004c1b28dd9005e2e3c281826b0c12161c6e780bf0dfe2a7c6e9840f07f61ac41ff83d31bae128c6e885390a0214143e44503971e09cc6e482d51131130e6e7826b04da161c5b48dc30d9a354a1b2c365171d11be2ed878a80272e3c0098dd906cb0b5c13d42db86ca04fa009c0fb002611f423d8dd31b9e375c6e8840f05b636f4255871706cb3c1c14e42db805e2e3c16782db04d62fec5fc810f06ca0d7c6e584c316650b6e009858708f6))) (q (q (ReplayFast.packedGroup 6 0x36f40f280d701e6354c13980f901ea057409c86cf1ea229242518dcf0e2e375c2a6819e827303cc6a980fb80ce035c3b640f582721cf4785407581a2002c00180b31b7a079403380d701e6354c07a8dc901ee374c6e0841b02b2259403a40f581a2021c6df800b016636f403380f31aa6004c07a892b1b820ec406787f881eb019c06b80f31aa6106c07a86d90afe10fa07ac0f30226354a068c0b31b7a079403380d701e6354c03085f90d9e374c06881131b9903460598dbd03ca03cc6a9806701ae0314061801317f62fe41a68359017a370c01e84230fb502f611083d8817702cc6de8dcb03ca019c06b80f31aa62a840598dbd1b96079403380d701e6354c0ac8dc1125603dc6e48dcf082202ec001800d0ece1e62059c0bd0082373c06889831ba602cc25180f31aa6104423386ec81a302f402086cf00ce02f407b8dc11ba602cc25180d701e6354c0688dd50966373c6eb846703ba03d416f8b631b9503462108afa817b373c6e4814b1b8a0b4c05984a3017a1b3c4c18f6901a21634228801507f9034605e86cf1b92052c6e282d30166128c0798d53082a37542c684b301f6375a05ec0f31aa6019c06b8013017a064c0a8817900f102f60798d531b92052c6e280b30946019c06b80c50186004c5fd8bf90cee053c6eb84b70966375420a80bd00ee01e46e1803f01a208941ec8dcc829f0b4c0798d5300ce11cc07a81dd1b8224ac38f8149021a00243b7872481eb019c06b80f48297019c0798013036203e207dc4731306019c06b80f31aa601841ff84010822003c49580fb0bf102ce009814f115e373c2c680b31b920b4c0798d531b9e004c0a58a6300ce035c0bc84828167004c0a78b3f1b9e298c0b88dc50b1a019c06b80f31aa60b7c07b8dc103b6374c20880b282e3004c1ab814e82db132455f406780ce373a089c03f08361502074c1d91b8103460098151069e064a033cdd301d2019c6e282d301e6354c584841108ce214a05dc0611f721f6c7cf80ba80cf03a417c80f31aa6044c6e9806d01d203cc6a98815084603540b68dcf0d363764033847d08f609ac6eb8dd101a21bd425582db053a001454f86d9029105b66e7858708c603cc6a9842301d21884584869b1bb211f423d86091bae374482687731f662a7c39f87810db2227433e80790a7637040a88215075e0c0c1828dc70546083a0abc2d10a3d03a60748dc8829310442a0413f85fa3702074c04101d216346e740e981e6354c0748dcf082e01b46e2850104f2370c12d8137807a124a074c04101d237640798d5305c214046e78475082e120a074c81501e6354c1758dd301aa03a423d8dcf1ba241343b98f5d0f2200f46e1826d1b8a264c15a411185ae3ee2079c9071ba605240798dbd0222373c1698467081e163444e87811f663e7c39940f385a62c240798dc103b2373c233840f106104460798dc1002615142a486fb1bad03ee0ee8dc080cf0be46ec847d1bae019c0748463044208a46e18dc705a203ec3108abc81f7034c0b680d183ce07a40bd40bd807a035c03b40b58026128c2548dbd06be053a058c17d0296064c25784b5187d018e2ee82cc803b2a846e240139b9e0e7c6e9850100c602c46e28dcf003a36f400980b51b82076407a40b59b9e02c46e2871f0056009405a8dd902ae375c0de8dc901e6354c2c684b0816b374c6e780b11b8a163c2808063003a36f400980d103b2370407980bc80c714046e7801d1b7a12a46ea84a3016237140ab8dd7016a36fc07d80250056018c0ec81e51b82372c079854d03c6354c0cf8dd91ba2163c1e981111ba6114c31c8dc90ee2336c1e08f0504ea30aa088c0d312c5018e6e784a30162371403181111bb205c42c6801301621ae46e2411180c602c46e28dcf0026163c35c81571bae02d46df80250056022c6e884790a0a301406a406382ae375c05a8dbf01a6018c0458dd10a0a14e2031c0b11b8a00746de806300263ee47cf81111bb20bc40f88dc68223373c009858f04b902c60ab8dd702220bb46e382f51bb2022400982e71b922c2400e8dbd00c60bcc6e581e5206602c409f8fb915e6034c07d81371b821ebc3228404827f02d46df8dcf09f214143368dd0826f03cc6a9811105ce044e17a8dd91b9e1c4c6e9411182ae375c05a8dbf022600746de801301f600940158501026e04fc6ec817108fa035435981d903ca37046e581110a6e082c1d4413f9ba605cc6a98dcf04e61c4a09bcdd302ae375c28080b51b7e373c00e8dbd0026128c2548dd5032a04dc09f8dd902e6354c0ac8dc10a9a067c6e8808b059d04fe00e8dbd032a04dc0ab8dd70a02373c031801301f605c423e828b1e0a04fa0cacdd30a0200746de801301f606546a980f31b8207640b98dd902e20ef20b9c1731b9d06566e7801d1b7a12a46ea84a31ba6055c6eb8501016a36fc00980fb032a0ef40ec81e51b82372c2a6819f1ba2078c6ec8dcf1ba6140401783510d36130c6e441e388fa258a0cfc4790aa106566e7841102ae375c05a8dbf0116000c6e8807508f2141436c85310afe33020abcdcf01f600746de87170dfe2a7c0ab8dc503ce12ac0098273032a37241fc8b09001e1aca0cac277082e354a0abc50102ad05c6017808901162c346e34157803a36f40f38dcf0956004c07ac58d01a31e8c35f8400816b373c1cf808701a2) (ReplayFast.packedGroup 6 0x18746cc435d893e04521acc0910aa50d4604386e2869f08643c4434d94a6000a19dcbb1177216845d2432d9322266c2d0898a83630f8c22441a38362068a18cc6a90c6611740788302860b1b943e3403188f23ccc0188fc08607117404e8458852b0a5411742fd889a11ba17bc18d05e50bd62ff8a5e85e7189c1da42ef8a1e228a176c31510e90b9e348881c85b30b644a042e18c161e2a15ac2b512250b7611e824700690ad615a891485b7100c03b42d98a222cda16ac51116690b46473893f0236270a167ca7f0b4e29ea160c513124d0ad61ce8922853f195419a8b9c853b07cc47542918ea20a2a0dec1bd1e450a3611887b2835b06b4630428b873a0e1a13dc46b01d909d63318a2483e307dc0f842718cd62c2a136c4230fc9076e2f481da816f19cc05b426b8d06211a10dc0d90435097601c8878844319e4110425b8bb21d5a12bc5d7110908de1c98c46845313d455242258d1631ca110c6630901028605087d8843b0b4c3c4420b8a0a3c0a102c5e503ff0fa422c41f198c21efc0bc41e7844621ca0f2c3950fd5078e335839d106a28ac35041df88fa184a0eec1170e29076e1f4878e838b0be44b341bd8f7e31820d8c1b1175a17cc5d941b18bde17c45d441a397622ee42f68bb6817302e421b419f8a5e113c06a419d8ac60044098c3e90fc501462268131093e04ac02c805107b9065621c828f05e218520c9c8e30c6505260a48adf1bb9063e1b78369025905f607b821482f7019c32987c882ef0e7479187cb0f8614fc0bb417989ae3c8a0bbc5d518c105ce4b68f2282e326243d0415d89922ab20abc39d0509053e0cb872682970fa4443402180b200841f84149812a2b7c71d82ab1c89007e00f802f025504fe2f78bd68273052423387dc8227074402881ce82231e3414e410d850e271a07dc5bf0ea60e1206bc6a901ad03d632f8c4318ce196206fc43908aa0b2a005c00b078a037c2d885ab172d037e1e280df174103ce2ed848681bf15d41e28c1c806700cc14c829f05e2037a074c5e10ff5035e341887c81a308dc5b087b107ca2daa067c6ab0bc60c6205ec6030e6902ee1338598816f15ac2ca40b58bd201c2059c93d02362702042c0850166135c59040b3810a2caa051c61b0c3a3aa2045c8e70e462372011c68310ae008a03ac18d07060fcc21a8b1e80e7063c19d40718cbe0712033c44d0eb10106576893e806f17a4536401d8bce0924553401388d207a42fc400f81ce0442006c38f0799002e160868705b22c6a003c0db0c2a11ec21c4005888e11ba001c0071b8a02cc6de80f31aa600146e081590006019c06b8013001a372416882d51b8e372c6e78229082e01e400586cf0dd236fa006c0070081002e0d180a309f5001e5bf8002800b000c03380f71b920b546e582d11b8e0b5c6ec82d31b8a02fc0598dbd01e6354c6e780050d9e2bf425180b5095637540f18dd6800b019c07b8dc91b9e000c1698dc512e62be2001ca63000e371400680b31b7a019c06380f31aa6000c0ac8dc106a20e92001c0b31b7a00140748005003a1b5c39f86cf130632c40598dbd03ce375c0ef8dbf001a001c6e28003001e372403380131256002c1ae83611b9e00dc6e180711b8e08a40d184fb0ec21364031407180ce035c14681570b72186430f889f1bb100de033892b016636f406280c301e6354c0098bfb17f202f46e6841b07a20f0c1fc8dd509461c4c0f18dd88017019c00280b31b7a077c6df800d000e3714001800f1b92035c06380f31aa6004c0058dc702ee2be2005c1a3040a0bba002c003016636f403380d701e6354c0308f3f000a0ef2001c0b31b7a019c06b80f31aa602dc001800b12ca01ca003c00d01e6354c0598dbd000e05646e083bf006d001e00680b31b7a019c06b80f31aa601c41d780070daa0efc2938dc103b21aec28981fe800f019c06b80f31aa601cc00e8003000d01c600680378e32019a00ec067016636f40ec8dc11256035c0798d5300f21c7c6e74007803a37240598dbd00ce035c0798d5300c217e47dc8f3f15221b3c7cf800700f211441fa8dce803b02cc6de806701ae03cc6a980f71b8207643fa400f816636f403380f71b8207646e980d701e6354c03085f90d9e01e42088dce801b02cc6de806701ae03cc6a98dcb03ca00346e480f71b82056400e827b001b019c06b80f31aa601840598dbd1b9607940068fb91f3e17e4367800f1b8a2a840868dd300e203ea007c075016636f46e581e501e6354c030806701ae00342fc86cf001e37340458037007a370c1108067018e03140798d53002609ac2c38ab91ba21adc6e7408b80ea02cc6de8dcb03ca03cc6a9806100ce035c00685f90d9e004c79f82fd1b8204e4495400f81e6354c01f80ba801b01d403380c5002602240458003001a371c6e8800f1b86088c3fb8dcd01761b3c7b4825704de371205dc06701ae03cc6a98013022601cc495813e801f0be407982310502019c6e580750176370449580f31aa602246e3800f0006035c131842300ee1b3c4c18b2e817703cc6a980871b7e000c0598dbd00260564067819c80eb02cc6de8dcb03ca019c06b80c501e6354c00980bb1b8a0344044808b0016371c6e8822900ea37343fb8dc3029624ac6e0815901e9052e00980891b8e08a40458dd100ce03143fb8dc3010e36fc00580030166)) (q (ReplayFast.packedGroup 6 0xda42d689c0802f005c0b3400f89a2003c0de40178b5a25ac2d68ac90b5a005c53f81bd16b9005e2d6886710ca23945ae8a7f001f07b455687c30baa1ee476d87bb1e4e199c79589ab14ce0e7441a8451023a046411985230d3e003c24a801688a326ac2bb8514889f0bac06a44498b5a261a20dc5ad0b622c0a0b3cb4702ba16cc417841b02ce10be26e81098cee20541338bf1155202ec5c985690212225c01a81df00f60bac217805b0501110e26888de887f194c5c544398d22155a210c9ab112a20d220dcb4706d62b141b788df16962c8c53c84d1076f0e74210416782ce2ce21aec1a106b9059e5a3836b076e05762d38b4280df05743e086cb0cce2fc4133881503ee259c17c828100de01ec0b3823b026704cc45643b786de30045a58ac514d20edc0fb841a88433c8c3e185d5136218741d943b793623c8c30e83b6883723fc4d884158bd602ea206c5eb1361096612c8364880b14742648098879f12641e74401889a26021fec1eb07f90ffe1ca877687fb145c3f4413f850e04fa1fdc6ad041200321fcc56900cd0fde304860b01a90c4e183831301a90fd6064820c87cb0b7409743d991022a5c1d4412f872a04ba1e9c01f06950c5e18e831686b317844af81930ab1005600a8358809700540254365802a0d921b1c01506c50b7600a82dc853f005414f419f802a067a0c9c01503250c2600a8308829f00540a743d1802a1eb212cc01504b10f3e00a8bf681eb005407a40bd802a02f21e1c0150fed0efe00a8c56877b00543d843b9802a236218bc015062d0ec600a887a81a300540684339802a309a11bc015046d0c3e00a8ab884d30054621423b802a2eba10fc01517e5085600a87c483eb00543de41c5802a1eaa0cbc0150e5d05a600a830e82a7005477f40d5802a035201ac015006904e61a9814c826b0ecc14182f907d904be2f480ad059504a605681d281db31dc07883248173113405c40e3802a065a062c5dd0d3101ae00a8129188901a6354862880bf09a460b40278d5a3c6200ac01506d62042012c15902a62efa00cc231099500561d887df0ed60ef400c84dd077e009c26286e1004a1eec793801500d6054c1e780c51009009e035801502a60ef437084c5004e1e4c415402790220da44004015877a13141df86e10ed6006426e80250f821b2c3dd8f2710220da44008015023a05a401e833e802b005442083bd098a0efc370876b0032137401287c30baa01ac071881106d220041da87bb1e4e087c15f8f690d9e1c942bf871d07721f5c43081350cce1ee43c2853b004e01a402f87990a1a12541fb84ad1b5a11a444e40e3877a1dac00c84dd10a9031612a882c80db3da43678798804b19ec556866510ed006600a806b10820efc1d880c5004a131c10a81f700321b7437083bf077a1314420806d00d2218433281c4803300642c68860803301a42a38d7e802b01ac3708679077a0ec40138841018a01b40348019098e08540fb8e651afa05547048e67002a398c01f83d10c1e04e200ac3b1018a085403680691afa39943708679077a009c0128b6509e21b7419c84a31cc200f413686db02721b442d180150a4a08ea00cc06900da01ac0718159076200940a98d61003204bc1b4881081c70ef403581f501c614ec1d8802700da00941e183d307b205540768e671c121b743128e6081db14ec036854d1d2238740e380ed1bdd0f6603680691afa15346c743d3877a01ac3b584dd095621521e7c369102d0f0e29d806d00d23a346c58e6502aa38640e38ded01db00e407641f580da01a40fa846708d2362c74781590a9a39920fac06d00d23634746815908e6399c2a68e9080d701b403583c31c8207d42338e4283eb01b40358069078635bc013884107a607d41d8802503ee057c6fe86dd1c7200f403b86d90afe1b841e78e430b4e123a1e9c6e1077a13141e786650cf61f04365806d00d601a41e18d6f1c820ec401380c51c66059410a803b0a76167472143c387860f3e1df8860878701ac03483c30b1a35c21e1c841078607d41d8806b004a057c1e7803d0b1a37fc36e8e3e879f009c03b86d10a4a1b841d8806b004a00642d1858d1bfe04bc19c86dd1c7e086411d43c38dc20ef426286650cf61f0436583b1004e0314035816502ce00ec2c68e35042a153429d8e4d036a393a071c76b077a038c26e84c70a261fc2071c7f107621f7c3b583bd018a0ec410683d3098e139c42083bf00da01ac0f7886110d621540718e330b1a38d2071c8411db21f0436583bf10c219943eb83b1004a006409580c5041a0ef4262802700da01a409a881106d22004396885b01c6357c7048e0d07ee142a1dfc3c3077e0f0c1de83cf098e139c43543cf879e0f4e1de83b10a761de21e7c3c3077a138c43543c58a2e02620e2c1c505010f0e42083c3073213b43618826878701b42cc85eb077a13144d888708783093426543bf804e203c42843bd8a321daa1d8c36f10210eb6354887487530e5405685e9059901c62f18070874b03cc32983e0874701645cf422b851e10e4178822a81c707d44b380e302d10e7e3b4897687071a4c3468628809719dc25f8aa30c9e195c02542758cce09d2045c5e302fd012e580804a810b021404543658d0a19641b1c49f093a00d21b0c5e908c107660ec871a85c3158c17081948047008c022435f8c36) (ReplayFast.packedGroup 6 0xe442f182c5048a0c5413182cd05020dd4024423384920ea200ec233003a16ac0078a16847727f45198a45118a07c44f5401d803a08ce0078a08803b00740c7c5b3028f003c50d401d831e00740a384c5001e01bc6324147831e2e1c1268147001e005a115ca130a26245a00bc9a113ee27944aa8017143d051e0c786ab105218140a3419b941216c40cd41ed8d5218aa0cdc5b3148106662d88a08831f003c50485b1001e28520a2c565028905ce0648324828f20541848874828b0f9c47b4101820e04aa059c5e502e5012e21a8a84801f003c0a881010b4e02cc025814503362d4c16785a7076e07b2007c1010b66169c007814704b62ac41f48afe828f04042d381450b662bfc5a98b4d0bde02cc00783e90b4e23842d98aff01022c942028c1516750506040842c824708ec01a814102460d72080c04b028a003c5a785ab02022c0a068c6ad1dcd02ce0078199016603442d385b3031d0346007804b016603440cc822b0b56051c1b489b284570da44ea40d181a216cc2d380b3001e06640c7caff028f13743e640d1801e012c0cc8b4f0b56034426287cd16050346025800f03322d3c33280d1046219ec3dd8f2713560b3a068c00f009606645a785ab02962c0a059c00f00960664119824d016627042d389bc8167003c1198241049e063c1b781990cee205405985a713e62d4c2f2829f01a2051c0e68399136217bc5a640b38096003c1b7822b046609041268231049e066440a85e5053e03440a38b4f0cca239442d811701662cf41ae89cc8467093c0a5800e84572cf426b88e4831f19dc32e88150d06158c2ec84cb04b6063c2708b6104660f0c1eb822a849f012c0078199049e169c2d98afe849f2d3c2d58b02833319dc0cc4233849e090401a40d7954e2d8412780348097003c2ef804b01ae05fc1f48215978a2e0a0dfc3930ff506f61e3855681af003c02586a905da003c025867900222ac4354865d0d0205e418f84cb01ae09341cb41998ac229ba025c04b0202003a0c7c65d0d06158c61a416d94e6132453b416796821324596410f82da2b0a080c14b04fa1f52025c1450cf2003c00885df0cba0dbc0b3804b11ae2d841f7836b042206f419a8369031e06fc10a825f18d620fc087835706b619642b18101050209242be862d03322bba080c321062a02bc080836d126624a4488890d002e249210ac27d010609fc26581990c5906fe46a85ab11c106f640a81bc8097059c00785df102a2d841f7804b028e06f601a83bd07ce1f8a025c3ef0bbe2d8432e8815009505ce40a83a107ce08520b3c36f07750516558800e802f3c8c3e185d50f761d3c1ce817318f620d2007c145002e059c1b5800f037e06f2110c443164506f611086a9017601bc34085eb098a0be456282331695066e59284d111c1051600b800f02ce066c0de814500de131411085a316a61aa434082f9017617ac119c96707fa02620f6c36b158d06fe00b8167033606f626e806e8337066c0f685ab162a059c007836b037a005c0df822d898a01ba0f6c00f03362d0a0dfcf230f723b6c33186a901761a042f582f90d3a30644b341bd95c216ac55d419b801e168c2d88afe82f31aa405d85e116220c620b3c1671672059c1b78b4b02f2237c0f88a7882f30dac562416786de168c1b5800f002e059c54d8add172227cc331839d136219ec2f587c30baa2a4c41a416786de168c0078b530b46003c0a288e103e229ea0a2c5a306d6003c56340f9845a0caa007c36b001d01be40a86a906b1003e1338599002e01bc00780f906de134a05dc6a914bd003e05d801700de003a08ec6a90d0101be302811c801f099c2cc800f01f2099c33c85eb00de026421f8517028901be07c806e8233016c5c040f9802e003c33a8267102a02ec08c8b93099e17ac303836902ce145c06a807f0862131404c89c5102a035403f8431098a2b3400b881501aa0c2403f8431050210b42598231100e0d9c0538399073603e20b3c2670232205441b83b1061201ec140805b0859022e18a808a82cb07143f6413380fe0352007c01704ce04641b5800f023b1aa440a83090d0104663028598801f003c08c836913710466007811906d226d208cc11d001e0da44e2400f801e2afc08c800f15860476264811c82332b34007c36f001e04640998b230b622bda099c8d7023a2b6c59c411d9e461ee476d811c8233003c037cb070b622d2a007c36f0cf202141b7801700de3c8c3e185d5001e0e6457389b0801f3c8c3e086cb0cc6099c00782110232107c4a188ed023606fc0f78165064e04ca08ccf230f723b6c33c811d09e224e40c788dd023607bc708400f8232003c59088db03e229ca007cf230f723b6c08e885914ee237442e800e823b1054138411982322a245b381f111dd04662c380170c32100c2da87971ea606ac79187b91db6047454c8291037a1e4c08c819a823b2b3c3d3406f86de01bc1cc8b41165a2ab43e185d50e8e23a2037c36f165a2d044748aad00de1eec1188f2713562a0a084c89b0c59005e0b38449002e059c2d881090b5a10bc581410986d6042420d81668213059c2d6801706de2aa42b488e5167a2b245aa89cd021205e45ae4109817617ac13384cf0f761f0c3cf85d50b7a1d1c21a83990f0e22b4259810882331484533401786d6059c00b85ad1651005e1b7801702ce)))) (q (q (q (ReplayFast.packedGroup 6 0x192c347865706e60e9c4f1856900a209dc07a842c80a300ac122801f07220cd2026c56900fa2322015c02b098a035430585eb06e60ddc2b4804d129e0d74033825f13620b62026c19b0056176c1bb8375003e0134278806d0e8a15a406a86090c160dcc0288281087a019c0d3406d9fe6109c23040518bb60e6c77c80ed0142117418c844d069614e421c404d8ad219cc5c9859b04ee01341f5842c809b176c3a2865f06320b52015c0d50c160dcc1d3801f0ad2161c0cd840306ea0ddc08080df005609f413c894f06ba019c0288e8b1c4e3a8c6cf8e99007601b44c9402b8336007c06a860b0ad200cc2ed874502020dcc1bb837514c209a41a58691009a01fc015404d8bb60a0477c80ed02ee1174226804c820319cc2cd80df84ee10c206ac56914ca2322026c5db050231dc77c814d0ab231ac02640a38146016415a406b9d62368475f8ebb008e06d202cc31b02be0d7a01fcd631c4a38a4711803f04f5007e00f834506860d1c2b4819b06ee0dcc32f85db06561d14357839f00d609841178297052a00ac2ed80a51e2e11742268a5680572054178401f86ea066c00f807b025600ac13b807f05e101460b2825e803f0d141a385690d06066c1bb83750cbe0e8402c8101025619cc2ed802b003e029c06f8293086213c405a854b01aa0fdc1ac401f86ea01442ed865f0d0615a408086730cc2192400f8377068a0d0c1a3837305420c94223828106560be463a82910d5e14e425383cb0bd613141ae825f0cf61f0c2ea89b10766281a1d0c42d03350cd6267834a80c70e44031405586620cbc32a839313320a842268054852b15a41308294829305240aa8934864b15a4341843d0b22129a0cdc19b06ee287202ac393063201545ca422d817a08b2187c335117d036e2b880da852331dc19240e3861e1172026c3a70099036e07180db01220a421cfc3e30bb6112c22c416582ca16b4110426396ae098c54042ed9d6a103c75c42278ade00ce01982ec81b7036c07185c90b86032c113439b85d60c921b6c5ff00d10d864d78b5a86bb287c4fb839d13c90cee00b8a4a8543176c3ac82a1051d0c36186833a86b7176c2304359888e11fa1abc5a112110cd60d78ae886571a0c377417381a605ca18cc26900660c62193c4bd0bfe2992026c8bf0a66013475e431b9cd239b430f8e6a863319541768268861b10ac2d385ad17350bc61fb859885df15bc17642278ade0a44113861485db112c3ac42d58d0615a442683cf00690b3e17788a4859714ac2ab42b591e223d4290890a800f001c25342a185e20a62148c4a70656024c071410180b20402138c01716ad098e143897c84bf0b5449f425b87520fb4546803704460f0c21d8a5c849f234c26b8ac2835b0a2c0d682548483246c2888a26846f0f7c1b0422d861218ba10ac6a905d9076e0ed8240837f197c0df41b7836e07e202fc56d00bd03260648214827b1a2c34482cd027a0b2a10ac0cd0771029e2f480a70e21081616682cb060e0a820ffc8730b3107c628982b480bb02ac02e41af943e27dc54e81f113c903d61f183eb01e9069e5088511122d05de2628559010905b617d8834828f29d42878a76803b09340a54017801e005c0a385a7142d005e00b88430039005e00b80ce828f005c0a3416592d62ca20a0ca1309ae230a067c00f143616b450a4017802e033c0a08037062a0fb43168b31034d05060678017015a0e5418a81410c59033e00b85e3019e0c6c173862d014e0b340f382c8819f059400b801d062a022c0ed862d0c0a033c2628701149d033e00e8017062a18b430285eb03b6003c067816c82cb005c00e81db002e0c540b2862d08be1a440bb82c5048a093c43941778fa2059400786c082cb005c00e80810fa20c54007862d0bd6059421884c502db287c0b3c1671361059640a883901a9050618a85e3059a0b2411e8b74821f20540b24017802e003c50f4017821e177c00b801d02821aa4034817508f608120b2c24d046d05060878165003a003c1f48141085204c42b286470bbe07fc1f48679098a13c410a8b310c5a3bdc2f583c504e1043e00b8133021e08b40b2810f02da005c0b3840d017505b635484a11e320c7c28b84c50c620fea087c16d002e293c3e8800f0476043c2d189ff02ee27b2087c00f021d05b600e837901022c4c00b8167001e3c8c4d887c30bd6175431682f9076628020b3c00f12a1059600b817904b504ce0078125948a168c526410f946a168c519404f96e2118200bc01d1086098c00e8815002e13140b2801704c6007433c810f06ea013a087c01d002e003c33c87d1021e0a440b3410f8cf20a44087839f143228540b681af134102de11a8b6c802f005c35488150176097c340401784c6007433c8017016e2e642f083751072049427881330cf20b3a092c8150ce628fc5c980d51e5e029405083e3024a00d2167c4f1158102de00e8263002e0dd43e88679016e13c456081338c0a20e440a8133086102de79187b91db60dd4331800f0ce602dc2f580990a2e09c461889f6802f003c3e8801685230c341bf4271892e10ec5b74165907205943028ac0816f19cc5c9859904de0e4c40a80b713a201ac1a5404f872620542628085085210c4339804f07c62e4c134806b17bd098e40a85e104b602ec0bf825f8c0a0c2212dc00f0455093e19783d28483) (ReplayFast.packedGroup 6 0x8ac00783710081076e32e85e70d32193427041bf888a0c4a0dec77f015a0e542f382490486081209ac1bd022e09543a18f27131e1d7c09a8720837b02b41ca888103a607ac17b41b5873a02b40da875f1e4e1d3c12a8931070d06d6630883503d60be43bb83a9031a0a320d7c93b00de0b420a4c74507ed04563298655022904ae2738430824f049c4e9405d829204ac02e41ad8cf2003c07a837e8347005c0d1419f850e24b412a419b850e160c12a40638ad2222200dc01b00c506662ea85d10ba606b20cac927128a25240f1892e8187088c00e8252816b02d4061417b87d2004203ec72b00fa253a022c3a7008905e611a855a82cf1ab40d240078bb2001a0b2c3110465055e23e859e821f043c546404f8bca0fa402741418bbe2d841f781450069001e2b180068247177c5b083ef028a048a099c2a91d2d01662ed80588257000c1a682ab1c3d033e2b480ce81570fac05583dc824f277c2d089d681e70f840798067176a0052092c5eb045103e62ed83e1089a00ca067c3f70b2d031634180c48143080c0c8406f80de033c0358017062a0fb401b85cb0c5901be067801700d615d405086a9134601bc05d8c3d05ea13142f5860107a2145c04c8132814b081c07c40a181ea19e400e837f014219e42b3808116260282051cf270e9e028a050c0cf002e176c03580a10402205461e80a481f3176c34881cb08ba024c223822c814b0ce422380f88143066438080f50cf2033c00b857509ca09d433d87c30baa029434887b705ce0bd42f582f90b4625740b383b3014102960678017187a01ac040818303aa029440a85db085a115407cc0bd01f1043e0568395110203b40e8410184a6088c383403380660a3a05ac0ad0d5a02d4104822481eb1f44067c575019d03b60828b6481cf224401b40df8bc21aac78a40d582062f02061c0ad0bd208241c783790da60e32060c5e1063e20cc7f583fa814709540ee838681430bd4575406b8aea033c2d1801701461134050806b142d028e2d1801704ae285a050c2410a26143c48c40858bae277203ec5d900f9020e35681bc80ff0074382407d81a60b8203dc333053d01c6054812680db1aa4446406b8bae0db2034c61d0559018e061808280bb0d3470940558cea099c3fe405187ee2322019c47d0329007e141817a803b0da400e8033003e217c0ed401d803e00cc12684cb081619542ef885f00a205e400e405184a2043a00ec37306ee00cc12684cb002e2ba41d38375003a135458284f705d900ce1bb8a1d003e00cc35480170d0601c400f8017064e049400f8033002e0c9c4e485d70d0606fc02a837506ee0174463806300a207bc2d1891e80a3005c2eb805080c7005c2eb891d03de014602888ea80bb27ac2d189ec80ab0dcc4fb40518bd601a2019c3770066005c52c83770066005c51c83770066007c028824507220c542f182cd015a0172028c05500a20dcc1bb8033002e2ba403181f7076a1d7c3ae874f0f3e3b6c1428a511486256c511855d050e31fc2e0818d0a1e10d44c08a2e80c70ddc1ba8033002e239a02ec0170a26248202ac3770066005c540405186e60ddc0198017159500ce1b9801f0066091418a806300aa014405681f080ab0ddc02a8a3900aa28ec1b98375003e00cc162828300aa27ec151861902821f2c4d88f2308ee1eec3e1874f0baa0ed41d980e705ae0bfc39b89e90712206c1a8405586ee015400f8033058a0a0c18a824500c60dcc1ba8a0514b202b416088cb03ee0ed43af875d0e9e3b6c1c481570a1e28bc511818d08010156019801f062a0914031837306ea0c54056805509ae18b42f585ff1392093c45088e9053a233a02ac05500ba144c491405d8f9626c479185170bd61f0c1d285d5076a07dc0f982ce80ab281c3e589b10a2e146c2f583a513f1014651d8a9d13f500ce019801f0bae1a0c1bb837306ea25fc4b8805100aa021461e8059163101561b9837706ea014400f83a700662ba42eb868312fe25c402a8b19187a100c2dc861909f2113402e8eb91d6e119422085f50efa122c07280eb1b3e09fc751405d8bae113422e84f1014a067a02cc44d1376067a02ac01f06ee01441938a0914861694525405180a20dcc1ba81af117d014600f8375064e293c028801f06e60c9c1ba89c90cf61f0c2ea85a313fe0ecc1da82f90c5a17ac4d8890303ee2e42028c37306ea08ea019c37700820dcc019837706ea007c18785d7126e11341818be50bd6293c4d8813280670c9c00fc3770066005c52a801f049a052c1bb8033002e014419d85a914150146060801e80670f0400fc01f06ee00cc5a88b5b0b42290a01fc44d006d00ce00f80330b46169c520403393b226ba015c76103fd007e1bb801f002e287200fc19b06e6007c0158393133200cc122834b074e195c325868f048a15a41d4812f015a03d41398b0f0f0500ce015837706ea197c028823f0682007c1c9899904960b5402a84f10a76131413c827d046215a4341819b08060dcc01982a10656087c226854f0a9607540e78ee3012a029422a818d0cb20fdc33088c9050600fc4668ae90cf60ac43dd403f874e00fc035805901462d6a02cc67b0f761d3c1c488cf00b229fa02ac05104fa10c40cd4051833600ac00f856907260d2c198832f0066266402a803500f60172015c02b0336091400f83910696)) (q (ReplayFast.packedGroup 6 0x2ae1eb83f0800b182400240a994120dc40078b04814f029c11a82fb056602a40dd833e81533c9c3af81b903f1029e11a8731030a0c8c3b181b7067d011e11a855d06520a1c4d587e70af61d243a18047030a17344c78507055a16fc2e0872101ba06cc171847103c23f22052c00f103101d6118823502962de2038c8ab0015015602a88b900ea01c445d4055814a015403a88ba80c717fc03140a5916a020e008800a80ab005c2d685a31172015445b40718b66169c2d688b3116e210c45a401181061fa405285df0d5200445478a3708fa273c30b40118d52029c008817b00e2052a053c0a9170e02942ef86a90156029c10a83ef015d02ae05480830d521fa405285df170e117423c81748153020c3f48517134602942ef865d0d5202dc34580ab08ba2fa43cd83d507b6082c23c857d00b60b2c08e815302ea0be405481690e320efc1cb801715d20d244b481948157177c35480aa816f020c3f480a50bbe1974354806d0f3602ae15e863281530aec0ed40838d52177c3198279014a177c32e86a9170e02ac422840b09d615343268633010602a41fa8174815302ac205864d0d52177c4228b7b115602dc275814d151e2e1c05281c9038204540548140816f0dc4055c0b7015606244af40b7970e02942ef86a9016e02a40c940b78d5222a2055c3ad170602ac07b817b041902ae18f83ac8153032c0668616814b1aa443a83150152177c341865d078e1aa4195801d014a0e5a054c56302621974354832b0fd20eb400e8315063e21a40ce8396814f03c4640407d85d61d6c067861280f7046c4d0407586e222c202ac055116101c62ef8bc680cf0e5405680a7025d01663f081268083086c06c86c4807f00fc47d88fc807f168c1ab403785ca00ce15b8298803f0ae4061400b801606d401b803f0016007c50d82fb05462c744f28a1f073a108403e823500f6285200fc033001600744d08a1f007e00dc4f2801f006b29ac50c4033801600744d08035006600dc1188235170e285201ac035007f002c02c89f6806b002c00e89a1163a287c4f28075003e2862019c00b142d007e005801d13422c744ca8a1f008200dc4f28071028228540378235143a2db414180348017016401b82a3003e007401f899500662b2453f8b5d1382019c5a7807500162d52033c01d138200dc53f80591592019c5aa8a6b046208d44db8b4680cf00744e08041006e0a8c53f80591592176c11380710ad2035c0338b47050602da019c03f008202a42ed844d006626ec17e85db029100ce01f80a9006e0a8c005c07b06e2010403885db00b21abc01980db0156002a019c44d0bb603e40198641086e283419540a981520dc40078b5e8153016405480b386e2003c56540a9807e01f41ce801706e22a0203ec03705f600741d9875f0ec61d743cf86c91db61f1c054807d137e0a1c43f863701bd02a653e85ef16e621fc31186a3086a19ac28b853d0f0e2a1a03ec3b30ebe1d3c01b84210e4208c411a8287168a26dc5a6407b80fa132a00fc03f06e2007a01ac071089a019c0a78653015621a41f0401f806e01640078b5f15022b2c059801d006a270c5a48235133a29ac00f4035932a178402c8041002205145b083ef024606740548141029604c403d80350342191c22281750d222df408181cd18c6042200fcb6d031a007c5ab40b380b22a041ce8aca807f0dc401f407d889a01f202cc041028e02cc0b2899500b102ce0b280b3001e03ca0dac01d134102ce0a38041006e0a8c0b28017089a01c403e80b281f70a1c06f40f382ca03d450a40598bc21aac7748059002d037e2f7838501f6174c31a87d310fd016606f86ab14e20164079416586f60dac50e4147828e0dec58c4147801e2c7201fc00f163100de01f836b006d00fe0da8041028e00fc0df4147806e01040da8165028e2c6407a8b16837f051c01b81bf01ea28720dfc037008206d40b28147002e2d220dac955028e003c4be414786f600da053c1d30506296a01bc037014e051c565801d00820e544e18a81036a2d7a0d8c2550e86263c1948395025e0ea414182f907160d540c681eb0eed00d61b18c390069051e0078041037a04a60378a148153210c00840a7806e025e4be800f12a901d6194839d0cd217cc2af895701f61f3c3a787b50516124403a403786e200dc4aa40718342127c3e44037828e07744ca807103ca01041ca86850cb606f42f480ad012e06c401b844506260ea411e82dd04b615cc0d0853703a619c40834097808226540de8395151a00dc27783d5088a0b7409783a9014e07d2038c66f03ca01c43b0859b0ada00aa038c99503ca0dc400e804100e210ec04b88f307c9025e020837103ca01c421d89950cde196c04b80a9048e0962054c12f008101c60948071012f08f45ac4071932a19bc32d80710ad6025c0d0803505ba02a4161830703be044e1398598812f194c1f981bf07d901c61ca86850cb20d9404b80a9048e0e8c35e8113058601c40be41298cde00741ca86850cb619540f383370342041c09441e78cde2e4a0f2c03f0081051e4ba8b99134e051c1ce81ff026a0102073c1e505d6039a0f2c3a903ce0fb20eec65b00821a940ee81f103ca1a140a3804103ca1a140fb81ff803a13320fbc04103ca1a145cc89a703e70e7409a41f192ea178444641dd80820e541b889548083) (ReplayFast.packedGroup 6 0x12ec05f80770daa14a432d8013002a014c030c93f0a2602a4012800b09b613a4684405381521a3400f401581521a3400a801f8142002a00ac02517b2341425d80770d9e3da40048cc70cba0dbc035828100a600542d38993003e338a00ac65d168d004e0128c33017e197432d865f019a0094619803b00ee1b4414486cf131a01840d5801318ba03f40904013804a30cc009883f0162128c0468d08802706ac0128c33013e31e444180ff01de3d3c67b82df03c2004c3aa81091a1a338c00a8d10817f01dc3688fdd131a1b3c03080250d2a054405f8c3302c2057c0aa8d091932317405880cf01de3d3c67b82df00263434386811f0a9a0dac5be40cf804a30cc32e86950cb6197c0e980cc8163009431f863d02d602c44048cf708ce03dc68640bf82a2009432f812d035602fc4878c10817f054432f812d004a2ef40e381031932056462e4077804a197432f80bf0eea097403b80791966304401d81511866036c02b40bf804a104467e4037801200945f58cd71a0a32f425d8137082500264f3826f006e00940048bd91a0a108c0548587196609b436b82670aaa03d201bc02500122f646828423015203942c386950d26186c6888cfd085a09bc659826d007a1b443c88fdd1a02115460882cd006e02fc04d40378b96083a004c587019e00243108d31082e02a421680250976037401e87750f221b4469f8fdd08aa084a004c0cf0b0e099c01b840304de03d401284bb0b0e1e542c089830db201dc3ba800901ba18e465c40f58b6e16d4078c68d0cbe01ac00580a1035903761378cbc819f2fac06780a901b3103c5f140cf84ce2fac31085870cba2c4c5f780cf148203d400584e90df1033e2018beb0c42009432e86950cb61a4c32f85b717421e544c1826f179a033c2fe82cd17c611544278be681ab168406c40cf979a15e45f040bf804a03746088c07054a303205ec025050102061698ad10f3100de0548033884600da012c27f006600940548beb006f105c6984033804a02a413f8ab4805f103c0544029883202a2012c815080600a432e865b0cbe020405f827304f209fc07c8025025a03346148c2d184a2efc01e80e102b201dc05e86cf02723da461b82df069e30ea012c081017e09fc07c80290d26197c0178bc9006620fc5e180cf004900ce13f8273005e2f4405f8bc9010203e4014863f0c761a54346865b1106074406a80f11786056c5f784f10aae00cc2cb8157089d00ce32e865b0cbe2f8c2c68b51001e06b451e402f810202fc07c827904e6100c01486950cbe00cc6468c91020a04445e081d1005e00dc0728ca2806f00f438180371929044632f8693019d041634a8c25039e055441f8c4c8067020405f80f900521a540ac815f0066073c41f8c208067020405f80f902c60564070827904e6100c014865b0d26197c06a8c6918a213c401e87750a761b542938033019f04140e18b6508c100ce62a80e1035618ec32186950cb6197c5e081d1189200bc0eb81fd075e033c1b3870305d200cc62c40d58d2a197c41f80d481f3196c47382730cba18fc31d8693001e005c37c831f063a00fc0a48596817f02041e4817d04e618fc31d859b0cb603e45a882730a7609fc13c8403022204c405f8bd10b1a2f8a05fc0e504da1b3c36c8f690afe02fa088ccd70b1a34c205fc48908c602fc235830909822b4c66f40f98102196c1e4811c81932acc55785ef15550206040800b09d210c2014c0290c7e18ec139859a817b197432d865f019a3082014c9e704fe09cc32d8127102a2d440a0802917a200f42518ccf156e105c66b80e50222334c23d830880530c7c05e82730cb6049c40a8b5102821be42c6802906a60c240648be3007a345469b82df03d203e469840298cb6049c5a8858b0b1a09cc05e831f0642205437c863b0c860d9c69d81970051050613c81319956163465c41278cb602f418f811d801e033a05ec36f0642205432d80bd16a2047409184e50f39048e2d280a8823b197432d8a42817b0e0c31f8017060202f2033c11700cd028e1ca80a2822b0bec0a140918122024c3ac410b87a2155c23d81fb08b900360068959062d02ce0598371144102ce5a8800f1441021e05989f68027021c0094109810e2c9a07cc0870dcd03de04386de81e7021c571406780ce1d341ec407380e63b4a076c0ed171a003c51840ed86e228c206fc2a7055639f206ec0dd05520aac67140dd995e0a9c65940578dba0d1c02b40b1821633f405840cd85a2003c0d7406980d2066a023c087008d022634b8457111e03b40ea4087819a003c06e883d01e603340438089003a1ffc3f3823100de132c41040dd9016021c04480dd019a198c38785eb01be1f3c53387bb0ebe03cc791883518c20be430e8543104a207c2eb81ec81bf0334007874f1016171406f40f3802e033206fc01d0ffd0376079801d0ffe03dc07980cd01be03d40668087011203e443180170b4e224c41d80dd099503e64108087011226dc11887e7101503de3e880de81e7003c06640df819a003c40640dd84621f9a066c86d06e2204a065c0910126032c066874a81b702b4096407b918601ec48b40a5814a0d8440c806f02b900fe01f890111f203662d68b50818b0e5406240d782fe139c13f8430816f02dc1b888bc819f00741bf40b791a2003c45e40af8b0a05e2020c0390081))) (q (q (ReplayFast.packedGroup 6 0x155c060811704120e3c0e780b50d5a00741bc836b00620f34006837b04fe009c29684f3004600e4216403187321bcc08b837b0d5a007405a8097018208241c781cf031a01bc0b3800f00a608d44ce808880471a0c1c08031004606a410b85bb04e1014e00b80528153108c05440a7882e02a2042c4090151020620e80a880db10940544013886e004a02fc05f01a9014e0578271010a02ac4e0804f06d602c2027c115073a18dc07d401181b600446f982a51bed004606f8132801301b40198009001e0354062808104e20264027800b01121a14029808700220ca417e83f90bd60a0c4118517017102060048089013201b401985ef00160314342804f00a600440078087073a02040cc87a50fa616f434f84350cd61dec05e406d8016022c027c01d0016031402780330bc201b43e88396809f025c004800f00220204050836b014e021a008c01d014900260058011006600242b08aa901410026004814b0492013a004c00901510236194808c81b739f46f582a71d010366558800f801e2d2201fc00f007d032600780c881a3003c19640cf801e2d42066c00f1299031e0078262818b003c12f40c3801e0b4205fc00f109102f60078b2a8163003c4d640af801e26a2055c00f1349029600789c28143003c50e409f801e266a04dc00f15e902660078b5e8123003c557408d801e27c2044c00f1501021600789e08103003c49f4033801e2d6a012c00f1336265c2f7899e802f003c4f080251381003e0058017001e00440c78032801f003c09440518ad20244063829300a101a6034800a80ff0bbc16e406f871e01ba023c5e10d56011a029c5e900a501ae08c8281015601aa03ecd7709fe369202dc05b09de17a40714079846a02ba000c001021501de00080c480eb000403e406d800201b2037c001065501ae000807e80d3000407440678002212a032c00113b5018600081fa80af00040834053800227ba023c0010d3100fe5dc8ab313c22e944cf8bb70aba09543a48185046a01a201dc047033500e600080d104120222012c5ef137d00562d480a88027005401c8025002600ec00b803f033a28a2020c2f9058d00fe012806f0077003c0124039804a005c012800f007600e45bb806f004900ee0128039001e16b45144039804a00e40078a2c807300942d980338a6a02a2012c033171200940418b78804b28bc1b58a9500662e240768ad9073a002c3548025130a00744e58329046a1b1c21089ab14d607ac17c8743170a1fa44a380851db6145c0924025952a03b41ce8013026a0092019c03316f200e41f480a900122ac45174039800200e45c2801300662de40de89850bca00ec326856108c22d4404a8a95021a0a1c3d285cf00160abc0688ad8807700cc47b8b78807300cc5bc84cb000200cc5bc85e50d06004c07681bd130a2a5400580d10462007401d89ca806f16bc054403381da03542d7801d0152272c019898500ea2a5401c8037170900ee56c82fb084100e60b8813e806f15a45548a2e806700744e580ed00260e5405685e900660b2409782f9062208c456c8421152900ce06a8619002600cc07387610b3100ce30c8005052600cc517867504ce1ca2019c803145d009600e89ca803f019c0d840138026003c0d3401380262cd200ac3711421004e1b881a6801316a42d98b508003009432e863f0c761a3432d86930c6600042cd80a4800309dc00080250fdd0006005800906de007c054865d0d1a028402980130066007c000800902a200540c4853b0c42009425d80790daa14a426d8d46802b007c054800900161a340c840098066000400f80a90026002401b80150c42197431f868d0cb6197c651815f0c3a029406688e715aa06ac00780f102ee12344d888fe802b00dc01980130cba197c00a8621188204b40878056806f279c004803f19ae000400f80130b0e00dc01c803b188100e601284bb0cba197c09680570356071c1518039183500fe0198621002500ee01d8080807300e4482825c8067196c00f80a916b6197400780f114810006019801300122f44169806517d603ac00f8001098a23045ae803f08d201044d881e901e50106004865d0c7e18ec32d85eb0b2e029201fc65b0cba0294019803f1182000426280090cba18fc31d865f0b2e17ac04c81ad174500fe0008189007d0006000801f086602a201fc033179200941b78379074e2b5c5014033802618845f5400197d6004c3108695004a1a4c019801f17d6004c07580151776016c01f800917a20b4c17f87391fba1d042bf897b0592101c04d888b08ca00045fa8be70b0e121201fc65d05460a9c0618bd4806700cc5f5845517ce1194009800917a20b4c00f8621080d00ce22a801500b61974349865f054604045f580130c42005c460401f806603645f54015801202f2009c0251a0a2f6421180251a0a2f6425d80770daa149c0048cc7017e004c08b80150356007c140865b11ce197c02a865d0c7e08c401f81ad001e2b5413a822110b5007e012818302de06046848c5d03b2326200ac0130cbe04b43468183030215640054013804a34145ec8009198e12ec05f865d0cb6197c6198013003e0054066401f804a30440d58040802b02a4346801f06de197400a805380d6285200ac0251a0a2f640048cc7097602fc03b86d50a52196c0304013804a34145ec8009198e) (ReplayFast.packedGroup 5 0x15e135800480a73024002405192f20012025c4df0009011e78d800480871a9c00240418cde001201fc007010d00f600383aa8077001c1084037800e254a011c007114d005e33f800480070014038800b000a0dc41be801704ee386c00184e7181638b4715858d016612a40a68e008007001413b8e1b04fa385c10c803b1c420b4c1be80490006008c10e8e2a8047010c155871d1f3e149439d8239006e3f1200bc005002e00140958022807709fc01d8431004500ee002803b04fe005e27380168077001400382731c3609e470b821900761b3c7b482bf1c4a0dc41d3403b8076001c002827f1ad20df4070817d1c1d00ee13c8e1704fe35a401e82db002d00e600381728033006448b403391560012018c0050d4e155c7598085014e3abc0c38d9c804f001c1d34025800a0dc44d0401f88ae018200cc015143e00141be8015036a230c0038015010e07bc08d818b13c900561b88004801f02040428dac801b02a4014802f1b450026004800f002a02040068d7a802b3b1427f8e5a801f02a4014807c8013002405480291b5100266dc80811d8d001e003800a800b002c0038009003a0294044801f002a00640078025046a001404b40258112007e4d58f270ebe001404480310132021c0b68096800b005401385db01961a0c00e80890062028405281bd00ee003c357801f046226ac2d08743019e263c33a8569000a01440e283ff1102063402b87a9050601fa00fc01f010d005600e8089004e00c40508271002a02941ca85e9037a02b4194800f01ce0094118805f0409009611b857a802b09c400e80890062009c04b828700a60ca400a8033013600940394033814200cc2ae80d88067028404480310bde013c05f803b01b1005613880cf021a16843d0800f064626ac118814b002900c60198027810e00740048089014a00c40138096806307cc04c4027813202241518083001e08d45b68421001601040634025846208d44db800e804735a40368e2c802f35a40538e2a801b36d427f8db8800f009c250836b0a2e001c00e837b001a1ab4013838f016a01bc1fd827107323d9c02381a5001e00fc0118025002e067c064402384e22f6c35180cd0f9e3c9c046833c800f0dec011800706f600c418b847d022500c63f98008804f0dec004400786f6009c01880cf0d5a001c00a814b07d2118437582bc806317940134007863e0c4404f801d1382033c185800d16c2024463a800704e2068c2af819a804f0dec188831f05f2007400780cf001a034402c830d046a2a2c03c874907be06142e682b3012a0d6c22d804b04e1008e2508008801b0074006837b06f2030a006c6ad0412)) (q (ReplayFast.packedGroup 4 0x9c0038001008e1534020805303120114006802b009209fc13e800900b200a40184009804e002401780311d363a1475282a500bd0026013801100be3ab2003c0470312010400580530a9a00040048207000d0026047809300360022003c56900820fdc2ca40018016081c023804100a6008c00b802d000e00041fb804c800f21bc03280ad00b604f2000c015008e005c0008007001d0006020800b0046014c0238189003a00842a680150026015400081d308ba034c132868b00ce166c329813a802701040058053004613bc4378047030e3ccc009820f05360b94035401383820104005802300a613bc7998069008e00b40c3820703120054025814d03d6004c139803900ea1662009c01d10de201c010818d002a0074009805d00be00dc1da875f0e9e007c4a540018082002c011805310de0a6c00a803d008e00b400e8807031200842a6801700aa014434581cb000202ec036801500b21bf44aa40558d2e307a028c05103a6001e22a800680471794038401f870e2582009c02700aa018405b86fd05e6008a007c0ef003e0272006c00d001d00260048012808f01040238043001501160208b92801f003c6d380a71d8100160318004800f001c0224071939e0012037c0d7000901b60038ef880c3001c45f405f800e233202cc00706b9) (q (ReplayFast.packedGroup 3 0x240058001000a0054006808b12a9003600a8235006a00544f24009802a2852003c007002a285a003c0150006285400081230bc201bc00540038106000600e8015143e286c02c8025001600040f58033007e0064507866b13ca000c43f85ef009e1f3c0518954800700640198a0f008600fc50c805712aa0bec4b781e2800300fc02c800b0066010c1da83050eba3b6c50b800112de1a843358a0e8003011c0c48041003a0054000803b00a604b4003818700f6000c01780a91acd001e02080470312000401d8053002a00347f38059001100060008a8d000d00260048029010a3aca004ceaf005e3ab2003c00b002a) (ReplayFast.packedGroup 0 0xe8003000e005450f8025007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31269 : (runProg 6 (evenMask 217) (s31269,get4 s31269 0) p31269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h42 h46 h52 h64 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s31269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4274 u42 42) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z795,(R Z5439 u27 27),Z795,Z795⟩,⟨Z1791,Z6040,Z1791,Z1791⟩,⟨Z2854,(R Z7048 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u84 Z187 84),(R Z4646 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5549 u42 42) u93 93) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2035,(R Z6268 u99 99),Z2035,Z2035⟩,⟨(R Z3118 u116 116),(R Z7515 u99 99),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4895,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1206,(R (R Z5668 u42 42) u106 106),Z1206,Z1206⟩,⟨Z2332,Z6510,Z2332,Z2332⟩,Z3437⟩,⟨⟨(R u92 Z584 92),(R Z5284 u127 127),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1458,(R Z5831 u127 127),Z1458,Z1458⟩,⟨(R Z2608 u116 116),(R Z6788 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4347 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z5476 u27 27),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,Z6102,Z1836,Z1836⟩,⟨(R u52 Z2897 52),(R Z7123 u104 104),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4741 u42 42) u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1075 u93 93),(R Z5577 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2131 u106 106),Z6328,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7698 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4964 u27 27),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1227 84),(R (R Z5754 u42 42) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2413,Z6600,Z2413,Z2413⟩,Z3503⟩,⟨⟨Z632,(R (R (R Z5317 u27 27) u42 42) u106 106),Z632,Z632⟩,⟨Z1569,Z5860,Z1569,Z1569⟩,⟨(R u52 Z2667 52),Z6855,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4430 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),(R Z5496 u27 27),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1895 u38 38),(R Z6150 u104 104),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2952 121),(R Z7220 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4801 u27 27),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1118,(R (R Z5609 u42 42) u106 106),Z1118,Z1118⟩,⟨(R Z2240 u99 99),Z6392,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3326,(R (R Z7798 u99 99) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z522,(R (R (R Z5020 u42 42) u106 106) u127 127),Z522,Z522⟩,⟨(R u92 Z1316 92),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2459,(R Z6656 u104 104),Z2459,Z2459⟩,Z3551⟩,⟨⟨Z681,(R (R Z5379 u42 42) u106 106),Z681,Z681⟩,⟨Z1640,Z5960,Z1640,Z1640⟩,⟨(R (R Z2744 u54 54) u61 61),Z6886,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4570 u42 42) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),(R Z5517 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z6200,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨Z3018,Z7398,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4863 u42 42) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5638,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2275,Z6448,Z2275,Z2275⟩,Z3376⟩,⟨⟨Z561,(R (R (R Z5225 u42 42) u93 93) u106 106),Z561,Z561⟩,⟨Z1385,Z5791,Z1385,Z1385⟩,⟨(R u121 Z2535 121),Z6735,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩,⟨⟨(R u7 Z719 7),(R Z5417 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5998,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6923,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,(R (R Z4012 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4314 u27 27) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z800,(R (R (R Z5444 u27 27) u42 42) u106 106),Z800,Z800⟩,⟨(R u52 Z1821 52),Z6048,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2863,Z7069,Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4662,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z5553 u93 93),Z1038,Z1038⟩,⟨(R Z2052 u38 38),Z6284,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3197 126),(R Z7549 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4901,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1212,Z5673,Z1212,Z1212⟩,⟨(R Z2344 u110 110),Z6518,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3446⟩,⟨⟨(R u92 Z591 92),Z5299,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5835,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u52 Z2619 52),Z6810,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4374 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z5482 u27 27),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z6114,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2925 u104 104) u116 116),Z7144,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z290,(R (R Z4774 u42 42) u106 106),Z290,Z290⟩,⟨Z1082,(R Z5581 u93 93),Z1082,Z1082⟩,⟨Z2198,Z6348,Z2198,Z2198⟩,⟨(R u126 Z3304 126),(R Z7724 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z483,Z4979,Z483,Z483⟩,⟨(R u57 Z1242 57),(R (R Z5758 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2427,Z6616,Z2427,Z2427⟩,Z3519⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5338 u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5864,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2672 52),Z6860,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4461,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),(R Z5500 u27 27),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1902 102),Z6170,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2956 121),(R Z7265 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4809 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,(R (R Z5614 u42 42) u106 106),Z1126,Z1126⟩,⟨Z2248,Z6408,Z2248,Z2248⟩,⟨Z3335,(R (R Z7823 u99 99) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z540 u79 79),(R Z5056 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1331,(R (R Z5777 u42 42) u106 106),Z1331,Z1331⟩,⟨Z2472,(R Z6676 u104 104),Z2472,Z2472⟩,Z3568⟩,⟨⟨Z690,(R Z5389 u127 127),Z690,Z690⟩,⟨(R u92 Z1649 92),Z5970,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2758,Z6890,Z2758,Z2758⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4580 u42 42) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R (R (R Z5522 u42 42) u93 93) u106 106),Z958,Z958⟩,⟨(R u7 Z1986 7),Z6218,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),Z7435,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4867 u42 42) u106 106) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z5645,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2286,Z6464,Z2286,Z2286⟩,Z3384⟩,⟨⟨(R Z572 u28 28),Z5243,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5798,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u121 Z2544 121),(R Z6743 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3633⟩,⟨⟨(R u7 Z725 7),(R (R Z5424 u27 27) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1750 102),Z6008,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6950,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4330 u27 27) u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z807 u79 79),(R (R (R Z5465 u27 27) u42 42) u106 106),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1825,Z6058,Z1825,Z1825⟩,⟨Z2874,Z7078,Z2874,Z2874⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4674,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,(R Z5562 u93 93),Z1049,Z1049⟩,⟨Z2083,Z6298,Z2083,Z2083⟩,⟨(R u126 Z3203 126),(R Z7624 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4940,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),Z5695,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6530,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3471⟩,⟨⟨Z606,Z5305,Z606,Z606⟩,⟨(R u126 Z1544 126),(R Z5846 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2652,Z6818,Z2652,Z2652⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4394 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R (R Z5487 u27 27) u127 127),Z864,Z864⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6124,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7185,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4784 u27 27),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5585 u93 93) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2221,Z6356,Z2221,Z2221⟩,⟨Z3317,Z7775,Z3317,Z3317⟩⟩,⟨⟨(R Z492 u106 106),(R Z4990 u127 127),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u121 Z1271 121),(R (R Z5762 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2449 u79 79),(R (R Z6634 u99 99) u104 104),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3530⟩,⟨⟨(R u46 Z656 46),Z5356,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1614,(R Z5868 u127 127),Z1614,Z1614⟩,⟨(R u52 Z2680 52),(R Z6866 u99 99),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,(R Z5504 u27 27),Z910,Z910⟩,⟨Z1923,Z6178,Z1923,Z1923⟩,⟨(R u121 Z2960 121),(R Z7284 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4824 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z5625,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2252,(R Z6424 u99 99),Z2252,Z2252⟩,⟨Z3352,(R Z7831 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z546,(R (R Z5208 u27 27) u93 93),Z546,Z546⟩,⟨(R u92 Z1372 92),(R (R Z5781 u42 42) u106 106),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6708,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3593⟩,⟨⟨(R Z702 u110 110),Z5405,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1663 1),Z5978,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2769,Z6895,Z2769,Z2769⟩,Z3883⟩⟩,⟨⟨⟨Z156,(R (R (R Z4586 u42 42) u106 106) u127 127),Z156,Z156⟩,⟨(R u84 Z999 84),(R Z5530 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),Z6236,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),(R Z7463 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4874,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5649 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2291 u106 106),Z6480,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3390⟩,⟨⟨Z576,Z5256,Z576,Z576⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5816 u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u121 Z2551 121),(R Z6757 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3647⟩,⟨⟨Z771,(R (R Z5429 u27 27) u93 93),Z771,Z771⟩,⟨(R Z1762 u106 106),Z6016,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2830,Z6973,Z2830,Z2830⟩,(R (R Z4082 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4340 u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5469 u27 27) u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1830 52),Z6080,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2878,(R Z7100 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R Z269 u38 38),(R Z4707 u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1070 u93 93),(R Z5566 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2123 121),Z6306,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7656,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z443,(R Z4958 u27 27),Z443,Z443⟩,⟨Z1223,Z5700,Z1223,Z1223⟩,⟨Z2402,Z6580,Z2402,Z2402⟩,Z3491⟩,⟨⟨Z620,(R Z5309 u127 127),Z620,Z620⟩,⟨Z1553,Z5855,Z1553,Z1553⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6834 u104 104),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4409 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R Z5492 u27 27),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,Z6136,Z1885,Z1885⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7202,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z311 7),Z4796,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1108,Z5591,Z1108,Z1108⟩,⟨Z2234,(R Z6374 u99 99),Z2234,Z2234⟩,⟨Z3321,(R Z7787 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z5014 u42 42) u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1288,(R (R Z5768 u42 42) u106 106),Z1288,Z1288⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6644 u99 99),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3546⟩,⟨⟨(R u46 Z667 46),(R (R Z5375 u42 42) u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5872 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2719,(R Z6875 u104 104),Z2719,Z2719⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4561 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R (R Z5508 u27 27) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6186,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u121 Z2964 121),Z7367,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4842,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5630,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2262,(R Z6432 u104 104),Z2262,Z2262⟩,Z3359⟩,⟨⟨Z551,(R Z5218 u27 27),Z551,Z551⟩,⟨(R u92 Z1376 92),(R (R (R Z5785 u42 42) u106 106) u127 127),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R Z2506 u104 104) u110 110),Z6720,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3611⟩,⟨⟨(R u7 Z710 7),Z5412,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5986,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2803 126),Z6900,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3947⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4603,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u71 Z2018 71),Z6250,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z7483,Z3071,Z3071⟩⟩,⟨⟨(R Z386 u104 104),Z4889,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1182,(R (R Z5664 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2295,Z6500,Z2295,Z2295⟩,Z3425⟩,⟨⟨(R u92 Z580 92),(R (R Z5271 u42 42) u106 106),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5826,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u52 Z2576 52),(R Z6772 u99 99),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3663⟩,⟨⟨Z779,(R Z5435 u27 27),Z779,Z779⟩,⟨Z1787,Z6030,Z1787,Z1787⟩,⟨Z2842,(R (R Z7017 u99 99) u104 104),Z2842,Z2842⟩,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4276 u42 42) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z797,(R Z5440 u27 27),Z797,Z797⟩,⟨Z1818,Z6042,Z1818,Z1818⟩,⟨Z2855,Z7049,Z2855,Z2855⟩⟩,⟨⟨Z189,(R Z4648 u127 127),Z189,Z189⟩,⟨Z1023,(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),Z1023,Z1023⟩,⟨Z2036,Z6272,Z2036,Z2036⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7539 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4897 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),(R (R Z5669 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2334,Z6512,Z2334,Z2334⟩,Z3441⟩,⟨⟨(R u92 Z588 92),Z5288,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z1461,Z5832,Z1461,Z1461⟩,⟨(R Z2610 u116 116),Z6789,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4355 u27 27),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z5479 u27 27),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1837 52),Z6104,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7137,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z287,Z4743,Z287,Z287⟩,⟨Z1076,(R Z5578 u93 93),Z1076,Z1076⟩,⟨Z2189,(R Z6330 u104 104),Z2189,Z2189⟩,⟨(R (R Z3235 u61 61) u64 64),Z7701,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z467,(R (R Z4965 u27 27) u127 127),Z467,Z467⟩,⟨Z1228,(R (R Z5755 u42 42) u106 106),Z1228,Z1228⟩,⟨Z2418,(R Z6602 u99 99),Z2418,Z2418⟩,Z3505⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5323 u27 27),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R Z1574 u27 27),(R Z5861 u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u52 Z2668 52),(R Z6856 u99 99),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4437,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,(R Z5497 u27 27),Z897,Z897⟩,⟨Z1897,(R Z6152 u104 104),Z1897,Z1897⟩,⟨(R u121 Z2953 121),(R Z7222 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4803 u27 27) u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1123,(R (R Z5610 u42 42) u106 106),Z1123,Z1123⟩,⟨(R Z2241 u99 99),Z6400,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3328,(R Z7800 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z523,Z5022,Z523,Z523⟩,⟨(R u92 Z1317 92),(R (R Z5774 u42 42) u106 106),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2461,Z6664,Z2461,Z2461⟩,Z3563⟩,⟨⟨Z683,(R (R Z5380 u42 42) u106 106),Z683,Z683⟩,⟨Z1642,Z5962,Z1642,Z1642⟩,⟨Z2746,Z6887,Z2746,Z2746⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4571 u42 42) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),(R Z5518 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1977,(R Z6208 u99 99),Z1977,Z1977⟩,⟨(R u57 Z3019 57),Z7415,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4864 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5639,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2276,Z6450,Z2276,Z2276⟩,Z3378⟩,⟨⟨Z564,(R Z5227 u93 93),Z564,Z564⟩,⟨Z1386,Z5794,Z1386,Z1386⟩,⟨(R u121 Z2538 121),Z6739,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3617⟩,⟨⟨(R u7 Z720 7),(R (R Z5418 u27 27) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1739 102),(R Z6002 u99 99),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u126 Z2813 126),Z6928,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4315 u27 27) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z804,(R Z5452 u27 27),Z804,Z804⟩,⟨Z1822,Z6052,Z1822,Z1822⟩,⟨Z2864,Z7073,Z2864,Z2864⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4666,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R (R Z5558 u93 93) u127 127),Z1044,Z1044⟩,⟨(R Z2053 u38 38),Z6292,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3199 126),Z7601,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4903 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),(R Z5686 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2345 u110 110),Z6520,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3447⟩,⟨⟨Z594,Z5301,Z594,Z594⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5836 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u52 Z2620 52),(R Z6811 u99 99),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4382 u42 42) u93 93) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z5483 u27 27),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1866 u99 99) u104 104),Z6116,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2926 u116 116),(R (R Z7153 u99 99) u104 104),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u102 Z291 102),Z4776,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1088,(R Z5582 u93 93),Z1088,Z1088⟩,⟨Z2207,Z6350,Z2207,Z2207⟩,⟨(R u126 Z3305 126),Z7727,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z488 u106 106),Z4983,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u57 Z1253 57),(R (R Z5759 u42 42) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2428,Z6620,Z2428,Z2428⟩,Z3521⟩,⟨⟨Z652,Z5348,Z652,Z652⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5865 u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u52 Z2674 52),(R Z6863 u99 99),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4474 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),(R Z5501 u27 27),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1903 102),Z6172,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2957 121),(R Z7267 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4811 u27 27),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1127,(R (R Z5615 u42 42) u106 106),Z1127,Z1127⟩,⟨Z2249,Z6416,Z2249,Z2249⟩,⟨Z3337,(R (R Z7824 u99 99) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z541 u79 79),(R Z5193 u27 27),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1339,(R (R (R Z5778 u42 42) u106 106) u127 127),Z1339,Z1339⟩,⟨Z2486,(R Z6680 u104 104),Z2486,Z2486⟩,Z3570⟩,⟨⟨Z692,Z5395,Z692,Z692⟩,⟨Z1652,Z5972,Z1652,Z1652⟩,⟨Z2761,Z6892,Z2761,Z2761⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4582 u42 42) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R Z5523 u93 93),Z969,Z969⟩,⟨(R u7 Z1987 7),Z6224,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),(R Z7456 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4868,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z5646 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2287,(R Z6468 u99 99),Z2287,Z2287⟩,Z3385⟩,⟨⟨Z573,(R (R Z5248 u42 42) u106 106),Z573,Z573⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5800,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u121 Z2547 121),Z6744,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩,⟨⟨Z758,(R (R Z5425 u27 27) u93 93),Z758,Z758⟩,⟨(R u102 Z1751 102),(R Z6010 u104 104),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2825,(R Z6952 u99 99),Z2825,Z2825⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4331 u27 27) u42 42) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z808 u79 79),(R (R (R Z5466 u27 27) u42 42) u106 106),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u52 Z1826 52),Z6060,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2875 u127 127),Z7083,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4683,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,(R Z5563 u93 93),Z1053,Z1053⟩,⟨(R u57 Z2095 57),Z6300,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),Z7627,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4952 u27 27) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),Z5696,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6532,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3472⟩,⟨⟨Z609,(R Z5306 u127 127),Z609,Z609⟩,⟨(R u126 Z1545 126),Z5848,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2657,(R Z6822 u99 99),Z2657,Z2657⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4405 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,(R Z5488 u27 27),Z873,Z873⟩,⟨(R (R Z1870 u104 104) u116 116),Z6126,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7189,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4787,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5586 u93 93) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,⟨Z3318,(R (R Z7777 u99 99) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z493,(R Z5001 u127 127),Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R Z5765 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z6636 u99 99) u104 104),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3531⟩,⟨⟨Z657,Z5360,Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5869,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2683 52),(R Z6868 u99 99),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4510 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,(R (R Z5505 u27 27) u127 127),Z915,Z915⟩,⟨(R u102 Z1956 102),Z6180,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2961 121),Z7287,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4828 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5627,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2259,Z6426,Z2259,Z2259⟩,Z3353⟩,⟨⟨Z547,(R Z5209 u27 27),Z547,Z547⟩,⟨(R u92 Z1373 92),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6713,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3594⟩,⟨⟨(R Z703 u110 110),Z5406,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1672 1),Z5980,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2770,(R Z6896 u104 104),Z2770,Z2770⟩,Z3886⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4594,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R (R Z5542 u42 42) u93 93) u106 106),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1995 7),Z6240,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),(R (R Z7469 u99 99) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4876,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5651 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2292 u106 106),Z6484,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3412⟩,⟨⟨Z577,(R (R Z5268 u42 42) u106 106),Z577,Z577⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5818,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2556,(R Z6759 u104 104),Z2556,Z2556⟩,Z3649⟩,⟨⟨Z774,(R (R (R Z5430 u27 27) u93 93) u127 127),Z774,Z774⟩,⟨Z1771,Z6020,Z1771,Z1771⟩,⟨Z2836,(R Z6975 u99 99),Z2836,Z2836⟩,(R (R Z4084 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4341 u27 27),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5470 u27 27) u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R Z6082 u104 104),Z1831,Z1831⟩,⟨(R u52 Z2884 52),(R Z7102 u104 104),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4719 u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1072,(R Z5567 u93 93),Z1072,Z1072⟩,⟨(R u121 Z2125 121),Z6308,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,(R Z7662 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z452,(R Z4959 u27 27),Z452,Z452⟩,⟨Z1224,Z5705,Z1224,Z1224⟩,⟨Z2404,(R Z6584 u104 104),Z2404,Z2404⟩,Z3498⟩,⟨⟨Z621,Z5310,Z621,Z621⟩,⟨Z1556,(R Z5856 u127 127),Z1556,Z1556⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6849 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4411 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z888 u20 20),(R (R Z5493 u27 27) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1888,(R Z6142 u99 99),Z1888,Z1888⟩,⟨(R u121 Z2949 121),Z7203,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4797,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1113,Z5592,Z1113,Z1113⟩,⟨(R Z2236 u99 99),Z6380,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3322,(R Z7790 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z515,(R (R Z5015 u42 42) u106 106),Z515,Z515⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5769 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2454,(R Z6650 u99 99),Z2454,Z2454⟩,Z3547⟩,⟨⟨(R u46 Z670 46),(R (R Z5376 u42 42) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1635,Z5954,Z1635,Z1635⟩,⟨Z2735,Z6878,Z2735,Z2735⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4562 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5512 u93 93),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6188,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7372 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4859 u42 42) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z5631 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2268 u42 42),Z6436,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3372⟩,⟨⟨Z553,(R Z5220 u27 27),Z553,Z553⟩,⟨(R u92 Z1377 92),(R (R Z5786 u42 42) u106 106),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u57 Z2509 57),(R Z6724 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨(R u7 Z713 7),Z5413,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5988,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6903,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3982⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4624,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1008 84),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),Z6252,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7503,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4891,Z387,Z387⟩,⟨Z1197,(R (R Z5665 u42 42) u106 106),Z1197,Z1197⟩,⟨(R u46 Z2299 46),Z6504,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3427⟩,⟨⟨Z581,(R (R Z5274 u42 42) u106 106),Z581,Z581⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5828,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6774 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3670⟩,⟨⟨Z780,(R Z5436 u27 27),Z780,Z780⟩,⟨Z1788,Z6032,Z1788,Z1788⟩,⟨Z2848,Z7031,Z2848,Z2848⟩,(R Z4249 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4278,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,(R Z5441 u27 27),Z798,Z798⟩,⟨Z1819,Z6044,Z1819,Z1819⟩,⟨Z2857,Z7059,Z2857,Z2857⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4650,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,(R Z5551 u93 93),Z1025,Z1025⟩,⟨Z2047,(R Z6276 u104 104),Z2047,Z2047⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7541 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4898,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1208 u20 20),(R (R Z5670 u42 42) u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2336,(R Z6514 u104 104),Z2336,Z2336⟩,Z3443⟩,⟨⟨(R u92 Z589 92),Z5290,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5833,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2612 u116 116),Z6794,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4359 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z5480 u27 27) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1838 52),Z6110,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2908,(R Z7140 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u102 Z288 102),Z4744,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1077,(R Z5579 u93 93),Z1077,Z1077⟩,⟨Z2194,(R Z6332 u104 104),Z2194,Z2194⟩,⟨(R u126 Z3301 126),(R Z7707 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z472,(R Z4967 u93 93),Z472,Z472⟩,⟨Z1232,(R (R Z5756 u42 42) u106 106),Z1232,Z1232⟩,⟨Z2423,(R Z6604 u99 99),Z2423,Z2423⟩,Z3506⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5325 u27 27),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5862 u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u52 Z2669 52),Z6857,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4455,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),(R (R Z5498 u27 27) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1899 102),Z6160,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2954 121),Z7227,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4807 u27 27),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1124,(R (R Z5611 u42 42) u106 106),Z1124,Z1124⟩,⟨Z2242,Z6404,Z2242,Z2242⟩,⟨Z3331,(R Z7803 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z529,Z5027,Z529,Z529⟩,⟨(R u92 Z1326 92),(R (R Z5775 u42 42) u106 106),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2463,Z6672,Z2463,Z2463⟩,Z3564⟩,⟨⟨Z686,(R (R (R Z5381 u42 42) u106 106) u127 127),Z686,Z686⟩,⟨(R u92 Z1644 92),Z5964,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2755,Z6888,Z2755,Z2755⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4577 u42 42) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R Z5519 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1981 7),Z6212,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R Z7416 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4865 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5643,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2277,Z6452,Z2277,Z2277⟩,Z3380⟩,⟨⟨(R Z569 u28 28),(R Z5231 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1387,(R Z5795 u127 127),Z1387,Z1387⟩,⟨(R u121 Z2541 121),Z6740,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5421 u27 27) u42 42) u93 93) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,(R Z6004 u99 99),Z1741,Z1741⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6937,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4319 u27 27),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z805 u79 79),(R (R Z5453 u27 27) u127 127),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1823,Z6054,Z1823,Z1823⟩,⟨(R Z2872 u127 127),(R Z7075 u99 99),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4670 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R Z5559 u93 93),Z1046,Z1046⟩,⟨(R Z2054 u38 38),Z6294,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 Z3200 126),(R (R Z7613 u99 99) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4925,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1215 84),Z5691,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2346 u110 110),Z6522,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3469⟩,⟨⟨Z599,Z5303,Z599,Z599⟩,⟨(R u126 Z1541 126),(R Z5837 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2623 52),(R Z6813 u104 104),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3755⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4386 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z5485 u27 27),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6118,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7163 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u102 Z293 102),Z4782,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5583 u93 93) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2210,Z6352,Z2210,Z2210⟩,⟨(R u126 Z3306 126),(R Z7769 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z489 u106 106),Z4987,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u57 Z1254 57),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2432,Z6628,Z2432,Z2432⟩,Z3524⟩,⟨⟨Z653,Z5350,Z653,Z653⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5866,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2677 52),(R (R Z6864 u99 99) u104 104),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4478,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),(R (R Z5502 u27 27) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1905 102),Z6174,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2958 121),(R (R Z7273 u99 99) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4812 u27 27) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1128,(R (R (R Z5616 u42 42) u106 106) u127 127),Z1128,Z1128⟩,⟨Z2250,Z6420,Z2250,Z2250⟩,⟨Z3341,(R Z7827 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z544 u79 79),Z5206,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u92 Z1369 92),(R (R Z5779 u42 42) u106 106),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2487,(R Z6688 u104 104),Z2487,Z2487⟩,Z3589⟩,⟨⟨(R Z700 u110 110),(R Z5396 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1656,Z5974,Z1656,Z1656⟩,⟨Z2766,Z6893,Z2766,Z2766⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4583 u42 42) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),(R Z5524 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1990 7),Z6232,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z7460,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4869,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5647,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2289 u106 106),Z6472,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3386⟩,⟨⟨Z574,Z5253,Z574,Z574⟩,⟨(R u92 Z1426 92),(R Z5810 u127 127),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u121 Z2548 121),Z6745,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩,⟨⟨Z764,(R (R Z5426 u27 27) u93 93),Z764,Z764⟩,⟨Z1754,(R Z6012 u104 104),Z1754,Z1754⟩,⟨Z2826,(R Z6964 u99 99),Z2826,Z2826⟩,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4332 u27 27) u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z809 u79 79),(R (R (R Z5467 u27 27) u42 42) u106 106),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1827,Z6068,Z1827,Z1827⟩,⟨(R Z2876 u127 127),Z7084,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z247,Z4699,Z247,Z247⟩,⟨Z1056,(R Z5564 u93 93),Z1056,Z1056⟩,⟨(R u57 Z2097 57),Z6302,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3206 126),Z7634,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,(R Z4953 u27 27),Z436,Z436⟩,⟨(R u84 Z1221 84),(R Z5697 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z6574 u99 99),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3488⟩,⟨⟨Z615,Z5307,Z615,Z615⟩,⟨(R u126 Z1546 126),(R Z5852 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6824 u104 104),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4407 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,(R Z5489 u27 27),Z882,Z882⟩,⟨Z1871,Z6128,Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z7195 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4793,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R (R Z5588 u42 42) u106 106),Z1103,Z1103⟩,⟨Z2225,Z6360,Z2225,Z2225⟩,⟨Z3319,(R Z7778 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z497,(R (R Z5012 u42 42) u106 106),Z497,Z497⟩,⟨(R u121 Z1277 121),(R (R Z5766 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6640 u99 99),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3534⟩,⟨⟨Z663,(R (R Z5373 u42 42) u106 106),Z663,Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5870 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z6869 u104 104),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4554 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R Z5506 u27 27),Z917,Z917⟩,⟨(R u102 Z1957 102),Z6182,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2962 121),Z7298,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4839 u42 42) u106 106),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1137 7),Z5628,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2260,Z6428,Z2260,Z2260⟩,Z3355⟩,⟨⟨Z548,(R (R (R Z5212 u27 27) u42 42) u106 106),Z548,Z548⟩,⟨(R u92 Z1374 92),(R (R Z5783 u42 42) u106 106),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R Z2503 u110 110),Z6717,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3596⟩,⟨⟨(R Z704 u110 110),Z5409,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1692 65),Z5982,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2771,Z6897,Z2771,Z2771⟩,Z3895⟩⟩,⟨⟨⟨Z163,Z4595,Z163,Z163⟩,⟨(R u84 Z1002 84),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1996 7),Z6244,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R Z7471 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4881,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5652 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2293,Z6492,Z2293,Z2293⟩,Z3413⟩,⟨⟨(R u92 Z578 92),(R (R Z5269 u42 42) u106 106),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5821,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2560,Z6760,Z2560,Z2560⟩,Z3651⟩,⟨⟨Z775,(R Z5431 u27 27),Z775,Z775⟩,⟨Z1773,Z6026,Z1773,Z1773⟩,⟨Z2837,Z6983,Z2837,Z2837⟩,Z4221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4342 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5471 u27 27) u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1834 52),(R Z6084 u104 104),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2885 52),Z7104,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4720 u127 127),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1073 u93 93),(R Z5570 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2126 121),Z6316,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7668 u99 99) u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z454,(R Z4960 u27 27),Z454,Z454⟩,⟨(R u84 Z1225 84),(R Z5707 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2407,Z6588,Z2407,Z2407⟩,Z3500⟩,⟨⟨Z623,(R Z5311 u127 127),Z623,Z623⟩,⟨Z1557,Z5857,Z1557,Z1557⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6851 u104 104),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4419 u93 93) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),(R Z5494 u27 27),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1893 u38 38),(R Z6144 u99 99),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2950 121),Z7204,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4799 u27 27) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,Z5593,Z1114,Z1114⟩,⟨(R Z2237 u99 99),(R Z6382 u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3324,Z7791,Z3324,Z3324⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z5018 u42 42) u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5771 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2456 46),(R Z6652 u99 99),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3548⟩,⟨⟨Z679,(R (R Z5377 u42 42) u106 106),Z679,Z679⟩,⟨(R u92 Z1637 92),Z5956,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6884,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨Z87,(R (R Z4563 u42 42) u106 106),Z87,Z87⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5513 u93 93),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6190,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7378 u99 99) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4861 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5633,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2273,Z6440,Z2273,Z2273⟩,Z3373⟩,⟨⟨Z555,(R (R Z5221 u27 27) u127 127),Z555,Z555⟩,⟨Z1378,(R (R (R Z5787 u42 42) u106 106) u127 127),Z1378,Z1378⟩,⟨(R u57 Z2512 57),(R Z6726 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3614⟩,⟨⟨(R u7 Z714 7),(R Z5414 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5994,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2807 126),Z6905,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4002⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4630,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z5547 u42 42) u93 93) u106 106),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u71 Z2023 71),Z6260,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u92 Z3107 92),(R Z7505 u99 99),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u1 Z389 1),Z4892,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),(R (R Z5666 u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2304 46),(R Z6506 u99 99),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3428⟩,⟨⟨(R u92 Z582 92),(R (R Z5275 u42 42) u106 106),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5829,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2596,Z6780,Z2596,Z2596⟩,Z3689⟩,⟨⟨Z782,(R Z5437 u27 27),Z782,Z782⟩,⟨Z1789,Z6036,Z1789,Z1789⟩,⟨Z2849,Z7040,Z2849,Z2849⟩,(R Z4252 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4286,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,(R (R Z5442 u27 27) u127 127),Z799,Z799⟩,⟨Z1820,Z6046,Z1820,Z1820⟩,⟨Z2858,Z7064,Z2858,Z2858⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4654,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z5552 u93 93),Z1032,Z1032⟩,⟨Z2048,Z6280,Z2048,Z2048⟩,⟨(R u126 Z3195 126),(R (R Z7547 u99 99) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4899,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2342 u110 110),(R Z6516 u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3445⟩,⟨⟨Z590,(R Z5291 u127 127),Z590,Z590⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5834 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,Z6795,Z2613,Z2613⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4366 u27 27) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z5481 u27 27),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1859,Z6112,Z1859,Z1859⟩,⟨Z2913,Z7141,Z2913,Z2913⟩⟩,⟨⟨(R u102 Z289 102),Z4771,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1079,(R (R Z5580 u93 93) u127 127),Z1079,Z1079⟩,⟨Z2196,Z6340,Z2196,Z2196⟩,⟨(R u126 Z3302 126),(R (R Z7713 u99 99) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z477,(R Z4977 u93 93),Z477,Z477⟩,⟨Z1235,(R (R Z5757 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2425,(R Z6612 u104 104),Z2425,Z2425⟩,Z3517⟩,⟨⟨(R Z650 u93 93),(R Z5336 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5863,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2671 52),(R Z6858 u104 104),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4456,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),(R Z5499 u27 27),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1900 102),Z6168,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2955 121),Z7262,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4808 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1125,(R (R Z5612 u42 42) u106 106),Z1125,Z1125⟩,⟨Z2247,Z6406,Z2247,Z2247⟩,⟨Z3333,(R Z7809 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z535,Z5048,Z535,Z535⟩,⟨(R u92 Z1328 92),(R (R Z5776 u42 42) u106 106),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u46 Z2469 46),(R Z6674 u104 104),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3566⟩,⟨⟨Z689,Z5382,Z689,Z689⟩,⟨Z1646,Z5968,Z1646,Z1646⟩,⟨Z2757,Z6889,Z2757,Z2757⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4579 u42 42) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5520 u93 93) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1984 7),(R Z6216 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),(R Z7418 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4866 u42 42) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),Z5644,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2285,Z6460,Z2285,Z2285⟩,Z3382⟩,⟨⟨(R Z571 u28 28),(R (R Z5234 u93 93) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1393,Z5796,Z1393,Z1393⟩,⟨(R u121 Z2542 121),(R Z6741 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨(R u7 Z723 7),(R (R Z5423 u27 27) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1744 102),Z6006,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 Z2816 126),Z6942,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4322 u27 27),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z806 u79 79),(R (R (R Z5464 u27 27) u42 42) u106 106),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u52 Z1824 52),Z6056,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2873 u127 127),(R Z7077 u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4672 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,(R Z5561 u93 93),Z1047,Z1047⟩,⟨Z2055,Z6296,Z2055,Z2055⟩,⟨(R u126 Z3201 126),(R Z7615 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4929,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1217,Z5693,Z1217,Z1217⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6524,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3470⟩,⟨⟨Z602,Z5304,Z602,Z602⟩,⟨(R u126 Z1542 126),Z5845,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2632,Z6815,Z2632,Z2632⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4392 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R Z5486 u27 27),Z859,Z859⟩,⟨(R (R Z1868 u99 99) u116 116),Z6120,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R Z2928 u104 104),Z7179,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z294,(R Z4783 u127 127),Z294,Z294⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5584 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2219,Z6354,Z2219,Z2219⟩,⟨(R Z3315 u127 127),(R Z7771 u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z490 u106 106),Z4989,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1270 121),(R (R Z5761 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2438,(R Z6632 u99 99),Z2438,Z2438⟩,Z3528⟩,⟨⟨Z654,(R (R Z5353 u42 42) u106 106),Z654,Z654⟩,⟨Z1606,(R Z5867 u127 127),Z1606,Z1606⟩,⟨(R u52 Z2678 52),(R Z6865 u99 99),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4486,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),(R Z5503 u27 27),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1911,Z6176,Z1911,Z1911⟩,⟨(R u121 Z2959 121),(R Z7275 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4816 u42 42) u93 93) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z5617,Z1129,Z1129⟩,⟨Z2251,(R Z6422 u99 99),Z2251,Z2251⟩,⟨Z3351,(R Z7829 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z545 u79 79),(R Z5207 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u92 Z1370 92),(R (R Z5780 u42 42) u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2499,Z6700,Z2499,Z2499⟩,Z3591⟩,⟨⟨(R Z701 u110 110),Z5403,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1659,Z5976,Z1659,Z1659⟩,⟨Z2767,(R Z6894 u99 99),Z2767,Z2767⟩,Z3882⟩⟩,⟨⟨⟨Z141,(R (R Z4584 u42 42) u106 106),Z141,Z141⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5527 u93 93),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u7 Z1992 7),Z6234,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z7461 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4870,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5648,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2290 u106 106),(R Z6476 u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3388⟩,⟨⟨(R u92 Z575 92),Z5255,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5815 u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u121 Z2550 121),Z6751,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3645⟩,⟨⟨Z770,(R (R Z5427 u27 27) u93 93),Z770,Z770⟩,⟨(R u102 Z1757 102),Z6014,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2827,Z6968,Z2827,Z2827⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4334 u27 27),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R (R Z5468 u27 27) u42 42) u106 106),Z811,Z811⟩,⟨(R u52 Z1828 52),(R Z6076 u99 99),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2877 u127 127),(R Z7090 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z268,Z4702,Z268,Z268⟩,⟨Z1062,(R (R Z5565 u93 93) u127 127),Z1062,Z1062⟩,⟨(R u121 Z2121 121),Z6304,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3208 126),(R Z7636 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,(R (R (R Z4956 u27 27) u42 42) u106 106),Z440,Z440⟩,⟨Z1222,Z5699,Z1222,Z1222⟩,⟨Z2401,(R Z6576 u99 99),Z2401,Z2401⟩,Z3489⟩,⟨⟨Z618,Z5308,Z618,Z618⟩,⟨(R Z1547 u93 93),Z5854,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2661 u116 116),(R Z6832 u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3794⟩⟩,⟨⟨⟨Z35,(R Z4408 u93 93),Z35,Z35⟩,⟨(R Z885 u20 20),(R Z5490 u27 27),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1883,Z6134,Z1883,Z1883⟩,⟨(R u57 Z2941 57),Z7198,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4794,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,Z5590,Z1105,Z1105⟩,⟨Z2228,Z6368,Z2228,Z2228⟩,⟨Z3320,Z7783,Z3320,Z3320⟩⟩,⟨⟨Z500,(R (R Z5013 u42 42) u106 106),Z500,Z500⟩,⟨(R Z1282 u93 93),(R (R (R Z5767 u42 42) u106 106) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6642 u99 99),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3545⟩,⟨⟨(R u46 Z665 46),(R (R Z5374 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5871 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z6874 u104 104),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4556 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5507 u27 27) u127 127),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u102 Z1969 102),Z6184,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2963 121),Z7303,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,Z4840,Z334,Z334⟩,⟨(R u7 Z1139 7),Z5629,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2261,(R Z6430 u104 104),Z2261,Z2261⟩,Z3357⟩,⟨⟨Z550,(R Z5214 u27 27),Z550,Z550⟩,⟨(R u92 Z1375 92),(R (R Z5784 u42 42) u106 106),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6719,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3610⟩,⟨⟨(R u7 Z707 7),Z5410,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5984,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2800 126),Z6898,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z3935 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4602,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1997 7),Z6248,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),(R Z7480 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4882 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R (R Z5663 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2294 u106 106),Z6498,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3422⟩,⟨⟨Z579,(R (R Z5270 u42 42) u106 106),Z579,Z579⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5825,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u52 Z2564 52),Z6771,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3661⟩,⟨⟨Z777,(R (R (R Z5433 u27 27) u42 42) u106 106),Z777,Z777⟩,⟨Z1779,Z6028,Z1779,Z1779⟩,⟨Z2839,(R Z6985 u99 99),Z2839,Z2839⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4343 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R (R (R Z5472 u27 27) u42 42) u106 106) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u52 Z1835 52),Z6100,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2888,Z7107,Z2888,Z2888⟩⟩,⟨⟨(R Z272 u38 38),(R Z4725 u127 127),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1074 u93 93),(R Z5573 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2128 121),(R Z6324 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7682,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z461,(R Z4961 u27 27),Z461,Z461⟩,⟨(R u84 Z1226 84),(R (R Z5753 u42 42) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2408,Z6592,Z2408,Z2408⟩,Z3501⟩,⟨⟨Z625,(R Z5312 u127 127),Z625,Z625⟩,⟨Z1568,(R Z5859 u127 127),Z1568,Z1568⟩,⟨(R Z2665 u99 99),Z6852,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4422,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),(R Z5495 u27 27),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1894 u38 38),Z6148,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2951 121),(R Z7208 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4800 u27 27),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1116,(R (R Z5608 u42 42) u106 106),Z1116,Z1116⟩,⟨(R Z2239 u99 99),(R Z6384 u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3325,Z7795,Z3325,Z3325⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5019 u42 42) u106 106),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5772 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2458 46),(R Z6654 u104 104),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3550⟩,⟨⟨Z680,(R (R Z5378 u42 42) u106 106),Z680,Z680⟩,⟨(R u92 Z1638 92),Z5958,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6885,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z4568 u42 42) u106 106),Z88,Z88⟩,⟨(R Z943 u27 27),(R Z5514 u93 93),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6192,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7392,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4862 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z5636,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2274,Z6446,Z2274,Z2274⟩,Z3375⟩,⟨⟨Z557,(R Z5222 u93 93),Z557,Z557⟩,⟨Z1384,(R (R (R Z5788 u42 42) u106 106) u127 127),Z1384,Z1384⟩,⟨(R u57 Z2518 57),Z6733,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3615⟩,⟨⟨(R u7 Z716 7),Z5415,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5996,Z1712,Z1712⟩,⟨(R u126 Z2809 126),Z6906,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4010 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4631,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6264,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u92 Z3116 92),Z7513,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4893 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),(R (R Z5667 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2310,(R Z6508 u99 99),Z2310,Z2310⟩,Z3430⟩,⟨⟨Z583,Z5278,Z583,Z583⟩,⟨(R u92 Z1443 92),Z5830,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2607 u116 116),(R Z6786 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3690⟩,⟨⟨Z783,(R Z5438 u27 27),Z783,Z783⟩,⟨Z1790,Z6038,Z1790,Z1790⟩,⟨Z2852,(R Z7046 u99 99),Z2852,Z2852⟩,(R Z4255 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31269 ok31269)
