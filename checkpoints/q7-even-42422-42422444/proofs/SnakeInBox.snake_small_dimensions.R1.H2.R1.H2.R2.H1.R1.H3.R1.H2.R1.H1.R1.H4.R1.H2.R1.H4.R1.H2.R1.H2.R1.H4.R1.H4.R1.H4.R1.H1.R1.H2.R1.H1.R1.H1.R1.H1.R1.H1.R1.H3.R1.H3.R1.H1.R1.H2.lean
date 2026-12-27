import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s9776 : Store4 := (node (node (node (node (node (lf 872488965) (lf 132506789224625) (lf 81368826675212) (lf 872488965)) (node (lf 3959808043) (lf 3514795) (lf 127554489499686) (lf 3959808043)) (node (lf 15436792007) (lf 136353669906516) (lf 15436792007) (lf 15436792007)) (node (lf 136354006221012) (lf 7896161328929044070458) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 14228357269) (lf 7986798679) (lf 891800691847462924) (lf 14228357269)) (node (lf 12550840499) (lf 3408249) (lf 12550840499) (lf 12550840499)) (node (lf 5302214727) (lf 105564391079976) (lf 5302214727) (lf 5302214727)) (node (lf 14967070935) (lf 9150539929242110165056) (lf 14967070935) (lf 14967070935))) (node (node (lf 4228112407) (lf 3416479) (lf 90162369609750) (lf 4228112407)) (node (lf 1531963) (lf 1523770) (lf 1531963) (lf 1531963)) (node (lf 14430150867) (lf 128655746220096) (lf 14430150867) (lf 14430150867)) (node (lf 23891312676) (lf 8254996506) (lf 23891312676) (lf 23891312676))) (node (node (lf 88859811084653856798556166) (lf 3244331) (lf 91264431472666) (lf 88859811084653856798556166)) (node (lf 12886466746) (lf 126455112319016) (lf 12886466746) (lf 12886466746)) (node (lf 53332287348821) (lf 136355146301546) (lf 53332287348821) (lf 53332287348821)) (node (lf 15906726093) (lf 882796790993436680) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 9740061023700435124228) (lf 1007715) (lf 127553281097740) (lf 9740061023700435124228)) (node (lf 3288686605) (lf 3457381) (lf 1044953873959813188) (lf 3288686605)) (node (lf 5973270537) (lf 128657491050586) (lf 5973270537) (lf 5973270537)) (node (lf 52232909840411) (lf 8265123232001670463546) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 10404369013426501156891) (lf 8121147481) (lf 91264431472652) (lf 10404369013426501156891)) (node (lf 99517816152213) (lf 3219847) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 123157382692916) (lf 6510223437) (lf 6510223437)) (node (lf 1585320401457315920) (lf 9150539935839179931724) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10625612834976808796176) (lf 3211529) (lf 91264431472662) (lf 10625612834976808796176)) (node (lf 94905178115550791936065562) (lf 1785946) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1531272257522515988) (lf 123158993305676) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 15638257831) (lf 1744928776) (lf 15638257831) (lf 15638257831))) (node (node (lf 1884327) (lf 3440955) (lf 7305793446681575456800) (lf 1884327)) (node (lf 12953452704) (lf 136352327729216) (lf 12953452704) (lf 12953452704)) (node (lf 66526963769431) (lf 8265006121918684200988) (lf 66526963769431) (lf 66526963769431)) (node (lf 1974503) (lf 127556502716424) (lf 1974503) (lf 1974503)))) (node (node (node (lf 1140957193) (lf 1859795) (lf 4966236172) (lf 1140957193)) (node (lf 3154468903) (lf 3285391) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 131956428636256) (lf 44535388921925) (lf 44535388921925)) (node (lf 14899962066) (lf 7822338327135587500096) (lf 14899962066) (lf 14899962066))) (node (node (lf 15944730714125) (lf 1007723) (lf 81366679207956) (lf 15944730714125)) (node (lf 516119) (lf 3441021) (lf 516119) (lf 516119)) (node (lf 131956429430988) (lf 128655343566906) (lf 131956429430988) (lf 131956429430988)) (node (lf 123709622460577) (lf 8265105231896812109908) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 15033704604) (lf 3162383) (lf 891820483057057814) (lf 15033704604)) (node (lf 499771) (lf 112160655638556) (lf 499771) (lf 499771)) (node (lf 119311307415701) (lf 136353669906516) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905372803241) (lf 107756703105032) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2751782921) (lf 3375445) (lf 747687703063347236) (lf 2751782921)) (node (lf 696389) (lf 123158993305676) (lf 696389) (lf 696389)) (node (lf 8120901717) (lf 8043645209526441345082) (lf 8120901717) (lf 8120901717)) (node (lf 202317723467824) (lf 720657306387382284) (lf 202317723467824) (lf 202317723467824)))) (node (node (node (lf 5570256915) (lf 2007253) (lf 107756703137804) (lf 5570256915)) (node (lf 16107700401) (lf 3359091) (lf 16107700401) (lf 16107700401)) (node (lf 130306155323589) (lf 117658213859356) (lf 130306155323589) (lf 130306155323589)) (node (lf 1826911) (lf 8043735284817523802176) (lf 1826911) (lf 1826911))) (node (node (lf 1286292) (lf 1999084) (lf 7231844334202947633172) (lf 1286292)) (node (lf 991285) (lf 3383707) (lf 991285) (lf 991285)) (node (lf 1728595) (lf 117660629778496) (lf 1728595) (lf 1728595)) (node (lf 876643) (lf 9150666047623862812768) (lf 876643) (lf 876643))) (node (node (lf 2886000675) (lf 3277089) (lf 747685501624123418) (lf 2886000675)) (node (lf 499741) (lf 123155772080156) (lf 499741) (lf 499741)) (node (lf 103367511432038939215151174) (lf 126458870415456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13355992207350703931434) (lf 87963077918728) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 128104984289445) (lf 3408215) (lf 7305793449980110340134) (lf 128104984289445)) (node (lf 1736901) (lf 119860995244116) (lf 1736901) (lf 1736901)) (node (lf 136904298930391) (lf 7822338323837052616762) (lf 136904298930391) (lf 136904298930391)) (node (lf 16174948529) (lf 792714901499052044) (lf 16174948529) (lf 16174948529))))) (node (node (node (node (lf 2483101701) (lf 1007735) (lf 936830091722391564) (lf 2483101701)) (node (lf 7181131819) (lf 3375461) (lf 1044943978355015748) (lf 7181131819)) (node (lf 5436399685) (lf 119861129461846) (lf 5436399685) (lf 5436399685)) (node (lf 136354476007638) (lf 8043735281518988918842) (lf 136354476007638) (lf 136354476007638))) (node (node (lf 116560313417877) (lf 974951) (lf 936836688792256524) (lf 116560313417877)) (node (lf 12483723443) (lf 3424633) (lf 12483723443) (lf 12483723443)) (node (lf 6375989323) (lf 123156577386536) (lf 6375989323) (lf 6375989323)) (node (lf 123160269373654) (lf 8265105220901695832128) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 6375596055) (lf 3482023) (lf 91262015455254) (lf 6375596055)) (node (lf 34638576050203) (lf 1572928) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698586323) (lf 131954281152576) (lf 14698586323) (lf 14698586323)) (node (lf 1892455) (lf 91267720101926) (lf 1892455) (lf 1892455))) (node (node (lf 1376423) (lf 3473717) (lf 999890383049900058) (lf 1376423)) (node (lf 1581121) (lf 112162266251316) (lf 1581121) (lf 1581121)) (node (lf 5973401685) (lf 136355548954736) (lf 5973401685) (lf 5973401685)) (node (lf 16175177933) (lf 891803990382395400) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 5167620109) (lf 1007699) (lf 1745010700) (lf 5167620109)) (node (lf 2885984269) (lf 3506533) (lf 1044949476047454278) (lf 2885984269)) (node (lf 5436383241) (lf 136354072559706) (lf 5436383241) (lf 5436383241)) (node (lf 50033349713947) (lf 8634058113476532584506) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1286173) (lf 206716307161176) (lf 936856480001851404) (lf 1286173)) (node (lf 134152566751380) (lf 3375485) (lf 134152566751380) (lf 134152566751380)) (node (lf 7583965261) (lf 136351522422836) (lf 7583965261) (lf 7583965261)) (node (lf 1585320401457315872) (lf 9150593979034708475980) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 10625756950164884652048) (lf 3227913) (lf 4966400022) (lf 10625756950164884652048)) (node (lf 1556667) (lf 1835104) (lf 1556667) (lf 1556667)) (node (lf 1531270608053633044) (lf 131955086458956) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 128108608413863) (lf 87963077804040) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1384489) (lf 3522875) (lf 7674728328156437577760) (lf 1384489)) (node (lf 1613893) (lf 116561923440716) (lf 1613893) (lf 1613893)) (node (lf 8120901719) (lf 7527136375461634375738) (lf 8120901719) (lf 8120901719)) (node (lf 1925351) (lf 127556636950536) (lf 1925351) (lf 1925351)))) (node (node (node (lf 2214731785) (lf 1728691) (lf 114354578178060) (lf 2214731785)) (node (lf 132504104607913) (lf 3408241) (lf 132504104607913) (lf 132504104607913)) (node (lf 44535388921869) (lf 136354877866086) (lf 44535388921869) (lf 44535388921869)) (node (lf 14899962066) (lf 8265060184905422045248) (lf 14899962066) (lf 14899962066))) (node (node (lf 18143888187405) (lf 1007707) (lf 747678904554307604) (lf 18143888187405)) (node (lf 319511) (lf 3473789) (lf 319511) (lf 319511)) (node (lf 15034097868) (lf 136351925076026) (lf 15034097868) (lf 15034097868)) (node (lf 123709957996704) (lf 9150593983432754987092) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 15033958561) (lf 3293455) (lf 936856480001851414) (lf 15033958561)) (node (lf 532541) (lf 116558702215196) (lf 532541) (lf 532541)) (node (lf 1098997070630109380) (lf 123159664394326) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136355549880550) (lf 108856348950536) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 97318121824421) (lf 3391829) (lf 91264431505446) (lf 97318121824421)) (node (lf 5704884293) (lf 128656551526476) (lf 5704884293) (lf 5704884293)) (node (lf 8120967257) (lf 8265006138411358617658) (lf 8120967257) (lf 8120967257)) (node (lf 16175177961) (lf 738671705165299724) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1220629) (lf 2007221) (lf 108856348983308) (lf 1220629)) (node (lf 131954281685160) (lf 3391859) (lf 131954281685160) (lf 131954281685160)) (node (lf 13960323268) (lf 126454307012636) (lf 13960323268) (lf 13960323268)) (node (lf 53332690034775) (lf 8265096213702441074752) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 2214846491) (lf 1827007) (lf 7305631310497920057364) (lf 2214846491)) (node (lf 532521) (lf 1277980) (lf 532521) (lf 532521)) (node (lf 5839167571) (lf 119859653066816) (lf 5839167571) (lf 5839167571)) (node (lf 15772475619) (lf 9150639029324633423974) (lf 15772475619) (lf 15772475619))) (node (node (lf 1351717) (lf 3162407) (lf 882793492458504218) (lf 1351717)) (node (lf 1564735) (lf 128653330300956) (lf 1564735) (lf 1564735)) (node (lf 122060287959250) (lf 131956428636256) (lf 122060287959250) (lf 122060287959250)) (node (lf 15906726115) (lf 882793492458504200) (lf 15906726115) (lf 15906726115))) (node (node (lf 96768366002340) (lf 3359067) (lf 7674728331454972461094) (lf 96768366002340)) (node (lf 6912925767) (lf 123159530176596) (lf 6912925767) (lf 6912925767)) (node (lf 136904298930389) (lf 8043699252721969889338) (lf 136904298930389) (lf 136904298930389)) (node (lf 132507057856721) (lf 855765297221763084) (lf 132507057856721) (lf 132507057856721))))) (node (node (node (node (lf 73735) (lf 974947) (lf 972858889278226444) (lf 73735)) (node (lf 10994736881380318601250) (lf 3391845) (lf 7969930296323065118788) (lf 10994736881380318601250)) (node (lf 4765294601) (lf 126458199326806) (lf 4765294601) (lf 4765294601)) (node (lf 136354476007636) (lf 8265096210403906191418) (lf 136354476007636) (lf 136354476007636))) (node (node (lf 50031738724379) (lf 974935) (lf 90164919828492) (lf 50031738724379)) (node (lf 4094074901) (lf 3449251) (lf 4094074901) (lf 4094074901)) (node (lf 1712209) (lf 136350717116456) (lf 1712209) (lf 1712209)) (node (lf 1843297) (lf 8486511185782886891584) (lf 1843297) (lf 1843297))) (node (node (lf 1318945) (lf 3383707) (lf 122052099129366) (lf 1318945)) (node (lf 94905178124558541550665770) (lf 1671244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14698602707) (lf 136352327729216) (lf 14698602707) (lf 14698602707)) (node (lf 1612353544697692230) (lf 127556503167044) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 15436415143) (lf 3522869) (lf 104458571202586) (lf 15436415143)) (node (lf 106115691323553) (lf 123157382692916) (lf 106115691323553) (lf 106115691323553)) (node (lf 66526426882133) (lf 7084387479601361141788) (lf 66526426882133) (lf 66526426882133)) (node (lf 131957302051020) (lf 91264431472648) (lf 131957302051020) (lf 131957302051020)))) (node (node (node (lf 9887797112474236461060) (lf 811091) (lf 2818752524) (lf 9887797112474236461060)) (node (lf 4093992973) (lf 3359079) (lf 4093992973) (lf 4093992973)) (node (lf 58829979623499) (lf 126458870415456) (lf 58829979623499) (lf 58829979623499)) (node (lf 12765696389844703002698) (lf 9150566947541339553850) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 18143888236565) (lf 16712106216) (lf 15569862668) (lf 18143888236565)) (node (lf 134152566636692) (lf 3391869) (lf 134152566636692) (lf 134152566636692)) (node (lf 62128917192781) (lf 105565599039546) (lf 62128917192781) (lf 62128917192781)) (node (lf 123710025179345) (lf 9150639015030982262860) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 123708011454621) (lf 3260681) (lf 96761989693462) (lf 123708011454621)) (node (lf 1532082) (lf 2031736) (lf 1532082) (lf 1532082)) (node (lf 1531272257522401300) (lf 136353133035596) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905372803303) (lf 81365605449736) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 22542605918217) (lf 3547567) (lf 7674737335355692335136) (lf 22542605918217)) (node (lf 5704884293) (lf 117661435084876) (lf 5704884293) (lf 5704884293)) (node (lf 6510288981) (lf 7822284280641524072506) (lf 6510288981) (lf 6510288981)) (node (lf 16108044518) (lf 127557308121096) (lf 16108044518) (lf 16108044518)))) (node (node (node (lf 3288473609) (lf 134155586912434) (lf 91262015455244) (lf 3288473609)) (node (lf 12886352040) (lf 3457393) (lf 12886352040) (lf 12886352040)) (node (lf 42336231399437) (lf 136355146301546) (lf 42336231399437) (lf 42336231399437)) (node (lf 1818843) (lf 9150503900445091135552) (lf 1818843) (lf 1818843))) (node (node (lf 10738704532) (lf 1007675) (lf 882786895388688404) (lf 10738704532)) (node (lf 532533) (lf 3506557) (lf 532533) (lf 532533)) (node (lf 16107839692) (lf 112163071557696) (lf 16107839692) (lf 16107839692)) (node (lf 1859683) (lf 9150666041026793046100) (lf 1859683) (lf 1859683))) (node (node (lf 123158188531868) (lf 3162395) (lf 936857579513495574) (lf 123158188531868)) (node (lf 499765) (lf 117658213859356) (lf 499765) (lf 499765)) (node (lf 1098997070630109332) (lf 136353804124246) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 131957033582760) (lf 4966236168) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 128104447402149) (lf 3424597) (lf 792724798848761894) (lf 128104447402149)) (node (lf 14228750533) (lf 136353133035596) (lf 14228750533) (lf 14228750533)) (node (lf 123709622509781) (lf 8486367067296275890234) (lf 123709622509781) (lf 123709622509781)) (node (lf 16175145169) (lf 747678904554258444) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 46732801187861) (lf 8121147495) (lf 4966268940) (lf 46732801187861)) (node (lf 434227) (lf 3506547) (lf 434227) (lf 434227)) (node (lf 129756332400836) (lf 131951865233436) (lf 129756332400836) (lf 129756332400836)) (node (lf 15101321435) (lf 8486457142587358347328) (lf 15101321435) (lf 15101321435))) (node (node (lf 6375612447) (lf 1818814) (lf 7674566191972782178324) (lf 6375612447)) (node (lf 991297) (lf 1376296) (lf 991297) (lf 991297)) (node (lf 6107603027) (lf 123158187999296) (lf 6107603027) (lf 6107603027)) (node (lf 23891558468) (lf 134700106678284) (lf 23891558468) (lf 23891558468))) (node (node (lf 434213) (lf 3309863) (lf 891800691847462938) (lf 434213)) (node (lf 4362592315) (lf 131951865233436) (lf 4362592315) (lf 4362592315)) (node (lf 122060220809414) (lf 136354475212896) (lf 122060220809414) (lf 122060220809414)) (node (lf 15839617250) (lf 891800691847462920) (lf 15839617250) (lf 15839617250))) (node (node (lf 127554691580068) (lf 3473755) (lf 7674737338654227218470) (lf 127554691580068)) (node (lf 1753287) (lf 126458065109076) (lf 1753287) (lf 1753287)) (node (lf 1117015867454570708) (lf 8265060181606887161914) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 132507057856689) (lf 882786895388639244) (lf 132507057856689) (lf 132507057856689))))) (node (node (node (node (lf 319495) (lf 974931) (lf 999880487445102604) (lf 319495)) (node (lf 3288686629) (lf 3424613) (lf 1044949475913236548) (lf 3288686629)) (node (lf 5436399625) (lf 123159932829786) (lf 5436399625) (lf 5436399625)) (node (lf 52232909905995) (lf 8265105217603160948794) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 10404224882845128286226) (lf 2039929) (lf 882796790993436684) (lf 10404224882845128286226)) (node (lf 11363464594523139899412) (lf 3187075) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 53331750412365) (lf 105565196386356) (lf 53331750412365) (lf 53331750412365)) (node (lf 53332689952801) (lf 9150593972437638709312) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 53330676293661) (lf 3178761) (lf 87965896540182) (lf 53330676293661)) (node (lf 94905178124558541550665754) (lf 1753174) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1531272257522516036) (lf 116561923440716) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 15638257863) (lf 81365202731016) (lf 15638257863) (lf 15638257863))) (node (node (lf 15436415143) (lf 3359035) (lf 747685504040091680) (lf 15436415143)) (node (lf 12953567408) (lf 136351925076026) (lf 12953567408) (lf 12953567408)) (node (lf 6510288983) (lf 7822284264148849655836) (lf 6510288983) (lf 6510288983)) (node (lf 1974507) (lf 936839987327189000) (lf 1974507) (lf 1974507)))) (node (node (node (lf 9961593105864873607174) (lf 13651140118577370775602) (lf 107756703105036) (lf 9961593105864873607174)) (node (lf 3288719399) (lf 3457387) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 128657893703776) (lf 1679437) (lf 1679437)) (node (lf 12765696388194831515674) (lf 9150639005135377612858) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 18143888236557) (lf 16712106200) (lf 81365605466132) (lf 18143888236557)) (node (lf 516135) (lf 3416479) (lf 516135) (lf 516135)) (node (lf 7584096337) (lf 119859250413626) (lf 7584096337) (lf 7584096337)) (node (lf 123710025179297) (lf 9150666036628746534988) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 12886220956) (lf 3195149) (lf 104458571202582) (lf 12886220956)) (node (lf 4362575931) (lf 98966515908636) (lf 4362575931) (lf 4362575931)) (node (lf 119311307530389) (lf 117661971955796) (lf 119311307530389) (lf 119311307530389)) (node (lf 136904835915945) (lf 720657306387382280) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 26940786663433) (lf 3490125) (lf 999887084515311648) (lf 26940786663433)) (node (lf 630853) (lf 119860458373196) (lf 630853) (lf 630853)) (node (lf 66526963769429) (lf 7896071256936496496698) (lf 66526963769429) (lf 66526963769429)) (node (lf 24696987728) (lf 81365337014284) (lf 24696987728) (lf 24696987728)))) (node (node (node (lf 5435957257) (lf 2040053) (lf 2818785292) (lf 5435957257)) (node (lf 16107577512) (lf 3482023) (lf 16107577512) (lf 16107577512)) (node (lf 1495239061920055308) (lf 105563585773596) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1794258) (lf 7896161332227578953792) (lf 1794258) (lf 1794258))) (node (node (lf 1310877) (lf 25502367804) (lf 891794094777647124) (lf 1310877)) (node (lf 434217) (lf 3539325) (lf 434217) (lf 434217)) (node (lf 16107962577) (lf 116561118134336) (lf 16107962577) (lf 16107962577)) (node (lf 843875) (lf 9150593984532266614870) (lf 843875) (lf 843875))) (node (node (lf 2885984291) (lf 3244321) (lf 114354578604054) (lf 2885984291)) (node (lf 4094074909) (lf 119857237147676) (lf 4094074909) (lf 4094074909)) (node (lf 1761367) (lf 136354072559706) (lf 1761367) (lf 1761367)) (node (lf 1925227) (lf 114354578178056) (lf 1925227) (lf 1925227))) (node (node (lf 128104984289447) (lf 3490133) (lf 855775193632063526) (lf 128104984289447)) (node (lf 14228750533) (lf 117661971955796) (lf 14228750533) (lf 14228750533)) (node (lf 136903762043093) (lf 9150449853951027707962) (lf 136903762043093) (lf 136903762043093)) (node (lf 16175145137) (lf 81366679191564) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 117110136348821) (lf 991351) (lf 882793492458504204) (lf 117110136348821)) (node (lf 483379) (lf 3252619) (lf 483379) (lf 483379)) (node (lf 15839371460) (lf 136349911810076) (lf 15839371460) (lf 15839371460)) (node (lf 15101321431) (lf 8855392024062220468288) (lf 15101321431) (lf 15101321431))) (node (node (lf 6375596059) (lf 3318163) (lf 87963077918742) (lf 6375596059)) (node (lf 991273) (lf 1474612) (lf 991273) (lf 991273)) (node (lf 6107619411) (lf 126456722931776) (lf 6107619411) (lf 6107619411)) (node (lf 23891558436) (lf 16442277900) (lf 23891558436) (lf 23891558436))) (node (node (lf 1376421) (lf 3162411) (lf 936836688792256538) (lf 1376421)) (node (lf 12953575611) (lf 136349911810076) (lf 12953575611) (lf 12953575611)) (node (lf 1777753) (lf 136354877866086) (lf 1777753) (lf 1777753)) (node (lf 16175177963) (lf 936836688792256520) (lf 16175177963) (lf 16175177963))) (node (node (lf 127555161366694) (lf 3408225) (lf 936839987327483942) (lf 127555161366694)) (node (lf 1884359) (lf 128657088397396) (lf 1884359) (lf 1884359)) (node (lf 123159866687700) (lf 9150503897146556252218) (lf 123159866687700) (lf 123159866687700)) (node (lf 132507057660081) (lf 891794094777597964) (lf 132507057660081) (lf 132507057660081))))))
set_option maxRecDepth 524288 in
private def p9776 : Prog := (q (q (ReplayFast.packedGroup 6 0x3cc24940c78312045413480d1018d045613682750292013c17e4111813e08d4181830501a2061c11181b704b9043e10b8239091e079409b80af02a2046a058c2170472012c00081d7045a123c0f98063015e0792051c0a30826044420740a3822604542294019803208b4247806302ae05fa031c217007208e4031814f02a2007c0f9811b014608540ed81e48097012c116401982ae00640d1822d009602c4164819b059502c605882510591039e01280b1888a02cc231406383ea04da025c063039e01a200cc0a1032a065c0cc8139042608b424780af026603dc00c82d305f60bac005812901de10aa00cc0af01a208d400c804a815f03e408d811f03f604da025c15f044a027c11a804b015e0c340ac8279036e095a057c1cd026e025607c811a8097034411a82f101da01ca00cc019027605840258147003602ac04a801d01da0b4204ac0ed05c5022e0bf848e810b05e4247405f82a60764042805f057502260a0819f02b5017e05082c9013e034411a8025046e0254135818b018e022c06d80af0162039c221805f088102160a981d901120214041809f01a201ac04a80b1081a00c40108430810b054c0ec8089036a0c3c05c82e50436021414f82f0810b08d417d80d1061e0a74137810f001603cc042811703be04ac18841b582a6076404480d1046a06d417f80e305d6002c11b826b0316009406182f8836b087c068823504820a840b8822a8317027c20580b1018d02160ee8211032e0212044c2d905a60224168818b05b6038e0f080e28317027c10f80d1046a030c16b813d03720972044c0d1046a094c136829d04ee03cc05c82cf092606f402d820d015a006c0a54085813e034411a818b05e60224005840b046e02c4042418b843e07740da81bb00d200040fb800b04a609740f8826d03160be40fcc0f3037907de175825d027a0bba0f8c40b016610520ecc04d0595069e079820f02ab09dc0a3415381a208d412082a102e6087c1154127804a0b22086c2a10455038e07c811e819b00cc21f40c581060252061c19d0329022604482da809b013401b40c18372020c08681d88143050c0cb409b88b210cc0198414812f0a6411781ee812b08d412280c8811b0a6414481bc80d708d4068806a81130094184408584d6031a040c145032d01ce00c814680bf01cc02f406b81060312004c17502820022027c1b7037d012e09d8161029100fe14682828077077c11c4027853208bc0f8401984ee0a72009c14302a9004605080cc801f09cc14281bd041a051a006c21b0471002600f8154800b07e40f640018002006400882910009001e0a08152800300141528005011200640138007083a01c400083c101b6024402c8009048e097c04280d1013e099a003c071000e00fc01d80810545001e0388081012201ac123824d04b209241278007001e0a440278001050200bc071804b001a0264093801280d700240358001077e10b403c809703fa08e2040c09101ca0304123800900020a42035c00300120004212404f8166111a013c027000a02bc232402b833e08f2013c019000a01c400c8027000900a60f081dc804f024402c80b3089e030c042826104960024000841080330a1c002401383f20a5a002c08908c211cc1f28429053600ac02784670026001401d801100020f0c04a8247049a095412c804b011a020404c8027005209fc0fc801904f611fc0d3818c800b022423083e508520a6c0158011009e119c01d8001000a01ac1238249049a003c1278259001a012c08781a5024e04cc23f406b802600440008094802700ec015800101c6004c035848103ee025a027c08908e610a4027829a812b0024035809b03ee1202027c0e501160254238402b805600bc027846683ff04d40ff823885370a6c23b4095812a01e4240404f81ca013a153c1e304710226044847501661132140c001005e004a062c245018902261408089054b02cc2254281850211ca060c05904be021406080e081130a040448290854708ec23742978166115a148c0b308210a1e05983d485030224214423f800e08fa004c0050011076611881d8831b08cc0c64061800e0182062c2350189032611a80c8818f08d4063426d854a0a1a007c2a7001d09ae136826a84cb09b41324277850209da137c28104dd0a3e14b828e85130a5c144404985720122146c2b9051909661488258846f0adc11b429d856a08da14cc2b3046d083e14e820e80930a641074013802600140244155843205520a9c21902a502ae10d80aa815b086c056422d842e08b2024c04900110a7e0f08238853702bc058844884ab0a9c12a4251804a0aea007c251001d08fe11f806084af0abc14d820e8007001403680030011012612b8048852b0a941514273855e09ca133c0c7048b0914133425f854e097a12bc25704970a7c125424f8552093a12ec20f046e123414c425b892206fa129c2b1046d090e153825a847f0974007823f04a508be121829482ef08640bb822e855b086411c421d843a08aa155c22b04820a82122c24504ff0aac11b41a984fe06a20acc22101f605620d5c1ab04ff09fc120c241055a08da13ac2a504e909ee15c827a892b04ec0a344938382124611b8287054a0ac2247c217045d123615c82aa850b0abc142418f846604340c740dd846a027c06e80cf01890eae095812f0755) (ReplayFast.packedGroup 6 0xa5414280168197051406540d9826a0852025c0bd01b2052402540d9817a0364031812081b3036402541218246012a06cc17306790196113806502ad012e090821f04560a8406c82850095005600a839281cb03441b540d9828e039405e8231043e007c06c82aa829305c419b413f81a603441b640d981b20c5a09ac213029104661138118824f03c40778378824705ac19c4121817a0d0208ec23504620cc208cc0bd029d001605e80048223089c069814e80ff026403f410f817a0e92049c09300ff01a403f410d817a0cfa084c0bd0641030611380c081ef0e040b48384800b00141d181650735011e18d804706b1010606c8040818302f4093405f804a04fc02f40138306004a02fc05f0181038e0d0803c81bf03cc06d8205040e04740de40db821e0432067c0cf011903360ce82110321032e0d0815a8163041423d400d83c20032048c10508d900660778018806300c41f6815d091500c6066816307d500b60168031005e10f2016c003005a108a047c233011901e6079811303f101de0db804480eb03ac046407186d205bc1b3406f833e00f200ec351063e0074195406d86f205bc1be406b86b60d0c023831c80cf037c065404380860532032c0bd02a5003e079816f001d01860db811101ee07e202cc1b70922011202bc0f70379010e0b581508083034c0688364807b038411e401784a608240de401582de0aaa002c16902de0e5a001c00507f6000c00b83ee800b000c02083ee80070fdc06d805907fe000c00283f5011e0f1c037801500ca02c200bc0430315001600b80050805005e030840880070fe4204806700060fd40e5803c80070f1c038806b0006019c20481c705c1000e002840307f201ac20483c700f201dc1f983f50006091c121805707ed000e1e38017000501ae032806780b20ffa032c1c301fd01660028403020e0f1a01ec06b00cd00160028409007a10141e38109012100f60fa8137026a0fe40d681b1080e0fc4036803d00ca0fd402c81c301c607b2032c1c900ca01d40b04059802a01641fb400588120ef400281c7078e0ffc082811907f90016204800503ea0ef414f813481c7038c0bd81d281b7100420481210123036c1ff4017802e0f1a036c123080101ae03b8408802b00541e34061878e018408383fe80c3072407f405980b201ac03783c680af015c048806d00c1062e11d8406831308c411982350715058e083810307d1000600880008147028c0b140df81be000208bc00101c1032e06580008033045c00c81c080f701a403d418780ba0caa007c00f021905d605f8322806700cc018802d083d00ce20c803308b5058e1ff843b005e10da08cc239023207fa0b0c3f907e6021c1fb415d820a121a0acc1450342057208fc1e1023d055e05f8320826705cc099414f829e0d12093c127074205b41d3412782e2049a0aac34502a702ec19240ed825203b40b68484829f053c0b2833882a305c41a7414f82d60e5a0a6c35102c60d520a5c45307a2041c22840e5817203920a4c19d0325012609f804880bf017c0c74147817a0cda01cc1a30479007e00f803882230584088414183ca08e209ec0df0195049e0b9839a81cf049c07340e9827a05b4074413d828205c409e4141876205ac1d9413d82c60eda09cc21f0555014e0298036826705ac1a94127816a02e41a24125816a0cf208ec1550515046e0b680f1028d043e079800e81ab035402e810e8227044c145411583a208b2089c277029904460798494821f08c40dc825a81f3052c07bc277051502360db808c81d30d440b4834e81cf0cac072c0bd064d033609280cc81bb073c11640cd820e033206dc1c701fd0336241810b0915031e1ed83df02060f72062c10307ad020e04180dc8163016411f40af88d2041c23540a3814611740188420814700cc016841a8137026c1e783c7005e0f3204dc09b079600c41ec409b806600b41e44089836e06f2035c08f047d018e0ba808880bf0a3c13e404b81e206e40de404581de06f200cc26f0515000616080010032013415d804b009a0114012848f03e2002c0bd8021013606c404a82c4808b030c16440198002013402f82df008a0064068804d05be027c0128051018a0c52028c1e1055a038a022c2f500160114041831501860c2c01281f103d601a2022c417004a0066061830a8003017c166804b00320004058806b091e0204116815f015e04cc07b804505f60c1c178813d01da051c031827104f6063408980a3016611ea022c0d100d6012c00c800100a202c4247822d015e03dc099815f010208d406380cd05de04f402240cd825203b423d80b308a5031e1758129035101ae00c82c6808b06ac14e804504ee00d400d814880a3000400c804b00a202840bb80c705a90146000823500d60b64068848f045a01440af80cd026e080407440cd835204bc09482dd05a2078c07c811c80d70064025806b00a20084093809a818f0c0c0d180e680d7012c04082f7045a02bc176800b01da03dc031c40f0166109a000c199032a0064031806b0592012c00081890162014401082bb013707c404d80b3019a10ba058c177058d01ae04f8199047a036c03540638032123c0af822d0332012c10b809f046a00dc01c8239003602c40f9810f03c208f406d80e503d6018c08880ff03aa057403d813900b6031c17c82ef01a2)) (q (ReplayFast.packedGroup 6 0x73c15f833f001e0cdc0788003091e04940af8017002a0294008400f80ce00240058013039e0cfc007833901f6040422a80b300d211f200bc0f10111003e0bb8008801b006400440058012000e001800d001e006c002400f891e05e407e400d891e00340bd80f4801b123c001817b01290016034802e8007000c247817b0362000401b80228007123c00181b10069000e0d280050002123c0d88179002e003c00581cf057e000c18d800d0631003e005848f035a06c4007817b039e03d402881ec803700c40e7800a803304540054013845a0022005c00b057900460b6807280170004005400d8442004a005c0b7057d002600882cc800f0afc000c007057a02ec00082c2800b0014116835d02ea02e4006400580220064002822d063d0016116800900020044002834d065602740c3800b0432035414f836080170044004832b01ae006400e80a704c60994144804f06be035c09e81eb023a08da002c011000a08b4004800b01260d8a005c005000e0044116818700150016008801b016e08b4002832a803708b41924019809a08b4004c00901cd005e0e381008027017400940158412082c02b811a801704ac005401180ce01940338227000e039a006c0070651002e00580188013001c0aa80bf0212001e00380dd000b00141664007801204540f6800d000d0026004821b054e001a004c00103a601fa003c0110012086c00380388013001c002800101460052003c0070002014c0038017010a002400280010186023c019401783ce006c00b80050116008200dc21b0076005c0038005000200a42478025006d005e00f80078022001a009c0fb007d001e0098081000e00140f38115000200f2003c0130056005c0028001000e123c0af802701fe056407f801b0002010401680b080830824031402d81ea005c098800100820154048804700b201cc1a340278002004c07180c70002005c0988041020e025c0134007800e00b2015c013000a000404081770059005e009802b0002038200ac015002d00f60c48041002d00ce180831305ce0ba402482f4804303d4074817d02620312009c021043600e4009804b006603a4002801b008500ce0508032802700cc0008013091e00f4050817e807b067401e40138066008400280150096004c022404b818600ca022c0e9008900ce010821b006600e608a81408067001402f4021807200cc0104039806600e400281e7009604d40458028809700cc02580ad01160182025c033000201a40568061091e040407a806d005d00ce0508039000200cc08a804b015201ea025c0010066123c0bd8069022a04c408080ad00b6041c01780eb009607bc013c05500d6009c18e404b85260a140e04033809600e405481e70065012e002808f00020104056805b009500e601c806f00e2123c061817e80e301bc0f380050053074c014406f814200e60558039004101b60d6803c80c708cc11a820b06f603441c1403980c6123c0bd81170071018e0008005005b023c016406180b600040208005011e012e12d81b70625012607980ce808b0ccc04f834d06be0d541a88223036e04ec0d34043869a0d7c03c8350805b0d341af804100b100a60c080f5008602642444027805a117a012c1af0079005e11b829904d60a24041804500ee06e41dd4015846a08c41c7400f83ea06ca003c18501950016002800103ce012a002c011000a000400380c3003e005410d809b001d001e000804b000a07ac02080070452030c00b80cd00c602f419d810d04fe009419c81b70091009604f832c802f00040028007002b01bc08c400780020014020821b000e02bc007c0cd0271001e0028001009607ac00a80010096089c11a80cd0052074c07a812707890016002800100a50016000804b03d600040088007000a003c00a8001018100560208138801f0104025823504060334040800f0456005c075811e801f03dc0b2816f070d001600080110082001c0028061001e04e411480bd00e201b400a8027013e0092013c10f02420232012c23704d6094c136816f07320e741cf8025009e04b40648087004d005600a839080db0dc4036837500fa0db2007c233046a080c1c1837b001e0e22030c0cb02be04e411a8203017a0db406d836a800b010410f8061046a090415080050455018605e837506da0dbc1b5806106e5001e00f8001009607ac000801101420334020822704820a84086821d00ea001a066c233046a02f41b840c7846608d419740af819a050c06c4029819a00a204dc04b027e0a7c04d80df00de0442048c0c7015e042c04840d181e603e40fc40c581da0264242400782be001c081408381060dfa058c337066a01e419f40a381a2034c1bb4083872a020c1d6403f836e071401f81be8137034c072409981de03c41d4407b813201ea02fc361063e0d541ab833300be0d32047c233046a0e3203ec0f3011d00ce0e9806900f900be06280b08007028c04d81050066000c089802f0869044e21c81050875024e0f48092820f041c1ad812b06910316059814b024603141e94107825204bc1a541038266044a076c3ab075e0ed407683b8816302c41f383e102060f8a058c0b10216041c23c40b1816211f2091c10b020a1152089c35d02ce0d52039c299051203c40de820d00e50226089808880f306dc03c4121872603cc1cd40178542) (ReplayFast.packedGroup 1 0x405a8006800300340028003001204bc0008005001a04da004c0670685000e033833c8003000415f80b50012019c000800b0026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9776 : (runProg 5 (evenMask 217) (s9776,get4 s9776 0) p9776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h12 h28 h46 h52 h54 h64 h69 h76 h86 h91 h94 h100 h110 h114 h119 h123 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u75 := (R (R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79) u91 91)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u22 := (R (R (R u69 (R Z3984 u12 12) 69) u76 76) u86 86)
  have u27 := (R (R (R u69 (R Z3992 u12 12) 69) u76 76) u91 91)
  have u36 := (R (R (R u69 (R Z4004 u12 12) 69) u76 76) u100 100)
  have u50 := (R (R (R u69 (R Z4028 u12 12) 69) u76 76) u114 114)
  have u68 := (R (R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76) u100 100)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s9776 := ⟨⟨⟨⟨⟨(R u1 Z36 1),Z2923,(R (R Z6895 u70 70) u101 101),(R u1 Z36 1)⟩,⟨(R u22 Z1025 22),Z3763,(R (R Z7621 u52 52) u101 101),(R u22 Z1025 22)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R u69 Z4584 69),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5542,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),(R u57 Z3032 57),(R Z6939 u70 70),(R (R (R Z488 u66 66) u73 73) u76 76)⟩,⟨(R u121 Z1268 121),Z3859,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1990 7),(R (R Z4755 u12 12) u76 76),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2439 127),Z5615,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z722 7),Z3331,(R (R Z7174 u75 75) u77 77),(R u7 Z722 7)⟩,⟨Z1447,(R (R u69 (R Z3996 u12 12) 69) u76 76),Z1447,Z1447⟩,⟨(R u121 Z2112 121),(R (R Z4834 u12 12) u76 76),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R Z6271 u77 77) u101 101),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z940,Z3521,(R (R Z7326 u77 77) u101 101),Z940⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R u69 Z4172 69),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨Z2243,(R (R Z4899 u12 12) u76 76),Z2243,Z2243⟩,⟨(R u126 Z2806 126),(R Z6810 u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R u57 Z2942 57),(R (R Z6899 u52 52) u70 70),(R Z162 u12 12)⟩,⟨(R u22 Z1079 22),Z3780,(R Z7813 u52 52),(R u22 Z1079 22)⟩,⟨(R u36 Z1827 36),(R u69 Z4636 69),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2310,Z5559,Z2310,Z2310⟩⟩,⟨⟨(R Z623 u5 5),(R u28 Z3081 28),(R (R Z6965 u70 70) u101 101),(R Z623 u5 5)⟩,⟨Z1322,Z3868,Z1322,Z1322⟩,⟨(R u36 Z2041 36),(R (R Z4792 u12 12) u76 76),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5715,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R Z779 u12 12),Z3352,(R (R Z7221 u75 75) u101 101),(R Z779 u12 12)⟩,⟨Z1472,(R (R u69 (R Z4020 u12 12) 69) u76 76),Z1472,Z1472⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z4852 u12 12) u76 76),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u119 Z2646 119),(R (R (R Z6715 u68 68) u70 70) u77 77),(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R (R (R (R Z969 u67 67) u81 81) u87 87) u91 91),Z3593,Z7461,(R (R (R (R Z969 u67 67) u81 81) u87 87) u91 91)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R u69 Z4464 69),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2248,Z4984,Z2248,Z2248⟩,⟨(R u127 (R u119 Z2856 119) 127),(R (R Z6861 u52 52) u68 68),(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R u121 Z2961 121),(R (R (R Z6911 u70 70) u75 75) u101 101),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z3823,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,(R u69 Z4664 69),Z1925,Z1925⟩,⟨(R (R (R Z2342 u101 101) u110 110) u125 125),Z5598,(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R (R Z2342 u101 101) u110 110) u125 125)⟩⟩,⟨⟨Z657,(R u62 (R u57 Z3129 57) 62),(R (R Z7041 u75 75) u85 85),Z657⟩,⟨(R u28 (R u27 Z1347 27) 28),Z3876,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z4822 u12 12) u76 76),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2498,Z5754,Z2498,Z2498⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z3382,(R Z7265 u75 75),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u62 (R u22 Z1509 22) 62),(R u69 Z4080 69),(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨Z2177,(R (R Z4866 u12 12) u76 76),Z2177,Z2177⟩,⟨Z2710,(R (R Z6756 u68 68) u75 75),Z2710,Z2710⟩⟩,⟨⟨(R u28 Z978 28),Z3707,(R Z7495 u101 101),(R u28 Z978 28)⟩,⟨(R u50 (R u36 Z1726 36) 50),(R u69 Z4528 69),(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨(R u36 Z2256 36),Z5513,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6886 u70 70),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z405 1),(R u126 (R u121 Z2997 121) 126),(R (R Z6924 u70 70) u77 77),(R u1 Z405 1)⟩,⟨(R (R (R Z1232 u72 72) u86 86) u87 87),Z3833,(R (R (R Z1232 u72 72) u86 86) u87 87),(R (R (R Z1232 u72 72) u86 86) u87 87)⟩,⟨Z1962,(R (R Z4742 u12 12) u76 76),Z1962,Z1962⟩,⟨Z2401,Z5609,Z2401,Z2401⟩⟩,⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7074,(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z3881,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2083,(R (R Z4829 u12 12) u76 76),Z2083,Z2083⟩,⟨(R u57 (R u50 Z2512 50) 57),Z5850,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩⟩,⟨⟨(R u1 Z823 1),Z3472,(R Z7294 u77 77),(R u1 Z823 1)⟩,⟨(R u62 (R u22 Z1520 22) 62),(R u69 Z4096 69),(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,⟨Z2210,(R (R Z4884 u12 12) u76 76),Z2210,Z2210⟩,⟨(R Z2744 u54 54),(R (R Z6764 u68 68) u77 77),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z1009,Z3718,Z7605,Z1009⟩,⟨(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),(R u69 Z4560 69),(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114)⟩,⟨Z2274,Z5532,Z2274,Z2274⟩,⟨(R u119 Z2914 119),(R Z6890 u70 70),(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u57 Z2938 57),(R Z6896 u70 70),(R u1 Z38 1)⟩,⟨(R u22 Z1032 22),Z3775,(R Z7801 u52 52),(R u22 Z1032 22)⟩,⟨(R u36 Z1819 36),(R u69 Z4592 69),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5543,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R u57 (R u27 Z3033 27) 57),(R Z6941 u70 70),(R (R Z492 u66 66) u76 76)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u91 91),Z3860,(R (R (R Z1282 u73 73) u81 81) u91 91),(R (R (R Z1282 u73 73) u81 81) u91 91)⟩,⟨(R u7 Z1992 7),(R (R Z4761 u12 12) u76 76),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5618,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩⟩,⟨⟨(R u7 Z723 7),Z3335,(R (R Z7175 u75 75) u77 77),(R u7 Z723 7)⟩,⟨Z1461,(R (R u69 (R Z4000 u12 12) 69) u76 76),Z1461,Z1461⟩,⟨(R u121 Z2115 121),(R (R Z4835 u12 12) u76 76),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2613,(R Z6427 u101 101),Z2613,Z2613⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u87 87) u91 91),Z3568,(R Z7329 u77 77),(R (R (R (R Z964 u67 67) u81 81) u87 87) u91 91)⟩,⟨Z1606,(R u69 Z4272 69),Z1606,Z1606⟩,⟨(R u36 Z2244 36),(R (R Z4901 u12 12) u76 76),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u126 Z2812 126),(R Z6811 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩⟩,⟨⟨⟨(R u22 Z267 22),(R u57 Z2943 57),(R (R (R Z6901 u70 70) u75 75) u77 77),(R u22 Z267 22)⟩,⟨(R u22 Z1082 22),Z3782,(R Z7825 u52 52),(R u22 Z1082 22)⟩,⟨(R u36 Z1831 36),(R u69 Z4644 69),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2313,Z5562,Z2313,Z2313⟩⟩,⟨⟨Z652,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7011 u70 70),Z652⟩,⟨(R (R Z1337 u92 92) u94 94),Z3873,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u36 Z2042 36),(R (R Z4797 u12 12) u76 76),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5736,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R Z780 u12 12),Z3353,(R (R (R Z7232 u75 75) u85 85) u101 101),(R Z780 u12 12)⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R u69 (R Z4024 u12 12) 69) u76 76),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z4856 u12 12) u76 76),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2649,(R (R Z6716 u68 68) u70 70),Z2649,Z2649⟩⟩,⟨⟨Z970,Z3596,Z7463,Z970⟩,⟨Z1712,(R u69 Z4516 69),Z1712,Z1712⟩,⟨(R u36 Z2250 36),Z5510,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 (R u119 Z2862 119) 127),(R (R Z6867 u52 52) u68 68),(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R u121 Z2963 121),(R (R Z6912 u70 70) u75 75),(R u7 Z339 7)⟩,⟨Z1226,Z3827,Z1226,Z1226⟩,⟨Z1928,(R u69 Z4704 69),Z1928,Z1928⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),Z5601,(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩⟩,⟨⟨Z663,(R u62 (R u57 Z3130 57) 62),(R Z7055 u77 77),Z663⟩,⟨(R u28 (R u27 Z1349 27) 28),Z3877,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z4824 u12 12) u76 76),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5772,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z3388,(R Z7267 u75 75),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u62 (R u22 Z1515 22) 62),(R u69 Z4084 69),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨(R Z2183 u110 110),(R (R Z4869 u12 12) u76 76),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z2713 u100 100) u114 114),(R (R Z6757 u68 68) u75 75),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨Z997,Z3708,(R (R Z7572 u85 85) u101 101),Z997⟩,⟨(R u50 Z1729 50),(R u69 Z4540 69),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u36 Z2259 36),Z5514,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u119 Z2905 119),(R Z6887 u70 70),(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩⟩,⟨⟨⟨Z440,(R u126 (R u121 Z2998 121) 126),(R (R Z6925 u70 70) u77 77),Z440⟩,⟨(R (R Z1233 u72 72) u87 87),Z3835,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R (R (R Z1972 u70 70) u101 101) u110 110),(R (R Z4746 u12 12) u76 76),(R (R (R Z1972 u70 70) u101 101) u110 110),(R (R (R Z1972 u70 70) u101 101) u110 110)⟩,⟨Z2402,Z5610,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z707 7),(R u127 (R u119 Z3257 119) 127),Z7075,(R u7 Z707 7)⟩,⟨(R u28 (R u27 Z1399 27) 28),(R (R u69 (R Z3976 u12 12) 69) u76 76),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R u57 Z2086 57),(R (R Z4830 u12 12) u76 76),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2544 121),Z5864,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z864,Z3498,(R Z7299 u77 77),Z864⟩,⟨Z1553,(R u69 Z4108 69),Z1553,Z1553⟩,⟨(R (R Z2238 u75 75) u123 123),(R (R Z4886 u12 12) u76 76),(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨(R u119 Z2746 119),(R Z6785 u68 68),(R u119 Z2746 119),(R u119 Z2746 119)⟩⟩,⟨⟨(R (R Z1017 u68 68) u92 92),Z3733,Z7607,(R (R Z1017 u68 68) u92 92)⟩,⟨(R u36 Z1773 36),(R u69 Z4564 69),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2280,Z5534,Z2280,Z2280⟩,⟨Z2916,(R Z6892 u70 70),Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2939 57),(R Z6897 u70 70),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u5 5),Z3776,Z7808,(R Z1049 u5 5)⟩,⟨(R u36 Z1822 36),(R u69 Z4604 69),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5544,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩⟩,⟨⟨Z609,(R u57 (R u27 Z3034 27) 57),(R (R Z6953 u70 70) u101 101),Z609⟩,⟨(R u28 Z1300 28),Z3861,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2030,(R (R Z4766 u12 12) u76 76),Z2030,Z2030⟩,⟨Z2454,Z5633,Z2454,Z2454⟩⟩,⟨⟨Z758,Z3341,(R (R Z7185 u75 75) u77 77),Z758⟩,⟨Z1469,(R (R u69 (R Z4008 u12 12) 69) u76 76),Z1469,Z1469⟩,⟨(R u121 Z2121 121),(R (R Z4836 u12 12) u76 76),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6623 u52 52),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),Z3570,(R (R Z7364 u77 77) u101 101),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨Z1640,(R u69 Z4288 69),Z1640,Z1640⟩,⟨Z2245,Z4966,Z2245,Z2245⟩,⟨(R (R Z2821 u86 86) u114 114),(R (R Z6812 u68 68) u101 101),(R (R Z2821 u86 86) u114 114),(R (R Z2821 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R u57 Z2945 57),(R (R (R Z6905 u70 70) u75 75) u85 85),(R Z269 u5 5)⟩,⟨(R u22 Z1084 22),Z3784,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1879,(R u69 Z4656 69),Z1879,Z1879⟩,⟨(R Z2316 u46 46),Z5564,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨Z653,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z7025 u52 52) u70 70) u101 101),Z653⟩,⟨(R (R Z1340 u92 92) u94 94),Z3874,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2044,(R (R Z4813 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2485,Z5748,Z2485,Z2485⟩⟩,⟨⟨Z800,Z3355,(R (R Z7242 u75 75) u101 101),Z800⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R u69 (R Z4044 u12 12) 69) u76 76),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z4857 u12 12) u76 76),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2697,(R (R Z6732 u68 68) u77 77),Z2697,Z2697⟩⟩,⟨⟨Z973,Z3620,Z7469,Z973⟩,⟨(R u36 Z1723 36),(R u69 Z4520 69),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2253 36),Z5511,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u119 (R (R Z2874 u87 87) u103 103) 119),(R (R Z6876 u52 52) u68 68),(R u119 (R (R Z2874 u87 87) u103 103) 119),(R u119 (R (R Z2874 u87 87) u103 103) 119)⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z6919 u70 70) u77 77),(R u7 Z340 7)⟩,⟨(R (R (R Z1229 u72 72) u86 86) u87 87),Z3829,(R (R (R Z1229 u72 72) u86 86) u87 87),(R (R (R Z1229 u72 72) u86 86) u87 87)⟩,⟨Z1931,(R u69 Z4716 69),Z1931,Z1931⟩,⟨(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),Z5606,(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125)⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),(R u62 (R u57 Z3131 57) 62),(R Z7060 u77 77),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z3878,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z4827 u12 12) u76 76),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2507,Z5786,Z2507,Z2507⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z3441,(R Z7273 u75 75),(R (R Z810 u72 72) u76 76)⟩,⟨(R u62 (R u22 Z1518 22) 62),(R u69 Z4088 69),(R u62 (R u22 Z1518 22) 62),(R u62 (R u22 Z1518 22) 62)⟩,⟨(R Z2185 u110 110),(R (R Z4874 u12 12) u76 76),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z2715 u100 100) u114 114),(R (R (R Z6758 u68 68) u75 75) u101 101),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨Z1000,Z3710,(R Z7582 u101 101),Z1000⟩,⟨(R (R (R Z1759 u97 97) u100 100) u114 114),(R u69 Z4548 69),(R (R (R Z1759 u97 97) u100 100) u114 114),(R (R (R Z1759 u97 97) u100 100) u114 114)⟩,⟨Z2269,Z5516,Z2269,Z2269⟩,⟨(R u119 Z2910 119),(R Z6888 u70 70),(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩⟩,⟨⟨⟨Z459,(R u57 Z3020 57),(R (R (R Z6926 u70 70) u77 77) u101 101),Z459⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3840,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z1973 u70 70) u101 101),(R (R Z4748 u12 12) u76 76),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u127 Z2430 127),Z5612,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z714 7),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7077,(R u7 Z714 7)⟩,⟨(R u28 (R u27 Z1401 27) 28),(R (R u69 (R Z3980 u12 12) 69) u76 76),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R u57 Z2089 57),(R (R Z4831 u12 12) u76 76),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R Z6030 u70 70),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u50 (R u22 Z882 22) 50),Z3505,(R Z7300 u77 77),(R u50 (R u22 Z882 22) 50)⟩,⟨(R u27 Z1554 27),(R u69 Z4112 69),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2241 u75 75) u123 123),(R (R Z4887 u12 12) u76 76),(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨(R (R (R Z2770 u85 85) u101 101) u125 125),(R Z6786 u68 68),(R (R (R Z2770 u85 85) u101 101) u125 125),(R (R (R Z2770 u85 85) u101 101) u125 125)⟩⟩,⟨⟨(R (R Z1020 u68 68) u92 92),Z3738,Z7613,(R (R Z1020 u68 68) u92 92)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u69 Z4572 69),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R Z2289 u100 100),Z5535,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z2917,(R Z6893 u70 70),Z2917,Z2917⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2940 57),(R Z6898 u70 70),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u22 Z1077 22),Z3778,(R Z7810 u52 52),(R u22 Z1077 22)⟩,⟨(R u36 Z1825 36),(R u69 Z4624 69),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2306,Z5552,Z2306,Z2306⟩⟩,⟨⟨(R Z620 u5 5),Z3071,(R Z6963 u70 70),(R Z620 u5 5)⟩,⟨(R Z1313 u58 58),Z3866,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2032,(R (R Z4786 u12 12) u76 76),Z2032,Z2032⟩,⟨Z2463,Z5636,Z2463,Z2463⟩⟩,⟨⟨Z774,Z3351,(R (R Z7196 u75 75) u101 101),Z774⟩,⟨Z1470,(R (R u69 (R Z4016 u12 12) 69) u76 76),Z1470,Z1470⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z4849 u12 12) u76 76),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u119 Z2645 119),(R (R Z6713 u68 68) u70 70),(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z3589,(R Z7417 u101 101),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R u69 Z4416 69),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u36 Z2247 36),Z4981,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 (R u119 Z2853 119) 127),(R Z6813 u68 68),(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R u57 Z2948 57) u58 58),(R (R Z6909 u70 70) u75 75),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u7 Z1135 7),Z3806,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,(R u69 Z4660 69),Z1924,Z1924⟩,⟨(R Z2320 u46 46),Z5582,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z654,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R Z7037 u75 75) u77 77),Z654⟩,⟨(R u28 (R u27 Z1346 27) 28),Z3875,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u36 Z2047 36),(R (R Z4818 u12 12) u76 76),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2487,Z5750,Z2487,Z2487⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z3373,(R (R Z7259 u75 75) u101 101),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u62 Z1504 62),(R u69 Z4060 69),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2166,(R (R Z4859 u12 12) u76 76),Z2166,Z2166⟩,⟨Z2701,(R Z6733 u68 68),Z2701,Z2701⟩⟩,⟨⟨Z976,Z3677,(R Z7476 u101 101),Z976⟩,⟨(R u50 (R u36 Z1724 36) 50),(R u69 Z4524 69),(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨Z2254,Z5512,Z2254,Z2254⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R Z6884 u70 70) u75 75),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),(R u126 (R u121 Z2992 121) 126),(R (R (R Z6920 u70 70) u77 77) u85 85),(R u7 Z341 7)⟩,⟨(R (R (R Z1231 u72 72) u86 86) u87 87),Z3830,(R (R (R Z1231 u72 72) u86 86) u87 87),(R (R (R Z1231 u72 72) u86 86) u87 87)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z4738 u12 12) u76 76),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),Z5608,(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125)⟩⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),(R Z7061 u77 77),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z3879,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z4828 u12 12) u76 76),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z5800,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩⟩,⟨⟨(R u1 Z817 1),Z3471,(R (R Z7278 u75 75) u101 101),(R u1 Z817 1)⟩,⟨(R u62 Z1519 62),(R u69 Z4092 69),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2189,(R (R Z4881 u12 12) u76 76),Z2189,Z2189⟩,⟨Z2719,(R (R Z6759 u68 68) u75 75),Z2719,Z2719⟩⟩,⟨⟨Z1003,Z3713,(R Z7599 u101 101),Z1003⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R u69 Z4556 69),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨Z2271,Z5519,Z2271,Z2271⟩,⟨(R u119 Z2911 119),(R (R Z6889 u70 70) u85 85),(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩⟩,⟨⟨⟨Z485,(R u57 (R u27 Z3022 27) 57),(R Z6938 u70 70),Z485⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3854,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u110 110),(R (R Z4749 u12 12) u76 76),(R (R (R Z1975 u70 70) u101 101) u110 110),(R (R (R Z1975 u70 70) u101 101) u110 110)⟩,⟨(R u127 Z2433 127),Z5614,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z720 7),Z3326,(R (R Z7173 u75 75) u77 77),(R u7 Z720 7)⟩,⟨(R u28 (R u27 Z1403 27) 28),(R (R u69 (R Z3988 u12 12) 69) u76 76),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u57 Z2095 57),(R (R Z4833 u12 12) u76 76),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R Z6078 u70 70) u101 101),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R (R (R Z913 u66 66) u81 81) u86 86) u114 114),Z3517,(R Z7302 u77 77),(R (R (R (R Z913 u66 66) u81 81) u86 86) u114 114)⟩,⟨(R u127 Z1583 127),(R u69 Z4116 69),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2242,(R (R Z4896 u12 12) u76 76),Z2242,Z2242⟩,⟨(R u126 Z2800 126),(R Z6788 u68 68),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z1021 u68 68) u92 92),Z3759,(R Z7618 u101 101),(R (R Z1021 u68 68) u92 92)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u69 Z4576 69),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5540,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z2920,(R Z6894 u70 70),Z2920,Z2920⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9776 ok9776)
