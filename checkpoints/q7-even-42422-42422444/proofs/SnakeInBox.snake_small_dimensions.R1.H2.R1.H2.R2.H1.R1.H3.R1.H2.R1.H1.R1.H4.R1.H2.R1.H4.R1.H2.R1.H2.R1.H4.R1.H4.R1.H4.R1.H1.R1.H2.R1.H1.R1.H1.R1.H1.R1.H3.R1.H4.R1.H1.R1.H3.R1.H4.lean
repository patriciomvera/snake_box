import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s32605 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035913683047514123) (lf 90117) (lf 90117)) (node (lf 99517413499013) (lf 8855247895680004816936) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 981896875664425036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257833) (lf 8191237156723686408214) (lf 15638257833) (lf 15638257833))) (node (node (lf 1269899) (lf 918834384642424843) (lf 1269899) (lf 1269899)) (node (lf 3288703019) (lf 7527091331768779194412) (lf 3288703019) (lf 3288703019)) (node (lf 8707854107422429315212) (lf 6124949611188743929864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 1044931881579446308) (lf 974931) (lf 974931))) (node (node (lf 936845489248239752) (lf 6711590923) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132503030833297) (lf 8043645206227906461748) (lf 132503030833297) (lf 132503030833297)) (node (lf 990910679573217476) (lf 7305793433487435923464) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3211553) (lf 1044957171152568368) (lf 3211553) (lf 3211553))) (node (node (lf 1946378253) (lf 7084369465202851627036) (lf 1946378253) (lf 1946378253)) (node (lf 11946770586) (lf 981884780365398070) (lf 11946770586) (lf 11946770586)) (node (lf 123160269373598) (lf 7453250294686092181516) (lf 123160269373598) (lf 123160269373598)) (lf 3318163))) (node (node (node (lf 1335431) (lf 1035920282600914984) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 864783494143279144) (lf 100616656707747) (lf 100616656707747)) (node (lf 1477229061658427460) (lf 8634058127770183745620) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1071986469458493610) (lf 7674611231267590848538) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112711552966797) (lf 1080963973643681803) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 8633941012189639344172) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 7010438362724686807048) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 7010555472807673069606) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 1053965467167572064) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 8265096207105371308084) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 7969930263337716285448) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178801) (lf 1044943978355015748) (lf 3178801) (lf 3178801))) (node (node (lf 4228128799) (lf 8855301932278463594524) (lf 4228128799) (lf 4228128799)) (node (lf 12819292319) (lf 8634112154473037873206) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095064) (lf 7969903243938975268876) (lf 123709958095064) (lf 123709958095064)) (lf 3506535))) (node (node (node (lf 4630618117) (lf 981879282806915083) (lf 4630618117) (lf 4630618117)) (node (lf 3288670245) (lf 8855392010868080934952) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 1035951066443415638) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 891809487940616224) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187979) (lf 1053947873035026443) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 94564711579692) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 891787497707929608) (lf 132505178595533) (lf 132505178595533)) (node (lf 210014103650366) (lf 8191237165519779430438) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1237015) (lf 6641584557038233780252) (lf 1237015) (lf 1237015)) (node (lf 99517749035156) (lf 1008905279289163828) (lf 99517749035156) (lf 99517749035156)) (node (lf 121510733439131) (lf 7010429357724455305228) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162439) (lf 7969930297422576746566) (lf 3162439) (lf 3162439))) (node (node (lf 10625756950164884652048) (lf 8486484144393913319452) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1581232) (lf 8855392024062220468288) (lf 1581232) (lf 1581232)) (node (lf 195719848296484) (lf 1071984264596013076) (lf 195719848296484) (lf 195719848296484)) (lf 3391859))) (node (node (node (lf 581639) (lf 98965375336500) (lf 581639) (lf 581639)) (node (lf 1044928033423917192) (lf 1080956277062664232) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510062301387) (lf 8634112174264247173210) (lf 121510062301387) (lf 121510062301387)) (node (lf 202317723713584) (lf 999907975236206624) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1140957193) (lf 1080976068271767563) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 8634112148975479734316) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 7969741112153366380552) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 1071984265803972646) (lf 3260687) (lf 3260687))) (node (node (lf 14496727176) (lf 8264916049926136627228) (lf 14496727176) (lf 14496727176)) (node (lf 1107986125593821334) (lf 8486367065097252634678) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305037) (lf 7453178237092054122508) (lf 15101305037) (lf 15101305037)) (node (lf 3490125) (lf 8781650092559614853200) (lf 3490125) (lf 3490125))) (node (node (lf 12013854883) (lf 7527046293573482151976) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 1035933474257403968) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 7969741119849947774998) (lf 128108608413863) (lf 128108608413863)) (lf 756690501989793803)))) (node (node (node (node (lf 286731) (lf 810740301231980584) (lf 286731) (lf 286731)) (node (lf 810740302977712260) (lf 819747496929968168) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 126457663250566) (lf 1008918473428697164) (lf 126457663250566) (lf 126457663250566)) (node (lf 61030076604459) (lf 7969885235038023893014) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217805837) (lf 100064618528822) (lf 42334217805837) (lf 42334217805837)) (node (lf 3020251149) (lf 8264961094718503436332) (lf 3020251149) (lf 3020251149)) (node (lf 5436465223) (lf 7674476113383164837896) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 7674728330355460833316) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 131950455947350) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607889) (lf 8633941016587685855284) (lf 132504104607889) (lf 132504104607889)) (node (lf 990910679573102740) (lf 8191237149027105013768) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3162407) (lf 7969876249829001691198) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 8043600157037493141532) (lf 86322065875085) (lf 86322065875085)) (node (lf 532509) (lf 1053942375477067830) (lf 532509) (lf 532509)) (node (lf 1843297) (lf 7305703363693911605260) (lf 1843297) (lf 1843297)) (lf 3473761))) (node (node (node (lf 1597579) (lf 1080956278606266408) (lf 1597579) (lf 1597579)) (node (lf 6715398561535624495238) (lf 918826688732299304) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 8634085149367948017748) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 1044942876024799258) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980976582794) (lf 105562176667712) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907620) (lf 8265060173910305767468) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 7674521149379438624776) (lf 14966972615) (lf 14966972615)) (node (lf 16577798361) (lf 8191147093527231856678) (lf 16577798361) (lf 16577798361))) (node (node (lf 12147925139) (lf 126452897726564) (lf 12147925139) (lf 12147925139)) (node (lf 12282388627) (lf 8855392017465150701620) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 8191327221019652587528) (lf 15101272277) (lf 15101272277)) (node (lf 3309873) (lf 8191291225207982391364) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 8043735265026314502172) (lf 6375596059) (lf 6375596059)) (node (lf 4362592305) (lf 918839882871832640) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 7231799298206673846292) (lf 1859683) (lf 1859683)) (lf 3457387))) (node (node (node (lf 11074084997) (lf 1035922479140667403) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 1035920280117755944) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634058124478159274122) (lf 128649974808662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090799) (lf 891817184522125344) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695889) (lf 1080969473014235200) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 8265123224305089069100) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579089) (lf 1071931485487104008) (lf 132505178579089) (lf 132505178579089)) (node (lf 3482023) (lf 8191246172719034187814) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546408279781031942) (lf 756690505076899868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309015) (lf 1035926877187637300) (lf 4228309015) (lf 4228309015)) (node (lf 122610245001371) (lf 7674512144379207122956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293511) (lf 8191327255104513048646) (lf 3293511) (lf 3293511))) (node (node (lf 10625756967207516209168) (lf 8486511165991677591580) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033746499) (lf 1035933474257289280) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 882787994900365334) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3252619))) (node (node (node (lf 1630343) (lf 1008905281906409524) (lf 1630343) (lf 1630343)) (node (lf 10994466657705893576714) (lf 6715425585324827770924) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886871749) (lf 1080987063388242016) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192074417) (lf 1071971067906097184) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731785) (lf 1008922873824018516) (lf 2214731785) (lf 2214731785)) (node (lf 91882494649641645491191824) (lf 7527091336166825705524) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 981901281160872082) (lf 7453250292487068925960) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227925) (lf 1044943976610185258) (lf 3227925) (lf 3227925))) (node (node (lf 120407194837147) (lf 8855211860285916020764) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362510377) (lf 8265060179407863906358) (lf 4362510377) (lf 4362510377)) (node (lf 14832738461) (lf 891789696731185164) (lf 14832738461) (lf 14832738461)) (lf 3473749)) (node (node (lf 8338730055520019054755) (lf 8486276985408123666472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 8855473088855513284672) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 7010555464011580047382) (lf 135805726941383) (lf 135805726941383)) (lf 810733704162213916)))) (node (node (node (node (lf 548899) (lf 954855489039663144) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 8486322021404397453352) (lf 30239724216359) (lf 30239724216359)) (node (lf 4765294601) (lf 981901273039814740) (lf 4765294601) (lf 4765294601)) (node (lf 1630361895557480490) (lf 8191291199919214952470) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95117487743109) (lf 100062269456391) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068262641749675245580) (lf 8855256905078282829868) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 7231790284410349322248) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 7969885242734605287460) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 1035947767908483083) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 8043699249423435006004) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48934106488855) (lf 7674737322161552801800) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 1044943977952362558) (lf 3309863) (lf 3309863))) (node (node (lf 86321998758028) (lf 7527136358968959959068) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564735) (lf 8486484158687564480566) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 7453340366678639755276) (lf 53332287299617) (lf 53332287299617)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 819749693805658119) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 8633995053186144632872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 1080980466318475348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 882795691481792544) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 1008911878707740736) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 954857684774584364) (lf 1433647) (lf 1433647)) (node (lf 6510223439) (lf 693629111553441800) (lf 6510223439) (lf 6510223439)) (node (lf 16510681304) (lf 7674701309857208188966) (lf 16510681304) (lf 16510681304))) (node (node (lf 12147990677) (lf 131950455947364) (lf 12147990677) (lf 12147990677)) (node (lf 3557187621) (lf 1035926877187522612) (lf 3557187621) (lf 3557187621)) (node (lf 1794139) (lf 1071984263790706696) (lf 1794139) (lf 1794139)) (node (lf 3227961) (lf 1044953873959813188) (lf 3227961) (lf 3227961))) (node (node (lf 10671579287) (lf 8634031075386093895708) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 8633995066380284166208) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 7305793440084505690132) (lf 15772475619) (lf 15772475619)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 1080958476085461003) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289447) (lf 981877084455125032) (lf 128104984289447) (lf 128104984289447)) (node (lf 42336231399437) (lf 1080992560946430038) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913796782) (lf 1071961172301299744) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1302663) (lf 981896874993221643) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 8855419034664868462636) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906966672) (lf 7305649318299359805448) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3260681) (lf 7969930279830390702118) (lf 3260681) (lf 3260681))) (node (node (lf 10134659209) (lf 8855193845887406506012) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841239) (lf 8855473082258443518004) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253801626) (lf 8781316788803793485836) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490121) (lf 8781650087062056714310) (lf 3490121) (lf 3490121))) (node (node (lf 2886000675) (lf 1053928081826021404) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 981890278594658368) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777123) (lf 7231862349700968775702) (lf 131407277777123) (lf 131407277777123)) (lf 3416479))) (node (node (node (lf 11342585993) (lf 1035926877187244043) (lf 11342585993) (lf 11342585993)) (node (lf 11745468587) (lf 810742496698466348) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 1053968763756265572) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057660081) (lf 7231871364596804927524) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436088337) (lf 1035944469373550603) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783081) (lf 8264961099116549947444) (lf 106114751783081) (lf 106114751783081)) (node (lf 1531272257522515988) (lf 7305703361494888349704) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277079) (lf 1044939578966261808) (lf 3277079) (lf 3277079))) (node (node (lf 14698143899) (lf 7822230220953321111580) (lf 14698143899) (lf 14698143899)) (node (lf 171528109326376) (lf 8855355989767643299894) (lf 171528109326376) (lf 171528109326376)) (node (lf 6510338139) (lf 7305649320498383061004) (lf 6510338139) (lf 6510338139)) (lf 3424599)) (node (node (lf 55528894308389) (lf 7527082322370501181480) (lf 55528894308389) (lf 55528894308389)) (node (lf 954875284410613892) (lf 8265096220299510841420) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394310) (lf 7231979443291280621590) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 918820090991050763)))) (node (node (node (node (lf 1204357) (lf 92365687947271) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 7822284270745919422504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352517) (lf 1053958868151484500) (lf 5973352517) (lf 5973352517)) (node (lf 131407411765419) (lf 8781623039076013375510) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552868493) (lf 1035927979182309430) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 8043645201829859950636) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 675614713043927048) (lf 7449862223) (lf 7449862223)) (node (lf 974935) (lf 8191291207615796346916) (lf 974935) (lf 974935))) (node (node (lf 14161207443) (lf 123152013983755) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 8633995059783214399540) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 8781541966586139164680) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260715) (lf 8781623061066245931070) (lf 3260715) (lf 3260715))) (node (node (lf 120956816359564) (lf 8265006121918684200988) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953575607) (lf 8486511180285328752694) (lf 12953575607) (lf 12953575607)) (node (lf 123710025212113) (lf 1044942875085275148) (lf 123710025212113) (lf 123710025212113)) (lf 3359079))) (node (node (node (lf 2483101701) (lf 954857688062918700) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 8265096200508301541416) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206375243971) (lf 1035947767908483158) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584211047) (lf 891803990382395424) (lf 7584211047) (lf 7584211047))) (node (node (lf 385055) (lf 105559827677195) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 8486457131592242069548) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 738665108095631368) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449862207) (lf 8781505954281794551846) (lf 7449862207) (lf 7449862207))) (node (node (lf 14295670933) (lf 1080990363466727526) (lf 14295670933) (lf 14295670933)) (node (lf 3557072917) (lf 981883681524891700) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224209946) (lf 6051198665889813790732) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244351) (lf 1071984267817238596) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 1035913683047989276) (lf 14966579351) (lf 14966579351)) (node (lf 12953567408) (lf 8265096213702441074752) (lf 12953567408) (lf 12953567408)) (node (lf 15772442787) (lf 7969930269934786052116) (lf 15772442787) (lf 15772442787)) (lf 3457393))) (node (node (node (lf 7231862348606289805445) (lf 954862086109429812) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 1008898682219397160) (lf 128104447385737) (lf 128104447385737)) (node (lf 1495239061920104460) (lf 8855446081551400173658) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1076488969238724782) (lf 999906875724562464) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695903) (lf 1035940073541779532) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 8855446056262632734764) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 7010510420318724866056) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 1044953871946547238) (lf 3260685) (lf 3260685))) (node (node (lf 10067542152) (lf 7527046286976412385308) (lf 10067542152) (lf 10067542152)) (node (lf 135802505322647) (lf 864791189785149494) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 1044917586317459468) (lf 14832853205) (lf 14832853205)) (node (lf 3375437) (lf 8191327260602071187536) (lf 3375437) (lf 3375437))) (node (node (lf 11476967587) (lf 8855491083462813499420) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1008911876358930496) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 7010510428015306260502) (lf 131407277777095) (lf 131407277777095)) (lf 3441023))) (node (node (node (lf 221195) (lf 1080962874132037643) (lf 221195) (lf 221195)) (node (lf 15771984035) (lf 8486313016404165951532) (lf 15771984035) (lf 15771984035)) (node (lf 8707854109071898132676) (lf 5534653800828964536328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919390896) (lf 7305676355290286866468) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940557) (lf 119852807929867) (lf 14026940557) (lf 14026940557)) (node (lf 97318390276241) (lf 8855256909476329340980) (lf 97318390276241) (lf 97318390276241)) (node (lf 121510599237829) (lf 7305766411889671651336) (lf 121510599237829) (lf 121510599237829)) (node (lf 3277083) (lf 7969885249331675054128) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 810733701544968220) (lf 18143888236565) (lf 18143888236565)) (node (lf 12013887643) (lf 954863183272247350) (lf 12013887643) (lf 12013887643)) (node (lf 6376087639) (lf 7674593209172499939340) (lf 6376087639) (lf 6376087639)) (lf 3391835)) (node (node (lf 99517413499043) (lf 8264952085320225423400) (lf 99517413499043) (lf 99517413499043)) (node (lf 116561924366468) (lf 981896874993303628) (lf 116561924366468) (lf 116561924366468)) (node (lf 9076870068535266164902) (lf 1044939577221431318) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 981870486713761803))))) (node (node (node (node (node (lf 155653) (lf 1053928081825431563) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 7084369471799921393704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 113263053914246) (lf 8486484170782192386124) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175145129) (lf 1044942875756363798) (lf 16175145129) (lf 16175145129))) (node (node (lf 1400971) (lf 954863185621057590) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 7822239236948668891180) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 7231754255613330292744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 7305766427282834440228) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 126452897726550) (lf 1204243) (lf 1204243)) (node (lf 106114751733905) (lf 8265006135112823734324) (lf 106114751733905) (lf 106114751733905)) (node (lf 990910679573217428) (lf 7453367386077380771848) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3244321) (lf 8781650074967428808752) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 7527091322972686172188) (lf 18143888187405) (lf 18143888187405)) (node (lf 104465551409306) (lf 1008906378532274230) (lf 104465551409306) (lf 104465551409306)) (node (lf 1008928926708908190) (lf 7674611223571009454092) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375457))) (node (node (node (lf 1597575) (lf 1053934680841994280) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 8486367057400671240232) (lf 127005338443943) (lf 127005338443943)) (node (lf 1477229060987322376) (lf 8855419056655101018196) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1062978719843958954) (lf 8191120065332397817882) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 6346382602072256233604) (lf 918839882200645643) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 8855301941074556616748) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 7231799291609604079624) (lf 13893198023) (lf 13893198023)) (node (lf 2023655) (lf 7231916401692590342182) (lf 2023655) (lf 2023655))) (node (node (lf 10182836931262867980292) (lf 1053965465221333003) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 954862083760619572) (lf 12148170899) (lf 12148170899)) (node (lf 5973401685) (lf 8191291192222633558024) (lf 5973401685) (lf 5973401685)) (node (lf 3211569) (lf 8781541999571487998020) (lf 3211569) (lf 3211569))) (node (node (lf 6375612447) (lf 8265060165114212745244) (lf 6375612447) (lf 6375612447)) (node (lf 864796144030826654) (lf 8855473083357955145782) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095056) (lf 8191264172823892541452) (lf 123709958095056) (lf 123709958095056)) (lf 3359083))) (node (node (node (lf 4630683653) (lf 1008900880973791243) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 981877083784003624) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 1053965465221333078) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110620845065368920025317422) (lf 972874282441244704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 1080969471201902599) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 1035922479141011500) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 909801896485847048) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227907) (lf 1044942876830105638) (lf 3227907) (lf 3227907))) (node (node (lf 10256632915856606773254) (lf 6715371533333206204444) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148048020) (lf 8486511179185817124916) (lf 12148048020) (lf 12148048020)) (node (lf 121510733373595) (lf 7231790286609372577804) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211591) (lf 8191291226307494019142) (lf 3211591) (lf 3211591))) (node (node (lf 10625756967207516225564) (lf 8634058096983858167836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1597507) (lf 981890277923536960) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7305604289999667413014) (lf 1892455) (lf 1892455)) (lf 3424627))) (node (node (node (lf 1122439) (lf 981883680853491723) (lf 1122439) (lf 1122439)) (node (lf 1044931881915957384) (lf 8634112146776456478760) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323595) (lf 8855491117547673960538) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657386792661942320) (lf 127556636950560) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214731789) (lf 116557292945492) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446953) (lf 8855473077860397006892) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 8191102041038283653128) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 7305703380186586021930) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 774704904525938716) (lf 1269787) (lf 1269787)) (node (lf 4362526773) (lf 8855301946572114755638) (lf 4362526773) (lf 4362526773)) (node (lf 15101304989) (lf 7674539165976971395084) (lf 15101304989) (lf 15101304989)) (node (lf 3375445) (lf 1044957173836922968) (lf 3375445) (lf 3375445))) (node (node (lf 15235080355) (lf 7822194198753371848744) (lf 15235080355) (lf 15235080355)) (node (lf 5704884293) (lf 1053947873035321408) (lf 5704884293) (lf 5704884293)) (node (lf 131407143526599) (lf 8191102048734865047574) (lf 131407143526599) (lf 131407143526599)) (lf 774704900767711243)))) (node (node (node (node (lf 548875) (lf 819747500218302504) (lf 548875) (lf 548875)) (node (lf 810742502000967812) (lf 8043600163634562908200) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035941177349128326) (lf 1035940071327170636) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098570) (lf 8191246163922941165590) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 80999653353768227677749252) (lf 981884780365135883) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703013) (lf 819749696892747820) (lf 3288703013) (lf 3288703013)) (node (lf 6376005711) (lf 8190984947447971807240) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 8191237164420267802660) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 131948912230411) (lf 1812127763) (lf 1812127763)) (node (lf 7084346957107568115856) (lf 8855301945472603127860) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 52232775721043) (lf 1044942874816839688) (lf 52232775721043) (lf 52232775721043)) (node (lf 3211559) (lf 7674737351848366751806) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230805) (lf 8264961085922410414108) (lf 121506572230805) (lf 121506572230805)) (node (lf 434221) (lf 1080963973643943990) (lf 434221) (lf 434221)) (node (lf 53332690018385) (lf 7453277316283856453644) (lf 53332690018385) (lf 53332690018385)) (lf 3490145))) (node (node (node (lf 1335443) (lf 1080956277062172683) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 8043699242826365239336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 58829979623499) (lf 8855446078252865290324) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726061) (lf 7674755346455666966554) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980775231620) (lf 105558888153099) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907596) (lf 918828888695078956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 8191029983444245594120) (lf 16040714439) (lf 16040714439)) (node (lf 16510681304) (lf 1044931881713664038) (lf 16510681304) (lf 16510681304))) (node (node (lf 14295408787) (lf 126450683117579) (lf 14295408787) (lf 14295408787)) (node (lf 1466531) (lf 981883680853770292) (lf 1466531) (lf 1466531)) (node (lf 15101272277) (lf 1044953869933281288) (lf 15101272277) (lf 15101272277)) (node (lf 3277107) (lf 1044949475913236548) (lf 3277107) (lf 3277107))) (node (node (lf 4228112407) (lf 8265096193911231774748) (lf 4228112407) (lf 4228112407)) (node (lf 4362592289) (lf 8043699256020504772672) (lf 4362592289) (lf 4362592289)) (node (lf 6913040483) (lf 999880487445200916) (lf 6913040483) (lf 6913040483)) (lf 3506539))) (node (node (node (lf 13221568645) (lf 1053936879865249836) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 1053934678895673384) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 131948912345174) (lf 1679437) (lf 1679437)) (node (lf 131407411994831) (lf 936853181466918944) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302667) (lf 954875280248963148) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 981879283478380588) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670284) (lf 6125057697579801018376) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3178761) (lf 1044943976341749798) (lf 3178761) (lf 3178761))) (node (node (lf 12282159251) (lf 8043537106642709839900) (lf 12282159251) (lf 12282159251)) (node (lf 3691307031) (lf 1053941275965554740) (lf 3691307031) (lf 3691307031)) (node (lf 120410684874907) (lf 7969660049559096819724) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342663) (lf 1044953874094030918) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 8634085118581622439964) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1053947873035206720) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238163494748198) (lf 891795194289324054) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3449251))) (node (node (node (lf 1122313) (lf 98965107015732) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 7084360466799689891884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849485) (lf 8634112177562782056544) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507191877809) (lf 999917870841004064) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473609) (lf 116557293060180) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491159056) (lf 7822239241346715402292) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 46734814781461) (lf 7674611221371986198536) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162391) (lf 7969930282029413957674) (lf 3162391) (lf 3162391))) (node (node (lf 10537361555) (lf 6715425576528734748700) (lf 10537361555) (lf 10537361555)) (node (lf 1405158271735988264) (lf 918834386253217846) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 8265136760400524181660) (lf 909804095509102604) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3490133)) (node (node (lf 1351717) (lf 8633850937998068514856) (lf 1351717) (lf 1351717)) (node (lf 55531042021381) (lf 8855491103254022799424) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941351) (lf 7231916392896497319958) (lf 135805726941351) (lf 135805726941351)) (lf 819740897712504843)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92368037134376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 8633895973994342301736) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973352519) (lf 1008922871206690900) (lf 5973352519) (lf 5973352519)) (node (lf 130307900137643) (lf 1044949472826228758) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112709673787525) (lf 100064618643510) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292645) (lf 7527136367765052981292) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 7305577260705321746440) (lf 7449731147) (lf 7449731147)) (node (lf 135255098540210) (lf 1044943976207532068) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161191059) (lf 1053962166686400523) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497287824) (lf 8265060178308352278580) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 52232641470487) (lf 7969885227341442498568) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326247) (lf 7969930293024530235454) (lf 3326247) (lf 3326247))) (node (node (lf 120956816408724) (lf 7822284264148849655836) (lf 120956816408724) (lf 120956816408724)) (node (lf 4362592311) (lf 8634058111277509328950) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 7453367388276404027404) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424613))) (node (node (node (lf 1089541) (lf 819749693805658123) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 8855355982071061905448) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 8634112170965712289876) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080994218401956012) (lf 891802890870751264) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 253963) (lf 1008911876090232843) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 8043735273822407524396) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192783) (lf 7453178234893030866952) (lf 62128917192783) (lf 62128917192783)) (node (lf 1900760) (lf 7969849215037097885734) (lf 1900760) (lf 1900760))) (node (node (lf 14295474325) (lf 131948912345099) (lf 14295474325) (lf 14295474325)) (node (lf 3557187621) (lf 1053941275965440052) (lf 3557187621) (lf 3557187621)) (node (lf 52232909840411) (lf 5534689831825006821388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277113) (lf 8781623064364780814404) (lf 3277113) (lf 3277113))) (node (node (lf 12819095707) (lf 8855392004271011168284) (lf 12819095707) (lf 12819095707)) (node (lf 532529) (lf 8855355995265201438784) (lf 532529) (lf 532529)) (node (lf 15504007363) (lf 7969876226739257507860) (lf 15504007363) (lf 15504007363)) (lf 3375473))) (node (node (node (lf 11074183301) (lf 864790093561856052) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 8486484150990983086120) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 1008926170010091610) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855513644349823500462) (lf 891820483057057824) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433735) (lf 1008918473160097803) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 1008900881242652716) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670224) (lf 7674584199774221926408) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293449) (lf 8191291208715307974694) (lf 3293449) (lf 3293449))) (node (node (lf 14563860629) (lf 6641602571436743295004) (lf 14563860629) (lf 14563860629)) (node (lf 100617327796375) (lf 8855491096656953032756) (lf 100617327796375) (lf 100617327796375)) (node (lf 990912328639266970) (lf 7231799293808627335180) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195211) (lf 1071984267951456326) (lf 3195211) (lf 3195211))) (node (node (lf 3422904355) (lf 1080949679992897564) (lf 3422904355) (lf 3422904355)) (node (lf 13624729795) (lf 8486484164185122619456) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 7305649325995941199894) (lf 128108608643271) (lf 128108608643271)) (lf 3359103))) (node (node (node (lf 756683911430455428) (lf 1035926879670681652) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611234467) (lf 8043591158634331406380) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 1080990361923141732) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789224625) (lf 7305658340891777351716) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219409) (lf 1053958868151468043) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849705) (lf 819754094939258932) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544182333624451366932) (lf 1044931879700398088) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293463) (lf 8781505959779352690736) (lf 3293463) (lf 3293463))) (node (node (lf 14698111123) (lf 810733700605444124) (lf 14698111123) (lf 14698111123)) (node (lf 12819259563) (lf 954863182332723254) (lf 12819259563) (lf 12819259563)) (node (lf 53332690001999) (lf 7453223273088327909388) (lf 53332690001999) (lf 53332690001999)) (lf 3473751)) (node (node (lf 55528894341157) (lf 7822230227550390878248) (lf 55528894341157) (lf 55528894341157)) (node (lf 112163408068740) (lf 8486457149184428113996) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076870068535266394278) (lf 7305766419586253045782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 954848888546885643)))) (node (node (node (node (lf 1335429) (lf 92368037249064) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 864783493203755048) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436383241) (lf 1080980466318360660) (lf 5436383241) (lf 5436383241)) (node (lf 129207851638955) (lf 765696601867157530) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 95118293049477) (lf 1053942375476805643) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 8265006130714777223212) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448523) (lf 6051207670890045292552) (lf 14027448523) (lf 14027448523)) (node (lf 974903) (lf 1044949473765752868) (lf 974903) (lf 974903))) (node (node (lf 14161240211) (lf 1035951068658057312) (lf 14161240211) (lf 14161240211)) (node (lf 11289650596080848748562) (lf 8855355988668131672116) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 103367511432038939215052822) (lf 7674755336560062316552) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3309867) (lf 7674737355146901635140) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 864776897073512476) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 8855446061760190873654) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179345) (lf 7674737324360576057356) (lf 123710025179345) (lf 123710025179345)) (lf 3408231))) (node (node (node (lf 4630585349) (lf 954857684640038923) (lf 4630585349) (lf 4630585349)) (node (lf 3288670247) (lf 954855486690852904) (lf 3288670247) (lf 3288670247)) (node (lf 129207314784459) (lf 1053962166686400598) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584210991) (lf 909818389160312864) (lf 7584210991) (lf 7584210991))) (node (node (lf 647199) (lf 1035933474257108999) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 8634031084182186917932) (lf 3154468903) (lf 3154468903)) (node (lf 7584096337) (lf 747672307484590088) (lf 7584096337) (lf 7584096337)) (node (lf 210014640652382) (lf 7305793449980110340134) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 99516339626117) (lf 1080990361923141643) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 8486484157588052852788) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558295504352788506) (lf 6124985642184786214924) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309887) (lf 7674755370644922777670) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 1053928081825906716) (lf 14966841503) (lf 14966841503)) (node (lf 12953567408) (lf 954868680830386240) (lf 12953567408) (lf 12953567408)) (node (lf 195719848542276) (lf 8191291198819703324692) (lf 195719848542276) (lf 195719848542276)) (lf 3482023))) (node (node (node (lf 73735) (lf 954862082686615563) (lf 73735) (lf 73735)) (node (lf 128104984289417) (lf 8486511172588747358248) (lf 128104984289417) (lf 128104984289417)) (node (lf 1495237412451287052) (lf 1035947767908565082) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 127556502716448) (lf 1974385) (lf 1974385))) (node (node (lf 1695919) (lf 1035940071326973963) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 1035922479141126188) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7231871349203642138632) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 8781623047872106397734) (lf 3162383) (lf 3162383))) (node (node (lf 118757323341960) (lf 7822194192156302082076) (lf 118757323341960) (lf 118757323341960)) (node (lf 135801968320663) (lf 8043645207327418089526) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 6272586616372495335436) (lf 14832853197) (lf 14832853197)) (node (lf 3391821) (lf 1044953874765119568) (lf 3391821) (lf 3391821))) (node (node (lf 12013838499) (lf 6641602578033813061672) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 8486511185782886891584) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 7231871356900223533078) (lf 131407277777063) (lf 131407277777063)) (lf 3473791))) (node (node (node (lf 352267) (lf 864791188308672519) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 8633886968994110799916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117504253868195217548) (lf 5682227753418909384712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085498367650955440) (lf 7969759141945038684196) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879456905) (lf 123154362794070) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833321) (lf 7527136372163099492404) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510599237781) (lf 7674701293364533772296) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293467) (lf 7969930285327948841008) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236557) (lf 8486313007608072929308) (lf 18143888236557) (lf 18143888236557)) (node (lf 12752142506) (lf 8486457137089800208438) (lf 12752142506) (lf 12752142506)) (node (lf 123710025195727) (lf 1044926382410612748) (lf 123710025195727) (lf 123710025195727)) (lf 3440987)) (node (node (lf 99517413531813) (lf 810740298614734888) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1008918473160179788) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8781505945485701529622) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1008892084880637963))))) (node (node (node (node (node (lf 286725) (lf 1080949679992307723) (lf 286725) (lf 286725)) (node (lf 810742502202319010) (lf 7527091329569755938856) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1035941177349128326) (lf 8634058123372137234508) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957033582760) (lf 8781532967083465801750) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1663115) (lf 954863182198259723) (lf 1663115) (lf 1663115)) (node (lf 3020251173) (lf 819749695953223724) (lf 3020251173) (lf 3020251173)) (node (lf 1695823) (lf 7305541231908302716936) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 1044939578160955428) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1543675923) (lf 126450683002891) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607913) (lf 864790091213045812) (lf 132504104607913) (lf 132504104607913)) (node (lf 972894631594852500) (lf 7674728314962298044424) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3277089) (lf 7305793463174249873470) (lf 3277089) (lf 3277089))) (node (node (lf 2214830101) (lf 7822239228152575868956) (lf 2214830101) (lf 2214830101)) (node (lf 532533) (lf 100062269718582) (lf 532533) (lf 532533)) (node (lf 123160269275294) (lf 7969759128750899150860) (lf 123160269275294) (lf 123160269275294)) (lf 3408225))) (node (node (node (lf 1204363) (lf 1053934678895296523) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 8855301938875533361192) (lf 127005875314855) (lf 127005875314855)) (node (lf 1477229061658427400) (lf 1008922871475208276) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 1071985919098699946) (lf 1044931880908357658) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7526974222789667537028) (lf 954868683179196480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 7822338316140471222316) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 7305586267904576503816) (lf 14966972619) (lf 14966972619)) (node (lf 2023607) (lf 7305703377987562766374) (lf 2023607) (lf 2023607))) (node (node (lf 10182981046450943836164) (lf 1080987064931844192) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499315) (lf 8486457135990288580660) (lf 1499315) (lf 1499315)) (node (lf 6510288983) (lf 1044949471886704648) (lf 6510288983) (lf 6510288983)) (node (lf 3244337) (lf 1044946177378304068) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 8486421093999130017820) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 8855491097756464660534) (lf 1581121) (lf 1581121)) (node (lf 123709958062288) (lf 8781559983183671934988) (lf 123709958062288) (lf 123709958062288)) (lf 3391851))) (node (node (node (lf 9463472261) (lf 94564711235595) (lf 9463472261) (lf 9463472261)) (node (lf 2751766537) (lf 1008898681950879784) (lf 2751766537) (lf 2751766537)) (node (lf 8634058124478226456714) (lf 1080987063388209238) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090855) (lf 999895880608120864) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302673) (lf 1080969472745799744) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 1053936877918928940) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 936823494652723208) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260675) (lf 7674737338654227218470) (lf 3260675) (lf 3260675))) (node (node (lf 10256777031044682629126) (lf 7084306414808068325404) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 8634085131775761973300) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 7305577262904345001996) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227975) (lf 1044949476047454278) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972919820304) (lf 8855419025868775440412) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 1008911876090413120) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 792716001010778134) (lf 61029808136231) (lf 61029808136231)) (lf 3473779))) (node (node (node (lf 1237127) (lf 981883684142137396) (lf 1237127) (lf 1237127)) (node (lf 1044931881915941000) (lf 8855473075661373751336) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724082829) (lf 1035951066443448416) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317723467824) (lf 1071965570347876384) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 3288473613) (lf 116554004594699) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 8855491092258906521644) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569923) (lf 1044926382142177288) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 7969786166841337839658) (lf 3326223) (lf 3326223))) (node (node (lf 10404368998033136959498) (lf 8486276978811053899804) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 3691421737) (lf 7822338321638029361206) (lf 3691421737) (lf 3691421737)) (node (lf 14832804045) (lf 747674506507845644) (lf 14832804045) (lf 14832804045)) (node (lf 3391829) (lf 1071984269562069086) (lf 3391829) (lf 3391829))) (node (node (lf 12013887651) (lf 8043555127638289121320) (lf 12013887651) (lf 12013887651)) (node (lf 6778626117) (lf 1080969471202197568) (lf 6778626117) (lf 6778626117)) (node (lf 131407143526567) (lf 1044926383081701398) (lf 131407143526567) (lf 131407143526567)) (lf 810733703893778460)))) (node (node (node (node (lf 286739) (lf 864783491727163403) (lf 286739) (lf 286739)) (node (lf 810742502202318980) (lf 8264961092519480180776) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436399685) (lf 1053954470105088076) (lf 5436399685) (lf 5436399685)) (node (lf 1630363545429098538) (lf 1044943975268007958) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000833945388945089052676) (lf 1008906381149601846) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 8486322023603420708908) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1044912088490803208) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 8781532974780047196196) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 1008926169741606923) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320616) (lf 7822338320538517733428) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 52232775721031) (lf 8781532959386884407304) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 7969885257028256448574) (lf 3227943) (lf 3227943))) (node (node (lf 121506572230797) (lf 819740900799725596) (lf 121506572230797) (lf 121506572230797)) (node (lf 434205) (lf 8265123229802647207990) (lf 434205) (lf 434205)) (node (lf 53332690018337) (lf 7969786150348663422988) (lf 53332690018337) (lf 53332690018337)) (lf 3514795))) (node (node (node (lf 1597587) (lf 1080956278874701864) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 8265060171711282511912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99739700883462732043010058) (lf 1035944469373681748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 7969930273233320935450) (lf 16175177933) (lf 16175177933))) (node (node (lf 253969) (lf 981890277923356683) (lf 253969) (lf 253969)) (node (lf 1062944631225090188) (lf 8486421102795223040044) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 1044917586049024008) (lf 16040845519) (lf 16040845519)) (node (lf 2015464) (lf 7231979452087373643814) (lf 2015464) (lf 2015464))) (node (node (lf 99516339626131) (lf 128649974808587) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466515) (lf 1008905279020646452) (lf 1466515) (lf 1466515)) (node (lf 1777877) (lf 8781623031379431981064) (lf 1777877) (lf 1777877)) (node (lf 3178809) (lf 8781587035567761784900) (lf 3178809) (lf 3178809))) (node (node (lf 6375596055) (lf 954848889621086236) (lf 6375596055) (lf 6375596055)) (node (lf 4362592305) (lf 8265060184905422045248) (lf 4362592305) (lf 4362592305)) (node (lf 7181475939) (lf 1044926382947483668) (lf 7181475939) (lf 7181475939)) (lf 3539307))) (node (node (node (lf 10000375941) (lf 1053936877918584843) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 1080956277062549544) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921925) (lf 1053968763756265558) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994799) (lf 972881979022753824) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433739) (lf 112159246434380) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 8486484153190006341676) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 6493992579054663139336) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211529) (lf 8781541983078813581350) (lf 3211529) (lf 3211529))) (node (node (lf 12282224791) (lf 8264898035527627112476) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 1080962874132430900) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867210) (lf 8191020978444014092300) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408201) (lf 8781623065464292442182) (lf 3408201) (lf 3408201))) (node (node (lf 2617548835) (lf 8855446047466539712540) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1080969471202082880) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012120989734) (lf 936831191234117654) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 98962757812235) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994736874783114616842) (lf 7527082324569524437036) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 130305886871693) (lf 8855473106447699329120) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057856721) (lf 127557845057568) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957257) (lf 116554944118795) (lf 5435957257) (lf 5435957257)) (node (lf 97318524526761) (lf 819754093999734836) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972254741) (lf 1044928581165465608) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211543) (lf 7305766433879904206896) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603027) (lf 7084360458003596869660) (lf 120407060603027) (lf 120407060603027)) (node (lf 171528109342772) (lf 8486421108292781178934) (lf 171528109342772) (lf 171528109342772)) (node (lf 1826911) (lf 936825693675978764) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 29140078370853) (lf 6715425583125804515368) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289283) (lf 954875276960628812) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 7305703369191469744150) (lf 131407143297191) (lf 131407143297191)) (lf 864776899422322716)))) (node (node (node (node (lf 1106053) (lf 92364748423179) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 8855256902879259574312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436399625) (lf 116554944135252) (lf 5436399625) (lf 5436399625)) (node (lf 131407411962059) (lf 8781587010278994346006) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293082253) (lf 100062269456395) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 7822284272944942678060) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1044916486537379848) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 8191264186018032074788) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 1080983764853276683) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827363070096) (lf 918833286741590068) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 52232641372183) (lf 8191246156226359771144) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162411) (lf 8191291221909447508030) (lf 3162411) (lf 3162411))) (node (node (lf 120956816408716) (lf 864776896133988380) (lf 120956816408716) (lf 120956816408716)) (node (lf 4228309023) (lf 8855419040162426601526) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315872) (lf 7674728317161321299980) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457381))) (node (node (node (lf 872488965) (lf 864785690750451723) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 954855485751328808) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509478091) (lf 8855491114249139077204) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 936838887815544864) (lf 1957999) (lf 1957999))) (node (node (lf 385035) (lf 105559827677191) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 8265096202707324796972) (lf 3288719399) (lf 3288719399)) (node (lf 6510223437) (lf 7674539163777948139528) (lf 6510223437) (lf 6510223437)) (node (lf 1941725) (lf 8191210143922015158310) (lf 1941725) (lf 1941725))) (node (node (lf 12147925125) (lf 1053968765702455398) (lf 12147925125) (lf 12147925125)) (node (lf 434213) (lf 1080962874132316212) (lf 434213) (lf 434213)) (node (lf 1558297154224275530) (lf 5682263784414951669772) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309881) (lf 1044957172494745668) (lf 3309881) (lf 3309881))) (node (node (lf 14966579355) (lf 1008892084881113116) (lf 14966579355) (lf 14966579355)) (node (lf 532513) (lf 954868679890862144) (lf 532513) (lf 532513)) (node (lf 15504007331) (lf 8191237155624174780436) (lf 15504007331) (lf 15504007331)) (lf 3408241))) (node (node (node (lf 13221666949) (lf 864790088797028363) (lf 13221666949) (lf 13221666949)) (node (lf 97318121808009) (lf 8634058103580927934504) (lf 97318121808009) (lf 97318121808009)) (node (lf 1495239061920104516) (lf 8486511200076538052698) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1080995317913600174) (lf 936856480001851424) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1695879) (lf 112159246549068) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 8486511174787770613804) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898653840) (lf 1044925282630533128) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3195149) (lf 1044949473899970598) (lf 3195149) (lf 3195149))) (node (node (lf 14563860617) (lf 6715389547731715719196) (lf 14563860617) (lf 14563860617)) (node (lf 105015642742935) (lf 7527136373262611120182) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 7305586270103599759372) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293515) (lf 8191291228506517274698) (lf 3293515) (lf 3293515))) (node (node (lf 6644129827) (lf 8634112140179386712092) (lf 6644129827) (lf 6644129827)) (node (lf 14161600707) (lf 8634058116775067467840) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 7674584207470803320854) (lf 128108608643239) (lf 128108608643239)) (lf 3383707))) (node (node (node (lf 1138699) (lf 1053941275965161483) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 8264952087519248678956) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323533) (lf 1080992560946430052) (lf 130306155323533) (lf 130306155323533)) (node (lf 1085498367919587536) (lf 7674593222366639472676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9731940489) (lf 1080980467862077524) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607919) (lf 8486322028001467220020) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531270608053633044) (lf 8781442887394336833544) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195163) (lf 7674728336952530599984) (lf 3195163) (lf 3195163))) (node (node (lf 8043492070650799079562) (lf 8043591149838238384156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819259547) (lf 8043735279319965663286) (lf 12819259547) (lf 12819259547)) (node (lf 6510338135) (lf 7969732107153134878732) (lf 6510338135) (lf 6510338135)) (lf 3490135)) (node (node (lf 95119098552483) (lf 810740297675210792) (lf 95119098552483) (lf 95119098552483)) (node (lf 116561454579844) (lf 8634031101774372962380) (lf 116561454579844) (lf 116561454579844)) (node (lf 8781695141208057757862) (lf 7969849206241004863510) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 85770967367708)))) (node (node (node (node (lf 1597573) (lf 92365687947275) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 8043645199630836695080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973254153) (lf 8265123246295321624660) (lf 5973254153) (lf 5973254153)) (node (lf 1071986469458690250) (lf 1044926383350136858) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 112710479093893) (lf 1080963973643681799) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125901) (lf 864785693166534700) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448519) (lf 6124994647185017716744) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 1044957170347261988) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 1035951066443415563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 954862082821095476) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038389123694614) (lf 8191264170624869285896) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3440941) (lf 7969885260326791331908) (lf 3440941) (lf 3440941))) (node (node (lf 2214846491) (lf 8486367050803601473564) (lf 2214846491) (lf 2214846491)) (node (lf 12953575583) (lf 1035927976699265078) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961617) (lf 1044943974596919308) (lf 123709890961617) (lf 123709890961617)) (lf 3424615))) (node (node (node (lf 1409392645) (lf 94563771711499) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 8486457129393218813992) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314800843) (lf 1080983764853276758) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960551) (lf 936839987327189024) (lf 7449960551) (lf 7449960551))) (node (node (lf 647215) (lf 1035933476472012864) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 981879282807259180) (lf 4228243499) (lf 4228243499)) (node (lf 6510223377) (lf 765686706262507528) (lf 6510223377) (lf 6510223377)) (node (lf 210014640652350) (lf 7674728331454972461094) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117110136348821) (lf 1080992560946429963) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148162724) (lf 8634058110177997701172) (lf 12148162724) (lf 12148162724)) (node (lf 12765570287405265141786) (lf 6272559594774731063308) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3350935) (lf 8191264204709729747014) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 1080949679992782876) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581246) (lf 8486457142587358347328) (lf 1581246) (lf 1581246)) (node (lf 195719848542244) (lf 8781587009179482718228) (lf 195719848542244) (lf 195719848542244)) (lf 3506545))) (node (node (node (lf 188423) (lf 98965106901044) (lf 188423) (lf 188423)) (node (lf 792726454291169416) (lf 8855446054063609479208) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1495239061920055308) (lf 1053962166686482522) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856716849) (lf 936857579513495584) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600842271574581133446) (lf 1053954470104891403) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 1053936877919043628) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107619411) (lf 7305658325498614562824) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 1044957170481479718) (lf 3211535) (lf 3211535))) (node (node (lf 14496743572) (lf 774704903586414620) (lf 14496743572) (lf 14496743572)) (node (lf 1107989974220161190) (lf 8265006136212335362102) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853149) (lf 7231817308207136849932) (lf 14832853149) (lf 14832853149)) (node (lf 3440973) (lf 8781623070961850581072) (lf 3440973) (lf 3440973))) (node (node (lf 15235063971) (lf 6715389554328785485864) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 8634085138372831739968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 7305658333195195957270) (lf 135805324288199) (lf 135805324288199)) (lf 3506559))) (node (node (node (lf 614411) (lf 864791193073483830) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 8855247897879028072492) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 630578716770140168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085497268139327664) (lf 7305703376888051138596) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14026940553) (lf 123151745466379) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 7822284277342989189172) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 7969849198544423469064) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326235) (lf 8191327243009885143088) (lf 3326235) (lf 3326235))) (node (node (lf 15944730714125) (lf 8633886960198017777692) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752142490) (lf 8634031089679745056822) (lf 12752142490) (lf 12752142490)) (node (lf 123160269373646) (lf 7231889365801174908940) (lf 123160269373646) (lf 123160269373646)) (lf 3473755)) (node (node (lf 95119098552453) (lf 8486313014205142695976) (lf 95119098552453) (lf 95119098552453)) (node (lf 6912860231) (lf 1080976068271849548) (lf 6912860231) (lf 6912860231)) (node (lf 16175145191) (lf 7305793441184017317910) (lf 16175145191) (lf 16175145191)) (lf 85768618082315))))) (node (node (node (node (node (lf 155659) (lf 810740295393411083) (lf 155659) (lf 155659)) (node (lf 774711505958748292) (lf 7822239234749645635624) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 126457193447558) (lf 8855419052257054507084) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925227) (lf 7674737329858134196246) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 954863185889493046) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 8043600165833586163756) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 7453115184498247565320) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 7305793448880598712356) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 128649974693899) (lf 1812111379) (lf 1812111379)) (node (lf 132503030800529) (lf 8486367063997741006900) (lf 132503030800529) (lf 132503030800529)) (node (lf 990909030104334484) (lf 7969876220142187741192) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3293473) (lf 7674728344649111994430) (lf 3293473) (lf 3293473))) (node (node (lf 1946329101) (lf 819740899860201500) (lf 1946329101) (lf 1946329101)) (node (lf 532525) (lf 1035927976699150390) (lf 532525) (lf 532525)) (node (lf 122610177917086) (lf 1044928581433901068) (lf 122610177917086) (lf 122610177917086)) (lf 3440993))) (node (node (node (lf 1335435) (lf 1053934681110429736) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 7822338313941447966760) (lf 127005338427555) (lf 127005338427555)) (node (lf 1477229061658411016) (lf 8486511196778003169364) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16175177963) (lf 7674701303260138422298) (lf 16175177963) (lf 16175177963))) (node (node (lf 7527046280383705464964) (lf 954868679756480523) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 8043699245025388494892) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 7453160220494521352200) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 7969786164642314584102) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 1080987063388209163) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 8634031088580233429044) (lf 12282388643) (lf 12282388643)) (node (lf 6510288981) (lf 8781587002582412951560) (lf 6510288981) (lf 6510288981)) (node (lf 3260721) (lf 7969930296323065118788) (lf 3260721) (lf 3260721))) (node (node (lf 4228112411) (lf 8633995046589074866204) (lf 4228112411) (lf 4228112411)) (node (lf 532543) (lf 7822338327135587500096) (lf 532543) (lf 532543)) (node (lf 123709823844560) (lf 1044949472155140108) (lf 123709823844560) (lf 123709823844560)) (lf 3441003))) (node (node (node (lf 10000343173) (lf 1035922481355735084) (lf 10000343173) (lf 10000343173)) (node (lf 3288670217) (lf 92365688324136) (lf 3288670217) (lf 3288670217)) (node (lf 8634058123378647646346) (lf 126450683117654) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192090831) (lf 127555160375328) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433745) (lf 1080969471201902603) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1080958476085805100) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 127552475889672) (lf 123709085556881) (lf 123709085556881)) (node (lf 3318163) (lf 7969885243834116915238) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044239291965446) (lf 7822176177757792567324) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309031) (lf 8855446060660679245876) (lf 4228309031) (lf 4228309031)) (node (lf 122610245066907) (lf 7453151215494289850380) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260743) (lf 8781587036667273412678) (lf 3260743) (lf 3260743))) (node (node (lf 10625756967207516225552) (lf 1008892085149630492) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 105559827857472) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 855766396733489174) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506547))) (node (node (node (lf 1368199) (lf 1008905281637974068) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 8855491090059883266088) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 1053965465221365856) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192074449) (lf 127557308121120) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957261) (lf 981901273039798283) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 7084369478396991160372) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569875) (lf 7305676339897124077576) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 1044942877098541098) (lf 3195157) (lf 3195157))) (node (node (lf 10671595675) (lf 8633850931400998748188) (lf 10671595675) (lf 10671595675)) (node (lf 4362526761) (lf 918834385313693750) (lf 4362526761) (lf 4362526761)) (node (lf 14832803997) (lf 882782497342226444) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 15235113123) (lf 8264916056523206393896) (lf 15235113123) (lf 15235113123)) (node (lf 6778691653) (lf 8634112159970596012096) (lf 6778691653) (lf 6778691653)) (node (lf 127008828350631) (lf 8781397859094644441110) (lf 127008828350631) (lf 127008828350631)) (lf 810733698323546123)))) (node (node (node (node (lf 548883) (lf 864783496760524840) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 819747497869492264) (lf 1368103) (lf 1368103)) (node (lf 5973270597) (lf 1080976068271964236) (lf 5973270597) (lf 5973270597)) (node (lf 1630363545428901930) (lf 7969930271034297679894) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 86321394720901) (lf 1008906378532012043) (lf 86321394720901) (lf 86321394720901)) (node (lf 3020201997) (lf 8633895976193365557292) (lf 3020201997) (lf 3020201997)) (node (lf 5302214727) (lf 8781280757807751200776) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 7674737337554715590692) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 119853479051275) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 918833285802065972) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232775720983) (lf 7453376393276635529224) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260711) (lf 8191246185913173721150) (lf 3260711) (lf 3260711))) (node (node (lf 121506572181645) (lf 8855256896282189807644) (lf 121506572181645) (lf 121506572181645)) (node (lf 368669) (lf 981884781036519478) (lf 368669) (lf 368669)) (node (lf 53332689952801) (lf 1044931879968833548) (lf 53332689952801) (lf 53332689952801)) (lf 3375461))) (node (node (node (lf 1597603) (lf 810742494416699403) (lf 1597603) (lf 1597603)) (node (lf 8486322024707362447494) (lf 918826689671823400) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 99740291179273090748661770) (lf 1053958868151599188) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177901) (lf 1044949473094664218) (lf 16175177901) (lf 16175177901))) (node (node (lf 385041) (lf 1008911876090232839) (lf 385041) (lf 385041)) (node (lf 1062946280693858444) (lf 8633995055385167888428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 8781325793804024987656) (lf 1712209) (lf 1712209)) (node (lf 2015448) (lf 7305766428382346068006) (lf 2015448) (lf 2015448))) (node (node (lf 10537312389) (lf 131948912345095) (lf 10537312389) (lf 10537312389)) (node (lf 1482805) (lf 98962758090804) (lf 1482805) (lf 1482805)) (node (lf 1843417) (lf 1044957168468213768) (lf 1843417) (lf 1843417)) (node (lf 3211577) (lf 8191327254005001420868) (lf 3211577) (lf 3211577))) (node (node (lf 6375858207) (lf 8486457122796149047324) (lf 6375858207) (lf 6375858207)) (node (lf 4362592289) (lf 918839883811356736) (lf 4362592289) (lf 4362592289)) (node (lf 7181492323) (lf 1044931880505704468) (lf 7181492323) (lf 7181492323)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 1080958477629521964) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 8265123222106065813544) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921869) (lf 1080990361923141718) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913796814) (lf 999903577189629984) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695883) (lf 112155958018059) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 8634058105779951190060) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118928) (lf 7231862342004387381256) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3227913) (lf 1044946175365038118) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 756690506016423964) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 8634112153373526245428) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867162) (lf 1044916486805815308) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3457353) (lf 1044957172628963398) (lf 3457353) (lf 3457353))) (node (node (lf 2885984291) (lf 1035913683048103964) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 8265123235300205346880) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 999881586956828694) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3219847))) (node (node (node (lf 11342520453) (lf 1035926879402246196) (lf 11342520453) (lf 11342520453)) (node (lf 10994736874783047434250) (lf 7822230229749414133804) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510062301381) (lf 8855491120846208843872) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057856689) (lf 6494001601647080685604) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288604689) (lf 1035944471588290644) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 8043600170231632674868) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522516036) (lf 7231916385199915925512) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227927) (lf 7969849220534656024624) (lf 3227927) (lf 3227927))) (node (node (lf 14698127515) (lf 7527082315773431414812) (lf 14698127515) (lf 14698127515)) (node (lf 171528109342760) (lf 8633995060882726027318) (lf 171528109342760) (lf 171528109342760)) (node (lf 53332690034775) (lf 7231862344203410636812) (lf 53332690034775) (lf 53332690034775)) (lf 3408215)) (node (node (lf 55528357437477) (lf 7084360464600666636328) (lf 55528357437477) (lf 55528357437477)) (node (lf 116561924366530) (lf 8043735291414593568844) (lf 116561924366530) (lf 116561924366530)) (node (lf 135805189808295) (lf 1044931880639922198) (lf 135805189808295) (lf 135805189808295)) (lf 864776894657298443)))) (node (node (node (node (lf 1138821) (lf 1008898684568207400) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 7527136365566029725736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973270537) (lf 1035944469373567060) (lf 5973270537) (lf 5973270537)) (node (lf 131407411962027) (lf 8191327228716233981974) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112710479126669) (lf 1035927978913873974) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577771) (lf 864785692227010604) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 5682272789415183171592) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 7969930278730879074340) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 123154362826848) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 8486421107193269551156) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1044943974328483848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195179) (lf 8191327250706466537534) (lf 3195179) (lf 3195179))) (node (node (lf 990878240020267148) (lf 8043645193033766928412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732417495893667069982) (lf 1008906378800791606) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401054597152) (lf 7969876222341210996748) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506533))) (node (node (node (lf 1409359877) (lf 918828887084204043) (lf 1409359877) (lf 1409359877)) (node (lf 2751782949) (lf 8043735271623384268840) (lf 2751782949) (lf 2751782949)) (node (lf 120410282221763) (lf 119853479051350) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584211051) (lf 882796790993436704) (lf 7584211051) (lf 7584211051))) (node (node (lf 385031) (lf 105562176782400) (lf 385031) (lf 385031)) (node (lf 4228259887) (lf 954857685714108460) (lf 4228259887) (lf 4228259887)) (node (lf 7583965261) (lf 1044919785072312328) (lf 7583965261) (lf 7583965261)) (node (lf 1933532) (lf 1044939578295173158) (lf 1933532) (lf 1933532))) (node (node (lf 14295408773) (lf 1053968763756265483) (lf 14295408773) (lf 14295408773)) (node (lf 3557072917) (lf 8265123228703135580212) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275482) (lf 666609712812425228) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162431) (lf 8781650085962545086532) (lf 3162431) (lf 3162431))) (node (node (lf 12819095703) (lf 85768618557468) (lf 12819095703) (lf 12819095703)) (node (lf 4362477601) (lf 8043735284817523802176) (lf 4362477601) (lf 4362477601)) (node (lf 15772442819) (lf 7969885233938512265236) (lf 15772442819) (lf 15772442819)) (lf 3441009))) (node (node (node (lf 13221798021) (lf 918833285130780683) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289445) (lf 8855419032465845207080) (lf 128104984289445) (lf 128104984289445)) (node (lf 12248998395249496195084) (lf 8634085152666482901082) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1080995317645164718) (lf 972885277557686304) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433759) (lf 112156897542155) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 8634085127377715462188) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 6494001586253917896712) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 8191327237512327004198) (lf 3244301) (lf 3244301))) (node (node (lf 14563844233) (lf 7084324429206577840156) (lf 14563844233) (lf 14563844233)) (node (lf 135802505322663) (lf 7822284278442500816950) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305051) (lf 7674521151578461880332) (lf 15101305051) (lf 15101305051)) (node (lf 3342667) (lf 1044949476315889738) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 8855473069064303984668) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 8855419045659984740416) (lf 15235342531) (lf 15235342531)) (node (lf 135805726957799) (lf 1044925283570057238) (lf 135805726957799) (lf 135805726957799)) (lf 3408255))) (node (node (node (lf 106507) (lf 1080962875676033076) (lf 106507) (lf 106507)) (node (lf 11745452195) (lf 810742497637990444) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 5460866824533992112136) (lf 130305886822541) (lf 130305886822541)) (node (lf 1085498367919587504) (lf 1044926384021225508) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456909) (lf 119855827861590) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766697) (lf 8633895980591412068404) (lf 106114751766697) (lf 106114751766697)) (node (lf 1531272257522401300) (lf 7231979435594699227144) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244315) (lf 7969876242132420296752) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 8264952078723155656732) (lf 1286173) (lf 1286173)) (node (lf 12819194011) (lf 8265096208204882935862) (lf 12819194011) (lf 12819194011)) (node (lf 53332690001951) (lf 7453232280287582666764) (lf 53332690001951) (lf 53332690001951)) (lf 3359067)) (node (node (lf 99517145063587) (lf 8043591156435308150824) (lf 99517145063587) (lf 99517145063587)) (node (lf 954875284410613892) (lf 8855392030659290234956) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076843046387410583718) (lf 8191210135125922136086) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 85767678558219)))) (node (node (node (node (lf 1204359) (lf 1035920282332479528) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 8265006128515753967656) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973352457) (lf 981901273710936148) (lf 5973352457) (lf 5973352457)) (node (lf 1071986469458690218) (lf 7453250302382673575962) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 112711552835717) (lf 1080963975187660854) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 8486367059599694495788) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 6493929528659879837704) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 1044928583178731558) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1035951068926492768) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 8043735278220454035508) (lf 1482931) (lf 1482931)) (node (lf 1777753) (lf 1044946173351772168) (lf 1777753) (lf 1777753)) (node (lf 3522861) (lf 8191246189211708604484) (lf 3522861) (lf 3522861))) (node (node (lf 2214846487) (lf 8633941003393546321948) (lf 2214846487) (lf 2214846487)) (node (lf 12819292335) (lf 1080963973644058678) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764496) (lf 7674755338759085572108) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457383))) (node (node (node (lf 2483134469) (lf 981879282806915079) (lf 2483134469) (lf 2483134469)) (node (lf 2751782921) (lf 8634031081983163662376) (lf 2751782921) (lf 2751782921)) (node (lf 129207314768067) (lf 123152013983830) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076833839) (lf 127554489204768) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81605370723245044590002182) (lf 1035933474257109003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 1008900880974135340) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 882780298318970888) (lf 123709085573325) (lf 123709085573325)) (node (lf 210014640521278) (lf 7969876236634862157862) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7822230220957683957892) (lf 6346436651858344083484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148162708) (lf 8855419039062914973748) (lf 12148162708) (lf 12148162708)) (node (lf 122610379350171) (lf 6493920523659648335884) (lf 122610379350171) (lf 122610379350171)) (node (lf 3547567) (lf 1044946177512521798) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808796176) (lf 981870487385358364) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953567408) (lf 8634031095177303195712) (lf 12953567408) (lf 12953567408)) (node (lf 1603336999258325028) (lf 8191327227616722354196) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091))) (node (node (node (lf 319495) (lf 98961818288139) (lf 319495) (lf 319495)) (node (lf 1044931881915957412) (lf 1035920280117870632) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724082885) (lf 1080983764853358682) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317723713616) (lf 972886377069330464) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187857) (lf 1080976069815566412) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 1080958476085919788) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 7674593206973476683784) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 8781650069469870669862) (lf 3244303) (lf 3244303))) (node (node (lf 14496743560) (lf 8043555121041219354652) (lf 14496743560) (lf 14496743560)) (node (lf 1107989974220161174) (lf 864791190724673590) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305045) (lf 7305604284502109274124) (lf 15101305045) (lf 15101305045)) (node (lf 3457357) (lf 1044957173300052048) (lf 3457357) (lf 3457357))) (node (node (lf 11476983971) (lf 7084324435803647606824) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 8855446067257749012544) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 7674593214670058078230) (lf 135805324288167) (lf 135805324288167)) (lf 126452897726475))) (node (node (node (lf 1155211) (lf 864791188308672523) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 7084369473998944649260) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 6051162634893771505672) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 7969786163542802956324) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 9060515926) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 864790090273521716) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330671253) (lf 1044939576281907208) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178785) (lf 8781623053369664536624) (lf 3178785) (lf 3178785))) (node (node (lf 1946378261) (lf 8855247889082935050268) (lf 1946378261) (lf 1946378261)) (node (lf 12752076954) (lf 8855392018564662329398) (lf 12752076954) (lf 12752076954)) (node (lf 1008928926708908190) (lf 7305676342096147333132) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490139)) (node (node (lf 99517145063557) (lf 8633886966795087544360) (lf 99517145063557) (lf 99517145063557)) (node (lf 6912925767) (lf 8265123241897275113548) (lf 6912925767) (lf 6912925767)) (node (lf 132506789404841) (lf 7674728322658879438870) (lf 132506789404841) (lf 132506789404841)) (lf 1035913685262712860))))))
set_option maxRecDepth 524288 in
private def p32605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2047b84175810205d2203c069080d102603484088d571a8c3554fab87a63eaa871c0fd1f293dbe0338f6e8e2b1c541355095a12a01b2870c5b70061437e31486b6a0b70adc07783b105c91c5e82d87168287069c02f834d0285429e017820a880b007c01684048df301e437c440b80d2102a811c23d214d1c6682a87388df3059413787190df11cee3c0873a8e1b0b0402f81a7072e1c34811471186961c42386c70d0f921ce23abc57515791cf639e8756a1bb02040da90caa1b700b400c83f4a1b303ec039c06300e53e5e0248f9687ef00bc1fb50d7895a42da86ac1d7040d434e06280c90b0d410e33980fb049e0b241de831284db410c13650d185a61962370c5830b12071a05fc6e1017d433e07d8021003640ca866c0ff093a0372865c0ff2193127c06e503384b601ca377c25b0dbf19cc30246db80b602fc02d86db0dbe1f343e486cb0dde40cc03650c7876206fa862c07b20e11d0e37a8742a113019c84446dd817e1d4c36e508ba116071a856c3c92159413e82780bea1870aec81150c18b1e071a85fc0ff21791f3e3a187538f9e1d4a85ec083058e0372222c085088942ee18080dca0a302fc82881448893021422450b994ca18f453350b780ce0b2406e50b5893e166c2c150b3869a1c42858c34d20e142be06483128dcb1b9405f50ad8c1210c2855c27f05c942a636d80be841b083410b47c18fa21f0434250a781d61c42852c6730625428e02d8239007201b2850c6cf0e494176074823d056a1c4281bc3b105d51c4602d905d0f021c4410a800d000a40da82ec05b0da61bcc82e504fa09e086a84fc673061d40e605f9039038d427613e830a8e371e0438d509b859a19623a5c73d0e95426636e80bea12f0b3433a5095a0e606fa849c0c50615424636786d68287042c0a1508f89ba15bc29b501780ce405a134c07b04d1423602d80e9033e06fc0a1908ba0aa1c0a38cc7af0e3142262f08408a0d701fc07b829f20d5421e1648228a10b0e441de50178592405a841c53721031f5c3bcc7d10ef11b8e37180be9f771dd43c687dc8ecb1f443b247158e2a3eec172507f8c7231d283ec6990aea1afa83dc4a101b9406e06280cb2035410e05f90430e2d41e63e68714a0ef07442e2821ca0eb1f2438650738e061b3e3e486cea0e3017405f9051029141be39082ea85cf1c5c82d82e68dab1f3c36a501fa03e0b9a836cf770f1d41ae02780a2a0c701ec02f81d120c609ac38590698f9e1c5a827d04f0e19419e02f9062a0cb1b7c05f47458f921d12831c1d1042d41861e485150801417e01a80e120391ca602e8728a0bb01b400181429f2b01247ca505b8f9e1c8a82cc0850936037282bd051017d1ca639480bea0ab1f24377505381de0edc81050518dde413e3e486de8e531b847da81428d8f1b1c394504d8c7a29e2375c7cd0dd5407603680bf203a1b2a825c7af0df140ce1198229068a050a384d0330e1141260d28142a08f0edc17250458f9a1c2237ac7cf0de91d063e68740a0871f3c36e50418ae2310a81fc05f04760edc10a81bf0e121f3437f503d837e40ee05f9039a03a1bfa378c6f10f5e1c3a81bc14300da40d637590338f9a1b2a818c1bf02461b9e38087cf0dcd40be34b87d2a05b01740a1502b8d8e1c42814c60b204f1f5c3d2c7d10f49409607881be841b1c4405f86c70dc50816102801b0419408e0e88214a0430b9480fc0bf0e4240763e686daa0370134051501980ce0b5480bc1d704511ee603382d503ae08aa364c6c90f7140560258f88a02703ec18750118952161a0f1c1e103c61a4a807c52d0d5d403618283c0a01704c480250098c060c2a803c69d07fe145a802c31d067d400e35286aea0033fbc2ca4fff9f5a00c27fec38912c53fee3b384f09ff31a6c35f4ff782623fca7fac0db0b093fce18f833e9fe3164c7f7c7650fa21e127f6c13303253fae18f8fe982720cfa7f3c4d909e13f962ad86b69e8f18e41ff8f468f871f0c34247678f961d9a7f1c5fd1fc31a8c3564fdf8ec61dde3ea87768d5717f43554fdd8d0a1dec3e587c29fb7145c7ecc7630edb1f543b64fd786fa0dfc195827a9fab0c2417a80dc9fa715a404bc09703293f46167827a9f9f18a42ad843b08f11f4e35d865f09ab1f4c3ea87b28997132c06484d49f9b148c7e5c4d909dd3f2600c802d07e13f1e02a83f89f8b076c0ec83809f870df41c08fc181060764168827a9f1f0f4c7c74fbf810a128c1e984489f7b1c247ddc7cd0e411cde3e687369f73104c68b440380d2100a7dbc7471f6b1ebc3784fb3880a174c2ee86929f630c7c19e4faf819e03540184fad83b607743494fab80d2128c2014fa9895a03727d3c56108fd3e9635186b09f4700b41e783d1027e0cec3494fa18ac2120a7cfc6310d6d3e7624f84d29f3718147ccc6a30d5d3e5e03180fb04aa01ca7cac06304b201ca7c9c12903f200c27c8c2cd0cad3e3e04284a308813e1e04283cd1f0d3e3624e858180d20f2c202457d8b0203642be4f8b893a134a7c4c06301fa01ca7c3c45f093611027c2c49d08053e0e3188f818ad21ada3c8c7d10f213dfe3188f7d8ac21ada7bdc6910d1206c40d9835e9ef310ac29d4f778faa1f4a7bac6891ee714bc3574f71823605d2271c4e109c600c27b7c1df059e08c27b6c56f1ed7137429a4f698a4a12d47b3c3ff0841) (ReplayFast.packedGroup 6 0x115e3ef8075236a115c4248387117e470e2d385a10782443c1de4457925646d403e80770d6e18c4317862b11b624ec49b83e508ad46d62af917f11e1457647891af0a010fe61fc915d11e246d427f8fc71f3e21228e0c5bb237f1e343d3515d87f23f1c424863122fe1ada7e3cfc7071621c27e3d1b5071e04c44004457896e115a1fcd1b511b60fe427f83df00fa01dc22d87590f4624ac8b489371f8e45728dec05507e53f1e1c7838b100204f443843f99f8e46d21f7c3ef003a0fe28ddc4650995115e22b919522d146e607c80a6a36b46d4478917f0d6e46d4478807d00ee46dc46d83e32376116a8dbc63123434684424517fa36e24748bf85610ef6236c3b383e3237146de03c807d00ee46dc8ac89110ab6236c25a83e308ae46ee3ae876723733f3448251b780fa01dc3be875f236e24442ad88db096a0f8c22b51b78ef61d9c29384db09de0f9c49551b580f201f403b91ab122246c42b2855f11b624748d9c4b5231a1df43af8458a363140c8d7c6890d5d46b63af845aa357156426f8502a3530c7c1c051a78eca1e442dd868309dd14f62bc853ca34b13643b284eea34702840cc51a187163fcc438519f8eb61e128ccc31d068145868b0862d0c5e24ac3d588db10921d848cc519d863e466e13a8380a333116c1c7838b07d22004438813d11e1183e31b860ea32f156c21d854ca31f15748c751958f461d628c9c7650aea46463c28592a31f05bc2a7518d8ae214e28c5c4db1ff73fec3bd5163a2c6116a85dc2ef2175462609e8340a30f04cc281518580fa01dc8c1c4b708b145fe03c807d0aae157c8bf518185fe0f028bfc91122b223c28bec2ff077d45ee13a861ea2f309d41bd5177871e0e34424887122eb09d48b9c31f06f545c617f8678a2df076413d516d926e45a4495516b80fa01dc8b2516980fa01ec8af516785ee0eea8b2c4b908b1458e1f4892aa2c301f403d8627125624dc8afc5ad0c214576424915b8c561ada8acc4db0a751d2602f87490e8a40ac8328009042d455e03e84930e7d080e00c8202a2ab15a47e980dd00fe06528a9c55b0aa545462e4914f8f3e1caa880c1bf2202022a7d0c44508920f347d0514d80ba14543e28fb70291452e15b83b1072d45262d8861ca28f158c0cc5145808a02928a1c6310901151e2a38f70a283032406384ed0b62195284fc257213d44fe1a4902ca25f0b2c883830ea1c303ec025912e85cf09fc0e782e69eab0c3c06d84ce9e7b16e48704f3b9e7a122c24a8f3a9e7b3d542448f3c8bc7178c2f48692a27b159c35b513b85960c4289cc3d707aa1a4a89bc34d02861bc410a5135847e430a899c49d081544c63bd8534a25f096c039512d839a428c3848214a25712ac2055129863a0cf2852c0ff2149449e03281b701b944963148622a2470d2c8165121802e01ca88fc347218519c633886b6a23b16ac2df511b81b6133288cc67309a5445e2b286b6a22b0e8c1928380a22718bc1565111873a0372887c2cb0376432a7d4c1bb1f51443632b8655221716c431151098c8e0372883c62d0d6d4416086814ea207127420441c183820234880c6d50e0143fe0248072a1fb0f3c1fa50fb895a13b27d4c2d91f511ba625484088247022c09186e90dad43e61a590490de2086a87bc6270c4543d62548402a14f429c86150f386964122878c65b0c0943be229808ca1db16440e050eb8cda1ada874c3cb0805439e1e583f0a19b00bc1f950ad8a2a0522276c2d90cad04962768124a1530d140a750a78e1e1ccc1b542e785660b9c135507785b20e8a831c34b20c3430c3789048a0bb1dd4342504f81ea01ca38ac62b05550f4603d827f039e1c521e7c3d1079e1a4a152c2a50d6d40d60369035209140fe23b86b6a06f13942a950338f16164a7d9c2b51f651b4e81586d300d93ee683a90c28db7019c36d4fb381de40fa38ac2b30e293e8e00e90a6841b017c1064f9380be413a3eac0691f651f4602a8fa28f9b04d47c947cb856e40da3e4c07d21591f1e03090768f8b124483047c380d240ca3dfc06921991eee0cf905c8f630aec83147af883e3ee2036c05b00d9085602f821484d701ec135416580f20592045c077011510be03e842e88030184200421980be086210ec05f0439085e02f82168437017c10d414980ba05220a2c05d0289051e02e8146885b01f4216408d80ee0232137c07b04dd10c603e84308f3b1f2c3e147938f961e723b8c7cb0ee11e363e587928eb71f443ad46c38f921b0a398c7c90e611ba63e486e88e7f1f34854471f8e7e1c7a3c5c78d0f151dfe3c6877e8eeb1e343ba476b8f1a1daa3b0c78d0ec11d463c687508f531eec3d4479f8f761e7a3afc7bb0ebd1d3e3dd874e8f2b1eec3ca46c58faa1b123d1c7d50f451e663ea87988f031e043d847358f021cd218dc7af06351cce3d787328e0b1ebc38246858f8e1a12395c7c50d091b163df868486371cac18d40138d8a004a361c6c300254256074805b212943960d382bd072d430e02f90c2a093042c02e9048a1131274844508780ce421a7e8c0831fa13e160348f849f1703f47c54441810a1102055c07f0155029e03f80a68453019c1144443810a110a223c085088d08c60338230845b019c116422b80ce08aa117c067045d09ee041827a829f01940a740a580fe0292051c07f014502a603f80a89ee3)) (q (ReplayFast.packedGroup 6 0xfd42088f28a57f008c00a80210c0617f440f889711de24a41fa92ab07ce082443781f11d154af606a80c300ce019401180152532134c2fe88ef12520fd41f38ec10696380294cc06700ca4a62953c52d0a3e4adc7f092bd254e225a95ecfe1256e034406a85850a3e034c03380651c164af41d18eb525821a7c1ff92bea5830e4c45e52bd81a203542c28e0b0a3e1ab435192bd07794afe06880d50b0a019c47d89030b261e0c7bb86bb0b8a3b7295ec391257e0ffc95e88faa57f4af448d4e0b80d2019c0328e0b06963b2295ec69525771afc95cd0330fb94ade35286aca56b1574959c16f03254ac6149830aa55f157435b52ad9fb213ba955c06700ca0c741b052a980d2019c1ff8ecaa54f2234444929f11054a961ff8812a5470ffc950c3e71d7533d666d82471d4533c6011801507ea018c67888ef1252207c1f3823b047e33ba678c06319e217141ff8813047608fc67a4cf199e2204c408881b09b20f9c80384210e9e1dca678c06900c608ec11f8cf0a32349948c8505d8d3a4174803529f89b2401c2c9929d8eda1e0a94dc06900ce018c01180151d8a337c20883f51d794a66769834b1c2148ee06a80c324754a5e2a18440a52b006c114514b8342452a949c3ad04760baa948c2b504194a3e192837ca51b0734945c2c3042d4a262b38500a50f3ebc20552858bc24802941c0c9018e196281ec1a1075e40f20f1c1e304514a060518f81014d49fe2998164821706940858148a4fb0f6c349527b818603041e68055006149e615d821ca4ef04640a74615894e18541ed8442a4eb1ea43be527380ca018c0ad527180ce08ac01380dca4df13841f9526d87ce49ae2d685baa4d3158c2d1526787ca16ea340c57124ce1a0c340860b204e1aea933c57123a2494a932c52724c70f9c8d344eb8d0613ac2df52618f6a199292fc6b524bb06540c9804d014d496e2d585bb08aa49663b08796a4af18dc2d69255a382182a929c5710a69442e04280832215494631e85c8a49f1e343db524d85ee0f02925c1eb07ce1702924c6910679491e6fd8eb986963ae2922cebd069637fa921c1ef0b81490633983c0a2a3084c8a8523f896e197a91ec085010215742a84eb59bee0d2c75a523b8cce134a91cc4b50b2548de25a83e31e5148d67bb86bca443021403f8029002e18a4910523387d216ea918c3e90d0b1a14917c76b09dd48b63b58684a45710ac7b652298ad211fa913c6230c4a189c32b52258c6a1af2911c3e709dd48861fa8480a43301fc04182ff2431487e26d84f0a43b00d4036521b8ba21a4a90cc62f0555485e0f791b4a42b443431052138b5a16f2908cf970781483e2b88536a41b01fc04085630329482e3ce87d8a4130b3c0ef822aa40f0b240eb82490455289e51d83e5144d481633f86830a2d07960f281e70d25480e03d82b30dc548060eb824d04551f3e24783c908021f3c21851ff89260f242e28400a3fb042c82851fb80fa124439f51f9826a0d0a8fbc0f7052a029a8fac6970d7947ce2558408a3e319cc24e84ce99e747c4679823f1d5547c611d824719c947be2d685bea123015c87e48d587c60f9c46a4125889e11346a1408ba122022a021c043024947b604182d101b947ae082810b1a69414602e9050a3d3015c01851e78b661a9c34951e58192031c32a51e385fa18c48f0c09905551c5e15982e50e2e09a28efc2b3039e09fc13551dd81b603248edc22b23b3006c03951d78cba0baa8eac1b1022a053a22bc4a308ad415e0cf9057028d474e1c8826706f547463bf87dd0efa1ea431b860b0cfe1aea18ac0f7014d0c3618a80c70619473e1cc832506f5468e2b491a2a3930ef48e483c0a39b0ed449b51cb8a5e1aca8e1c55f2385472688785a6a38f15d480351c5a10a24428dbc3491bc146d62d585bca343136429084f09dbf084c31c8edea2ef084c8b6c5ab0c7216f42e491618f321e3a488c4d91221400626c85210aea4004278493b8fae16ac3c885bc926f14842ba892ba0fa165448ec78b0fb92446290907d09e224163b387d891e314bc45fc5630b4121c6098833e9093159c8c347df8abe14021fcc6370d7904b609687ab07f21e2c3ba876b0a3e14bc48e852d0fbe23c2400c39120f91f7e482857509b23f344888592825b24ac8b6812d10021f7c03a8389071e0e3445f884910e245dc18f8275067e0cf41ce838100a607e4087803102ea16dc21f8622925704b4400892b22d224dc315838f109104b609683f89223147c49d412d825a24448b0852f1239458628f807900fa15c48c6877b0ef21d9c3b887850b2614b4478890509b63f3449dc699081a145a096c55d025a1ada46dc2d1074504b68b0893b00fa01ec096862b0c6224dc46d860f22ff1eac3b09184a2c715ec221503789be1402096d1630aba1f7c03a8849071621c4096813b02de0c7c7d8838103b23f0c3099037006145868b1855d22c1458e2ae916312761adc31791a0a2c7157435b917f22c624748b591b711b5458e8bf807d00ee46cc47891b722c6236a8d9c529235545fe03e807b0eb21e8c30789370c5646828b0c07d00ee458435b515d8c4e1ada7e3c4ad0cad115e1e9840a87f301e403e807708ae24741fc917f11e215942ac88db236624421fcc3f922ba115c48e8fc710920fe429386b70c6218bc46d84cb125624ec1f284b71e4d) (ReplayFast.packedGroup 6 0x7bc14853178f6a198298ac2c9045d4c4e015801904114c460eb822c8da71b4c10d530f8d220d82986c31f06f9405e1249016a61744140b040a981f202a2984c4a705a618643295307839a08dc10a5305895a06ec2c1527983a249e2981c053027d4c061f491eea5ff157c28152fd81fe169297dc41523f9231607d8312909f0e041498fc28f5f213c69287af1a55213e462884ea5f30484488408b806a022a97bd24f0cc14bd60e682c10429451607a9144a5e725644b183e912b54bc612b92ef85264bb60ec8206a5d7137c2a752e98b6a00c2973c5d922553f460ef8fd0a5cb0b041a38f9281170384045806ca5c703a403652e1894a15242c152df8c5216dc21c861c927f24fc96f895303e2258a96fc1ed03de25e249fc93f129e07cc4a052dd836e0e8a328c1d70461193e32780db0ca14b6e13a82a8a5b3014405152d7803a100a945c5c525154b562b48198992701946498411082a37fa969c40d1a454b4626d84eea59f1d943c285969107073444152cd8046005423483f2a593166c298857ea58b15240ba52c18b3a1ada956c19f01de4142880c0e322013ede7db8400a53306b4902c515028947f6790841b1e8913e601180150ab613e41f8512d8ab611fa833ccbf198a10346604e0b80d2018c671cd171a1610346924c9380ca018c6518c91881a32a2498c34d0f7524a631c85c691eb18e41c991f491d703ac11e82b50e7e4144365800300d92356790841d1e95232e20884171e61231620b84151eb522de0e8820c91630aec83348a5847244b244fcd17081e342a449c62f0d6d220e11a929090ef346c2288c8890d7235446583e511d5216672984151ca9213e7a2841f1e951d1e3a387451f6a419400381448bf31d4c38545f58bf21a1c2fa48398876187240dc6310142120a408c1a523f9202e3168627088500de41c8ce30a3e202c01b86010c06204440d852d109e12ec47488fb122e237c48d484f804600541fa806900ce019447a8931127224241f383ff1bfa0d2c75d481ba5922232408cce30a5a20e401b86010d52147c033806506c2216418b881111d223ec48b891b09b224a2408cce30a5a202c41c80370c06180428f84bb11ea24c449c8909109e4b441f385ab0f2e0cdc2df403799c620e401b880b00d2008c00a8021103614b4408886b116221f445288a909764afc46285fd07ea22dc1049299117a0f9c1ff8e8690d7338c40d852d1072202c034806700c6008c00a836910b2223444188890976227c2fe889711260fd41ff83e7259e340242ccce30a5a20e4354851f1016019c03292bf06c2219c42c885d062e12ec26c88770bfa21ac43789298b56417240dcce30a5a20e401b880b00d2019c011801510220d9c45888a50976231445485fd117a0fd445b83ff04264a82408c83919c6147c40588171022382c40d8813103e237e1f384d9255a401a427c06500c61dac8d0811f02b100de671852d006d20e641c880a806f202c01b8839a5824b12279c391122100de01b811f1016338c64884f3004600541fa851f01aa03440348063107217f470588f51262242425a83e709b2237c27887690f2a490c42786310d6e156c2bf88d99a12105478f483999c600dc08f8c9109e6147c41c892911fe324c4754839806e047c4058c9109e6008c00a83f500d2018c01088d911de238c47a83ff0c0646044088207107207bc743841b19a1236640584b519c6147c1f384f70ed21d8c3ca876d11b23f662d585ba926b136480348d992062364671851f09b2401c1f3880b095e035406880630b7649b49028935082a3f3c2bf8d0889e7338c28f88e9122e24941f385fd11f6246c26c90071fb213ca648c80b19c600dc08f851f097623a448b83e711f6136427987690ec61e543b685bb240a10549664037806e202c011801507ea3242968c92512722424649c4d9200e3f648d04037874a202c6498037101601a4033841508364b1c75d4037806e03b403480650046005411f806d0da21ccc1b7834b07ea105420d8dfca59f08fc75d4c9399264b3606a80d100c6008c00a858507ea3422649c80b01aa03440348063081a161468a4c9180d2324420a841b1b61324603480631926103464852cb9212180c2fe8ea89c1718042fe8e0aa59312ec44f52c7804600541fa52c580d2018c7a792c3882a34ba671cce3101601a403192c11a5210547a44e0b897620a2671c80b25821abc3528e0b083e338a705c8890826382a95fc6a525554a6642981f1116d4466293852311f53aa640988890426240a678c88d1236084c40b4ce380d201940318d291956144468a480b99e201a4033806500c64b044058d291956338c68a834b0a22400c444480b99e21abc67892c101aa030c35186a50d663aa4405860309a64afc94c88969017204c405881f07fe382a754c0d50186019c11f82471da6446475452c181aa03442c252bd843a1bc40a452a781aa030c2668fe51ecb035406184d30c5a1332764cf4f0b8a3d92678d2bd254e0354068806900ce018c2c292bf0c0633c47698ce31d9219cc7548247254933c695392bd01a203542c292bf0c06170c28f92c1247619cc2968cf0a58301a40318d231e8608fc95252bf8b86035406980c300d2019c26986571da63d0c2e28f60a57b4a9c35480d501a2030c0348063004600542968585257a4afc2698d231e86))) (q (q (ReplayFast.packedGroup 6 0x38c42c78e88a2a311241ed82fb060200b400e813f04e23efc042842926421fb48a8936fa24e01cc0ac515184e609c4133837d251e0c5c345822922a219d42fb90d0a2a317f49b189fb16722d2457984db0b5e1a5c31e9150a6db11241e682950ce2120a9b5c36316f94d5e7f28449003a09cc9ab5369871a26029b3cf7710994d5e35b935f08d6082415752fb9fca1124016837902ea03140d8935705f61124016801d027e0f6c1ec86b70d26118435190d10cea1aa497d5365871a26629b1c5ad0c221e9c9acc78d24d94d5e7f2935926ad4d860908ffaa6bf180c35b84610cf9267e4cf8bdd17c62efc5ea812126bb15c41f38db4a6af11249ab935b88c21ada9abc2af04e619f401681750362007409f820904b205627d0c4c51f410dce17f935708920f641ed86b708c219e433e917d06e61a4c2eb90d0a6b311ac35b535789824d56253867894c32f941b48a60a6a74c2c0af5351a17a0eea8dfd1bf0c214cde99b8844a69f0ffc2e3492b837a24aa9a6c121234136f61f38fcc937726ec6288c43189a048431c84bb1b794d2e20185faa59f148409081bd259e46829a4c51f0d5d4d1e7bb9332a68b25fc1c48b0aa68741f459953418c1e18dc99fc7a90fb61af299ec06302b14cee5a2897d164e2ccc4888185126d4ce61b18ba2a66f1e743d35335898a168a999c63923e94cc64bb83891605415e02e9056a65f0a4c1dc532da37e16f2995c38d070a26844cd83e724ad4ca61c68385133d4c7e98f87ed0b5a4c9e582838912f14c86990838d070a264a990c97107122bf298fc7ed0c221e9c3d2878d0f6a4c7c1c4926d12f14c7e5858853897619923f6c97d07122c223f2c7ed10a60e243f247ed871a0e143f6531d8a4a305297dc07302b54bc66198f4718314bae087813ea5c32d4c5a78b331e8f12ec7a352db85a61952962c1b9029d24a634b8928a5270adc9494711847e1c4292dc3e524b5475e07991d6a08f03bc823514d835a453289bc2c1226d408e15a9022a4ff12bc97d48d58c564b6a465c8cb11a91a0631b8680a1df06a493f40e781ce43ba8f8c0ff23e1427e07f909ea27f06ac89f453d89ba14f2134c2bd04d11f2e07787ca8f93123c3e447c7857e1f1a3e2c0610f89210e2ae8842a4431564975517f80ae4bc2827c1b525c1241e0da92c4903715a440d48518ac24882426c3931ff11f0e07d87c2900f01148274547836a151a309c05707e513ae403884d014d0a46309862709d60a44315838b10a124062068d82909b006c00e827b01b6110a422c5af0c21210e0b78550907b1ad441dc16f1067153c3488380900f031c064827b005e110a309c4eb0c260a423f1c4ad0f5b0b4c06e46138716184c403807d00ee1f8c3d688448fc7201c03e80770c5e1eb44994613927a18bc42644eb852201e403e917f120215b499084eb106614e448986130eb23ddc1c587e3109a05bc2b686b5120e065434c82a30d7e0efe1c883be8c2745fc03e88070d6a01dc3094833a2fe201c35a807d00ee1df43af8613a2d6116442184af263e169a275c901052218ac990856d22fe1ad403c807d07161f8c99387590ebe3ddc3bb87890a7221040b784eb1076137c2a98613239e0dfc41983911ff113ae8bf931d100e112c2759329108612e42c9852110794ca635a85a7032a03e492f5327a2fe4c74315880700fa01dc22d932707d220ea993c07d00ee201c22c84af22fe45ac42186b5264b14ac2d3531fa2fe201c295931f11e54c86990862b070a0e2c41a5321a2fe4c82991c52b0b3d4c861c288c0925b01f44838f6d12252406148917f100e2404421916b0eba1d643b38f770eee4c84992892d26461ad40b7854f0aa21a441be83810722184c83e8906925b1ad403c807d0c5624b447983e922b2244c0b7854f120e135c29084eea64b45fc403916b26421d643bb86b500f201f497593230c5646344895323871601e403e918d10814c868bf87e2a6330b6c1df47e3871a0e2c401862b0fc5240614886b50b4245fc403852b263213ac480531f80fa01dc25b83e308b21d743b38fcd120d240603e8077096e0f8c22c875d0ece3f34480531d925a2112275c51f100e01f403b83e908b61d743c68767067313dc277833909d54c66479862b071620ea496c62b1259210e491862b0716210a8c1c07d00ee460c98c517fa63245fc40351838f561d848c152eb82de4baa403c80711ae18c41c58844a63301f403d860e906f0c941ae482f83e216f2403c38b100e18ac3148836900f0e2c4178631100e213243ac66505b60f02417c8dd100f45a42d687a70f1a0cd42de42918522201c417931910ae18a4436887522d216b498e87a6a633201c417931910f20a4443683e500fa01dc25b84590eba1e3414585c0900f01f403b862b0c62201a98ec78d051616f298dc6990d754c6603e807726310a4603e8077052221e498cc6270c5a201e43a885710da1eb68b487ab0ec20f9422d4291852221d498d829110ea1e943da86370cc10a46314885710da0f9403b862910ae21b4148807d08b61d743c685bb0b561c74096471f8b56499a38ec6011fc10a46403829110ea18ac3149319105e21b442b871d03de1e341f285c085234c6c3d6871f26361e9c3c68291105e18c443688570b5a499a148c80700ee01ec148531ba2d221b298cc07700f618ac417829190da) (ReplayFast.packedGroup 6 0x13da4d6d3011307496422d485389364d52199c26704e24abc214833305fe4cec4d689830d6e155c7f1938b0c06214c5fa8c291e8e30ca429d15f071a1e9c4d789470f1a214a518c78d24cd260e4d6833326760bfc1338271255e10a435b85570a861fb47f189832716180c518838d139627547a3c4b524b528c65b783651461260e8af838d0f4e1eac3d4878d0ec21f6c9c98983134a1a6c31e9394935b4cec95789ad071a27424d6d33b255e3d1c1c689ac9e8f0ccc99d8267255e10a435b85430fda3f8c1c6898d139e0c647a384d9136d4cee1998271271e4cec9c85395877e1af29c8c42904ce2c9c8af87a70f1a16b49338b0ca6774abc9c886b70aae0bfc1dd839126754e4e1f4930108b607ac04382aea723099c2149362a71f10a419982ff271e3f8c5a4538f9696099c31e88450f521f6c1df91f4a71719f433b849b21a10cce957833326414d962fe936486674e2c1338271255e10a41b98385071a266c4ca89910d3216b48af84d90f4e1e743c6833326014e3617d867ca717099c13892af08524c8435b855706e64c9c8af87a70ece4d5c9c4838915f64e1c57f538992de25cc9c3c3e91f954e164b7897922a30fa48a8536187a6128c221533d9e263c342068f0884e3156c138883b03b709c40ed933d0d6e11ac15582ad05de0bec9899361222a03640d984491f8a4c7a88ac17522294d861bd837f06564d841045383864a0e841bd4fdd9fba398299ec2ff05520aac23582a490670dec0d9817483b709c42ad8833267a076a9c0c2ab055a0bec104533d802a4bac6afc0652679076e04282710866156c419817102e610dc85d8d5f27020aa415581db08ca0dec16c8678a70342ec01891e1813e0aaa2ffc5ff0411357e85d91e101b935766af8d63081a35729bec56508be126c28084e109be11229bdc49b09a54de635185faa6e7126c2cf44f38c7a13ca9b8c0d907454dbe2ba8c36a6c3006400e817501b211229aec3cd26554cde3d393318f1a49aa995c52d0a014ca6492857512114c7e00e8208a6070e145e0518b8046462a978c4d9178509c67c08270a4a71a6c1c986bca49715e4596518b81aa11228bbc77f0fba1aea7a8c4af0cbd3d1e2d78697266d3cde11b85c89da713d4764c76b0f2d38c64bd8389160d267e4cf89749b830e4c57b430189b61e9c3d587670efe0c02525c3a90cc127669c193448fdb0e649474301a2b205fc27842719fca0c0421486b70ac209c43f649bb8a4e462c73047ed86e64cac4dd4373a6521fb2138c373094e126c7f2830104e1274e93a8e6093871e944d8c7b50cbd26a625d865e89e715e47a844678d2e18e435d42718d6e1584133842904e2119c4d484f3071a4de2279c4f30d020e349b189be89e713cc62f89d31cc2136c293936093530e344d489aa905f16b4417485383e246d2279c5ad0c220e343d5936f1389119e2338b4126c62c82233d37308ce1a049b18b3888cf4d8c5a642718d6e119c235856104e609c47df842913623f8495b885304623d1c2798c35184230cc2b884bb1d923b4a279d2b724a6047c35986ad02ae1a549b883bd09e637024d8c4290d6e1584235885308ce3cdc3008f4714964c4c98189d91362492c8bb8c20936326c409089c2949726c4929811f077a0e444888a4b1c623122929c9d924970e344e149b1871a26c28bbc4bb0ae236ea4e1c9c313a215c425d83e71e513d1e1c689ca9e6f49343024dc198a2292c6248c4d171207c48bb485396962d145a98b27167a136c929877b0efa1e34364885305b6492c1574dab81fe0c4a4ddd331268a4dec340899f87122c021b9cfe5089200b400e813f079a0f6c18092db1f7e10a435b856108d611849be931f26ba4d9479b8373133e31ac61489cb18de18e40908dc0933f267c4ec92f1137615d46d58f4713a936ae09081bd1b554dc6131829304c14d9635185f0a6bb11241e692db0852180479b932906e53cde79b932ba6564c8279bd33126423cdc1c4937a93b331d461a8c6313b24d7298fd37d089200b400e83db07b209cc13882670852082415782db062603140ba9381064a4dc49b29331263e4c829b8c449003a00b409f83cd26e21fb29c1c38d070a26829c0c69306fa1a941d14f5187fe3d424ecc9d9024230d29bfd37f06d20d8c50a537f944a0d945b1537d8892008c1e082fd217a0e741de537b92ea1a044bf5379a6c6271a4d4c9a90d0226ca9bbc6370c7a31b29bac5710aea30429b9cb1f0d022ca272cc6370c7a2d421b9cb53169e2cf45a286390ae212ec7b043019fca0dcc18084c1094e1adc2b084670cf2396433a536f8efe398626d92529cb30bec14984a71f7e099c21485fd1cb20e14730536d89de145c20685929cc34dcc9904e59a6423cdc72c9363167225e45a08b2f169215c40de83ff1cc14d5e293852316593cde5808b09160a2c0c583857107ce18f479b52fb89b63f7c8ac51bfa4a63f7e7ef84eea2a316b48df85ba988315e46204e59967a25f45a28b4b0ae206f41f38e589f43015c1fa43019fca0dcc97d9357052a3e849b684610892021417d8301005a007409f827122a24dbc224802d003a04fc1e6928f26e2099c2149365870a4d949ba85ad0c220e343d58997132a1dfc7b6537594420d945af5373a6ca4dcc1c68e3112894dce1c6899aa6e3267c1b48363142538c61f381f11d16)) (q (ReplayFast.packedGroup 6 0xf3418288d8980b09c43f68fbf08521adc7308445088e032424d84a710a600741ed83cd05f623669b28073180a30341f388d90af2410246cc8d91e5130366338c0d0ae248da62ec4b51e51315e5a58b4516323d1c5a74c0598ba315c6028f4718c12eb61c58ad693071aec4c1859293a72b3c1c58b3c927f149c91147ed82fe09c47df8429175a1fb499a9327060249a4222844701b603642538853005e00b41ed9365060a09ec0ba893f07021a2c357851f13a616b42de878f0f2e1e8c3b593a727124ecc26d895e93a726fc79689ce8fdb1fb47c0935b08523a642d689d3205219d484b84a7277140a62d68603127e4ec42de878f26be257a4e9c97712ea274c9da4e99a72225e23f6cfbf0852111422380db0936129c2ff802f003a0f6c1e69365041609ec88a87ed0b5a0e2c55683e90b761e3c3cb87a30ec24e8422a84b515a92ab65538f2d15591fb69e18c5b1e5a1fb456d8c6503da12d42b88e989e5b136c2d7863d0d2e4e8481487a70fae1e7492d86bc975b05fc13884290d6e3984222844701b6036424d84a7005a45c45d68563270a20f41339363070a266a730c56903b52eb67df8429088a111c24d84a707b60f348b89365222a3cb42d68bad07d20e142dd878f0f2e1e8c3b093a108aa12d45ed4bada78a4d64730838517594d669ac877aa78b0e145d54f2da786316c796838517b13cb6730877d0f520e149d08be098b7314c7968c5aa78730046048c0b0ae21a5c81487d7278144567b091150f1e49b288ac7770f4644527b0cb41162a2ce45a48571096a18f47b0533589364cd24abc38b12ad257e1c5895e9f430f347d05385907a099c9c250298b5e136c3bc87a50f8245648148844a75f4ebc58153c18c7a1a5c35d4f2d8c7a0f8c25a8f2ca77b0e2c5644acb87162b2a9c7c225271d4ece1f48a3194621da42774a9b87162a6a9d7c38714e94ea6580838714e54e961c2838b1531496e1c8831706f505fe92d817f274926ee21489baa6bf1ddc7305335898a11124ddcacf13762b5a993c5ff1efa111292dc27102ee076c222849b094e45c40bf8372a053099c92d499f860a4d7a3f6c6790cea0c149d743018ac24cd20c0c32507024e0c0ba417f871a05dc138842902fe076c18085ad071e1adc23081812742182c9d98a78860309c40bf8177133d05fe0bb8fbf010a10a4222844701b6036424d84a7005a00741ed8175027e05fc8b887ed1fae0e44814417f82ee11140648447003a02941e6802d01b2036c214817f264d06061c78a730f560c043bf851f03024e6e2b093a8a4b7058c8e0c3170701267e0ed939a830329cc7308a7482ff05fc133883c82ff05dc8af87ab133e0e243bf915915f605fc0c083e91a8520f60ba883ca22b4e8459d8e61168520f688a837e85130e2c55d4271a38209c4317862d107a0a2492d862f12b5496e1c691c184e218bc316883d05124136537838f12e12566133915e851309c4316862f107a0a249ca862f27490a26144838b051209c4317862d107a3f8c4ac4963a4b61e5a4acc62f0852258c2d6895907d20e348e08964935b0c948e783990d4a3f441ae49598c5a18bc1c6895892c718bc1c68962851309c4317862d107a10a482693bb277a0fa4147915f05120a144d6428f87d20a3a9dfc01b210d47068e093a0a77b18b41c7896ea7770e3c4bc504d84e218bc316842914ee29b41f48fe3209949562ba86ba907b1ad4275883ca09b18bc53b85ad209a4952362c3190d3e1b129a7c5af0c7a4d3a9dccfe10cb1425e84b867ca137426c33e536d8f161dd43b5869909b215d49b653b78eda0d2428c454b8a961a4a9dad3a10c1625ec9d9c6350bfa19d29d8c5ad0bfa16f44e4878f0f464e82138cfe504e14ebe2fe8a5ea75b3f541e053ab8d4a4e8a9d4c4c50b3d4e7e7e88836a5e7116c92c85be94631e549354983895e18d433a4271946220ec1388983273e256c4b84983946220ec138939f13064bcc9c953a7a7422692979c271146220ec9cf898326c20e2c4b192f3070a1adc4ab8543239e4e9c1c0837f12aa1f5c34783910d361af431a863d26ca25929d3c79124d5260e4a9842912fa25bc4bc83e90b5a4e142dd8289130520ee2ae883aa73f09c49cf93a5871a4e2a93ec3d924f94e7e1c6939e8bff03242ff53a38c061ab29d0c5af0c7a182a9cfca3126c209c421486b70a860dfc1c083910d1e0c94814d39b0b5a0e3c534869b205218d431e936514f14e7607f830aa05340a435e539b871e29da9cbc38f071229aa275c4eb22a305bc0ca4a3184e245449cb8a31255e256e1c5895aa7330e141c58a949463099c2148b0d164e2c8c2d6915f14621e9a9cbc38d04e24544998c38f14dd45461388267085245449579395255e4cc44b7895312f20fa48af828f8f4e1eac3c6876126020a3c22d539592fa4e4e1c58966a6634e448af838b0f4e4bcc99853918716258a8a8c27104ce10a41c69150a71f1a9c41b5151a2a24e2e1c78a7aa2a30e3c53b915114d94e061c58aa0a6ab135c27850098aae1ada2ffc0db0936129c42990090ce90cce02780a484e309c495783330d6e150c1bf838106560c949c093550bfe0e8a9c0c0c501b2110c00e80a527014d5606380db05de110c155801d014917fe17f885305520aac221804f005e029406380f922e219f42ff8658a67703e4052525b8ed6) (q (ReplayFast.packedGroup 6 0x18dc929539191b6031492f48db8702236c1be538986d228da9c2c7990f654e0631b869b0d754df62528442a6df0f8c7e6536ba37a4cc2917c1d9245d470613391c0a6cb006c1fb520f89b6483a9b1c32b06f54d7e0658c4e84e309c49aec4a50b094d6e031806502bd09de918837a83d300840f4827701b94d66040802717e94cde031806704c54cd62b38133236314b48d8533194da0e1c57d532794e20e1c57f531b8aea15c459552d593de0e1c4ed525ba0fa2cd278aca7d070e2c2a727d1d502b1392e040808306fd162e2c58f150b22393a2c5c58d0b16392a91bce4d1e26163c78b523186560cb4018522f858e09ea54dc385153546fe1e68442a37b10ac34047ed8ace1fb2819c5252065445625e903ca0831a8c8074fd7826606627d2c57517853d862bc931a9d3312ac2014c4f81ae06ec7eb4bad86c62dd2572d02920fa2b94627453b82c614ea3f6c52d0fd92b9631b860b0cfe1af24ddc6010d59212e3008fa488d3047c0c94289860211a45d6828910963a641ec83cd231e1114572849b07162b745578acf09720fa42b88f28909711a41448569071620bc42589bb02de20ec219854f1fa61a441be839d23d926ee1c585690d6e26ec236811f25a93d0e351856902de20ec21b84330a9e3f4496d868d26953cb626d91be9d33111c2ae84eb10752b961c58ae49d1f0c943528f2c9d0f3744743841b081a3342743cdd50a2a3a3a6e8ce870a2a374262ec3ff1251259e1cc83bc88d30c042348633071a0e2c35b856712cd11a662e8469222d31762b2932b0d12403a62bc3cd088d2ade28b87710ef513ce15c9020860305fc1389115060213cc1388ab7088e0f6c22284a71f7e10a49b28c568a0f29ec1c38b0889e72adc2798271088a129c24d8e99088e0f341ec830102fe141c1b949e39e523d0c2088d2289e72adc180827102fe4104279482f870a4e023f6c1330a1113ce1c69392860305fc180855f0a52167c24d937d266a110c26f83cd0fbd0c060bf82711f7e278c2228447094e0f6c1e6936518ba159c24d84a7085213cc180849b094e10a48de87ed1d320e141c6899d105e26523f6c38b085248bc3f644f39ec213cc8c58c0d23870e344e74c5d84e205fc4f1844707b24d72180d1c3060215c46068b1707ca3172917cc0d0ae215d41c58abc89e730fc63284f318a5488e1c58a9ea31715c49b7427182fe462c2968270a3872d0c4178b2ca37b0e344da882f1391462e0bf8559220d45c61c9907c93cf07cc0f889e6a22b157c99a9322a12f18bc89e5041888e0f641e685069e5b4e7c1bd45b58d4e16d43494e7181ee028a730ca79071e25ea0c0c3250302043c1c04c2f960e0e1c53c4bf587020df4168827a95730e349c845078ace04cc2834ab782fe278e3169116933f15e461f4957a62620f24a9c68f06f520be34c85ad0c7a4e841ff87a70f26171a138c55909be09c233dc52b238517fe4ab895284e314048d583cd2379076e2ac86b682ff278c316817f0cf62c9c1388f8103b617fc4d6899f16fa0d9451f45ff977e17fc22483d907b620ba4f1c17f0cf62fd44f18abb164e09c422383cd07b60f6400e802f088a129c06d8fbf185e082c0f98fdd26ca2df4619823106c62efc12f8a3f07ca2ae24f1c27102fe19ec22383db07b21114253849b164e18bc8b88bbf105f3f749b5467b9cc219ec316817f04e2462c7df8085156e39c435b8461105e17f433a9097094e112401783db13c520be316899f085220ba738c67b0c5a3e040bf93209cc319ec3168e610d6d2ade33d862d1f0205fc4b881db266119ee0bf82711f7e10a42228447094e0f6c9b28f2d0cf62ada12fc603060a097a33dcfbf088a111c25383db26ca126c74c84291ce219ec182882e9ce31114253849b1d323efc22383db26ca10a4301882e9573084c738482f95724e843d3878d071620ba55cc38b157140a631e93a1204e47d2796c271088a111c1ec83db094e3efc9b2817f08523cb49cc8b1f164a2c742bc8c0c9e5b3f742539365085218bc35b8ab71e5a158c9904f2d9e5a0d8c5d38bbd17763d1c5dc4fdd864a1a943494ab796462c3459293a107ca4cda4f1c27b239e19f41828309210e278c34585f693c7037413d839d06f520be55b882f13c53cb65bd8b7516ee15c46064e998c5e45c2746c36316ed316e1c38a6e981b4e8481393c0980b0c649184ac989b22ab61f38a3093ab48bc3cb49d18ac605d41c049a783e607c44ef4953a72e254c1c3896c92af0e141c6895691b3063415647ed871a25920bfc27102fe18b4222849b0d6a168c0bf862f04e218b4222844707b6129c7df842926ca1fb462b88d9134e0e2c56b8f4715c1269e1c58aae91b30e2c56e47ed84e205fc316844707b611142538fbf26ca18bc06d802f04f60f3424d8429222a1fb42d689a7135a23641c589d109b63cb45468ad506321a6c7ee49d195923d1c56649a7a74a3cb41c58385153d23661c58aac8fdb4f0c62d8f2d07162b6a180cb11166e3d1c59d417f84e2236499a87ed02fe3efc6029327060226b49348445088e25f44b389d1134e129c429802f003a0f6c1e681f307d20c14843820b26ca3a1c7468e710b8a2752602c27111b24cd43f686b71cc2158c22284a722e20dca46cc2710fda05fc60293951f02111424d8fbf0852111422380c9094e17fc429801d07b6) (ReplayFast.packedGroup 6 0x1a4426f837d07022fd41c8801b0d5e1ab41e081950326147c33791f708da047c421856d0d7e1f5c3ee87650f1613c42c984bb18610a2604b89ad051215f42758ff70eae15c428383bd072220bc3eb87650ef211a41c58aaf158a2a3c34c84dd06321f042d58ae10d46403c3578abb0a3e1b02234cb33163211a42b38b270a421b061f492d08a0f141c19a8507071615c44d686c1060240341028e9508562a041b289e08a0f0ef41c88571135a4cfc35f87d70ef21e9472c8507201a26a4538922b14d926a60f7828513e210ac8af475789d63fdc04b89ad0ad21d5c2b883bd07820e4441787d70ef211a41c58ac5151e1a6426e908f0632058c3e08fd30b5644bc38e8ae088d32ccc84781631fda11a23abc569220e13ac7fb8097135a15c41de83910d820cd4283d33f0d7e1f6c36491bd14fa07bc1428a010e3a141a360c3bd072215c42d689ad1cb20e2c3608ac715221d5c34c84dd0632482a360c63713521b0272cc3bd072215c44d6933f154e1afa5c9d20b27012b3631b86bb154f41b4909482fa0fa3fe45c44757a0fa3fe45c544eb8512025c4d68ff709d6274c2d6882f0eae2a4c553856717260e2c55e8a870d320c647f18acd27821f5c9f087c0972729cc7f18b3b27821f5c3c89217201a27da553c4eb077a40341c88b930fae1e443b28e5907162a9c55989e503e24c0272ccb2b163e2c446e0c521270d2e4e83e8ff917012a4e2b49106905f13ac31b882f13531f6c36489a8905f4e045c94757967e0e2c56844eb8eae0e2c98d4289812e05bc2ae93df0d6e135c346869109be4d641c0837d17ea0e74010828909d618462c280c924bd0a261ce83911fa2099c0b793a10aba26b47e9910723da10cc421856d1f5212a49bc850708d20e2c5628a8f05122b8434c83190fae16ac3e0446996662c9c23489108a0f079431b863d1cb20e2c57141e595ca409c36040979b8207944178ff7012e18445498571070a0e1c28393271e2a10ac6068f6d14f21dfc3bc86ab0fba1e1428f8aa1a0fa0eac2ca4a93a66218462b88a930c222a5c5518aa1085630347b68a9f0ef21aac3c2851f247118461c58507264e16b4215869909ba3db43bd877d0efe1e743d487dd062e18448e9907c95272a4c1c58afa812f3fdc04b92e124b545de12686ac905f079404b8ff722ee4cb41c3936b105e29ea9b5c38526d54cb604b81e51fee45dc970c38727b546f631b89a8a2ef496c8bb91bd07162c2292dd2e1153146f61c5936aa2ef2a4c8de8aa0851716b4330828105164cb457241e583ca058c2b49107012e3fdc8bb925b070a3c529f0c4d7235d496e7fb83870eae4f6c92d838514e14f6e1c28a7297272e4c61d8b810c6e3a3c1c886c097271a6483e86bb072218dc7478b92a2ef45dc814d029161545de7d293db152e2a648bb8aa0a7b73e94970838b264e141c8bbc699211e18dc8bb52e187162c0292dc699211e1dfc3ee884d20fa1aec1c886371d1e2a3a8e0c5710aea30f20f2c1e51b833fdc3d3c7a71b813c0e34c869b17093706582838714ed079604b85691b820c943528fed03c9370604b857d1b8215a48838f0307220df418b83851f4a0e2c53f8a9715462a64550869b27b53c0e04b857d1b8215a488383851e051d5e2b887569e0740a44178fa50b5a18dc36087d70fb21e94572826707020c5c1c58a7f152e2a6434d84dd0f3937067fb8569220e4c6c6e083250d4a3a3c0f283910fda141c1ef926b0f1e3ddc92d86370d8137067fb931b0ad2441c970839106fa0dfc18b832b04f60b1c16993e11b8247041c98f02a7c34cfc5808b0915ce2c2c57f93db8b5a4e0426e920aa5c33fdc98d8569220e141c970838723814cfe34c869b15d947062d68a7314d229f4538869b23822132970c5ad16022b9c5858aff0d363fe48e0c63709ba1f5c3d287c123822b928d7c1330a5a140a814c38b15453e962b88fa49e072be431b82e11e053d0e99f8ae58b5a18323d3c38507162a72144d07d158e4ccc5614097812e05fe2ae816f27be1a445fa8381003613ac9af85850192029c0ca40978aba05bc9ee86890d220e047e8809726be236c8d7836102a6064a04bc16f27ba1a4426f855d1fee025c1be83910702099c26b8551085205fc7a184332612134c0c9811f05121e9c572852720511e9e2ae816f0aa2047c214915f0f4e1d9c970852709e14b869cc93da95cb40a427887690ec61ea47bb8ae4a05340a461642899f560a2497044eb8aba05bc2758550a7bf15740b7918f0aa64d7c9ae53db964e40a45924c4f8aba05bc9ac88db189e4f6a9eec16f22a6463c219935f0b094f6e2a8846d03294f661b18b94a7af493c3325191897646429eac4bb24ca26c29e9c52707ce136c51853d18426172293ad2750c154f3e27a8ec924d54f360f58fb092b310ac1f492d125f61da40b187a912b20e029e5c52715594f261b18b72a6630e1499844e9953207bc50e41e597ea0e04015802f09d207929e3c3e925a24f1676485c0a72f0fa498087970ed613bc26c939688ab12dc22a51ada35a1df29e1c6a10a314ee60648584a76b1ef42c953b381b213429d8c7b70cc1260e3c287d713054e9e2528444a74b126c22253a1863e3f0c7d8539f8a4e464e8c98fcca72f2f0c1c38abc9fe30f8c25a85271fe24b424c1c6990aea260a9cac57508cd1ef63c587bca727))))) (q (q (q (ReplayFast.packedGroup 6 0x19da193c6a7064e1a4a5d8c1190d252eb67a792c31ebd2b86190832300610c9e1938ae0972706e40af4b3b89421332570c32900612b7624f84cc95b332b428a8d1691d7017c4754ad7896a165a55dd37515752b46293852516392b3e26e8579200d2b2e0ab8190959302849144ac582620d0a55fc69106b92af61d683af1c852aee60985791839044e61585231889044608881130d252ace2b49142955f15742a64aab89764e7a54cc5711fe1141e1c9850687c30e6c888409d8c6e1f4a009c013012e158c28f85a107c2169c25f84c70b0e05bc0ca809d08ea4a024d8c4c50b4d25669e48b1c8c1b118c35b415ba3aa056a1f5d16f22e507966ff8ca3082a37f2009c0970ac6004c0f286b707d618cc30680970ac6169c33883c087d726c404b85630d6e169c2d0847107c2140426f83ea908347540c941e58026025c2b1860d10820792261c16f0aa5079600981e51526256430680970ac616842d383e10986161a4e9c5630d6d256604b84df02de2fd4017895887d7158c1f588be83cb183441f860d2006025c2b186b70c1a18cc0f288bf02de059c1f549b18a56025a4acc5632442458c2a94843818e03141d141e5812e158c46d935f03c921063489186907f1a2c357460d812e14ac00945378796101a219c39126310a1616583a284e3183419e41e789b64bc20f2c1e70329004e0f2801283cf158c35b847524d1079604b868b1ee5074e1b18b7e82ff1e444d840138026025c2b186b70c6605fc0e9816702de158c478852f0b0e130c2d341d3812e158c35b935906fa2fd492f839d004203249d6417f83ce058c0b7817f1fee274c14281d317960e1c56241d389b615e429b877b0ece4b441f49331176105fe0f3816f012e158c35b86331fee05fc0e981e512b24cc45d441e5976a2c741b18b7327560da451a41d383ce058c26e857903a609c40f28e8e84e315e426e82710a6e1dfc3ee884d070e2a0a138c27115f905fe0bf8c11157a2fe459581f3272d05fe2d680970ac61adc3198433107e4eac420817e907f136434c883f10830e149d4483f97562d6c6028b0088672edc58f8bad27564e220f3c0970ac61adc5fa83812722079c7ba8fdc87c3059c9af4013812e004c29883e102ce158c478852f07d7161c25f85a687c3025c2b186b7032a11d41d0c52f0b4d0c6e3cf8772850b2efc1c38aba83a70f9c7ef853682131a642bc84dd21061aea009c0970ac6441c009810906361a5435181d3187630846318c6107ce0ffc2d58639234e1e6c2e341d383a60a145648c3c850b0a1455741d383a62aca18dcf73012d074e1428c22821305bc1be839b073a10ca009c0970ac6441c4218aab068a3a3c1c8839f074210cc54c8013070e2b3a009c5ad070e20fc4208abd15a218dc34c84d90d7a1f5c3b287a50f8213bc2788ae5070a0fac1f0810903a60c6c0094aaf95922af2555c0970ac6441c35b8c4f15320e1404b8563220e2a641c38ff714e52a665eb8bd5050a2a62421c0970ac61adc8838aab1d1e0e7c1d08433184630841428ab288674d6404b816f17ea3f4c01080dd086615ec4214aab989e2acc1c38bb684e32e9c5df8b57176a3de42d6827095530f9c9214a9b898e12fc06e4a81872620ba536c3491ff127862d992e88b6b16d401849ad805e081a3cecfbb0a311846842907c8c1b07dc0ff8030850b18dc14245078ae2483c8408ff8851718dc9c090270c190a1614587b50f221e94909828515c913a6079865d0572407a138c5070ef505fe5d58bc309d20fa426c89d52601025e04b817f04e24cd461242718f3a26b40b78611274209c24d6c17f012e2b4c4d6838b168126b60bf809718a61e749d08c3f02c626a6842882e8c23025c0bf8569220e31a43ce89ad172e319c0b793a116821a6c31b831902de3f4c6338917187e4f7426c86890d1a1a441be838107220e747e891ed0d7a10cc3eb88430f8212a425685af0bf63192236c36914b10a3e91a87b282ff025c0bf8ad71fee0e2c5a242718aba1adc138863283cb0e44417417f82fe025c3ce81e51fee26a41478abf07162cb2147c9ad0b5a13742bc846d266a0a3a236c4dd07162aa4544842b0a0e44c2147ca7516262c8421583e90a6a0a3c3bd915f0f1a0a148f741e5812e05fc3ce89ad0ad2441c7fb85ad135211b453a8b2d168e27842bc8637050a18440f2446d87162afc544846d15b127865968b47267e15e456649a9a77a2cda417c69909ba15e484186be8f3b025c7fb875795364eba236c69909ba15e423646c18af214f4840884c83cb2bc49c08b4682ff15740b7809702fe4e8435b827127be18cc34686911fa64d641be838117ea0e441ce839b04ce3f4401080dd0866210c2b684ad09524de49bb81e482ff05fc04b8a9a82ff15740b7809727be05fc348910706fa0e041c882671fee2cb45a386990c6e3d0a308d02715c909c60b793df0d220df41ce855d0d6e09c454986111085141e18c86a10f3913ae7f18b3a88db0c645c944698a4e4642144c7510f2d025e04b89ad05123fdc7818469231611b41e083bd05960e4435f87d70eca1de4275838b15ba2b0454584dd211e3db418c816308561f0455585af0ad2441c7e98adb0e3a0c3a275cb2f1696423c7b6816308562c542b48193023e04cc8d08b2288db2b2c59c4469812e26b4781816f0aba4f7c35b84d70d12) (ReplayFast.packedGroup 6 0x46f26adc07b00f2356a38bc1cf04fe1c5a1e8cd3f1a720f4469e51bd805a0fca8dcc0fb0781422e0cf908b2059408603d82b304fe40828d7c03f011923a61a588e8a323014481f80a6a30f18ac4e9517b86ce0d9458150ed81e243b22c5c58b246d45b60ef82cf0451458e10290d5063a014c19f514f801600441065135893212342c951198c5e0aa2864c43b22a542b616b822e9c1715ec9b9854c939b0f849a89172939715bc2ca43f780ae0fdc10549c995c200c4094833e93471a342a7855307b64df24b0c63702fe484a3a8c4b707ca109632f924f0b75097e4a6899904be1d44856900d139a272431c8e0b05b60bdc4b090c9134618a44e389cb084a4c5a864c9c91c160b6c31c89c70b5619843da879124cd382e1dd839126661f6c70589c6a15b1c744a64f658d160cf2212c791242607cc2124ecd938610cc31c92f723693abe89783471385097e12f875112993a1e8a785c69c8b16c48a48fab0bf51d464cc900d139a1c744e481eb0c72271c1e091b505b64bda12fc99904be2532212cfb112ed0d761c8820f06b90efe3cf87da84bf271c38e89c90d2e16ac1df89cd060a180c33e825f0d66099425787a10a3e01ac3a889b507fe10921dfc71d139216ac34b8639077e0b6c17b866112c21ed43db87b30f221e4c7bb91b50b924ccc0f9834712ee44a44c543bf8e3a272470587db077e4cca705c6390b561e543cf85cf8d9216ec494840d0cbd097e38e89c9060a180c12f8677041e18d42e783ff1369382621f854c938724ec999460b9386182a6fdc0571839379e1d986608b0317842c04de3869644d26ecc0fd00c606ec864444381060b3c06e40a98936119405480a5003a013c46a84429abf06b48564add81fa166c56e4cf18c324b6a572ce451c8214546e2486b8426173242ec7650e991fd62d89142827f21ac48b885d15ca22a443589170d5a357c01b88f7062e4d6c06a80d10b0a047c42e851f003e0054296813f11c6157435b83c10cde0b6c48484bb0cca1fd43da4ae580ce01941b1888906c21a4440b4917922e0c5a3fac7f50eca4d523fac38d0fe9205e40b8fdc924b147c9ad4921862e00dc2ba88a88feb463c3fa491b8852187228bc4d90a2d245e2ba803691d30d24757486b91d200dc48b86a911ee01a443586b71eca4b1c70591fd24fe1044795486b80d213e42ad92a71c1621ac93f8f2a91ef0c5c2ba857111ed245e35280d100c64d4a47dc06900ce01946fd8dd90b8a37ca474c689062e0354068858511d21ad401b85750ae223dc2a692cd265523a618b80370aea15c40ed88f6911b0d241a38de290cf048427b481780ce0194395c68f0d0e0d82289d1610b950c5e18b851311f50c5e18b806900ce01946ee89211bc9144e18b803700d2019c28a850f1d8e14b4474806900ce008c00a891707ea4a8218bc03710ce205c033806515ca33c444686a527564adc1b089250c020c5c48d89170b5623ec34e83ff0a261cac3cf892899e30d2c572cde710ce205c67892b7111a019c031826301aa034c06880c300ca0d1c57284d3060a0e8c6fc4ae599e201a40318023002a1ebc5728c929bcf33c403480651c1933c6433881701aa030c034806500c6008c00a86031242134c7038ca50836107c6fe8e0915cb14b41fa492190ce205c300891b07fe23ea433c23300d2019c572888d06ca219c47d89210d161a8c7f4891b19e223a41ff92a922321aa4763492195ca23ec490823300d2019c01180150d5a403c2fe88e907ea246c67892a3122d2b9601b823300d20194011801500424afc80188670412245c0f8852d11f623a41fa83e71ba1099e1338ae492433b344338de7124208cc034806500c6008c00a8021006e1a8c7f0900f122e082447d81f124760fd47434ecd9bce3f844908de70bae245c034806700ca018c01180152556223401b900f24760fd447d88e907ce07941a585151d75379e49080d501a6195a490c92500d2019c0328de726f21a8c48b868f0b621abc1b0892111f622341b288670a5a0cfc474811f09b20f9c9e74de7806e01a40338065123618e48b68de722c63b328b6c03700d20194031823f195e34648b1c51511f5457e8a1827512a5450e315917aa2634014104512f8d2e45b2888c2b923ad408e1a59022982715b46094e7b8c4e39ea559c0a11565130e2ae84c2a137159c8d750378ab240da3a3c6a51ee511f602e874688f711f435a847aa1270d1c97a50838e1e1b440368005042d409e03c881087e301541f84fed83f63ec2295c52b0b413f7e0de85949fa7426c33a4f798ae23fe27bad1cf07324cba7a7c8cb1a553cee0a583609c9b1a24345811c81eb03d40534abd957a3bbc1db8e4c9c9f393c0c845eb8bd61a4a78ac4db09e93c0e24d84cc9dcb0c748f34e7f826646ca73dc6450c3d36360408083070130760428c1c9b0b06ec1be4d759aea3b946c682871cfd35d66ba827f051a36126bacd75050639ea74ac5511d1f127c2c2430b818203341854e598b0a1542610c0db1841318e16382cd0c3d318606b9092989f0b2c1854c2181920c2a073c04101cd080e0158202983b0f340184c1389223cea135c60904d530461ec8440898b13148dc4c05a6ba154a5fac2d90cb12f5628a8810955f2d6c2b88b5c82db1574273816d155e4df42a94aaf8aba2abc2a7844302da3eba59dc67d1676)) (q (ReplayFast.packedGroup 6 0x91c035810102c2037c06392e323ee00cc0028d3927e64a4469d81d7049a44c411442bd80f60af4832470d8c0e0f42058c70d18ee02c46a593df082e35129efc48508121c34a0e8d4918ee4f7c6a884932842351a058c70d18ee12140588d4909123514a11d0e927df106c6a140b18e1a31dc05880bd090a05343698d45092a4fbc6a646d3868a43a488184031a86170c353913900760d4c69d823f0da51c360aa870ca84350846a6806b090a05349f78160a84312549fa50bf856a0aec69f90bf1a79507e25093ee8e1b50746a4870d1a820d441ac941f1a8a125c9f182d91aa1507e89c8f84a83b12242438d4528373eac6a3470d8e1a3ece07e81608e1b058469b814b029a01941a280bb090a0ebca0c8d45091e125424b8d471a9a354404280dd05ae0b4c1668d3b1a7a34fc0e8823b1f661c340bb89071a6950667c29103003a212c03951e9879e47a28a9c06723ee01b469c803303ae00ec01883cf1a850ba6030848700fa03c420684131a86352c02590e11a7e483ca0b873f0dfe1c84a0684bb076e0bac174823b048209f469d91531a71505e0cf941582aa34caa09c3551a75502ea058d4ca82301f46a7840d1a86438469f920f1a6e03c4244806103461cfca08520f85620acc15a82b91a7a34ec6a881df04a6483aa08cd370b1e068c2068d431a9e438469f80f1281f1bfca06c3b7038d502e28a850d1a6650260aa8d4aa80f14543e75405829e34ca8ecd1d9019200bc20594038bc2353a9f1c49527c63532a00c4131a914f269e48d3b2802105c63b5401882635249ffc40f1a8640549fec2531a9d4f2615a834b260e1c3c7da93c91a6d4fee2078d42a52b4a5403953bf849e4efc03952e984ea0c0425292e8a7f310346a153d7a7ae35029facfab1a89449e45b8d3d01064fd463b83a5076e34fc16580fb27f234d403c8f93041a0d2c0e68d331a72449c12a829318414fe645b93f786ee34f245bc07b116d4fd602f93eaa7e7066c0d18d4d27e3127c9f7c59b0b094fae00083471a824fac03d807927db34f41bb8d34a7d71cfc10686cb000a4b8a9f4c07b00fa34f46a3849b23d9000610d8f93208a000499553e7a1c6353a9f2c235047a353c69c8c771f7a438c6a44fbd8476105463b82c30b8a104c6a581551a6e34cc1db834b22223ef410d51bf88be46fa886c1bb093e018c07e91ed05b23ea40428d4f0cce443426786290ca94f8e24784891a8e35240428dd8a7c318b433b41a7835e069c6a685491a694f7e2ec8d4ea047408c69950b3a16634ca8a9c24b21a90ff603c8163036e01948a98c7702aa352c69b8413081e06746a48d431a9e03f48719015093e43848f68d390466094c69f8d3d04fe34ec15a80ef208e22c41fe8720a2a706dc20b8411082a352c6a18d49093e166c962857f003200b408c83f308be454a8a0c489092e35246a88fa90c2a13248a053dd9f2e4f6e11b8d38a7af1ae46a652298d72350290dc5c5078a125c200505ba0b60ec40d092288baf175c90d53d1812a0662683d3d11a0e105479353d1881a10446904651845e194413253cf805e102a9e4c19f0a22051a9dec01d08154ebe24c873ea743012c0395397879a0fd275ace77048a3392446c88d1d694e461c081b306f54e265788a8903e62e5a9bbc68f0c2e0e027fdc4db1ff614d29bac583019603729b9c9ef134e2882482c90525a14dae20a840d1a154d7e297857ca4eb006c01783f4a44f233425a88ff07ca3caa90cc085010643da889d2190106363404b868f1cf6489a38bc07f0106444a079c0f30e2d396621592750a69032e06780cb010a020472c510b8c56442a9acc68b0d1e17c2951c0cf019a021403f80830102483480692a307820bdc90a8096a6ab0334065808301024c041d1837ea6a316142ab8552a67f055c19f512181824482980c3251b19489e06780cd010a020c91351a9810602048d447438f8a1d0c8775257852a0b2c1c081b301b9120e241847f07be10a492b40a584ea235415680f70149168e7d88ff300a64c022bdc57b0b4541ce83981c8a663163c0d181c6a65f12ec59a50a1a1420baa569c1cd047208624f3c9f9168207bc53a41ed93ce2b4c0f68a58a4b3117492c85c088cb119407c849b099d4cb613a91cea6571b2c03653258daa023298cc1bb0b414c5e4038160954f2a9c1fc53098c5616c430f530184ea09e410352f58aca437a978c69f27a142b685693150ced0d3e17c82ae83c717ec0f1834f0d25078e16a81e2a5d30f642a28448a5c309cc1c050cd80364332190c32106794b36122824725874f5c2e04d85836a3612955c05b00ba018465252a9834a067464c41c58b1e0712951c6b5032947f68fb824323f91e7634c879d0d7d4a8626c869920fa15d4290879ca503155c2b1817481eb1ad41554045808a03d2934c2970619497e02a8500a4b73f2c7edc4d91fb5152e2a583809cf716c473d524f8cd24c22817c639205d2afe3448abe9d570b541144e819d0208dc1208eaa9d033a0411d8e76a477180c35952398a521ac291bcd43081e351291ac02d029d47de01c91f6a4570b6432a5229838a1c1439343fd80c20ff439f520f8bb608aa905c53102e947f685082e4a0e741cc03651f7848601b2338c6b708e219c28f7c705038d19c633880ff099d479e06280d9099d46fe24d91bea3af157c99251bd8032) (ReplayFast.packedGroup 6 0x66c05f86e31f6a40ac89f91231a6544fe0a68d3b036e35041a39306a2471c9c63b90e31a72053469d805f033623ac8f581b328a63502475c14d1a76066c8914727829a34ec3938d41036e06cc6998d3511d63ed487948eb9a9e1c9c6a081bb1a9a06cc69b80e911d635148418d3500f2053469d805f03361b448518d39227e02fa841c499092235448418d46a27f053469d80d705760ad489f48eb8e4e35040d98d3500f234dc07481bb1a9a06dc69991eb1a9e053469d819b01ae125428a929911d62f547da8d3f05761b4469e90a3213e34e2393cd4f029a34ec0cd80d9018a0b049028d33036206e469a8d4d1a6e01e407487271a7e19cc1d792950dfe071c2c484d2a52b053469d805f033647ec39f8d47093212546a88d4521070f4c9734727a40a34cc69b80e9036234d403c81b91a9a353c0a68d3b03360364062823d07621c9c0e3858909a6053469d82c100be066c32d86670f9635449d787208e4f48146998d3701d206c469a8079037235340a68d3b0582017c0cd86ff0e0a1cfc84184950b861c9c6a25205829a34ec160819b1a6e03a4388513f9a7a34fc84fc293213d376633584d28e4f124495e414d9bb2066c0a68d3f049e31dc393946300b6517c6a08d4d0da21b3c3828d3701d20ebc0e3942b233216246998d49036234d403c90ab0cd63544995849920c942ae06c80c509a505360a6905381de34da393cdd9036e5174699414d829a16361db8d36829b519c3758dd90336414c39287270d9e1c14a2f8c77049634dc69c81c70b1a05346a2458da40a3504855858d1a9942ae0dc81b51a6647ac89f458d9a6e16346a58735282905366ec814d215617b46a8945d27ad42ae06c80d7279e08c2829c2db029a3764829946128d2351494a8d3904ca17847b78d3d056642aaa34d46128ce1bac6ec9053240a350415b82e5252a0b6ca338737029a37640cd8d3904ca476413f83491a7a34cc7b781b90bb6512c6a65205833606dc0d981bb1a6647ac9028d4ca8cf1b2ca2f946118ed411e159827f208d51869fe8dd8a8bf37646a78251049a34fc69c80eb23ed4a561268d4ea3b709446a751d9875a0adc1cb414d829a34cca2e8dd9a3b651846a7929528be35446998dd901ae4764a32c5e10455517ea3280c5003601cca3052d781b2031496b8072a52b031406b9294a0a708cc8298d3323b706dc0dc8d411a9a517ca255053a3b6414ca3351db8466035c114801b018a01cca335053a3b608cc6a785db0bc235446eccd45092e03149d08d43068a10346a490e31a7237648298d40a3b708cc06280d723b5519e06b8c771a9e519c900924ea8cf353c2ed8d5128564f5e69981b703724f5aa32c0d7285e08aaa31c1b928c350ac699545f81ae0534a17822ea8bb4ff4a15545b80f21ca2a2cc47d20ae01ec0058d3d0802170c904545785260c3aa15c14102b14cae1628d41036e0562002c20d0e7e001499553f180e631da998c5ed2255433e0db814ea0870d5486790431a91433e8708d43219e17842068d44a19f093c16490cf0455493e1228d38a33303b49985127882a3512860c3b7218141866a782511a7d204669b80f100c6449c2e185c51aa2353c1748d47102203ec69f82b5076e4c1ca2b870e9023129c04282d91f5203746a681b30a2a34d403c9061102234f415a924f1a7d449e0e68d3701e2067c03182190e1e3ed4a2b8147205a449c1db851523d60b0c69f8d4d0102354407d8fa89f6f44dc39a8d411a6e067c7db8d3b23321c3c7da8147205a14549f891eaa333073494593070432354415882b5094250ac69f4fb7a7fa376616a80fd1a6e067c890901500e637646a1801b1a9a0f1411585150b863eda89bc7351a8234dc0cf8233046e09048908d4f1a7634fc87082d501f64efc0398d4327c60d1400d83c50456170c86b8d491bb2353428a8fb79f6e051a39ad1371a921cd41208d4f1a7e435e87093f88e6b018469b819f091203c4a298d3b06920ebca2b90d70de61cd48cc50d79a6e067c0308147205a145400391eb1a9a02fc04081b5056e0b1469f8d5101f6435aa2bcd3701e2067c3828733037e51561c6836aa8a70d240e6823705820854a28c70f20ea3ed4832944f800e40b289bc3491a6e067c8298d3b039a08dc1608215226e1c3c69a8fb5028e14549f8cd4d036a4fc28ccc33506d5414e07e83491a6e0ebc1c881eb033e513c8cc8d4f04a6410c69f83b9056e34fc12089ef101a07ac0309373144207cc15390532412125c2ed8d50a89f4efc69f83b904824ff4501544d869234caa25c6b91aa151267c28d48a88f4c1c69c52bd88ae351a10ec1ab00ba0d34004906520e241d4006821c8013001c00492bca88b0b54a21cfbd1a754a4603d81d111064a4469c8233047a43fc63b544185620b241658d3b1a8207441a6810b843a1bc4085543f8cb619742698d48a87b067c0d0943b9a660d546a04bb18826352a10bc355029e045c5d841cf839e0aec11c8216a87303ec63b80ff286f10546a4543589363524a19cd4f04a650c620a8c76a80b1454a02542f8bb6353a9a8c1bb0c324d442c3542d8832352a9edc23301fa43fc9ed51dd8bc24774205542b8b86195c3348d4ea853018c07d80dca84f0d141aa90491a65509620a84171a92166c6a554218e7e002410a541d81fe4fbc6a453df83420adc39f40339a7e))) (q (q (ReplayFast.packedGroup 6 0x2d4158802b280608c21a0c0b5056200ac2f58d51057234fc1a0863fa3b608a21a0c0b50bd6354415f8d3d058a35041bb8d35005a009400f80192462040c0a1834506aa34cc08e84e7068235148088fbf1a9a351c87786f720aa41221a0c02d004a007c00c80b50bd6354415f8d3d24620b146a0837706aa04742738399057234fc7e8829306820ac431f8d4708924ba40649435062518fe0168025003e006405a85eb1aa20afc69e9231058a35041bb8355023a139c01584e31a660d1469a82b91a7e3f4414b82b10206050c214863f1a9a15f48658fa71a9210347e48d428c7f14cc28a914d0c7e30ea2f5c5eb094212ac25684a71a92351432acd4d1a8e105487a45eb804a0ac400f80b5005a006491886550cb217962f285ea8cab00b405a82b10206050c08c84e7023634cc2248d351a8e19642e185ed1a8a1d0c05bc5871a9902d6158801f004a00ac0a18d3b05860ad415d8d511a7e34f405a80b704f642ec32a40b79a760aec69e82c11a820ddc05a82c31aa2050c05b86fd9a9a1b0e9a884e70b0d02de69d82bb1a7a0b0c6a886191a8e181c1608d4106ee34d405e8103005a14cc87786fd0e7a10c41e48e991a8902d669d82c31aa2129c6a384ab1a8a0f242568d4d003e427c6a482bb1a7a0ad469f82c11a8202f405b80b5020600b400c802524620ddc69a853321de1bdc37e873d0862181c4278d39039a1b0c01c90f5a82231da84fc2c31aa2050c25090bea12700bc203410b858614542e2810aa0f7017402f94131a6541be20d8d43079e10546a28d4f0bc2101a823c05f11d608fc1a390c320ea0af4821c1a11a6d40ee163909ea04f12ac0a182cd2852005c3e18d4ea04334ec0e68d4525161c4c83a902b0e964084a058d3b1a8a0734945870f1f6a41d424b82c300be34dc56e8d4911d6409c6a58155282e34cc832834b289d409e2098d44a043125c16185c500be34dc90d84011a86002c02590211a9a2b746a488eb08261b8ca0b8d4aa04334dc0d1906501be03bc0398d3f04b6353a3dfc0ff04b62b746a6814300c644848108d5121c2350c8718d39204e34ec0e6903b1a8a1efc1659228a0772b746a693db081e4a2c6a5871302aa1d2c69985152435409e0a1806301fe096c89090211aa22b746a6849900e600748718d390bbe4efc8ee8345208635143578fb71a654086166907aa02b0e944758d37034640ec8cc41cb9a7a072c135c2bf04d513a669b82e91a8e1294042814309d234fc07d90b70cd234ec2e28d5089d3170c2749015203f090469c50159f2a031c900823b1a7513a6907865b1a6e505c2e1848911d601842748d391f2a031c0aa9201076e34cc69d82eb06961c943909075284113a6907865b0b8634dc1748d47091223ac030806309d2407c69e90151aa2171469d82532411405630c928289d31294042848911d601840a180dd09d234ec2e28d511f520b4c6a08d3d07624082274c14308860b5c69e8d5100f609fc2744add87a6351469b849f01fa2b746a594170b36134c6a790e30ce634e469f82411a6e19cc69f80ef0cce354415c849721c634e432d80fd00c2018c0a190151a76110c69e901f80f609fc80f50158ce634fc3338d510572438c69c80fd204d2b766a783d31a8a2b7469f90e127f52b768718d3901fa127c1e98d451a6e03bc9078add202a08cc1298d3b076e409c6a8910d0cce350426981a1212616248f7870ea04f34dc1db81cd01de018c0a1928b0e1e41d43828725208e0bac69e943f23da16246a081a1038d2b7691b83d3828643d41e583d31a9e3e2c07e8add28313e2e00e87c31a7e0f4c6a3807d0796350c6a48487285a483c69b80ef0dd2505c2ec85e11aa234ec32e805f0e7e0edc11d906e95bb12a42cd8add0afe3e2c316855b09011c9e0a182b1057250a469f414da05649e20a1c19b029a34ec0a18d4911d634dc3938d4d037206ec0da8d331a8234d48f582c1069a01e439484b1227d1c9e0a18d491a6e163c24588eb029a34ec02f819b0e4e34cc0db81b11a8234d41608079017e1c14891472782863524245920518ee1c9c6a280d9252a06cc6a092bd204d4a560a68d3b240a31dc94a82b51a7e3e5c69c81cd1a6a1c9c6a280d9069643cc11b86f32056086495ec5c308114a5669a807923d6050c6a4848b11d6053469d819b06961ca2902c1431a921c9c6a280d9284544fe1d7908aa2470ebc0e35027829a34ec0a18d4911d6409c0cd82c10e4e35141a68f9304664b5a813c7271a8a036403e8d4707a6100a475c0f11a6d20460ec829304f51c9e0a18d490e4e50c239ac5c30cad1c9e3938d3302aa050c5d88d488e4f050c6a48489029a34ec0cd8d3701e21c9c28a8d4d037606d46a08d3523d60b041a6945a8e4f050c6a48d3701e212243938d41036634d4813814d1a760ad469f87271a82050c6a48489082a31dc0a68d3b1f2e34e411b834b10211c9e0a18d49082a31dc3938d4b018a353c7ca87351a711c9ea0081439a9e1c9c63b8d37029a34ec4758d3f056a03bc0a148eb81b2031406b825b0ce60c3c2698f7f23cd050e0a68d3b02863534841912300f2001c69a81b1036634cc6a088eb069a44fa0a1c143037234ca0a1c1b51a6a06ec6a0814d1a760d340a1913f8de244fa841c4952106351289fc14d1a761c9c63b90e3288d448e3938c7721c634e40a68d3b00be) (ReplayFast.packedGroup 6 0xb7411483450652047427383fd090a125406e90d31a990b762f28d3f02c6175c16a85e3002234cc0d28079024a351402e80af285e354416e93fd092e093463b873f1a721b2c8fb45e5805617948ed90868bcb01e40088d33034a02bc0b185d705aa178c0928d450bca35242448103068a1ca22f2c1630bae0b542f18079024a35140088d33015e007c012814301fe443c06e8d4d090a2f522f1c5c3024a35140088d330206007c012802b0286037c4759053049603746a48d3f05ba127c24d8251210e35346a383452299175e00881631c9a00ac6a785d720a634fc128908706520d7a2ebcd411a9e176c6a88115080b04946a2849707fb00446998079034a0e6608180af0e510d5e0d2807900ba02bc08180bf1f6a045481642dd9c9a4d642f8868d023906a6008834b1a65049609280111a6606a40a5426985960b4469f8d3d20a608f445b41a9a80606a2127c0111a66007c0128143049d06a601681a90815093e88780ff1a8242dc1a68d3a835304941a280111a6600ac06d823102970d2c69d41258bd612a46a680111a6612140d6849d1a9223ac08180af0946351c03e872882331bc493c41158022513205cc4a9094635342998d46816b1bec39d871b0dee41d40e8834d04d2085416e90e4802300b405c8d510232093c00880b91aa20b3469f82d71a7608ec16c8d4105a634f488f80110172354416b8d3b00be045469a82d31a7a07441668d3f20a602d406d8079015e040c016870b20ea41a437a906504de059424786070249046605c8d510232045c1ab40b9802202e469f82cb058e0b246a08d3d1a76052c38581a90b860d1c93c41a982961c2c00880b91a7e0b2469d82cb1a820b1c69e81a91a8a0d1c3e341a98022036c202414b822a34d400880b91a7e0b1c69e82c91a76074405a80db015e040c01690690dea09bc0b286070c12049629884491a8d02e608a8011017234ec16a82cf022e0e0a05cc011018e006405c8233047a4fc205ed0530b8a220c69c8fbd27ce352205cc02d017a017c82980b50022045469a80790232045c057802d0dc640ac05c8d41016a045469a80790022036c01684031a8a171497240b981b60b4469e81d1251602e46a240b5822a02d469a40b98faa353a008c02d029600442018d44802306a46a88399004a007c0a1814b01ba037c0928d41017234ec02f81151a6a01e405781030b8a125c69b819d017e0ff43a4820d2096353400884010af205920d4c1150232045c2eb81a926ee1a4a1acc70b20d209ba0d4c14b0352195c32d8143022a045c0928d410bae17946a38399004a007c06e80df1a6a02bc081835907020e8c1d28fd51a7e0bac39186f521de1bf20d4c115022e04642eb85e51a8e170c2f181a91a89179630c83808baf052c0928d410232045c1ab8bf483530e64012801f0286052c06e80df024a350405c8d3b022a34d40578103091e06a46a680b507fb017c03c8f930dc60d1481583fc8353017c03c81a9017e412c87743998296046408b802d1a9e0e643ea8d44873300940a1814b017234ec2eb8d5127ca34fca1483988baf045c08c814b017234ec6a785d70cae19a411d8d3e89c719546a44399847e31da12acd51095a129c32a414b829602e469d8115023223ac1258d491aa2127424f849b1a8a15541cc825518ee03a469b42559a6a23ac6a4849b1a8e127c6a68533093a354469b80ef1a7e09543df85f484ab34dc0778d3f1a7623ac6a4849d1a8a17145298255204234e21ccd3e51a7e08fc9ee8c768297045469a80b50296128c24d8d451a921054209940918ed052e08a8d3500f202bc24280b91a76017c05f904b0dc640ac0928d410206351c8778d4d095235140a583fc86af175c6a743418a62161a127d12b1a89092e00f80250286037c47580dd09423522092c1150722045c1be40bd891a125c6a48f851a8902e60a58119022e00ac11880b91a8a179c2f786928173046408b802b046208a408a8d35015e02f49fe8c77024a02e40d48d4d093e50da092c0eb20c102e62f293fd18ee354424b8061046601e405c40bd805608a405e93fd18ed02f6012801f0286037406f8119022e00ac11885e51aa2125c03082290466045469a8079015e02d405cd01d0072353c1268d38816b067469b40af8562093c6a8802b016a02bca178230815f093c6a880b5285e0ca41a2824f1aa202e46a283410c0e02d405e80af056200b400c801f004a00ac115823323b634fc15982b71a7a350430b861906aa0d5c3498d471a66138c08d83c91a6a0e6463b824b1a72509c9e486ed1a961d4c7db83f5085e04946a44399a06a00e469c92011a9d093e1a080b5056200ac31a82c5057e0ae46a08d3d1a7e093c31f83990bdb476c1154399a2920894313839924d1093e15c8d3f016a0ac4015863f06820afc69e861b057234fc1628d410c6a02e46a280b5015e0ac4015834506520d541ab86931a66139c08d8d35049e17c42f68c770f7e435c6a445ed8822350c7c39436849f08ac9038233049e34e463b8039206902e605c8d47094617ae0168402817317ac05c8d408bd702d401682c5187502e62f58345016a02e408183551a661d0c63b902d0dda1bd42f684ab095235446a682bf21de4fb22f6c0b5005a00943938d510bda102a3a1c02d289217ac05a835706521d0a61dd3311aa11d0e83780b48bd7)) (q (ReplayFast.packedGroup 6 0x966a784a10cce3e4200fc355245100460048027002e00a40428d471a9e123c6a285d9250d00260a18025003e00b40088d33024a351405a8d350012121424b8495091e12246a88d4d1a8e35242a48441209e34dc54d82d7059a0b6469d8d3f1a822b744988c76801304640048d4d016e354405e810b0236004469980af020634dc0cf9050816f00246a681190216046c05a8d35024a35140088d33015e040c00f8025028602dc69f90dd1a9234dc0cf841518ee50a42528d4700fa414205bc1251a8a045469d85c50012353408c810b0236004469980af27ca047405b41198236045469d81251a8a004469980af023205240b18d510b8a08746a082cb05a234fc69e93e5288a22c46a487130e9647fc90d8d471f0e350a0a4c0db0236045469d80091a9a04946a280111a66040c05688eb20a6352469f824f059a0b1c0a48d511a7a1bcc2e2814c82c7046c08a8d3b002234cc057810305b20b4c6a08d3d03560d3486241198236045469d80091a9a02d469a80111a6602bc08185491a8e01f408c81631aa20b646a081ab2161058e08c80b51a6a00246a685491a8e14c408d81151a7604946a280111a6602bc2e2821d0f9e350430482d11a79046606d811b001235340088d33020602b447590531a9234fc12782cd058e05246a88d3d0dda1d4c08c411b822a34ec0048d4d024a35140088d33028614446a5811b11d6414c0858d491a7e036c2cd824f059a0b1c2bf8d511a7a171493c85f90231046e0088d33023604760cf8d368237004469981151a760d2c08d80111a6602bc08187290012353405a8d35003e00940a1807d1a8e12942a490d301b9046e0048d4d016a34d40a180db023601f46a385490b0d046e00883991a6504560048d4d022a0b3c69e82d71aa201ec05782c91a7e414c0088d3300ba0b546a081ab0dca1cf408c873f0dfe036c0a18d37076206ac3704119816a34d40928d450a6215243e48d46822b045463b80b51a6a046c0168019003e009401593fd045208ac19385d51a9d04560928d45082a00246a6810b016a34d40928d45002234cc02e80af020600b400f80250056050c6a4849f1a6e03740cf80fd18ee04542888d4b0b3615fc29885491a8e01f41e490990db61d4c01d8039085a350c69c844b0c2504560048d4d016a34d40928d45002234cc057810320a201f42088d471a8615247c3410b803e00940a180df11d6037424f8d48801300ac0048d3b02160b5408a8345045204648299060823302d469a810b06ee34f403d80111a6606b40928d450a2a02bc0819050822b002469d810b05aa004469981ad024a351428a80b51a6a02bc081811520e201ec9fb41158056414c16e81191a7d042e0048d3b0056350408a810b20a634fc16482dd0233170c2f6410b9a8204946a28103002234cc08a81ad0a2a02bc83880bd289500260d4810b1a7e04946a2811d1aa2171408c80111a6606b428a80af02060b740049070823304946a280111a66040c16382cb1a7a35041a681191abd04760858d3f002234cc0d681251a8a14540578103059a092c82880bd816a34d4016807b00fa34f405e8d468217004469981ad024a351428a80af0206414c69b905100f634f405a8d35024a35140088d3302060ddc6a0834d1abe1c648a540bd894e18640b98448816f1d248a78400816b04946a280111a6602bc03c83fd1a7e414c05a8d4d092a2f5205ac0b71a8200941fe801f06ae042c05e8d51023a00440b18e4d024a35140168019016a123c2448d471a9245042fb866719e209a205ac02507fa34fc05a801f0286414c1ab80dd002234cc0d2807900ba02bc08190990dea059429890d2816f0ff469f811d1a760044699834d016d0ff605e8d51023a34ec0088d33034a02bc0128143059a092c1ab94290e2231da1abc0bd1aa204946a284a7095a1284271410b802234cc08e8d3b0696042a134d2310701042e69f80b5023a34ec0928d45002234cc05b8d4102164f8c63b87bb1a6d042e69f80b71a82414c05e8d51023a34ec0088d33034a01e40b181251a8a01740578103003e00940a186e320e240ac28a85111a9a352c2568fa921f64a0ca0f86270d8635240808d3d0cfa13a493c40b7816a414c08e8d3b07fa04946a280111a66007c0128143090a122406e8d4901fa31dc4988d36816b414c05e8d51023a34ec0088d33034a04946a280af0206050c06d82d905a6350469e834d016a0ff40b284950a6202da05ec11d1a76004469981a500f204946a280af0b8a125c1ab810b1a7e414c05e840518ee0d341348d4082170d5c06d81251a8a047469d85c5002234cc0d2810302860b1c1658d3d1a820744a20834d021614443e384051a9a352c38588eb0dea3524964816486af04946a2811d1a7617140088d3306ae0d2c16e4357802234cc08e8d3b0696101216ec1251a8a00446998103003e00940a180df11d603746a4849f093635348a68d46823b00ac16e811d20a634fc16485ec823b058c16e85d7002234cc08e82d506ae350208ec079002234cc0d280af00ba058c16e85d7017e3ed40928d45020600ac0a1823104560d14194943320e2357c08e8d490a22353427390b51a95175e0928d450022007c012802b0286121424b84951aa2353416b823101ba0ca408e84e721a50b760b181251a8a004400f80250056050c2eb82d50bc6) (q (ReplayFast.packedGroup 6 0x6bc0a58d3a835f094416485e124e1052e6a78673024a12740128d51028601a485e8d3d057e02d48f8844b03a21adc23184711a8e350c2498609078e10bc3aa871b04dd04966a78d45024a052c33984cf016a002c63b86b708e206a20d6c4cf016a3e7a0d4c4111a85069622f84ce82c70b1ca2b414b823235220a2c2c7256104966a2810b1a9e002c63b80db024a05140a590a5286d052e0a582ff022a35240058c770822350c23784cb029b157c1f7414b8216049406d8d4f001631dc1878673286d05160858d45024a036c6a7814502960c3c33786b68297002c63b86b70542493a0a2cd45001631dca1b810b024a036c06a80cf1a9e002c63b8143004a19cc865849b1aa20c3c6a68d47028a00e469c82a10d6d051613e81451a76052c69c903b1a7a18243d84145828a1b2c83c8741029a1f1400f8d32829b421c8b681ca828b002c0a28c76829709f494681cd0e1641a413586b7052e34f2092cd4f001631dc119825704a234e469d8039024a354494690450d9605169718d36824b002c0a28c768217002c63b810b1a7604946a281498b8a35440a2c025286d04962e1812522063522092c00b18ee170c20d85371a8504760d18d36823701a406e80290815042e2e18d4f04a2042c36f8d488217170c08581199a8a0456005943082170b2405b400f842e3502005cd4f1a6e046c699805d033e04946a488eb001608cc12d825304b234fc69d8d39241e0edc1a593070e1e41d48158fb50e0a1c94816814905d6001c25986e2801704946a488eb1a6e046c699819f00ba047469f920f021635440058d450bb24b9c22b8f8b1a8e35348fd858f281d002e0858d51024a352469b82e91a8e129c08d8d330012050c00585151a9a003c03c8d35120e15248a3857e801f047469f920f023634cc02e8d37033e04946a488eb09121cfc37f800b0a2a35340858d5105d2351c2538143281a16242c2400b9a6e046c69981251a9223ac08e8d3f241e12240cf847d00164ab482b840d001e0d146a184012742170c063822f0295002e08e8d3f241e046c69981251a92122469b819f11d611f42098d4b021635441748d47094e01ec003800b1a7a051420082d30c3241542e186530e0613a48608d4c8217047469f81251a9205346a28bb11a8a04946a481191a764f940858114829b04946a4848d023a34fc90788eb1a6e046c699819f00ba0edc1e98d4d0b1e052438386ff0d8e1cfc888807b000e08ec69e908b1a760d148b6411d9a6e44840928d4911d6046c699819f00ba03ec08e8d51091a3e5c0398d39003a05740a68d4523ba34ec1a582c328a24c1a0a6c1251a92046c69983fb023244dc810411d824a352469b8143204e04746a282e91a8d049608d815d023634cc56e8d4d024a34fc0a68d450a2a096c01287bf0ce635448718d39226e292431c8a4c824b00946a8811b1a6634dc07e8add1a9a12648718d39033e0174031814320a6483c092816304a634ec1a5930728a641d46a093e920c9058e07e8073003a3e12092d20f20a600946a8811b1a6634dc56e8d4d0932067c6a281250a2a006c025847d1a86486c1e28d3b0802094c2e19459068a08b20a6c49d0f7e4ef43e14149a0a65032092c0251aa2438c69c80fd00e608cc1299020823b129c1669428823705546a5811b023a50046a2411d823635140aa8d4b21c6009469c8d51023a34fc12093ff204104768709236823705546a58d3707a635340d1811b1a9203f4a0c411b823634fc87084191a85046e08d920f05b634dc47584af0012050c08e8d45076e05541e981c71a9a169437f8fab029e351c8fd907b077222ba08ec4132811046e69b8591281104669fe8d3705d2351c1fd90d71a7e4fe4031800900964e8460e80c903ae407c08acd452886353c69b82e91a8e021432e82b900c6122403088eb02864ff408a86c702aa34cc0cf83b70dc620ac9d6880c821735140858d3a822b34dc1db911082173ef412a40bd835a06bca1d40b79a9e09448499464815f07841a9823080bf34cc0d590b2804b009469f8d4f0cce12840a1805f0182030c06380fd1a6e31dc0578d3b016e042c69e80bd022a068ca0f8d4c822b0d1412383b7022a350c01d92e3212a1b443999454822b0ad48298345114a34e40ec82470012015c60e80311a8e0f2c6a2848f0e6a000205ecd3f1a6e31dc69d80bd1a6600240a1814e8217009469f8d4f00be34dc07e8c770942199c0578d3b017a34cc00481432152009469f82b5048e0edc82990c320ea1c9414082e4817b0d2c3dd40b79f66017a057c0c70179017e69f86670942050c02f8d4b016e49cc06e80831a7a02bc69d80bd8bb6195a057c23b1a9602dc33384a1017a163405740bd8e6a22c2057c23b056a414c05740b7a0a60ac416c82d305ae350469e8d3b068e0eb411d90c3015f41d439282e504fe34e48718c77083a105c6a18d4507964b9a02fc6670942134c2678d3f20a6050c2cd8d4d1a6e420c0d183b7017a34ec02f823b016e170c08580af05b20b4c6a08d3d068e3ee415e40af8ca602bc06e410b80c60194081d02318ed02f669f90530286019c16b85db24e2110c126865304661c3205bd0530286017c15a823b25224fac69e8c7701060b4c03180dc804b353c33384a101fe00943df85d918ee351405a84110ce2350a05ac4cf0ac2134a057c52910a1) (ReplayFast.packedGroup 6 0x32f215cc55d0ac64c12158c19f21290a0617d867684d734142278d0284ab09541358a2e808300d401f8041199d09be89c840284d70f8c513426980aa43f212ac3e7144d093e30092b684974e04836926a847b03ac97183b72141010e87686e7008508a67ad8f31083634aa113d0d117ea0dea111c31d1dca16d210ec10f02e9086e026933a842f44e42034215a65e2cb20ebceb5047e08dc66a41d18c5220e20e7c47321d5072e0158019040d06be31c92f7242d06a631582750559069e1ed844682cb18b47be414b9fe61abc08f851f09ed052652a85ad14a1047609d811c828719143fa41258c92442208ec2010685046e61c857518a904668e08c58822b07cc897410b87fe1732081cd070836344a080c42b23a214e205dc5ab084902e6314861c816f0f7c2148ab2816321040ac405fa31e130c6c2935c806706ec2c240258c5609d4311401f88764492008c0f90145003e3188ac88017193c32b84a70c45002621a80058c524522000c0011a66002ca154001800a037c060800b18ee00240a1814f002234fc0008d3b06aa0d6c1a98d41048e454c3658737068a4764a1e8d368003003c6a2800b18ee05240088d3f056a002c63b823d0012050c0a780b1068a001406f821b000241140598d4f0d9600cc69b4011801e3514a1c8004801f0014064800b18ee43a4007941d0201003e0048143029e001406f80c90186002c63b80ff0da634fc7c29103217e0adc2d986a7001e34ea002c0bb1a8a004400284a9023a3532002c0051a9202ec6a2800b284631da008c0051a92002c63b93ef002202ec6a280b7003e34ec15a800b18ee414c02d83cb004a419403e941a804b02ec6a2840320ea002c63b805b016e414c008801f1a760ad405d8d450946351c03e90990dea08f42548d4d23f61c840028d490956354432e82eb074a036c0128d3d0286017c6a083a3068a0ddc10a8d35001a02e40b2405f816e007c69d82b520a6002c63b805b017635142518d47095235348fd8721000a35242558d510cba4a4a012c0051a92004405d8d45016e007c69d82b5001631dc11e905300b6074445b92030b861c6c20d8d430796115c8958d471aa218241374005804a02ec6a280050b86440a002c05f1a8e354405d8d45093a050c0348005020647b469e8609003e34ec0e880b7056a002c63b823d06b222c2002c05f1a8e01f400280b7003e34ec15a905300be351c03e800b18ee016c00880bb1a8a08f42e18f8d1a8600ec80e4005802202dc00f8d3b056a002c63b823d20a6016c0024103a086350202fc0bb27e9004605d8d4500223544249941a8023042c6a680b7003e34ec15a9053001631dc11e810300be350405d8d4500d200447d4410b816e007c69d82b520a6002c63b823d0206017c6a080bb1a8a01a40a1848b093212446a48d511a8e0b6482c41038012050c08a40bb8012050c08580bb02060456058814e821704546a4800b18ee042c20b8d4b27e634da085c01f1a7604546a4810b016e0ad40058c77047a414c00481430206053c1a28000821717140128d50820702dc00f8d3b0016040a05ec53f02e9007e0058c77017a352489380bd1a92007c06d800b18ee353c2c093ee817b353c05e90891a8902f600f82cf1a7a01ec16a8d4105ae354415880b720a6002c63b805b092e046405e8d47237e0f3422f8f870c0e0fcc0d380570dc634e438d91de817b007c16a8d41059e34f416b8d51016e414c16d8609017a08cc1268124817b007c1678d3d05ae3544304811902160b546a080b720a60b6c05e811b024b0f441d88d368237075c02b91312621046600581a918ed042e00f82d7059e036c0668067016e002c63b85df0baa088c113810b1a8e06a40d28e7b237d042e6a88d3d05b6002c63b84290c12189405e84111a86042c69c82a704fe27aa085c00900ae47a418f8208817b002c1238c76803f019c05b800b18ee050c05e8d4920b2351c0858d45048e007a085c0bd1a92019c0a1849d01ba00a46a785e12265007e05e8d4900ce02dc0a18429003e353424f844301ba34f40128d510c12042c24f800b18ee5094269410b804a353c69e90530cb619b417386211a720934413401f817a352405b8d4f004a354408e82b90792123c03e9053001631dc02d8009028641943a2810b0f8a1004699801f2809042e15c9053001631dc02d91570d96170c90091f71a7102f66a78119016e414c0058c7700b6178494286e91a72353401c82430916042c6a89093057208c405e84571a8e01f480e410b8bc2050c255811a816f34fc6a78125021634ec16485e1016d042e0058c77047e052c6a48d3f024a01a4085800b18ee050c0d78d39039e34f4458870b20d2085c0e58d47010a037416682cb1aa235042469046839706bc69c81cf1a7a34fc08588b10e1641a410b81cb0296352409280691a9e002c63b81430852121c8238d410596037441085d30bb218946a88609104d085e0e882bb00f6072c0a58d491a7e04940058c7700b6036c24284a9094612ac6a68d471aa209ac80a909c839f052c6a48d3f1a9e002c63b917f27dd06be0a58d491a7e0494034810b001631dc0a181ae8397052c6a48d3f024a01a40858d4f001631dc0a1823304ae094469c8d3b035f06bc3659045039e4a3469e8d51095642f20d7c00b18ee23ac851414b9a7e050c6a78125093a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf686783bc8df704e41a183c11f2e058237ac6f50def49fc9b58d168deb349479584111e8908e62d582388de7159c28446f1a7c213320f6c1ed13cd1bb659183e316291b9e98d924b166d1b9635c8f128dc73cc47a5840d1eb51b8603b807d1ac115162a284a518211b7e0408f7b0bea087232ecf410cba3be2369c07b00ee01f46c0450f8da614542878f0c8da73c3c2888f1686bf0c741af46cb89ba2eda33fc3af076e37a22fac6930bd7139c2728030824700f4091443d87b23b921cfc24525c507f60fe82d281531a949a48747133226540fa8993015226747f189a109760e7c9cf40a9932a07d44c9869d07fe10f44d093ab128a266c05483e70bcb16ac3b482398f2a1d3c3cf85bf084608e42e5443d8e8e26644ca81f513260ffc25d85f5073f0f9c4cd41f58d4a403a054c9931b7a2652048c5ff12da09d43f487e5073e25ac0548025012203149c8832d087a0d9c4a082fb0cc623540fa8439066510f62ff82750152450c21e862b268a1b2c005409192da17fc0549143087a0e7c4b586c7004a09d43f487e5074603741bd837f065a05d404885ea887b193432485e5268902a61cf85ff04ea18ac34785b106f64e442f283a3268a0b6417786210cc602a433c439f8bfe09d431587e90fca0c949c1837b073e19fc46a81a901ee037436385b70b6217949a28125087a1882363c025094e450a33fc5ff0d8e07ac2ff8275064a0dec1c8862b0b6225e44bd86970cfe188431a893b0d7919fe2d885e5268a17fc13a832506f60e7c8cd93830c561adc9d5854312ad10f613a862b11aa42ec21a843d014a006433f45e58cb61b4c4bd86390bfe09d4347837b072225e44bd85e50db7198416d88d503d6270a2f2c3910bca1eca369c96d0bfe00948a184a70c6a25ec9a28979076619843da8791236a07ac7c888d48d9725b42ff87f50c6a1b2c192896b24a61f6c3648de712d91b2e2ff85b10d8e450c13a837b272241da363c02504ea3f7435283252706152c7b8919a8d871b0c1c2838d13211b0e57d838912dd19fe41e80d90881024617c86630122235406180c1087e07d49188173233519c66348575189519b656c8d2e8ccf4aa4658819f192d198e13a87148cab020c3f1465397e60f9c605464397320ffc5c1463f8b5607c42df461b9e723b9c3048f248c330d2c6fc4617824e06420bec1b7077a3182091c10702fa048a309c07b00ee35fa2fcc3e912c648ca2fbc50d0a1e37ca23cc47f25b211e22fac5231f9a217421045f18f06164a2f7c52509ba15bc82e45ed86ca2d5a2f5c3671281092e125837283fb19348a441f583ea07f401845e781c248722f2cf7723e9178e08b90ce8bc308dc87c45df897612dc5ff43998d2e0e62295c2e90a55176e291936c8503180c14045d78d324952054c0f9015117562ab8e0a82db00ac0b644918abe12421e2c0ff0789174e3188fe48b6b483488945b385fe4462221c0670885164603b8d5a83d30cac0f4458d8d464d2a0b6c01902d916062ab89d08957187431184ab0f5914e6102820903b203d224cc0531ffd124e2b085a680bb01740d586e2834b126c0d240bd836a043c0c580bc87b71a2498741038206341c20b8413081e3412081c10307b6107420c8d1087b73c6c20f8d008207040c78e43d38abe4c8a1d4c6870d1e085a117c2d5045d0a261448f6886e7124c1b983db07a62d141d48b53152618bc9578b19227a2cf454c8b2687530f6c5a283a9164e12ec29c83db092614ac1b943a987b62d1425d858109320f6c5a284931612164c3c487830d923ddc33283a926851606249837307b62d142b6857124422cf22bfc575257514e658c83e3273e2cca295cf83012d12ce35083ff0b56084c2e5449396660f6c5a285750966124a274c30307810de6318837923c248c224cc4991665138e1f3925a89ab0ffc261c57524b512ce1ed918107a5128e31c828e880b10147e5449d9f3a127c06285848927124c5a9449987b614945a2449387b62d1425d84930fba4e545a78f990a5a2d2c2348b2689270f6c8198b4487b70f6c7b9442b8d420ffc43543db966610ac2b683db16a61a8c5a783ff06b62d2a248c5290a05123e3a3814e890f10146de447d8abe14a48018463a4ee441428144498ac64722216c6bd09aa198a215c42b0a5e1682215c56312fa10ac584844913fe259c216444987820bdc9c5442d95ee14bc2158b090aae2cf41ed8b5304663e641e08b33169e193c98a85791dbd10ae2b1838912f910962d592f087b70f6c29784250b4a4904359442587b623c41b9440b8f02190a202cec90b7510062af852a87b73f8c59983db0a522c9c26c851f0ada2d3c803876f0eca36f45a543db87b62d2a1fec2131d950f6e59983db16320fee2b089b087b71aac5a783ff0b561a74933878f0f32172c359860313fe084c3a38af68207040c7a043d394f60e3c04b897c87a30d547b7837a878f01dc02d905e878b12846ec43998b5e49420d7c2df035d0d6e2d5846706b30efc494417f8c6e05fc93542d38c4618741698656851f0a3c32f40bb8c7202ea1abc5650a010d5616a823086a706cc1d1434d907e0cf2193d3470f1d0bae2d5923285d318a47c042e7a00a44a409a90d485cb16a433f92250c3d0b762b38198859f3cf487b42bd87ce0f945fb42b983760ae40ca84ad02de161a15dc0e301c2) (ReplayFast.packedGroup 6 0x16820ffc31f21fa09a40ff83428d971b2c5da40c38f02030a475d2d507160e144ef480b9016488c61748e9a73229bc1c38afc91c72cd41c28bcc919b0e1457948b7965e0e145e3400f895e003a058c0b10ad222da0cbc3df032d22fe9818b28917b2f641c28b4082d303140b448b79c9e13a405340c38f1200ac06148b182de236a457c93d22d224ca18ac29f062903460688ff291530ef444bd353036e057a444c1ff23f1220e7e589bc90fb0e344c748779c620e341c2899c90df0c7c43747e9a3161fa22aac39313d905c60b8855490df1d0c14993909077361446d42e5863e0b947f946518ca2098a08dc11b0ae23102406c80d1076266a284cfb1063e1422435c1bb07790d4e18f8fb110d60d4c7e1486b863e3ec48b7837a86670e748b942a986660aa241cc82b107121463189116908f40a41c3838514f9043e08788da90770e3c54e47118e2220ec1c7897e87d7035c1ce83ea90830f8c60745f38f8a17ca3a5c39d0e9520fe0648310907b013c029819890770cbc1c58710907329e41c7809712f520ae1c5838d012e2592414c3c1077a168439485a6904f15e492d482381ae0314187481f9222293240bc0c701b61342409ca1f070a27e2199c333055520361c38ffc90170e1461745558bd615523ffc6750d6a15323f4c99f18a505a62ae816924b91f960ae815f008e3e223f1c0c527711f563e680308f9f46943eb46558552195415547cda4be140a33bc6b50ced0ca61948f3a8f930e241c68b048aa30c7480282e58df60cf216ec39105c905ae21f8024823b0c7c08e919b02d61542028c05101420b72392c56123cd11269068449117d065e2b481968c97192c32680dc8cab013c10441c3a12e159c0e145098caa3f0a229c30305e20372226c6b5055d0be609c900485db0bb417c80dc8043008443b844d08a6321a028c5670a06142427080508de70c4c153413d8ace04f439286f325fe015c937405187e601440cc47c781ee0c4a32ac175043a072c1a14015802a195236fc0150dbd17d600a85f48bd700542f54499802a1262255c0150955112600a844886f300541bc42cf802a0b3a3e2c01513c1088e00a8222824b005409247c3802a41623dfc0151bf51eee00a92568f6300549ba4277802a09da3d6c01513991e2600a89c887c300541f04781802a2b823aac01515351d2e00a93ac8e9300549184745802a47b233dc0150cf51d0e00a90ba8e8300548aa473b802a3ea2394c015221d1c6e00a90dc8df700543e640dd802a0372018c0150061185e6d88db50a2a36a22a8c13f2285004e7cf82e9002514ee364887489f3091c66d419781422acc0cb84290a7513261c8916681f303e426743ed9e6a3c942998e28812700548648173232e10ec3138377059e18847d484c9012644b218bc27512a60092138c27106ee4322138c6290876007c31085b121f509ae8cb868d04d504ee2ae801502de4acc8c7813b0e3509ae2ad843b003e0ddc2a841fb802a17ac704803083931a4c09fc0151e790356272854c81a304a4061c01504e101a69198ec9270d019e7f78fde80cb156c86f406382d6185a01bc0151076463c13985ea80470fb41ab402184d6320a00ac1fb039207ec09f81fb006e15b418b92bf0df614b439488890046019406180150d5a1a2447b92a700d2156c27c9226802b238c068806700c6005401092c70c0623fc103881307ce0bfc67a40c38cb64afc06892cb1d520c1499b4065862e0354061890909a612ec94d834b258e01920d6c4111d79008e37d87290a5a238c95f888903f60c5c06a80c300ce008c00a80210e3a3f8410383f511fe17f40d6806507ce24241a584bb1d791ca60fd89168df707ec01b83170aea03447cc89030df6238c939811f0d5e1a240fd803711ee15b449281eb11fe16ac2fc88cd0ab601a47669328890f00e4158406981aa008c2a6880b0d6d0196034806500c6324c0f284871c0d14d622685348e4b04f48c486910a0507267d8813e8387457404b40ad839202b40e1450f88223972243c41b19490b861f385ab090d07ee297935a837b14c422040d38a1e37da068c7410e4a034c06881bd07461d0c0fd85fd0c060e4c39d8367254a207a0fdc0d301a20e8c3a1872507261cec34d81bd03f60d9c39486010d46105441482e10c6a0a3a39dc06900ce019439d42e180d2019c03285fb0b62208c31b924683f7034c06883a30e861c941c981bd01aa01a4033865703f624e447d88e907fe24220fdc6050e4a0e4c1b1806700ca018c3a2886f0e9209740fd884705c237a41a58ea08e9318143928257158a0e243ff474580ce18e475c88fa8e874d6c2978917111116ee2d583ff0b764584494473b91d237ca394c06700ca018c66c834b194106f639280d301a20e8c35986ad0d161a8c3948903112e0e4c1b1886f10e214b429787ff11de0c5c0de89368e5301a439483af0e7622241ff8e628e5301a43948f1107fe22223a0c06700ca0f6c40b473d8476333239dc06700ca1cde1a483471bc91cd62af859e8e53019c03286198c323ada392c0d301a201a4033806511521c9435186a5074622f443e83ff0e4f23a46f983471bb91c967b989208e47143c6fa471b8d2217ac38cc27907011c4e55c93bb14ed1c464b4838d14f91c367cb81588e0f3a7c11f8cec864704e41a18fe906460f047cb900502b2)) (q (ReplayFast.packedGroup 6 0x5f4359815301b90bd62308f0281bb078c1e0817d1fc2481c3568689256e0bd48358309077a46047e08053074a0cbc19d81b3043a03743868fab23e61ba43ff43f193a226741b88003006a1cb43758bad1ab24a646ce40dd843a14c404080dd090a19ac38d910309821f0c955854107e20f0c2188ce5134e32b4336834b171110c6218823f06e21cb439990450da2179c6ac8de31b0d10c63698d7b1dba38fc7678e9f1dc203840d1860908620afc36e45418c36269c67289631a16345c69883e30a81186e3aa823f04aa186c7908f390b8a298a3aacec308223b2a19dc1e323020cec7e1470d87ea1bd20bec1e302fa17469088343008e4034408417d83c640340be43cda2060f347c2458d99c23afc20d8ed086d708fc853836b0e661b442f38d7d0836360a2bdc0e3207105f60be8fb08a83171432941cb8396337c2098cdc8397105c20f8ec482fb078c0e59003230205f2284ca7719c10fae1f5834b068e37d21f5d1b71d65072e1e0857b07d61aa453f81cb0e190fae0f186a90af6014c19d82070782077433786b707d63f0c28485410d2516061a58b6a8af746040f142fda3e60f720f1c58d03c507de908899083c73ec40f185d1077a28fc09483c105e213a49268fc112ce46a4454833b07d63f0c2c087ad0eaa15ec10e41e3909e17440f186ad1fc24adc345833d067e07dc08f83bd0f6627fa0d6c1ad05f9213e7d8899f0ba317447cd86b28ba317447d843f5935a0fd22e8c9570ba226c430283f5005e213c10345d18ba2255e0f1852f1fc21ab4345833f023e0ef41e087b387220b6c3d989568ba329ec30286a30a5e072c7f991a9063e0fac7e18053077a14241bb82070f8a0f042a58fad0ba2264c2a086b694ff401418e916302a60d8253dc605109f1a8c1008ff323520c7c09483bd05ca1f1434983c1073a13947b8884e8e1b0ef4867870c94ef3afc2088ec694d316942ab90d282fb225c0be83b88eab4b043aa863294a7259c4544a27852648ba4c8c343008e20468dc80728e0f44e47d7826e879b177489c417d82be05f49a941ff8e0e269a0f1c3a503fe16340f186ad0d160cf419f8053256e3f84988864f12de0ef41e0906b059617441e68991272e20444d349918dea3eac20480c902c6269a1e6c0530c9e0cbc4c88fc10799274611f89c99d96105476a4991865e0a4c1e6c9c90a6e0fd41e689910e0e00d44ce49c98dea3eac38389d113991c1e11f87071dc2182476745f5847e3b822e8c2cb099642ac07f830f109e174c10e458da4222722123c247048a08fc73742fd8ba2337a0f1cfb1077a0f0451f81350252289c0ff81e30182032417e87c521aa081c01791e50b19174666d840d19b9078e51386a3078228fc19d82cb03fe058c18781f90402078c2e886932456033c06c85f51ee20e020f1c3c1059607fc1878a3f0252289c19d8f7505960c3c10081f920321a8c0f1826f26f246a43e241e3819e3ebc3e2913903c528fe19f835102b1289e0ff860493cf279c11f81ad835a106c20a8eba835b06b47624a1f990632242068c8493ff098c1aa83ba83ff25bc0ff49eb869632ea4f3c3710e661b4403685e701da366c2088d9493c3106c2088e06933b0dc439986d125c6179c4ce41c78cce0dc439686eb12d209ec07181c693a31b4439983709363015402b834283ff07fc38e8233074a0cbc44484e906e21ccc36889b10d661ab492691a90c9e1a2434586870146030c19e833f02ae0ef41e082cb1f82274485591030f860f724e8c9cd134e3eac67149cd8bce369c20d8d9893930d340ab834293630f0412b8fb084f731e464090f318f507fe38e853707de08cc1d2832f111213a47f6837101460fd4399802f079a1b440ff8fed0e3a08cc35986ad0c9e1a2c19f8157077a0f04165827b12da269c2f38991932210546d349a79a3e33b43048d309343096c1e041ff83fe0d344cfc257078107fe35481fe933b35b420a8d6892d3326465d90f31961232e25d8968913f232c44f4999893e16824cbc0ff1ea9264e3198e7108f526467a98f3f0c123ba24c0c637051d04668e0811892fb1e643b1496f87821d1c297834d1f2e22a24b6c47108de1ada2fdc11f1fe5046662285790231078e2fd81e3202e49224b4d3b50cc9258e5be8a3f042630ca3d9c7b3188630a463582e118cd255e6378c51122230d2492c3e7278a36f23d9c4bb0cca1ed43d98f7720fa30649328c4891ef249447b8ae6898f028c26385a6922f0e244c3434f922e0d3a0cbd21f25a2047c0cb48fb96020e344cb41938b5e18f4978415b8ac604c48a38193008a056a365c80721c20aba159c2b304fe23ea0f3c1e70d952556195827312a70e049c8821c927b0e241c28976927712d458d4939934e4dcc0f78a6a92630e241c2896a924b0e141c38a68924312ec60442c9859208c208bc117067d245e1c4838712a91b8620383d50a01034618f80d0823b46a408e4037a47a00da09dd23d0275004e2b48012838b03c40e243a18ac60e821cfc039073d0a06317828082db00b40b645e380f21b821a8c3510bc5242602d901c920f03a483947bb80fe1eea3d6d1a90f5907a601381e8847b091c11e490381de4f7a47fc0ef20b5029631580a491f703ac8fe41c58346071213bce4b04ed23de1c58a7e869f26041c78a7e813318c404c834e91df0f9c5b24781816a) (ReplayFast.packedGroup 6 0xc86044822d26220c821ebc0ff099902261eb8088890309d44a943dd896e24821ebc6a507ba12041eb40d587fe0352240d1770d4a0c741b08153200510fe30f86210b6e1102052c0a5009a06a221bd0eb02050d764e1835d225d0f76802808887af44a404443d58b5617221e7c4ad05a50f2e2578fce878718d496f4353a0ce216420d850e81e703cc330431187d23b4c919413b82de20ec09d40bd9b0a02f446d4307a2de0bf61bd9391074503761d480dc8463036c11842f3a3e6440c33a42cd8a5a48ea0bac2cd02ea1742166cf0519ee105c784426397264d4a0bac41d081e33e20b8ce49076e3bb20a5d37b0901046e99e811b1e0e104c782411b881e106478540899fee0222089c0db26e103562d585c722c216f2068c6890d0e0f72061c0c70192195a051c2cd06210226010888923523fb40688089018603541e581130ac2437c1a980c7014611ec38e9102822700847f680c3011246a406880d5063e44e408980d706a64b7c2f491f281ab46a4068802d0236053c06a8fb10d6609640af40d58a5e035208dc02101aa02242b08fed01ae181a06ac0c3011246a40688fed0042044c06b80d901aa0d4c96f923b1096195a089c02d063e05d42ad84e50a9a161406d84ad25be0d4a06acff302ae147c0618089023e3ec40f591a901a200bc7f58fed063e222401080d701b236140b883530c524b7c2db863501aa1a2434a83dd07be1a8c35482d30ca219ac08984f70ed21d8c3ca8f770d761fa488e811a82272aec5d640d5a35203447f6808901860c7c7f9901b079e11ec9d190aa818702248d480d1005a3fb418f88890042030c21b835301ae05d2044c08901aa044c359852f0111044e18f91a901a244e41ea802d0042177429791030812044c2ea817481ab022413280d4822736142d240d59fd60fbc0448ff31112044c8d480d1005a00bc7f6831f0042052c17a807103f6479c26788db02ea126c24f928101a907ee37185811e56104c790414b82ae1bd42ce92c123ce166c31981fb02e9044e7f583ef01123ec412c852f0206479c9a94089a35203440178ff31fd63fb418f802101124e8c91d86030d121a1c351815707de0f4413182f3060e0d4c8ae856b042210fc17e40899fda22247d881eb23520344016802f1fe63fac18f80210c8a0f440a5808907ae115c20486e901b6032406c835302ea12ac35a81fa8113132c1f783c302ae054404484cb0dc6149c291858117f6044c25b8f2a8113132c1f786e30b023b0c701834b0111160620c840f1e89052e0108fed1f6246a4068831f04b2052c89c86a903ef10240f2c0d926a5052e2658feb07de040c7f58ff31f6207ac354815303ca07dc0a587690f2a170440641f789960fbc04481f703590226541808916fd079626583ef0c8e06b40f283e707c61602323c4cb07de06b40f2834b16ca0f945bc408996ca2de45bb8985011212e492c46459fd63fcc8d480d1063e1804351884b07de132c89c81570de9186e297834c859339441db8ef284cb14bc91d426184ca0b241304607a1be0d4a2f3c0db107d05d60ba88da8ba333f42088f0c8b1b30ac7fd8c588a970df48ea815e89471a5c2514439887244922a3cc050a9d1306314817c87eb210461843f187ca0f9c55243c587ca0f9c5f843c387de1bd209fc13f0b190dc606d80c9061d0dae083903080af015c1fa433b8a66347a199ce67082a398a17ac89f1e9d09ee34d8980845308a413d841d0832349213dcd0b083e3caa103c4b714590086010820724220d0a010c131004109a61f3939e840f0084098833a80430c8c01040dd9f5603720fbc34b03cb07944f08c911949071e06080cd061d00867d892110041030e0428439018502ae66e840f19b500867d880ab201a00841e040dda3e61892010c0dd12de02ac44481f72352030c10386b30d5a1a2c19f8153077a0f0c343871d049241ac18182330c0e0e94197802107de4e5c29b844b0c524b7c89282d30e760ddc24283f106e21cbc39687310ea61bac381842f12d2071c68e858f1a35008630386f51f5610248f983710c4a1214397872d0e621ccc1bb87530dd61c0c36889cd12d2008413d866701c610bc0df817b1965081e26583c525bd07de4cf80aa827f04fc66f841d1d7904fe20f841919b504461a58ed6815707dc7d880ab027e0cec094813501ba189c8c083c1077a0444323866b0c8a102417a8269040d0bd6041874a840f43dc2dc820684d34e5c37a421d9a5e08fc76e42118c4e19d417a861c827f03740558fb10c4e0f0419d91810cd2014c0948111a5da078a055cfb1235203747f98053025204fc0558fe1077a0e6c2d1817d0c56081c017840701560ef406e896f073a04420bec00b0c3d04467f9831f0b460e0410e806507de132c37a40ab863e037430383a5065e18142e185b10d463fcc2d1869300a60444134917306660e048e792770a8e05d480c826b12de05f4298854b09ca02ac26586251d321b4c0d6836b0042287c833857b0982084412a457b9a124b4c68a4211a556068c60984c10a8208441a5857b0b1e32a22a0c8ef16d513060f28d01280e340a1b5c1ad13ce0dac01a803b0696354a218c1e31f22002c2db8fae83c7187c3108085027d05f62d8862b22161bec1ec862281bb078c2e8817d01ba0cf434586ac81bb078c19d900d01b90cee51f83bc81bb))) (q (q (ReplayFast.packedGroup 6 0x1748c083b4858b0ed40fa805d1fc61a94357851f2302227c02c83e7058a27d42f489fc858b0f9c19c876f070a288c1128a1a80bb07d41da8059097e259c02e88131112204c43a883f03e2090459693570cea498c1b987b50cc218d43fa405d8b860d8442c8527117e01745e68369166901761f384d91b7a19d42ed8269080a1a642ba87630eca1f7425e84b10eda0f1483e8519118e0b14205805c917f149c213485986c2238c42c8525097622fa471cb1d06d22ed245fc6990aea15fc3e9809d074e204631a87f5177d0d8613e8059113e03ae29380eb102228941b08a4c913f01644f98385143120560f889248c23176c3ee8610886715d42bf8433119503ae1f384bb273e2054075488997be0da45a3487596420da45dc485996520da45e0483d92222f32379c3a7239909de34b86390de61edc330824104ed1d3634b8639107a3b32213c3e724ca12ec3a692cd084d20f63798241276120de3da8874876b0ed4173c6a505ce1aba289c5e51b790b9e18e86a505ce144a1dac967076a07d402c88eb107a20dc474892507162bfa04cc059013220fe41f885906d221be5968925164121665dc8847924a2f1241fca39124a291204cc8eb013220f61b4838714e22494537409981322f044928bcc813320dc04c88e907162aac9934837952a249454b473d87ce28621dac96703ea091e02c81ed12720e1447483b5074e24dc993414b8296132a122c245048e1cf4665480d9ba23a2a122c241046e091466b44bfa56e01643024479a4fa111a21ac629019210d425f847881ab07cc06a480b87ce2c32198c4db0d0a4b4419887690f2a16fa3e7c3e70bd11ef694e8ace8e571a749369161269d0c9e1938fd885130f94144871e80b34c0402c468d87ce1a3202cc74700b11a3629186248ceb13642918aac80b3259c02c40eb87ce03aa1aec3e706b9199625d857e8ca712ec2c987bd0cbd126e0f98ecc80b34eac02c44058f9e175a1b0c4f31f950d762d5840481330f9c474405983ea0d8432983df00b20f9c04488e9264215a4559881b049e126c25790ab09a60d748178585013220f401b8aba8ca702241f388be814719b43cf87930fb61edc05143c58f0a1f5c1f8436183ea01640448653049e202c13e8361078a16ac7ec87970f221dac41f86650cea3f2a332cbc5070a2cb2329c0890a562762312c4d90d3a1a122f4c5270b2f1a5c26a44f38ec61d947bb878507e315d455043db9fb21e3c3c88f770f6a028e31c80a284bb4e540e4d06d1fb101660fa8059057a093c0e4405983ea016412e824f04fa02241b083c51fb20b843c887b5107e18cc5fd43c5811208cc09680eb17b60e145a140eb897611a493293d50a4e1d343c287b5226a109c2cb866500b603ac1da81a309e50d861ae8fd90f1e3ddc3cc85e90cda0e145da435d977a0e14592425d849e022445f825d11c50ca625a939e84bb148c7e587690f2a24947ec880c844b149c107c4d9238d028e525933280b307d402c884b01460af40e4c65307ce0f941e28bed022b12ec2ba902e81470224405405983ea0164112820f0112202c15e865307e20f9c1f2811516190166423805902aa1cac1ed8fdc80b34adc0fa808900b209740f586a90c02202c15e8653064a0d7202cc2570d52180405180590d1a0f6c55f81532276032407b8097256a30440c883770c4901660fa83ef06520c9404b883706c2072489d815300b1028e06180a283a312ec4b04015a32e074400f90c90fc606d400a484f8a5a212a423c0890bfd2106314919708760f3a405c757108e202c41fc4bb01750f2e1e5837282f305e4847483b82664c5c2f54817858a4452173c08905cd0ce63c88765067120461f38a40901b0cd45a847ff8c5644f23dcc7b906c10826013801704111eee1f383e5174d19d63cd87d70ce91ece99683728383038c0e043cf879e1872328c02f263d09de11d912e813f09d446a81a9087201fc04f874904ee044c32847ad8bfe18d431c87f510ed1b162d586c48eab09d417e40cb8ab6032c049474b8c6a0012049c43b004a0c5c34680928bbb17741c6895f0bb91cbe13a91790d8e478c1f0464d84ea1fd432682fc85bb18ac18f917904ea0b72396cff3062a0c7c4a9471b8f920e144bc44f587d213d2388c9fb071a253a386c38d12991bce2d5878d0f263cdc8da46eb93ea29c490b8b308dc7271c1c68b408dbf0e3412f46dd86e61a4e2d686370ea1194e1f286528ceb119c28689288cdb16ac62e466b94e20e3c4b944e181fa133a155c5ab055510e62db84388047138401146698d221b7a138d1a910dd09ae04b87108127024c138826a8aff1a642bf437981020de2328c0f70f75099e13383728c97009436384408c8f18ac13a91432722192c0be46458c6a457a319c639247d18867ec924314f1023e86992fc80b3023c02c46079332169a22ad23f08aa18d448d45eb8ace3f5a2f4cb29163a4e5459045dd94e60e3c4ba45d58b420ee40dd85868ba341341c6895a8b930e3c1c68a748b8326840b045a3887600922cec43b03a20b4c06184a108f1166e61086788b034e840af454d818a4eca289c36102a64012111c5eb0445143e041807f0182033437944f7902e36aa052c0a506850c5604485a285df013c18a42ab8d3e084c2899216855318bc06382ef05a20aa415584730cf112b62d685af14bd) (ReplayFast.packedGroup 6 0x3c409992ab05ee00fc68c8d0f22ae0b0c15f8cdd19ce09447b78fd10dea00241f7403f874a05dc2b5830505e20c0c26883bd25461cec0dd8453090a0564056819f204a1c0436a870320aa1bfc078815f0a3e04cc097811f255606b401f839f089d00fe001803f205a32341a585a2835b103417b8303014e063c2c6807d0e7e1adc23b86f71a1a094416181ac8b1b40fc681444f8ada05dc18281950ac615742db808d096e12d4227858c8b6f31ec64690f30b470944640439f82ee409437f80f103120e7c6438c8d191e09448ab82c319010e7e81287010daa03c40469101089e0a1c1bb8ce8815b05dc119839f195e329c6548ca500fa03c4656825704a2326c64e81cd05864a2c2e2820d0e161c3c33386d50e0a06240568c79096a46ba1cfc177046603a42db84150b4600e41cf9095120e1b340ce84b50daa370c04681891aa916de1198e151c0e384c12b82511baa377c1cf81cd0e124a2a2d9c41f082e3c2a2d1c4151ba6095c706459da12a00e474d459ba04a1c0c367839f1d2513461de81bb0e5248342684595a546114a15cc73b00fe0ae22c3c1891911154625485508af7053c8828019016115ae04284a50aa321ac22945478a6215f2268c081019e1d04268450f8a320d2483e43d58c721a6c7bb879926660d1c1ea42cf8a5e3dcc16786b285ff06ec3a242cf8d4618120eec52f0891013e313827505fe16cc33186552626194402781dd06563f1416786c70e5e4a5a26bc62b261245b4722447b93ea0d8c5044461a1c63e5c33c44419d5a08fc67b443d845244cc17a420b83b2082c04492ec8393072423344278ab618a42d1859c87bb36142c343c5a3361a3c01243618bb247ca19cc4610c190ca606b8328866322c42c340d38bee034a194c0c506250c7667c841319f50b9e044916d05fa0b548b942a7817a1692123c0db215d08ae17e82cb22e5088e8b69315054d082693e844083df1cf45104181818e446a070cad301c24c94385414b84b20aba09ac4a10cad02a62ae8546804f4c04054814b03de04a409a82090aa200bc11187c52252009c3a3900b027200bc09a811f0d4e0c747ee81810fa210f426b866905360a641be83910d5e147c35b856b08f612bc11584f10ec61d947bb87850fd2164c35f8699187d08ae60a857f18490826173814a83eb440c20491f30b3507be802814a8153052c0f78089200a02a489441ef82961a940449005066244a20a5c74706720f7410481ef004e259c123822b1fc607d41e2814b06c20be61f183288297136412382f90976149431880a10ad215d49cf859307be1e1440d8765029613c408f93d086c32ebc517836916290ce61048027084e091c115852503ea0f1419c836106d2207440c830b14bd109e10481ef256e4604302440b93c615ec20a841b1e3d0f76013896707b90f161e28a3a87bb1f2438d899a84134eac104424f8aea102a104c7470412009c0fa83dd004e07bc92688b7004e07bc92688bd0412109c425851f049d109e0f7924d03ea109a1eecc691896303c1fa83291861093e01383dd049d05fe292817e84131d1c0f78f830411109e01380eb097615fc1d38338849f109c2bf420992ce07d412789d9004e1b8c45b8575097603ac1048339185a273c9678b48897f15d4258c4bb041111b62d78e58884f0e449c7440b8d324f041df934e87e310247a4417f959e1dd40bf43c596460da45dd43b5850e3b8a185c52706150d865918b4906bf176c0bf822486732c1445a88b917c22eec185c5750bb6089494f87dd0ede1dc425e84b10bae41f43b287870c8246842ca812120790be65308b4c848f2d042368bd8848b15d4104422b965e2f1c1b48a468413164c48e846683df009c4b387a682ff1f743b8878707e105ae2ed87dc81d7149c98e4099896e31a202cc5b700b1017611d8f0080b305ac2404027804e46a402e402780ba03340608017004e0164104896701d602647f180730456091438b830a813301644b3805d0412143c0fa8747048e0262075c05d12ce01644078385101101763a3805c816f07bc492406782fe02dc305405d80b2017480291290152019c894802103d60be480580eb108e24941c489b481d72ee41c489aa81531a947f186af02a602a2033c6a50d5e0ed402e91290aa200bc80281350252047c13e86a500b2054c1af80a90722088c28f802105f2402c02c833901d6470477284d706c20b14278806713790d864d9892b183503ae1b0842701d50d8655d8389128e0b8c46543399f4a0ce441e8bc0867311a43328bb4866302a40a986050d610b1648883af200102a618e87b906bd01761da86a500b207d402e8fe30d5e147c0549181058a0cc41f38339165a2d0c6de83ff0d3a179219cc3e706d22f6c5e2863f1d9236f2198ca5b05c22912162c875147102a62058361058a017435286af0a3e0ed43178fe301520cc457f838912e64abc7c1931b16563fc458743319b7a1d8c3b2876d044a0f1458340a987ce1a94357851f0c5e3f8c1b48339179216ac34b863f06621e5c5e1876b10ce4abc054433987ce0ce43eb878506d236f43b487950c7e04b445d8575080a09a483e838d0b2a123440b440b86c20b1402e81f5076a238c35286af0a3e3f8c2ba840b164a2bf41448b0d11262a4c2ad8971163e1ef47ef440b91c63f8c1b48bbd05122e9c549932086c3)) (q (ReplayFast.packedGroup 6 0x1f6c3fa8275004a18d435e86bb07220dfc2a186e688ab18d426b4439813e15ac17987b2862f0c5c5a0421f8d9210e410f8b4305e60dcc2d8856b22b61fd4012863508d6198416d8662843f196c17983730ad6170c31c821f07221b6c5a0443996822c4c2b582f306e618ac364875f0f2a499c1f285a908a90bce5a082f308721a4c589443990a215aa179cb2d0cea0c1204fc473168e027c58982f306e618dc5a085ad0ea10bce581893d08720c141798b430b6215ac3158473168e027c5898b03096e132c1f18b4107de3cac30089f905c64b0c77a81eb18c61f1c0d444398ffe15aa0cbc7650ef2065a04fc027160611cc5a382f3168615ac434893d1682019c1b9864d04ea027c348868b065a10e424c91a288e70bcc7f18b4285e70bcc5a38b03004e2bc447a8b4107fb16ac31c87d70fb21f6c3c887930b9d0bce0138b0315e20bcc18283fd0ad215ac449862f05020bec31a867d24a61f5c3c88b4105d649b4589837308e6198a179c2f307fb180c2b442f3965a0ffc578856b0c5e170c17982cd07fa27e22b5cb4103da2d1c2c38b43062f2cb41ff83170a5a16ec1ad83df206e1b9a18bc2e1060907b60f686030af507b63ab92b7201a27e42c38b4315e2084c2b5862703da081418b45878e3a1a8c5a081ed201e21ba2bdc02715e229d44fc8fe316862cb41ff82ab168115ae2e4809712ed15a64098551804e45ec5ae836915e1144e87f8fb087fb42b41fe423987ce08e2268ce631cb6104466344a98c6e00a2241c6a30c0248e223bc6390cda4e1432f445f9b7a3b2438f44538046101c7a483f90af9109621291611fb1113e0f893c6877f009c8674399a7820efc1cc442f80461f521fcc55b220d019e31b85690c62019a079c63701e50ece50a808915f10e7e576808914110e5e5b085e916b10db61d9926082d71d8c7bb87690f3e18e435e83470b99039607180e51c8d05a60b59170815305bc0b480a8836310fc089915e832f136c0cb41ab873e45cc7d88ff300a64bbc1cf81ab1dde0de475382c1068e0cbc55e8e4303420db20d5c1ab04760ecc7f9839f261a0de450181b107d506ae7f9839f261a0cbc1bc8eb3075a0adc0d8839f06f23acc1f58de103560db61cb87390e620db20d8c1b122090aee87f815e828b0aec85c40e1828a03821cfc843073e01ce0398019008e433c0ae43c993fa288c1b18a10873f0e7c06b9352873f4b740af437986f2210c755801b00e60c721bcc37922da4d8a1bccf9904590d4e8b990191f610cce2918512863b009c44b4305804e0c1218bd0ad1ced0c1618b8b77063a0c1218bc31717710c1651c830517721c741998ab5230206bc6124305947202241828b2086670e2c1c78b211fee26aa18ec02106ca2c8218bcb7706c60d9c590808914710c160138e8c860715748ad41af984e30ac0d78303156906be0d78a3901120e2c5904303984e0c0c3a68a38860718e41d286970466459c17b83911d9a07ac07988d518510bc61e083bd05960c3a15dc6390c6e298a15cc7cb12061c82130c0ef218d019e2d680a1090612bc033424986c627ca115c5231269087e8bc827522be0c5c21c837f094e3e441bc417d8c5645e413a868f02f903ce1fc87db0d923d0c55380f3130108664828f78823b1d548bc82d9023908363c581e18aea14947ef41cd88be3e1c0d284cb219a0fbc8de927b236506b62d9831c828f0c7c17e40e1863e08aa069c0d30e4500fe01a803d192900a62ba92b90bad002610f81e105f9000e18183bd057206ec18282f109a2009c95185510012096c128825700060bdc2bd80291cba39946608e391c66372c07682c306962292014c00904b60bdc1de81bb004e15ec0ac8133060a0bc418184d12546154415c800306a6094412b8177005210546e68e691c6a38f41a583ef00721714225856901c246446b640298012096c17b83bd0376009c2bd815902664a8c2298485060a0bc418184d10aa20ae400183530ad6094412b8177046633246618cb9197632641f783c9039a4a2c16185c5089615a438585e10d6e1d4c36a8cb108ee10bc63e83770c120aec8d74009860a0bc418184d100064a8c2a88e631cce0ccc2098cc7005239b2001c2f1060a0c0c268800304b6002417b803f03f6051c02285eb07dd051e01f84490a5502b612d86b2807f000c014c157256a4d7a006c7370c31002625483bd03761652001c00309521544014840280070ef40dd82f7004e15ec1de81bb004e4a8c229848506061cec18282f109a215ac0bb82f704660e940ac80ad033e00241588003007200d401d908d0696003401f81470b36405c765414784ae0944739403f9b363c6c0c79190801b1054006901704ae3b52006c415046616741288e7480130e942b5830505e20c0c26883bd004e4a8c39d81bb08a612140ac80ad026608cc0048d271a22346c03e800d19a600fc66f82510dea49d438e8260807f067c0e682c30b8a083487c80e30b0e32d2006c2571a4900261d2856b060a0bc418184d1077a009c951873b0376114c2428159015a067c9558177046603c481287030dfe415483a8009007e00340d6824904a23352006c34b028e40b41ff800d043106b6665825719c900fe68c8d0f19a2455c161901719b900261d281770ad60c14178830309a20ef401392a30e7606ec229848502b202b40cf90250dfe) (q (ReplayFast.packedGroup 6 0x1acc1ff80b9063204dc2e0841d083e0fd42138db7086a112408585e5249a1584239825b04b201c41dc8adf0c0e0bfc6ba4435925e24cc1858c68884f035411880731f321ba420391f30bca4b7c634824f18e9107e118816b01aa3e6478e86e90bca19c4797441d8b561a3205cc137046205ac06a80730d5e1a1c7cc900317162dfc5cf85a30a460f9c22f872b1e3a2dc45d2845723e602e209bc23102d6035435986af0d121f7c81b857d02320d5c09b84cb083a34a47ac841b1e5d107620f841d0832348a20fcf29083e342220bc38d12910e6e5c48a8f16fa0a244288b6e8463171435941ad989614942918c69021a30c206ac0d502d71acc2ec8a52829f0d1c0d6410ba006098c2f240f394122e140f88ecc81ab042c80180f300e6045406a8b9708920e344c640d580e60ffc31c80f30cb61abc34a86b3200614d42dd80d506b63e6c1c883e70af2459c54390371505042e079865b00e61acc8018f9b170a14d41c8916709362a12079c65b00e61acc35786891f32042c0a7863901e612ec08a81370b9e4f541c584a309922b020a7c6b31f3243c2079cf992006053c079410b80e6170435986af0d2a1a24118810b026e0c140b58c3f05170cd4757416b87fe05ac14541378a0a0f0409b825b21b10a2e2918fe682171abc0398365051608c434a85e50ada119c3ec87db0ee21e4c364863307360ffc08585c706961a0c28e439b811e11ac2b08a28851718e403942318cb601cc7cc9003029e18e407940ab8a1202ac20e84171d75053e7cc86b30c9e0d8406181030942134c12584ce81e703cc0a78f4d1e661044696414f829e3c8c20b8d0c829f103c20e8d1881e7101c8818409015200b406c813f029e0d2c7028e1908323852054c407081200bc118408f93421aca039cf990d5e1a1c34a808f00e60a2c91d838b0d160e6c07980a915b6311c8b3828f872215ea079d24d15c502a67cc86af0d161a1c34a808f00e60a2c91d838b073648ec11986af0d2a1a1c7cc83a50152459c1c880f309760a3c31a857b228631321cdc233074a247c6328ad518da459c1c880f309d20e6c3238c6a8517023c1c584910d5e1a547cc807314b627a45249181087215d441090031422023c19786870d160e9421a8a63095a109c8e9828a892301cc047832f0d5e1a54343868b1f32400c2488899170e2e745cc8a8d0aea07c421a8ba124262b343c78ba31eee20048be4435886a456a248c365011d10d602786c7228613b48bc40a980e6023c35786891f320e341c5882b12ca2b8c56182e9015214942ba84bb099615f47ac44278872298c0798a5e822313fc0b04073822201cc086c10d0abe1abc34487df23ae057c30383d189c20c8e23886b680e71acc30190030bca098c2358557077a434c039424b8bca400c13184490d5e1a1c7cc86b31efe1584213843508d6096c2ea41118892023c7cc85e10892023c2e08f99022211241c689b909b20e2c4b28f7f134a0cd427a4111811e3e648e1408f8042023a086c6af0d121244801910503721792047cf99021a023c59288730cf504367cc80211692008404f83230a4a00847cc86af0646400c57a808f164a4cd404f85750b821a2c730824b0ab215f46df810d12aa385c1e881108497008404f83231f3215d40478b2520062bd435786890a02224c8ad83df04962d42191c08f1f322cc41918c16811f3e6404780211661023e010808e89eb0fa49e284f4811f170404791c5013d023e8018f9910e6179413188290d66400c2ab83bd0782023c12d80728bcb3e6435990030b4a0f0437788a88bc30e344d745d9a1c20f022e7cc1b0c0a305429a839122ce126c55845cd8ac2167a2e4c115049e30d461888410b5617bc61145c397ee0a2461845c18b86047c2e043bb845e0eea2e2c6030b8517062e086b28b87400c1de88a9078203ec03945b786ca10e21ddd315077516ce5798121131916b6335838b071a25722d1cba307fe2e2a05bcbc1179a2a8c05b8be48b3b0c54513459b804e283227cc4f919de08fc75144f9847613e22cac02706ca2db224cc62f0c064e3202fc05f071a262a02fc5950a562da43578b830d121a2c3518b9900be2e3424c8b9b0386249418245958a5a0c144928b828b1b1494014458786c6009c5c7457b8a4a19922b5c6b511b1127677d849d1df9150e25d926524c105e60bc89ca8a6b0ff499944c7804e17b224cc4dd0af240bc23387d70f221de429a8fd88873131c5008439071a254221cc543023e131c500843914ba126409983bd14820e4440f45438a8615ec2b3856a8af72544263838d140115ae8d88543949a290421c8a5d098e28042b589510a86289484292f88ad72904526843914ba0be42958a328a87131c50083a50931131e0108a251fee0e244a8426183420982111d311044510d62b08434821b043437e4499804e4dfa239c04d098d056e805815a887311b44a8843907122892236c56308d510e641687471ee614bc7cc8a4d0d121a2c3438a650872290426c846b0ac2155c1e083bd1466295c04782cb0af20c3c3238a67217211b2235c52f0e8e169c2d082631f121f9400c92c48873157c8eb84010f9a3e24131431789b648b478a42f399fe08fc75b42a9863e224c08e91750eaa1924154409f813e087c5a391810ad5087e21c8af10d3615ac1798373062e2d0c8ad85b1043e) (ReplayFast.packedGroup 6 0x155c45388b305f222aa000c1af011e009c7fb8043006e026c0138ff7006e000405088f701670e4c04a40a180f201f444786c111f9026e445836310c5025603c807d231a42047bc40438002025c04a900b0085025614892ae80870c7c09d4037800220d47fb838b10a9001e7f1812c800314ac013803700ee01f404d807b1b0209d42f183771b22059c04a80a10ada00042c18101093e04c46cf84b9118e0e4c450400180ee01f42f1816702ee224c0e1818b000235ac00380b300fa01dc2c1935f093e36846cf83ef0086364a050c09b00fa01dc01b8da300f636042f183771b22028407c8d6a81373fdc04a803700f201dc7c7810d04ea4e9c9d281a718ae111c18083d91fba357404a809a821b3fdc04a80370b22059c013816d021a4e9c180809b827a026c10f813082db0dd408984450412198c3528284821b01d40d4866304ea457c8ba85910c2a129c0b3864b05da194207cc07d00ee1ae46d284a11b3e163c1d588b2814300dc03b807d0bc601ec6c083771b22059c13a809500ea160c0508da30e86362c6b583b1115a15c445940a180ee01f403d8d8125b6160c6d286b91b45026e04a818b112604f40c48130812b00dc2ae9150806f03e4050807900fa00dc317909711264abc0c7809511ae234c45188d1231a15c43be877f0f521f748b4884d11ba2204192919a812b025403c807d00ee026c486830522b20fa48d6409b80fa01dc04d88ad11ce0fa422d87590f4645a41c28913233a218a04dc07900fa01dc8c685710efa1dfc3af87a90fba116c8b483e9114e23cc426919b064a221204ac919117205bc802838510d900de07c8037021a025404d80a102da22cc4868195020215e447e4195a3360c9418f888f06c6027a0b6c07500f201ec0b6919b0c560f1413a832d2376078c710837f0e76386c2c78e2282db01f40ca88d10d022372086c07900fa249c4638915231a15c43be877f0f521f7442688a1064a466c457403781f20284118810d118e238425a803707220e4c94788a0806f02842ae816d012a026c03c807d00f638ac7108e2705a200dc25281bb0f61043604d80a1021905b68dd854d1d2904362ae8075060600dc0b689a30ada04342728fdd046a228c0d688c0846b01f403d823511ba220434d8393268108d68b581ad0eb24d9c44d42318aba03e404d80a100fa01ec459892704620c0c01b89a31246151431b860f1fba1ea444787db24a508c603a855309ce1394086410180f2234c49189270202243210fc1950312231c802838510f106260ca8189118d065603e807722ca06b43ac87771259062603c891511422a04485416f80f222544768507121d04f603e807b1166248c493860f0f521f6c9c9888f02de1a941928478826301f447088dd0d0205bc46840f98312063435b82a506860a42047c07900fa01ec2b1808f13a603e4152829d027a387c0c48130827b158c4498465074103e68c38f83027a164436980f90da64d84309807700f6315c9d289011af904f629785630b4201dc03e813d0bc6274c14d8d73052e362c13e83771b22178c0da807700fa158c2c48177032a35dc6b586070b4e23fc221824301fa321a0cac58902ee01f403b823511fe35aa09ec563032a461c7c1816f274e23c2098c343043d03e62a488f0811f274c098808f0a5e451c23a8492811f14bc10f813d07de08c4022856301f21aac04785a7098a007489942318262451a07cc5630b4e181c07c41318262087a0d7c1af045314bc039421f8522274a0d7c1af043e008411480730a5a239c30888f8845301cc29682910a3e01e403e82310496239497d838d04523e043fb424b80f226a2118c2310ef61d9c42f885b09ba24fc436423180f201f48ac8f6d11c9087e0d7890d11fa01cc03c807d0a7a1dec3b3852d060a36f448c41af804206bc04f8291255e0e343fd41af8042087c0d786b7255e156c11587f105f21fda115c55d0ab21fca10fc2910d6e076c2ad838d043d08a61f188ce843f216c42b82f910bd06be0108290835b01f403b807b22ca4654307416b804e1faa09bcb25011228f208ec31f05cd045618f811c810b4bd41b940838106021406680cf24290436018874925c1042e34e86a11421035671b8d6508a238ea05cc7af0a6e08a2047c43705e9012615780490a7101ce35985c5004202e4801808f15e6035405c9003011e01cc31c8aed0b56042c10f83ff08ee1d441ad84af15d215b42e6410b8172400c039811515d9023e05c80d500e6023c8428535165d023e06a80730c7202e408a821f02161794086856d08ce1f643b88793011e08ac21589f281ab008405c8b4d026e0dcc06a80730e56093c04f810d165104de05c813700422d3209bc02101aa02e42e08137013e06b40b58b1a835b4bd48e28b2882d7035405c809f051201ca09bc0730b56035405c85c1021a092c5948b1b09b20c4206ac0b900422cd205cc0d5046202e42db83b90462035435785c100e604dc05c85b702d6306c62583e70b560c6434a8c45062e149c1c58c3d0bf22b1c2e98bfc82d704dc11880d51f3205ac0d685230a4a06bc1dcc08f021505ae06a823101720c6409b80730d5e1a1c3448f99077205ac37485e5060a17242e1416b8462035409b86b3077230c403983ff01720c640b586af0d0e1a247cc8f1d057a17240d789a102150ee603980d50462))))) (q (q (q (ReplayFast.packedGroup 6 0x25454140a180be040402e832f006e01cc28f8365004e03e4079857501420e2c2588a8d16f6174c17c859481e704041b28233004e2e1c0798b8a81f3017c1978101006e01741b28027025a04342ba80f8825b2e7c5c28b7909760e2c17c939f1516174c2a0410d82021a8c02f832f006e0174039851f06ca009c0f8812d117e07440868b7c825b2e2c5bf838b05f22a442e98b70821b0d941198027117e0e2c32984551505040602f836506d2009c5af810116c609dc45f8b612082131a080c02706ca0da402f858902022d7c557887b1fc62d845ac852507fe025414484c716aa14b4229410180be0d941b4802716be04045b188bf098e14b426f884926d10406013836506d2017c5af8fe316c22d6414483f916a9017e197823300be15a408081098aae11aa080c369004e017c1b2832f046615a45ac8f730d462d841ff80930af21a545af80c1098e032e2af846a8183148c271405f865e00dc0398365004e14bc02f838b1511017e039852f00ba0c141b280271706174c5b48027230202945cd405d8a5a01ca01bc0730126009c28f805d0a5a14bc354803701822e5c04f81f100bd03061198027018218140658b8501f32e2c45f8b72819715bc06580f916f22e7c25d8ff10716164c5b58a8b0f0a1d940cb85b3243d03e62b7823301f22dfc25d8653071618d454184d709522df207cc56f08d24f4c2278ba516e20ba443e40cb95d62be42348af28183009c7f180c10ade032c5758af511be2bca065c0271fc603042b784dd0466032c4438b7b16f20a2480381f116ca1dbc31687910716484c35b8a83009e0e6a065c0271fc6030440a8b9d11220252060cb85170e2bb45b981f107ce16ac26d89d50b7d00de297852d0a3e024c1198365013e03047f18037165e2c7443083e727a6136c27783730ed2189c3ca86eb009e1ada01bcfe306ca027c350856f09ba0d9407c80cb1692084c1ff8037200e496c214877307c61e7c58a842b0b9618b431a85a90b5e18741b940cb8d42032a07ccb23164a12cc18d9006818314bc1b2809f0a5a0174354851f012608cc0138605016615bc0608b29164612ec3298593119618d43c282df04821e44537921309ae0dca060c52d06ca14bc04f80b30d42024c2b784dd0a3e03045a680cb927e1d8c7bb876d0a1d0306350856f09ba12ec2c987870ee214641a4857a81672cd459788bf163902860138b7f1746227404a405d8126009c2978fe126be0284119802707760172052d36f096e14ec3b440a18dce0d9404dc5710af22e0a02ecedd046e017474e409381360d940508b390042024a050c09b06ca024c01080730a5a14bc3738b2b163e027c23483e7167e17a4275409b8126009c0398b8f00422bbc0f8852d170224945ba409580020c2a049c0270136024c5c680951ee5024e013809b16b602847f1809306d22bbc052868b17020cfc08f8139058a2dd2052c027171e403c5ba83e70bd22e02050c09b004e2e3c5ca827717221a8c7b9900f171a22fc5ba409b86ce026c5eb823317a20b3c13b8bcf17a622fc351900f176d026e1b3809b06ca2c047b280a081370d9c04d8f73201e2edc5e780a117ae22fc5e840a186ce3dcc8078bb7179e3f8c0498bd10f9e2f0a04dc36717a21a8c04985ab0d1607ac04a836706ca2f0c58084b30f361e442df833f07ce04e45db40958d16009c5ad836915de21c41c4898880bb087476e8f9700b9024e0138bd306ce2e42048c0271415023e0138aee8093201c024407d81820334189407b804e4f6203cc38511f501de141828d1cf101d614d820a808712e425440078b62007a000c001035e001c021838f1069010e1c48001835e00043f7809b000206bc03a87ee806f15bc7b684dd0d3a0ffc2928ab6800f010c01b8007008601dc03c882f02120e443224007808601e403e80070f561dfc01b853d00ef0e240d788aa806f00dc0d783891159001e03e807b00ee183c4228007115d01de0d783891181010e000808f0efa1ea403b8043100501de047877f004e01da047c03700021fe403c807d0a7a1fda03bc0010fd618ac03b87fb035e1fbc01b87dd24a609d431a8f7d036101de01b8001035e01dc3f787f9016605aa03bc037000206bc03c807d07120e344568855063e46343be87a900ee23048ba84810722401404a887e80ef06bc8b488b880eb0d8c0b54037806e023c2c480cb00ea06bc03b88c7011e00043f78037114645ac3ae87590f1a3ddc1c6885505ba029445c81eb0b7901de03a81af006e0194451862b03b6229c00087ef00fa01dc0a188b9025a0fa42d5838d25e621540f580a480eb0e240d7808f006e000403a807d00ee024c3f880a1100a45943ac8f77070a02448ba8391000241f43fb40a1800200dc03a80930fe21ff4047807d02863d1c096409b8fce02243f0802706ce1faa047c0370c5606bc04790091165023e01b862b0002402404d4043a2d21ff201bc0010ba600dc021808f0142248c2ab86b7052202243a3882506ce226a050c07d00f6183c3d587a90ec21f6c9c9918511a61d1c440408f811e06b41c487f0808700dc2e980010086023e1c488028087010c000808f1126155c04dc3890ff5023e1c488048087000403e83890fee20143f88575112618bc606822b025a14842fe89830eca37043fe40378ba606bc46088a32306231c449862f03b6) (ReplayFast.packedGroup 6 0xcc11f8cc7001e0d9c04a8c95007e060c0358cb7033a0daa035c033047e003c1a580ab1959016e1198e8103ae3a141659012807b003c019834b068e08dc0288233007a3a040eb8e851bae0b2c462815500e500f613e800f00660d2c1a3823b012a00f4149829919e63bc46f78d8f02a203946d7812306ee389201ec00f00660d2c11f823b007a37bc7cb8cac807b009c356868b23aa0e02019c033077a01f2019c07d007a01ac6798eb500a2003c1b3809504660b2c71f86ad013600cc76a80ff061e09f402d829f1af600d4049405b800200f4028806b19e60b2c03e8fe104663ad43568095013600cc76a81350bea03fc0b18e9f057e0c3c13e85890d1638fc074805b1d1e1f0c6c683e11dba07fc24281a304d900ce2c4868b1c7e00cc2c780c906e23b740b182a1070215f429f86b68137472c010809e806716242c780331db9024e0cd81b3220205ec70e407d807a01ac67980510466009c1948285007a01ac007800d046633cc028824706520c3403e8eb506ce02548e5809315fe161404f85751db900f60078367012a009c672803d0136472c57f809f0aea3b742be80eb001a05440aa8ed92356148457e40eb822600ca055c02723a9026e672809b02a23fca04dc03d19ca003c1198027001a210c289403d99ca003c1b380950466201c6bd807302aa055c6f28e3f1b5a067c08280e3030600f48184093804e07e410092350f11014604d80210136024c34580510d664cfc7f180510136009c055832119e502ae04d8233004e4c540eb80ab01c3210c07040ab80be026a028c0eb0126026c7f58fe3001e0d9c11980270d5202ac02880f908121ba429b91030152044c9cd813f0f760d1c22040f98466026c055805101261aa40758feb1fc6026c0078367004e0c840b287bb07de040c33984f88157024c354809b004e08cc345833f03563fac7f1800f06ce0c8419e80ab21fe054406488430fc6102444687270a1a2ed42938bc48157026c049868b067a009c7f183210d5208cc0d58feb001e0c74080840901f202ac44980568203009c0f240f981560fbc23780f8815702ac1a3817481f3053c0e540eb801e0d9c7f18be101262f1c04d8feb17761a2c43886870d1208cc013852301d614bc0d540eb8136003c1b38bc717b2093c17c8be3175e0054396409381363fac7f1800f06ce3dcc357851f01d62eec5e38bd917c20be42f48225049e15d45d783df0ede1dc45f1929f15261d943bc8787095e266c8d08fcf02f2024a075c6af0a3e026c7f58f731fc6003c1b380eb17b62f245de85750bb61a6c26c8dbd0fba1d8c9db8ff881d71abc28f809b1fd63dcc007836701d62ed45e283e701f23e9408681011795043631e84248203003c1b3809b004e189c9578995071e0aa454b40f9801e0d9c04d83e70d3e084c1cc8bcb01f23fe495d82190fae12d404987911752174c90b8a9681f30e44079c31522e503ae007869f0d5e147c7b9809b1fd603ac18284b307fe15d43d0879f0eea1f6c536851a81d7003c259897d1b79026e007809506ce026c5828fe3160e2bfc1ff84b305561e6c53587910eca18bc38f8afb1b7a445c57e409b801e025401b8fe300e6017428f852f013e460404d80eb01e6189c95780f90f2a188207cc7731cc2174411285ac81e70dcc935878f0f32064c41c40eb812a00dc7f1805d00e6147c297809f01360fe4050c3e51015026e5a48b23165e15d42f482f9049e4a7c1ef83cb1629017e7d8859d22e5003e119800f08da009c04d800f0b12017c297807312622b9a04dc00f046601442978027112e3dcc345852f004e152a028d1cb0c36438c297834d21fe29a4235400f80a2009c0798feb001e2e6c1828fe317321a5c5cb83e71706190c199400f81e63fac0508051004e003c5b18b5716be3f8c1f38396801f03cc7f5800f01420144013809b16fe2e7c0608b8a81373fac0138fe301362e745c38b7b018314942798dbc81373fac013809b01d62de41af8b8481373fac7fb834f0ba6026c144891681372d945b385410bd1003e04980f300a2009c7f5800f17360c147f1802717321a5c5cb8b830c86026c060400f81e63fac04980a100a2009c2b880f916c62dfc29384db15322dc45cf83e7127e3cb43b4876508521e543c28aa91fbe164c548800f131d03e604980f301423f8c2b88feb004e03e45ac8b8516e64f4c29383e709b62a645c484ef16ce189c3b28f810f0a3f7c4c340f9804e149426e80f9173a2d845bd84f3127d03e634c8525004e0ffc567817f0ee62d5c11c8b5e81e7028404a8051004e2b9c2a88af91fc62bd40798aed02fe024a079c0271fc62bd45798aed05120fe457440a1812a0144013802100e6027c57c852d1fc62bb45758af50f9e2bca028c0510042025402e80a080a3009c04a80f900a203ca050c0a1013d014607c80950cb608cc013852d1fd6027c5768ae7097615d41718389093a25ac186813300a103e601380f902022e5c80782770d462e62080c0950a4a009c7f58aec81f3025401380f90142149c5ab83891fee261207cc095004e027c5ae83891fee262a079c0f3013e2e5c5c18305279a2492079c0a1004e03cc5af8b8516f217ec16240f38976009c45f8b7316ae0e9c2bf40a1804e2bac45f8af2812b017c080805d01423f8c1b28027230202541c58a8c812b009c1c58831150a)) (q (ReplayFast.packedGroup 6 0x13a03dc493029a169a033c067179a001c50d808915fe009c5ac807b007e0a2c5e3407b800e1c7450d4067804e2d640038a1b01122bfc18c8fe3274648ec1668bc7007e1a5428f80150b560f9c342838b03ce2a5c317838d255e2652032c55b009f019c032804f00f612bc1d08bcf09762f5c25a8a93175501ee033806517a201ec5eb806500ce03a4033806504ca0b345e78bc304d2005203dc06700ca2f445e1807b17a6021c03380650c02213c8e5801504d22f3a043c06500ce03a203dc06700ca11dc5e1406780f6019c043808f18be307c0528c36811f021c003900d14a1021e0338007010e01ec047900d149e12d4055408f811e01ec225808709960f941f7809100e64d7c1e08f2905b604642a18aba8157001c51b826914850246047807b07ca001c0438305149e316438e80a5017600fa047c08700f612d425b8c58810f0774027407b809e0774033804f0a562ffc5f7807b18020f9c5fc85e91fc6300a03dc04f0a56301c027852b17fe2fe403cc28f0779019e99a804e80cb0194055806500f62ce2032c0650122019403d808e80cb01ec1d2806727520e1c033808900c9019e03d80c100ce022459f804f07261a6c1a283a500f22c44079918704ea027c25c80f50d1e450c01286350852494c21687d705b61d6c38a808708b103d613a862b06f60bf408982d9087d03ce033808900f601e458880c10dba2cfa03ccf83009d019e0038079009e03041a283a5022a019a03cc07b00f103060278007018201ec7fb89f68183013c06088931f0618bc89e807b0112126414082fb163e2c44257863507d2494c3eb875b0f4a117404380f50cc6099a060c07b009e03040039335148603cc3798a3681e7013c4fb8a4f152614bc0ad40c180f6022413282cd03da03cc58f407b86c6013c01380071416030429783a111e2099442584af0ada01ec8178b908183009c0808b750b0e2e340608b808203009c0038a0b0b0e013c3f680ff109e0b345c083df171a2e4412e807a81ff426c348852d0ace23c430383dc80cf013c21c8a55029218dc0338751145503e61fe88f481e705a459540e9800e2872055c089015502460448007012102ae0038a50809f02ac003804f011228741c4894a815700840274065800e2792027c065071a013c59c4079800e27da027c065071a0e2458085dd00e6147c0278b3f00f214a4428809f1622177c265857d0dce0f940558f2909fa36ea03cc065071a0e24580804f167e01cc58f852f013e1b9c234404f80ca17741c683891602013c02e8b1e809f18bc35b8865201a013c1b98675165501962ee897500f226fc07489c10e3a0192074d181138a0cd47664065800e252a00fc5b9005609e41958065003e20ca06fc0070871030e0dd83a2817f0d249e140b78c7a41fa059cc710c6e31ca055c4b5030a061c56b919f08b9025644b930c80fb026c04f406b9f5612ac2d883a880cb0cac38c400380060f0202dc171075a0ebc72040518a4a15fa01fc05100b62f24044803f1661016e02d8b3100ca0e2c5614065800e4934524405b811201460038a48807f009c1b18b86802b009c5dd8015000e28640448bc1007e2ef4425851f0a5e2ed418284bb005212a440888e8807f00545e080071432022457e828b16ad00565dd803f060a3f8c5de85ab004e2d5c0038a19011248ec9d18afd0a3e1a243438319176a15d482e824f0512079c5df8015174d00fe0038265143100ce0d082b704c21c14019400180020ae201bc001121100ce00080be801f030c3278135094206940fe4007804e00cc003823322da0d4a003c007006608cc013805d0a5a0de2003c00f0466009c01983bb001e025401b80510466009c019916d007e2ca4039852f166a2d3404f82f909b24f2c58d800706e500fe007803704660424028800f012a027c25d80730a3e10cc059400f807e0254028800f06ce01f201fc6a31ee6016a019c03300ba00fc01980650466042401b406581be025401f800f00d60e44028806506e6027c0558b35042a09ea055c57b04d5019605b8065007e025404f80ab00a2025401f803300e6147c04f806b072215fc05940e5a19e056206fc0b7012a00fc04f806b0722014456880b30ba602ac2bf40b7806600fc01b40ab80a2025404dc4bb127500fe0108033806601ac013811300a200fc16c922b062a051a01fc03f006601ac8d480271f623fcc02981290f8a0c7c08986a304de4de2049c2a708d500ce0288033046618143518f73201e016a03ecb0b160e09dc582406b80a208cc019806b0a5a3e6a035c051077a08cc0078367059e016c03588c917ca2f045ef83e70a4e2f3405b82f90cea10141728bb307862faa035c3bd00a208cc167805b00661814007836700d60c1425d8f990a3e2ed425480f3177d01ae1de805104660b3c02d800f06ce01ac5ec8bc50cea45cc18a8bdc80d70ef40288233059e016c0078367117e12ec2938bc7095203cc5f1405b80a2003c1b3809516162bf458288bf013d00fe01980510466181201ecf13068e3b42019c051001e00cc11d8237068e00f402d803f05e63e5c778403f80a200cc11b800f068e00f402d834b047608cc01f8cf31bde05440358117040501ae01f80330476003c1a583bf1bdd00fe0288033001e00f41a5823f0466009c165882306e2071c187942901be03dc6568c8d220a) (ReplayFast.packedGroup 6 0x1742016c00d0452027c0168049001a017403c8b1c809312ec039851f07ce469c41b402d801a08a404f805d00e6147c59a8b2909b20f9c2778a310ed21d8c1b987951eee00b402486010872490c53e915b00ca3d840b5874a80930034114809f00ba2ca41f3802d00e6147c59a84d909de1da43cf874f0f2a18145a882330d3a0ffc2d5925b0842108c2e385cb0b7e15cc2bb84bd00720b0c01b402d80ba00345948b3500e6147c7f086ad16a21a5426a4021826a0fb420d8148803f33ac66f8ca901ea32d200ec4bb040d0036010802701120c7c00e800d1fee00b419e8ff3003e201c87f8feb0252055c06280fd03f6236c905927524f6053c02b401f803e3fcc00e86b302a6472c024401f805a003400e80550d5a0ce406891cb063e0cf47f98053005a3fdc00e91a90042009c04487890df6076400f830722e6031c16c80c1025901564b6802d805a00740138ff300aa016402481570d6501667f9815300bd01267f58ff3023e003400e8021004e047402c89c9009201d670684151c2501667f9811f003a0084013811d19ca32b4024c34b0091015600e91ca805b00748e5831f067a3fcc029801d0042009c26581811fc60bf402a831500ea1adc59d80c9028d003618f833d1fe6014c08f801d0042009c08e91a9011201643518409080e440c06d80c901b2044c01682fd21fe236c882820b01720a6c35b84fb250200340244059a272085c1378e9901b2043c2f9404b93a63e0426540258bfa102200ec31f0042009c0448007067a007404980251fd63fdc04a82551f36029402c804b060d025600e86ae81270074013805f9fe605448ea8094804b0074012815f003a0c7c19e8ff300a6008401380891f12024a012c0251fe63fac0138021003a041418f833d00a6047c08e808900be3e247ca80c50192210c35780070042009c04486a300921614204888d0e4e143420980e91e0d017e00e815e80b3031c15d404b9fe63fdc18f91a905ca016402a8025003a0cf40448f9b0c5e012a02ac31f067a008401380e100bd012e025846102bd012e3518361044e214c06840259fd6007418f833d0112424402b83ef1f421a1c35180250c623e7c7cd814308de09c41138678803b3fcc08f86a9003a3dcc2968048803b0c7c19e8ff30d5200740108027023a3dcc296815702a6015405b810d248a1054088834b068e37f40258df08223376c75d834904de044c756410d8042009c08e831f067a3fcc354801d02ae054c7b9852d00aa02dc1e6810d1bb638dc75d83491d5a03840758ea31d820edc098410d863e0cf40038021004e0d2c1a38dc91bfa37c4089884301c203ac09684cd1bd638040e782b5034612541e38d52816f328c1a58cda80ab3fcc0a9815702521aa418f833d000e0084013811d01120154086834b069204442088cbb19b2038405b8cd682231aa47f9812902ae054c0138021063e047402a810d06920d2c19e80070112044408980e104de3a9405b8e3882231c9c1e68eb0821b0c7c19e8ff300a60084013811d021a00ec20881110e4e45cc0ec870682230c7c19e8021004e047408980e104de372c6f68e071bba0ad411e865b025904360038021004e022464c8c9d068e32840708c9f016f0edc0f740558d52103420d8055194a327489c8403068e044c65040558d520d2c1a48cdd19b2012e89c8113080501260038021004e02241978a03073e28341628a06803b13f484840178d66159435a8feb0092012c30186af0d12005c00e83f309fe1944365816080973e6c02486af0d12007427f85670aca1ad40b0914521c2052a024cfeb0ace01cc2ff404780b6103c55e401d8fbe14049448357008e012435786b310961a9400e914504b2096c2264049a476132a023c5010fbe0d5c2829289002e011c10d86b500e61acc02482af1fd614e2024c67309ed011e28085052512011c35786a50d461a2c08686b300e600747ca80c5108604ac905837c808f0d3428086b5002e1abc35186a5003a4364024401d83ee040a00bc7cd0abe1ad400d8017003202dc00e8073009614140238053009a015422682ad1f0a100c20382c702ea032435586010625012e3e6804b022105d635886a30171015600e805500a60134081844d099619cc355843c82e706ec1a0417181ae3fd20b7d319027905b6293821882d710a4796811882d302fc83e41679fde3f2a0b1cfcb10ba3d9a0adc11905a5053e318806508fd05360848892829338bc7af85331ead051e7e9818107ae196433b41438192160209fc9d908ce21da092c9fb141e0d8c510404f824a4df408a804e805700ac01785b9027d04f609e85a0827f00c413c81e30c46129c0de413d8c0e0d0209dcd850681020e9aa89d30b6a020c04b413987821adc07b82a305e104d6697833b196d04ce7338e63082a331a098c51500cd04b6421811309a504962988446809f153c02741238aa6013a08cc43b009d045e0b9804e822b1574027410d8ab2013a084c557009d041604481aa8013077c00440ff9cfe03fa070c08901c10406013837881eb001c83140f3800e0dba004c221001102de2b2842e80ef02dc03b8d7f04fe362203bc077076903be90c812481d3019c1c98a088183044c62786f0816f39e46b882831cf902ce1c9857e815702dc059403381de00ca052c3f90e59024644189b2811f19141b94087a55e))) (q (q (ReplayFast.packedGroup 6 0x149458584bb095216343d6837280873f8c0018043008b001c4f74043813e010402c81e10f063ddc2eb80850c7a001c4fe4041800601040218045009201361c480668093000c04f80490c6a16342eb84b50fba083457d40498006012404f800b009e0dcc026858d0c7a21da027c09f0a4a15d402692bb0722457a026c4b5000e27c2024c0030bfd01160658043808a157c29480410e8e09947b986890a020f7c02184af07a615b4024804d162a072458d404d800612dc4ec4049962e12dc5a840438006010402488770006013458280431699013600180bb13b101265798af901762bd2022c0410a5a48ec013800300fa027c02285750a4a164c3c18f77027d0116001806715da2cd401f80438726128a020c84f1fc61a8c7b98003013e01f402c858d0a4a1b0c4ec87ad00860dca01dc249140d00b65bd8363026d00ae0e98b28804300840158007001a27ca010c02b004e0082015c019004e0224132852f109600a6001801500520d8c5948b2516460ffc47a85ab06b100a6001801516fe2dec0518b788043000c00a8363000e281a00fc00312b2005200cc003002a009c00689588007007c01083e7003249340018ab90051008600c924d00ba003400185d0803f017400c924d001a000c2e8802b00520e3400f805d0042000c039851f0076275c01680908077008400180730a3e12ec02489cf048a26da016c7690ec61e543b6820f1fb226da015c02900060e9400c822904661b7a00fd00d0033000c0148007082e001c02e8003005200b400f8007000600643b184d9003e00ac039851f006b1db47bb857502d1007e015800700ba08a4010802900e6147c52d801f060a136427887630d8a2962015c0070452166c01580070042000c01480730a3e01740138a071422250c085857507fe3f6c9a64019805201cc28f80188057001c0138a0880431c747f180df0e3a000c014805d000e00840158049005b0e344a3402b800e1c74001802904521c32010c71d0006001c0068710803f08a4001802900ba0e94182812104bd00667e5934d07ce253a005c6970d3200fa001c053005a08a4265802b078200b417782291f2e014c0138007000610e400e8e4f00e600340a98205004e405c003817704fa0a8414986b70316007c0458d631af2355c07a8d8280070f040158f97005a0bbc1148019001a001c01383bd0596014c0bb805d00e60e9438e84e905ee095c00180b10d5a049c0a986890d0e002c92e8377012e03741fb84d10dee3494020803a801705dc00686b5022a062c01a820b0042002c30f8fa3009d00d602e83a526ca1efc8738133026a010403a8d9d006a0ac201dc03b1b35010620a8da7007700d4035402b808a014c01583c105ee0ef401d8295027206340c7815906a20e0201dc073077a00ac022803b02a6014c01681dd07820bdc0bb800700ba0fbc26583a5008100ee0cc803b032101161e0802b05ee0ef40398157100e01540cc803b86ee15aa015c02d077a0f04165805300e600ec02280fb02ae0c3c8a3819903221c7435a8115010201bc1bb8063012e00ac218403b804e014c1de83c1005a0134114803b132e01741f78177074a018c8678007008310e412a801d00ad00ee00c8053005a08a426583bd0782013402e83ef000608a438e823302ee00a403983a5004e02c40a9805f00ca010401d806b066a38d2035d0950562068c7084041804e348c6448cd3195233140d1804101c606fc8808703050e1cc467580f31ede0d2c66f4065804e08a400683a5083601940738c7d18fe32346458c7904a2163c640834b2711019636b86d90e621c140798065198e326412889ea80cb0714812819f1955017e01483a500ae017c6418ccf1a1232fc02081a30b1e44040e081f30131017e02f8039006a35ba02fc0ed082a009c03686cd0da21b54382873301e6017c6e48e531ace0d2c22b80a901aa023202fc2b12332380202bcd051caa37fc2438e88803300641de812f02b2259c867404d81ee029c00c804d004e0392029ca9300a601cc28f805d04520ef480683912302015c0438027000e28d412a8a450432282202bc627012d014e8c0800d00a6180c102805d07de08a41de83c1061219bc3398083012e0e74043806b0a8e001c12a80570af2102a02bc02900e6055c0aa8617066e203202ac8071595014e8c086ad0d0e08a41de83c10612025c1ce915d01de0842014c00d00ba08a404f8055201a00a458e8b3500922cba014c00d0452027c0148055201a026c38e805d00e6147c0298057161a058c58b4057801a08a404f805300aa1c7402e80730a3e015c594859716a1015e114800d013e12d40068229013e014c02a871d00ba01cc28f8575048a164c0b38b2480ab001c029805d005201cc28f800d13e227d44f989fb1f961da43ca80551fc60bac4fe405580ba00344f98229013e012421c40538052003402e80a10dd900a6014802d845214aa014c02d001a01547f18b4d005a014c01680730a3e00345978229013e12ec2bf84a900520e44047405580ae00b4039851f001a2cbc5a484bf00a9015e02b802d001a46045a64059800e27d202bc02d00a70034389402d805a4034016862d0d6e0034114809f00a60f9c032800d000e27d42b780730a3e4b443b1876d09b60034013800713da02fc0b6405380a600b202ac229013d014e02e800d2302) (ReplayFast.packedGroup 6 0x96c014807b02362af4051808d00c101ee05281728073002c01c807b013e037c31c80eb017e024499987d90f26171c2d58b9706c6021205fc41901c10246048808505160142048c3af06c6397c02080e680f700e400584af0976032c1ff85250aea024405c807b075e01ac0438347069216ac2e5831b0a3502e605280bf07e1024672f86e91cd501ee08d86e90b15000601384af109648ec006807b000203ac01cc0e5006e0d8c5cc84bb174500de03984bb012d0006006923b095e01ec425802707be038429b82331cbe03c400080ef1e1a068404880b91a26098c12b82511e923a44763848b00720b0401b40ef846648ec425802707be12bc03d8537001a038472f8001112e02468708f4a80033be41db80011e9a02447a4858f012e021402680511fb20f543c7409182e23f1a000cef9095e123432e804d0122163c0008f49017e3c32070c0e101b9014e029806681db3c641d68efe81d710341ff80dc81d30ffc2ba8f4881cf12ec1828b8306ba2e5a072c09f09762d42071c0290033037406a83e700310386292809f01be0e1402880970516021206fcb9b06c6013206ec067007e032c1ed80d4817700fc25783df017500a6291802881ab019c5c28363165d032e03380cb1715022e003808a81970d8c59a40c38a46149418240619e4e36cc78e8ef71cae365c0308489030600ca045c439097602f202ec05d00cd01f6045807d07122502045c385071a022a046c01507ce0f8c04640038006030a064c0030249031e00183c88183000c09640bf800603aa05ec0030ad102de00181008163000c12340af800607d2054c0032739029e001913a814b000c08940a3800602f2050c0031085026e00193268133000c501409780062f6a04ac00317cd019e00180668127000c45d401580060052048c0031185023e0018a16811b000c5d7408b80062512044c0031335021e0018be4810b000c5ec408380062c1a040c003161501f600189ee80f3000c582407580062f82039c00317d101b60018b6080d7000c5b140658006277a031c003153d01660018aa280a3000c5ae404d80062f7a01ec0030bcd0086001855513dd00260018113066100160068009007a01641b18005072600ec010809e80772c74568857e800b002402c8363007600344278393000a00fc02680ff00a2027a002c00900b20e4c01d82cd06c60034031809f074200144bc853512fd018e001800900b20e4c006836300760b34013884f0a5a018c2bf8f13166a044c27686391eb9018e29284a3166901660048027007a003402c805f870a2baa02cc009004e003499a8930807700240068007007a00d402c805706c600ea02ec007004e11ea02cc52d1075015e002894080ab18a40ad404d800a25ea01ec00300120134003800d06c600f41c9802713ea148c2bf85690a5e3dcc35189fd00b2015201ec009009a0d8c00680570e3a00f459a8523009100f6004804d06c600341c9871d007a148c01f8b2f07ce0c9a01ec00d001201341b183930e3a00f42518b48807b0f9c01e4057801201341b1800d0c061acc24c82650a3e027c00183930afe4c9a026c04d004e00340048057013e0e844984057804e001c379839e807700240038027001a00ea02ac3ff1e8101361c2800880932d345a88b3507ce058a01ed1a706d900ee1c289ec806b001c013803a8013000c01a80090092019a01ac003001214b400a852f0a3e00343518035137615a201ac00300ce009c003803d09b200d201ec0030d4626ec50140099f32000c02a8027001201040338f4107fe2d840268ed1007a1aca026c017004e0d1c1a58f131c1e06dc23140098006002400a403d80ae01540138f6f04a609341288eeb1a423a5c1598efa8013000c02b8055009a009c006806700b23d041ff8b0716c20c6402e80091eba195c27682d700790026001802716c201745f4806709b218ec31b805f1e260024768834b25421e745ed856d0af204242cf4009800600241aa405f8016009c35c839506920d1c05f8f591c1e3b443b791d5037244147b787c11c5a0d046dc8eeb03aa041c37c405d8006009c06d81131e260d241a38e0f1da247540578f6f0705016600191f30dd210247ae8f5902261b9202bc00300aa013400380271446280c21c81010c723b447ae834b068e383c78981b720ed0156001800d00aa1a8c4258f730ad21494033405580aa000c0338523002a14941ff91d717b5015600180670a46005400b804d004e00342d380538006149404f8bdf17b22d745ed835b0d3618e418c85ab0a163a1a027c003001a0b3c2b4404d8006001c0068fe300ce012491d804d0a4a148c2b491d700290136001806714460ffc7a08537008207bc79340498006009c28f852d0a5e005426c804916be2f6401ac0350aea17c2024c4d907ce3f2c3b487630e9e3d9c001802717b600d45b0402f805e01163a4827306f5010600b85370dc1001602080050a520fec1c4804900060112024c003000a14a424190030092019c59a803f165e03e4576404980060014241800b0a520e245858b07160a18e41ff85ab0b8e0d6c3c9856d0f6e3d4439a404387fe18147a540058082027c0218049059a0e2400185250aea2c2c25d84b10b1a164c2548b070c6a1e141b980050ef2013a024c0030099010e02c804307120122027c4291ed60462024c003013e)) (q (ReplayFast.packedGroup 6 0x189200ac603002a0f9c046862d13061d949a68f81011100562ba919324b612bc1c583ff0932018a009c0010a3e003404f808300f215d41ff84e28023001c001800900160014119800d00220f9c1c2809f00260e7c1c9816d01360e24449811512e5004e000851f001a15d48c9925b095e0e1c1ff849914f1004600688cd00060024000800b000a147c0068363013e2d2459783ff0aea45c47dd8516800700140078007060a000c0088015001a017a008c015001a0e4c008803b095e126462d4003801e001400a83050012000400680070466147c00f8003097e00aa008c3630029003e296800080131a8c4dd8007800e00140088fe30872003c295800880230024002800d000e00a402e83ff021614ac006800100ba14b400c80bd0a3e006c1f184c280130034003807c800b14bc000c0051f32440c01380170002003402e802907fe0044009805d0012148c2008018801300247a44013800a00042cc846a8023017401483ff000e440c05e85250aea02dc05c8f0d1d8e3d241a38171013202a455e40059f32001400b8001001a009c003805d002200a41ff801d011602f42928575096a081400980b9003618b40578e911e1a07cc010401d801a000402e8027000e005c359801d0a46475c00c401d874200a41ff80110c0a081400985ab02ca006c03480190082015c0f98e908037001c00e4017804e00040068f9900ba006c01480230d660094357801307fe1a2c01680170032148c1f3802f1e3a15b49cd83ee802f008c357800d00023e6400d86b3004a1a2c016801708d500be7a4813b029900b6014805d07fe02f429285751e9202e42c281b506f9008e00680011f3200a400d805d004610240214029800e031a011c001001a00b402e401b801a000402e80071f32006c06d80a5004602c40be864f028a00a4016c525009d00a600380011e3203b476d83470131008e052800d00020174003801b11261abc00980170d1600641be91790a460f9c26c91d514620fac509401d811e001c4f883631409006e7cc8001003a009c03f822d045e006c017401d804e00047cc8222803300d400a4013800e0322008c02700ca276c1b189dc801f00742658004800700b400a4001804e000c0008005109648ec033800f018242ac7478011012e01b429285751ec63c5c1a38ed704a64d4a008c001000a48ec00790ab0006019c4259103002200341ff863926a603f426984a100a63d32007c00300ce0044000800524761abc34486870d2a004c06b80c501b2479c05a85a1037606e4007856d000600440008005109648ec036809d012a130431483cf1ede07341f585010a460052009c6af0d2a1acc0018067000200144259103002200340098141261611f4247825b002a436c29184d9003201d4041809300121e741f3838d0fa63bdc72b8f1d092e00ca009c0190d664d4c1298001000a03f435786950d0e000c0338011109648ec0368009013a025400980a5093e223200cc0010006019c0078010802702d4267813d00a9003e81780098ada15e408485a08007004c0008005001e028405286b321c648ec05a80c10b42000c23286af0d12133c19185011efe212c17f868b03760024053856d002200340718d75205e25941c68a78800748ec00780a10002001405280b501821abc34484cf02de0c8c2d0800305aa03340dd884b0d0e440c35980d10246045c00990e303d201bc0184013912e003e0008005003203f442591030026016c55e8011247600a4011856d1f3a127c7b984cf0d121a1c01c85010a0607342388151079e003c01e8511205e00fa01ec67f075a3712007c471001e440c02d82c9015602ec288867f1b8d00e691d884b00262af400680e2805300640378001000a48ec00686b5002e1abc345837d00964754975815c80470004002923b1096440c009805b157a011c01180290a22143433f8dce8053003406e4023a476000400285a12156212c00684630186037200cc001000a48ec1319353018a03643c090aa80270004002923b0026479c359825b26a5004e0568001000a48ec00990ab26a5004e2b082630b4100460008005109648ec006801300321acc06580230052004455e825b04c64d4c39285a08023003491d884b00321acc065802300523dcc34580130002001405080a5112e133c05a806f04b6438c7bf85a105fe06ec00480111aea29f41b18a90804748ec00c8f730d12000400280170802140430383d104c50066006923b00260004002884b0466030485584cb0032005c02084630046032c747935302ba034c07e806f02560ebc1d684d31f5e2b9406780450079006600c8385076500661b1809f1652149c0244013a47600344258001000a0064009804d21560304039910301963a3c1ff85751e1d004e006923b1096032c009807307fe01ac34d80870b4210042b08109002a00a415e88268027212c91d8073001a032c1ff8001000a440c35980190102021c24f826309c201c403790e304b63dfc009801100b201dc0f982ff1d050066006923b109601cc04385ab00d61a6c0408319000200141a3801901960ffc2e5879b0f82137408485a10c0e0e2c13184e11efe016200cd23b109601cc0008005001a42ac026910301963a3c29280e88003009c257884b2476003400080390b4a169c35984930d5e1ba400b856302121a2c08191450032) (q (ReplayFast.packedGroup 2 0x12fc1ff925b0a2e0f9c3ba8b9f0fba45c2008c0010a3e00446398b9d097602ca008c0010a3e00341f3919309764ce4072400f8002147c0078011006e01d41f39192802315d425f83ff09c6021a007c09705c20212003c003001200040058005001e001c28f801100ce004c00a8097010a01442d583e70632) (ReplayFast.packedGroup 1 0x1380090006001c000800d01aa00341f380dc8003001400380030012002c006800f00020e1404f4001801e000428f85750022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32605 : (runProg 6 (evenMask 217) (s32605,get4 s32605 0) p32605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h93 h94 h100 h107 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32605 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4103,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z907,Z5085,Z907,Z907⟩,⟨Z1791,(R Z5726 u114 114),Z1791,Z1791⟩,⟨(R u124 Z2701 124),Z7269,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4327,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1078 30),Z5211,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1975,Z6718,Z1975,Z1975⟩,⟨(R u57 Z2940 57),(R Z7520 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4599 u107 107) u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1224,Z5344,Z1224,Z1224⟩,⟨(R Z2183 u122 122),Z6856,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3470,(R Z7730 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u30 Z660 30),Z4953,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5473 u107 107),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6976,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4172,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,(R Z5121 u114 114),Z945,Z945⟩,⟨(R (R u36 Z1839 36) u52 52),Z5764,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2769 u125 125),Z7338,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z293,Z4359,Z293,Z293⟩,⟨Z1115,Z5243,Z1115,Z1115⟩,⟨(R u71 Z2013 71),Z6755,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),Z7579,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z459,Z4658,Z459,Z459⟩,⟨(R u121 Z1270 121),Z5375,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z6874,Z2243,Z2243⟩,⟨Z3545,(R Z7801 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z713 7),Z4988,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1591 93),Z5499,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7023,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3791⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4223,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z981 28),Z5154,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1919,(R Z5797 u107 107),Z1919,Z1919⟩,⟨(R u63 Z2843 63),(R Z7437 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4455,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z5279 u107 107) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,(R Z6786 u80 80),Z2059,Z2059⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7609,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,Z4905,Z493,Z493⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5397 u114 114),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2328,Z6892,Z2328,Z2328⟩,⟨Z3642,Z7823,Z3642,Z3642⟩⟩,⟨⟨(R Z780 u12 12),Z5031,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5614,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7172 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4280 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1020 u92 92),(R Z5180 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1952,Z5828,Z1952,Z1952⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7471 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4543,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,Z5303,Z1197,Z1197⟩,⟨(R u121 Z2117 121),Z6814,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,(R Z7632 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z4930,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R Z1391 u92 92),Z5438,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2388 126),Z6926,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3677,Z7847,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z851 65),Z5062,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,(R Z5638 u114 114),Z1720,Z1720⟩,⟨Z2649,Z7223,Z2649,Z2649⟩,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4128,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z914 u114 114),(R Z5093 u107 107),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5732 u114 114),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2735,Z7274,Z2735,Z2735⟩⟩,⟨⟨Z267,(R Z4334 u107 107),Z267,Z267⟩,⟨(R u30 Z1084 30),Z5215,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1984 7),Z6726,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7541,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4610 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1228,Z5348,Z1228,Z1228⟩,⟨(R Z2188 u122 122),Z6860,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3498,Z7772,Z3498,Z3498⟩⟩,⟨⟨Z683,Z4958,Z683,Z683⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5477 u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2454,Z6985,Z2454,Z2454⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4178,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z964,(R Z5139 u107 107),Z964,Z964⟩,⟨Z1871,Z5770,Z1871,Z1871⟩,⟨(R u126 Z2806 126),(R Z7375 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z297,(R Z4434 u107 107),Z297,Z297⟩,⟨(R Z1124 u94 94),Z5261,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),Z6759,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u124 Z3105 124),Z7585,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4674 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1277 121),Z5379,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 Z2280 124),Z6878,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3550,Z7809,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),Z5013,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u30 Z1608 30),(R Z5599 u107 107),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2507,Z7045,Z2507,Z2507⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4235,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R Z5160 u107 107),Z997,Z997⟩,⟨Z1923,(R (R Z5803 u107 107) u114 114),Z1923,Z1923⟩,⟨Z2855,(R Z7454 u80 80),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z322 71),Z4460,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z5285,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2072,(R Z6792 u80 80),Z2072,Z2072⟩,⟨Z3335,Z7615,Z3335,Z3335⟩⟩,⟨⟨Z519,(R Z4912 u107 107),Z519,Z519⟩,⟨(R u28 Z1347 28),(R Z5403 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2336,Z6896,Z2336,Z2336⟩,⟨Z3649,Z7827,Z3649,Z3649⟩⟩,⟨⟨(R Z784 u12 12),Z5037,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5620 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),(R Z7194 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4288,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1044 u29 29),Z5193,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1956,(R Z5840 u114 114),Z1956,Z1956⟩,⟨Z2911,(R Z7482 u80 80),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z339 7),Z4562,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1206,Z5316,Z1206,Z1206⟩,⟨(R Z2131 u107 107),Z6823,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3415,(R Z7671 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z629,Z4934,Z629,Z629⟩,⟨(R u28 Z1405 28),Z5457,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 Z2394 126),(R Z6939 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3712⟩,⟨⟨Z859,Z5068,Z859,Z859⟩,⟨Z1729,Z5644,Z1729,Z1729⟩,⟨Z2656,Z7239,Z2656,Z2656⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4150,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z922,Z5097,Z922,Z922⟩,⟨(R u36 Z1822 36),(R Z5753 u107 107),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7284,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z285,(R Z4345 u114 114),Z285,Z285⟩,⟨(R Z1099 u54 54),Z5219,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1992 7),Z6740,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z7548,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4631,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,Z5365,Z1232,Z1232⟩,⟨Z2198,Z6864,Z2198,Z2198⟩,⟨Z3505,(R Z7780 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4980,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1553,Z5483,Z1553,Z1553⟩,⟨Z2472,Z7003,Z2472,Z2472⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4193,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z5144,Z969,Z969⟩,⟨Z1897,(R Z5776 u114 114),Z1897,Z1897⟩,⟨(R u126 Z2818 126),(R Z7403 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4442,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R Z5268 u107 107),Z1129,Z1129⟩,⟨(R u36 Z2035 36),(R Z6764 u80 80),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7600,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4682 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1290 28),(R Z5385 u107 107),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2295,(R Z6883 u52 52),Z2295,Z2295⟩,⟨Z3583,(R Z7813 u52 52),Z3583,Z3583⟩⟩,⟨⟨(R u71 Z742 71),Z5017,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,Z5604,Z1614,Z1614⟩,⟨(R u121 Z2544 121),Z7145,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4243,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,(R Z5166 u114 114),Z1003,Z1003⟩,⟨Z1931,(R Z5811 u107 107),Z1931,Z1931⟩,⟨(R Z2873 u127 127),(R Z7460 u80 80),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4523,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),Z5289,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2080,Z6799,Z2080,Z2080⟩,⟨Z3355,Z7623,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z574 76),Z4918,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1379,Z5409,Z1379,Z1379⟩,⟨(R Z2345 u125 125),Z6900,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3658,Z7831,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z823 1),(R Z5043 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5626 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2640,Z7207,Z2640,Z2640⟩,Z3875⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4295,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u93 Z1051 93),(R Z5199 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1962,(R Z5853 u114 114),Z1962,Z1962⟩,⟨Z2920,Z7493,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z343 7),Z4571,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1213,Z5320,Z1213,Z1213⟩,⟨(R (R Z2159 u46 46) u58 58),Z6832,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3427,(R Z7703 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u93 Z641 93),Z4942,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u60 60),Z5461,(R (R u28 (R Z1420 u12 12) 28) u60 60),(R (R u28 (R Z1420 u12 12) 28) u60 60)⟩,⟨(R u63 Z2404 63),Z6952,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3719⟩,⟨⟨Z879,Z5077,Z879,Z879⟩,⟨(R Z1760 u100 100),Z5710,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2660,Z7257,Z2660,Z2660⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4165 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z5117,Z941,Z941⟩,⟨(R u36 Z1829 36),(R Z5757 u107 107),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2761,Z7289,Z2761,Z2761⟩⟩,⟨⟨Z289,Z4352,Z289,Z289⟩,⟨Z1108,Z5239,Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z6749 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7558,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4651 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5369,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z6868,Z2212,Z2212⟩,⟨Z3522,Z7793,Z3522,Z3522⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4984,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u93 Z1580 93),Z5489,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2482,(R Z7014 u52 52),Z2482,Z2482⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4214,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,Z5150,Z973,Z973⟩,⟨Z1903,(R Z5791 u107 107),Z1903,Z1903⟩,⟨(R u63 Z2830 63),(R Z7416 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4447 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z5272,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R Z6779 u80 80),Z2044,Z2044⟩,⟨(R u63 Z3231 63),Z7604,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z482 76),Z4698,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u30 Z1305 30),(R Z5391 u114 114),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6887,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3609,(R Z7817 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z749 71),(R Z5024 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5610,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u121 Z2551 121),Z7163,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3829⟩⟩,⟨⟨⟨Z87,Z4274,Z87,Z87⟩,⟨Z1012,(R Z5172 u114 114),Z1012,Z1012⟩,⟨(R (R Z1948 u46 46) u54 54),Z5820,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2877 u127 127),(R Z7465 u80 80),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4534,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z5295,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z6809,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,(R Z7628 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4926,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1386,(R Z5434 u107 107),Z1386,Z1386⟩,⟨(R u126 Z2380 126),(R Z6915 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3671,Z7843,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z843 65),Z5051,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5632 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,Z7218,Z2645,Z2645⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4303,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1067 93),Z5203,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1971,Z6714,Z1971,Z1971⟩,⟨(R Z2928 u128 128),Z7505,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4591 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1220,Z5324,Z1220,Z1220⟩,⟨Z2173,Z6849,Z2173,Z2173⟩,⟨Z3446,Z7714,Z3446,Z3446⟩⟩,⟨⟨Z653,(R Z4946 u114 114),Z653,Z653⟩,⟨(R u93 Z1490 93),(R Z5467 u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 Z2413 63),Z6966,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3735⟩,⟨⟨Z895,Z5081,Z895,Z895⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5717 u107 107),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2664,(R Z7263 u52 52),Z2664,Z2664⟩,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4107,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,Z5089,Z911,Z911⟩,⟨(R (R Z1813 u100 100) u107 107),Z5727,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u124 Z2710 124),(R Z7270 u52 52),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4330,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z5212,Z1079,Z1079⟩,⟨Z1976,Z6723,Z1976,Z1976⟩,⟨(R u57 Z2945 57),Z7532,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,(R Z4602 u107 107),Z387,Z387⟩,⟨Z1225,Z5345,Z1225,Z1225⟩,⟨(R Z2185 u122 122),Z6857,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3471,Z7731,Z3471,Z3471⟩⟩,⟨⟨Z663,Z4955,Z663,Z663⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5474 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2451 u127 127),Z6977,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4174,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z5122,Z950,Z950⟩,⟨(R (R u36 Z1842 36) u52 52),Z5765,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R Z2770 u125 125),Z7340,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z294,Z4427,Z294,Z294⟩,⟨Z1118,Z5244,Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z6756,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7580,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R Z461 u12 12),Z4659,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),(R Z5376 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2244 36),Z6875,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3546,Z7802,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z714 7),Z5005,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1604 u127 127),Z5500,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7024,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4227,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,(R Z5157 u107 107),Z982,Z982⟩,⟨Z1920,(R Z5798 u107 107),Z1920,Z1920⟩,⟨Z2848,(R Z7440 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),Z4457,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z5280 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,(R Z6787 u80 80),Z2064,Z2064⟩,⟨Z3321,(R Z7610 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R Z514 u12 12),Z4906,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5398,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2330,Z6893,Z2330,Z2330⟩,⟨Z3644,Z7824,Z3644,Z3644⟩⟩,⟨⟨(R Z781 u12 12),Z5032,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1659,(R Z5617 u107 107),Z1659,Z1659⟩,⟨Z2613,Z7181,Z2613,Z2613⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4283,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1021 u92 92),Z5183,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1953,Z5832,Z1953,Z1953⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7472 u52 52) u80 80),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4554 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1200,Z5304,Z1200,Z1200⟩,⟨(R u121 Z2119 121),Z6815,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,Z7636,Z3388,Z3388⟩⟩,⟨⟨Z599,(R Z4931 u114 114),Z599,Z599⟩,⟨(R u28 Z1395 28),Z5440,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2390 126),Z6927,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3707,(R Z7849 u52 52),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z853 65),Z5063,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1723 36),(R Z5639 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2651,Z7224,Z2651,Z2651⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4130,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u114 114),Z5094,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1817 u107 107),(R Z5738 u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7275,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z268,Z4339,Z268,Z268⟩,⟨(R u30 Z1087 30),(R Z5216 u114 114),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1986 7),Z6728,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z7543,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4611 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1229,Z5349,Z1229,Z1229⟩,⟨Z2190,(R Z6861 u52 52),Z2190,Z2190⟩,⟨Z3500,Z7777,Z3500,Z3500⟩⟩,⟨⟨Z685,Z4959,Z685,Z685⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5478 u107 107),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2459,Z6986,Z2459,Z2459⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4179,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,Z5140,Z966,Z966⟩,⟨Z1879,Z5771,Z1879,Z1879⟩,⟨(R u126 Z2807 126),Z7383,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z298,(R Z4435 u107 107),Z298,Z298⟩,⟨(R Z1126 u94 94),(R Z5262 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),Z6761,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),(R Z7586 u52 52),(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4675 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5382 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u76 Z2281 76),(R Z6879 u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3559,(R Z7810 u52 52),Z3559,Z3559⟩⟩,⟨⟨(R u7 Z722 7),Z5014,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u30 Z1609 30),Z5600,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2509 57),(R Z7079 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4238,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,(R Z5161 u107 107),Z999,Z999⟩,⟨Z1924,(R (R Z5804 u107 107) u114 114),Z1924,Z1924⟩,⟨Z2863,(R Z7456 u80 80),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z324 71),Z4514,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R Z5286 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u100 100),Z6793,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3351,(R Z7616 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z522 76),Z4913,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1349 28),(R Z5404 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2339,Z6897,Z2339,Z2339⟩,⟨Z3651,(R Z7828 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z811,Z5038,Z811,Z811⟩,⟨(R u65 Z1689 65),(R Z5621 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2637 u52 52),(R Z7195 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3861⟩⟩,⟨⟨⟨Z141,(R Z4290 u114 114),Z141,Z141⟩,⟨Z1046,Z5195,Z1046,Z1046⟩,⟨Z1959,Z5843,Z1959,Z1959⟩,⟨Z2914,(R Z7483 u80 80),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z340 7),(R Z4566 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1207,Z5317,Z1207,Z1207⟩,⟨Z2145,Z6824,Z2145,Z2145⟩,⟨Z3422,Z7678,Z3422,Z3422⟩⟩,⟨⟨(R u93 Z631 93),Z4937,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5458 u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2396,(R Z6940 u80 80),Z2396,Z2396⟩,Z3713⟩,⟨⟨Z864,Z5069,Z864,Z864⟩,⟨Z1732,Z5647,Z1732,Z1732⟩,⟨Z2657,Z7240,Z2657,Z2657⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4154 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,Z5098,Z926,Z926⟩,⟨(R u36 Z1823 36),(R Z5754 u107 107),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2755,(R Z7285 u52 52),Z2755,Z2755⟩⟩,⟨⟨Z286,(R Z4346 u114 114),Z286,Z286⟩,⟨Z1103,Z5236,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7550 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4635,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1233,Z5366,Z1233,Z1233⟩,⟨Z2202,Z6865,Z2202,Z2202⟩,⟨Z3506,Z7787,Z3506,Z3506⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4981,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u63 Z1560 63),Z5484,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7010,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3778⟩⟩,⟨⟨⟨Z35,Z4195,Z35,Z35⟩,⟨Z970,Z5145,Z970,Z970⟩,⟨Z1899,Z5779,Z1899,Z1899⟩,⟨(R Z2821 u114 114),(R Z7404 u80 80),(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z308 7),Z4443,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),Z5269,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2038,Z6773,Z2038,Z2038⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z7601,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4683 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u30 Z1293 30),(R Z5386 u107 107),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2310,Z6884,Z2310,Z2310⟩,⟨Z3585,Z7814,Z3585,Z3585⟩⟩,⟨⟨(R u71 Z745 71),Z5018,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u30 (R u28 Z1617 28) 30),Z5605,(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨(R u121 Z2547 121),Z7148,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4262,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1006,Z5167,Z1006,Z1006⟩,⟨Z1937,(R Z5817 u114 114),Z1937,Z1937⟩,⟨Z2874,(R Z7461 u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z328 71),Z4527,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z5292 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u100 100),Z6801,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3357,Z7624,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z576 76),Z4921,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1381,Z5412,Z1381,Z1381⟩,⟨(R Z2346 u125 125),Z6909,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3663,(R Z7832 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z828 1),(R Z5044 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1698 65),Z5627,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,Z7208,Z2642,Z2642⟩,Z3880⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4296,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u93 Z1054 93),Z5200,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1965,(R Z5854 u114 114),Z1965,Z1965⟩,⟨Z2923,Z7494,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z344 7),Z4575,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1215,(R Z5321 u114 114),Z1215,Z1215⟩,⟨(R Z2160 u58 58),(R Z6837 u52 52),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3428,Z7704,Z3428,Z3428⟩⟩,⟨⟨(R u93 Z644 93),(R Z4943 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1484 93),(R Z5464 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2406,Z6953,Z2406,Z2406⟩,Z3721⟩,⟨⟨Z882,Z5078,Z882,Z882⟩,⟨(R (R Z1761 u100 100) u114 114),Z5712,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2661,Z7258,Z2661,Z2661⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,(R Z5118 u107 107),Z942,Z942⟩,⟨(R u36 Z1831 36),(R Z5758 u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2764,(R Z7295 u80 80),Z2764,Z2764⟩⟩,⟨⟨Z290,Z4355,Z290,Z290⟩,⟨Z1109,Z5240,Z1109,Z1109⟩,⟨(R u71 Z2007 71),Z6750,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7559 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4654,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1256 u29 29),Z5370,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2214,Z6869,Z2214,Z2214⟩,⟨Z3524,Z7798,Z3524,Z3524⟩⟩,⟨⟨Z705,(R Z4985 u114 114),Z705,Z705⟩,⟨(R u93 Z1581 93),Z5491,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2485,Z7017,Z2485,Z2485⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4215,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z975 28),(R Z5151 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1905,(R Z5792 u107 107),Z1905,Z1905⟩,⟨(R u63 Z2834 63),(R Z7417 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4449,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5273,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2047 36),(R Z6780 u80 80),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7605,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z483,Z4699,Z483,Z483⟩,⟨Z1322,Z5392,Z1322,Z1322⟩,⟨(R (R Z2320 u46 46) u61 61),Z6888,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3611,Z7818,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R Z5025 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5611 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7164,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4275,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1015,Z5173,Z1015,Z1015⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5823 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,(R (R Z7466 u52 52) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z332 71),Z4535,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R Z5298 u114 114),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6810,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,Z7629,Z3382,Z3382⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4927,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1387,Z5435,Z1387,Z1387⟩,⟨(R u126 Z2382 126),Z6920,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3672,(R Z7844 u52 52),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z845 65),Z5057,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5633,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,Z7219,Z2646,Z2646⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4317,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,Z5204,Z1072,Z1072⟩,⟨Z1972,Z6715,Z1972,Z1972⟩,⟨(R Z2929 u128 128),Z7508,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4594 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1221,Z5341,Z1221,Z1221⟩,⟨Z2175,Z6851,Z2175,Z2175⟩,⟨Z3447,Z7723,Z3447,Z3447⟩⟩,⟨⟨Z654,Z4947,Z654,Z654⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5468,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2429,(R Z6969 u52 52),Z2429,Z2429⟩,Z3737⟩,⟨⟨Z901,(R Z5082 u114 114),Z901,Z901⟩,⟨Z1765,(R Z5718 u107 107),Z1765,Z1765⟩,⟨Z2665,Z7264,Z2665,Z2665⟩,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4111,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z912 u114 114),Z5091,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1814 u100 100),Z5728,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7271,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4331,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5213 u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1977,Z6724,Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7537 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4603 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1226,(R Z5346 u114 114),Z1226,Z1226⟩,⟨(R Z2186 u122 122),Z6858,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3472,Z7769,Z3472,Z3472⟩⟩,⟨⟨(R u30 Z664 30),Z4956,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5475 u107 107) u114 114),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6978,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4175,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,Z5124,Z952,Z952⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z5768 u114 114),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R Z2771 u125 125),(R Z7351 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z295,Z4430,Z295,Z295⟩,⟨Z1121,Z5258,Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z6757,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7581,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R Z462 u12 12),Z4662,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5377,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u36 Z2247 36),(R Z6876 u52 52),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3547,(R Z7806 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),Z5007,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5503,Z1606,Z1606⟩,⟨(R (R Z2505 u80 80) u128 128),Z7026,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4231 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z984 28),(R Z5158 u107 107),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1921,(R Z5799 u107 107),Z1921,Z1921⟩,⟨Z2852,(R Z7441 u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z320 71),Z4458,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z5281 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,(R Z6788 u80 80),Z2070,Z2070⟩,⟨Z3323,Z7613,Z3323,Z3323⟩⟩,⟨⟨(R Z515 u12 12),Z4908,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,Z5399,Z1341,Z1341⟩,⟨Z2332,Z6894,Z2332,Z2332⟩,⟨Z3645,(R Z7825 u52 52),Z3645,Z3645⟩⟩,⟨⟨Z782,Z5033,Z782,Z782⟩,⟨(R u1 Z1663 1),(R Z5618 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z7191 u80 80),Z2632,Z2632⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4284,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1022 u92 92),Z5184,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1954,(R Z5838 u114 114),Z1954,Z1954⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7473 u80 80),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4555 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,Z5307,Z1203,Z1203⟩,⟨(R u121 Z2126 121),(R Z6816 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,Z7639,Z3390,Z3390⟩⟩,⟨⟨(R Z625 u29 29),Z4932,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u28 Z1396 28),Z5454,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2391 126),(R Z6933 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3708,(R Z7852 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z854 65),Z5065,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1724 36),(R Z5640 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2652,(R Z7225 u52 52),Z2652,Z2652⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4139,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z916 u114 114),Z5095,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1819 36),(R Z5739 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7276 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z269,Z4342,Z269,Z269⟩,⟨Z1088,Z5217,Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z6729 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z7545,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4623,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1230,Z5363,Z1230,Z1230⟩,⟨Z2194,Z6862,Z2194,Z2194⟩,⟨Z3501,Z7778,Z3501,Z3501⟩⟩,⟨⟨Z687,(R Z4960 u114 114),Z687,Z687⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5481,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2461,Z6988,Z2461,Z2461⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4180,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,Z5141,Z967,Z967⟩,⟨Z1893,(R Z5774 u114 114),Z1893,Z1893⟩,⟨(R u126 Z2812 126),Z7388,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4439,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),Z5263,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6762 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z7597,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z472,(R Z4679 u114 114),Z472,Z472⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5383 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6880,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3581,Z7811,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z723 7),(R Z5015 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1611 28),Z5601,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u57 Z2512 57),(R Z7105 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4239,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1000,(R Z5162 u107 107),Z1000,Z1000⟩,⟨Z1925,(R Z5807 u107 107),Z1925,Z1925⟩,⟨Z2864,(R Z7457 u80 80),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z325 71),(R Z4518 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z5287,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u100 100),Z6795,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3352,Z7617,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z525 76),Z4914,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1358,(R Z5405 u114 114),Z1358,Z1358⟩,⟨(R Z2342 u125 125),Z6898,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3653,Z7829,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z814 1),Z5039,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5622 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2638 u52 52),(R Z7197 u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3866⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4291 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1047 u29 29),Z5197,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1960,Z5844,Z1960,Z1960⟩,⟨Z2916,(R (R Z7484 u52 52) u80 80),Z2916,Z2916⟩⟩,⟨⟨(R u7 Z341 7),(R Z4567 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1209,(R Z5318 u107 107),Z1209,Z1209⟩,⟨Z2151,(R Z6827 u52 52),Z2151,Z2151⟩,⟨Z3424,Z7698,Z3424,Z3424⟩⟩,⟨⟨Z632,Z4939,Z632,Z632⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u60 60),Z5459,(R (R u28 (R Z1417 u12 12) 28) u60 60),(R (R u28 (R Z1417 u12 12) 28) u60 60)⟩,⟨Z2401,(R Z6941 u80 80),Z2401,Z2401⟩,Z3716⟩,⟨⟨Z875,Z5073,Z875,Z875⟩,⟨Z1743,(R Z5708 u107 107),Z1743,Z1743⟩,⟨Z2658,Z7241,Z2658,Z2658⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4155 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,Z5099,Z938,Z938⟩,⟨(R u36 Z1825 36),(R (R Z5755 u107 107) u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2757,Z7286,Z2757,Z2757⟩⟩,⟨⟨Z287,(R Z4347 u114 114),Z287,Z287⟩,⟨Z1105,Z5237,Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z6746 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z7554,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4639,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1234,(R Z5367 u114 114),Z1234,Z1234⟩,⟨Z2207,Z6866,Z2207,Z2207⟩,⟨Z3517,Z7788,Z3517,Z3517⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4982 u107 107),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u63 Z1572 63),Z5485,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7011,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4203,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R Z5148 u107 107),Z971,Z971⟩,⟨Z1900,Z5783,Z1900,Z1900⟩,⟨Z2825,(R Z7406 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z309 7),(R Z4445 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z5270,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2041 36),Z6774,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 Z3207 126),Z7602,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4694,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u30 (R u28 Z1299 28) 30),(R Z5387 u107 107),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6885,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3586,(R Z7815 u52 52),Z3586,Z3586⟩⟩,⟨⟨(R u71 Z746 71),(R Z5022 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u30 (R u28 Z1618 28) 30),(R Z5608 u107 107),(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨(R u121 Z2548 121),Z7149,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4263,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1008,Z5168,Z1008,Z1008⟩,⟨(R (R Z1945 u46 46) u54 54),Z5818,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2875 u127 127),(R Z7463 u80 80),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4530 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z5293,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u100 100),(R Z6804 u52 52),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3373,(R Z7625 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z581 76),Z4922,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1384,Z5432,Z1384,Z1384⟩,⟨(R Z2347 u125 125),Z6910,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3668,Z7834,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z830 1),Z5047,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1700 65),Z5628,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,Z7210,Z2643,Z2643⟩,Z3881⟩⟩,⟨⟨⟨Z194,Z4299,Z194,Z194⟩,⟨(R u93 Z1058 93),Z5201,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1966,(R Z5857 u114 114),Z1966,Z1966⟩,⟨(R Z2925 u128 128),Z7496,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4578,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1217,Z5322,Z1217,Z1217⟩,⟨(R (R Z2161 u46 46) u58 58),Z6838,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3443,Z7707,Z3443,Z3443⟩⟩,⟨⟨Z647,Z4944,Z647,Z647⟩,⟨(R u93 Z1485 93),Z5465,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 Z2407 63),Z6955,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3722⟩,⟨⟨Z891,(R Z5079 u107 107),Z891,Z891⟩,⟨(R (R Z1762 u100 100) u114 114),Z5713,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2662,Z7261,Z2662,Z2662⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4167 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z5119,Z943,Z943⟩,⟨(R u36 Z1833 36),Z5761,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2766 u125 125),(R Z7330 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z291,Z4357,Z291,Z291⟩,⟨Z1112,(R Z5241 u114 114),Z1112,Z1112⟩,⟨(R u71 Z2010 71),Z6751,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),(R Z7564 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,Z4655,Z436,Z436⟩,⟨(R u121 Z1265 121),(R Z5373 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2215,Z6871,Z2215,Z2215⟩,⟨Z3530,Z7799,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z707 7),Z4986,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1582 93),(R Z5494 u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2491,(R Z7020 u52 52),Z2491,Z2491⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4219 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,Z5152,Z976,Z976⟩,⟨Z1911,(R Z5793 u107 107),Z1911,Z1911⟩,⟨(R u63 Z2836 63),(R Z7418 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4450,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5277 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2048 36),(R Z6781 u80 80),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7607,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z485,Z4711,Z485,Z485⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5393,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2321 u61 61),Z6889,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3613,Z7820,Z3613,Z3613⟩⟩,⟨⟨Z774,(R Z5026 u107 107),Z774,Z774⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5612,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7166,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4278 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1017 u92 92),Z5175,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5824 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2888,(R Z7469 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z333 71),Z4539,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R Z5299 u114 114),Z1193,Z1193⟩,⟨(R u57 Z2095 57),Z6811,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,(R Z7630 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z4928 u107 107),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R Z1389 u92 92),Z5436,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2384 126),Z6924,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3674,Z7845,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z847 65),Z5058,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z5634,Z1706,Z1706⟩,⟨Z2647,Z7220,Z2647,Z2647⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4318,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z5205,Z1076,Z1076⟩,⟨Z1973,(R Z6716 u80 80),Z1973,Z1973⟩,⟨(R Z2930 u128 128),Z7515,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4595 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,Z5342,Z1222,Z1222⟩,⟨Z2177,Z6852,Z2177,Z2177⟩,⟨Z3449,Z7727,Z3449,Z3449⟩⟩,⟨⟨Z657,Z4948,Z657,Z657⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5469,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6974,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3738⟩,⟨⟨Z902,Z5083,Z902,Z902⟩,⟨(R u36 Z1771 36),(R Z5722 u107 107),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u124 Z2697 124),Z7265,(R u124 Z2697 124),(R u124 Z2697 124)⟩,(R Z4099 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4127,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u114 114),Z5092,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5729,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2719,Z7273,Z2719,Z2719⟩⟩,⟨⟨Z247,Z4332,Z247,Z247⟩,⟨Z1082,Z5214,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6725,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z7539,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4607 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1227,Z5347,Z1227,Z1227⟩,⟨(R Z2187 u122 122),Z6859,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3473,Z7771,Z3473,Z3473⟩⟩,⟨⟨(R u30 Z669 30),(R Z4957 u107 107),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5476 u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6980 u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4176,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,Z5138,Z956,Z956⟩,⟨(R (R u36 Z1844 36) u52 52),Z5769,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u126 Z2800 126),Z7365,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z296,Z4431,Z296,Z296⟩,⟨(R Z1123 u94 94),Z5260,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z6758,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z7584,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4663,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),Z5378,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2253 36),Z6877,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3548,Z7808,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z719 7),Z5008,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u30 (R u28 Z1607 28) 30),Z5598,(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7029 u52 52),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4234,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z987 28),(R (R Z5159 u107 107) u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1922,(R (R Z5802 u107 107) u114 114),Z1922,Z1922⟩,⟨Z2854,(R (R Z7442 u52 52) u80 80),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z321 71),Z4459,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5282 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,(R (R Z6791 u52 52) u80 80),Z2071,Z2071⟩,⟨Z3326,Z7614,Z3326,Z3326⟩⟩,⟨⟨(R Z518 u12 12),Z4911,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1346 28),Z5400,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2334,Z6895,Z2334,Z2334⟩,⟨Z3647,Z7826,Z3647,Z3647⟩⟩,⟨⟨(R Z783 u12 12),(R Z5036 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1666 1),(R (R Z5619 u107 107) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),(R Z7193 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4286,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z5187,Z1023,Z1023⟩,⟨Z1955,(R Z5839 u114 114),Z1955,Z1955⟩,⟨Z2910,(R (R Z7481 u52 52) u80 80),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z338 7),Z4559,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1205,Z5314,Z1205,Z1205⟩,⟨(R u121 Z2128 121),Z6822,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,(R Z7665 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u93 Z628 93),Z4933,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u28 Z1399 28),(R Z5455 u107 107),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 Z2393 126),(R Z6938 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨(R u65 Z856 65),Z5066,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1726 36),Z5643,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2655,Z7226,Z2655,Z2655⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4140,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5096 u114 114),Z917,Z917⟩,⟨(R u36 Z1820 36),(R Z5740 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7283,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z284,Z4343,Z284,Z284⟩,⟨(R u30 Z1093 30),Z5218,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1990 7),Z6730,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z7547,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4627 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1231,(R Z5364 u107 107),Z1231,Z1231⟩,⟨Z2196,Z6863,Z2196,Z2196⟩,⟨Z3503,Z7779,Z3503,Z3503⟩⟩,⟨⟨Z696,Z4963,Z696,Z696⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5482 u114 114),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2463,(R Z6990 u52 52),Z2463,Z2463⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4191,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z968,(R Z5142 u114 114),Z968,Z968⟩,⟨Z1894,(R Z5775 u114 114),Z1894,Z1894⟩,⟨(R u126 Z2813 126),(R Z7390 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4441,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),Z5264,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,Z6763,Z2030,Z2030⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7598,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4681 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1288,(R (R Z5384 u107 107) u114 114),Z1288,Z1288⟩,⟨(R u124 (R u76 Z2287 76) 124),(R Z6881 u52 52),(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3582,Z7812,Z3582,Z3582⟩⟩,⟨⟨(R u7 Z725 7),Z5016,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u28 Z1612 28),(R Z5602 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u57 Z2518 57),(R Z7126 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4242,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,Z5165,Z1002,Z1002⟩,⟨Z1928,(R Z5808 u107 107),Z1928,Z1928⟩,⟨(R Z2872 u127 127),(R Z7458 u80 80),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4519 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z5288,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u100 100),Z6798,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3353,(R Z7621 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R Z545 u107 107),(R Z4915 u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1378,Z5408,Z1378,Z1378⟩,⟨(R Z2344 u125 125),(R Z6899 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3656,(R Z7830 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z817 1),(R Z5042 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5625,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R Z7199 u80 80),Z2639,Z2639⟩,Z3868⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4294,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1049 u29 29),Z5198,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1961,Z5847,Z1961,Z1961⟩,⟨Z2917,Z7490,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z342 7),Z4570,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,Z5319,Z1212,Z1212⟩,⟨(R (R Z2157 u46 46) u58 58),Z6831,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3425,Z7701,Z3425,Z3425⟩⟩,⟨⟨(R u93 Z635 93),Z4941,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u60 60),Z5460,(R (R u28 (R Z1419 u12 12) 28) u60 60),(R (R u28 (R Z1419 u12 12) 28) u60 60)⟩,⟨Z2402,Z6951,Z2402,Z2402⟩,Z3718⟩,⟨⟨Z877,Z5075,Z877,Z877⟩,⟨(R (R Z1759 u100 100) u114 114),Z5709,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2659,(R Z7246 u52 52),Z2659,Z2659⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4162,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z5116,Z940,Z940⟩,⟨(R u36 Z1827 36),(R Z5756 u107 107),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2758,Z7287,Z2758,Z2758⟩⟩,⟨⟨Z288,Z4350,Z288,Z288⟩,⟨Z1106,(R Z5238 u107 107),Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z6748,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7557,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4650 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5368,Z1235,Z1235⟩,⟨Z2210,(R Z6867 u52 52),Z2210,Z2210⟩,⟨Z3519,Z7791,Z3519,Z3519⟩⟩,⟨⟨(R Z703 u94 94),Z4983,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1574 u29 29),(R Z5488 u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7012,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4211,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z972 28),Z5149,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1902,(R (R Z5790 u107 107) u114 114),Z1902,Z1902⟩,⟨(R u63 Z2827 63),(R Z7415 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4446 u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),(R Z5271 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2042 36),(R Z6777 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7603 u52 52),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),Z4695,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1302 28),Z5390,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6886 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3606,Z7816,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5023 u107 107) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u28 Z1623 28),Z5609,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 Z2550 121),Z7154,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4271,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,Z5169,Z1009,Z1009⟩,⟨(R Z1946 u46 46),Z5819,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2876 u127 127),(R Z7464 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4531 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z5294,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6807,Z2083,Z2083⟩,⟨Z3375,Z7627,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z587 76),Z4924,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1385,Z5433,Z1385,Z1385⟩,⟨(R u126 Z2377 126),Z6912,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3670,(R Z7835 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),Z5048,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z5629,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2644,(R Z7213 u52 52),Z2644,Z2644⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4302,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5202 u114 114),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1969,Z6713,Z1969,Z1969⟩,⟨(R Z2926 u128 128),(R Z7499 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4590 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1219,Z5323,Z1219,Z1219⟩,⟨(R (R Z2162 u46 46) u58 58),Z6848,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3445,Z7708,Z3445,Z3445⟩⟩,⟨⟨Z652,Z4945,Z652,Z652⟩,⟨(R u93 Z1487 93),Z5466,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2408,Z6965,Z2408,Z2408⟩,Z3733⟩,⟨⟨Z892,Z5080,Z892,Z892⟩,⟨(R Z1763 u114 114),Z5714,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2663,Z7262,Z2663,Z2663⟩,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4170,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z944,Z5120,Z944,Z944⟩,⟨(R u36 Z1836 36),(R Z5762 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2767 u125 125),Z7337,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z292,Z4358,Z292,Z292⟩,⟨Z1114,Z5242,Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z6753,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),(R Z7576 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,Z4656,Z440,Z440⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5374,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2242,(R Z6872 u52 52),Z2242,Z2242⟩,⟨Z3534,Z7800,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z710 7),Z4987,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1590 93),(R Z5496 u114 114),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2501 u128 128),Z7022,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4221,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z978 28),Z5153,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1914,(R (R Z5796 u107 107) u114 114),Z1914,Z1914⟩,⟨Z2838,(R (R Z7421 u52 52) u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z317 7),Z4451,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5278 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,(R Z6785 u80 80),Z2058,Z2058⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7608,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z491,Z4904,Z491,Z491⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5394,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2325,Z6890,Z2325,Z2325⟩,⟨Z3620,(R Z7821 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R Z779 u12 12),(R Z5030 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5613,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7167,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4279 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1018 u92 92),(R Z5178 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1951,(R Z5825 u114 114),Z1951,Z1951⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7470 u80 80),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4542,Z334,Z334⟩,⟨Z1195,(R Z5300 u114 114),Z1195,Z1195⟩,⟨(R u121 Z2115 121),Z6813,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,Z7631,Z3385,Z3385⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z4929,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R Z1390 u92 92),(R Z5437 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2386 126),Z6925,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3675,(R Z7846 u52 52),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z849 65),Z5060,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5635,Z1712,Z1712⟩,⟨Z2648,Z7222,Z2648,Z2648⟩,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4319,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z5209,Z1077,Z1077⟩,⟨Z1974,Z6717,Z1974,Z1974⟩,⟨(R u57 Z2939 57),Z7518,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4598 u107 107) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1223,(R Z5343 u107 107),Z1223,Z1223⟩,⟨Z2180,(R Z6854 u52 52),Z2180,Z2180⟩,⟨Z3469,Z7729,Z3469,Z3469⟩⟩,⟨⟨(R u30 Z658 30),Z4949,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5470,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2449 u107 107),Z6975,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3739⟩,⟨⟨Z904,Z5084,Z904,Z904⟩,⟨(R u36 Z1773 36),Z5725,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2699,Z7267,Z2699,Z2699⟩,Z4102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32605 ok32605)
