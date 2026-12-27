import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25559 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412535038512355262492) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 1080966172667363386) (lf 7046766631) (lf 7046766631)) (node (lf 12544308436063486623812) (lf 1130525565817438282) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3449251)) (node (node (lf 94568470126724) (lf 117659019165736) (lf 94568470126724) (lf 94568470126724)) (node (lf 16174686381) (lf 9150621006130030886998) (lf 16174686381) (lf 16174686381)) (node (lf 15101304989) (lf 891794097059708948) (lf 15101304989) (lf 15101304989)) (lf 3195205)) (node (node (lf 1677910025) (lf 9150611975841031946284) (lf 1677910025) (lf 1677910025)) (node (lf 4228341815) (lf 1130512367248523272) (lf 4228341815) (lf 4228341815)) (node (lf 135805189808295) (lf 8781623044573571514400) (lf 135805189808295) (lf 135805189808295)) (lf 3473789)) (node (node (lf 123705863938201) (lf 8855274924974350483510) (lf 123705863938201) (lf 123705863938201)) (node (lf 13289160840) (lf 855771898385514528) (lf 13289160840) (lf 13289160840)) (node (lf 2056437) (lf 8191246185913173721150) (lf 2056437) (lf 2056437)) (lf 8265096191712208519192))) (node (node (node (lf 106663500726404) (lf 125354795368476) (lf 106663500726404) (lf 106663500726404)) (node (lf 92919873962120) (lf 125358016593996) (lf 92919873962120) (lf 92919873962120)) (node (lf 52232641372183) (lf 855758700152012808) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 1204243) (lf 136350717116456) (lf 1204243) (lf 1204243)) (node (lf 4228309043) (lf 136347495776346) (lf 4228309043) (lf 4228309043)) (node (lf 53332690018337) (lf 93465468026902) (lf 53332690018337) (lf 53332690018337)) (lf 3424597)) (node (node (lf 118757994471572) (lf 819754095341912116) (lf 118757994471572) (lf 118757994471572)) (node (lf 5570601027) (lf 1130507969470382092) (lf 5570601027) (lf 5570601027)) (node (lf 66528037642281) (lf 972868785957175334) (lf 66528037642281) (lf 66528037642281)) (lf 6641584554839210524696)) (node (node (lf 55528357437477) (lf 8265105215404137693238) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663170) (lf 1130512369261789222) (lf 1663170) (lf 1663170)) (node (lf 2023543) (lf 7969903275824812474438) (lf 2023543) (lf 2023543)) (lf 1080947480969560088))) (node (node (node (lf 13221601413) (lf 7822230227550390878248) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350181) (lf 117661971955796) (lf 33538393350181) (lf 33538393350181)) (node (lf 66526963769429) (lf 8191327221019652587528) (lf 66526963769429) (lf 66526963769429)) (lf 3522845)) (node (node (lf 99516339626131) (lf 819749697295401004) (lf 99516339626131) (lf 99516339626131)) (node (lf 991287) (lf 9150621013826612281444) (lf 991287) (lf 991287)) (node (lf 7181492323) (lf 999917870841004054) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 12483518610) (lf 9150539922645040398388) (lf 12483518610) (lf 12483518610)) (node (lf 11953940561512599404548) (lf 1130534358286712852) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1648379043718709326) (lf 8781650071668893925418) (lf 1648379043718709326) (lf 1648379043718709326)) (lf 774702705905336344)) (node (node (lf 125905424130181) (lf 123157516910646) (lf 125905424130181) (lf 125905424130181)) (node (lf 1062970472097415308) (lf 138000118644778) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13872496543863466164312) (lf 999917871512141912) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 10201415704))) (node (node (node (lf 106507) (lf 100066832859176) (lf 106507) (lf 106507)) (node (lf 1564849) (lf 1117009263874359380) (lf 1564849) (lf 1564849)) (node (lf 14564368537) (lf 855760901994168332) (lf 14564368537) (lf 14564368537)) (lf 3211569)) (node (node (lf 30238247673875) (lf 7896161321232462676012) (lf 30238247673875) (lf 30238247673875)) (node (lf 94905178124558541550665754) (lf 16845283350) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099008066820260004) (lf 7969786161343779700768) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3441009)) (node (node (lf 990879889489035404) (lf 9150593965840568942644) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630279) (lf 1130496975293464602) (lf 1630279) (lf 1630279)) (node (lf 1153054011731837104) (lf 96764003221552) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 8412535036313332006936)) (node (node (lf 100616656707747) (lf 918836585679126586) (lf 100616656707747) (lf 100616656707747)) (node (lf 101553901350691461298487312) (lf 972881980969123902) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2105581) (lf 774704904928591900)))) (node (node (node (node (lf 286731) (lf 7527109337371195686940) (lf 286731) (lf 286731)) (node (lf 2751766537) (lf 136351925076026) (lf 2751766537) (lf 2751766537)) (node (lf 12544308436063486509076) (lf 138004682096720) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3178761)) (node (node (lf 918828892453707908) (lf 9150593959243499175976) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691421747) (lf 14362165334) (lf 3691421747) (lf 3691421747)) (node (lf 1826911) (lf 972858890352525332) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 2214797333) (lf 1116987273641803820) (lf 2214797333) (lf 2214797333)) (node (lf 12819316918) (lf 1130525561388253192) (lf 12819316918) (lf 12819316918)) (node (lf 1108012517094375590) (lf 7010510435711887654948) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1116991671687872519)) (node (node (lf 123156108116120) (lf 8412634131997808754742) (lf 123156108116120) (lf 123156108116120)) (node (lf 1663051) (lf 999887086461632544) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 8191264200311683235902) (lf 2056419) (lf 2056419)) (lf 8855392002071987912728))) (node (node (node (lf 2483101701) (lf 10469851164) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 126457528238156) (lf 58827831877675) (lf 58827831877675)) (node (lf 999917878962176198) (lf 7969687068957837836296) (lf 999917878962176198) (lf 999917878962176198)) (lf 3195157)) (node (node (lf 10403094675) (lf 7822230229749414133804) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 16643981402) (lf 34638307680295) (lf 34638307680295)) (node (lf 1585320401457315872) (lf 104458973855766) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359067)) (node (node (lf 1269787) (lf 7822257255745224917044) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 76974069186572) (lf 13624713411) (lf 13624713411)) (node (lf 13355992209000575549482) (lf 7305766430581369323562) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 8412471985918548705304)) (node (node (lf 88253503491431971867082756) (lf 8855401025763917086774) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 1130525563401519142) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798679) (lf 1071965570348154950) (lf 7986798679) (lf 7986798679)) (lf 8486511163792654336024))) (node (node (node (lf 73735) (lf 9150395800859894513704) (lf 73735) (lf 73735)) (node (lf 11068316686594672459788) (lf 8486511196778003169364) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 123709622509781) (lf 7969687071156861091852) (lf 123709622509781) (lf 123709622509781)) (lf 3227943)) (node (node (lf 99516339658901) (lf 7527109346167288709164) (lf 99516339658901) (lf 99516339658901)) (node (lf 434201) (lf 9150666049822886068324) (lf 434201) (lf 434201)) (node (lf 15504007363) (lf 130849266532374) (lf 15504007363) (lf 15504007363)) (lf 3506533)) (node (node (lf 15944730714125) (lf 8486466143189543338036) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 137999715434518) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974385) (lf 8191210149419573297200) (lf 1974385) (lf 1974385)) (lf 7527082313574408159256)) (node (node (lf 125906229436549) (lf 9150611981338590085174) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449747535) (lf 1130512369932877872) (lf 7449747535) (lf 7449747535)) (lf 136905708437720) (lf 6346436651858344083484))) (node (node (node (lf 1155085) (lf 112161460944936) (lf 1155085) (lf 1155085)) (node (lf 1958059) (lf 136353669906516) (lf 1958059) (lf 1958059)) (node (lf 136904298930329) (lf 1071933684510949388) (lf 136904298930329) (lf 136904298930329)) (lf 3277113)) (node (node (lf 84023517438318590189256710) (lf 9150539918246993887276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 137451504222362) (lf 138001997799494) (lf 137451504222362) (lf 137451504222362)) (node (lf 1892455) (lf 855771895499833376) (lf 1892455) (lf 1892455)) (lf 3424627)) (node (node (lf 6375612447) (lf 8855473082258443518004) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 1130512368456482842) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 958563) (lf 8781623053369664536624) (lf 958563) (lf 958563)) (lf 100065759117336)) (node (node (lf 127005875314855) (lf 954865382698156090) (lf 127005875314855) (lf 127005875314855)) (node (lf 5839167571) (lf 138001460822078) (lf 5839167571) (lf 5839167571)) (lf 17249018097) (lf 6715425576528734748700)))) (node (node (node (node (lf 548899) (lf 9150422815860589019164) (lf 548899) (lf 548899)) (node (lf 57727649128457) (lf 117661435084876) (lf 57727649128457) (lf 57727649128457)) (node (lf 9003002018649834406084) (lf 138003608305758) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293449)) (node (node (lf 3288473613) (lf 9150611973642008690728) (lf 3288473613) (lf 3288473613)) (node (lf 3557187621) (lf 123152416637018) (lf 3557187621) (lf 3557187621)) (node (lf 12913148743045081579550) (lf 972865486348091414) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457357)) (node (node (lf 2214797321) (lf 136350985551916) (lf 2214797321) (lf 2214797321)) (node (lf 516129) (lf 137998104707084) (lf 516129) (lf 516129)) (node (lf 66527500755045) (lf 855774096133701668) (lf 66527500755045) (lf 66527500755045)) (lf 1035945568885194763)) (node (node (lf 2886000675) (lf 7896161326730020814902) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 1130496975964553252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991349) (lf 104460584615998) (lf 991349) (lf 991349)) (lf 8412679151501408124952))) (node (node (node (lf 2483200005) (lf 6641602578033813061672) (lf 2483200005) (lf 2483200005)) (node (lf 12550774955) (lf 131955086458956) (lf 12550774955) (lf 12550774955)) (node (lf 1108007568553951430) (lf 720650714149552136) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293463)) (node (node (lf 1220629) (lf 8412526040109193527340) (lf 1220629) (lf 1220629)) (node (lf 135252682399910) (lf 126458870415456) (lf 135252682399910) (lf 135252682399910)) (node (lf 1153045214564942040) (lf 1071961172301299734) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490139)) (node (node (lf 85232590831888008332066826) (lf 7896125296833490157620) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 1130494775867523092) (lf 14161600707) (lf 14161600707)) (node (lf 16175177901) (lf 855777394668585002) (lf 16175177901) (lf 16175177901)) (lf 6641602569237720039448)) (node (node (lf 99517413499043) (lf 1026920777310224438) (lf 99517413499043) (lf 99517413499043)) (node (lf 130305886871749) (lf 855777395541000234) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130775) (lf 8191327257303536304202) (lf 16712130775) (lf 16712130775)) (lf 123155503644696))) (node (node (node (lf 1122313) (lf 7822239234749645635624) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 1026937270387376212) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101272279) (lf 792710505600253964) (lf 15101272279) (lf 15101272279)) (lf 3195179)) (node (node (lf 117110136316053) (lf 8486340038001930223660) (lf 117110136316053) (lf 117110136316053)) (node (lf 335897) (lf 15435907174) (lf 335897) (lf 335897)) (node (lf 57731139018789) (lf 7231979445490303877146) (lf 57731139018789) (lf 57731139018789)) (lf 3359083)) (node (node (lf 88521223397525) (lf 1008905279020679220) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369609413) (lf 138001460477974) (lf 15369609413) (lf 15369609413)) (node (lf 62129454063665) (lf 891809488611885104) (lf 62129454063665) (lf 62129454063665)) (lf 8264952076524132401176)) (node (node (lf 8412526037914533249156) (lf 126456051843126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6375989319) (lf 1130522265537675312) (lf 6375989319) (lf 6375989319)) (lf 1007707) (lf 92369446043676))) (node (node (node (lf 42333143932933) (lf 8486457129393218813992) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176731369638) (lf 8486511197877514797142) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 52232909905947) (lf 7969687075554907602964) (lf 52232909905947) (lf 52232909905947)) (lf 3522875)) (node (node (lf 1253401) (lf 117659287601196) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 1130484879457419272) (lf 4094124061) (lf 4094124061)) (node (lf 57731273252903) (lf 8781505950983259668512) (lf 57731273252903) (lf 57731273252903)) (lf 3449251)) (node (node (lf 4228112407) (lf 12080463924) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 1130525562596212762) (lf 127008023044291) (lf 127008023044291)) (node (lf 974931) (lf 7305793463174249873470) (lf 974931) (lf 974931)) (lf 7822338305145354944536)) (node (node (lf 1384489) (lf 117660227125306) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 1130525565414785092) (lf 14430150867) (lf 14430150867)) (lf 3162371) (lf 8486313007608072929308)))) (node (node (node (node (lf 1597573) (lf 9150548916650155622428) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 123158993305676) (lf 97318121808009) (lf 97318121808009)) (node (lf 9003002018649834291348) (lf 7969624018563054534664) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293453)) (node (node (lf 5435957257) (lf 126455112319016) (lf 5435957257) (lf 5435957257)) (node (lf 16376045732) (lf 15301640282) (lf 16376045732) (lf 16376045732)) (node (lf 15034212566) (lf 972868784883023894) (lf 15034212566) (lf 15034212566)) (lf 3244369)) (node (node (lf 119307817394325) (lf 819754094268170292) (lf 119307817394325) (lf 119307817394325)) (node (lf 1441185969645944864) (lf 1130494775330652172) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 66527500754985) (lf 7231979452087373643814) (lf 66527500754985) (lf 66527500754985)) (lf 7895909108658213191704)) (node (node (lf 11476967587) (lf 954863183674900534) (lf 11476967587) (lf 11476967587)) (node (lf 13691871426) (lf 1130496976098770982) (lf 13691871426) (lf 13691871426)) (node (lf 2040053) (lf 8781623061066245931070) (lf 2040053) (lf 2040053)) (lf 9150548914451132366872))) (node (node (node (lf 11074084997) (lf 9150359772062875484200) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350187) (lf 8486466160781729382484) (lf 33538393350187) (lf 33538393350187)) (node (lf 48934106603545) (lf 8191147077034557440008) (lf 48934106603545) (lf 48934106603545)) (lf 3375389)) (node (node (lf 83417800140907063963435012) (lf 9150395803058917769260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 450613) (lf 9150666047623862812768) (lf 450613) (lf 450613)) (node (lf 1153045214430691488) (lf 972888576092618774) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3408225)) (node (node (lf 102265051635858) (lf 8265096207105371308084) (lf 102265051635858) (lf 102265051635858)) (node (lf 8338874188302428700867) (lf 1130512368053829652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080994217999302828) (lf 7969903260431649685546) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 7895981166252251250712)) (node (node (lf 95119098552453) (lf 8412724203990356328502) (lf 95119098552453) (lf 95119098552453)) (node (lf 990904631520952460) (lf 1130514568553513002) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577650871) (lf 118754235842640) (lf 16577650871) (lf 16577650871)) (lf 1035911484293300248))) (node (node (node (lf 9740061028098951421958) (lf 8486322021404397453352) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1062944631225090188) (lf 8855473099850629562452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564384921) (lf 7453340366678639755276) (lf 14564384921) (lf 14564384921)) (lf 3440941)) (node (node (lf 117110136283269) (lf 102266124582956) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638710399003) (lf 1117024657037197418) (lf 34638710399003) (lf 34638710399003)) (node (lf 13134604255219358924836) (lf 7969741125347505913888) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3506539)) (node (node (lf 88521223348365) (lf 1116991671688183860) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377247941) (lf 138003205521430) (lf 125908377247941) (lf 125908377247941)) (node (lf 1657386792259289136) (lf 7969903263730184568880) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 98966247473176)) (node (node (lf 10846928731713944436742) (lf 9150666024534118629430) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 62128917192781) (lf 1130534360165761072) (lf 62128917192781) (lf 62128917192781)) (lf 2105595) (lf 7527046286976412385308))) (node (node (node (lf 81000834017446539126980612) (lf 8265105207707556298792) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 1026938369899003990) (lf 7583703085) (lf 7583703085)) (node (lf 12765696389844703002650) (lf 792714903646765076) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3440961)) (node (node (lf 48929945346069) (lf 11543461932) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074925) (lf 1130494775062216712) (lf 4094074925) (lf 4094074925)) (node (lf 108203214782563847118798918) (lf 87967910199328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375485)) (node (node (lf 2214830105) (lf 7527109351664846848054) (lf 2214830105) (lf 2214830105)) (node (lf 14564253833) (lf 1130494776672829472) (lf 14564253833) (lf 14564253833)) (node (lf 811091) (lf 8781532989073698357310) (lf 811091) (lf 811091)) (lf 9150503878454858579992)) (node (node (lf 3288670247) (lf 9150611983537613340730) (lf 3288670247) (lf 3288670247)) (node (lf 14430134419) (lf 1130525565549002822) (lf 14430134419) (lf 14430134419)) (lf 3260675) (lf 6863008536317934354460))))) (node (node (node (node (node (lf 286725) (lf 8855256896282189807644) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 1116994970223198266) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544308436063486623764) (lf 138002266128458) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3482023)) (node (node (lf 112160656171140) (lf 1008898681950912552) (lf 112160656171140) (lf 112160656171140)) (node (lf 16174686377) (lf 126458199326806) (lf 16174686377) (lf 16174686377)) (node (lf 14832804045) (lf 81370840432660) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 48929945346057) (lf 125355869110316) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341791) (lf 1130514566271811592) (lf 4228341791) (lf 4228341791)) (node (lf 1108016365720846534) (lf 999887085186564128) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506557)) (node (node (lf 10805805208) (lf 9150422830154240180278) (lf 10805805208) (lf 10805805208)) (node (lf 118760544960648) (lf 1130507970812559392) (lf 118760544960648) (lf 118760544960648)) (node (lf 2056439) (lf 891817186803892286) (lf 2056439) (lf 2056439)) (lf 8412670144302153367576))) (node (node (node (lf 1089541) (lf 9150620974244193681436) (lf 1089541) (lf 1089541)) (node (lf 96768366002312) (lf 1035940071595622476) (lf 96768366002312) (lf 96768366002312)) (node (lf 103367511432038939215151126) (lf 972852292208476168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260687)) (node (node (lf 1543675923) (lf 6715425585324827770924) (lf 1543675923) (lf 1543675923)) (node (lf 4228309031) (lf 868442) (lf 4228309031) (lf 4228309031)) (node (lf 53332689952801) (lf 96762392346646) (lf 53332689952801) (lf 53332689952801)) (lf 3473749)) (node (node (lf 118757524668552) (lf 8855256909476329340980) (lf 118757524668552) (lf 118757524668552)) (node (lf 5033746499) (lf 1130514566540247052) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 792726998274670634) (lf 61030076604459) (lf 61030076604459)) (lf 6715371531134182948888)) (node (node (lf 55528894308389) (lf 8412679167994082541622) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 1130514568285077542) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 108858631127110) (lf 8121147495) (lf 8121147495)) (lf 1116976278525394968))) (node (node (node (lf 11074183301) (lf 7896017203845363302440) (lf 11074183301) (lf 11074183301)) (node (lf 11068316686594672508964) (lf 1117009263874228308) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 53332287332377) (lf 972852293282758664) (lf 53332287332377) (lf 53332287332377)) (lf 3178789)) (node (node (lf 117108525670547) (lf 8855256905078282829868) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120623145) (lf 126459138850916) (lf 8120623145) (lf 8120623145)) (node (lf 15504023779) (lf 118754235842582) (lf 15504023779) (lf 15504023779)) (lf 3391845)) (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (node (lf 13758931139) (lf 137999044263958) (lf 13758931139) (lf 13758931139)) (node (lf 1648379043718676558) (lf 1071950177185366058) (lf 1648379043718676558) (lf 1648379043718676558)) (lf 8855211858086892765208)) (node (node (lf 99517413499013) (lf 8486529194683838267446) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465227) (lf 1071950177655177258) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315284696) (lf 1071975465952804952) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 9150666008041444212760))) (node (node (node (lf 221195) (lf 837761896781660200) (lf 221195) (lf 221195)) (node (lf 1958065) (lf 14227947604) (lf 1958065) (lf 1958065)) (node (lf 136903762026649) (lf 8781505939988143390732) (lf 136903762026649) (lf 136903762026649)) (lf 3424565)) (node (node (lf 30238650343447) (lf 8265096202707324796972) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178115550791936065562) (lf 137999045009434) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1099004218327990436) (lf 792721502327144480) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457393)) (node (node (lf 2214846491) (lf 123157382692916) (lf 2214846491) (lf 2214846491)) (node (lf 12027664488512300269574) (lf 1130500273828397082) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140753663541424) (lf 1071953475720052784) (lf 140753663541424) (lf 140753663541424)) (lf 819738702179123224)) (node (node (lf 127004935774371) (lf 9150503897146556252218) (lf 127004935774371) (lf 127004935774371)) (node (lf 12396716473473078771728) (lf 972881981371777086) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2105565) (lf 8855211860285916020764)))) (node (node (node (node (lf 548875) (lf 8264979100320919928860) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 116561923440716) (lf 7046766629) (lf 7046766629)) (node (lf 117112149942421) (lf 118755511042136) (lf 117112149942421) (lf 117112149942421)) (lf 3211529)) (node (node (lf 253963) (lf 123156577386536) (lf 253963) (lf 253963)) (node (lf 3959857203) (lf 9150666042126304673878) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034775) (lf 720660604922314774) (lf 53332690034775) (lf 53332690034775)) (lf 3293511)) (node (node (lf 1677893641) (lf 11543593004) (lf 1677893641) (lf 1677893641)) (node (lf 516157) (lf 137997836943368) (lf 516157) (lf 516157)) (node (lf 1108016365720617126) (lf 7969786163542802956324) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1116991671687872523)) (node (node (lf 1335331) (lf 8486421108292781178934) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 87969185464352) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 909831585313407038) (lf 2056403) (lf 2056403)) (lf 9150539907251877609496))) (node (node (node (lf 4630585349) (lf 9150666010240467468316) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861283) (lf 1117004865827848268) (lf 58827831861283) (lf 58827831861283)) (node (lf 1108007568621101266) (lf 7010483398720960593928) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3162391)) (node (node (lf 14161191059) (lf 7896017206044386557996) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 125359358771296) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401054597152) (lf 972881979022753814) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391835)) (node (node (lf 50031738724379) (lf 8412553066105004310580) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 1130534357749841932) (lf 14161584323) (lf 14161584323)) (node (lf 13355992207350703931434) (lf 855777393057972266) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 756688307395821592)) (node (node (lf 95119098552483) (lf 9150548930943806783542) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535388872717) (lf 137999850209318) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 972888576092667978) (lf 7986798647) (lf 7986798647)) (lf 1008889886529028120))) (node (node (node (lf 188423) (lf 98967321215016) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 8855446078252865290324) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564384981) (lf 7010483400919983849484) (lf 14564384981) (lf 14564384981)) (lf 3260711)) (node (node (lf 117108525703317) (lf 7822257251347178405932) (lf 117108525703317) (lf 117108525703317)) (node (lf 991285) (lf 131956697071716) (lf 991285) (lf 991285)) (node (lf 15504007331) (lf 7010483408616565243930) (lf 15504007331) (lf 15504007331)) (lf 3539301)) (node (node (lf 18143888187405) (lf 8855401024664405458996) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 137999849668630) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856913489) (lf 855780693203468336) (lf 62129856913489) (lf 62129856913489)) (lf 7822230218754297856024)) (node (node (lf 6641602578041397330052) (lf 125356540198966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302214727) (lf 1130514568956166192) (lf 5302214727) (lf 5302214727)) (lf 140754200461528) (lf 6715371533333206204444))) (node (node (node (lf 24740152582149) (lf 7896161319033439420456) (lf 24740152582149) (lf 24740152582149)) (node (lf 1564839) (lf 1117010363385856086) (lf 1564839) (lf 1564839)) (node (lf 16711884953) (lf 720657306387398676) (lf 16711884953) (lf 16711884953)) (lf 3359035)) (node (node (lf 84023517546404981246148614) (lf 116559775957036) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499771) (lf 138002266234954) (lf 499771) (lf 499771)) (node (lf 61029942616163) (lf 7969849211738563002400) (lf 61029942616163) (lf 61029942616163)) (lf 3252619)) (node (node (lf 2080595991) (lf 9150620987438333214772) (lf 2080595991) (lf 2080595991)) (node (lf 14430036163) (lf 1130514567479771162) (lf 14430036163) (lf 14430036163)) (node (lf 958547) (lf 999895881279586352) (lf 958547) (lf 958547)) (lf 837753100688637976)) (node (node (lf 127005875298467) (lf 9150539925943575281722) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107603027) (lf 1130534361105285182) (lf 6107603027) (lf 6107603027)) (lf 17249018081) (lf 6862999529118679597084)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265050841116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 1117004865827717196) (lf 7046766601) (lf 7046766601)) (node (lf 9003002018649834406036) (lf 1071978764957499486) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178765)) (node (node (lf 5435957261) (lf 125355600674856) (lf 5435957261) (lf 5435957261)) (node (lf 3557187605) (lf 1117015860944044122) (lf 3557187605) (lf 3557187605)) (node (lf 15034212566) (lf 999887084514967574) (lf 15034212566) (lf 15034212566)) (lf 3490125)) (node (node (lf 5972959257) (lf 7527091336166825705524) (lf 5972959257) (lf 5972959257)) (node (lf 4228259873) (lf 720652914045222924) (lf 4228259873) (lf 4228259873)) (node (lf 57731273498665) (lf 972867686445547556) (lf 57731273498665) (lf 57731273498665)) (lf 15435874315)) (node (node (lf 3422871587) (lf 8265096208204882935862) (lf 3422871587) (lf 3422871587)) (node (lf 99740291179273090748661770) (lf 1130507971080994852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958565) (lf 1071961172301447230) (lf 958565) (lf 958565)) (lf 8486466127796380549144))) (node (node (node (lf 4630814725) (lf 6715389554328785485864) (lf 4630814725) (lf 4630814725)) (node (lf 102266125508770) (lf 136353133035596) (lf 102266125508770) (lf 102266125508770)) (node (lf 1777753) (lf 8191093033839028895752) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 46731190542357) (lf 8486313016404165951532) (lf 46731190542357) (lf 46731190542357)) (node (lf 16510337207) (lf 1080987063388291168) (lf 16510337207) (lf 16510337207)) (node (lf 1013431976714764448) (lf 108857020432406) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3539291)) (node (node (lf 85232590957989897477251082) (lf 9150503893848021368884) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235342531) (lf 1130496974890811412) (lf 15235342531) (lf 15235342531)) (node (lf 15906676941) (lf 8781505956480817807402) (lf 15906676941) (lf 15906676941)) (lf 6715389545532692463640)) (node (node (lf 125905692565667) (lf 100062672404534) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 1130507971483648042) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 8781623067663315697738) (lf 16712130743) (lf 16712130743)) (lf 8486529178191163850776))) (node (node (node (lf 79790579942186610048679940) (lf 7896026211044618059816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577765) (lf 9150611997831264501844) (lf 130304007577765) (lf 130304007577765)) (node (lf 136904298930391) (lf 8781442889593360089100) (lf 136904298930391) (lf 136904298930391)) (lf 3244331)) (node (node (lf 99516339626117) (lf 837764095804915756) (lf 99516339626117) (lf 99516339626117)) (node (lf 991273) (lf 9150666050922397696102) (lf 991273) (lf 991273)) (node (lf 13134604255219359170628) (lf 7969849208440028119066) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3391851)) (node (node (lf 88521223397517) (lf 1026919677798596660) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369674949) (lf 138001997414422) (lf 15369674949) (lf 15369674949)) (node (lf 1657386792662138960) (lf 891809490222497840) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 8486313005409049673752)) (node (node (lf 8412526040113556504708) (lf 1080963973644107830) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731143) (lf 1130525564072607792) (lf 7449731143) (lf 7449731143)) (lf 1007675) (lf 6641602571436743295004))) (node (node (node (lf 42334217805837) (lf 8855392010868080934952) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 8855446079352376918102) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 7010483405318030360596) (lf 52232909840411) (lf 52232909840411)) (lf 3277119)) (node (node (lf 18143619768341) (lf 1008900880974168108) (lf 18143619768341) (lf 18143619768341)) (node (lf 499765) (lf 137997836271624) (lf 499765) (lf 499765)) (node (lf 61029808365607) (lf 7969885240535582031904) (lf 61029808365607) (lf 61029808365607)) (lf 3506553)) (node (node (lf 6375596055) (lf 9150666023434607001652) (lf 6375596055) (lf 6375596055)) (node (lf 126458200121538) (lf 137999044902938) (lf 126458200121538) (lf 126458200121538)) (node (lf 1007715) (lf 882809985938522174) (lf 1007715) (lf 1007715)) (lf 918817892907712536)) (node (node (lf 2751782949) (lf 1080966172667232314) (lf 2751782949) (lf 2751782949)) (node (lf 14295916739) (lf 1130534361507938372) (lf 14295916739) (lf 14295916739)) (lf 3187075) (lf 810733701947621404)))) (node (node (node (node (lf 1335443) (lf 8412724189696705167388) (lf 1335443) (lf 1335443)) (node (lf 792726454291169416) (lf 8486529206778466173004) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1761367) (lf 666607513118081032) (lf 1761367) (lf 1761367)) (lf 3326221)) (node (node (lf 3288604689) (lf 11275157544) (lf 3288604689) (lf 3288604689)) (node (lf 16376045716) (lf 1117019159478976602) (lf 16376045716) (lf 16376045716)) (node (lf 1827030) (lf 999890383049900054) (lf 1827030) (lf 1827030)) (lf 3342673)) (node (node (lf 119307280490633) (lf 8264961099116549947444) (lf 119307280490633) (lf 119307280490633)) (node (lf 1597507) (lf 1130496974353940492) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 7969849215037097885734) (lf 66528037642341) (lf 66528037642341)) (lf 8412417942723020161048)) (node (node (lf 15235063971) (lf 8855392018564662329398) (lf 15235063971) (lf 15235063971)) (node (lf 13691871426) (lf 1130500274633703462) (lf 13691871426) (lf 13691871426)) (node (lf 2007269) (lf 999903577860980798) (lf 2007269) (lf 2007269)) (lf 117657945423896))) (node (node (node (lf 13221568645) (lf 94569274638376) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 963886875604074580) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769431) (lf 7969849198544423469064) (lf 66526963769431) (lf 66526963769431)) (lf 3391773)) (node (node (lf 86321931657363) (lf 98967589650476) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120623157) (lf 131956428636256) (lf 8120623157) (lf 8120623157)) (node (lf 1859683) (lf 111057654333462) (lf 1859683) (lf 1859683)) (lf 3440993)) (node (node (lf 10470252690) (lf 8412670159695316156468) (lf 10470252690) (lf 10470252690)) (node (lf 1613893) (lf 1130514567077117972) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 909820590197129258) (lf 1957999) (lf 1957999)) (lf 774702704831594520)) (node (node (lf 125905692598437) (lf 1008906379203444790) (lf 125905692598437) (lf 125905692598437)) (node (lf 1062962225558880396) (lf 138000118448170) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1117028512710705334) (lf 1071975465952673872) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 9150620972045170425880))) (node (node (node (lf 10268778629) (lf 819747498272145448) (lf 10268778629) (lf 10268778629)) (node (lf 1062946280693858444) (lf 9150621005030519259220) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272277) (lf 855760900383555596) (lf 15101272277) (lf 15101272277)) (lf 3457325)) (node (node (lf 7822122132367603810436) (lf 8265060173910305767468) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638576115739) (lf 16107044970) (lf 34638576115739) (lf 34638576115739)) (node (lf 125909316706469) (lf 7010528447911373914144) (lf 125909316706469) (lf 125909316706469)) (lf 3285391)) (node (node (lf 990879889489084564) (lf 12080332852) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289221) (lf 138003608223766) (lf 117111747289221) (lf 117111747289221)) (node (lf 140753663541484) (lf 909823888732012592) (lf 140753663541484) (lf 140753663541484)) (lf 6863008534118911098904)) (node (node (lf 10847144904496058220550) (lf 131953610063926) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62128917192721) (lf 1130512370872401982) (lf 62128917192721) (lf 62128917192721)) (lf 2056429) (lf 7822194192156302082076))) (node (node (node (lf 95118293049477) (lf 8486466136592473571368) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703081) (lf 9150611998930776129622) (lf 7583703081) (lf 7583703081)) (node (lf 12765696388194831515674) (lf 792714905257377812) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522881)) (node (node (lf 18143619768329) (lf 9150593961442522431532) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074909) (lf 1130496974085505032) (lf 4094074909) (lf 4094074909)) (node (lf 108203214782563847118798886) (lf 1071944679627030560) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391869)) (node (node (lf 53328528777241) (lf 837769592289312822) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564237449) (lf 1130496975696117792) (lf 14564237449) (lf 14564237449)) (node (lf 811059) (lf 7453376422963449479230) (lf 811059) (lf 811059)) (lf 112160387203096)) (node (node (lf 26940786663433) (lf 125356808634426) (lf 26940786663433) (lf 26940786663433)) (node (lf 963886882651390098) (lf 1130534361642156102) (lf 963886882651390098) (lf 963886882651390098)) (lf 3293443) (lf 7527091322972686172188))))) (node (node (node (node (node (lf 548869) (lf 9150404801462079504412) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 12483117114) (lf 3288670245) (lf 3288670245)) (node (lf 102762974708232082422267924) (lf 1130534361910591562) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3514795)) (node (node (lf 112161729912964) (lf 11275026472) (lf 112161729912964) (lf 112161729912964)) (node (lf 132503030833321) (lf 1080981565830152278) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832803997) (lf 1071938082557263892) (lf 14832803997) (lf 14832803997)) (lf 3211591)) (node (node (lf 5972893719) (lf 9150620983040286703660) (lf 5972893719) (lf 5972893719)) (node (lf 1432179320012849182) (lf 137997836746760) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1108016365720846502) (lf 8781650066171335786528) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539325)) (node (node (lf 15033704604) (lf 102266795671606) (lf 15033704604) (lf 15033704604)) (node (lf 14497136776) (lf 1130514567882424352) (lf 14497136776) (lf 14497136776)) (node (lf 2023651) (lf 909831583702794302) (lf 2023651) (lf 2023651)) (lf 8486457120597125791768))) (node (node (node (lf 872488965) (lf 126454307012636) (lf 872488965) (lf 872488965)) (node (lf 96768365985928) (lf 8855473095452583051340) (lf 96768365985928) (lf 96768365985928)) (node (lf 122610110881991) (lf 999873890375352328) (lf 122610110881991) (lf 122610110881991)) (lf 3293455)) (node (node (lf 1812111379) (lf 6862999537914772619308) (lf 1812111379) (lf 1812111379)) (node (lf 4228309015) (lf 1117024657037197402) (lf 4228309015) (lf 4228309015)) (node (lf 53332287299617) (lf 96764002959382) (lf 53332287299617) (lf 53332287299617)) (lf 3490133)) (node (node (lf 118757994471560) (lf 9150404814656219037748) (lf 118757994471560) (lf 118757994471560)) (node (lf 5570617411) (lf 137998105182220) (lf 5570617411) (lf 5570617411)) (node (lf 58830516477995) (lf 7969786166841337839658) (lf 58830516477995) (lf 58830516477995)) (lf 7822176175558769311768)) (node (node (lf 55528894341157) (lf 8486466144289054965814) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 137999850012710) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 1071965570347958342) (lf 8121147479) (lf 8121147479)) (lf 10201284632))) (node (node (node (lf 13221666949) (lf 8264952085320225423400) (lf 13221666949) (lf 13221666949)) (node (lf 11068316686594672508940) (lf 14227816532) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 66526426865689) (lf 7969660049559096819724) (lf 66526426865689) (lf 66526426865689)) (lf 3309861)) (node (node (lf 117110136283283) (lf 9150404810258172526636) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120623129) (lf 1117018059967381604) (lf 8120623129) (lf 8120623129)) (node (lf 15369789635) (lf 1071975465952673814) (lf 15369789635) (lf 15369789635)) (lf 3424613)) (node (node (lf 18143888236565) (lf 8265105214304626065460) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295802051) (lf 87969184874518) (lf 14295802051) (lf 14295802051)) (node (lf 16175194343) (lf 855780691592855600) (lf 16175194343) (lf 16175194343)) (lf 9150359763266782461976)) (node (node (lf 125906229502117) (lf 1026920777712959542) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465223) (lf 1130534359763107882) (lf 5436465223) (lf 5436465223)) (node (lf 140754200477940) (lf 1071978764487688286) (lf 140754200477940) (lf 140754200477940)) (lf 131951596797976))) (node (node (node (lf 352267) (lf 102265856147496) (lf 352267) (lf 352267)) (node (lf 1400999) (lf 9150666041026793046100) (lf 1400999) (lf 1400999)) (node (lf 16711950553) (lf 972854491232206860) (lf 16711950553) (lf 16711950553)) (lf 3522869)) (node (node (lf 47832447000599) (lf 8412670155297269645356) (lf 47832447000599) (lf 47832447000599)) (node (lf 137451705688234) (lf 138000521404464) (lf 137451705688234) (lf 137451705688234)) (node (lf 9003074083391570215076) (lf 8781442900588476366880) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3482023)) (node (node (lf 2214846487) (lf 9150611980239078457396) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106338197510) (lf 1130507970409906202) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140753663525040) (lf 8191327243009885143088) (lf 140753663525040) (lf 140753663525040)) (lf 8855256894083166552088)) (node (node (lf 12282306727) (lf 112162668904506) (lf 12282306727) (lf 12282306727)) (node (lf 12396716473473078755344) (lf 1130522266477199422) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 1941725) (lf 9150359765465805717532)))) (node (node (node (node (lf 286739) (lf 8412553052910864777244) (lf 286739) (lf 286739)) (node (lf 3288670217) (lf 8855401037858544992332) (lf 3288670217) (lf 3288670217)) (node (lf 121510599237781) (lf 1130534362850115672) (lf 121510599237781) (lf 121510599237781)) (lf 3227913)) (node (node (lf 9961593097067841011718) (lf 8486529186987256873000) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 3959873587) (lf 131955757547606) (lf 3959873587) (lf 3959873587)) (node (lf 53332690001951) (lf 855768595756695574) (lf 53332690001951) (lf 53332690001951)) (lf 3342663)) (node (node (lf 48929945329673) (lf 9150666019036560490540) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228358193) (lf 1130534357481406472) (lf 4228358193) (lf 4228358193)) (node (lf 9076870067985174806694) (lf 7305766427282834440228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 837769590141796359)) (node (node (lf 2617548835) (lf 9150503894947532996662) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 1130534359092019232) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 972881979022901310) (lf 1859795) (lf 1859795)) (lf 116558433779736))) (node (node (node (lf 1409392645) (lf 131951865233436) (lf 1409392645) (lf 1409392645)) (node (lf 10994520700901422022666) (lf 13691076684) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1108004270019068102) (lf 7969714090555602108424) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227927)) (node (node (lf 14161240211) (lf 810742496966901804) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 1035951066711900256) (lf 65425170161703) (lf 65425170161703)) (node (lf 123710025179297) (lf 999903577189629974) (lf 123710025179297) (lf 123710025179297)) (lf 3440987)) (node (node (lf 50031738740763) (lf 837768493851426868) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 137998641578004) (lf 15235326147) (lf 15235326147)) (node (lf 16175177957) (lf 7969849217236121141290) (lf 16175177957) (lf 16175177957)) (lf 9150341748868272947224)) (node (node (lf 99517145063587) (lf 117659958689846) (lf 99517145063587) (lf 99517145063587)) (node (lf 1495239061920104516) (lf 1130534359494672422) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7986667575) (lf 111057654382666) (lf 7986667575) (lf 7986667575)) (lf 8855446045267516456984))) (node (node (node (lf 319495) (lf 6863008542915004121128) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 9150593983432754987092) (lf 97318390292621) (lf 97318390292621)) (node (lf 136903762043093) (lf 7969714092754625363980) (lf 136903762043093) (lf 136903762043093)) (lf 3309863)) (node (node (lf 99516071190661) (lf 837764094731173932) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120606761) (lf 136354743648356) (lf 8120606761) (lf 8120606761)) (node (lf 1035953273856082082) (lf 7969714100451206758426) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359079)) (node (node (lf 10478020867438799962132) (lf 9150548929844295155764) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 125908377182403) (lf 138000118136854) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856913457) (lf 8781505959779352690736) (lf 62129856913457) (lf 62129856913457)) (lf 7896017195049270280216)) (node (node (lf 8412526040113757855906) (lf 1035927976967716918) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6375989323) (lf 138000521101360) (lf 6375989323) (lf 6375989323)) (lf 2056315) (lf 756690506419077148))) (node (node (node (lf 24740957921293) (lf 8265096200508301541416) (lf 24740957921293) (lf 24740957921293)) (node (lf 1958055) (lf 14362034262) (lf 1958055) (lf 1958055)) (node (lf 9150593986187843240088) (lf 855765297221779476) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3440955)) (node (node (lf 84023517546408279848181766) (lf 8265105209906579554348) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094124085) (lf 138003608412254) (lf 4094124085) (lf 4094124085)) (node (lf 61029942616135) (lf 8191210140623480274976) (lf 61029942616135) (lf 61029942616135)) (lf 3408249)) (node (node (lf 4228112411) (lf 126455917625396) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 137999044706330) (lf 15503777987) (lf 15503777987)) (node (lf 1007735) (lf 8781650074967428808752) (lf 1007735) (lf 1007735)) (lf 9150422813661565763608)) (node (node (lf 15503646887) (lf 116560715481146) (lf 15503646887) (lf 15503646887)) (node (lf 6107619411) (lf 1130512371275055172) (lf 6107619411) (lf 6107619411)) (lf 17248952545) (lf 7822230220953321111580)))) (node (node (node (node (lf 1204357) (lf 9150503880653881835548) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 13690945612) (lf 97318121824421) (lf 97318121824421)) (node (lf 9002984002601856041108) (lf 1130534363252768862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195149)) (node (node (lf 2214731785) (lf 8855473075661373751336) (lf 2214731785) (lf 2214731785)) (node (lf 3557072917) (lf 15033172058) (lf 3557072917) (lf 3557072917)) (node (lf 15034212566) (lf 87967909806102) (lf 15034212566) (lf 15034212566)) (lf 3178833)) (node (node (lf 5972893705) (lf 7822239241346715402292) (lf 5972893705) (lf 5972893705)) (node (lf 499761) (lf 720652914447876108) (lf 499761) (lf 499761)) (node (lf 66528037642343) (lf 7969786164642314584102) (lf 66528037642343) (lf 66528037642343)) (lf 6198808653873847435288)) (node (node (lf 6644097059) (lf 8412670160794827784246) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385855918090) (lf 1130512369127571492) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958549) (lf 8191327250706466537534) (lf 958549) (lf 958549)) (lf 963853890255241240))) (node (node (node (lf 9463472261) (lf 6862963506918730334248) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 8265105231896812109908) (lf 1417261) (lf 1417261)) (node (lf 53332287348821) (lf 7969741112153366380552) (lf 53332287348821) (lf 53332287348821)) (lf 3195163)) (node (node (lf 46732801155093) (lf 810742498040643628) (lf 46732801155093) (lf 46732801155093)) (node (lf 16510279846) (lf 1117015860944126048) (lf 16510279846) (lf 16510279846)) (node (lf 1153045214564941984) (lf 972886377069330454) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277151)) (node (node (lf 85232590957989897410068490) (lf 112162266251316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 1130500273425743892) (lf 14161633475) (lf 14161633475)) (node (lf 15906676909) (lf 7969885246033140170794) (lf 15906676909) (lf 15906676909)) (lf 6862963498122637312024)) (node (node (lf 125906229436579) (lf 1116992771199811638) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886871693) (lf 1130511270018580522) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781975) (lf 1071967769371410506) (lf 16577781975) (lf 16577781975)) (lf 9150611964845915668504))) (node (node (node (lf 9739988966106397196292) (lf 8264961092519480180776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693907620) (lf 125358553464916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709622509721) (lf 7231979437793722482700) (lf 123709622509721) (lf 123709622509721)) (lf 3260715)) (node (node (lf 117108525670533) (lf 8855274919476792344620) (lf 117108525670533) (lf 117108525670533)) (node (lf 991257) (lf 131956831289446) (lf 991257) (lf 991257)) (node (lf 13134604255219359170596) (lf 972862187813601306) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3441003)) (node (node (lf 86322065875085) (lf 98963160776756) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295801989) (lf 138002265882646) (lf 14295801989) (lf 14295801989)) (node (lf 1657386792662138928) (lf 8781541988576371720240) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 8855247886883911794712)) (node (node (lf 8412526040113757855876) (lf 1116992771199942710) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449862223) (lf 138000521297968) (lf 7449862223) (lf 7449862223)) (lf 2056379) (lf 6715389547731715719196))) (node (node (node (lf 80999653353768227677749252) (lf 9150539916047970631720) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703017) (lf 9150593984532266614870) (lf 3288703017) (lf 3288703017)) (node (lf 50033349713947) (lf 7969714097152671875092) (lf 50033349713947) (lf 50033349713947)) (lf 3350935)) (node (node (lf 13745439023113) (lf 1026915279752085548) (lf 13745439023113) (lf 13745439023113)) (node (lf 499757) (lf 1130491476527284232) (lf 499757) (lf 499757)) (node (lf 65428391780391) (lf 7969903254934091546656) (lf 65428391780391) (lf 65428391780391)) (lf 3187075)) (node (node (lf 6375858207) (lf 131953475846196) (lf 6375858207) (lf 6375858207)) (node (lf 14564253893) (lf 1130534358689366042) (lf 14564253893) (lf 14564253893)) (node (lf 1007699) (lf 8191237178713918963774) (lf 1007699) (lf 1007699)) (lf 8412634115505134338072)) (node (node (lf 22542605918217) (lf 12482986042) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916691) (lf 1130514570432561222) (lf 14295916691) (lf 14295916691)) (lf 3195139) (lf 9150395794262824747036)))) (node (node (node (node (lf 1597587) (lf 9150593952646429409308) (lf 1597587) (lf 1597587)) (node (lf 96768366002340) (lf 8855464088253328293964) (lf 96768366002340) (lf 96768366002340)) (node (lf 52232775720983) (lf 7969660047360073564168) (lf 52232775720983) (lf 52232775720983)) (lf 3162383)) (node (node (lf 5436088337) (lf 9150666016837537234984) (lf 5436088337) (lf 5436088337)) (node (lf 134152566636692) (lf 15435874394) (lf 134152566636692) (lf 134152566636692)) (node (lf 1843297) (lf 91266444738582) (lf 1843297) (lf 1843297)) (lf 3375445)) (node (node (lf 119307817394313) (lf 8412535051706494795828) (lf 119307817394313) (lf 119307817394313)) (node (lf 4765294659) (lf 1130500272888872972) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 8191210143922015158310) (lf 62129454227497) (lf 62129454227497)) (lf 9150287705672744402968)) (node (node (lf 1017906985415508131) (lf 9150539923744552026166) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1671371) (lf 1130507971215212582) (lf 1671371) (lf 1671371)) (node (lf 2007253) (lf 8781650082664010203198) (lf 2007253) (lf 2007253)) (lf 1008889885857890328))) (node (node (node (lf 10000375941) (lf 6715425583125804515368) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898341) (lf 8855401042256591503444) (lf 33538124898341) (lf 33538124898341)) (node (lf 53332287348761) (lf 8191210127429340741640) (lf 53332287348761) (lf 53332287348761)) (lf 3440925)) (node (node (lf 99516071190675) (lf 6863008545114027376684) (lf 99516071190675) (lf 99516071190675)) (node (lf 450601) (lf 136354475212896) (lf 450601) (lf 450601)) (node (lf 6913040483) (lf 6979977238) (lf 6913040483) (lf 6913040483)) (lf 3490145)) (node (node (lf 12483526811) (lf 954862084163272756) (lf 12483526811) (lf 12483526811)) (node (lf 55531042086981) (lf 137998642053140) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929895) (lf 972870984980430890) (lf 62129856929895) (lf 62129856929895)) (lf 8264916047727113371672)) (node (node (lf 99517145063557) (lf 8855446061760190873654) (lf 99517145063557) (lf 99517145063557)) (node (lf 1062970472097464460) (lf 1130522265135022122) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2039929) (lf 122052770775120) (lf 2039929) (lf 2039929)) (lf 126454038577176))) (node (node (node (lf 11342651529) (lf 8855256902879259574312) (lf 11342651529) (lf 11342651529)) (node (lf 1450155) (lf 126458065109076) (lf 1450155) (lf 1450155)) (node (lf 123709622493337) (lf 7969849200743446724620) (lf 123709622493337) (lf 123709622493337)) (lf 3522861)) (node (node (lf 7822230218758660702340) (lf 9150503889449974857772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576050203) (lf 16643981418) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307497435301) (lf 7010555469509138186272) (lf 130307497435301) (lf 130307497435301)) (lf 3309935)) (node (node (lf 990879889489084556) (lf 1008905279691817012) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311429) (lf 138004682096662) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153054011731837104) (lf 972874282441506864) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 7822239225953552613400)) (node (node (lf 10847144912192706764806) (lf 136351656640566) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12396644407632502292496) (lf 1130514569895690302) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2056413) (lf 7895981168451274506268))) (node (node (node (lf 112710479093893) (lf 8855401018067335692328) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914660876304) (lf 125358687682646) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101305045) (lf 855765300040679444) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 2214797335) (lf 123156845821996) (lf 2214797335) (lf 2214797335)) (node (lf 4094009373) (lf 1130500272620437512) (lf 4094009373) (lf 4094009373)) (node (lf 127008828350631) (lf 8191327234213792120864) (lf 127008828350631) (lf 127008828350631)) (lf 3416479)) (node (node (lf 6509830173) (lf 8486340043499488362550) (lf 6509830173) (lf 6509830173)) (node (lf 14497136836) (lf 1130500274231050272) (lf 14497136836) (lf 14497136836)) (node (lf 111830139851395718072385586) (lf 891817185193279550) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 7896161310237346398232)) (node (node (lf 57727649128487) (lf 1035930175990972474) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933972369477) (lf 138002265931850) (lf 48933972369477) (lf 48933972369477)) (lf 3318163) (lf 7822239228152575868956))))) (node (node (node (node (node (lf 155659) (lf 100066027552796) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 131953878499386) (lf 26940786647049) (lf 26940786647049)) (node (lf 12544308434414017740820) (lf 138003608223824) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3383707)) (node (node (lf 112161730035853) (lf 1008898682622050344) (lf 112161730035853) (lf 112161730035853)) (node (lf 131953275011240) (lf 1117010363385987158) (lf 131953275011240) (lf 131953275011240)) (node (lf 14832738461) (lf 8191327227616722354196) (lf 14832738461) (lf 14832738461)) (lf 3227975)) (node (node (lf 18143619751945) (lf 1080958476085968940) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325111) (lf 1130522262853320712) (lf 12819325111) (lf 12819325111)) (node (lf 1071983720075411622) (lf 1071944679627227168) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3383707)) (node (node (lf 15033704600) (lf 7896125297933001785398) (lf 15033704600) (lf 15033704600)) (node (lf 14497120392) (lf 137999447359520) (lf 14497120392) (lf 14497120392)) (node (lf 2023635) (lf 7969903271426765963326) (lf 2023635) (lf 2023635)) (lf 954846691000483864))) (node (node (node (lf 1409359877) (lf 1116978477548781596) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 9150621000632472748108) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571270) (lf 74773770190856) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326223)) (node (node (lf 1812127763) (lf 7527082324569524437036) (lf 1812127763) (lf 1812127763)) (node (lf 3691307031) (lf 16107044954) (lf 3691307031) (lf 3691307031)) (node (lf 1585320401457315920) (lf 1071953475719790614) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424599)) (node (node (lf 972865490711117960) (lf 100067638165556) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13356277955) (lf 1130525561656688652) (lf 13356277955) (lf 13356277955)) (node (lf 13355992209000575549514) (lf 7231979454286396899370) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 7895963151853741735960)) (node (node (lf 55528357404677) (lf 963870382929657910) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535388921869) (lf 1130522264866586662) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 8781623065464292442182) (lf 8121147447) (lf 8121147447)) (lf 8412724187497681911832))) (node (node (node (lf 13221798021) (lf 8855247895680004816936) (lf 13221798021) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 8412724220483030745172) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 66526963769369) (lf 6272586616372495335436) (lf 66526963769369) (lf 66526963769369)) (lf 3162407)) (node (node (lf 86321931657349) (lf 100067101294636) (lf 86321931657349) (lf 86321931657349)) (node (lf 434217) (lf 15301689444) (lf 434217) (lf 434217)) (node (lf 15369789603) (lf 1071978764487606294) (lf 15369789603) (lf 15369789603)) (lf 3457381)) (node (node (lf 18143888236557) (lf 8412679166894570913844) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543875) (lf 137999446966294) (lf 15369543875) (lf 15369543875)) (node (lf 16108085478) (lf 7969849220534656024624) (lf 16108085478) (lf 16108085478)) (lf 94568200896536)) (node (node (lf 125905692565637) (lf 8855464076158700388406) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 1130507971886301232) (lf 6376005711) (lf 6376005711)) (lf 1153058410315284696) (lf 136349643374616))) (node (node (node (lf 614411) (lf 9150503887250951602216) (lf 614411) (lf 614411)) (node (lf 1564843) (lf 131955623329876) (lf 1564843) (lf 1564843)) (node (lf 15101272217) (lf 972854492306014220) (lf 15101272217) (lf 15101272217)) (lf 3227961)) (node (node (lf 84022336846697872777953286) (lf 954857686116761644) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 137451705688218) (lf 138001460928574) (lf 137451705688218) (lf 137451705688218)) (node (lf 1099008066820014244) (lf 7231979448788838760480) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359091)) (node (node (lf 4228128799) (lf 125356405981236) (lf 4228128799) (lf 4228128799)) (node (lf 12027736550504854511622) (lf 1130511268944838682) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 974965) (lf 972874283515314224) (lf 974965) (lf 974965)) (lf 9150404799263056248856)) (node (node (lf 15503532199) (lf 8412670162993851039802) (lf 15503532199) (lf 15503532199)) (node (lf 1728595) (lf 1130525565012131902) (lf 1728595) (lf 1728595)) (lf 1153058959936815324) (lf 94568469331996)))) (node (node (node (node (lf 548883) (lf 837755299711893532) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 9150548943038434689100) (lf 7046832169) (lf 7046832169)) (node (lf 119311307415701) (lf 122054045925470) (lf 119311307415701) (lf 119311307415701)) (lf 3260681)) (node (node (lf 1140957193) (lf 8855464068462118993960) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (node (lf 12913153249393756454942) (lf 855771894291628054) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195211)) (node (node (lf 5972893717) (lf 131952938975276) (lf 5972893717) (lf 5972893717)) (node (lf 516145) (lf 1130484879725854732) (lf 516145) (lf 516145)) (node (lf 62129454243941) (lf 7969849213937586257956) (lf 62129454243941) (lf 62129454243941)) (lf 12214255623)) (node (node (lf 2885984291) (lf 112162400469046) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 1130494776941264932) (lf 58829979607107) (lf 58829979607107)) (node (lf 1126035163149254866) (lf 999903577189777470) (lf 1126035163149254866) (lf 1126035163149254866)) (lf 8265105198911463276568))) (node (node (node (lf 4630618117) (lf 136349911810076) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 9150666036628746534988) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568621101254) (lf 8191075019440519381000) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3277079)) (node (node (lf 115459056894099) (lf 8264952087519248678956) (lf 115459056894099) (lf 115459056894099)) (node (lf 12752183462) (lf 9150621011627589025888) (lf 12752183462) (lf 12752183462)) (node (lf 141302345441441) (lf 104460584468502) (lf 141302345441441) (lf 141302345441441)) (lf 3473755)) (node (node (lf 85231410240267290920763402) (lf 102266661453876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 1130491477332590612) (lf 13624729795) (lf 13624729795)) (node (lf 16175177933) (lf 8191210146121038413866) (lf 16175177933) (lf 16175177933)) (lf 92369177608216)) (node (node (lf 125905424130211) (lf 1008906378532306998) (lf 125905424130211) (lf 125905424130211)) (node (lf 1495237412451287052) (lf 1130500274902138922) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130791) (lf 1071967769371213898) (lf 16712130791) (lf 16712130791)) (lf 9150593950447406153752))) (node (node (node (lf 581639) (lf 7527091329569755938856) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 123159530176596) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441764505) (lf 720652913172807692) (lf 119311441764505) (lf 119311441764505)) (lf 3162411)) (node (node (lf 117108257235077) (lf 8412553061706957799468) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120606745) (lf 1117019159479009382) (lf 8120606745) (lf 8120606745)) (node (lf 1876069) (lf 792718202181648410) (lf 1876069) (lf 1876069)) (lf 3424615)) (node (node (lf 10478020867438799912972) (lf 117659824472116) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14295867589) (lf 138000520839190) (lf 14295867589) (lf 14295867589)) (node (lf 62129856716849) (lf 7969876242132420296752) (lf 62129856716849) (lf 62129856716849)) (lf 810731501850624024)) (node (node (lf 8412490009117514285188) (lf 8855473083357955145782) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449731147) (lf 972874284790382640) (lf 7449731147) (lf 7449731147)) (lf 1007723) (lf 9150341751067296202780))) (node (node (node (lf 42333143965709) (lf 8412670153098246389800) (lf 42333143965709) (lf 42333143965709)) (node (lf 1958079) (lf 8412724221582542372950) (lf 1958079) (lf 1958079)) (node (lf 52232909905995) (lf 972858889278242836) (lf 52232909905995) (lf 52232909905995)) (lf 3506491)) (node (node (lf 84023517546408279781031942) (lf 9150548925446248644652) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124077) (lf 1130480481410842632) (lf 4094124077) (lf 4094124077)) (node (lf 61029942616103) (lf 855771897110446112) (lf 61029942616103) (lf 61029942616103)) (lf 3424633)) (node (node (lf 6375596059) (lf 1116991671688314932) (lf 6375596059) (lf 6375596059)) (node (lf 15503909063) (lf 1130522264061280282) (lf 15503909063) (lf 15503909063)) (node (lf 974947) (lf 1071953475720249392) (lf 974947) (lf 974947)) (lf 102264782405656)) (node (node (lf 1035927981128999074) (lf 9150548933142830039098) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6107586579) (lf 138001863278660) (lf 6107586579) (lf 6107586579)) (lf 141303889133792) (lf 8412526031313100505116)))) (node (node (node (node (lf 1335429) (lf 9150539909450900865052) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 9150593979034708475980) (lf 92919941079177) (lf 92919941079177)) (node (lf 9003002017000365523092) (lf 138004682096744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244301)) (node (node (lf 3288473609) (lf 9150620980841263448104) (lf 3288473609) (lf 3288473609)) (node (lf 93091568025196665124454420) (lf 1117018059967332442) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1835231) (lf 1071944679626637334) (lf 1835231) (lf 1835231)) (lf 3211601)) (node (node (lf 88520954912905) (lf 7896026217641687826484) (lf 88520954912905) (lf 88520954912905)) (node (lf 401441) (lf 738667312957390860) (lf 401441) (lf 401441)) (node (lf 62129454243881) (lf 8781442903887011250214) (lf 62129454243881) (lf 62129454243881)) (lf 6346382606463792283672)) (node (node (lf 11208532131) (lf 8486457137089800208438) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 1130514568150859812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958517) (lf 972881980096708670) (lf 958517) (lf 958517)) (lf 8855401009271242670104))) (node (node (node (lf 10000343173) (lf 774711501998358568) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 8412679184486756958292) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426882133) (lf 7969786148149640167432) (lf 66526426882133) (lf 66526426882133)) (lf 3244315)) (node (node (lf 46732801187861) (lf 8855247897879028072492) (lf 46732801187861) (lf 46732801187861)) (node (lf 135252682399910) (lf 15033253984) (lf 135252682399910) (lf 135252682399910)) (node (lf 1153045214564909216) (lf 108858631045142) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3318163)) (node (node (lf 102814874558611) (lf 7896161325630509187124) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 1130507970007253012) (lf 15235375299) (lf 15235375299)) (node (lf 15906480301) (lf 891806191687614506) (lf 15906480301) (lf 15906480301)) (lf 7822194189957278826520)) (node (node (lf 99517413531813) (lf 12214550582) (lf 99517413531813) (lf 99517413531813)) (node (lf 1062970472097464516) (lf 1130512369530224682) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577781943) (lf 999917870841004112) (lf 16577781943) (lf 16577781943)) (lf 125354526933016))) (node (node (node (lf 9740061023700435124228) (lf 8412535045109425029160) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907596) (lf 1035944469642133588) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16711885015) (lf 7305766414088694906892) (lf 16711885015) (lf 16711885015)) (lf 3375405)) (node (node (lf 117110136348821) (lf 9150422824656682041388) (lf 117110136348821) (lf 117110136348821)) (node (lf 11511308763640348606488) (lf 136354877866086) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 13134604253569890156580) (lf 8191327230915257237530) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457387)) (node (node (lf 121506572230805) (lf 1080962874132348980) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369543813) (lf 16844980246) (lf 15369543813) (lf 15369543813)) (node (lf 1657386792661942320) (lf 909823887121399856) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 9150395792063801491480)) (node (node (lf 56628540153895) (lf 12214681654) (lf 56628540153895) (lf 56628540153895)) (node (lf 62128917192783) (lf 1071953476190060592) (lf 62128917192783) (lf 62128917192783)) (lf 208915397509180) (lf 6862963500321660567580))) (node (node (node (lf 81000833945388945089052676) (lf 116559507521576) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695672361) (lf 123159664394326) (lf 62125695672361) (lf 62125695672361)) (node (lf 12765696389844703002698) (lf 765693307493105684) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3408193)) (node (node (lf 1677910037) (lf 1116987273641672748) (lf 1677910037) (lf 1677910037)) (node (lf 499741) (lf 1130493675550572552) (lf 499741) (lf 499741)) (node (lf 61029808136231) (lf 972865486348484640) (lf 61029808136231) (lf 61029808136231)) (lf 3219847)) (node (node (lf 1318945) (lf 136351522422836) (lf 1318945) (lf 1318945)) (node (lf 13356277897) (lf 1130493677161185312) (lf 13356277897) (lf 13356277897)) (node (lf 1007667) (lf 882809987549134910) (lf 1007667) (lf 1007667)) (lf 8855355973274968883224)) (node (node (lf 57727112241189) (lf 9150593969139103825978) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430134467) (lf 138001997496390) (lf 14430134467) (lf 14430134467)) (lf 3252619) (lf 98966515908636)))) (node (node (node (node (lf 1597603) (lf 123155772080156) (lf 1597603) (lf 1597603)) (node (lf 792726454291169416) (lf 9150611993433217990732) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 48934106488855) (lf 720650709317632008) (lf 48934106488855) (lf 48934106488855)) (lf 3211535)) (node (node (lf 5436219409) (lf 131952670539816) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 131948912394330) (lf 1499191) (lf 1499191)) (node (lf 53332690018385) (lf 93463857414166) (lf 53332690018385) (lf 53332690018385)) (lf 3391829)) (node (node (lf 972865490711117960) (lf 8486322028001467220020) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5033730115) (lf 855760903269236748) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738601) (lf 855775195645329446) (lf 66527500738601) (lf 66527500738601)) (lf 85772107743256)) (node (node (lf 1351717) (lf 116560447045686) (lf 1351717) (lf 1351717)) (node (lf 13691871426) (lf 1130511269750145062) (lf 13691871426) (lf 13691871426)) (node (lf 2007221) (lf 1071961172301643838) (lf 2007221) (lf 2007221)) (lf 83569997987864))) (node (node (node (lf 11074117765) (lf 6862999535715749363752) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 9150548947436481200212) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882073) (lf 8781505937789120135176) (lf 66526426882073) (lf 66526426882073)) (lf 3490077)) (node (node (lf 117108257235091) (lf 8412535047308448284716) (lf 117108257235091) (lf 117108257235091)) (node (lf 450585) (lf 8855473108646722584676) (lf 450585) (lf 450585)) (node (lf 7181475939) (lf 130849266335766) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 102265051635858) (lf 8855392017465150701620) (lf 102265051635858) (lf 102265051635858)) (node (lf 11953868503918561476612) (lf 1130525562193559572) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13503521126143666995278) (lf 8781623050071129653290) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 8412490000317058220056)) (node (node (lf 125906229469349) (lf 9150593966940080570422) (lf 125906229469349) (lf 125906229469349)) (node (lf 8707854107422429315212) (lf 1130525563669954602) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121032793) (lf 130849266532432) (lf 8121032793) (lf 8121032793)) (lf 1116976278525526040))) (node (node (node (lf 92369178402948) (lf 9150404808059149271080) (lf 92369178402948) (lf 92369178402948)) (node (lf 1450151) (lf 1080980466318524500) (lf 1450151) (lf 1450151)) (node (lf 16711885013) (lf 8191210129628363997196) (lf 16711885013) (lf 16711885013)) (lf 3178801)) (node (node (lf 7822230220957683957892) (lf 112161729380396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558541550665770) (lf 136355548954736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1099008066820260036) (lf 792721500716531744) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408241)) (node (node (lf 990878240020267148) (lf 8855446060660679245876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 1130494776270176282) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507124990128) (lf 999895880608383024) (lf 132507124990128) (lf 132507124990128)) (lf 7896026202248525037592)) (node (node (lf 10847144912192639614982) (lf 918836584605384762) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12396716465226540220432) (lf 138001460625470) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2105589) (lf 8412490002516081475612))) (node (node (node (lf 112711552966797) (lf 9150548923247225389096) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686313) (lf 1035945569153761366) (lf 11879686313) (lf 11879686313)) (node (lf 15101305037) (lf 8781505944386189901844) (lf 15101305037) (lf 15101305037)) (lf 3178821)) (node (node (lf 48930482233367) (lf 1026915280154820652) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 1130507969201946632) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 972865487422292000) (lf 131407143297191) (lf 131407143297191)) (lf 3441021)) (node (node (lf 6509830169) (lf 837769593363054646) (lf 6509830169) (lf 6509830169)) (node (lf 118760544960648) (lf 855771897982861344) (lf 118760544960648) (lf 118760544960648)) (node (lf 2023669) (lf 7969885257028256448574) (lf 2023669) (lf 2023669)) (lf 954846689926742040)) (node (node (lf 2751782921) (lf 126456320278586) (lf 2751782921) (lf 2751782921)) (node (lf 46734814781461) (lf 1130522267282505802) (lf 46734814781461) (lf 46734814781461)) (lf 3350935) (lf 8264961085922410414108))))))
set_option maxRecDepth 524288 in
private def p25559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f1a769c3471bd9092e2ea824b04653b460218ecf832e072a30bc049011e01d402a8eaf0c2d3b3605380e69d970fb42458478827b0194116410d821a040c59641078bb6096c12e825881f7175409e85dd1c6e02a40b0806901f62cb40838b469d9302e42c186d38da60aca761c03700bd3afe34383648c371a6c33a861a8c331adc30c4e9b84a23a6a734ce6900bd38fe2eb86ed0dfa1bea573c08d0ddf38fc02a46058c0a1a92355c6fd0d5502e605c82bd13ad1a7e37886ee8cd7189404640b98172226a330c6fd0d3d02e605c866b1c8e2b9c75f8661118323045c14ec187422f72460c317178d198675f8bc70baa050409e8e5b0152050c5908b3700c2024401680750c2a1bdc33088c104d209f45f5854f17bd23062c085830bb6095c159829b11820ae445a4ebf8b060acc374c6e91be52b9e3358b631c8e0c3c5b2466b8172391c3358285121519ae2c182b31be619ac374c30113ad19ae2c182b31be616042ec8b511d7e230433581bb0b8a2fa44e289d50a36274a335c9b315ce0bac2c085830b9a176414c8b9312420a5414882cb05920b844ea87630cd6171c23187070866266434e86e89d7f16042c185d9054e0ae41608b9d042a0a6476540b9817237ca719cec316c902e67238ebf1d8238cc05c8e47054e2d42314c5d51d9102e67238b51009608d42ea8b9d1d9a2e4c10b8197042a2bfc1198bc7161e04045d980970476014c590860b027e1bdc59b862901460ae405c4ecd9c6e16040cf82991c8e160c2ec80a9166e0a541608ecb8b8a25ba719cec116ca0a7c7194ec98466006c71b4ec781520502762c02b00ad3b0e1878b629d830c0417f8ebf8b060acc4eb4ebd847e08ec5c98219178d02e62ea813f166e02e40a1813c827f175409f4b0f8baa00940138b21166e04fe0548155027d03ee07d80f5165e396c5874ead96c2148c5b54b8f87a20f347564207840e2e3a75dcb8502ca2d5275cc6f50c9d3ade1e983cf07923a845fe4eb5977228745db4e5f8322397a759c6eb0c913ac607a80e69d5f1bac3064e9f809a07ec74f4ead974628745d04eab8096023473780ee9d53106c210849b17513a9e04f808c9d4b1c1c3354ea3854e2732750ca1d17ed3a7e01380529d3b2e8c27b8bf49c83390413e4de596be2dac27b8a1d16d11b9e5d084ed175515f62be85d71bca1b9a74dc03f010139b673686489d33187437a86129d2f01040424e95806a0202749c5d513fd39a62ee8035006e057a2ffc3cf07a62fd22fec68d011a17fc31345f38c8e19342f985fd0c121a2c73445f78bee3a46310808c9d1f023430e86210be617dc30486871cd339a402b4e8d811a0d943108e8b8dd61a1a744c64d0d6e1a2a743c19103b53a1619183649d070c8c21083689d0313dc1b24e7f9cb62df273ecbcb143a2f2273dca1d17f139e65b48a1d16d539de029800101cd39d6737808c9cd739ac0464e738dd618b2738c5db0bb21572737c62d1cdb1bac3104e6b8c4638340734e69800a0d92733c52316a93996031806516c1398e0ac8e3c9cc3023471fce3f0c11397e02685d5011a18842fb83090c920a7c0ec4e5d82d6039a72dc1531ca1396637b86349caf0f0c6044e55878a013c0b7808d0c3a18842f985f70d2a1a1c1ee848b06c5394e37b861e9ca3175409e4e4f8be618240294e4d8c5e1b6c3254e4b81ce014c724c62b0dea1822723c5d504d638d41844e45813a3022369c26b0569075637e86d2839b193404685fd0c49005e0e6801703a9390e0c881d89c83023432f8e3f8dea187271ec03d010138ee1e883cd1c732fec50e8c048dc71554301c6030dc538de2ea81409c6b160c15a4e338baa0c22718c59d069e120c20846f38b32117c2e146058c0a1bca717c12b029938b60648e2b8b3e0a6a2e4c59908ae1722714c5b30be1389e2d98e258b321722711ce090041387e2cc83f1089a387a710c0c91c39387e06b84129c3b166414d4e1b8b3a0fc422784850196104a70cc59d01a20a6a374c3eb08051aa6374857c8d4318f433fc6f10d41198e2cc85af0b89181e34e86018e0e1aa22f8c5990b850b9e2ea82e6899b1bc4331433f8036007426643218bae1be437f86070c021aa436686c508ee134c26a8571064200cc27d818d067d0fbe241853306b20eda19fc3eb07de0cfc009867f0dea17c270bc59b09be17942084e1583320ba2709c2e704ce0ba2708c21900bd287619783a09437286c50e850f0a36289a50eca2f0a22289250dca1f143a145450d45cb8bd6172a174c5d505d1383e3448e0d8db618ba26cc59309b2382e2eb86c50de21bfa704c19b0b1d381e2d884949c0b156c13185649c0702ac1fd4e0188fe0ef26ffc5af0b9137f61e183e09bf70cac196858e9bf311fc1e04df788ca172a6fac5990b9537ce2ea8a049be31bd434a442f817a06c40104429885e161c2144def8b3e06fc2734ded839206d40104deb890e179a6f4c5d10716379e23b85d70d52379638386f89bc71bb4361c6fd0d8537862e882431bbf175c32d86e50e01377623f85e69bb717441c5847a9bb302b409d4dd78b1a161c2848dd584da140a525cdd5149610dc5394dd58876110451e47e385ea1f8a6e9c3f307ea00826e8c4610ea9373e13c85589b9b174c146830105d60b7a6e5c5d109160fb423b4dc985820b4c42e4dc784f2090a2e0c5910b81) (q (ReplayFast.packedGroup 6 0xc145fa83c317ed0c161e583c517f90b6e24d841b02da018c1348b99169a0b6605382ab1d55075e5f881d705b2150418282dd05b519ce2ec85db0baa153c2b08a0685b70b6c60a454197e2075c60a82d9143a2fe41e98063177e09945d484f70ce6099c5f3816d0a8119ce0eb8bbf012e09745e9454184ca2ea450e8bf904ba3a3c0fd8bd285b3075c16c8099180d13d628684f389ee27f216cc1d718020b64182ce4717cd0b665f881d7182a0b641328f13177d0b665f881d7182a0f3c031816d0092023430f86f70ca22ea416c8bbf0a460b740c8822e85b3075c5d48bf1182a0f3c031816d009211d412e8bd303f60b642a68c1085b3023431086eb0c922bb42e685d51c820c3411a8233031607340ec84f509e63baa0ebcbf105b220940eb83050a8202642fbc26b17bd15064128bf105b2075c1828beb07aa05bc0318049011a187431086250dea1bac35b86950d0e1b74339826b178e3c3c5ef854f0bee1502339c25f03ad17de02485f70a7a19ca2fbc0490bed19ce1f183df09160e8c1b1831b073d0c160b7806305ba097c762825f07aa012404683050c3a188437a86eb0d2a1a1c339830f179919ce2ea8a05143a0f5402485d90bb61584503853d0a9e2f242fbcebf06ce0c6c2458f07073d0c161878bd884e300a402b41d7904a0b645f881d71e3e2fc416c882503ae2fac1d08329063628741ea816f00c60124046861d0c421bd437586090d0e09c41308eed0bee13dc5cd8b9f0056083402b427197e22fac0248f0f1d022e720ebc583143a1624286822707aa05bc03180490baa0bfc16e827103ae023404c8ea118123bbc4ff41d78b061624286816f0baa188c36d86731de20c144ff8a050a7a281c141886503ae1b9a778c6230db619cc7788bac9e3f025c04c8bdf04c22f32776cbdb17423bb45e44beb9c8e2faa412c2d9073a0e841d1831b104a099478f482585b20e8400f85d51e42097411988251d8b025c04c8bcc904b2fc42c182d9143a162428683a106520e741ea816f00c60124046861d0dea18245f985dd0bb2176c2ea83c10ac201fc412812b140a27fc29e8a0697e701245d68bd917e607ec7624f2185b20e8418d839d07463c7e7868f2117750b6e50e85d90bb6156c16d482d89da2f02412c82d105214f44124ef185460c12156c4ef1805065604686210dd619240e681dd032a0ab42be4471861e2f2a16dc5d5140a16242c18a070a7a140c4ff42d997e211cc23883d502de018c0248bfd0132023431186db0ce60b645dc82db17ba09ac1308ba317963bb60fd8e5e85b711cc5fe8c050bb2176c2ea82dd1dda097c77842d987aa018c0b78bfd0132012404686250d6e1b746028aeb0b9a17642ed85d504ce099412e8bdd174615845e5854f140e150c16d82d909ea13cc2be4ef18ac22f2c2a78a069ddb0b740b7830508e639561518ba297e33c7c72a8a1d07422fe41948bf10056301c031804901320f14131826d04de2f4c5d48be703f605b47784e559e3e300423a8aed1caa018c02485cd180e02641e1826304da09bc1348bd317522f9c5df81fb032205b40e6808d09d2187c31085470dee1bac2a486510c9239041178e43047214947764e85878601247424ebf80920d922fbc04907a217dc75f4f25812e023c58e4ebf80923afa77bc09707a213c477b4f1f84de11cc78f8f0f17ba2f7c1ce83a107460c6c7904f1f84da098c238847302de395403180491e3e3c9450e839d07420e8c18d83291e4e13a42a385491e522e945e68bf717de07ec04b83d100563bc2794c16f00c6012404c83c7011a187437a869507bd3c9e0b780631e4e2e945e68bf703f6025c1e88e8e9e4f05bc031804901320f1c7908ba1179206440fd81cc9e4b01242e68aeb17fa2f2c5d18099078e06440fd808d039a187430f862109d21bd437b86eb0a8e197c32886490a9209f411781d9047213047764f2386262e1278fc47304d23c7c75a4e559caa09bc7928be69cab3c8c0318f27073a0e841d1831b04de2f7c72a8f0e9e4f3c8c239826f17b93c9616e8269177d3c8e16e8f2304d23c32791c2dd1e3f11cc78f839d07420e8c18d8f2104d22eea790c0631cab026472a4f1f84d22ee278ecc1508422d7278dc3c91d413c665a88b551df63c0a78bc5d505ba27d278ac62701193c4e16e8efd8baa3bf2788cb5b08e62d52787cbdb17ce28742398bdc9e1b3ad42398bbe9e1717544fa82dd169a2efc21084909e130e8c1ce405581ea0152783c3a307b93c1607a80e89d5b3b247568b749e07148c1cb4f0187a60f146044eff89463b5a77ec52314093bee16e800f002204d41c7822e9df30c445be4ef784223a3e0248e8e8bff17fc5fd83cb18093bd630e808c9cf30f341e88e789cf739ec6004ef386262dea778c08d0c3a1bd430480569ddf13dc5d24eed855a3bae154857c839b07340ed461980ea18643264ee98d2a0f72773c5d5136e0c044fa4e619cc20162772c49d09293b8e0128027163204fc5984ee18bb2176c2b24e7786222d1a725c0491c761adc32681d9001a000c7254e3b809218443188e7687ab0f5471d4e6d9cda077276fc20317d13b761e6808c9db72f1c1558b4e9ca7004c0468e530be93b6676c8b74849706641254ed985ba2f12346c6750d193a6674c808c9be302346f883dc9daf02341f18df19be2187276acbaf05ba) (ReplayFast.packedGroup 6 0xd84131850d07ca2e740c98bea87cb0f140968063009205b404686230db61ad412e8f0a84cf13c460b422f86c20d8c1b3831b06460e8474e8c0483af14340c9c4f7153904b60c98f1f025a09ac117412d83ae04b41f2822f0bee018c5d28bcd17ee2d5c0fd8a1d02d62ff41e78e5f04ce2eea2fbc261045d0f960c98beb04de08be0c98bdf03af064c117826d17d60f2413581d687331144216422f832608bc5f583c91c8e075e09681d70936106c0c9806300920d065ed842516a22f94053816b02060c160468e6f01d108be0c98263025a09bc5ed822f143a0f0c5ee422f825a075c24d819300c601245ce8bdb178e07ec2128b5117ca05ac0818e60825b064c11785f7045e064c0eb806300920c145f583d307ca1a1c3758621011a04b42c183610b1214345d284f71d250c16117819304de2f7a117c34103ae125c24e819300c601241e2822f04da2fac1358bc70a9e0f8c34d86750c4e02340968672845f0f141a081d7092e127424d841b0326018c024864f17d608bc096808d060a0e62117c58306c21624286822e8c9f0f14024826f04d22ecc5ce8bc7032207ec306836306360c8c760460d8d061a2c37a86b70d2a19341f181db0a9213a42a344f588a212e21a0c25f03260d041308bde87cb0f4c1b0849b083601241f2831b06460e8474e836687cb0f4c37343418326098c5f5834109ee09845ce43418092075c24d841b092e12740c9836104c62fac1f2839907a6160c2c4850d00c60d04749447584ba2e621ccc3d306c2187431086f50dd61a5434383dd06c60d9c1d1831b07323a721f2c19304c62fac1e981d7092e127424d841b00c6012419183630d061a1c37a86eb0d2a18841ee838b1be60d06096808c860b188437586870c3a1bd434a804906463a141b184f708362e6c24a854f0a8108be74984f70ce62e6a0c9c193012e02645e6827105ba08bc12f8ea105fe160c2ea8bfd16ae2e9415b82ab04c625fc2918c08845f075c0c98095011e02645928097179a09c416e805106c2125c12f822f073a2e1c1d984ad06fd08be1318bfd1812148c117427184ba2eea117c3610b12160c2ea84f51749064e0c982dd04e20e2450e8305104a08bc5fb8321879209b471c422f83ae0e841948a1d17da2ba424b849d06360e741d183890912018c2e68ba108ea14ec1318bc91d4207ec0c8802b0092015c304860b0c1a1bd437b86eb0c8e193c340869903b608bc116834107ca130411c850f064111d61c48474904b0c14138819307a60f14604826d07420ca41318049174a2f345f781fb0056015c30486f50c8e2092182c27103ae0e8424b839d07460c6c24d841b00c605b4024808d0c3a1bd434a86210dd61a1c182849d07ba3a82138c19305ba09c44168aeb04da30141e48bfc95d72d5417f85830baa2e8c15b8a0785562612416c271079e0f0c1c6882d04da3022416c2ff0b06281a138c19302da075c0318049011a1884375862d04e220b47898bf516aa126c053841b084a03a40818bfe905b09c4031816d0092023431086eb0c5a075c24d841b15c209b40ca882d05b22d52570c49b083601245fd8b5d084a029c0748103181920b60eb8497093a126c20d819300c605b4024808d0c421bac316861f0dee194430e86f50d2a0b740ca8191045e0e2c16c8b5d04c60c942a385491bfa2d5a192c04909d207340fd820317a90b660b6806305b109c60c9806302da012404686210dd61a1c30f86f705ba075c24485cd04e23c4c575849b08360d8c328863500c6003c0088325025e08b417e8de6861b00fc0444271861a09c41368c04861b0c340c9806302da012404686210dd619241388ba3179607ec412c2a31c85150624e83e2861b09c41318c0484e3064c031816d0092023431086eb0d0e187c37b86510c6a075c77d86e6832705b40eb806303260e24138830d04d23c0423acf1b1c710c361c48eb5078a2eea138c49b08360e84194831b143a0124138826504d20974046861d0c421bd437586090d0e2fcc1828aed17410c16024836284e3125c24e83a106360e741d183891d6a1b9c34186f50d2a0f745dd4193860a064c1e483cf17f9064e182816d03ae018c024808d0c421bac343862d032609945dc8271176e2d3424d80a7083610940748103177909c61328bbb105a3a120c9c30500c605b4024808d0c421bac31681d713fa09742a08195032620945aa419383ae05b40318049011a1884375862d032a11d40c9419580922e845a5849b014e106c21280e902062e9a0c9c049011a188437586490c5a187437a865f05fe160c2e685d50936106c5768425056e2e7c0fd8271046608d413e830d0dd214f40e681dd03260aac570819484e3188437586490c3a1bd43048049031606640ec82ab04e22d225cfc0491db62f445a7810301d92bb631086eb0c92187437a865f009217545e481fb15da08d4119818b03b20aac5a94aed84fa153c5fb454180c605b4024808d0c421bac32483610a822e8c74e8bcb03f607741558b548a83018c024808d0c421bac34383230a8127f6031816d173220945a6430583ae0c1417f8583178a301413289fd071a281e15b86e893fb2f141328bad02da018c5ae88258936029c155841b1d551b9e024854186c6106c24d430584da126c0b6826305b60c14212826917322ef45d78b4d020607ec1558e4a860b))) (q (q (ReplayFast.packedGroup 6 0x2d3407a82ab01ce18bc36d8623011a02540478b7b1cb62c6a117c1750baa050405480a100922f1460a8a9f00ca0f5431786db0c4608bc04641d784ba2ba20cac1950936125c1b085830b160e620cac58304c616241b0850d000201240ba819507120e8400e831b1c6e2dd46f283d306ca1c4c34386eb0c42075c04641958b06098c2c483610a1a0004764858b0bfe065457382b7086209742488065091e148c74e8c0115c22d52247c5d5028202840ba8b5d1e3a2eb41558eab045f0254047864e832b098c1b085ff000205d476480490b06175404c819502820adc05080a904ba12442478065011a188437586870c5a08bc54f84211ccd065604c83610bfe00045ba8b5f16d613dc0ca4ae980023ab2573c00116d92b862108a828923160c2c483610a1a189c2484a9f80922d745a08683175927ce5aa8b3b00ca009c07a8ae68d6b05c45ae8b550d1f148c5a6468385563ac2327cb8d1cb62caa247c3610b0616242868c1517522d6c27b848e8c4f2f1427b8b9889232e645a6848f855627421a0c4211e0909c62788b7283af000404a808f01322e1c5928e5b16d905d60b8817516b5065602480670bfa3a12000c001012e02645e682610002026404b8bcd17be189c138400d97960f345e9400586262e32000ce4700022f7c3138005001a09941878bb2825b08cc11a8e40801b00041a04005800206545e64001832a17642ed8001078a0f241e18e39064209bc2b283c9078a0f0c71c812d0b0617541348eb5000a28745ee8ba3056e2d5416e82ab12f500161e183c5079238e42a385890b061422000ce47032a17642ed80010ac204b40eb8ae10002123c1328063009204b400281950bb2176c2b081d7092205b4046861f0dee194431a861d0dea1824094800c891f0e5400081d7032a17642ed8561025a27cc00081d7032a17642ed8561025a2b8400080630092023430e86f50c12075c5d681fb00ae000c247449197d62f6c5d9854f143a2a7a006cbc51db20032247c0630092023431086eb0c9204b40fd81d9053e3b9a0ebc1950bb2176c0008561000a04b40318049178e2f245ec8aeb02da28741328bcb011a2e6c31086eb0c5a123c5e9864f03ad123e24d841b084a2e7a0ebc16d00c6012404686250d6e1b7431186db0d6a187c37b868f000204b4248841b091e150c1ec81d70721193e551853d154d0006137826d00020e560b6819382d62d42000c005032606540968063009200045ed8b9d143a09a40fd8bdd176602340c8861f064a1bdc2a386350d1e15247208235047608dc5908b93007e021404083a302860e5411481328003064c0318049011a187430f86f50dee182431a865100020b745ca4193832a018c2ec85db178e05b4134826d175e2e6c0c8832500b315942a340059c8e06542ec85db000a1584096805904ca2bac0c9816d13e5064e002805904ca04b40ca8aeb00c60124046861d0c3e1bd437b86950d1e064c5f58bb30a9e1a0c1ef8f0917b9064e002805904ca018c024808d0c3e1bdc32886350c3a1bd4304812d032a17642ed856115d62ba416e800c80b306542ec85db000a1584096806300920164046816d17d62b845e340598bb2176c2b086210dd61a1c117841b093601645708f1c80b30d842c185890a1a2e6c0c98bd8800b09bc0ca826d000a05b4340849b092e106c24e864e800b018c0248001011a187430f86210dea1bdc37586090c6a1944343864915da2e5416e8b9d03f6390c02b8059000a0d8c0728b50972b06542ec85db0aca0032576c06300920654046861f0dee18d4113812d1daa04d40538b4e80032bb413480630092023431086eb0c92187c37b86350c3a1bd4304812d17322ecc0fd80570002000c09a830103b12bb60ca8269175d2a7e5ee8523153d27ce5708bea801b04b403180490baa04d44f98001001a015c13b822c95d7175476a89f495d32f14570c54f154d27f65e98421169d065612f8194905b126c1cc84968dcf0d0c1c0468386463c0a340c16d02de2f9a313c12d1e2d0656130819487cb39b40464195832a0d065ef812d0497160c15b8ee683af16242c1831b0a0a0dca0cac24b032a2e741f2812d00c6012424d826308362fac1a085890b060d840eb45f78d0a11d637b868e832b0654125c3c507920f0c1318e38832b05b41f2812d00c6012424d841b04c6023430f86210dee1bac31a86510d1e1a1c316822f04962b840ca8a1d05b23c6412e89fc8497126c20d826300c605b4024808d0c421bac343822f0c3e1bdc34786510c6a187437a86950c12125c24e8ba117f60f741d1824b073a2fd2125c12d00c6092c781882c845f012411743e5825a018c02483e50bee11d45f38b9d17b605bc50e8bdd04c62fac046861d0c3e1bd437b86090d1e1a0c37345f7878e0f0c73d447587ca04b42ea8ae90bee27d416e84748bef018c0b68049011a187c37b86350c3a1bd4304816d025a018c02486270d020b7409a80010bed1a0631186db0d6a187c37b868f02da04b40318681091e127c12e8eb5177a0e441ba83a517692ba62ea89f505ba20b612e8bb6904b0124046861d0dea182402b800303991b9e781868b84ba2eca341c049000a3b7c02b468184ba2efa339c0410105189e30e86f50c12012400285f783fe015a125c16d00c601240028efb00ae2edc0fa824b17290f9609685890b06) (ReplayFast.packedGroup 6 0x260ca8003178e00045a88b650baa05040548b3701ea0f5474f86090dea18ac30e80670142012404680e9079a106c24d8be6800706540018a1d0012099413685f5143a00042ea822f0baa0034000804916c62d0c7328b75012e0f4c04686210dd61a1c1d0831b06c6106c210849b16e100260018a1d0bea06540018a1d071200042ea80091cfa2da45d08097028207ec054846e8013065400185d5001200360a0801d074100260068389000201245ba8b6316be37941e9809703f620942f9800903b5003650e8001009209a41d0801d065238dc5b38b6316d22d7c5b0802b012e07ec02b86090dea191c1388e8680070004764800d0006099435a800d0006099457485d5028202a40ca83d500b2012402a8b5516762ee401380f500ca01e4046832117f901e602486ee80ab0034001826515d217540a080a9032a0f54024806700aa01d4046405580023b2413281d70092187437a860900f2148c02a8b3280f3187437a8609009201545a0400380b200340ca85dd0bb2176c2ea80fb1ca20504054800302e2059c0ba8b4f16ba2d4c5aa8b470936125c72d8425030215845ab83bd16222d642a783a7021a1dda001c195001a016407d85d5028202a41ea80030c9e39f2001c00d032a03ec2c182b7025a000c03ac3cf1cad000e314823500ce17540a080a9014239440a183d50092023430e86210dea1bac30986090c5a2a7c0c580031dc62d2c598807501ea2c64029824f040d000e0338049011a188437586490c3a1bd432f8613046a000476481fb04fa14f477381cd03ba0e2c001818d055601e45a4824f1621062e0248b4f166a1a0c5cd412d8baa050405480a107320a0207dc00116ea2ba45b18b6b16be019c1e780fb020705c45a140fb83f6025c0008ec90092175404686210dd619245a182ab07ca076429e818b02590166006819500023b2402c826515d20f5435a8ae90baa050405483610bfe012408180fb13e62ee207dc5d5028202841b080011d9201242c1858b00ce075c04686210dd618b424d8497083610b425680fb01d1040e57485d5028202a405083610bfe000476480490206019c04686210dd618b40eb82030a463c747828b40840701245998341177d075e3478b5c820701245dc8b551676300403280f508420c12045cbcb175e148c5ec405986c217d42c183610b1620b4006819500b20f542ea8141014202a41b085ff0092075c04686210dd618b4248800d032a01640eb85d5028202841ea83610bfe040c04541d78b16160c1b084310b1214340338c0516aa300474e84210e21040e0fd83610b0616242868049091e13dc749830107c9022e5e58edb169e27f40338eaa80b30d842c185890a1a00042ec85db16ea2d8c5af84f70ac22db42a78ad4801b09b40eb81950baa040c7288141028602a4134800d011605c40b381750bea2d3c5968b4d168e126c21280271cb62d64588810d0476185a006c19503ae040c1ea85d5028202a413480a10092003424d841b00b22e645a58b311746019407a80e90c5e1b6c3118211011901660ca85d90bb60164006849b083606540eb810307aa17540a080a904d2028402484e9040607ec1568e8700ca064432683250d6e18c41088b55055603ba108c583056e0004764838d1dcd080e0ca8edb169e2cd45ea80f50406392a006c19503ae040c1ea85d5028202a41348049001a2e6c5cc8ee316962cc45d4806501ea2e3c0468bab0c3a0844727400d832a075c08183d50baa050405482690142007400681fb055a14941548b550c1a2cea292cee10a8d11be5a9860d16710aa60c88065009213a41928e87079a19345ad8b3f0d6e0aac07a8e3a801b06545e58bc91db62d3c00680671d560aa420d8372855b2ccc3068b4c85532ebc00681910649040e0008b6316d62da45af809703f60aa424d842516862dbc0b882ab0206392a154c00104d22d840c88ec90a4a019c5b181fb012e2b8c02485cd0baa05d45b88e79039a023419286210a8e1bac2a486491c82390c11c82290b560aa44fa846f0af9075e1368361055a17d40ca83d50baa0504054826903ae2f2c327cba316aa2cec0fd860d855603d472545f58b06162c0b8816702ea2d1c24d8497095a10b21eac095012e39fc79241d786460f2c03385d5028202a40508049011a187430f86210dea1bdc37586090bea18b432481d707aa12465a58b311d523c121eac5d5028202a405080490322004c0138b35165a07ec1558e4283af17540a080a9175e2ccc5a681d717310ab60008b6b04da0c8c1e5819500022d8c04b8b5f03f609a45b08191055a125c24e849b0836000402483630c1a2db2156c00116be019c0ba8b711dee2dca02ac02700a9075e07a8e9e832b000476485d504c606545b28beb028200740eb85231d81075e345819584be00042ea819503ae2874117c3a116d200740a041d7832a098c0008ec90092160c2ea81d702820adc05080a904ba08bc24d841b05020f542918ba316aa2cec0c882ab01ea03ac31786db0c960ab40ef43d597722d340b88398850301245ae8bc5175a05c41558a9f0c5e1b6c3258e430406305a117c25d0baa050405480a100023b240248175045e0e6475a8ba316aa2cec0c882ab01ea261407382290c5e231c36d82810c96276c29e81de873317540a080a901420004764804900ce0f3c2918b991666)) (q (ReplayFast.packedGroup 6 0xc2c182b7000a098c09480b9006217642ed855b0bb60a1c12c813f006a017c0788022806317642ed855b0baa3b1c01840139dce075c1c58013131d008e045802317463aec5dc8055180a2e5c601819100ca3adc27780788047022c03381d700ea05c40468523168204b40518022811b05c45cc8b7b178a2eec5c88bc10556027427781f707c900c62ee828704a2058472840238116019c0eb8075011a1884375862d01ce004e1558b990a462eb2004c0030b060adc0118589033a3b9c0458129017217742ed8067071a0e3c1c580091cee05c4152898f077a0edc09f8035023a0644721864d0d6e17ec08683430042028400980fd165e00c45bb411d86222de2086c6250c62023407380a3165e027459e40a58716263a045c04b009a2d2a002c129017200045818263161a148c12e8afa80070014001826504da3ab2002c00304ca022c5ee8bb304be00141368beb0a46029207ac8ad059623da002c08b0006001412f8bc704ca2ecc5ee85830bb60acc1368beb0a4603d45c98255046e081441b40f597d617645e3800115fe16042c1803900be39c408e8bdf0b8e153c6e48ad8811703d400182650b060acc136808a814b2fac1328bb3178e000457f85d90bb6085c2ae8be9172609542a68237120d001600280f51181001607a80a5000603d4099810d05ba3bf40028bd882eb065c0e7410d84ca0432045c30f011504ce1368002825b39145c6410386de10b207ac25f000501661918e8c80470c445c2400986222dea001c003004638ca001c02300062f740968b9d178e0134031805903f2064c24b849d17be027c1e1800115fe062c30e86f50d2a00240818e4107c2060411a83a701e901665e38b9d17ce11cc5f38681009a018c5ef80590c3e188437b86eb0c6a18b45a880a7054e04c4073814301e2060a096c0030046230207ace95164100262a88be88007018c011816d0012000c07a8ba3179630145fe804d0792027c2a7808d0c3a188437a86eb0d2a18b408180f116aa395476641038a82061a07ac02301ea0c3c11385db0bba160c2e68b9b15ca0ac412582a30dd20c2c1c585d70e021b9432d898f077a01a412285d5130a040c46340f58046002418780f482073b9c095880700fe263a045c08b0dd1000e01180a500460c3c2ec85dd000604cc5e940f58baa022c76a8a04801309a400440a59e462f2a004c023001211c202cc09f078e0232004c02300120c3c5cd40098046040c07a8009092e12b40528059025a05d20c5c3c31d4d05d601a85dd0b12160c2ec85db010a0edc1bb8565025f14242a3412d83220b7402680630b02160c2ec85d5046a08b432982b10b8e1bac15186491c860b4c4c14059975e2eec04f8058814b126c20d8497093a17742ed85d504ae0ef405282dd025a2f34592823b11a623341c588c8825b0f0c0968b1d013e0b64588412d878601340b6806301260e9c6f840a5975e2c6c5dd809100b30f0c16d4009809a05b402c800905ba06440018c070786018c5e9809f011a187c37b86350ca208b411a8e951cc6050c59f80a5025d01662ee85db0baa095c1de805905ba05d40968bcd180e08ec23988cc82eb000c593412d8baa0e9c46489df047611cc5e9405996362efc5dd847300b103d601181030bba176407a812d0267125c27a849a825b01340b68063021a0b740c8812d0c3e1bdc31a8651045a08d474a8143026604bc0538f10825b04b45e68b87180e026c76e412d8786023404f809d16f903d62c182b701e904367798bae820705b4031800115f22c1457d8afd009a027c1e182dd0322023430f86f70c6a19441168235047608dc5778af7007e040c7318af1010202940a1812e820700041898af481f7119c25c40f58bba176c2ea83bd02ba040c16e80f5021a0aac5d28b7901f62c62086c5d5168e2d5c07d8b1082072eec5bd8b9916362d341d3814705561fea07dc147074e202207ac5d512fe25ec1c5897880f307dc0e6402384ba008a02cc3a71429008e011839502062d92011ce650b060adc1318ead00b201e40118bdd173a2fac5a88523054e029c0c8804d06c226cc787849b083603bc31786db0c96077c2778be88047160c15b85d505ba008c5d18a0716a9008e2c182b7004601ae15180fa80470b742ea870d12f625fc1c6847303ae148c1c780a7175a30540c8849b08360b64077862f0c5a1b6c37585f90caa18dc009822d025e008c035823502860204595407980b2098c2c182b70b12143403c8bdd173a2f6c5f58b5109ee148c75140798b06098c2c4850d00b23ab415b85d505ba01e45d18b55180a3a74155897c80f301641318ead0b060adc16e80790b06162428680f501f70a945a540f58baa0aac5a98b5d03ae13ca03cc5830b1214342ea897f12fa148c5d6826717f501661318ead0b060adc5d98bb917322d345e282ab079e01641b080790936106c16c849b084a125c0008afb0bba17642ed8bbb0972024c58d80f506ee0eda07ac035010a020c13f81811cd101e678689b680b316242c18bb70a1a189c4e8405597fa02745c24009977e000e239824a8003391c00085d500062d940a0801d1d8200040018ec900122e74006c2651766148c1368bea8013019c000800316a22d942ea814101522cdc07a8e51028606541ea8b0f178e3a7c30586f70c2a00240b28b8317be396c59083a700ed) (ReplayFast.packedGroup 6 0x15f2374c4bd0b2615f2372ccad054e347226ac3d909a91b8e34084a88c7311942f8445388a618e236ec2d908011b6e02e81228daf0e2c6e546d188c20652367c05d08b20dbc1c146cd8196057a363c05d024919ae2da8102889311f422486208a870f3c2a1827d0cd51b1625f84108d7f110c35ec3eb08051ade1f484390805009601280528d6b122420c46b18dc60842354c211053a104a353c2ab08ed17ee2fd847685bf174c17782de8c07084430185568d4b334c675814718b91a6e30284028c17182c10346958c761002349c5910b821bb4361822f0ae610420a4c14918990b7e114822d1d4a0b7a2fbc6ab0d7212a21cbc0650cd50d9e1e5832306ce17dc1cb44ad895a12621e6cce7028e33421c6c067079a0e320fac1f5031a06a2348c0cd020d1a3e1d283ab18b119ee00e867b1ba6036a345c03900bd1716240844907e21712343c4bf07251a0e29183688d030b74125430580960c1233ec047004119ee26486758b6e163a338c3d309da0d92336c227014919a6243807f02c1076623481d88ccf0a9464c4665897a104232fc3e9086a100a14cc2990d81197623e811c8cb716cc32ac5e90171194e05481388ca30d3c099464f823a19362c681928c970474324c5870be1191e1cc86d48c8b17a42f346418a5a159231fc2110c06156231dc2d9049518e62d885f08c6f17ac2f846358cc21b0c2098579080118c60e28106886316e4218462f87e204b2316c353026518ae0df81068c5317b42f346278bda12e2312c05d024d188e10882ab08f118861f881948c3f116c08e413f86b204fa30ec5b9056518660e280908c2f19fc336461580ba0e1a309c6b9094d18361a98e168c1719fc201460985ca093a2ffc4c7098a00822fdc29b045917e60df80908beb116c25845f39d4a18e2145c22d05163a9417145d79c7e17022e6c28b05c5172e34f86d48b8f12fc23c45c581ae06522e1c3eb083516061ce83a1065237e22b0c04b0842123c70780ee8abb12040b04541806a020a295c537077d14a615280e6896f119c259c4b70bc612ca293c58f1c12008426281d28a4b02a40a8813886630ccc198858e8a1b120c2f344f39c560742277c44b07e238c2008c04d00220d9203bc3ab00ed139e193837289cb0d0412744e39c160e4a101c2a7040639340fd44e180a639240fd44df8bd237d226bc1171d85135612582dd094d134e15b824a89233a241b240499d5e0122217c0cd085d123e1e68e8288f7175470940578b3237da024c04900ad014e024805288f3173c29544778b9e14a2238c5cf0a4d11be2e884768727164c26b413180c604c209ac06302690d96027836486d3019c1c94363809e0d8a1b3c04f06d1076e0278366809b01340ed40ef809603ba074c04b01d103ae02580ea81db012c07640e78096039a1c8c067072101de0308076884b0f641d642978b2e0a5a202c595080910262ca8408880f165420344038b2a100a1cbc067072d0b7e2e982de8837174423d44198ba211e2171c5d305c50b862e982e088031654200441785ee1f8a20ac2f51b8d104e2c984d28823164c26a40238b32008a1f2c6f10d510f8637886ce87ab1bc435343998de21b12117c6fd045d0e5637e863a871f1bac333438d8dea3bd21a0c67d0cf50c9633e8670864319f4332430b8cfa1972172c67d0c810b7635f86bc85b71afc35842d98d7e1a9215bc6bf0d250ab635f863e85571b9436b42a98dca1a4214ec6e50d8d0a6e38386d085331c1c36642818cea1a6a13ec6b70db909c635b864484cf1b6c334424f8e0a175a125c7030bad08be37d85d6845b1be42eb42118e02175a103c6ff0bad080e0268e4283f7029c0258e5c83ef174476541df8b5e1bca0eec4851c3d07662cc85ca83af16646ff41cd8b3613820cac59d0825064e2cd84de8323166c273418b8b36138a09fc59b09c904ce2ce8418825b167420a411d8b3a1042086c59d082d041e2cf829c817316642e240a58baa0b92048c59f053100060008b08811b0004583408b80022c0203cc00115f901d60008af280d7000457f405580022c2a018c5ef0bcd00b6372865a8047115c2d885c2802714dc1db400d82d60a9c725400580723842001c005000611c45ee4003800604a42c182b30172004c00680030062396c0098b211ca2054459b802d16a2012c0028bc70286019c2c182b30bb2176c5ce82a703f2008c5d9826917d615745f4854d13b5008e0488e4304761862009c003000a00c472d81290b060acc05c805500260a940114055861e2d3a018c005118200141878ef8802717742ed83bc800b097c0024009803a0d7a002c003000216042c182b7000a396c728815104ba00240098b5115fe2e745908b371766086475e829b1726041c1538054802717540a0825d014239440a88e5b025202e4131806b0bba176c1de803100262d5407b8b3a80ab0a5445140098006001472d8583056e17742ed800916a22f745ce8b21054e2f7c1de83a717d2080442740098baa050405080151cb604a405c800900be03c403582630063022c2ee85db077a004c5dc8c0516aa2ff4591806502e2039c1e480931ce9008e0528ee680133b9c00085dd0bb62be45818af305560e2c1de898e800b000c0028bdd04ba04a42c182b701722ecc291826317d5001612e80030b060adc0028023043207c4004402384ba)))) (q (q (ReplayFast.packedGroup 6 0x2114165888896f70b2c4b84b798e0614ec2ad4b7785b21022490c2cb12412dd631d840896e70cf44044b71850a2db6169884a80770df401d838496830ae44ce4889858e2222424c849057a2492595c13b05d12c9e1188b4105d12c6e2e784bf1623382c20847038b9e12fc3814a039406209c0958aa0960b05f40bc87a695eb030c010495585aa1f022e5c6f90b962da2497c4bb032524a62d389ac8e030b243da442985aa1e7a145c2f3162108c61138389051608c4380842914c6250c3f98597164e0bb458d4429925210a41658269143a089c1c487f30b2a173c57a895488530b2c214892f15b910a65518a1d071210a455b46138d56184a497c4870bd61192494c7f30b2a089c1c48b2b12e11c06118892f12520b2c3f98597044e0e243808a6114a62db44f54929844e0e243f9892890830b4c420492f846224bc16587f316092dbe16388a0960b0e241138b050b2a24bc1798b070e022b325b6c2ed160d24be5828595044e0e244978b0716471fcc4b34b098dfa25b2582c97105961c0456e4af78582271a57ac2ab15e9281616487c692ab1b644aa86f908f212ec25f8b51158525562cb8b231595254e1a88824925b0b044e2492b8582274a48cc5990bd6179a214c07f090e10a2410c60105e608b2214c3eb0ba2165c1798207045a19fc30085c31b9604a4544815f0162100c21984288fd70fdc01046d98b2e2c8c566466f844e1b644b8895b12860e24337847909822db236cc227071225c44a1895b0cde11e425f89668cdf0fac03f848707121b5436c867f05b6170c094815f0162101c19d88248b9b0b0448a45698582246227dc3a106522092171c193066e0e82145c23105160bcc3f5428b8462089c1c482e3051613ec3f98597160e173c4108569025627ea27dc597044e0e243f98b0715310a2e11882e3154620a41138389140a04ac2e6866f05b6170c14541f383e613ea380c5e904d2156a2b5c2d90d9115a649585690ad611e4380841a925708b4311860115ed0b8e11882e30fe70e8419b832903250b8e113838905c62c223f7c5b705610b8e2ca8b05045a18043f98b0705c624ac4a9812b0fdd1fce49689550fe604ac2e149e985e627a25b6cb6512d92d7e1798b5e96d70b2c5344b698a2a1bf25b3c5b50a052d961a884d296c70cec0c946079b96181c32f4b618582246a5afc2f70fe92cd659a897090432c1c4104b5d8866109a5adc70d07412d662bc86228c1318240a74b5785b2101a5aac4bd0a1e1aa25a9c1bb03212d462d78502969f0b1c15c8860969b0fe42c74b4b87d6170c3038400908b2114169896088630fe42184b49857226525a3c2b913312d0e0be86e296830e8400e813a8c8b16643224b3f8bc6159225ac5ed09692cae4978b2a967b0a2437544e585e6139418c4b1b8b2e2c8c4f3492992520bac58d492f85d624ba59dc53d14b92ce62e085a5129d119623284b0966f0ae44eb4b3585962b72599c2cb159927a617b87f68517165c14589e8966316442ca894086bb0d741e046238b9e188a597c4331c492cb60be814a9617182458542e3849e084419282ab05c52cae5838966964f2c1c52a4b258ada08ba323c64708212c8e1798b0696431bb42e04b1d84d2157a3f6c2f305ee1fb258dc93b127a2c662c98b0696230bdc3f9492185822482587c923058225ca586c43b0ef92c2e0be814c961324ec3f68929127a2c142c984bf05e2188a583c5cf097e188a145c5d305150b8e23c857b097e0b8c4954b058ba6173c4964b03888210d44a647eb85ee0bac3f54b018582249a57fc5cf12e100360ff800c8ac305cc2b0416f85e238ba09ac16f02691c1e16a870683eb00a40fa4077812601da57ec5ed0ac92bee2978564891f013c247461f88fa187a576c21715d92096243882495f3143c33240578bd6015a229c5eb08a52bde2bc841a95eb0bcc1084247834a091a579c2791bbe0912578c0b50d6d2bbe225811c8c97117c32541ef832e07ba576c0391d9d2bae02180de82930cf43434145828a052466647778eee308c07b8c1c95d311f40ca4ae78b52169456b410f821e306a572c665082212fc5114ae38b6e130c2814ae194b60cf451346f18de215523ecc7d90fbe0cf43ed4a9f8b1e37ec15dc4cb004102563b4875905761f1a029c111012a014a466c4810bda2332503cc1d020231ba4fec439087a10fc52649f385e60a242be404d89ee01324efc48702c126ce241810c9307054c041468187d610020a5c681095505160a58145189125f6242862092f7064c4bcc58d0219241e1148dcc919b14c42f340078d123a2c7068e91000e03a2460c4c30399213e2c68585085920b62cf8dea8a1712f420945078a16161428348258a6e01fc1e040e38a5a064a070c0e301c2394a404c3e908011f8e0828c1e8eef0444085810118d51d9626185088093012434c47138032007c6e9812c826b11cc09a471182a60202294c171014603dc294470d87ee158e19b858e8abf157c2f085628e0f0b4416488488e0b0b543b2470384220aac238470185561aba37fc6ed0d86104a350c07305fa1a8237ec5a30b811bee25f841287ff15e41ff839289a7130c0c9442589a6109237cc53d098211c237bc53700fe095a37ac34706ae0082350c14f0d42101a004c0150011010602080888de30e6437046ef80ba0892375c5ab0982) (q (ReplayFast.packedGroup 6 0x9941348c02980b09bc1358c03804230061b68506915b0bd4418403197ba032c16e803101ae2fe44564847962e211a3a8c2d50ea122b64bb88ad16d71d344b148ad95fe258c4bb859116721bb411788ad126a0f645b548ad85ea22da423cbdd05ba035c065896312ee211c3a6c44708761d32423c2dd00622f7406b8bf907ce2bfc4bb8591115a1bb4065858d1672062c4238bff1da22ff45d085210586248a5eec48502662fbc08683f507e616340188bf905ba2f74094818b1bda25dc57f83e70866164445686ed16722fec2908bfd17ff06bc0e08dd297fb0b543904bfb85aa3742423cbfb108e2da43a94bbf929607dc4ab4847908e07045df884697f7148428c8968806300c45fcc4850a5a064c2c684c7098a043406180d5004122b6355822f05ea22d44538ddb11592fde0108bf5826e11ea5f8c2cb05720b243b34bdd830e056a5d1c5d10b9e2a82577c48b1bd125ee2998192889b0ae4163885e85c708b43008dda85bb2f741a982cb090a175417182dd142a2aa42268be914da2a9c1ec863d0f4a10f455185cf0b2e23e417c8ba28c7b121431e42dd8b2e121416e8433023a04cc1f880cb01aa25ec57782f911e210f43a34aef886604742c683e70ba208b43008aef17ea376c6e981291c2a062a577c48b087a37a43bd497b951210f43e042dd890a2bbc16e82f91216244448788df089a0f641c5861311e10b7657785d10b2e12142ea824b05ba2fc42e8859704220aac2428bf317ea0e2c4bd85e117ee113454686f90cc62a0a5fbcadf151e0f6470d814b02fe1f1a4bdc4850b36179c2f7897b089a052c1ec8a8c97eb28cc2268a1097e717441168601090a122c6e581f70dc60e2c094817702b605fc065877a97e32b7456d8a2d089a0f64544848b094d2bbe2e88597090a17545f482f314662b74116838b0c02372c54783ef87e22bba171c2e307dd25ee24285ef089a25ec065817f0f35184e24586131b952fbe24280cb08c204ca5f6c5b703d2130c2824bdd86a62adc47e82f90b9e2a541718597090a17541658abd17d22aec5ee8a1904220e2c15586f9156216bc2698beb8bc202e25f4c52d0c8926be15c89ae97bf16cc22f8e2495eb12142c684c7098a2bd408644638b66118c7124bdd8a6612141df847b02aa14cc4bd444d87e2113408e4bdb85962df25ecc3530fd92d962998b6497ab166c29984fa8063166c2ea8533090e00c2171c2e307392f4e5538dcb15190b8e29982e297a316cc5cc463d88c618f2414c2ff10512f362e88aa2979711ac0eb4bc98b6238925e3c32906a20e7a5aec5d116b92f161e08e9507012f0613c8556962f04a423d46ad80e62c5a1eac3d50d592efe0d78dd2977b0994157463d819604ca172c63d05ca13341278577052d2eee16487a297332e640524bb9834a24423b9c2d50ee51d4e16a875285c70d64171484385a6210a595cb2b01520ba25dbc2f511652eb617a88ae96d722ec4b1875916930bd45d1493d80ba0e022ebc5910bad1fce26381af03991fb629684d2866b168c51441b3898e06cc0e6423184621fb449e8b6b07420cd419b87f2968f0b2c49e47f3976a2d1a3f6c39d0a5e1fcc5d6839d0a5e2dac2cc85e909f608c43f683a1066a0cdc5da83890ab614ec2cb87031691156e297855a976b16642ea85b30b1d2dae1188b6b17592ece15c8992975f0a1412d4bad8462250a5c9c6fb0dbb1b743644b8387d62cf61f48a6a905305dc18c47d385ee0bd43e94231846214bc1ce428b931e2cf4514423184622e0c14585e90b3220a427d839c970708c459a4711867a1a52118c2310bd2381227dc5d51bd508c627d8231073a11fc25a83a10b020064388847a964f0b543ac44fb873a13ec59342318fe608c25b8c129044e0ba25aec3eb0d291fde19e86348fdf07a43f7466f85f22d72118c2310cdd1b66149857c8cdf0e243fb8b710b9e165417982cb0cde1b625b8c2cb15511fde2e785951176259c4ad82f5163219be11682270c022e4a303c2f504950aa602e838484630aa43038b2704620b2c37b828516dd181e2e7859507120b2c5668a3305e62c64103822707322e0c0a442a985160e243fb896712b625dc4b183eb08820aa449a866f16e21bda154c33d08021a8c14e82a9055605241d785c7033e01a411382588517050c303828b12e202dc2ca8aa30ba20fac103867f08060b2c21984df15b92de646388f101ca1d1a591c4411371181e3f98bad073a2c8c17d80b7143a17541c48baf16f22b3430385991bb92de617d859507122de25aec1a51635181e2e78595143a0e245668a9915560fac30383a1040e29f419a867f0b622d742014baf816e050c2f685e9157a2aa436c8607044e2a3c15c89dd08622caa5d6c2cb1647173c2ca838916460bdc583822d044e18044ad8b939726170a5d5c5cf17292ea611385c696ef2ddc3644ba7859620125d2c2c90f192e8e0bf814a974316dc15a46958b2a1a525cec595173a092a5cfc06904912e7616c8af0973709a405244278b6a0dbc2134b9984ca0ac25cbc2cb12852e5619e85950496081c58382b707320ebc11f81488ac70cd42b14b9382520ba25c8c25f0abd2e3e2d980b8971b10dc2208a6e8ab717a42ad4b878a76140a5c2c39902912d062e68b411281173616585cc9707067c0d18255050a22825bec2b9137d222628886fc908b) (ReplayFast.packedGroup 6 0x11da47fc8ff0d89243e2e78e0b0df523fe18586ca91eb0bd457946a7842212fc353488385b6155a211c34f17dd0f561ea842290df0bd447a486987d62cda41dcb85040d1eae0cf80908f3b0e2c19e868116961a8c09482ab17520ba23a1c86f05a21e0a35dc27911fd1ad619e8bb680630fb4018466d85e62bd2002c565000a0e02303c33106e5172e2c98b1a8857125c21540dd82b6057401e80dc8aaf173c30344eb85aa1d0a118c1290d6901f671687be80b70bfc336403185ea2bba011c0230b7a08c460e807d0062016c0118591149e23f455b899705ea08b43008b171819016e01185bd0462307402d807d97aa008c2de85ee80b7008c2de82310062016c60e899714c6242c5168adb08820f642c88b491c5a1f0202dc0230b7a08c460e8031004616f4118899700b601f452288f9142a11041ec859116922cba03ec2d51c5a1e8202dc031004616f411884eb132e016c50588eb14ce0e2c5df83d90b2209e417a84250c7e0cec290818b037e21da02dc44107d6164402d807d11be12ae17a8bc080fb11041f5838b07b2184c41d8e2d0882172c2c8807d0e8e05fc2558bb50d7501f62538b490a761e6c5ac87bc80b728c448782f5045a180458b8bf68047016c011807d12ba2ad471085f90f560b44443407d80fa008c56e805b0aae30744b845578aae016c4b845578062265c7108a63121628b456d85570f81008e02d802310d225445498e210bf21e74168888290d301f40118aa900b6256c0188c1d1c42265c52288f9142a1e9455385578b2a0f642218b48894f09e42ab86df05ea08ba011c023157a016c4b185f91c42222c16887b084ef0a2c35f402380fa265c0188023122229a417a859517f1008e02d80310046250c71085f90f1a0b4443b4023932e016c2ca8bfd183a38842fc82770baa0a1c60f883b004509de43482d10ef5008e4cb84a7091616542cd838b07b209dc221879b0e8e0bd401184250bc22d8a41dc4eb177d09de13b883b110209e4624427784ee23c413d8c4884ef265c13b8c4916921e6a624c5b108ae163c6ac83f7073d129e2ca84a711be1dec17a84430b91129e1f5859507160f646f4846f0d561ae4253844305ea1d1a60fc89f05a21f1260ec4eb177e14b423d80e3039a04dc7694c1b837e062a5f5ce2d0f612fa61fb858e9783081c5dac67f166f0a2c2014b2f9c5a1e92548c2790d611bae30084188b9305fc37144eb81a60724083428b816238aa02dc28f05e62a44118803100b60a2c2e484eb16ca27cc2cb899704960b6c3758b2f071610946e5833b09a6178401182b913592cbe15c898e8dd7165c4cb824b05b6299c58b8c1a8b930a2c02d89971522165c118803100fa08bc11686df0536172460f8b2f07d61bac15c89d08dd7165c116829b0dd60a2459b46eb845a0a6c3758b3793b630744c745c9932e00c412582db045e1b7c23d81290b922cbe50a8aa7153a23e41ec853d178117262d985c9165d0a2e11885e90cc617541188be9090e016c018865b05152cbe0fb8a1117ee2902145c47b02520a2c4f9c2b9136d0a2e2cb899704960b6c4f983eb17ee0a2a4f9c2b9133d016e548823100b62cdc275c2310b5e130c0188bb508f604dc5f5405b989200c44cb859700b601f411786df14c6242c56d8a2d15a22a8c4eb827907b216ac1f585590aae13ac4f9405b806216cc03e8a63145a2a8c597805a80fb14cc03e8351177e064a624c5e9132e165c125847b05b604a40118aa303ee2a2260fca0b148a29745338c1d87161be260dca3117ee2a9a60bc2790aa92a46548847a980714f45584a91952204a42cb803105e6300c12582db156e30466068a4e97d72fac2698c11068e0fea608c4c309a6073437a836f032e1422606ca1917ee2a52604c5b10b91301e2f4802298070bcc54885970462175429984870c8a300c127824b06160b6c55d807d090e04a447e8a9504f22efc2e183890a660ef40e68069033e0922601c031149d08c6601823112b530162618b58846300c41188c031662250c57f8bfd835e092c16d8bfc980708c41658aa905e6300c2cb8ba317f3092c16d8b1717f1300e0188a68816b130c0c5405b87d617442cb824b16ba0b6416d8403016202d423d81290b8607dc6ed87c107520e94544814b08b205dc08f805b010a31925acc36f16cd0ebe29688c0875b0e2c1d683af093e08fc5ac846e97fb2c5c2e18935071625c25fdc3eb08312fe62e18a3307162b725fbc3eb1bb52a462e885cf15212f762b88694979b166c2618674932f173c5e641c18382064245cc2f305ea22e241ec2c105a620f21aec5a70b46265a03ec4870a6601f41ae4bbf898e13145fb423197aa17bc1a882308a4f0b1c396423188f600c424b8137090e14cc2cd85d504620efc03e8193032216342c28526976f0fa434a4b6b9b7233fc2518dc096d308c41db403186a600c257ac2f5114d249617a88aa908f1214219813301962dac4b0894d087a1d5a3a9c757057e2492326c1e70a11192e06b8e2a87df17840c940318062121422f864b023a178432642dd92b6122c4a74031890a0fbc01841af85ea22ea061c2f5116900c616e8bdd01ae2fe4065897716d61d4406a80c3108e00c457a8b17090a04740c58bb70dda2fec5b485210ea606bc5fe4bb78b222bfc355822f177e14542908bb7115a06be0d78c05014a))) (q (q (ReplayFast.packedGroup 6 0xe2423748f38596256a476c2cb160121a641d88ed1c5a11044cb8591040e19fc43482d50f4923c617f8b9891db38b417a88db85aa1d1a458c2c113ad22be137826b0a0d20ee5cb86f39c5a0b543c644a9804600c45668031095224422d6c97705722772254c03115ba00c437985ad095120861b7837c8953164c5d182f504220a74116860112ee2aa40d284a90d0e28cc19d848708f604a45fd85c309122d8c56f852f16d11afe2dc82b48b5b00c435f8ab511f61bcc2c98ba305ea2a4c2d685570422121c16d829d0122067c23d868702520cec2e1838916c62ae429783b68f1f0cf45bb81488d7f1bcc01889110062164c56e8aa90aae0b6471580b101921afc3e346f3806229a2357c2c10c370b2c48e43dd859624ea0d3c2f5163212fc2c9822d053611dc1e7822f0dbe146c13c86af11ea243c2ac81a7012601dc19e861b07b91bc617a851b0daf164c3d58b1a8d5f146c47f84148cdb2df44b042398a3608e2253c5930ba20bd4117867704f2129c18c4569859615a2253c48704f2164c17a824b05b6084401682070cfe08bc36f83eb02ee129c20186af016219b46e746b9867a05242b586808cdb056c251866c894f05dc2ab82db07d612842528bfb08de129c094852310420572357c403080202c42688b9f13bd19b60948bfa88130fac5da423d867a18f435784088473164c11c822f045a2c6c36f829b0aaa08dc4ae407d857e01f211cc2390dbe1b0c0ea86c5047a2572322c09f0a9e390231ec5930b9e20ea309c2cb115117de2e08de30d8916b655a8a9311f616b450b45e9888a10dc3c745ad85ea12a227dc52f09f50f562d680e509160f522e4c2d50eb90f561ea841884ef15ac343403184ee00c40118aaa84ef09dc0188ab68953173c31e4277981209da1f2c51d04f61bc4362427784ee00c425484250b9e164c54a8a7714320fb4116838b0c02172213bc03109520f945ef82768b93106c5b88b06884b0bcc5d6427791fa12fc2e7859305ea17dc10389c114ee09dc4b143e587ca00c447e43e58bd200c42548487165e164c2ea86450b9e0f94212855705b617dc23d81290b9117de4d789508bd312a42e780310bd222bc47188ed0e7a0bcc5ce45e98b26155c16c8a4f14ee258c57887b08b93170c5b181a512c512a632585c91c4200c42f488f311b612a447145e9806217242c9855705b62c5c60845c98c9600c447e8031090e1754322847b0252121c2e785930aae0b6c55d8091033e2d8c52785c3152912a6476873d08721e72212c9bd0572257a1f2cbb312710a266018aba84ef0fb414485ad07c9052e24386448063302401185c90062052c54c827714422b1c53e896707da122c2cb8de884ef008c2e48031153238845108ac714fa1edc1c5848b02fe12a20eec2f51161052e011803105ea240a018c2770b92052c0188c09084a164c4cb81af045a18040ee890b0dae23c20eec593132e08b430081dd12e22b6c2f482b9171e275a0eec38b1756372c5e98a41129e17a415c81dd135906be17981ae884b19b42c98997045a18045088b1703ed09de018814b0b92164c4cb8aa7154623e44ad8a150bd20bd40d28211053a0ae40a489b7148a07762d986f28063052c2e48997084a00c42d88e210bee077460387c483bb077413b8613121509de2c982f5040e19fc60382768c7b0e2c5ca45f78caa28c2018ce21006112a621e85f71b9500c62c9863d09521f043a380310f351aae1f68aee8953164c0bf8a0b091610f437184a905ea1ae448586ab0dad282e54488f107160bd45d5864b148118f650888df0ef6122c31e46af8162067c08344259c42052c212463d85ea282a212caa70f4a17a45c782bf136d052e2e4899702961abc6048593084a237c48588f115e622ea212c59304f20bd4127822d061618045a4842512e22a240d281f716e23782212c2790b260bd411686010716372c2128bab129e0cec520863d05721e6c0bf8b4a969324d450881a503ee2dc420a46af8296256c15c8b490d5d2bce1f6848b05e637a20a5c5931812052a309cb8511d5052e71085c9132e052c57988df121623c43a383d9071610f43094af38a92265c17a8b1715e5052e53688f90f4a285417a817f087a0f640a54b8588861e72323c7b70592259a13bce2103ba1f1413b8a66848309ec5c24239897e155411c82410c8e25725c2c51d0aa92d8e1c4827905ea164c127830b049201a4108829d0d0e0cec1dc4b59974a250a2e4cc090b91208603488f48d5f164c4cb88f90f4a05fc35786b38592256a357c2f5045e093c33b830b00b5172623d81290baa121c322899700461724565890314fa2a6417a81f70d5e1acc16d802d0682092c2cb89671c42016c0bf87b68b931724710859308f604a44cb8b5911e223e445d882103ed2d6671082f50b26265c116860116b2256c0fb894e96b30ae45a481f7165e26b25a4c9b7165f16cc516c46b1c49282e0bf843d0dc5172623d8593025217542438645132e2d2459785c905e6265c1168601057228b413c8a0b1697139417f82c917a21da25a4c8f111f21d1c21e81f7091605fc2fb4b2f8b261754243864505ea2bce108822f045a00b433b8601145a016c505c17f0f4a07dc3cd405b84f20c6402d8a0a945b2a9c0fb8a8c94171eac20a45c98eb2253c21e859305ba06bc2e487588c8b14bc322495d897e) (ReplayFast.packedGroup 6 0x16e408e833b153e1dcc288851b12d11dfe57f859312ea146c59c86ed0efb06bc11747738826378c584475789020d3c718813307e61d5c2f083a1076d1dc6171815b16011d5e24084b902b20e841dc46cd8b7a0b5404a4429844e10a220dc41b08f519464ad8de9126919265dc897685c7192456e80f50c922e8c0ad88b90c4a164c011848112ee2ee4171877302650b8e0ad86491746194436680f50b2622e44bb8bb90c4a008c24080cb01aa1d5c3b8812905c604743b9c33b1c161a1a3b8c481010a05723abc151060e0b9a328c0f50c4a008c24086510ee2008c24080f50d9a18943ab81550ee638c420583c08ee712042f084b88ee3008c24080f50d9a189432881510eaf0ba413282b50b0e38c239dc15108f51b3607a815b0c4a192439d86cd0e9f032c090473b8046060436645eb804617ac7144649804603d42f584810c4a11ec25c81510c922ba2061c2f301850b8e56e83e705921e8c17187788de72ef4052463b8e0e1d5a312c0f509d7116c0114429871211e220dc1510c4d10260c084b882b7192c07ac15b01ea08f45bd840905aa38b43a044098b260bd44cb84eb085108f64988b4681eb10240ad841b047a189407a879d0c760b2c453463b804608f407a85cf09020fac2c981af10d103d62de80f48c4b056c204841b047a164c17a862507d61e742ab8b5d05b60cec16589350046120447a462582b6102420d823d00460b2c2f6848105aa20a43a7423d804617b42cf84fb1c5a1bcc2e7859305ea13ac17a87730b9e164c31d823c883710240ad841b172e056a20dc0231c5a189447c8e2d05ea17b42cf84fb097e164c240855705b61cec1c58623044e0ba4094841b07da0b54715877d02a22a6a39dc2d50ee11896716877e8813056c20486250e75255622888208c4b265c0ad840900462e5c5bd862511b70b2c45d462585960bd428d85930aae175c16c82d505a615c42d284030eb2212c4a780b108aa060431248b7859622da45ac2cb11691cee1658974881310240ad46f38e761e7446f440988121bca3d0c90b012110a6716842889d70fac5e0440991b6102471684ea8813236c4cb859305ea081c716840905aa1e8246dc8db1c5a255246dc6f11c5a236a39dc2d50e7524c671682d50f0d1a06160899e82b7056c34086b5136a29bc4848aa107d624c254dc4510c4d24c65d1893094df056c34086b514de26d2549c5390bcd26d60ad86b514d11a060ad86b51746164c0118a69136a242455082f5045a2d74300833b08a211ec2e1c3eb090204a420c85c309120e242598153077109de13b868090d308b44348b5c936b2a4c53449599172256455282b9136a16e413c8959034a008c2288af100d2092432c839915f21a1c54d833b10412bc64ac802309021754577818117752bbe25c85e10bbe2d6c7004a9586760df2549c9111746164c011848105ea2aa41f585570d2a0b6c19d847b0252170c1c483b7077217840a984f48d6b114c011415b82b6293c35a4a6f95521e7451946b5974629a435a88a9174628cc3ce893112111ad649d86b494d7161c15a4a4f80ae008a232c77b057e263a0adc46502b51bae375822c948b017450ac467070d056e56e8a8f14d20fa40ad8023142317b4505c52f1c09281629789af8b0238020adc91105ea2e8c2c9802309022b7c13c8aa90aae08bc16c82db0cee100c058815b0252106c5b1819f034a041c4bb46398b5e18e2232c0230bd6120424d846488d317ac23485f092bf16cc31cc5eb0c71254614e8af89263298451582f50e211ad653586b5142520a60c080fa82b70b9c414815a91530fac1f68a3e848f1e9c21f8a6e806310ec2238790804700c41238023115224961658966915338b4423c2d50f6d1d3616089ca8da310ec51b4031848e00c40118acc875b032c36842e38b9e0b8a123c3ad048d1d262da858f0577132415d47318a5e0d3c1db42478062091c55e466f8996078c28443ad85960eb2255c1e113bd129e21f87b0875b091c25584a7075a091c5278963088a2faa253c4a7048e12ae325896289530d2408644a7894e17441238593149e258c47e83eb0955129e1238a94875b091c01889610c9612a215bc5930cdd091e4d7824712a2281421d844708820eb415b8970875b22ac4548e1b0e610ade25f8247140a111c219895f0ba225442c98031094e12143a68e1b07e204742ab82f509de0cec15b82db040e0eb43a4474d897e10ec2e885930e9a211c49284230676155c1038931056e0b6c1d6c399075a0e4a502c95112e228142538e1b048e25445934a0592be254425382dd0ba2164c4a781af0dc62fcc0bf84230eb119be2df866e93bf0174110495f92be26be165824692bf25444ad42478952091c70d803112a21d4e50289768d9b2fc43a942478062257c4a889770ba212a41238129006225dc17985d10b2608b430081f7151d091e17984850b260ba44888227049e0c2c16482470f8e01a4366495f80622aa24a8c64b094d0f561f683d492770bd447b490b835a06f401049038b6e07a4264836d0a1123fe23d81511c551dfe16a877e91f30b5439b48f185821722444c2c110a121a6300833b11e9129e25485910062265c41d844110d206bc59a822f045a1bb4300888911da23cc1f582cb16ba1e7445d896d067624d42db848711ea25d447884a691eb14bc5b483b70912)) (q (ReplayFast.packedGroup 6 0x144428d88949233146428f8521157d244e4898ac90a2e2b02489c5130a3a2b4a089c0fd0222044c61148f982ce323247ac45b15d10b8614682e080c701940318c4691e700e40e881cb0a6a064a268c8f309e234342688d7091e734242688d1891e33a6c126819c91cf0cbc1b9471982fe05f438c471f8e3e207c0bc87b08e3f05fc0be871e91c70b04165891287bf0f0c1ef48e1804222de05e8e2a8beb11f42f685f4916b0ddc10f486580ba2192455c4c906e21422454c51b114f164c349856f0ada2c4239ec0d108c204b239bc52d037e1fcc6f781cd020e0cb402280bd00411c1e383873d08821cda452c8e911f6110c3a24707888e111447140f58c4a03d2353c0470e0d12162c986a682a7054c16382bd124d06361e5832306c501361e9818d009907de09581f6875b12141d6488386a6038a434c2a50546326a34dc69b0b811f4e19d83808e630d4c26940f381e621a20aac07f02a91b8e24187308cf70bcc3e9413f8a6604fa0d9c535036511a62d984688a87007c33d40e18096038227bc5930dc5124603385428777012c73540078096001a1dcc3bb0bca0ee2026c4f709220132434c1650dfd21961b784590709212614281b70449210e0c987f30de9210616a8762907b1174574483b85ea09e418c4829836e02423d1c999086e269a3cfc05d08b2048a149c2070cfe100c34a8293067624bc2be479d8b6e1e560f482b48f132a2455b848b15451e1e141877f8a8a157a3b9c587015d0d36262834d032511362268d47062e33aa3b8cbdb16c11d5e2dc842c8ea71614159474f8b6e14223a5c3f706710d062dc8be881bb2b9c06e42e986820b2c17447418396065c35f42438452090a39cc2eb11491cae2e885d313e901de0648186805f00bc03b4721833208ca085ca07021603dc61147078652008237fc0a301d11bce1d080028de3165c59846b587f602ac715463b8d7e09ac30e45578aae244231bca0906022772314c2d305aa1cba006c1010019188616982c110c1184e67e8d95062635922f5c8a9167a290a295c52b1bd9177e14d84768b87218418088648aff0b2c42042379a8e343c11b8d2c8aaf2b741148a088a57030471545278182008227dc2cb1085056e0ad82cb16dd13d62dc8b4c89d7120431444e58192041a259c75308df0b2c593444d861e0c44670441b86021dba20cc7a509161e6a1a0c63b0e0e149a174c70705a61c82171c2e3057a0afc39642e38ece0b4442f42b785aa0b041698722847b0b543b44239890224620d3c0ab0b1d056e5b6897682ab121c2954153969e212a06ec5a31505030e03e844d109101f6165883c80d303542198023090201f403485ed0a5e13ec25c857f02b6054c174809584ca0ad2034c0d50866008c3ab80d500fa03742dc809500d2239c06184450e8238b445a40c38866008c31b890880d3035404a806916f6008c219823d088a265c5fa85931c5a1e7c17a824b05a60b6c048872b08f6242c1a185c280d30354219807d012a03742dc802300d218dc56c406980460354219807d132e03742dc809502aa030c2c984810baa09e40d3896f034a084401684150492089c03480a505fe13940bb8aee834f106c06a409580fa037406a82b7034e08e422282e3116e008c22285b90baa146c2c98481035e1d1c0c084f5121e17842ef809485c738b43a342398c2638b447c41a78866265c2c98023107611141a081a705ea0b2c3aa895703020b8a0d3c2cb0866164c24e81430e7206044ad83eb0966155c11c81a709120b6c291846e8683111471686f10f890ade03e80dd01aa008c15b89110b72106215bc2b701aa01f40aa80dd0b7210cc01184191172256456f89970b26093c1a085b9004609e45cc82ff063205dc171c2e309650ade06a807d01ba16e421980230c6e29a206ec0d502aa03743108b3481bb03540aa80dd056e184c21b82cb11550ade5cb8437056e253a06ec0d500fa037448884330bd5037603e80d50c4203721dec4eb086e11143ca4231887e1e2206ec4330046055445c8ba30b262aa4125824f05b60d0406e81810779037645488b917ea10cc01184810b9a09e435a823101b91ad60bb831905fe1bca118c2310965188606a84330bd601f2171c489162e0b8a0aac43300461204715847b02a2055425c85e1135d173653287c308722a2a04ac33b16b60eda03ec0d500fa025432580230866188436640958d6a01f406a8921004602540c084b70912173458b85cf0b2606bc17188f2812b025437f4739888a0adc3ac46ff8dfe1d7415c874a8dff0b144cf46b581aa01f471688f1088a194616087688c4b189421b84450e711896470843f0e6d13ae51d843f0f0d02562de8445012901f603e8a4f0b59106e0118419886618da171c3eb0dd501f632580d50866008c17188ff0d6a12cc534848908f6106403e89d4883304a4488859315520fac441841887db0dac1c242e380460b8c1dec49b09650b8e011848108f6054c24d84b10bc2056e2c083bc81eb23a447784390e89035617182cb01ea167401180d50bda13ec0ad859309d6106c01185ed090212c424481af12e2253c4ad83ed0ca1106e01184810836112206ac0d505960b8a310c1810e9d035631282e302b603d43b889710046120425f80d50c4204cc4ba833b0a361bfc59c40d5897e2fd42ce80230902175406a877f07e2) (ReplayFast.packedGroup 6 0x255e04f8af0894b255c1bd837704ca097c135826d149e332465e8cb7195e12946528ca1079202742a7804f02ce019476b4a4f949e354c1898d82949f293c1898d61000e359a527cd91000e365a4abc21709ae097c135895681df107c07748fd84d623f250ccd070622367a47ecd9f11fa0c4468348fd95da085c47cc4d71c55082618b8d6e80a7082402940ab81562baa45dc40b1c0505b62e98a0882d7292c55c8a8b086a29920b1c16302d605940b88cca82c722ec0b1816d191d22ee47c8c8a87870a245594231886e08c20b4c3c3013a05a477443018602204a286c59d0a19129666184a51979207e6338b6b11fa207c0398a188347068c67c849f16d5212e1538cae894300dc52741a389422daa0d0c84b0342068c45d499d929e10dc4a1475d8eba26743b384370ebd267621c844513551d763ae8991087e26725d3cdbb0a9a35725bbcad715be143c566444394d2110c55e485f8b1e38ac055867c8813215442f844110a10b962f285e10811071e2cb82e5029d06ce29a81c703661bd2584c33d16ee2c225d2c1e1044118462308610973f10cc0904b9d8b26243a5cac67f0d7915661ec8558970b0dbc3ab41c7832617fc0e3819096fb2e9c3f4408f835606e40104025811e0092180c301100d2dd65ba8cdf0a9a33ea5bac5510a963392405c17f02f2202a579c2c1134507f605f80cf0041002e0fe800a87a30f445794007813a001a524c5b51491266601c89988953120c2544757889e1d5a455c5b5115503762de80dc80c7018403145898b0616242a38509143a09bc001405b85ea016a322c3c90c890b8e15b82e281f711fc07d4b6f8086388a31ac33d088218d25b6cbdd16252da61c384e707092d8e2618dd50ec9182e2ca860a96c30d1408e41278196049a5aec467024d1bae09586ea93e306ec1b3453f8b2a27c2059c0b30d3509f613e853e96b70cf41f480b30d412d3e44382d315692c3e58782b9059627622d6c8ed0b592d3656b8adf0a7a2b725a5c5b508592d2647080cd1c55092617e80731bbe09225a3c35101c5290652084450f352cf6241811c8be704ac1788179060205bc2f982e0966b12f45844b338192049a3a0ca350e812cc618f85048faf0bd417587d6879f16545ba4049879e0122596c0d301820aea1d4c3ab07523612593c2070ae6104a3f5c0ab0fd52c8623e80d1032a2c6e1f983f5162f242c0834083815204ea01ec03d01051dc616589628cdb1dc43364b15803e08ca589c4410bad154e1ec8552961b14bc2f68ddc908714c40dc8bae8383210c3f985ff0dea0702584c33d08252a962b8856d0c15292626483710a0528d60218039024527f61b7876493e302cc305479993fa1e642228447146927565528a489233085c345479993fa29d44fe8443147d1e062a5854f1ad51a662458a8c8bd317a43d7878b086a1e622f4c6990bd21e0234cc44116191a5e34b8c93020230ba34bc11101fa3092304cb13162a1822089c1130d2d1a0e1f889d48c230d3c48c44f18b0a161c306438d8bc20eda18fc585056103a629e84c101d1043e29a81bb1181042e0858105022a043a138c09b1d21012618f8682805700ac02440ff84e21842053c1970cf9004619180a6801f09a4283400b878a13c44f886991d163acc0084007878a059407f841f000e002c007400781fe059420f800682d305a41c64b07815a0f1e27e85010b1d03be0778e0f03190d8e0b483c6800f001c1b14b018c661a340ed40ed9c1e03b2579c42103b52bc60b88ae886cb0c8c1b243c7878e3bfa313c5ed0aca17943134ae980ca3a4233ecdfb0cf917f60b885fc93ff065c27949f1813e15441f14999842e05d24b3c0911c56231e02180da8fcf0bd417b87e68f670b543d948a585e624ca447cb3312cd21a62228447148d1f8e298828515d11b1e22c86c68e0f27fc18089d08e07272c18089fa8dcb231c18088d88837106c3b446978d2e30b40808c908d2f04543f146898e0e22921efc487076d012604c804907bd0c7618e86708caf166c2cf819703a10eee5708ac0874b01941dd4369874a0f7c291869708ea0da21efc3a507bd177e17b8b2c801f0c14003800f06c5158643486e4891f267c18089ec879727c418089ac872336441888cf886cf0d444cc429387d20a4a121c3e9086e100a0a6c24b055a0532115c3eb0166100a0a2c145111d04d62de82e88263164c38140e9848608a42ef865681c307a411140a79d160d92038c68d125d01be0b580a706460f2c21084730ac2123c1b386850d12396423a8e0d026a04c41c880e9045601bc03880e095df06dc272497989060d644bc813e95d306dc12a4ad3867a1bea126c24d1d292afe05180ea956f0a1457d46ff82e21bfa354c4bd0d51292652484470f092a9622084450f512a8e14181e5044529be2228790883310643d84a4f834e0082121c2ef048518d631a8b20947700f40444a078a6a071446049f5837614d40e649d589060d6408e49b589ea00824d7c45b06bd05762f2815c8eaf0fc43ab4035806a02124d3c6f30652000a4ccc533032125be54087bb0872296a4acc5870561255e671830f19dd24c62da866f11560082079c41f01e524be0b3809d1e29246624181329227165411748958a36243a447cc4518e2051c63a488d911a244c448889d0a1e225a446c919112a223c28a888c912b))))) (q (q (q (ReplayFast.packedGroup 6 0x28e2c2858708be1832050cd9f1b16148c698409d8b3a069c2058b6e80df099412a406385ba258a025c533118100e60b9842101da0f42003c0a31232046c10b84d701ce012c0038197074a01bc12f81ef04d609b43a988f301a2032431d80a106fa239c1d8849900723a542a081c507462234031828916d6068c0b5827d1b79018e6df8db51a0e371425181688073028c48c821700de07bc0738197000e09ac3a988f3017a019c06481390c76046c1be88e709ae09b413280a10072008418d80d104be0e940318163058605940578b4d03b616fc1e4854b1ab234946a7809d06d10b0e10b80e70146135c08d8919074a01bc0cb825f04d609b400381ef0ea623cc06880c90c7602f40338139014209941be88e70762018c0b183b9093223f41c8881f02d61e0424f828985122d3a0b1c163009608d40e2888d14320e445a682c31a960c4467142c385a619120b2c165062e34042df820f04e105966a6831119c902be5a681650a9a02bc21b844c8567146c28f889e85030db41be411b8146046c48c40f98b7210b4427858b01f109f63c08d6d1a0a0c4c6ce427b84ea09ec48641d18b261654529418d8b4a24a204ec093013a31320b8c53115f9059e22d847d02650596546827b110103e61a089b481df1e642f440eb81d60b0415e887e81d7214c16989aa81cf246410b80a100de097c0f7826b04da2cbc05184d70236039c64b8317194d039e0738b4d0b7e1132051c21700de07bc0cb826b000e028a073cc95195e0c4c65240af94b2299428c887281471d4c71588f280df001c10b819700de23e400380a306fa24640cb821704d600e405186570a0213f41b686f309420482051c197042e001c0378919023638aa050c26d1721027e0fe812c8137026c4e482d310ad026e16082bd112101c603882bd05a62012038c7cb05821f3a037c03903a2130c479401186da2c1c01040079232039c10b81970022097c0f7826b04da157c597888d0dea001c26b83b30565019e135805984ca0292003c19701ce085c00881ef165e09b412f855f111a1bd4050803909b6195c13589a709ea09941a98bc7053e0dec1bb806702c6001c0378059060a33da037cb75174e01bc038832301de03e2038cdaf0a9a355a037cd510a9a3692003c9a709ea2cbc2af837b06ee001c1d8816b0899019e054812080cb2cbc0ad403d886e110443c40118072085c1bb8011007a16dc13782b2807b16dc0cb8ae30a0607442648b4880230ddc01c819704da00f435382bb16a2004201ec21700ca065c033401186ee065c10b826d00ca01c4132826b007207441bd8dd71696097c27480e7002201bc010831b007901be05e818d015d00f612f821704d6065c01c81d104ca0294136855f01ce0dec1bb8021068a0d0c04d80c9007a04e403183b10932027c5ba80f9014631446af8d57199e35440378d2281470c4c1cd409b84be09ac136855f04ca03c4073837b06ee06341d88499013e2dd407c809b18f21534642409b81d6028c189809a813f05ac3098dab19aa11cc55340118072157c1bb837b1bae2d2c274806700420d140084071842e00e426b89fe8023001c02c801080cf00e40e8801d11c101961bb819704da136c37a82c30a0501661d8816a802300446808cf519d633846798c910792019c1b2809f009e17f2008c0590792004465c8cab196a019c1b2804f00e100461e4809d009605940088da11a6a0e5c291827c80230594025809d00ca361c696801115d10196025806502e234e2032c165009602740328ae906c624bc745828106ca0f8c7728db080b302746cc8cc51a7e369c6d98167009601941e28058800f2dd42a8854b000e35a2161c3b3017a0b0a1d9c18d0ee5001e2a8854b194e001c6aa43b1893612da1d2c1d7165e07ba1cdc31719d10c166c6831304be357212bc2d30e29063648c8197042e00e471581d106a213740c6837b0242260c12f826504ad0b0e10b837b03de075c061418d831a2462138c89d04f220e20edcd5d1ac616fc5a6418d832e2664576803901e70d1c47040eb994635746a88d6301e6107c075409b995235146be8d931a5636340b2809b07a6019420f830481f332cc64f8ca3195232fc027867100ca059c1e98e8b04e1039e0738cbd04da097c07c80e7094a0dec10b80390cae065c2af818d04ca09ac4d3805f09e62cbc26d83530dea13d46618cbb194a332465085230a9e2b64542843714bd0636252821703de0dec0eb8e2b018505c6033807106c903e610b8039065209945e3817507360ecc1d8825681cf12941bd8377042e039c132825f123209ac0f78dd704da03c45a580f91b4632046d48d531a6e360c05183c9013e05c415283a481f3157c274804b01f20f140c68529083e076c74582c318ee31ec4ab8c7c85872afc37f8d9f1a96153c0eb8a8b058621f2294cc890a52365a0c6c3c50c6639cc3468a4f083e076a07ccc831b7236446df841f0dfe03ae1e98b0081cf12941bd8377042e00e40cb829f01ce320c6dc8da301f2107c55f84f30c660d1c1a8868d031a0e6c6d640e7853e12941bd8377042e065c01c825f04ca09ac136805f01e213cc1a383510dea0e6c05080e71b52354c69b8d830792027c0b883a481cf2acc07580e7083e05c46cb4ab3878a012c3198e730d1a293c20f818d1a76356c4ab8d8a949f012c6b38d3d1b2e) (q (ReplayFast.packedGroup 6 0x27f2263c8610a3e272a24bc5a50b4e2692218c2c113150106298828500822d4a1f3c3f51bd90f26160870486ef2a642458a7c86eb004436643538582072a1a5c5bd01350be617582f511a90bb602280da859f230c17e8802809706fc02542cd8ba6173c50042b38aea1002158c8af0149096e165891684af17b457d41ed85d60bd446741cb85aa1d820c5c0110d5d0586008807c828b174c2e788d2821700d40b040f384c6088a05ac34b12f5027e0d380da807f00fc021816080770d4c22d861f17fe062a013c35300ba009a008c2b300220b2c05a803b0a2a17e44b6403b856600ec00882cb013d02d600882b317da09bc3f78010813f17e44ba40998b9e2b6a008c2b3002202641a9845b031613c436040998076026416980f28133153c15985b7028a176c5e6809f021602d426e809906da1ad204cc4c3013102d62cd853f01690516159854f1182130c0c9834716ca0e7c0a281919c8e000a0a2c1b5098616dc2cd885e8217130c2db81448023004401d810b0a42146456a418b831606442c683c8826b131426384a08217004401d80f3913e145444c40ad8b9e226a01cc0910a9d004615984c30b6e051400882b306a6130c0c587310bb607ac2c581c9026a0d4c12b802788c20e1a008c2b301e60d5c01c805f0b6e0ad42db82b30986166c0798357068e07ac01d809f0b7a00e42368075011a00840d38e2b056600ec04f85bd007211b41c285b70986166c0798357068e07ac03a808d0042069c008829f004e042c3ac403980760acc04f807501e616dc01c837703da1d9203aca4b0a4200f601e8542807316dc15a82b301e60d5c1a384c30b6e166c0f5802100ea0acc07983750072281c2a74039856603cc1ab834703d600e437f81ca80730acc0798357068e00842cd84c3053e027c24a80f109d200e433a80ad07ce0cec048899708f6096c24a82cd00c60be212dc2ed0d2a21da079c2b3013e130c2de818b01e611b4345838681e70acc07982578986062c2db8007028b141413782b081e70acc261818b07020db4389409f8b6e0dbc5b1409987f6062a013c49502160b3c20c8cd7198231046db802701320b34270403b856614b401d85ed1c0901060dd867304b500ee159803b0bf211bc306803b856600ec34d88828077153c1598145039216f402080f30c7611b429681b5013e00741b9803a839b0bdc3e84145856614b40a240f38a5a05140e481b50d3603cc07141458d36073204fc6f50bfe064a045c35308c2027a020c2b30a5a134c1d783470e9214ac2db85bd05661a9c29684d3075e1d241a38ded140e1c540458bd9008210c423680ef0312130c2db859b011a2f340d380ad0eee051412b443186de125c2184749826a1c56159852d09a60d1c1d787138a9e1bfe45b8dec8de702ec08f46d18b6e15140f6850481170ddc003876480eb02340d38122807301d4045803900011b061c3800705691a9e34d8b46869b239c1dc409f869a064c2c684c7013d1a6e2c286d28d07113c341433f867e069a348c4a30cd111ce2398a6f146d1a3617a82f70fbd19c638d877500e61cfa21fc671147210fc3c24671888a10dc3c9466988ce139e15484e70c29195e00383828c9f239c5e2464585f602dc3054635888e10ec3c944f5867e13d230bc7a708821e0a159c6170566211a30bc5410a220acc30b456b8ad60e4a319c2d50f51185e16a87bc8c270b2c4a445fd8b7211643cf86bf03c2185402287eb08550ace2fe82b30c1b01745514609859625b21f1c0d107c60d1438945fd8a8217c20e7c01f0032073a2f8c5f10bf90b3e1678c868bfb224c28c8ac28be3144428f889885f3082c1098c3285db17c417c82ed10690b3e20c82cf00c517c641f82ef106117a62508e2a8b3b179459f458b8b3a374c33a43fb800e0e021e3c36d07f60f1a2a7c5bd02b515363688a468a8721ac21d886c8a8307b45d0453f9bf6380c0834047808e011408345298032150a01dc3850076017a250c0d909410d26241835b032a04741a481fc86b7120c1f98dd303fa0d6c099452785ee1f5a27ec27d1c5505c6142817089e7290421b843f0f19136e17b8b42894f129c53b84470f35129e21d84a6824f060409344b78a222b521fbc0b10c150ace1fb85110a360acc56a43418b220d02252c8e707010ace3ce82b307ed128e0f286be87c701741f183d5094600821a0c341040d128e05e86da89430314010449f87d214fa239c43f086e1e0a217c5b704c2098c598441f8596251a205c5cf158d0fde565852111262b2c3ce851515850f8e0f081ad04410f560de869087a338ac21780908793179408e43c592160ece1fb8748876306f41d2c47b1c560e6e05480da81671114059439788ba2c821c8c0bd020d0da60398608825704ac1ea43658d820a6c4ae415f8282057a1b1c8cd01a9016e0be805a86830fa421b8bb48647032433442e1867a18d42b785710dba104a12cc0b1020d08ae095822b0c2e0b8203fc53700fe0962189c19f04521052182c3e917250b7605e87a0858703945a242a58162065a0a8c15103050a261a48b3c84fb034c29341db984e044464a41a3820203f461841978ada15d434d416b87d2182a0b4c53d182d059603f853704b5058e15282a3193904e64258d1e823710dc40440ed897a143c20940e78b262d52057c35308be17c42f085e30c9d) (ReplayFast.packedGroup 6 0x2bbc02d42478a3600b4414868c8237046c40682fd119d046e17782f10fbd022e17582f7101901d601182f880b7008c0f6403f9052105a016c01100ea145429082c1048e00b442c85f90af100b6008802d06a6022c12385bd00b600fc061811b00590c4e23384f0805b1374045835300ea14542908247058200442c885f910b2216c503805b0b9e08440118833005a2134189809081170d4c123808b0be213721a9c37500220adc2fc8247858201d429085150a3600444e1885706a6091c233842700b6060427486ae884f091c1a982c100ea1484008851b10ae0e5c26e4247858201d4008851b06a614544e189b9048e016c71686ae848f091c1a9807500220b0428d89c50b9e14544e18591084e268c30d80d10c2226c43558988848f0d4c16080750a360044220824713290d4e00880750a360d4a213c3f109de112c213898909121352123ce1909b900c601882468c5b119c0c084e88be3118406885e50c5913c62f880bb06830b940e0408594c627b448388ea807f12040c080c90aba00fc5b28a07010901d602080110b7a2c3c02082c10cb201d42788e190681196602080110b7a1ae4587401b91c2006c3d042558bc209521f6c05d0c2a0fb41af456588ce15922f8c05d03022d7225bc4b7159516fe4e98023118608a44c04099868614fa01fc03f01a6041a03ac04100220f22037c3f1089619aa02dc4dd0b22016c2fc807500de148405682070b7e1b32037c0110082137402d85f91b91016e008805b0b7a01bc28d809a80df01042f8805b80b6219404c84670a36102c02088650b22081c33f806f0a360174008865915e50266020805b08ce026433c42dd85ba38aa33cc591040e19fc02e80410022134c03786598486162e058812289a70b044d4405b8b16016c03acc0504da134a02dc04109ba162c2fc80750d82148450385910d9a196433c82070b9e1a9c44387cd00b620da366c5f9002222242fc80110b7a03ac1f48bb48d8313742c586b98bf201042f8c0111b91162e00885bd0682146c04d88650682010428d8011125a01bc28d84dd002216442e782070cfe0b044dc89a30516197a1a0c04106820b040ca4341808201bc26e8865008200441a085cf12550d06160804100220d044d4406f858201ba0c5c51b031508c61188a3d088a1e5a2b2c3510c290e462b2839113251596220843b1321147e13c82488a23246c220891489e300444e38511139d06e622084371289065600889c70a3e21720b0c995086e268a03ec5a50b4e26a2037c0111336146c4ca406d802216f4587851b0d5d0106036804100de085c03e406f80de0582020c06d008206540dc80910362070c2788dd311c20d1439e44ff86aa010c09941b982c2065627f806c80df01b414285310aca178c020801100de06e40d58dd30d9a01ee230819508c22d840fe404180da010403d89530b1617c41428b1d0ded162e03d804100da20941a184ff02c214ae04881b109f913fe142877e898f144438342778d7a090c5364217850a06dc3f18265043901ee03d80410a5601b4414807b82c201b403d8171850a14c40dd806e80f7162c03682850a62010403d81710b7a01bc13b84330366017410b80ef11560d7c4104391886e268203dc07b108506ce1c2838706da0d7a03ec6190be10106036807d036627c402041b380da01f441481b280df01bc10e41b383660dd213bc19f002216f43578b4111c6248435c8568843f157c1378b9a836701b403e805d1092162c03e85bf00ba01b429882850366067c00888490abe16f43578b41124215a4111827709fe1f4a0d9c06f043d01f6278801100da131c03e81b3038a0e4235ac2f505d62342353c5d30b9e218a2a6cb8d0a99125e2d1849681c71bd4071467593aa14442a143ed88b20fb2339c52f06860f7c50e83808c9f295422287b68c47297422287bc8b1700442c546178a5e13bc241834f0c9e1b8a2fac2f705ea1f222cdc1bf08f602a4083458b8d5e14442bcc2c10596247a036c5450b7a01b400885ad047a15e428887370e9915e616089d08a8b0044310454390d2185a122c6cd00ba032c122453f812206b427e452b9c5a13c600882b689d3017459944e1820e034c3f5842c88ef16d41b7866f08ed1246716823d858208f223bca4909f90d5e16083ae80db01b426e8e2d05820d5a1d7c2f505d622f21abc01104790a0e17982f50e7101b600884dd00da0ebc0df87ed068e0d5c0da88e1056d01b603680110582201a036c4c709ba0a0c03684c702371374008859105aa0b04270824b05b21da41cb886508ce18544cf89ad0676046a141c2830a4d0c0e1b7847b1bb22d2a036c4c709ba0a0c293806c85070244715847b015215140f38c01121501b614184c709ba1524008852b06120b54160806d061e0c5c23b829b060511de0c4875b0ec61ccc1148cda860701743778223033e06b40de84f10abe13fc37388e085070a0c263429b80ba0344122c461024501b62c882c100da1cac1178677063205f44e0406d8e5613a438186e5045a084414d802d13ae1c3c4c284bf04520c0c23b8623048a01b4248452b8e420242263c0110582131a28cc019010113c6008899f002213842c88211053a16fc4c784f1138a0cf43888579072513c631e89ca889317d4224849a83a728d40e944e18b9e275a26ec2c100220b2c49344d38b6a))) (q (q (ReplayFast.packedGroup 6 0x173c01685d70ae20b4c156828b0c150ab6160885100820d720d4c033058208f40d481c5838a186409f41c5838a05ba0d4c24500660b0401685bd032a0ab416d80c311c6043c0d485790dc21a7c37e42db85e61442156c2f31235091611e8e1911d903ae2d285bd01d6010424b41a98b7a030c22a810f161e109c2bc418f827e112421f4033806616442e782c1005a08f40c781a9040e1a7c12282ad027b0b0401685bd013604f402086fd13850ab6019802d058208f40c781a90dad091611e8e19006506a670c82f70ffe1fec40082e10ff9063e11e8e2d006505be01183ae827b2c8c4ca4033805a12442e782c10b22091421f824b055a08f42de803316fa0b2c33680c311c605f44518073029e118402e858a8067173c1608591048a10fc10882ab04960b6c156823d005a16f411a8b7d05960b4c33688e30d5e05f42e58b9d00660cec23085690716171c6e5818f122e06a4317864301623ae40b7813c848b00b412284918b7a19b447186af05c22d02122c5bd048a030a1d8c0d10761122611e848581a21842123c6ed0d3e1b0c123444f889e0fc459e445582e2030a08fc455030203242ae8035023d11de2de866d08822d020e2c1c509c90c8e0c083228893034431843e794aa10dc53e41b9837224dc21d893884b3198412c824286ff239c1bf43b186b204d41d883e71365111617b82f50e2d10fe17b82f30fd10cfe19f80da885f060c54d442985d60bd446444278a7a154a1b3c1bf06cd105e2968dee87eb167c27543c985ee0bac3fc413f85ee0bd43ea4135827e04d44bc4195832a19ea1e2c25f085d049e22e812685c311041704053865622ea014c02900a502d626280b483a316440e843b187e612a21abc5d30dd50d2e2e785fa85df11045b642478b262c9a0e5c567154904de2e78484820710fc4b7407f80fe10a40aa407d960a1c6c0bf881a8097012c17e82ef101d012e46982f10fc10106414804b008238b43f3404b808216f40258829026e072c219807d0a4e040c17a86888207035c4be407d8866040c2de807c820716d41f88102839704dc4148041005a072c011818b0c960d5a0e5c82900821e741a541379052012c020813703961714123839785da111417a82eb0e69072e414804b0082072c29341379052012c020802d026e149c0c585c506af0bb4048819f037e07b436285f70d9215c416c8b3685db0bd417588ca826f012c2cf85d505da02440de847b026e0f12182c2f511c90bb60e5804b808220a4176804b1052008c1cb404b808220a402582ed8f3a0d5a0c5c2f505d6234a025c0411052012c0c58433012238ac0d681bd1ba612841a2865c809701043ce882905da012c1d8806905ea0c121d8c829072f01043ce82f505ee1c5c16287d485db20a4020879d072e0bb417a85f901aa0c1639f82c5117d0bb6020802d06060c1434684c3037e306c083859b05d90c1626782f505ee1f743ec83050fb50e5e325804110520d2e17a82f705821f52181c2f505ee1f82154c01b00ba119c1b6834307050a6e02e81b2843b0ce42c3850882cb09fc0b241e384fe0872022cdfb008a0d7a020c5f90f3a08f41a5823d0082078c14d85ed00ba119c50a82a906da0f54505835e8537034422441e3846200b40f1829b047905160a2861e854b11f42f6845b093612c203ec02308660c0c07740418f3a0ec41a5804107620f24152839700fa00b416685d714ce10dc26942a580fa00b470c8a4b0bae173c52f82a51c550f2643283b18f3a01041e4439189422c5a1a9c433097203ba020c79d092201020c6c91313290106020818d05620d2e00782dc85630ec404841cb88a20c0a0c6c2b1008200b42c8872b03962914432833b031a175c1608161112a1e8a0e5c72b0562010401685bd058221040e5818d0eba175a0e5c02d0b22255419d890f03950ac6020802d0e56078e11e8865031a078c2eb42318ba6173c160897e83c70b041c840418c9601040488e2b035a1284007c36d0562079c007404185360102037c4610db5010603780410c3e059c2c3858d07ea0fcc06c8021121608c2020c145099606b40f18041033905161aa83450942374c47a412d8ba6173c0a28b29101e01cc4f0406f8f3a00b41a5812d00de175c2d285a705aa1d7a1a5c1890ba6173c5c5880b0ed504b63ce812c8463078c0ce82690a0904b609684cb035a08c2096c43306960cec1a9812d020e06f46e94353850212821a5c34b00de00c21a5c591058222544dd84470ec50b3e1f984a0805b00b42a2428385e622b2016c02d09b908c60f1821d04ba06720cac023050500b62fc802c83170bd4312404184d2097445a8506805b0044020818b1b920104016806d831612da016c041005a01b201fc2f30ea900b601f81950c5a00440ca803f0c960104016818b059e08c457b834b105203521a5c0410316004401682eb05822602167c353036e091c17c403f8082062c016803f09b9062e167818a83bb0bcc0ee42cf8a3600441a58829059d0d4e228836f0b6a19bc27042cf8a3600b400882c105ea22fa123c36f08ee09a41584195805a010400882c1048e06541798922832b0b040088041048e00b40ca82cf06a61c12167c02d0082004426e8829059d091e160802d0022146c123837585e62472123c0110a360b042908857048e072a1a9caef00e9091e28d802d048e) (ReplayFast.packedGroup 6 0x1c7c41d835c81b71cac29384b48187131420680c301220c240df812b0312051422a82190812036c22686750885036e1848189025602440db8145037a115474a837b092238ac05880db031a02a401683a107720f3422040c3812206fc0db849701220c240c4812b018603ac08980ef04321132061c12b086600b431b80c2898b02440de812b0749065e0cb8a54896f164c03e8b7e858706242e9871f07960b0c4c244b5860211de1e5849f091d0b3654682cd093e0afc4cd421f83121c7c5c0414585aa18da095c091035a06f4095813f9ba60512095c091037a06b4095813f09be087c10c8e2b0942374c1a2859d0239103e38184c70c6d0d6618484090e061c1c122c4bd089d087e715859f0942374c1a28359048a0e0a09fc12b012204fc25a8219043d103632887c68723340c18b8d6a827f02440db844b08be06fc1848189092a00b424b8637047a11da095ce2b018a112404881bd035a374c04881b7037e04ac71581ad07220c240c484a1068a047424a85e31bea00b424b8637047a04fc6768d95087a1c621c8c091025638ac06281ad07220d141b5837c825702440df81b70866117c2258e2b018a103c20684b51d2a086422483090a4e12dc1dc8495005a2b741c48637025608f45668b191a9208ec62f44b78b3e125418485ef005a14e431b823d17ce179a25ace2b018a112422f8189061200b431b84550f8d04fe24a8a75047a04fc65644b182622b72254c8c504f2276224dcd871a5a148c6cc4115822a32ac0808c3a822b041408a8c20884f0c240c4807d15961c0c2138cee892f00b43b68767051a00b420d87450eda1ed43df859305bd0f3624b868f0799125e4f1898d0be6284a1e6c3cd18a9124665480fd19d11226204825908ef32b407e8cec88ab115408880fd1841115664781011855113e2c98b10889304ec23d444185aa0afc402443f892a10646ca442799ba15446744409995e03f467743f98d8a2be456743f79706182a1e1ca8f157a29a421a8368876309741328222875f2b642e58ac886ef172c26c8ae50cca0cf452b425984b2047a061caa913ba030c5344375951e28cc5668a6916b620ba061c82f018628221b4cadd146629a43c78acc86bb2b6c5658a670f1e28c21acc44b068a0dac1c140e5937a1eb41e18a7301ca331a191c53d15850bf61b68dfb0cae1422177c1e712610b6e1118501070505860b089108583110c3e34161905e058451982fd06d10ab62f185e11d2a0dec1e042a78ba627ea12cc25904b6143c1bb425b953a122c54142599562143c555424586da239c19985bb0322163a11ecabd1552122c547422b91ce0ca41be41f591ce0df20edcd2103f2359a025c04b0bad046e24d84b48097012c2fb811a838b0ca42f4412b8e8a23dc46288d711f623bc09587e48353161c19c40ff81fe07d20d1c1a303f207fc61b41a3986a083468a4195832a0a9c1518caa832b199c68d418f8346076a0c6c01d0032036a0bdc53d1505047e08f8aba82df279c11488e482c31f1c55e817b105d04fe3d780e5137d04f611488e8823f1a6455340eb86de16d421680911c560fe446340c385e208aa04dc7b9139a039453f407f94a210d453c407194c610d454440338a1e12f4584402d916223b401685f90c4100b616089cb11da00b436b8033047a026c47682c100fe00cc160823d00e2047c09f409b91da09142e782c1047a00b42de80eb0186268c04d899502c217043768259036e38b409f818c8187030c476802d0dae00cc160823d00ff01fc09e40c391da03ac12285cf058208f401680c302c2175c17a8071117d030e16088ed01d6091401985cf047a00b406185d7173a10cc19d82d302de1854428416f886e0cf44c340c3818604f6038813e8187060406484e5033e2e7c2fb407f864601a41d7403380660b0403f80c3027a05bc220836705a621520b7c13d047a00cc03f80c30582071401682d30b9e175c2b885a30c1602c43158b6510b104f611e803300fe030c16081c50762173c01682db05a60ab42eb40c380fe0b042e7823d005a16f42c8816f031e030c11782070dda0e6409e86fb06760b4c0ca84330c2a10220cac5cf00fe05bc0c782c10186164411786ed027a00b40ca807f005a05bc16085cf031e030c2c8822f0dda04f410383990df60cec11e82d3055a21442e084330c29063e03f82c1031e0b4c4148854831f08f4160807f02de00b4038818f0b7a11040ca8829013506562e785cb0bae067c2b883f7020d063e169882910a101c62de82f71c5a20a4038416f80fe122401940c382de04fa03fc0330b9e00b42de818f00fe19b423b8b410186175c17785a3067615e4261897a818716f4061803313e2065203fc18f0582173c11e802d0b7a1abc33680c3168201fc5ce8b130676168c2d285790d9e096a03fc5bd031e2d0423b80c30d5e00cc160823d005a01fc37685c10dfa15c42d285791726096c19d86ce831f00cc16085cf047a00b42de81a90d06063c336825b05c3169421d85d6831f0d640c78825032906a601982c10b7a19b4170843b03510b8635780330582173c11e802d05c22e742eb833b0b4a113c12d42e180660b04016807f0dda17042d281a989de096a03fc1d50d860dd40ca84bf0df61b1419d819f00fe10fa019c033058209140d4847705b716f416985f9081106a612281a911da)) (q (ReplayFast.packedGroup 6 0xdec072819f028a05bc71580b100b60f3c0424145851600220a0c01d003e1bd4325802d061218dc5a68d9f10522b7c566850f0d6a04aa079c01d003e00bc37a832d0036192c016800316a22d9c0488e2d1c5603bc154402f8126000c0a180f3005e0504712402f8036024c04888290006050c1c0864b037e03cc604802e828713240d485028283161c2c2833881e700b45a68637003e0c24414804e8127000c19b809316a23024115882901e501366cf8d831a22013468f40f38652000c19b809316a20e042fc8c090036192c017c433005d024e00d8329066e00b400183090c6e306c0308b4d00da367a030c3290c960cdc2838b670a060244716846d000e085416d404f84660412017c4950e560c240a180351c5602c404c802f04b236046c78d751b3a317c276854b07562892017c4951b3e360c6c88d7718c2366c657804f07a60184049802f02e63a6204cc703091e1c1c1e584bd02d6026428782f8813305ac5848428808f143c35a4003803614fc001826d008e026426f837901e5026613487e3005a0c2431b836b0289011e001836d0a8d0066197853e8007006c0018019008e14bc04c83de825f08441e78695053a0ffa023c01b0a7e006c0018019008e151c33185e106860f7a042c72b05da01de12783250109011e1848019005a151c31b8047003602640014047803638b400d864b030e14fc264874b08da03bc655843f01fa33aa00cc00300360064023814b0b061952023c01b000614fc01683290c9609a400c87e307120d9c0e8837d01d610cc145853b008e2b7409884bf08e20bb45ca86d4808f2a8449d81308033006c29f801d0a8e09b400c80470b5e087a023c5ef0b1220b200cc141090e0ed40ae807702bd000e184801b073a00642fc800309be195421985870b0a16c42d78e2d10520244715819f035a02c406b82330a7e0ce419d837b0012011c0c38454808f1dbc3a385b11c0e106469782290f810026381848f0e0e0f2c1f484bd0ad61012001c0190bf20c241ce80030036192c097804706be002419585470b3e16bc54f412f812238ac0de80c105620b142c383fb025d0ac615d85468033006c716882900360064325839d058600d404881ad043200b4119863705820c241588d4718ba08ec696421d89920872162c3390a7d0b0e00c838485630c243728d871b1a31741d388de8033006c29f84330036006432582c306f6105c15880908587006c325843301ca06fc158c02d1c560aa60cf80b106d100662a38019003a0c241ce80030036167c32583b308d9016e02d82ed03161e3c2144085810a267a0b7c59302dd096e1a1837c844b299c59d8a628413096c558409f94ce22a452a401b8036027c16e801d089102ce05985d683b30bd417b87e481130824683401b9052027c00d81d90bf2022400d83090b3e0894586852f000600b42c086371d2a01aa112c09f07aa006c70c82250537119c1f686688367017423381b281d700b431b80ea846300b42ab40898bf2027c00d8e190112015c395802d0a4e07445a6891100da2a4456f4089813e022400d83d5055102262fc801b00ae02243a68acc82571cac0168593040e0e6456e8a6900da2b4c5194089844a027c1ea808900363864293830900ae02440cf8231025601b42c982070732136422786650ade15ec57085d705361a02118c6370e0e103c25e8231089d0a6e1fe833d05361ba42188ae085370cd457085ab13190a363438adc844b027c1128e1907aa0a6a112c09f08ce006e04f8197003505be2ca8bb102de294210fc4c9143a19320cbc05d179611ac6048b6881cb089412f8220803703942938309013e02440cf81ad037e06f40e8805d005a2e8c119863701d6081c1cc8add028a1a1c22c833b07060dac00d4145847a12542ab8d2e81d727e44e48ac5051a03aa095c5d3163e204c4f2807311b104162ab8d3281d727e416f890081cb386404fc12b0562027a059c693032d027e04f805710521034095809f0166024418480e5005a18dc07581150432060c31340eb805a2e8c293843301d5039604f80b301220c24228802d085e18dc2f2811504322bf2059c40d012206fc059812b033e03941848105022a08640038145031b0afc3ae4145861206546a382d50951041609580b30a4e10cc16a816d01d72a3c534849f105d002e6cb8d471a3636340058d7e81cb149c18087030c6e13cc45482cc816704ac04881bf033e0c2404f845101d602cc06dc02d0a8e2d346cc8105196101b60368b768167074429383010e0618dc383840f0b46199414e82c5042217242ba80b2813f04ac04881bd074a027a061c1890e3e1e343db879b0f622e2421a84f6813f02440df809f036e0c2420d80e5043e11143b4876f049e0c943a389070f81027e04881bd02560e9404f80c3012204ac0db81ad04660c2460481bd0312036c040814508aa086438f8cdd191e312c66d823b16f1051629384df08663024180872b08ed036e0df8c09036e067c06d40e5831212da06dc5470e56149c1848189092a12241ac80db028a2a3412c843d01c9051629387030e0e0b0c25e850f089d027e0618c09012206f409585af03ae198c32a8e2b073611ec39581b70a4e0c240df85d9086606f40cf81890b3e02c40c6809f0976036c22a8e9504320ab42138491073e164c11782070cee0e641c9868f11be) (ReplayFast.packedGroup 6 0xdda03bc0bd00ee041a041c6230b22081c1cc82d50c9e1dec59a878c80ef0ad4003812280d7000c3ce806b0c9601dc03fc04f1c5501de00180910022067c03b8082801f116c007400b8906002a03bce1900d501d603f85d680d7000c3ce800300ea02440cf8e2b016201dc00880d5010a1bb4330800900d501de0018091033e38ac058801100ed021637e8ac280ef01dc0f6806a810701dc0f682a70bae168c3d9407780ee15bc2b685a30d6a113a03bc5c10d261bb4361807680ff168c2d282d50f2501de17c81ed15f21ad203ac003012238ac058819f00221f9c035c0b30396027a030c37f076d002e1a7800a80b7209c01a8b0b1569013e041847a809b0bd45484049868a1282023c7c7105e24440bc8374806b0bdc413402b85ea012200dc1b30535006600c810901fa31b200ccc7301ee323a007c1830971002e58d810c8007006c00184810016003c47f8a9b0235003e001859f001600b42f683090122003c58685830caa18dc035821915f5003e715800b012206f400c800f0006015c2dd81bf0036192c2cf802d0c6e067c18480b10056086457e85db0a7e181c6fd837d005f10cc1b4402b80d6181c1c08dfb135e0e1200cc7870015003e001800b1422000c00d8451012206fc2e2845303a200b40db819f1c5603ac0588a6900320fac29f819f06d60df419d800f080d00665508a13127618f2007c6a3053a0a32005c01b001e38ac048800b1c5a06fc0018057005a1f1c5a685470e76006200fc36b08a2096a00cc06d0032341a007c01b0a7e000c00d862d001e00b400180570c6e0c240058547169a31fc3e380f71961003e00d802d0006015c31b864b003e0c2400580c90056186401a800f0f6a00bc095400f805a2d342a38cb101b6003c07e837b19e2367c6c98d7902b2286c1d58c62805700b402b863706122d342a3804e801f32c40808c3e8017006c005800f0a7d002e00d853f06da000c31c801b005a024471580d7005638b4026804703ce18dc18487c7031a1274005404d9052006c04880030c7238b471585f901ae00b431b83090b3e0134003837b0a0e087429d83891222074417a84b101d50136240806b0f8e115425786e71525011e10a82630a0d00be175876c8057006c0488e2b037a030429f837105dd000e00d80031052008a00cc0fd1991002618286bd10dd000e00d853f0012085c004802b0036000c325802f0032156c26f8c09086611ac0488e2b0162067c02d8309003e08cc0b7872b008e1194026833d025d01360b58a7c808f1cac03b402b868e105a00cc01b0612000c00f8233005e00ac395802d0c9605bc566804706760ca419383431d2e013456b84bd0032084414e8413072613b46bd8d2918ae148c11f8908809b0c24082404985d6235a023c01b00060024016864b159a0c24017801f046600ac18d81f1008e14bc339855f07be086412f832f009a134456b4047861205bc566872b141229a400c822d1d4a011c19e82311a4d011e4c688dd120e28aa015c02d0c9629241b680610a0e0244716800701de11b4015402f8036000c004872b005a192c31b848f0bf2156c26f8c0908660f2c0488e2b07d2067c058805b0c1500ae08a849b0f7d006617a8910801300241a180030012006c01a80b5005e01d403f8019008e2b2a00cc00300121cac00d8035016a0c243258b1500ea05bc017807f003a084414e822d0c0200b45a68c09090e012400c8091033e0214015838d1be90216050866515a101261d18495010a36046cd8d751a5e0c74276868508ea2a745418ab10092372a042c11f041214f43c4407f816a0c246cf807f04b212546ce407f805a0c24604808480eb006c3258009006a00bc395802d0c6e123c60483cb00fe01d400e828b02d501d600d864b091e000c004802d0c6e00bc01a80b518120f2c1f4807f0e0e16a43818593097a2c5404983610122067c03a84bd09f20a6420840938c96123c0168637016a30241e583e90e0e16a43818593097a2c5404980758a1e01d43958259092a35042df82a10af9024e60483cb1b8636a4235841b199203f42108d07095a3712042cb4d162a0412038ca61027a27aa023c323158d00d60db8164805f0024001801b09920d0c1b6814316a20182004c829003e00241938333183600bc1b5801b00060064038872b0c960c24119816f008e07b45658aab14420f64042802b070e00d46b983a918b5021605086bb0c7d011e184800906660c9c60d801f005e0dac00d8003003201c4325823302de024c048819f005638b471580b10132011c3958085067a10a4103867f0136143c514409b941a197c55d4099893632ac56d850f013500ae0f88379093209646c48d8f1b3a30f46ba854b0055024e395864b0612367c00e8211053a02440cf837680e3006c325848f079601fc414864b0e5601c203fc4391c5a106a038c28b013100be1b68008803b0be40c5853d0d690026414801b000600bc07981411812007400f86f50676192c0498309046603940488e2d1c56067c058800902de05141c28219008e2b2c555807f01420c8c6c985511a99011e3958071053a052c108804705f101c61c98687097a01c4556414b8142062c26c41459b2e3664655849b1afe13b404d4009891e0f2c20d84390011039600e801f005e1bd4119801b000603cc0a08c090676192c184872b0866)))) (q (q (ReplayFast.packedGroup 6 0x266e9883c800b145c4114003800a1e740014005800a00242d88e25000a115c004c0050b3e00242ea8091000616cc005853f1bf600ca005c07f001300142fc80150b3e002424380031052192c32d85b31c56024405880c112be0ad410a853f171e38942a385e10bb210cc0538563077e0564005872b003a08940b5860b07d629b2005c495011209646b683171a09002600285f9002a000c414865b0b66149c004800b145a2e3c7138495031202441568071042a01ac12c86970185002e0018bdf0009002602b8005802a002400288290bf2002c0348acc801701fc002c0150b3e002c00780031c5a02442dc81ad0036001427e401b8122067c00d85f9105200240e8802b02da01b410383af07320fe4017400f803600540058009000620a47168e2b0bf20244058819f008a01f4297809107ea003c71a404595be00bc2ab8ad715f21b2c1858415122100be4fc8ac112022b1413c80e88037192c005c0030946006c00588290a4e00240b680151c5602c404881bf03a2284403a8207045a19fc300802f008a0fdc020401b90520124005400f842a095a005c0031052149c004816d0a8e2d3400585b9012a003c0238091033e06fc040400f8036002e00488290a4e002c048819f037e0212005c00b012206b40cf801501260364068848300122d342a38829013217840078b4d0a8e149c24a823d1826020a04cc009027e17bc24a823d182a1432049c1bf0269002e41485270012041c0cf81bf001602160e8808382da02061038399159a01b41fc83ae8017002c00a40498c2e0052022c8171032197c40e4041947e290c0fb8a4c805f27ac4f7865f13ed006e27780158b3e005401785d5012238ac325853f037e006c00185b3008a00ce19885b307f60ad200dc015005e38ac04881bf105214fc32585d50b3e000c00d85b9008a0cc4011845106f9006e004802f105202440df80151c5602c40cf8e2d0c9617542cf88ff08f6008c0ab804100360d8c2f6835280372e8c0e8801b01ea173408182f504220a7457c8acc803700cc17a801b121900ce0e883f70422296c529895114c900be001802f0b6638942cf8015000617e4715864b012200bc22b85b3056a001c5c785d9008a181c1c0402f90520054048819f1c5602c42fc864b00120124017853f06d62a5401940498012000c41480150bf2192c048808100922da40038219055e09bc2af4049833e0122040c015001217e43258e2b016202440cf802e809300ac0244033805600ca03ec16d005603bc1fb8a6880ef2f8c1878bce809307440b68048802b000c00a85b903ca01c615a8002808f16540388bc2802b000c2cf8e2b008e17e42d98077171e28b42ec833f002a259a03bc00317be011e71580b1001201dc048819f037e011c33483c2808f20a403b8091037e00240234077801220a47158a3b0162034406c807680671cac566859300650126108829d00922b3203bc091035a04fc0c48160809f164c271404980620eec57c8ad9145e0524532404194a6287c53d87b5158a2b0454b838b0d6e1304351869d0556180423c8b7117ed00ce705803187261a1c25e8ace803f0bdc17588108037237448288e900662402004c8290bf201040048003003616e41838b988013006c71580090c96013a004c003003638ac23d80b1003e00442de80311c5a23fc01181570bda265c1a980d50092021430280088063000c00f801b012238ac23d81bd0c1a0e6a002c52f06860dac1ef80050bb21c3200dc01b0946000a00dc01f003601dc2de803100ea19a427940758866139c0774031803e006c508801b003e00c42978003002216f42368c0b00ea38ac06087a106860df447383de80eb149c03a4031800638b429380110e56012200dc0030036192c018801f0a4e386404180811c5628ec395801100fa1644108829d012501f60c4807d189e0b543384093802202440cf85cb0cca1ee42238aac810711f421740819c32192c008818908961c7c67f4031803e006c15280030036020421983e30e56192c29380110062020c25e8091033e113a040c0030102006c325852700220244186812d00e9020670c801b8006128c048819f0006004400d8e2d09e60374395804903da012e2e086ed0cc21b0c2fb866514fe288c5b98a568037006c00180110122067c29380dd00960ef42e584728037000c0088091033e1cac2938081037a006a040c0dd0b22175c108854d053a172c3328a7f05c22ab2025c72b009501de325861680d70e440c78418809303742eb401f8006007c024806b012238ac0d680c50b72167c2508077038a064433e407787e216e4219859f023a17740404049812206b400f8e2b0092007c04881bd035a374c035843300ee197425340838c6a18ca03bc003003e01ac21983e2803f000c3ce806b0866000c2cf807709e616e400f85d509ea1e846fd808186620df200fc00300d601dc27980810106024c00f85428127000c008806b00ee02440cf8092803f007c29f40938c46199416a86c30f821d1c3e286df02d1020e1cb80110e56020a040c003002201ac03b8091033e193c293872b0b96113c25e82d50f7101de716807f00060f5403584330b3e02042dc861d0d7e01dc0f080f90042391c1984081800600440358e2d07ce149c2198091033e024c1ea8e2d05ba02041a1834d06f9024e39585911c16) (q (ReplayFast.packedGroup 6 0x24f2030c2850dde067c2c9809b0105016e010865b002e2af400b80090042000c32d807b0f3a018402d897680c3017432d833b067a018429780e5127a239c1dc851906e5018600b8a3280b7164c5478911086a06940414021802e00840018b2f00970bcc4bb4021965e01bc19d802108b21852010c009004201bc3ce8003002e016c057807b009625845578a750a1e0fa42d48ba3097a035a025c05b01e2005c0308ba30676000c0f880170b260a7c41280b30e160b5c384804b129a1fd41c785df09b60f5c1ed848d1d2102ce2c9824b05b212f4287844f002e0a5432f8a8e815f005c001879d00b62e8c2c9820707322b5c3248af881470fa436c816a811f0fa4322882e80df2cbc0048003002e023c037879d00e603b436482d90c76027603882f3009620244a6408f802e2af4004805b002e1e74047863b002e2b5c07680e70d9215d416c8401013710d4547408f94b6039c2e88a42810704bc2b985750dba0e4a040c4bd0b26104c35486c90aea2d5a02dc01715bd00860048b2f00b6005c010407b802e29a202dc017165e1e74001805b00de01cc28780ed0d861b7c179831512c21564499407385e625aa038c2f3128101be179897280b72cbc3ce805b002e01845d180e680c3005c56b405b802e2cbc56f404b92c22c0c4a04031886a29a2010ca33067a29a2004c0210062017400480cf013a01ea018c0210012033c02e807b03c2088c01080170012033c03d81e1010211a400188b90b262e8c1088261053a256418f825d0c3e067419d819f0061002622e847d026620f402e83550012078404d89588043018403780bf08c2008414286ef00e6023a010c04b00c2028c2308e27002e01bc06780bf0042000c5af879d01622d3402d8b2b044e04dc56e405b8b262e8c1168601169a016c03881308043036c3ab836b004101c60418070813b06ac5d2408387162aa202dc16d1406016a030c06108c201741a7838680e3283c50b89e3102a07dc509406188c6005c02580030cf601bc0588071147601842c98211053a01742308083033e0e1c19d80308107118425581fd00e70d1430a406180c220bc55e8977122228cc0cf817d00e501c605f80cf00ba11842db8b850166240c15d8495047a000404e838680c320bc4bb8911016a28ca025c3ad0096374c1aa8bee809707845354017802e01a4025404985aa0b4c024404b88de005e31d8016807b16e43cf84590176031c01087eb06d610b200bc04b002e01ac01e804b000638b416985f500221eac45340178096121400b404b80c2012c1698011007a01c4165828301850186165808100ba012c00b80af133a119c23f82cb00ea004407a86ed0d8625c437d833b00c20b9404140af8096004401e859301e603d4376807d0ef9020602e83c501c1012e01e804b0cf6005c00885bd010213ec2d284610c220d3c1c38e95022e029c21d884501f617846fc4081807a012c33d80170022118402e83491c6207844ac82610436067c075404b8846005e01e8011002e012c7168039033e03e403585f70606229a025c011002e00f404080f50dda0b2c4a180af0fee2bd200bce19009611f422e803d099e00e400b84ff00f6066c06586d10cd1032e02584cf007a032c01c867b0022042407480b10072067c33d859300fa0364103844f099a15ec25e829711661fc428f8968819711f40c080cb0216049a074c039033e03a40b3404b9c32012c01e84cf007204262db8795002d012e025819f0071012e01c8461007a133c00b805d0096048a04dc2610445012e008803d0162032c33d88a70c1212f4332844f0d9615dc1908297013500f60848069007a04240488e2b0086167c00880bd07a218ec083804a81f3000c07c410788fe119c1a1810d020d012e00881091c56024431d83d1017a047401e819f0086167c233804b021b16dc15d836d05fa04343a7411d807a042404881b11c56010c09f411b8b6e0bf201ec10900d2042471580d10162000c008863b007904360038054821311bc2a7805d03ca09fc111410783ea004a03dc47d00f504160f281e282031bbc07ec2610c39012e03580dd009501ae169806a807b00f407cc5a505a6220201ec03d01ef1704376866104ee0b4c43b40f585962ce2071c2cb01c503ce16581b880f7374c03d40a38a6e120c1a7805d08c2184408e80a3017e16341ad808f03c2086c47883c081d7172c5bd40e9867601f426c40e5894a0f7a06bc0d70dd1038e49f84371295011e16a804681b7078435f40d9859624d206bc291089d026e3b8843b129d01ce039809a81ab12f41cc83e103e61992061c1a1114d02d60d286ac816707a44ef40af848e250c19e8934814f302c2eb40a387e60a22050c0a3015d027e1b783c681370bec0e3409985ee2c2a04ac439093d024e178835681131bec2858ad0810b0b2c3a84039812211bc016803900ba0794110408393d201fa040c2cb133901b62c8806d0dda17042b68bdc80db1984036407f8bae01f62e78b7a80eb16942d18612807b0b4c01e40718afe10dc27d406d856608ba035c00310ee10dc4404069800618a2024c72504861c9a023c2d30e51011613d8270806700cc28b8a2f00e62432019ca2700e62412017c7cf10ce01cc41c401d86ca1b1200dc5910d61005600181ef0121003e0078726801706d4005400f886e1c92005c5ff01c5) (ReplayFast.packedGroup 6 0x186402282870162192c00f8547169a007400186d30b66019c45082011a2d00765d1802b008d00160048027000a007406e8011016201ac00180f6803b0024002802701a201a2002c03b0012008c01a81c9033e009c02d861900060764002800b018a02f40498ba30039001600480230c3200d401d830d033e016c0018287008a151c5a68ba300e62f5c629803d005e00cc00240398a2e228200ec01d008202cc16885950071011e02383f70081011e5d183f710e900ee01183510a661a6c0c940398e3a09d4124403581220022013ce2b0011008e004805b00060086000889305a6013a00dc0030002016c00bc04711220b443da40098012019403740098946006c0048171002d006e004865b0045002600480170042006c08786688043005c00d8535021e06ec004802100ba009c4f881c1007227d437784bb04e600ec2198adf0de200d45078a87129a29d454083d90b9e14f417986028077049409180bb030900d63788a6912ee2b9c5d1804b0145008e000888e80432cbc004401b80120004597888e8013005c00481bb0209005e0118035002e008425180178046153c01a860d006a005c233805d00da006c0c086f30681006e0118035002e01b43ce8063002200ec23380750cf6029c071808700ba01f45cb84370a8e0ec45bd817b0036350c634823b11b501b600089250045018e01a8017004600440008565083e0774522833b069e0f7421b806c8047008c00b806308d2056a031c95f05d100f6486882b049228ba018c16b0f21008e2518023002e257c4bb4023802e008c4af803500620c4c547856500ba119c53483e9122220bc51980b7070e0cec3508177024900d600b895f096500c6011803b002d008e000801700ae2b32010c4590e8200e200bc05b02b6008401180170bfa021200bc0210062008c04280270f3a00440798425002e01fa011c05b006200f429687f30046008400880350f3a03744a781af087601fa01ec02100220b2c46d81af12ea1e7413c860915fe25c429e801a806b0b2c010403180420004492402180b62af4018802100b600d429687f3004712cc01186c6806b00c402d800112ca1c0406d845903a60402018c05b12ee00842cb805b00c614b445c84b3004e1e745d18a8f14d22b9c21a8292804300842fe806e804700f40c2402180b625dc3ce805b151e018c2cb806f004e016c45c8ba3006a008c018802080df016c2594035969a2b742ab803515ad018e02d804f80022b3201ac4c1069500860478a68802f16942d18a708013191c000c63b0a82000402780090bda14c4702400980b6005c03780090002026c03d804f174638ac06880bd03860f440cf8e2d0b3e133c4468b4d020e018c010803505ee0f944154063899e2234031404f80f601bc04d8e2d0002016c0048017099e073c04180cd01a2013c71e84cf140a0d7c1b9846706f9018e26c844f097a2b8200ec72d003a1f3a027c88d003d0106168878a804302d404e401f808a0a1c039401d90fe025443a40018c7601bc0578091033e38ac058805b0b3e002400b80710b6e000471683d101a213244508ba315ba125411e801d0426083c00f85d516560cc412e874f000e30e200fc4bf0bd6164c00f822d040e013c300867f0676010420184330501007626480630baa2cac1988227170e0072000c07100de02bc04881b1038638ac02d859f0012005c5d08007000211b407788a1011a0084109820f186e094460c80ab04fa2cb408d40ab83120e6c61681131852051c38e402180b6005c03780af1c5602440d8807100420006325800080e3016c004801700e201bc048819f00b6005c0558e2d15ba172c17b882e8157016c00b8021001201bc048805b002e192c5d180ab016a0b4417b871c816b0bdc3e740ab9142067c05540b385a21de2057c0af00f60024267801700b601bc03885b7056a05d40218e2a8127024c41c40af80f6067c02d801700de026c71681d90b96016c00b8adc8157113c25e82d10f75027612288968137016c004801711420b443e3409385a21d12044c89d05a21f0a000c0911742001c2cf84a1092a08f4000852880c717ac11e859300c620ba039c54700e5020e715806e80f702440374073969a35ba020c817008227aa010c0ef08da0082038c8a10a262b5a037c05b0012056a031ca0901262aa2030c43510ed016e2d986d2807f16cc05c85d9012238ac2cc8b2d0a56163c15a832b06da0fea009c0911c56034c0ba82b48013005c00180130012196c025400980260024001805b00de00fa02dc01300c2018c3ce800312e200244f4875900b6143c29e83150aaa1b7c36181d501121be419d838902aa24d41c586b280c70bcc00940618026000c0d74021892a08f46e0401380263024009805700e2004c32d800900060084713843300e6016c219806f00c2143c164817f092a018c60784f680e7016c25e85930eb21e6c2d480a30ba21e92038c0130012000c713845f16b101be164897480c30b244b1405b8f7a0b244b640218b661e52009c009000612ca004c0090f3a1a42004c0090006005c010865b00b622e403882850f3a1bbc31d8073033e12f4030833b067a004c45240618ad6027202dc0090006016c2dc80db0f3e116401e80fd0dde02ac215405b8042196c004801700b61e745348abd00c20cec19e8a3300272adc2f1801311ce))) (q (q (ReplayFast.packedGroup 5 0x2182003c0010ed1001600c8005000e007c2e18be51a36003c61d8021001a04546a380110039008600c801f0b8600140078c3b000e33ac088801d01920654391400f8032007c2e18005000e135c6758195001e1c8c064801d800a001c00c801f0b86346c0108c3b09ae00740ca8cab0f96194c66986a5040609346964021800a001c00c801f0b86346c0108d47001a1132010c019003e170c0588005000e09cc01081770a4a06546558cd307921f2c0fd83191c1a19dc3078395004a053a010c0510042049415b4021803e00642e18005051e001c68d8ceb00423174012860f04ce065416b40219d3638f4687823501fe00a2006c0970a4a32ac0068cd2803b001400e40118192004426f8287030e08e41298090803f0014003801f09ae008468d82011b2d0086003831119b2080467f401f800e007c10081ff1885007e61a82131a41006600280a504ba001400380191a8e34541518861000a001c71581a3003b135c2264019800a0b9c0948e2b0162001c00c81f9061e01dc2268317062a2f8439d8195029a1f2a00cc005000e0c3c68d4005800e0c24002801903b6083c1008d148037276c4e8853d13ad00660a98e2b003238b470c80b10c421f440e6887711421654184847b025202b40b580991102114c44540198612054c04880051c56010c003805f0012044c0d1872e800b0974002400784d6006c048801b0032097c0038265003e08dc00e82551be9007e00380590b85007641882b91065006e00c81d703dd0066003802d1141001e12f80190036001c10582051acd001e0038d0b041e344a00dcc37041e310a00cc20d0426097c6b340179bda037a009c1630271004600082e2801f05dc078805f006e0062005c001005900260a8847a800b098405240018c76001400580010fda00242ec89a704c21902004c0050002002400587ed179a014c715400b804e002400180010c320a1c00285b717420244003800f0bb2015403c80b90015003e2db84c30b3e07ac5e681a7059e014c04f83808017004402240018012000c010800117960012000c009001600142db80030026000401f8016801700040048003002e00142db80270162003c3a1896711263894054843308f6102c045800a801f00140048ba103d6000400180170b3e128429485d903bd002e1688030800b002c0048003000a38b4325801b05a60b54007401b9c5a000c71586d300221684058864b0b821bb43308048801700240028e2d012238ac06080430036002c0048003000a38b436985b3003618643258089003a040c01c8b4d008a0a1c2a38bd71746024c0268088803b002400180051c5a38ac36985b30036) (ReplayFast.packedGroup 4 0x9a006c00b012238ac02182ff014a066417380a9001a1bd42ff83ef1be9003617f80a504ca0044009800f0019004600582ff1792075c052800309be0994014801b032a003c00b88930a1e000c0088ab1087a10d43978e1910e1009e2b0800f004d00a602b800a804f000c44080030916222a00dc01b10b2273c28e89c28037006c28b8513138d006e44f850f10ad001600180048033008c00d40178006227a005c0190016000c00b4021801e170a00dc0210eb1005e00788a08023005c00180111291005e007887a8023000415c89a4801f0af400782d30021003e003800f000211ac26f89da801f005c000800f131e1da423580270036272a013c35112f61614712401b80360004013800f0ed22f2c4e885171c32267c2ca802b04821b7c3708b2501a9006e0008549001e1da45e5801a802f001c0008027002e38645e58029005a00bc0588e1c805f00044cf89d113960cf4040402d804e0004015c2f71c42201a014c51d0a2e270a00bc0270142001c23580911bea38940e485e10b0a38ac7168193017a0d1c00b4027858e00044934025804e00944ad40278002000c44282bd136d009600089f280470afc00740218572001a00fc46b10c20afc397401d8002054a00cc0010b59004600089dc800f001c007c00105920b44493800d8006)) (q (ReplayFast.packedGroup 3 0x3c001801e800b00141848e2b0122003c00180070e5e00243458112800f0034002c00b0006003c011872f000a2f2c00a40058016000c00780230e5e001c0088017000a05dc001800f00461cbc0148012800b0014715401788d632aa002c0170022001c6478003001e008c3978e19023200140308880802f000c00780291115004e21981210192222c001817d0fa10046001800f10c2002c0088003001e008c397846b032900460018029001e008c3978e190022124c2b0841d110100464298855086a2142006c00b061238ac23d8e21017a04ea003c0010006008400582ff014a0994006846b08ae00940038029092a) (ReplayFast.packedGroup 0 0x18001032e002a000c0010031000e00e80018002002c60480050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25559 : (runProg 6 (evenMask 217) (s25559,get4 s25559 0) p25559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h63 h64 h69 h75 h87 h89 h94 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s25559 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4960,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z979 28),(R Z5581 u117 117),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2157 u46 46),Z6664,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3333⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5164 u63 63) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 Z1212 87),Z5809,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u126 Z2390 126),(R Z7156 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3633⟩,⟨⟨(R u28 Z554 28),Z5301,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 Z1554 32),Z6004,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2659,Z7485,Z2659,Z2659⟩,Z3877⟩,⟨⟨Z797,Z5428,Z797,Z797⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6315,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u121 Z2950 121),Z7779,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4861⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5046 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5742 u63 63) u127 127),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2207,(R Z6755 u75 75),Z2207,Z2207⟩,Z3385⟩,⟨⟨Z387,(R (R Z5192 u63 63) u127 127),Z387,Z387⟩,⟨(R u28 Z1342 28),(R (R Z5833 u109 109) u117 117),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2461,(R (R Z7236 u75 75) u116 116),Z2461,Z2461⟩,Z3710⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R Z5323 u117 117),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u1 Z1668 1),Z6068,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2684,(R Z7628 u116 116),Z2684,Z2684⟩,Z4752⟩,⟨⟨Z877,Z5474,Z877,Z877⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6424,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨Z3018,Z7819,Z3018,Z3018⟩,(R Z4880 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5078,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1087,(R (R Z5760 u63 63) u127 127),Z1087,Z1087⟩,⟨Z2254,Z6878,Z2254,Z2254⟩,Z3458⟩,⟨⟨Z472,(R Z5218 u117 117),Z472,Z472⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5855,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u57 Z2518 57),(R Z7287 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5380,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R Z1735 u36 36),Z6168,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2849 u23 23) u63 63),Z7686,(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩,(R Z4780 u117 117)⟩,⟨⟨Z906,(R (R Z5493 u63 63) u127 127),Z906,Z906⟩,⟨(R Z1976 u104 104),(R Z6488 u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z3092 u64 64),(R Z7849 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R (R Z4900 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5101 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5784 u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u100 Z2283 100),(R Z7007 u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3546⟩,⟨⟨Z496,Z5268,Z496,Z496⟩,⟨Z1470,(R Z5886 u75 75),Z1470,Z1470⟩,⟨(R Z2608 u116 116),Z7440,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3828⟩,⟨⟨(R Z704 u94 94),Z5401,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1765,Z6248,Z1765,Z1765⟩,⟨(R Z2928 u104 104),(R (R Z7725 u104 104) u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩,Z4807⟩,⟨⟨Z945,(R Z5538 u117 117),Z945,Z945⟩,⟨Z2054,Z6585,Z2054,Z2054⟩,(R u126 Z3201 126),(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4968,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z984 28),(R (R Z5586 u63 63) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2162 u46 46),(R Z6688 u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3351⟩,⟨⟨(R Z298 u69 69),Z5176,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1239 57),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2401,(R Z7168 u116 116),Z2401,Z2401⟩,Z3647⟩,⟨⟨(R u28 Z558 28),(R Z5308 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6020,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R Z2663 u116 116),Z7492,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4305⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5458,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1871,Z6339,Z1871,Z1871⟩,⟨(R u121 Z2958 121),Z7784,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4865⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z5746 u63 63) u127 127),Z1032,Z1032⟩,⟨(R Z2237 u75 75),Z6775,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3413⟩,⟨⟨(R u65 Z418 65),Z5198,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1352,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1352,Z1352⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7260 u75 75) u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3733⟩,⟨⟨Z599,Z5330,Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z6095 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2741 u54 54),Z7653,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z4762⟩,⟨⟨Z885,Z5478,Z885,Z885⟩,⟨Z1931,Z6440,Z1931,Z1931⟩,⟨(R u57 Z3032 57),(R Z7832 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5086,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u54 54),Z5769,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2269,Z6928,Z2269,Z2269⟩,Z3501⟩,⟨⟨Z478,Z5224,Z478,Z478⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5860,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u121 Z2547 121),(R (R Z7292 u75 75) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3782⟩,⟨⟨Z657,Z5385,Z657,Z657⟩,⟨Z1743,(R Z6180 u75 75),Z1743,Z1743⟩,⟨Z2878,Z7702,Z2878,Z2878⟩,Z4788⟩,⟨⟨Z910,Z5497,Z910,Z910⟩,⟨(R u7 Z1987 7),Z6508,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3121 u92 92) u116 116),Z4904⟩⟩,⟨⟨⟨Z247,(R (R Z5147 u63 63) u127 127),Z247,Z247⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5788 u63 63) u127 127),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2287,(R Z7036 u116 116),Z2287,Z2287⟩,Z3585⟩,⟨⟨Z515,Z5275,Z515,Z515⟩,⟨(R (R Z1498 u89 89) u94 94),Z5926,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2613,(R Z7456 u104 104),Z2613,Z2613⟩,Z3837⟩,⟨⟨(R u7 Z714 7),Z5409,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,Z6268,Z1791,Z1791⟩,⟨(R u57 Z2935 57),Z7729,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z952,(R Z5547 u117 117),Z952,Z952⟩,⟨(R u57 Z2086 57),(R Z6596 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3301 126),Z4937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4977,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,(R (R Z5724 u63 63) u127 127),Z989,Z989⟩,⟨Z2183,(R Z6704 u116 116),Z2183,Z2183⟩,Z3357⟩,⟨⟨(R u7 Z337 7),Z5181,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1290 28),(R (R Z5819 u109 109) u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2427 u63 63),(R Z7198 u75 75),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3675⟩,⟨⟨(R u28 Z563 28),(R (R Z5312 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6036 u75 75),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2668,(R Z7537 u116 116),Z2668,Z2668⟩,Z4603⟩,⟨⟨(R u1 Z823 1),Z5464,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z6356,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7789 u104 104) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4870⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5057,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1051 87),(R (R Z5751 u63 63) u127 127),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R Z2241 u75 75),(R Z6791 u116 116),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3428⟩,⟨⟨Z440,Z5202,Z440,Z440⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R Z5846 u63 63) u127 127),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R Z2501 u104 104),(R Z7264 u75 75),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3739⟩,⟨⟨Z621,Z5364,Z621,Z621⟩,⟨(R u65 Z1700 65),Z6120,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2813 126),(R Z7658 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4768⟩,⟨⟨Z895,(R Z5482 u109 109),Z895,Z895⟩,⟨Z1956,Z6457,Z1956,Z1956⟩,⟨(R u121 Z3047 121),Z7837,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4888 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z5092,Z141,Z141⟩,⟨Z1114,(R Z5775 u117 117),Z1114,Z1114⟩,⟨(R u100 Z2273 100),(R Z6987 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3519⟩,⟨⟨Z482,Z5230,Z482,Z482⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2576,Z7362,Z2576,Z2576⟩,Z3801⟩,⟨⟨Z679,(R Z5390 u109 109),Z679,Z679⟩,⟨(R u100 Z1750 100),(R Z6200 u75 75),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2897,(R Z7713 u104 104),Z2897,Z2897⟩,Z4792⟩,⟨⟨Z914,(R (R Z5502 u63 63) u127 127),Z914,Z914⟩,⟨(R u7 Z1995 7),Z6520,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4920 u63 63) u127 127)⟩⟩,⟨⟨⟨Z265,Z5152,Z265,Z265⟩,⟨(R u87 Z1177 87),Z5797,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2308,Z7064,Z2308,Z2308⟩,Z3596⟩,⟨⟨Z546,(R (R Z5284 u63 63) u127 127),Z546,Z546⟩,⟨(R u62 Z1510 62),Z5960,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2623,Z7460,Z2623,Z2623⟩,Z3861⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,Z6284,Z1805,Z1805⟩,⟨(R u57 Z2940 57),Z7769,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4849⟩,⟨⟨Z970,(R (R Z5558 u63 63) u127 127),Z970,Z970⟩,⟨(R u121 Z2112 121),Z6620,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3317,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5027,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,(R (R Z5737 u63 63) u127 127),Z1008,Z1008⟩,⟨Z2188,Z6727,Z2188,Z2188⟩,Z3378⟩,⟨⟨(R u7 Z341 7),(R (R Z5186 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z7223 u75 75),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3691⟩,⟨⟨Z585,(R Z5319 u109 109),Z585,Z585⟩,⟨(R (R u32 Z1630 32) u64 64),Z6052,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2675,Z7597,Z2675,Z2675⟩,Z4742⟩,⟨⟨(R u65 Z843 65),(R Z5469 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),Z6404,(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7793,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5071,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1078,Z5756,Z1078,Z1078⟩,⟨Z2246,Z6836,Z2246,Z2246⟩,Z3451⟩,⟨⟨Z461,Z5206,Z461,Z461⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5850,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2506 u104 104),(R Z7279 u75 75),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3759⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5375,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1706,Z6144,Z1706,Z1706⟩,⟨(R Z2821 u117 117),Z7674,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4775⟩,⟨⟨Z902,Z5488,Z902,Z902⟩,⟨(R Z1972 u104 104),Z6472,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z3060 121),(R (R Z7844 u104 104) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4894 u117 117)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5097,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1127 u94 94),Z5780,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2277 100),Z7003,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3530⟩,⟨⟨Z486,(R (R Z5234 u63 63) u127 127),Z486,Z486⟩,⟨Z1450,(R Z5869 u117 117),Z1450,Z1450⟩,⟨(R Z2586 u54 54),Z7419,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3808⟩,⟨⟨Z689,(R Z5395 u109 109),Z689,Z689⟩,⟨Z1755,(R Z6220 u75 75),Z1755,Z1755⟩,⟨(R (R Z2904 u54 54) u64 64),Z7719,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R Z938 u23 23),Z5506,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2044,Z6532,Z2044,Z2044⟩,(R u126 Z3195 126),Z4926⟩⟩,⟨⟨⟨Z270,Z5158,Z270,Z270⟩,⟨(R u32 Z1197 32),(R Z5803 u117 117),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2318 u46 46),(R Z7123 u104 104),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3616⟩,⟨⟨Z550,(R (R (R Z5291 u63 63) u109 109) u127 127),Z550,Z550⟩,⟨(R u62 Z1518 62),Z5980,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2634,(R (R Z7481 u104 104) u116 116),Z2634,Z2634⟩,Z3873⟩,⟨⟨(R u32 Z770 32),Z5420,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1853 100),Z6300,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2945 57),Z7775,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4857⟩,⟨⟨(R u28 Z975 28),Z5575,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 Z2125 121),Z6644,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3323,Z4952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4963,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R Z5582 u117 117),Z980,Z980⟩,⟨(R Z2159 u46 46),(R Z6668 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3335⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5165 u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 Z1215 87),(R (R Z5810 u63 63) u127 127),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u126 Z2391 126),(R (R Z7165 u104 104) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3642⟩,⟨⟨Z555,(R (R Z5302 u63 63) u127 127),Z555,Z555⟩,⟨(R u32 Z1556 32),Z6008,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2660 u116 116),(R Z7486 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3878⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),Z5429,(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6316,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u121 Z2954 121),(R Z7780 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4862⟩⟩,⟨⟨⟨Z35,Z5049,Z35,Z35⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5743 u117 117),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2212,(R Z6760 u75 75),Z2212,Z2212⟩,Z3386⟩,⟨⟨(R u1 Z389 1),Z5193,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1346 28),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2463,(R (R Z7243 u75 75) u104 104),Z2463,Z2463⟩,Z3712⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z5324,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u1 Z1672 1),Z6080,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,(R Z7638 u104 104),Z2735,Z2735⟩,Z4753⟩,⟨⟨Z879,Z5475,Z879,Z879⟩,⟨Z1924,Z6428,Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R (R Z7825 u104 104) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4881 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5079,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1098 u54 54),(R Z5766 u109 109),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2255,(R Z6879 u116 116),Z2255,Z2255⟩,Z3488⟩,⟨⟨Z473,Z5219,Z473,Z473⟩,⟨(R u28 Z1403 28),(R (R Z5856 u63 63) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u121 Z2535 121),(R (R Z7288 u75 75) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3776⟩,⟨⟨Z652,(R (R Z5381 u63 63) u127 127),Z652,Z652⟩,⟨(R u100 Z1739 100),(R Z6172 u75 75),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2850 u23 23) u63 63),(R Z7687 u116 116),(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩,Z4781⟩,⟨⟨Z907,Z5494,Z907,Z907⟩,⟨(R u7 Z1981 7),Z6489,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3118 u116 116),(R Z7851 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4901⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5111 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2284,Z7008,Z2284,Z2284⟩,Z3566⟩,⟨⟨Z499,Z5270,Z499,Z499⟩,⟨Z1472,Z5890,Z1472,Z1472⟩,⟨(R Z2610 u116 116),(R Z7442 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3829⟩,⟨⟨(R u7 Z707 7),(R (R Z5402 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1787 u36 36),Z6252,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7726 u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,(R Z4809 u117 117)⟩,⟨⟨Z947,Z5540,Z947,Z947⟩,⟨(R Z2055 u36 36),Z6587,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 Z3202 126),Z4934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4972,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z985 28),(R (R Z5716 u63 63) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2171,(R Z6695 u116 116),Z2171,Z2171⟩,Z3352⟩,⟨⟨(R u7 Z308 7),(R (R Z5177 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1242 57),Z5814,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2402,(R Z7173 u75 75),Z2402,Z2402⟩,Z3649⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z6024 u116 116),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R Z2664 u116 116),Z7518,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4307⟩,⟨⟨Z811,Z5459,Z811,Z811⟩,⟨Z1879,(R Z6343 u116 116),Z1879,Z1879⟩,⟨(R u121 Z2959 121),(R Z7785 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5054,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R Z5748 u117 117),Z1041,Z1041⟩,⟨(R Z2238 u75 75),Z6784,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3422⟩,⟨⟨(R u65 Z422 65),Z5199,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5842 u63 63) u127 127),Z1358,Z1358⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7261 u75 75),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3735⟩,⟨⟨Z609,Z5334,Z609,Z609⟩,⟨(R u65 Z1694 65),Z6100,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2744 u54 54),(R Z7655 u104 104),(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R Z4764 u117 117)⟩,⟨⟨Z891,Z5479,Z891,Z891⟩,⟨Z1937,(R Z6444 u116 116),Z1937,Z1937⟩,⟨(R u57 Z3033 57),(R Z7833 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5087 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z5771,Z1103,Z1103⟩,⟨(R u100 Z2270 100),Z6937,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3503⟩,⟨⟨Z479,Z5225,Z479,Z479⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5861 u63 63) u127 127),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u121 Z2548 121),Z7298,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3783⟩,⟨⟨Z663,Z5387,Z663,Z663⟩,⟨Z1744,(R Z6184 u75 75),Z1744,Z1744⟩,⟨Z2884,(R Z7703 u116 116),Z2884,Z2884⟩,Z4789⟩,⟨⟨Z911,(R (R Z5498 u63 63) u127 127),Z911,Z911⟩,⟨(R u7 Z1990 7),Z6512,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3123 u92 92) u116 116),Z4906⟩⟩,⟨⟨⟨Z259,Z5148,Z259,Z259⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5794 u109 109),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u100 Z2288 100),(R Z7038 u75 75),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3589⟩,⟨⟨Z517,(R (R Z5276 u63 63) u127 127),Z517,Z517⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5930,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2614,Z7457,Z2614,Z2614⟩,Z3854⟩,⟨⟨(R u7 Z716 7),Z5410,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1793 100),Z6272,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2936 57),(R Z7730 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4822 u117 117)⟩,⟨⟨Z958,Z5549,Z958,Z958⟩,⟨(R u57 Z2089 57),Z6600,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3302 126),Z4938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4978 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z990 28),(R Z5730 u109 109),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2185,Z6705,Z2185,Z2185⟩,Z3372⟩,⟨⟨(R u7 Z338 7),(R (R Z5182 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1291 28),(R Z5821 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z7199 u75 75),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3677⟩,⟨⟨(R u28 Z565 28),Z5316,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 Z1614 32),Z6041,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2670,(R Z7562 u116 116),Z2670,Z2670⟩,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u1 Z825 1),Z5466,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1894,Z6368,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7790 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4871⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5058,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5752 u63 63) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2242,Z6803,Z2242,Z2242⟩,Z3430⟩,⟨⟨Z453,Z5203,Z453,Z453⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),(R Z5847 u117 117),(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R (R Z1390 u75 75) u89 89) u92 92)⟩,⟨(R Z2502 u104 104),(R (R Z7273 u75 75) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3741⟩,⟨⟨Z623,Z5371,Z623,Z623⟩,⟨(R u65 Z1701 65),Z6124,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2815 126),Z7659,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4769⟩,⟨⟨Z897,(R (R Z5484 u109 109) u117 117),Z897,Z897⟩,⟨Z1957,Z6460,Z1957,Z1957⟩,⟨(R u121 Z3048 121),Z7839,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4889⟩⟩,⟨⟨⟨Z162,Z5093,Z162,Z162⟩,⟨Z1115,Z5777,Z1115,Z1115⟩,⟨Z2274,Z6991,Z2274,Z2274⟩,Z3521⟩,⟨⟨Z483,(R Z5231 u117 117),Z483,Z483⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5866,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R Z2581 u54 54),Z7366,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3803⟩,⟨⟨Z680,(R Z5391 u109 109),Z680,Z680⟩,⟨(R u100 Z1752 100),(R Z6208 u75 75),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7716 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4794⟩,⟨⟨Z915,(R Z5503 u117 117),Z915,Z915⟩,⟨(R u7 Z1996 7),Z6524,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z3131 57) 62),Z4921⟩⟩,⟨⟨⟨Z267,Z5154,Z267,Z267⟩,⟨Z1182,Z5799,Z1182,Z1182⟩,⟨Z2310,Z7073,Z2310,Z2310⟩,Z3610⟩,⟨⟨Z547,(R Z5285 u109 109),Z547,Z547⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5964 u75 75),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2626,Z7470,Z2626,Z2626⟩,Z3863⟩,⟨⟨(R u7 Z723 7),Z5415,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6288 u116 116),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u57 Z2942 57),(R Z7771 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4851 u109 109)⟩,⟨⟨(R u28 Z972 28),(R Z5563 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2117 121),Z6628,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318,(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5036,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1017 u92 92),Z5738,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2189,(R Z6731 u75 75),Z2189,Z2189⟩,Z3380⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5189 u63 63) u117 117) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z5830 u109 109),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z7224 u75 75),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3696⟩,⟨⟨Z587,Z5320,Z587,Z587⟩,⟨Z1659,Z6056,Z1659,Z1659⟩,⟨Z2677,Z7601,Z2677,Z2677⟩,Z4745⟩,⟨⟨(R u65 Z847 65),Z5470,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6408,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7794 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4875 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5072 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R Z5757 u117 117),Z1079,Z1079⟩,⟨Z2248,Z6852,Z2248,Z2248⟩,Z3452⟩,⟨⟨Z467,(R (R Z5207 u63 63) u127 127),Z467,Z467⟩,⟨(R u28 Z1398 28),(R (R Z5851 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2507,(R (R Z7281 u75 75) u116 116),Z2507,Z2507⟩,Z3760⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5376,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨Z2825,(R Z7676 u116 116),Z2825,Z2825⟩,(R Z4776 u109 109)⟩,⟨⟨Z903,(R Z5490 u117 117),Z903,Z903⟩,⟨(R Z1973 u104 104),(R Z6476 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z3069 u127 127),(R Z7845 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4896⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z5098 u117 117),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1128 u94 94),Z5781,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2279 100),(R Z7004 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3531⟩,⟨⟨Z488,Z5261,Z488,Z488⟩,⟨Z1459,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1459,Z1459⟩,⟨Z2596,Z7425,Z2596,Z2596⟩,Z3823⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5396 u63 63) u109 109) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1756,(R Z6224 u75 75),Z1756,Z1756⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7721 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,Z4799⟩,⟨⟨(R Z940 u23 23),(R (R Z5507 u63 63) u127 127),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2050,Z6576,Z2050,Z2050⟩,(R u126 Z3197 126),Z4927⟩⟩,⟨⟨⟨Z290,Z5160,Z290,Z290⟩,⟨(R u32 Z1200 32),Z5805,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2320 u46 46),(R Z7126 u116 116),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3619⟩,⟨⟨Z551,Z5296,Z551,Z551⟩,⟨(R u62 Z1519 62),Z5984,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2635,(R Z7482 u104 104),Z2635,Z2635⟩,Z3874⟩,⟨⟨Z771,(R Z5423 u109 109),Z771,Z771⟩,⟨(R u100 Z1859 100),Z6304,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2946 57),Z7776,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z976,(R (R Z5576 u63 63) u127 127),Z976,Z976⟩,⟨(R Z2131 u109 109),Z6652,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3325,Z4955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4964,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z981 28),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2160,Z6672,Z2160,Z2160⟩,Z3337⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5171 u63 63) u109 109) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1221,(R Z5811 u117 117),Z1221,Z1221⟩,⟨(R u126 Z2393 126),(R Z7166 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3644⟩,⟨⟨(R u28 Z556 28),Z5305,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1579 u23 23) u63 63),(R Z6012 u104 104),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R Z2661 u116 116),Z7487,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3879⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5430 u63 63) u127 127),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6328,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u121 Z2955 121),(R Z7782 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4863⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5050 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5744,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2220,(R Z6761 u75 75),Z2220,Z2220⟩,Z3388⟩,⟨⟨(R u1 Z392 1),Z5194,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1347 28),(R Z5835 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2472,(R (R Z7246 u75 75) u116 116),Z2472,Z2472⟩,Z3713⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z5325,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u1 Z1674 1),(R Z6084 u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2738,Z7639,Z2738,Z2738⟩,Z4758⟩,⟨⟨Z882,Z5476,Z882,Z882⟩,⟨Z1925,(R Z6432 u104 104),Z1925,Z1925⟩,⟨(R u57 Z3021 57),(R Z7826 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4882 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5081,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1100 u54 54),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2258,Z6897,Z2258,Z2258⟩,Z3495⟩,⟨⟨Z476,Z5220,Z476,Z476⟩,⟨(R u28 Z1404 28),(R Z5858 u117 117),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u121 Z2541 121),(R Z7289 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3778⟩,⟨⟨Z653,Z5383,Z653,Z653⟩,⟨(R u100 Z1740 100),(R Z6175 u75 75),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u87 Z2858 87),(R Z7700 u104 104),(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z4782⟩,⟨⟨Z908,(R Z5495 u117 117),Z908,Z908⟩,⟨(R u7 Z1984 7),Z6492,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7852 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,(R (R Z4902 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5114 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5786,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u100 Z2285 100),(R Z7027 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3570⟩,⟨⟨Z503,Z5271,Z503,Z503⟩,⟨(R (R Z1495 u89 89) u94 94),Z5910,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2611,Z7443,Z2611,Z2611⟩,Z3830⟩,⟨⟨(R u7 Z710 7),Z5406,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1788 u36 36),Z6260,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7727,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,Z4810⟩,⟨⟨(R u87 Z948 87),(R (R Z5541 u63 63) u127 127),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z2056 u36 36),Z6588,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u126 Z3207 126),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4973,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z987 28),Z5722,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2175,Z6700,Z2175,Z2175⟩,Z3353⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5178,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u57 Z1248 57),(R (R Z5815 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2408,(R Z7179 u75 75),Z2408,Z2408⟩,Z3651⟩,⟨⟨Z561,Z5310,Z561,Z561⟩,⟨(R u32 Z1608 32),Z6028,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2665,Z7532,Z2665,Z2665⟩,Z4313⟩,⟨⟨(R u1 Z814 1),Z5462,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,Z6348,Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z7787 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4867 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5055 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1044 u23 23),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2239 u75 75),Z6789,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3425⟩,⟨⟨(R u65 Z431 65),(R Z5200 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,(R Z5843 u117 117),Z1359,Z1359⟩,⟨Z2487,(R Z7262 u75 75),Z2487,Z2487⟩,Z3737⟩,⟨⟨Z615,(R Z5336 u117 117),Z615,Z615⟩,⟨(R u65 Z1695 65),(R Z6104 u75 75),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2809 126),Z7656,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4766⟩,⟨⟨Z892,(R (R Z5480 u63 63) u127 127),Z892,Z892⟩,⟨(R (R Z1945 u46 46) u54 54),Z6448,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3034 57),(R (R Z7835 u104 104) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5088,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5772,Z1105,Z1105⟩,⟨Z2271,Z6942,Z2271,Z2271⟩,Z3505⟩,⟨⟨Z480,(R Z5227 u109 109),Z480,Z480⟩,⟨(R u28 Z1409 28),(R (R Z5862 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2556 u117 117),Z7303,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3784⟩,⟨⟨(R Z675 u46 46),Z5388,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1746,(R Z6188 u75 75),Z1746,Z1746⟩,⟨Z2885,Z7704,Z2885,Z2885⟩,Z4790⟩,⟨⟨Z912,(R Z5499 u117 117),Z912,Z912⟩,⟨(R u7 Z1992 7),(R Z6516 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3124,(R Z4917 u117 117)⟩⟩,⟨⟨⟨Z261,Z5150,Z261,Z261⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2291,(R Z7044 u75 75),Z2291,Z2291⟩,Z3593⟩,⟨⟨Z518,Z5278,Z518,Z518⟩,⟨(R u62 Z1507 62),Z5942,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2619,Z7458,Z2619,Z2619⟩,Z3859⟩,⟨⟨(R u7 Z719 7),(R (R Z5411 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1794 100),(R Z6276 u104 104),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2938 57),Z7731,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4824⟩,⟨⟨(R u87 Z961 87),(R (R Z5550 u63 63) u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u57 Z2095 57),Z6604,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3304 126),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,(R (R (R Z5731 u63 63) u109 109) u127 127),Z997,Z997⟩,⟨Z2186,Z6708,Z2186,Z2186⟩,Z3373⟩,⟨⟨(R u7 Z339 7),Z5184,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1302 28),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z7200 u75 75) u116 116),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3689⟩,⟨⟨(R u28 Z566 28),Z5317,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6043,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2671,Z7584,Z2671,Z2671⟩,Z4733⟩,⟨⟨(R u1 Z827 1),Z5467,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1895,Z6376,Z1895,Z1895⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7791,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4872 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5059,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z5754,Z1076,Z1076⟩,⟨Z2243,Z6814,Z2243,Z2243⟩,Z3443⟩,⟨⟨Z456,(R Z5204 u117 117),Z456,Z456⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),(R Z5848 u117 117),(R (R (R Z1391 u75 75) u89 89) u92 92),(R (R (R Z1391 u75 75) u89 89) u92 92)⟩,⟨(R Z2504 u104 104),(R Z7274 u75 75),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3754⟩,⟨⟨Z625,(R (R Z5372 u63 63) u127 127),Z625,Z625⟩,⟨(R u65 Z1703 65),Z6128,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2816 126),Z7669,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4770⟩,⟨⟨Z899,(R Z5486 u109 109),Z899,Z899⟩,⟨Z1960,Z6464,Z1960,Z1960⟩,⟨(R u121 Z3058 121),(R Z7842 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4892⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5095,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1124 u94 94),(R (R Z5778 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2275,Z7001,Z2275,Z2275⟩,Z3522⟩,⟨⟨Z484,Z5232,Z484,Z484⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5867 u63 63) u127 127),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R Z2582 u54 54),(R Z7388 u104 104),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3805⟩,⟨⟨Z683,(R (R Z5393 u109 109) u117 117),Z683,Z683⟩,⟨(R u100 Z1753 100),(R Z6212 u75 75),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7717,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4796⟩,⟨⟨Z916,(R Z5504 u117 117),Z916,Z916⟩,⟨(R u7 Z1997 7),(R Z6528 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z3157 121) 126),Z4922⟩⟩,⟨⟨⟨Z268,Z5155,Z268,Z268⟩,⟨(R u32 Z1193 32),Z5800,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2313,Z7078,Z2313,Z2313⟩,Z3613⟩,⟨⟨Z548,(R Z5286 u109 109),Z548,Z548⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5972,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2631,Z7475,Z2631,Z2631⟩,Z3866⟩,⟨⟨(R u7 Z725 7),(R (R Z5416 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1846 100),Z6292,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2943 57),Z7773,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4853⟩,⟨⟨Z973,(R (R (R Z5565 u63 63) u109 109) u127 127),Z973,Z973⟩,⟨(R u121 Z2119 121),Z6632,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5040,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5740,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2196,Z6744,Z2196,Z2196⟩,Z3382⟩,⟨⟨(R u7 Z343 7),Z5190,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2454,(R (R Z7225 u75 75) u116 116),Z2454,Z2454⟩,Z3707⟩,⟨⟨Z590,Z5321,Z590,Z590⟩,⟨(R u1 Z1663 1),Z6060,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,Z7602,Z2679,Z2679⟩,Z4749⟩,⟨⟨(R Z859 u89 89),Z5471,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z6416,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7795,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4876 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5073,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1081,Z5758,Z1081,Z1081⟩,⟨Z2249,Z6853,Z2249,Z2249⟩,Z3454⟩,⟨⟨Z469,Z5208,Z469,Z469⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5852 u63 63) u127 127),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u57 Z2509 57),(R (R (R Z7285 u75 75) u104 104) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z5378 u117 117),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1729,(R Z6152 u104 104),Z1729,Z1729⟩,⟨Z2826,(R Z7683 u116 116),Z2826,Z2826⟩,Z4777⟩,⟨⟨Z904,Z5491,Z904,Z904⟩,⟨(R Z1974 u104 104),Z6480,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3071,(R (R Z7846 u104 104) u116 116),Z3071,Z3071⟩,(R (R Z4897 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5099,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5782 u63 63) u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2281,Z7005,Z2281,Z2281⟩,Z3534⟩,⟨⟨Z490,Z5266,Z490,Z490⟩,⟨Z1461,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1461,Z1461⟩,⟨Z2605,Z7435,Z2605,Z2605⟩,Z3824⟩,⟨⟨(R Z702 u94 94),(R Z5399 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1757,(R Z6232 u75 75),Z1757,Z1757⟩,⟨(R Z2926 u116 116),(R Z7723 u104 104),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4803⟩,⟨⟨(R Z942 u23 23),(R (R Z5508 u63 63) u127 127),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z2052 u36 36),Z6580,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3198 126),Z4928⟩⟩,⟨⟨⟨Z291,Z5162,Z291,Z291⟩,⟨(R Z1205 u23 23),(R (R Z5806 u63 63) u127 127),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u126 Z2386 126),(R Z7143 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3620⟩,⟨⟨(R u28 Z552 28),(R (R Z5297 u63 63) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1520 62),Z5988,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2655,Z7483,Z2655,Z2655⟩,Z3875⟩,⟨⟨(R u32 Z774 32),Z5426,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6308,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u57 Z2948 57),(R Z7777 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4859⟩,⟨⟨Z977,(R Z5577 u117 117),Z977,Z977⟩,⟨Z2138,(R Z6656 u104 104),Z2138,Z2138⟩,Z3326,Z4956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4965 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,(R (R Z5585 u63 63) u127 127),Z982,Z982⟩,⟨(R Z2161 u46 46),(R Z6680 u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3341⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5174 u117 117),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z5812 u117 117),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R u126 Z2394 126),Z7167,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3645⟩,⟨⟨Z557,(R Z5307 u117 117),Z557,Z557⟩,⟨(R u87 Z1590 87),Z6016,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2662 u116 116),(R Z7488 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3881⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z5455,(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6332 u104 104),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u121 Z2956 121),Z7783,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5052 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5745,Z1023,Z1023⟩,⟨Z2236,(R (R Z6762 u75 75) u116 116),Z2236,Z2236⟩,Z3390⟩,⟨⟨(R u1 Z398 1),Z5197,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1349 28),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7247 u75 75),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3719⟩,⟨⟨(R Z598 u92 92),(R (R Z5326 u63 63) u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1689 65),Z6092,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2740 u54 54),Z7652,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z4759⟩,⟨⟨Z883,(R Z5477 u117 117),Z883,Z883⟩,⟨Z1928,Z6436,Z1928,Z1928⟩,⟨(R u57 Z3022 57),Z7829,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5085,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1101 u54 54),Z5768,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2261,Z6920,Z2261,Z2261⟩,Z3498⟩,⟨⟨Z477,(R (R Z5221 u63 63) u127 127),Z477,Z477⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u121 Z2542 121),(R Z7291 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3780⟩,⟨⟨Z654,Z5384,Z654,Z654⟩,⟨(R u100 Z1741 100),(R Z6176 u75 75),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7701,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z909,Z5496,Z909,Z909⟩,⟨(R u7 Z1986 7),Z6500,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3120 u92 92),(R (R Z4903 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5146,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5787 u63 63) u127 127),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u100 Z2286 100),(R Z7032 u116 116),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3583⟩,⟨⟨Z514,(R Z5273 u117 117),Z514,Z514⟩,⟨(R (R Z1496 u89 89) u94 94),Z5918,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R Z2612 u116 116),Z7453,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3833⟩,⟨⟨(R u7 Z713 7),(R (R Z5407 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1790 u36 36),Z6264,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2933 57),(R Z7728 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4811⟩,⟨⟨(R u87 Z950 87),Z5545,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2083,Z6592,Z2083,Z2083⟩,(R u126 (R Z3210 u94 94) 126),(R (R Z4936 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4975 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z988 28),Z5723,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2177,(R Z6703 u116 116),Z2177,Z2177⟩,Z3355⟩,⟨⟨(R u7 Z335 7),Z5180,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1288,(R (R Z5816 u63 63) u127 127),Z1288,Z1288⟩,⟨(R Z2425 u63 63),(R Z7193 u75 75),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3663⟩,⟨⟨(R u28 Z562 28),(R (R Z5311 u63 63) u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6032,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2667,Z7535,Z2667,Z2667⟩,(R (R Z4365 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5463 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z6352,Z1888,Z1888⟩,⟨(R u121 (R Z2964 u89 89) 121),(R Z7788 u104 104),(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩,Z4869⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5056 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u23 23),Z5750,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z2240 u75 75),Z6790,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3427⟩,⟨⟨(R (R Z436 u75 75) u89 89),Z5201,(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),Z5845,(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,⟨Z2499,(R (R Z7263 u75 75) u116 116),Z2499,Z2499⟩,Z3738⟩,⟨⟨Z620,(R (R Z5339 u63 63) u127 127),Z620,Z620⟩,⟨(R u65 Z1698 65),Z6112,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2812 126),Z7657,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4767 u63 63) u127 127)⟩,⟨⟨Z894,(R Z5481 u109 109),Z894,Z894⟩,⟨(R (R Z1949 u46 46) u54 54),Z6452,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),(R Z7836 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4887⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5091,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R Z5773 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2272,(R Z6944 u116 116),Z2272,Z2272⟩,Z3517⟩,⟨⟨Z481,Z5229,Z481,Z481⟩,⟨(R u28 Z1410 28),(R Z5864 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2560,(R Z7348 u104 104),Z2560,Z2560⟩,Z3787⟩,⟨⟨(R Z678 u46 46),(R (R Z5389 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u100 Z1749 100),(R Z6192 u75 75),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2888,Z7708,Z2888,Z2888⟩,(R Z4791 u109 109)⟩,⟨⟨Z913,Z5500,Z913,Z913⟩,⟨(R u7 Z1993 7),Z6519,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z3129 57) 62),Z4919⟩⟩,⟨⟨⟨Z262,Z5151,Z262,Z262⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5796,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2306,(R Z7049 u75 75),Z2306,Z2306⟩,Z3595⟩,⟨⟨Z519,Z5283,Z519,Z519⟩,⟨(R u62 Z1509 62),Z5956,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2620,(R Z7459 u116 116),Z2620,Z2620⟩,Z3860⟩,⟨⟨(R u7 Z720 7),(R Z5413 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1799 100),Z6280,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2939 57),(R Z7732 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R Z967 u67 67),Z5557,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u57 Z2102 57),(R Z6612 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R Z3315 u96 96) u127 127),Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5019,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,Z5736,Z999,Z999⟩,⟨Z2187,(R Z6712 u116 116),Z2187,Z2187⟩,Z3375⟩,⟨⟨(R u7 Z340 7),Z5185,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1313,(R Z5826 u109 109),Z1313,Z1313⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R Z7201 u75 75),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3690⟩,⟨⟨Z583,Z5318,Z583,Z583⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6047,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2673,Z7587,Z2673,Z2673⟩,Z4734⟩,⟨⟨(R u65 Z840 65),Z5468,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z6380,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7792 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5069 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,Z5755,Z1077,Z1077⟩,⟨Z2245,Z6835,Z2245,Z2245⟩,Z3445⟩,⟨⟨Z459,Z5205,Z459,Z459⟩,⟨(R (R Z1393 u75 75) u89 89),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z1393 u75 75) u89 89),(R (R Z1393 u75 75) u89 89)⟩,⟨(R Z2505 u104 104),(R (R Z7276 u75 75) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3756⟩,⟨⟨Z631,Z5373,Z631,Z631⟩,⟨(R u65 Z1704 65),Z6136,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2818 126),(R Z7671 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4774⟩,⟨⟨Z901,(R (R (R Z5487 u63 63) u109 109) u127 127),Z901,Z901⟩,⟨(R Z1971 u104 104),Z6468,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z3059 121),(R Z7843 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4893 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5096,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1126 u94 94),(R Z5779 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2276 100),Z7002,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3527⟩,⟨⟨Z485,Z5233,Z485,Z485⟩,⟨(R u28 Z1418 28),(R (R Z5868 u63 63) u127 127),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R Z2585 u54 54),Z7392,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3806⟩,⟨⟨Z685,(R Z5394 u109 109),Z685,Z685⟩,⟨(R u100 Z1754 100),(R (R Z6216 u75 75) u104 104),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7718 u104 104),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4797⟩,⟨⟨Z926,(R (R (R Z5505 u63 63) u117 117) u127 127),Z926,Z926⟩,⟨Z2038,Z6529,Z2038,Z2038⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z4923⟩⟩,⟨⟨⟨Z269,(R (R Z5156 u63 63) u127 127),Z269,Z269⟩,⟨Z1195,(R (R Z5801 u63 63) u127 127),Z1195,Z1195⟩,⟨(R Z2316 u46 46),(R Z7116 u116 116),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3615⟩,⟨⟨(R u28 Z549 28),(R Z5290 u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5976,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2632,(R Z7479 u104 104),Z2632,Z2632⟩,Z3868⟩,⟨⟨Z758,(R (R Z5417 u63 63) u127 127),Z758,Z758⟩,⟨(R u100 Z1848 100),Z6296,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2944 57),(R Z7774 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4856⟩,⟨⟨Z974,Z5570,Z974,Z974⟩,⟨(R u121 Z2123 121),(R Z6636 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3322,(R (R Z4951 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5041 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1019 u116 116),Z5741,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2198,(R Z6749 u75 75),Z2198,Z2198⟩,Z3384⟩,⟨⟨(R u7 Z344 7),(R (R Z5191 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R (R Z5832 u109 109) u117 117),Z1341,Z1341⟩,⟨Z2459,(R (R Z7233 u75 75) u104 104),Z2459,Z2459⟩,Z3708⟩,⟨⟨(R Z594 u75 75),Z5322,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R u1 Z1666 1),Z6067,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2681,(R Z7603 u116 116),Z2681,Z2681⟩,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z864,(R (R Z5472 u63 63) u127 127),Z864,Z864⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6420,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7796 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4879 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5074,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5759,Z1082,Z1082⟩,⟨Z2252,Z6855,Z2252,Z2252⟩,Z3456⟩,⟨⟨Z470,Z5216,Z470,Z470⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5854,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u57 Z2512 57),(R (R Z7286 u75 75) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5379,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1734 u36 36),Z6160,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2848 u23 23),Z7684,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4778⟩,⟨⟨Z905,Z5492,Z905,Z905⟩,⟨Z1975,Z6484,Z1975,Z1975⟩,⟨(R u28 Z3091 28),(R (R Z7848 u104 104) u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z5100,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5783 u117 117),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u100 Z2282 100),Z7006,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3545⟩,⟨⟨Z491,(R (R Z5267 u63 63) u127 127),Z491,Z491⟩,⟨Z1469,(R (R Z5872 u63 63) u127 127),Z1469,Z1469⟩,⟨(R Z2607 u116 116),(R Z7439 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3827⟩,⟨⟨(R Z703 u94 94),Z5400,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1763,Z6244,Z1763,Z1763⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7724 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,Z4804⟩,⟨⟨(R Z943 u23 23),(R Z5534 u109 109),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z2053 u36 36),(R Z6584 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z3200 126),Z4931⟩⟩,⟨⟨⟨Z293,Z5163,Z293,Z293⟩,⟨(R u87 Z1209 87),(R Z5807 u117 117),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u126 Z2388 126),Z7144,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3632⟩,⟨⟨Z553,(R Z5299 u117 117),Z553,Z553⟩,⟨Z1553,Z5996,Z1553,Z1553⟩,⟨Z2658,(R Z7484 u116 116),Z2658,Z2658⟩,Z3876⟩,⟨⟨(R u32 Z777 32),(R Z5427 u117 117),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6313,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u121 Z2949 121),Z7778,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4860 u109 109)⟩,⟨⟨(R u28 Z978 28),(R (R Z5580 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2145,Z6660,Z2145,Z2145⟩,Z3328,Z4959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25559 ok25559)
