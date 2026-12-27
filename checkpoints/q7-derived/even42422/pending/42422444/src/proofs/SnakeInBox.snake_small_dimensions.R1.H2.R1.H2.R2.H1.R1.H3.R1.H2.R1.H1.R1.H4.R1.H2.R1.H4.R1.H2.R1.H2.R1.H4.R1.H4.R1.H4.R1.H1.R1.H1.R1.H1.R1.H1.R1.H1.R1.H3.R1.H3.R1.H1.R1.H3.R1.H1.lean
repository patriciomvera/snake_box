import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s28092 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125359358771296) (lf 155653) (lf 155653)) (node (lf 102816082665643) (lf 1130522267282505802) (lf 102816082665643) (lf 102816082665643)) (node (lf 745555) (lf 8781587019075087368230) (lf 745555) (lf 745555)) (lf 2056413)) (node (node (lf 10805715085) (lf 136354475212896) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 122057602236424) (lf 1450033) (lf 1450033)) (lf 15101305051) (lf 3277089)) (node (node (lf 120407194837147) (lf 1130500273425743892) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 7674593213570546450452) (lf 106115691389105) (lf 106115691389105)) (lf 1892455) (lf 3391845)) (node (node (lf 10805813393) (lf 1130534359360454692) (lf 10805813393) (lf 10805813393)) (node (lf 14564270279) (lf 8560262115688654241824) (lf 14564270279) (lf 14564270279)) (lf 1957999) (lf 136350985551916))) (node (node (node (lf 2483101701) (lf 119859250413626) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 765688905285599240) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368533) (lf 7969885249331675054128) (lf 14564368533) (lf 14564368533)) (lf 25636487230)) (node (node (lf 12013723795) (lf 137999849668616) (lf 12013723795) (lf 12013723795)) (node (lf 20669939748) (lf 972886377069330440) (lf 20669939748) (lf 20669939748)) (lf 123160269275294) (lf 3391797)) (node (node (lf 10478164982626875818004) (lf 1130512368188047382) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1597507) (lf 8781623037976501747732) (lf 1597507) (lf 1597507)) (lf 131407143297191) (lf 3375481)) (node (node (lf 11476983971) (lf 1103478677137915946) (lf 11476983971) (lf 11476983971)) (node (lf 12175328519692063694914) (lf 999895885305741348) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 203416228479026) (lf 8265123224305089069100))) (node (node (node (lf 1206988890464952324) (lf 116561655005256) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 130304007577765) (lf 936833390257324040) (lf 130304007577765) (lf 130304007577765)) (node (lf 136904298930389) (lf 122059079745606) (lf 136904298930389) (lf 136904298930389)) (lf 3178761)) (node (node (lf 954848892909928580) (lf 16846143496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 828743704692031500) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 141302345441489) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 138003608715290) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1745097) (lf 1071957876451164182) (lf 1745097) (lf 1745097)) (lf 8121032777) (lf 3383707)) (node (node (lf 125355869642914) (lf 1103496269726875696) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062970472298791052) (lf 7969885242734605287460) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 9224480056518695862450) (lf 109963645616186))) (node (node (node (lf 1695889) (lf 9150593983432754987092) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 122056796831752) (lf 3154468903) (lf 3154468903)) (node (lf 121510733439131) (lf 999907981678657598) (lf 121510733439131) (lf 121510733439131)) (lf 3195157)) (node (node (lf 118757994446996) (lf 134702523580428) (lf 118757994446996) (lf 118757994446996)) (node (lf 11732417495893935505438) (lf 936849886958714892) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15772475619) (lf 3391829)) (node (node (lf 14966579351) (lf 1130494776941264932) (lf 14966579351) (lf 14966579351)) (node (lf 126457260597442) (lf 828752502127362080) (lf 126457260597442) (lf 126457260597442)) (lf 131407411765419) (lf 105563585773596)) (node (node (lf 3288653833) (lf 1130512370872401982) (lf 3288653833) (lf 3288653833)) (node (lf 16040714439) (lf 7969786164642314584102) (lf 16040714439) (lf 16040714439)) (lf 141303956185305) (lf 136352327729216)))) (node (node (node (node (lf 548899) (lf 1867876) (lf 548899) (lf 548899)) (node (lf 129205167038635) (lf 1103509466014089296) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916691) (lf 936849888971980842) (lf 14295916691) (lf 14295916691)) (lf 2105565)) (node (node (lf 14027071633) (lf 136354877866086) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 111063023042568) (lf 106114751783085) (lf 106114751783085)) (lf 15101305045) (lf 3260711)) (node (node (lf 120407194820755) (lf 1130512368053829652) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197744817) (lf 8560081965106489327636) (lf 141300197744817) (lf 141300197744817)) (lf 61029808136231) (lf 3539301)) (node (node (lf 123705863938193) (lf 134702523793446) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107668906183) (lf 7010510435711887654948) (lf 128107668906183) (lf 128107668906183)) (lf 7449927759) (lf 8043645201829859950636))) (node (node (node (lf 10000375941) (lf 8634112156672061128762) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 972854491231649800) (lf 59926403915789) (lf 59926403915789)) (node (lf 188022394601494) (lf 999913478297354288) (lf 188022394601494) (lf 188022394601494)) (lf 141303889002688)) (node (node (lf 7748434236364146507923) (lf 16443179016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 122059749982216) (lf 16711688377) (lf 16711688377)) (lf 1585320401323098192) (lf 3522869)) (node (node (lf 86322065875085) (lf 1130491477735243802) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 7305649325995941199894) (lf 1728707) (lf 1728707)) (lf 9076843046387410583718) (lf 3506553)) (node (node (lf 15235113123) (lf 1130512369530224682) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 936849888569327652) (lf 15772246211) (lf 15772246211)) (lf 2007251) (lf 119858310889516))) (node (node (node (lf 11611021453) (lf 8412724213885960978504) (lf 11611021453) (lf 11611021453)) (node (lf 130303739076749) (lf 891800691847462920) (lf 130303739076749) (lf 130303739076749)) (node (lf 136904298930377) (lf 972888582535184458) (lf 136904298930377) (lf 136904298930377)) (lf 3326217)) (node (node (lf 10604437650) (lf 1103463281961631756) (lf 10604437650) (lf 10604437650)) (node (lf 12685107373) (lf 7674512144379207122956) (lf 12685107373) (lf 12685107373)) (lf 8302034753247350751392) (lf 3260743)) (node (node (lf 4228128799) (lf 1130493677161185312) (lf 4228128799) (lf 4228128799)) (node (lf 15369576581) (lf 7969885235038023893014) (lf 15369576581) (lf 15369576581)) (lf 136904835899593) (lf 3539327)) (node (node (lf 125355869642884) (lf 1103509463866605616) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 7969930278730879074340) (lf 7449747535) (lf 7449747535)) (lf 16712130791) (lf 126456320278586))) (node (node (node (lf 113261375897744) (lf 126458065109076) (lf 113261375897744) (lf 113261375897744)) (node (lf 7449468967) (lf 855775192826560520) (lf 7449468967) (lf 7449468967)) (node (lf 120410684874907) (lf 999917877283455038) (lf 120410684874907) (lf 120410684874907)) (lf 3277079)) (node (node (lf 118759605141652) (lf 1130517865075179532) (lf 118759605141652) (lf 118759605141652)) (node (lf 105565935583406) (lf 7674737324360576057356) (lf 105565935583406) (lf 105565935583406)) (lf 15772442787) (lf 3359063)) (node (node (lf 53330676293661) (lf 1130500274499485732) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852103) (lf 828753601639006240) (lf 48933703852103) (lf 48933703852103)) (lf 9224435015574619766954) (lf 125354795368476)) (node (node (lf 7046832165) (lf 138003609010238) (lf 7046832165) (lf 7046832165)) (node (lf 1513254010252492816) (lf 909828290939273254) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 9445854497302812360920) (lf 119860995244116)))) (node (node (node (node (lf 1597573) (lf 2031736) (lf 1597573) (lf 1597573)) (node (lf 837765199746654370) (lf 1103509466550960216) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1744981) (lf 909828291610361904) (lf 1744981) (lf 1744981)) (lf 2007229)) (node (node (lf 1543675923) (lf 134700240912392) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409680) (lf 127555697704968) (lf 97318457409680) (lf 97318457409680)) (lf 14832803997) (lf 3162411)) (node (node (lf 981886983952629915) (lf 1130534358286712852) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 141300197695665) (lf 999903580813508628) (lf 141300197695665) (lf 141300197695665)) (lf 135805726957799) (lf 3457387)) (node (node (lf 8265006124671624773776) (lf 1130512369261789222) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107668971721) (lf 8560036937906308562980) (lf 128107668971721) (lf 128107668971721)) (lf 131407344877774) (lf 8633977040986658373676))) (node (node (node (lf 1220741) (lf 116561118134336) (lf 1220741) (lf 1220741)) (node (lf 97318390292621) (lf 122055722958856) (lf 97318390292621) (lf 97318390292621)) (node (lf 8120901717) (lf 8560262124484747264048) (lf 8120901717) (lf 8120901717)) (lf 3227907)) (node (node (lf 10182981046450943836164) (lf 138001997414408) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 1044953867785797640) (lf 34638576050203) (lf 34638576050203)) (lf 123710025212113) (lf 3522875)) (node (node (lf 121506840682637) (lf 1130496975293464602) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 7674593214670058078230) (lf 15235342531) (lf 15235342531)) (lf 66527500755045) (lf 3375485)) (node (node (lf 368677) (lf 1103509463463952426) (lf 368677) (lf 368677)) (node (lf 14027415693) (lf 1071957877390688292) (lf 14027415693) (lf 14027415693)) (lf 2023635) (lf 125355869110316))) (node (node (node (lf 11611119757) (lf 126457259802696) (lf 11611119757) (lf 11611119757)) (node (lf 8707709976289488486540) (lf 747687700647411720) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1117015867454554312) (lf 1071971072872398928) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3260685)) (node (node (lf 12416458903) (lf 1130491476795719692) (lf 12416458903) (lf 12416458903)) (node (lf 12684992669) (lf 8781316788803793485836) (lf 12684992669) (lf 12684992669)) (lf 9445746396616225063072) (lf 3195211)) (node (node (lf 10805829787) (lf 138001058627616) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276696379524) (lf 936849887898239002) (lf 1026937276696379524) (lf 1026937276696379524)) (lf 136355080093896) (lf 105563585773596)) (node (node (lf 11678310562) (lf 134702926594110) (lf 11678310562) (lf 11678310562)) (node (lf 14027448523) (lf 8560262117887677497380) (lf 14027448523) (lf 14027448523)) (lf 25233924200) (lf 109964048269376))) (node (node (node (lf 3288473613) (lf 8634112174264247173210) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 1044926379994693640) (lf 12819243183) (lf 12819243183)) (node (lf 9224362949183415074970) (lf 7969930297422576746566) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244315)) (node (node (lf 50031738724379) (lf 1130485979774369812) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844126878) (lf 8560262104693537964044) (lf 105015844126878) (lf 105015844126878)) (lf 1603338648727339044) (lf 3391835)) (node (node (lf 87046201075363972919820304) (lf 1130512369127571492) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166964745) (lf 936849888300892192) (lf 48933166964745) (lf 48933166964745)) (lf 7315742765) (lf 105564659515436)) (node (node (lf 1333122666856742920) (lf 1130514570432561222) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 15101206729) (lf 1044936279760633894) (lf 15101206729) (lf 15101206729)) (lf 9445854496202495295672) (lf 128657088397396)))) (node (node (node (node (lf 106663500726404) (lf 8265096210403906191418) (lf 106663500726404) (lf 106663500726404)) (node (lf 1053944579064422562) (lf 1103512766159634536) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1531272257522515988) (lf 1044936280431722544) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 9445858999802391134396)) (node (node (lf 10403094675) (lf 137999446966280) (lf 10403094675) (lf 10403094675)) (node (lf 483379) (lf 972881979022753800) (lf 483379) (lf 483379)) (lf 123160269373646) (lf 3309867)) (node (node (lf 18143888236565) (lf 1130494776001740822) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595545760) (lf 7969930269934786052116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 135805324288167) (lf 3482023)) (node (node (lf 11208532131) (lf 1130517866820010022) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 7010555471708161441828) (lf 58829979607107) (lf 58829979607107)) (lf 1076488969238724782) (lf 8265096202707324796972))) (node (node (node (lf 1188989885118226436) (lf 126456722931776) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 130303739125925) (lf 792716001010696200) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332287332425) (lf 122058542874686) (lf 53332287332425) (lf 53332287332425)) (lf 3350935)) (node (node (lf 10537312389) (lf 138002668584968) (lf 10537312389) (lf 10537312389)) (node (lf 103916399583387) (lf 6051198665889813790732) (lf 103916399583387) (lf 103916399583387)) (lf 141302345490641) (lf 3408193)) (node (node (lf 8117288054694580748428) (lf 1130507970409906202) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369576643) (lf 855785094336987158) (lf 15369576643) (lf 15369576643)) (lf 7047274569) (lf 3473789)) (node (node (lf 6778363941) (lf 1103490772168654896) (lf 6778363941) (lf 6778363941)) (node (lf 1941713) (lf 999903581887250468) (lf 1941713) (lf 1941713)) (lf 2056371) (lf 128654404042796))) (node (node (node (lf 647215) (lf 119860995244116) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 855774093314916360) (lf 3288719403) (lf 3288719403)) (node (lf 1558296054712647754) (lf 127558248497256) (lf 1558296054712647754) (lf 1558296054712647754)) (lf 3260687)) (node (node (lf 14563942549) (lf 1103475376589717516) (lf 14563942549) (lf 14563942549)) (node (lf 35738356244511) (lf 828753600296828940) (lf 35738356244511) (lf 35738356244511)) (lf 7181492323) (lf 3211601)) (node (node (lf 10671579287) (lf 1130517866417356832) (lf 10671579287) (lf 10671579287)) (node (lf 113812943986883) (lf 7969885237237047148570) (lf 113812943986883) (lf 113812943986883)) (lf 61030076801099) (lf 128653330300956)) (node (node (lf 126455515504802) (lf 134704671424600) (lf 126455515504802) (lf 126455515504802)) (node (lf 13893198023) (lf 828759099599880230) (lf 13893198023) (lf 13893198023)) (lf 141303956299993) (lf 125357211287616))) (node (node (node (lf 5435957257) (lf 136354072559706) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 855780690384781320) (lf 16040452267) (lf 16040452267)) (node (lf 6241869853) (lf 8560262136579375169606) (lf 6241869853) (lf 6241869853)) (lf 3522845)) (node (node (lf 10404368998033204142098) (lf 1103473178103300116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 175926223028256) (lf 999889287162134548) (lf 175926223028256) (lf 175926223028256)) (lf 15369789605) (lf 3408225)) (node (node (lf 106113677910173) (lf 1103500666968145956) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729796874249) (lf 999903581618815008) (lf 57729796874249) (lf 57729796874249)) (lf 15906726061) (lf 125355869110316)) (node (node (lf 10994520702001000833058) (lf 1103509465343000646) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1008921229322158224) (lf 7674737338654227218470) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 893021) (lf 126458467762266))))) (node (node (node (node (node (lf 548869) (lf 1835104) (lf 548869) (lf 548869)) (node (lf 129204361732267) (lf 138003609108554) (lf 129204361732267) (lf 129204361732267)) (node (lf 680003) (lf 999917875672842278) (lf 680003) (lf 680003)) (lf 2056381)) (node (node (lf 11879456909) (lf 126459138850916) (lf 11879456909) (lf 11879456909)) (node (lf 4362477615) (lf 1044931877552914440) (lf 4362477615) (lf 4362477615)) (lf 14832853205) (lf 3326241)) (node (node (lf 102814874558611) (lf 134702523645972) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389089) (lf 999890386673778708) (lf 106115691389089) (lf 106115691389089)) (lf 61029942616135) (lf 3424613)) (node (node (lf 12953329821) (lf 1130496976098770982) (lf 12953329821) (lf 12953329821)) (node (lf 15638012103) (lf 8781623044573571514400) (lf 15638012103) (lf 15638012103)) (lf 7449960551) (lf 8043618180232095678508))) (node (node (node (lf 1409392645) (lf 123157785346106) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 792710503452475400) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406036) (lf 999907980739133488) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249018081)) (node (node (lf 14161207443) (lf 138000118136840) (lf 14161207443) (lf 14161207443)) (node (lf 20669939732) (lf 122059078811656) (lf 20669939732) (lf 20669939732)) (lf 122610177917086) (lf 3424565)) (node (node (lf 10478164982626875768844) (lf 1130514567211335702) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5033746499) (lf 6125057705276382412822) (lf 5033746499) (lf 5033746499)) (lf 9076870068535266394310) (lf 3408249)) (node (node (lf 12013854883) (lf 1130500274902138922) (lf 12013854883) (lf 12013854883)) (node (lf 14698537163) (lf 8560081973902582349860) (lf 14698537163) (lf 14698537163)) (lf 2023669) (lf 8412697176895033917484))) (node (node (node (lf 1206988891270258692) (lf 9150539933640156676168) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 103915728511117) (lf 972862187813158920) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101272277) (lf 1044943977549987910) (lf 15101272277) (lf 15101272277)) (lf 3211529)) (node (node (lf 1237015) (lf 134705744510984) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 7010429357724455305228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 123709622460577) (lf 3162439)) (node (node (lf 1302559) (lf 1103509462390210586) (lf 1302559) (lf 1302559)) (node (lf 1876169) (lf 999903580947726358) (lf 1876169) (lf 1876169)) (lf 136904835916005) (lf 3408255)) (node (node (lf 1026915284114751620) (lf 1130517867491098672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 999907979933827108) (lf 1695823) (lf 1695823)) (lf 2040053) (lf 119859250413626))) (node (node (node (lf 1433759) (lf 8486529211176512684116) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 1044925280483049480) (lf 4228243499) (lf 4228243499)) (node (lf 122610245066955) (lf 8560181067388035842110) (lf 122610245066955) (lf 122610245066955)) (lf 3227925)) (node (node (lf 972878685320429716) (lf 1130507969470382092) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691405487) (lf 972878683977744396) (lf 106115691405487) (lf 106115691405487)) (lf 15504007363) (lf 3424597)) (node (node (lf 14966841503) (lf 1103475378200330276) (lf 14966841503) (lf 14966841503)) (node (lf 126457663258823) (lf 7305649331493499338784) (lf 126457663258823) (lf 126457663258823)) (lf 9224444023324234498250) (lf 116558702215196)) (node (node (lf 7046832167) (lf 1130514569895690302) (lf 7046832167) (lf 7046832167)) (node (lf 16040845519) (lf 8560081975002093977638) (lf 16040845519) (lf 16040845519)) (lf 141303956185273) (lf 116561655005256)))) (node (node (node (node (lf 1161964990027153412) (lf 1884262) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 102816082649251) (lf 1130531063778312272) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698569923) (lf 972878685991010346) (lf 14698569923) (lf 14698569923)) (lf 2105533)) (node (node (lf 14027202705) (lf 136355146301546) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 114361557975048) (lf 106114751766673) (lf 106114751766673)) (lf 1843421) (lf 3309863)) (node (node (lf 120409073901723) (lf 1130514567077117972) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557171377) (lf 936849887495585812) (lf 106115557171377) (lf 106115557171377)) (lf 131407277777123) (lf 3359083)) (node (node (lf 123708011454621) (lf 138001058676774) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564335817) (lf 7305658340891777351716) (lf 14564335817) (lf 14564335817)) (lf 13503516619794991923246) (lf 8412580083304722071596))) (node (node (node (lf 11074117765) (lf 126456320278586) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 747678904554258440) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1777753) (lf 8560226095687728234544) (lf 1777753) (lf 1777753)) (lf 3187075)) (node (node (lf 1220629) (lf 16845832200) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 1044949469739221000) (lf 16644571321) (lf 16644571321)) (lf 1585320401323098144) (lf 3359035)) (node (node (lf 103914386186389) (lf 1103472078994309146) (lf 103914386186389) (lf 103914386186389)) (node (lf 1859779) (lf 8560027923010472411158) (lf 1859779) (lf 1859779)) (lf 9076870068535266164902) (lf 3539321)) (node (node (lf 8338730055520019054755) (lf 1130514568553513002) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772377291) (lf 972878685588357156) (lf 15772377291) (lf 15772377291)) (lf 2007219) (lf 8412724198492798189612))) (node (node (node (lf 95118293049477) (lf 123158724870216) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 936836688792256520) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101272265) (lf 972891881070067792) (lf 15101272265) (lf 15101272265)) (lf 3178765)) (node (node (lf 10805764245) (lf 1130484879725854732) (lf 10805764245) (lf 10805764245)) (node (lf 12685107357) (lf 7969660049559096819724) (lf 12685107357) (lf 12685107357)) (lf 9445746397716005191840) (lf 3342663)) (node (node (lf 2080595991) (lf 1130494776672829472) (lf 2080595991) (lf 2080595991)) (node (lf 1876181) (lf 7969930271034297679894) (lf 1876181) (lf 1876181)) (lf 136355080093924) (lf 94568469331996)) (node (node (lf 1368103) (lf 1130531061630828592) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 8560226089090658467876) (lf 5302214727) (lf 5302214727)) (lf 16645021926) (lf 128655343566906))) (node (node (node (lf 1187857) (lf 128657088397396) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 891803990382395400) (lf 7449600047) (lf 7449600047)) (node (lf 9224371956933029675210) (lf 8560262132181328658494) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293463)) (node (node (lf 1269787) (lf 1103500665357533196) (lf 1269787) (lf 1269787)) (node (lf 105565935583390) (lf 7969885229540465754124) (lf 105565935583390) (lf 105565935583390)) (lf 1876069) (lf 3408215)) (node (node (lf 10625612834976808796176) (lf 134702523777060) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729796874311) (lf 7674593220167616217120) (lf 57729796874311) (lf 57729796874311)) (lf 9224444022773874507946) (lf 128653330300956)) (node (node (lf 7046733833) (lf 1103509464806129726) (lf 7046733833) (lf 7046733833)) (node (lf 12396644407632502259728) (lf 936849888703545382) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 9445854497302812360888) (lf 123159530176596)))) (node (node (node (node (lf 1335443) (lf 8043645209526441345082) (lf 1335443) (lf 1335443)) (node (lf 1053937981860438178) (lf 134705745477736) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 51133264076821) (lf 936849889374634032) (lf 51133264076821) (lf 51133264076821)) (lf 1941725)) (node (node (lf 1812111379) (lf 137998775795720) (lf 1812111379) (lf 1812111379)) (node (lf 105564995960976) (lf 130854232637448) (lf 105564995960976) (lf 105564995960976)) (lf 1810589) (lf 3195179)) (node (node (lf 981886983818403986) (lf 1130488178931875862) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 141300197630113) (lf 7674737328758622568468) (lf 141300197630113) (lf 141300197630113)) (lf 131407277777095) (lf 3285391)) (node (node (lf 1335331) (lf 1103492970520854566) (lf 1335331) (lf 1335331)) (node (lf 1044953874766045382) (lf 828755800930730020) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 131407344877742) (lf 109962706092076))) (node (node (node (lf 1351813) (lf 119859653066816) (lf 1351813) (lf 1351813)) (node (lf 130304007577771) (lf 1044916484389896200) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510288969) (lf 891817192172601406) (lf 6510288969) (lf 6510288969)) (lf 3285391)) (node (node (lf 10537312403) (lf 134703730999304) (lf 10537312403) (lf 10537312403)) (node (lf 1414164371814629418) (lf 5534689831825006821388) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123710025179345) (lf 3244351)) (node (node (lf 103914386137229) (lf 1130500273828397082) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 828759098526138390) (lf 14161633475) (lf 14161633475)) (lf 57731273498697) (lf 3391869)) (node (node (lf 6778363941) (lf 1130531061228175402) (lf 6778363941) (lf 6778363941)) (node (lf 1663117) (lf 7305766427282834440228) (lf 1663117) (lf 1663117)) (lf 2023603) (lf 9150611975841031946284))) (node (node (node (lf 774704907479523460) (lf 128656283091016) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8707709974640019669132) (lf 765702099425329160) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1794139) (lf 122060287705176) (lf 1794139) (lf 1794139)) (lf 3162383)) (node (node (lf 14563942551) (lf 1103472078054785036) (lf 14563942551) (lf 14563942551)) (node (lf 864795044787617948) (lf 828752500785184780) (lf 864795044787617948) (lf 864795044787617948)) (lf 1859683) (lf 3244363)) (node (node (lf 10805829783) (lf 1130507970812559392) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 1044936278955327514) (lf 1630279) (lf 1630279)) (lf 136355080077512) (lf 116558702215196)) (node (node (lf 126455515504802) (lf 138001998348358) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027448519) (lf 8781695104366632828964) (lf 14027448519) (lf 14027448519)) (lf 25233924184) (lf 116561118134336))) (node (node (node (lf 5435957261) (lf 126458467762266) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 792726996127137800) (lf 16040468655) (lf 16040468655)) (node (lf 1810525) (lf 999913479773749318) (lf 1810525) (lf 1810525)) (lf 3277083)) (node (node (lf 50031738740763) (lf 1130488178797658132) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 999881590580625428) (lf 1581121) (lf 1581121)) (lf 1603340847750594596) (lf 3440987)) (node (node (lf 10625756967207516225552) (lf 1130514568150859812) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259986953) (lf 972878685319921696) (lf 57729259986953) (lf 57729259986953)) (lf 7315693613) (lf 116559775957036)) (node (node (lf 1333122667527831560) (lf 1103496271203270726) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 14027399313) (lf 1071957877524906022) (lf 14027399313) (lf 14027399313)) (lf 2056427) (lf 1736788)))) (node (node (node (node (lf 1089541) (lf 116560715481146) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1130534363923857512) (lf 1417261) (lf 1417261)) (node (lf 1531274456545771540) (lf 1071957878195994672) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3129454)) (node (node (lf 12013707411) (lf 134701180551176) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 122058541875208) (lf 12550824099) (lf 12550824099)) (lf 1008928926708908190) (lf 3457325)) (node (node (lf 18143888236557) (lf 1130496975025029142) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595480224) (lf 999913476418306068) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 128108608413863) (lf 3359091)) (node (node (lf 11476967587) (lf 138003608813606) (lf 11476967587) (lf 11476967587)) (node (lf 1486237360290619458) (lf 7305703376888051138596) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 811091) (lf 8634031084182186917932))) (node (node (node (lf 1155085) (lf 128655746220096) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 101165136265224) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526963769429) (lf 1044939579503476798) (lf 66526963769429) (lf 66526963769429)) (lf 3449251)) (node (node (lf 14295474325) (lf 134704670638088) (lf 14295474325) (lf 14295474325)) (node (lf 105015911211163) (lf 6124985642184786214924) (lf 105015911211163) (lf 105015911211163)) (lf 123710025113761) (lf 3440961)) (node (node (lf 8117414157133615939732) (lf 1130512368456482842) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1745091) (lf 936849887629803542) (lf 1745091) (lf 1745091)) (lf 66527500738633) (lf 3506557)) (node (node (lf 125905692565667) (lf 1130512369932877872) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712269) (lf 8560145024297365651492) (lf 1712269) (lf 1712269)) (lf 1859795) (lf 9150638997438796218412))) (node (node (node (lf 1216014783430770704) (lf 9150566961834990714964) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 3288719399) (lf 891802890870751240) (lf 3288719399) (lf 3288719399)) (node (lf 1558296054712647706) (lf 1071984267011932264) (lf 1558296054712647706) (lf 1558296054712647706)) (lf 3293455)) (node (node (lf 14564139157) (lf 1130496974353940492) (lf 14564139157) (lf 14564139157)) (node (lf 4362592315) (lf 7674593209172499939340) (lf 4362592315) (lf 4362592315)) (lf 15504023779) (lf 3244369)) (node (node (lf 12819095707) (lf 138003608764448) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 8560181047596826542106) (lf 127007486189767) (lf 127007486189767)) (lf 61030076604459) (lf 1277980)) (node (node (lf 3288653861) (lf 16443490488) (lf 3288653861) (lf 3288653861)) (node (lf 14966972619) (lf 7010555472807673069606) (lf 14966972619) (lf 14966972619)) (lf 141303956299961) (lf 126456722931776))) (node (node (node (lf 3288604689) (lf 125359358771296) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 891809487940616200) (lf 12819226791) (lf 12819226791)) (node (lf 6510321749) (lf 999913480042184778) (lf 6510321749) (lf 6510321749)) (lf 3178785)) (node (node (lf 10404369013426501156891) (lf 1130494775867523092) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 175926222913568) (lf 8560027921910960783380) (lf 175926222913568) (lf 175926222913568)) (lf 15906709733) (lf 3490145)) (node (node (lf 123705863954589) (lf 134705073913892) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333745161) (lf 7969885240535582031904) (lf 57730333745161) (lf 57730333745161)) (lf 1941733) (lf 126455380754476)) (node (node (lf 10994736874783114616866) (lf 1130531063107223622) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1728595) (lf 7969930279830390702118) (lf 1728595) (lf 1728595)) (lf 25502253148) (lf 128657491050586))))) (node (node (node (node (node (lf 286739) (lf 126459138850916) (lf 286739) (lf 286739)) (node (lf 102815948431523) (lf 1130534361910591562) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 8560262118987189125158) (lf 14698586323) (lf 14698586323)) (lf 2105589)) (node (node (lf 14026940557) (lf 128658162139236) (lf 14026940557) (lf 14026940557)) (node (lf 4362477613) (lf 104465953177608) (lf 4362477613) (lf 4362477613)) (lf 1810651) (lf 3211559)) (node (node (lf 120407060603027) (lf 138001058529300) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744825) (lf 8560036929110215540756) (lf 141300197744825) (lf 141300197744825)) (lf 61029942616103) (lf 3457381)) (node (node (lf 15100813469) (lf 1103478676869480486) (lf 15100813469) (lf 15100813469)) (node (lf 119311039013063) (lf 6494001601647080685604) (lf 119311039013063) (lf 119311039013063)) (lf 61030076833871) (lf 8633913990591875072044))) (node (node (node (lf 2483134469) (lf 125356808634426) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 891789696731021320) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973270551) (lf 7674755358550294872112) (lf 5973270551) (lf 5973270551)) (lf 17249018049)) (node (node (lf 12013756563) (lf 134701985955848) (lf 12013756563) (lf 12013756563)) (node (lf 169328146415636) (lf 1044943972181000200) (lf 169328146415636) (lf 169328146415636)) (lf 1843297) (lf 3473717)) (node (node (lf 88521223397525) (lf 138003608682518) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630403) (lf 6493992586751244533782) (lf 1630403) (lf 1630403)) (lf 9076870068535266394278) (lf 3424633)) (node (node (lf 15235080355) (lf 138001058709546) (lf 15235080355) (lf 15235080355)) (node (lf 15772278987) (lf 855785095276511268) (lf 15772278987) (lf 15772278987)) (lf 2056437) (lf 8486484153190006341676))) (node (node (node (lf 95118293082253) (lf 8634058121173113978952) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 738678302235164680) (lf 130304007577741) (lf 130304007577741)) (node (lf 136903762026697) (lf 1071965575314260038) (lf 136903762026697) (lf 136903762026697)) (lf 3227913)) (node (node (lf 2080563219) (lf 138004279394312) (lf 2080563219) (lf 2080563219)) (node (lf 9224227823600260169882) (lf 7305577262904345001996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 141302345375905) (lf 3211591)) (node (node (lf 2214846491) (lf 1130534358689366042) (lf 2214846491) (lf 2214846491)) (node (lf 15369674953) (lf 8560145016600784257046) (lf 15369674953) (lf 15369674953)) (lf 128108608659657) (lf 3441023)) (node (node (lf 125355399856260) (lf 1103500667773452336) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 8560181053094384680996) (lf 5436465227) (lf 5436465227)) (lf 2007269) (lf 123157785346106))) (node (node (node (lf 1695903) (lf 125358553464916) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 792724797103849480) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066907) (lf 7969930293024530235454) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 118759605059732) (lf 1130512367516958732) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115691405471) (lf 1044936278015803404) (lf 106115691405471) (lf 106115691405471)) (lf 15504007331) (lf 3490133)) (node (node (lf 8191210140627843104918) (lf 1130496975964553252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 126457663250626) (lf 7969732118148251156512) (lf 126457663250626) (lf 126457663250626)) (lf 9224444023324234498218) (lf 119857237147676)) (node (node (lf 7046750217) (lf 1130517868430622782) (lf 7046750217) (lf 7046750217)) (node (lf 1712209) (lf 855785095410728998) (lf 1712209) (lf 1712209)) (lf 141303956054201) (lf 123158724870216)))) (node (node (node (node (lf 1204357) (lf 1917034) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 1130534362313244752) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698569875) (lf 855785096081817648) (lf 14698569875) (lf 14698569875)) (lf 2007277)) (node (node (lf 936845490254913676) (lf 137998104625160) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 864788446912544912) (lf 118759604551688) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101304989) (lf 3408169)) (node (node (lf 837756402579759250) (lf 1130517865612050452) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557105825) (lf 122058139926548) (lf 106115557105825) (lf 106115557105825)) (lf 128108608643271) (lf 3391851)) (node (node (lf 15100813457) (lf 1130507971215212582) (lf 15100813457) (lf 15100813457)) (node (lf 15638077641) (lf 7674593222366639472676) (lf 15638077641) (lf 15638077641)) (lf 131407411994831) (lf 7822320301741961707564))) (node (node (node (lf 1155205) (lf 128655343566906) (lf 1155205) (lf 1155205)) (node (lf 97318390292645) (lf 792714901499052040) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510288981) (lf 8781587024572645507120) (lf 6510288981) (lf 6510288981)) (lf 3195139)) (node (node (lf 5704425491) (lf 138001460477960) (lf 5704425491) (lf 5704425491)) (node (lf 1531963) (lf 1071971067906097160) (lf 1531963) (lf 1531963)) (lf 12986944727638820388896) (lf 3391803)) (node (node (lf 88521223348365) (lf 1130493676758532122) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 6494001593950499291158) (lf 13624729795) (lf 13624729795)) (lf 9076870067985174806694) (lf 3187075)) (node (node (lf 1351717) (lf 1130517867088445482) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212802) (lf 122058140057636) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2056439) (lf 123156845821996))) (node (node (node (lf 10537246853) (lf 9150593976835685220424) (lf 10537246853) (lf 10537246853)) (node (lf 8707709976289488486564) (lf 972865486348091400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711950553) (lf 122059750834256) (lf 16711950553) (lf 16711950553)) (lf 3195149)) (node (node (lf 12416376981) (lf 1130485979237498892) (lf 12416376981) (lf 12416376981)) (node (lf 12953559213) (lf 999880490532110348) (lf 12953559213) (lf 12953559213)) (lf 9445746397716005126304) (lf 3408201)) (node (node (lf 4228112411) (lf 1130496975696117792) (lf 4228112411) (lf 4228112411)) (node (lf 1745029) (lf 828753601236353050) (lf 1745029) (lf 1745029)) (lf 128108541542600) (lf 94568469331996)) (node (node (lf 1324114368627269666) (lf 1103512762401538096) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 7449731147) (lf 8781587017975575740452) (lf 7449731147) (lf 7449731147)) (lf 2039929) (lf 1523770))) (node (node (node (lf 1140957193) (lf 136353669906516) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 936839987327189000) (lf 11879702699) (lf 11879702699)) (node (lf 9224371956933029675162) (lf 1044957172092174398) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162395)) (node (node (lf 32437539397651) (lf 138003608600588) (lf 32437539397651) (lf 32437539397651)) (node (lf 864796144299262110) (lf 8560181039900245147660) (lf 864796144299262110) (lf 864796144299262110)) (lf 1603340847951945826) (lf 3490135)) (node (node (lf 10625756950164884652048) (lf 1130507971080994852) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120453641) (lf 7674638256163890004000) (lf 44535120453641) (lf 44535120453641)) (lf 1941613) (lf 136349911810076)) (node (node (lf 7046832137) (lf 1130531062570352702) (lf 7046832137) (lf 7046832137)) (node (lf 14027448521) (lf 972878685722574886) (lf 14027448521) (lf 14027448521)) (lf 9445854497302812229816) (lf 125358553464916)))) (node (node (node (node (lf 1597587) (lf 8633941019886220738618) (lf 1597587) (lf 1597587)) (node (lf 1053944579064430763) (lf 138004280361064) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1531274456747122770) (lf 972878686393663536) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 1941693)) (node (node (lf 1812127763) (lf 137999044263944) (lf 1812127763) (lf 1812127763)) (node (lf 105564995944592) (lf 891817184522125320) (lf 105564995944592) (lf 105564995944592)) (lf 123710025195727) (lf 3244331)) (node (node (lf 981886983952621714) (lf 1130491477466808342) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7121298999747529801888) (lf 7969885233938512265236) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 131407277777063) (lf 3309935)) (node (node (lf 2885984291) (lf 1130514568285077542) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 7305676355290286866468) (lf 1663051) (lf 1663051)) (lf 131407344681134) (lf 9150485875051465343020))) (node (node (node (lf 4899020805) (lf 123158187999296) (lf 4899020805) (lf 4899020805)) (node (lf 103915460059301) (lf 738672804676943880) (lf 103915460059301) (lf 103915460059301)) (node (lf 8120967257) (lf 936853188446388286) (lf 8120967257) (lf 8120967257)) (lf 3293443)) (node (node (lf 14295408787) (lf 138002265882632) (lf 14295408787) (lf 14295408787)) (node (lf 1414164371814629402) (lf 5682263784414951669772) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 141302345490649) (lf 3277119)) (node (node (lf 121506572181645) (lf 134702523695130) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 7674638250666331865110) (lf 15235375299) (lf 15235375299)) (lf 7047274597) (lf 3416479)) (node (node (lf 827429) (lf 1130534359763107882) (lf 827429) (lf 827429)) (node (lf 15906463885) (lf 7674701308757696561188) (lf 15906463885) (lf 15906463885)) (lf 2056419) (lf 8634112148975479734316))) (node (node (node (lf 253969) (lf 136352864600136) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 792723697592205320) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51133398212635) (lf 1044953873154637912) (lf 51133398212635) (lf 51133398212635)) (lf 3211535)) (node (node (lf 14564139159) (lf 1130493675819008012) (lf 14564139159) (lf 14564139159)) (node (lf 1564735) (lf 7305649320498383061004) (lf 1564735) (lf 1564735)) (lf 6913040483) (lf 3293515)) (node (node (lf 12819112095) (lf 1130512368859136032) (lf 12819112095) (lf 12819112095)) (node (lf 6912811079) (lf 999903581216161818) (lf 6912811079) (lf 6912811079)) (lf 1925227) (lf 123155772080156)) (node (node (lf 15436406946) (lf 138002266783818) (lf 15436406946) (lf 15436406946)) (node (lf 14966989007) (lf 828755801064947750) (lf 14966989007) (lf 14966989007)) (lf 206716307046488) (lf 119859653066816))) (node (node (node (lf 2214731785) (lf 128657491050586) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 101166478606344) (lf 11745452199) (lf 11745452199)) (node (lf 6510321755) (lf 8560226107782356140102) (lf 6510321755) (lf 6510321755)) (lf 3440925)) (node (node (lf 50031738707987) (lf 1130491477332590612) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356162593) (lf 7305649324896429572116) (lf 35738356162593) (lf 35738356162593)) (lf 1603340847951945764) (lf 3490139)) (node (node (lf 10625756967207516209168) (lf 1103496268921569316) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57730333810761) (lf 1044936279357980704) (lf 57730333810761) (lf 57730333810761)) (lf 15906726117) (lf 119858310889516)) (node (node (lf 1400875) (lf 1130517868967493702) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 7674701309857208188966) (lf 15101206673) (lf 15101206673)) (lf 2056411) (lf 136353669906516)))) (node (node (node (node (lf 872488965) (lf 8486484160886587736122) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 666609712007053320) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564368595) (lf 999903582692556848) (lf 14564368595) (lf 14564368595)) (lf 25636487230)) (node (node (lf 14161191059) (lf 137999715434504) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 1044939574134423560) (lf 12550824083) (lf 12550824083)) (lf 123160269373598) (lf 3309873)) (node (node (lf 15944730714125) (lf 1130500273559961622) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933327044768) (lf 8560226080294565445652) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 131407143526599) (lf 3391859)) (node (node (lf 12013838499) (lf 1103509463195516966) (lf 12013838499) (lf 12013838499)) (node (lf 1486246156383641666) (lf 7674638258362913259556) (lf 1486246156383641666) (lf 1486246156383641666)) (lf 811059) (lf 116559775957036))) (node (node (node (lf 9887652997286160605188) (lf 136352327729216) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915728511141) (lf 936831191234035720) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526426865737) (lf 936857586492899398) (lf 66526426865737) (lf 66526426865737)) (lf 3514795)) (node (node (lf 14295408773) (lf 138003205521416) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150620029098) (lf 6272559594774731063308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 123709890961617) (lf 3506497)) (node (node (lf 8117414157133615939724) (lf 1130514567479771162) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1876163) (lf 122058139942934) (lf 1876163) (lf 1876163)) (lf 8121032805) (lf 3539325)) (node (node (lf 125905692565637) (lf 1103492971191943216) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906513037) (lf 7453376408669798318116) (lf 15906513037) (lf 15906513037)) (lf 1859763) (lf 136350985551916))) (node (node (node (lf 1302673) (lf 8412724220483030745172) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 936838887815544840) (lf 4228259887) (lf 4228259887)) (node (lf 1558296054712582170) (lf 7674737351848366751806) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 3326223)) (node (node (lf 14564139169) (lf 1103478675124649996) (lf 14564139169) (lf 14564139169)) (node (lf 4228341807) (lf 828755799320117260) (lf 4228341807) (lf 4228341807)) (lf 15772459235) (lf 3342673)) (node (node (lf 14966579355) (lf 1130534359092019232) (lf 14966579355) (lf 14966579355)) (node (lf 113263121064130) (lf 7969930273233320935450) (lf 113263121064130) (lf 113263121064130)) (lf 13355938164705535475754) (lf 102265050841116)) (node (node (lf 2617548809) (lf 16846143672) (lf 2617548809) (lf 2617548809)) (node (lf 16040714443) (lf 7305703377987562766374) (lf 16040714443) (lf 16040714443)) (lf 136905775456473) (lf 128655746220096))) (node (node (node (lf 5436088337) (lf 9150612004428334268512) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 936845484885409800) (lf 16040452263) (lf 16040452263)) (node (lf 6510321693) (lf 999917878491414608) (lf 6510321693) (lf 6510321693)) (lf 3211553)) (node (node (lf 10404369013426501148690) (lf 1130496974890811412) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115691421881) (lf 6494001592850987663380) (lf 106115691421881) (lf 106115691421881)) (lf 15638241445) (lf 3514795)) (node (node (lf 12953329823) (lf 138003608797220) (lf 12953329823) (lf 12953329823)) (node (lf 12101532530700077023240) (lf 8560181050895361425440) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 15906676909) (lf 128654404042796)) (node (node (lf 10994736881380318609451) (lf 1130534361642156102) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 696403) (lf 999913477626265638) (lf 696403) (lf 696403)) (lf 2105595) (lf 1785946))))) (node (node (node (node (node (lf 548883) (lf 128658162139236) (lf 548883) (lf 548883)) (node (lf 129204227498147) (lf 138003609157712) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 828759099868315690) (lf 14295916739) (lf 14295916739)) (lf 2105581)) (node (node (lf 11879587985) (lf 136354743648356) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 108863999754248) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14832853149) (lf 3227943)) (node (node (lf 120409073885339) (lf 1130507970007253012) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691323553) (lf 7674638249566820237332) (lf 106115691323553) (lf 106115691323553)) (lf 57731273252903) (lf 3506533)) (node (node (lf 106113677893777) (lf 1130500274633703462) (lf 106113677893777) (lf 106113677893777)) (node (lf 128107132035271) (lf 828753601907441700) (lf 128107132035271) (lf 128107132035271)) (lf 7449960527) (lf 102266124582956))) (node (node (node (lf 2483200005) (lf 9150611983537613340730) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 936825693675814920) (lf 59926672416781) (lf 59926672416781)) (node (lf 188022394601542) (lf 7969930285327948841008) (lf 188022394601542) (lf 188022394601542)) (lf 17248821441)) (node (node (lf 14161240211) (lf 138000520839176) (lf 14161240211) (lf 14161240211)) (node (lf 20669825044) (lf 972891874627551240) (lf 20669825044) (lf 20669825044)) (lf 53332287299617) (lf 3506485)) (node (node (lf 88521223397517) (lf 1130534358420930582) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663171) (lf 828752501456273430) (lf 1663171) (lf 1663171)) (lf 8781695141208057757862) (lf 3449251)) (node (node (lf 12013887651) (lf 1130507971483648042) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 891813892295540772) (lf 14698504387) (lf 14698504387)) (lf 2007267) (lf 8634058105779951190060))) (node (node (node (lf 10537279629) (lf 119860189937736) (lf 10537279629) (lf 10537279629)) (node (lf 103915460010125) (lf 101165807435784) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711885013) (lf 936859785516154954) (lf 16711885013) (lf 16711885013)) (lf 3260681)) (node (node (lf 152834129715218) (lf 138004682096648) (lf 152834129715218) (lf 152834129715218)) (node (lf 12953559227) (lf 7453151215494289850380) (lf 12953559227) (lf 12953559227)) (lf 9445746397716005191888) (lf 3227975)) (node (node (lf 2214846487) (lf 1103472079396962336) (lf 2214846487) (lf 2214846487)) (node (lf 14295834757) (lf 7674737329858134196246) (lf 14295834757) (lf 14295834757)) (lf 136904835915977) (lf 3506559)) (node (node (lf 1026915284114751620) (lf 138003608895536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 8781541981979301953572) (lf 5436465223) (lf 5436465223)) (lf 2007253) (lf 125356808634426))) (node (node (node (lf 1695919) (lf 9150611997831264501844) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 101166210138120) (lf 4228243495) (lf 4228243495)) (node (lf 122610245001371) (lf 999913479236878398) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 118759605141654) (lf 1130514566540247052) (lf 118759605141654) (lf 118759605141654)) (node (lf 864796144299262110) (lf 999903580276637708) (lf 864796144299262110) (lf 864796144299262110)) (lf 15772442819) (lf 3539285)) (node (node (lf 1318945) (lf 1103478676735262756) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 8560027928508030550048) (lf 1646665) (lf 1646665)) (lf 9224444023324234301610) (lf 123155772080156)) (node (node (lf 3288637449) (lf 1130522266477199422) (lf 3288637449) (lf 3288637449)) (node (lf 12396644407632502259728) (lf 891813892429758502) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 136904835801273) (lf 1638472)))) (node (node (node (node (lf 1335429) (lf 136355146301546) (lf 1335429) (lf 1335429)) (node (lf 129205167022243) (lf 138003609223256) (lf 129205167022243) (lf 129205167022243)) (node (lf 981901281160872082) (lf 891813893100847152) (lf 981901281160872082) (lf 981901281160872082)) (lf 2007261)) (node (node (lf 1204243) (lf 137998641561608) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 14899675144) (lf 105564995961004) (lf 105564995961004)) (lf 1810645) (lf 3522857)) (node (node (lf 981871590655615122) (lf 138003608666132) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288670369) (lf 1044936278552674324) (lf 106115288670369) (lf 106115288670369)) (lf 128108608643239) (lf 3441003)) (node (node (lf 15101075617) (lf 1103490771497566246) (lf 15101075617) (lf 15101075617)) (node (lf 15638143177) (lf 7969741127546529169444) (lf 15638143177) (lf 15638143177)) (lf 131407411994799) (lf 8265042159511796252716))) (node (node (node (lf 11074183301) (lf 136351925076026) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 936830091722391560) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973385289) (lf 999917876343930928) (lf 5973385289) (lf 5973385289)) (lf 3219847)) (node (node (lf 5704491029) (lf 134703462531080) (lf 5704491029) (lf 5704491029)) (node (lf 34638576115739) (lf 122060286918664) (lf 34638576115739) (lf 34638576115739)) (lf 123710025212121) (lf 3440955)) (node (node (lf 103914654638221) (lf 1130494776270176282) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161600707) (lf 828753600967917590) (lf 14161600707) (lf 14161600707)) (lf 1908841) (lf 3219847)) (node (node (lf 303139) (lf 138003608846378) (lf 303139) (lf 303139)) (node (lf 1712331) (lf 1044936279626416164) (lf 1712331) (lf 1712331)) (lf 2023651) (lf 9150593961442522431532))) (node (node (node (lf 11610988677) (lf 125357748158536) (lf 11610988677) (lf 11610988677)) (node (lf 8707655931444491223180) (lf 1044923081459761160) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16711885001) (lf 1044949475108126800) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 14563860629) (lf 1130488178260787212) (lf 14563860629) (lf 14563860629)) (node (lf 12953559197) (lf 8559955859918876213260) (lf 12953559197) (lf 12953559197)) (lf 9445746397715736690848) (lf 3162443)) (node (node (lf 4228112407) (lf 1130500274231050272) (lf 4228112407) (lf 4228112407)) (node (lf 1876101) (lf 7674593216869081333786) (lf 1876101) (lf 1876101)) (lf 1117020816129425608) (lf 102265050841116)) (node (node (lf 127005338427555) (lf 1130534360165761072) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449731143) (lf 999917875538624548) (lf 7449731143) (lf 7449731143)) (lf 206716307046488) (lf 136351925076026))) (node (node (node (lf 2214731789) (lf 8634103167064992415834) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 972868784883023880) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956933029609626) (lf 8781695118660283990078) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195163)) (node (node (lf 50029725442067) (lf 1130534357749841932) (lf 50029725442067) (lf 50029725442067)) (node (lf 105565935485086) (lf 7969930265536739541004) (lf 105565935485086) (lf 105565935485086)) (lf 13134568226422340206628) (lf 3359067)) (node (node (lf 10625756967207516225564) (lf 1103490771363348516) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 57730333745223) (lf 891813892027105312) (lf 57730333745223) (lf 57730333745223)) (lf 7315742821) (lf 102266124582956)) (node (node (lf 1333122667527847972) (lf 1130534361105285182) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 15101206735) (lf 122058140074022) (lf 15101206735) (lf 15101206735)) (lf 9187586568371679461560) (lf 126458065109076)))) (node (node (node (node (lf 1597603) (lf 105565599039546) (lf 1597603) (lf 1597603)) (node (lf 1053944578930204834) (lf 138004683014254) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12544200349672429731860) (lf 122058140155952) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1810621)) (node (node (lf 10134659219) (lf 134700912082952) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 936853181466918920) (lf 1466419) (lf 1466419)) (lf 123710025195679) (lf 3260715)) (node (node (lf 1286173) (lf 1130493676490096662) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 999907978860085268) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 135805324288199) (lf 3342703)) (node (node (lf 2886000675) (lf 1103496269055787046) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 828759099465662500) (lf 58829979639883) (lf 58829979639883)) (lf 131407076245678) (lf 8043735273822407524396))) (node (node (node (lf 4899086345) (lf 125357211287616) (lf 4899086345) (lf 4899086345)) (node (lf 95119232770189) (lf 747680004065902600) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120901705) (lf 972881985465417790) (lf 8120901705) (lf 8120901705)) (lf 3318163)) (node (node (lf 117108525670547) (lf 134704133701640) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414162721943142426) (lf 5903624713299868942348) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 123710025179297) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 138001058578458) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1646787) (lf 999895884366217238) (lf 1646787) (lf 1646787)) (lf 8121032807) (lf 3441021)) (node (node (lf 3020201989) (lf 1130507971886301232) (lf 3020201989) (lf 3020201989)) (node (lf 1810641) (lf 7969849213937586257956) (lf 1810641) (lf 1810641)) (lf 2056403) (lf 126455380754476))) (node (node (node (lf 385041) (lf 8412697198885266473044) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 101166075904008) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 1071975470918910040) (lf 50033349713947) (lf 50033349713947)) (lf 3244303)) (node (node (lf 12416458901) (lf 1130494775330652172) (lf 12416458901) (lf 12416458901)) (node (lf 35738356244527) (lf 8560027917512914272268) (lf 35738356244527) (lf 35738356244527)) (lf 7181475939) (lf 3178833)) (node (node (lf 14966595743) (lf 1130514567882424352) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106405347394) (lf 7674737332057157451802) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 61030211084363) (lf 125354795368476)) (node (node (lf 15436464295) (lf 138002669437008) (lf 15436464295) (lf 15436464295)) (node (lf 16040730831) (lf 7674611237864660615206) (lf 16040730831) (lf 16040730831)) (lf 141303956300009) (lf 123158187999296))) (node (node (node (lf 3288473609) (lf 9150639022727563657306) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 101166881308680) (lf 12819226795) (lf 12819226795)) (node (lf 6241869909) (lf 999917877820325958) (lf 6241869909) (lf 6241869909)) (lf 3490077)) (node (node (lf 10404224882845128286226) (lf 1103472078591655956) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 175926223028272) (lf 7674584206371291693076) (lf 175926223028272) (lf 175926223028272)) (lf 15638241507) (lf 3318163)) (node (node (lf 10805829789) (lf 1130517866685792292) (lf 10805829789) (lf 10805829789)) (node (lf 48933703852041) (lf 7674701306558673305632) (lf 48933703852041) (lf 48933703852041)) (lf 1941739) (lf 123156845821996)) (node (node (lf 58827831877675) (lf 138003609075782) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085524113) (lf 8560145025396877279270) (lf 123709085524113) (lf 123709085524113)) (lf 2056379) (lf 125358956118106)))) (node (node (node (node (lf 1409359877) (lf 8634058113476532584506) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 738667307118723080) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916693) (lf 8560145030894435418160) (lf 14295916693) (lf 14295916693)) (lf 3129406)) (node (node (lf 10403111059) (lf 134701314785288) (lf 10403111059) (lf 10403111059)) (node (lf 102266595197074) (lf 936857579513495560) (lf 102266595197074) (lf 102266595197074)) (lf 1008928926708908190) (lf 3375413)) (node (node (lf 18143888187405) (lf 1130507970141470742) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602263833815416992) (lf 999917874464882708) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 135805726941383) (lf 3252619)) (node (node (lf 15235063971) (lf 1130534359494672422) (lf 15235063971) (lf 15235063971)) (node (lf 1486246157188972619) (lf 7969786163542802956324) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 679987) (lf 9150539918246993887276))) (node (node (node (lf 1206980094371930116) (lf 8265096218100487585864) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 97318390243469) (lf 891797393312530440) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769417) (lf 972886383511928902) (lf 66526963769417) (lf 66526963769417)) (lf 3383707)) (node (node (lf 117108525670533) (lf 16443490312) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029082) (lf 6493920523659648335884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 123709890896033) (lf 3522881)) (node (node (lf 8117414155484147122316) (lf 1130517866014703642) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369674947) (lf 1044936278686892054) (lf 15369674947) (lf 15369674947)) (lf 7047258185) (lf 3359103)) (node (node (lf 94569074278532) (lf 1130514568956166192) (lf 94569074278532) (lf 94569074278532)) (node (lf 1941645) (lf 7674737337554715590692) (lf 1941645) (lf 1941645)) (lf 1728691) (lf 105565599039546))) (node (node (node (lf 1433745) (lf 123159530176596) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 972867685371379720) (lf 7449485359) (lf 7449485359)) (node (lf 122610379350171) (lf 7969885257028256448574) (lf 122610379350171) (lf 122610379350171)) (lf 3178773)) (node (node (lf 101165808402580) (lf 1130500272888872972) (lf 101165808402580) (lf 101165808402580)) (node (lf 4228341791) (lf 828759097855049740) (lf 4228341791) (lf 4228341791)) (lf 15369789603) (lf 3375445)) (node (node (lf 12819095703) (lf 1103473179177041956) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177416278210) (lf 999917874867535898) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 13355929156955920744490) (lf 8633941003393546321948)) (node (node (lf 7046750245) (lf 134705745166440) (lf 7046750245) (lf 7046750245)) (node (lf 14966972615) (lf 7674638259462424887334) (lf 14966972615) (lf 14966972615)) (lf 136905775456441) (lf 1572928))) (node (node (node (lf 5436219409) (lf 126458870415456) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 972874282441244680) (lf 16040583343) (lf 16040583343)) (node (lf 6241820701) (lf 8560262142076933308496) (lf 6241820701) (lf 6241820701)) (lf 3244321)) (node (node (lf 102815008792731) (lf 1103478675661520916) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421873) (lf 828753600833699860) (lf 106115691421873) (lf 106115691421873)) (lf 9003074085041039229092) (lf 3539297)) (node (node (lf 15100813471) (lf 1103509463061299236) (lf 15100813471) (lf 15100813471)) (node (lf 14027399367) (lf 999917875270189088) (lf 14027399367) (lf 14027399367)) (lf 1941677) (lf 1409068)) (node (node (lf 10994736881380318601250) (lf 1130517869235929162) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6107603027) (lf 8560226090190170095654) (lf 6107603027) (lf 6107603027)) (lf 2056429) (lf 136354072559706))))))
set_option maxRecDepth 524288 in
private def p28092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x365c1814db7833206fa6cfc05d1a3d18ae3158d9784fe17dc178827f0be6362e03285949a770f0c2ca4d2b8532367a315c62b028634ac69d8d8b1a1e004c00681bf1b55362e6cb8913028a245269dc62b1a56050c2fa85f71a5a0bc40338d3b028a128c4ad4d5b828625340a28147126234b448d462b9a36096c697862b03c236dc06b88931146223c0cb8091018e19a438986970b1207ec6ad8d8a9b6f078468d8d991b7236da319c6330b131964344805b0b120732348c72d0d2136e61e683cf1a5136de68d825f0bee35441434db58bea17cc4d58aa1135136ce0cb8509039936c638f86869b5f031c48d4dad80ee01c44464d8b80ee362c2ad88b49b57076c0f0889c8c5717dc0af8d2b05d20bc417980671b3218aa6d2c71f0c8918ae696862b1a77078444a462b819a34ec315867b1b4a078444c4da58bea05ac0b98119094a127c4874d3b84be194c02d83cd079e0784694c5f50be622d455088b08607346c12f862f0bee369c6d2830302be34b4695892f05d2252c1798145019a23ec08c8d3a860718bc6d28d1b0bea17cc48c8d290286051c0a5894b125e0c0c6878d4b00ce09dc00a8d4511ae260c1d6821f132a156c3dc4d298c5e346c6d3825f0bee016c329862b0cf636ac694894a9b5717dc2fa82e905e605cc2528499133536a62ad89949b4f17d42f983cd079e265455089909b4b01dc4504da38bea128c4cd4da180fe016a6cfc2a10d560ad26adc07700e2356c1d8888c9b3b01941784d9b8bea17cc55088e5076227d26ccc07b00ee22626c5cd2f1b15365e0a3814b125136564ca850913e1364e397864c994317d42f9892f127a1424550893a8e3716842fd8ca10e3518fe31f861e9b2327d46c38a069b1f02146c6c02b00a5362e03b88a29b131cbc3494d8787be35da6c2c1450236016c01f8d838ca61cb43254d81879a0f3c4f846398d96016c31c865c9aff195c02d4d7d80b60d5c32b8d7b8e3e1b1a6bcc1930431359e30185fd0bee359a6bbc5f5094535d600982189ae7352c4a74d718bea17cc1e683cf1adf26fc55089ba9adb2a844fb4d6b8bee05541784d6980fe0f2414346378c6e0f2445c462f84f6345c3174d67863e0ba26b2c69d00b5358e38f86669ac317cc41d85831071357e333871f0cad1a7631986588c6f097c6ad828780b6196c14386370d3935762ad89229ab701fc03b88b89ab31cb43324d239a461902317c62f1aab09ec0e8462f84f6355468d85f50be6005c6ab80650286058c0aa83ad135e064c4be862f138d19ce38986728c5f079c10e88b504ca0f342ad81fb0d2618bc32a805b00f6256a6abc27b1a6535562fb85f3034208626a9c5f706020ba2319c6330cd2031a6a4c2711a65346e68d8d489aa30bcc1744d4f84f60bc26a6c14b018d352e0938d369a9334cc03385f51a4d351e397866e9a8b180c2ff85f70be6094412a82771a81350e12a8d418336086269fc3db09451b0e39686c29a7b05542fb8271060e0bb269dc16b1a73016c691867a9a6f17dc2fa81109a6b0bc4138831e860717dc0aa830305d934ce2fb82f09a63056c68746618cfa1cbc3304d2f8bee17cc0e4468b8c6e1a2a386c7430e6a1c32696c5f70bea34920e4c277042907060e0800f039134ae2fb8d2986060ba2693c4a3142d349604f81149a471cb43294d21822e046408d891111de347e01480529a3b27f45508a049a37058c50b4d1984f6345e0cc81d09a2b323c2e74d13864a0d82688c011002e06fa30ec61d0c7f1cfc31f87318e6217ea687c5f70bea0452175c3df09450ba6175806305d133ee03282ec8d5733ec3554d0d834606942e04187859e124c0c34d0b8b8611142a385e88c7b18f43944d098e46341e39a86a09a0b0a0417b4d038c561b5c1f44d0180ce128267fcccf00311a8e05d813a8c771a8c17c863b0d7533f639f8cfb8e821a7a67cc2a319a317ec66886a28dc71c9c37146ef8e821bba67bc18b09a133d621386df0dd31d043744cf38bee0afc160829b042533c633a8cef8e4e1a8a676c493008e062409e4187830e011c09e4ca78b6a169c6534ceb859e1862674c2770421339e13a821299cb06740cd8cdc99c70afc66e819b19c309dc1094cdf833608d41084aa187b20cb41d6436f86de2a9c1b58aa08be3188c2f8436f954a2aac1b78a9e858717dc16482c299bb17dc1614cdb859a1862552c37506d22a9266cc7130cd1145e1ec835f0a1b143428b85c099af05840644cd589ea334e2fd870319a31c9c39b4ccf833a067c2e04ccd87b20d72665c5f3118233261ed83ac998f17a42e48364998b0f8c0344cc3813a103a58bc48b07812bce58f8af3084a2c5a660c157093532fe2e485ee997b11242f84cbb8b8617c265cc4bb196f0f541fc4cb5852632ce03181909963021c1878292898b09cc2cb44bf898a12fc30c44b9897212c430c449d87a60dfc192835e893312740328498995f055c25d83d5093d32b62fd82f70e661cd435c4cab8afe16dc2d48ca989260b4430c4ca7859e32962498618994717ec3778ca18e821cc264fc1a1042132762e884ef19371c8c380c7350e0132662db85a9192f15fc64ac48b0c31324e2e88c918c3a323e3908c8d8e821cfa645c0a7021d322613e81d0990f10d4218885e990b101c204801883b3068413a81d8990711d4640c40108b11f9621a84370fc9) (q (ReplayFast.packedGroup 6 0x24c42ca89451b82156c5508ca10a5a202a71fc14304ce17d404a8e010cfe199c38f86b305c203c43fe4e1d82ce030c2c281650506050c031892f131a02547008e1d0cfe199c46b811702321c7c47d86b31b3e38fc4c182631c870ac41704e4180ca018c6dc4e3f9c3608dc6de89869c3b1614497828300ea050c03185f30bee046c0b58d630d020ac438989830ca2085410d8e19803a00f26b1c0950d1203da4f3c3671c3227942c281670186059403285f5093212cc4f384251ac538661b3806506da358e6ec89e08d1317d4337872f0cfa19c66f2816c85af0eec268428385e601d42c2814300ba018c16b8671125e380433286690e5a1c4c32586590d12016c14189610042079c4c3898b051a387410d8d6311ad0a0e2c2892f05e601d402e80630506261c479828d11ae086c00e8d628d13266c0b1898d05ea38644c346718b0a017403181e10ce20a4c49946718286078403a8e010cd21c4c32c86891bf207743384dd78a0216626b1c11b007925964da8e0b130119c60a1806500c617cc4b4819704c2016c0e68d710a0216644e742d785e60b5c301860102ce161409e81431bae38040ee81e10cce1c7c3388095022e018c07b896512d2271c0fa81631c1925960318e1b1b1a25f44b281631ac625b26ebc58500c607840ee8dd712650b5e301860102ce161409e811700ea050c49780951c0219a433387130e3e196433880f701f20b5c1d9899485af050c4cd8163131a1f7416b839700b538f61318259136d38ee03280630be60f2c1e689f7142e38b629085988b0b05742c2899b1c6625f46f689af01d606bc03280630bea17cc0f581d1142a005c71683ad1c73285c71bc55b1405371600e801f11ae371447d4e3584d626d2719c0631a2d27ee2908e2d12e207ac4fd4e318bea17cc717c327075938b603280630be614542cc458582ba34b4492858502ba38ae0f089c68f8717d42fb82db0f8538a64ab8aa112a91616031805d052605440ee8de302ba0bcc2c2897d02ba382c4d74e27929a382c4a44de380ba018c03a806d1292378c468458581d606bc0a8815d0286019403185850e2619a4340895b028617d42fb80c702d6023c08b81128b0b09840cb85f30cb21a2402d81cd0a0216142cc8a169ac702540a582b101ee38046b186709a831f7440a46998dee1a624b4c5f30bee25a46a089a29c4b09cc2cc4e219c422512705c19b1c15388e03383f89c430ac44da4e1f83360942365c6b70d95387612b80831c36260c131898d06020a4a70dc5f30bee08c410a4e198be60f0c6d3899f1c2f09cc2ca4e159b06016a709c02b046e38460cd81be9c1f195402d4e0d93460ac44db4e0b8be617dc11682169c13045c0b54e07856203da702c06d007a00e4701cda50c9d380604a80c69bff0ac40fc4dfd88ea100422d4dfb84e20bb26fcc0631bd537de6878099028137d614282fa9be7180c30085f50bee0034017802b022604540a881409be30b6c17b4def84da08626f6c5f30bee0b72356c7350d5919fe03a814702d6031c6b1867e9bd701741494de98106378a6f3c0870525377e1e98dd9864a0d726ebc92d1b1b020c11f828c926f09bc14948f3810608fc6c64759831e134216ec1a104ea08620d7c60305ba059c30089371bae04ec4798dd90fba373c2fe82d5063216942f985b70eb202bc3f8842301aa06bc4894dd79bbe0574687808f0bea17dc08881171bb224dc16e8dd70fba052406386650e5a19ec0b78de5894a12626efcdd9126e0b746eb8d2d02ce06bc4874dd79a5a059c6f28ddf0bfa180c3ee8dcf05aa059c6eb831a9bcb17d42f98d2d0c0618042fb891703621df46f286a1022118d634c800b0dee18d26f2cd2d1bbd378e11f82909bc309bc0e84d398ba223d62fd87230e6a1cca350c05102810b7649b8ddd1bb21f746e785f50bee0b7416f86a111ea060c0be818f022223cc00f8941093e32bc1e183df127e24ec03c836d1a47016c691803891eb37642fa87dd1b9e17dc44a81510222062c24c88c08d4324dc49488f51a5a24540d7c0910c0637643ee8dcf0bfa0b5418c8ddd0be60b7c16e8937018e0aa40708669101e10ac38982990ba61a5c39187350d421ab415082b7035e06c40fd49379bb217d42fb89370132044c687812502ba37820b8cd3902e1378630187dd1b9e17f416a831901760aa406d85f30fe2203c2188a0e926f37643ee8dcf05aa180c2fe8937062e035c18d49379bb21f746e78895015624dc1548ddd0be6203c14c82a30d521b0439585d103d607944968ddb125d377e0ae89249bbb17cc2fb87ca8c7b18f43724ddb84de345a6ecc5f71bb217cc3e5473f8e7e1c826ecc299056a1ac436087490c3d375e2fa85f7022a044430186010026003404c81bf047e05026eac303130d1bc639a86f08e4b1c9c392465b8cb6016a370c7350dc1374e14c82a29ba30eb44f147dd85e617cc2fb87dd0f95373e2f985f7102a1f762f982db0fb9373614c82a09b97278c1e689ee9b8f17cc2fb8dc69b93056c1784dc7842e085400980631a1d34b60ac8d2c9b8b17d42fb80990252044a6e1c3d70b291cfe3a0873f0c3d3706498855b127918ae1408dc10c5e18ac4c581e1115537062fb827f05e218ac14081551acd36fe1eb80689b17362c1784dbd83ce25826ddc27f1b7317cc2ca4d97813234c2315c2810c56) (ReplayFast.packedGroup 6 0xa0c03280630be6166448089550236239447989fa82cb03b42c282831bda050c2fb89af121e241c0b28d1d1a36099402d86530e5a19ec0fe8d5112b507f62c282831bda03b44878143135e241c0b28d1d1a36099402d86550e5e1a4c2fa85f3022e03c40fe89f69a3b19fc141858502ca354c076806500c624044e94907850603b44878ded135e050c2fa85f302be27a4158826300b6241c32a872f0cde1a4c72080f7000a07fc4fb8a1712db2a8471b490f8bea17cc4fb8e3b1bc5241e08b82831bda03b44d7815f13d2098c15881430bea17cc02d86550e5e1a4c72089f7142e07f64ad8aa10232046c501890f11da156c6cf821b03f920ce2fa85f31a3903b672985f5120e03b42fb8821120e03b46b58de5028620cc4b681631c8a358c48f496d920e35ac6e88e41028638a44b6805a9c5320cc4838e289067241c0778832920f379448340ed81da35ac6f28dd11c820a0c6f681431cb2016c4b681631cb7269c13289ee92db0a0c6f6858502ca25b468d4e599bca050c2fa86530e5a19ec71486711c8938a6329872d0cf635ac33f8585028617dc0b28d5312a235466a8816a9ad73794061815f1c5103b66f280ed1066241e0b38d6a906720cc0b1890692db09944d749079066199433f4833822e37946e88e410cfe0a0c6f68143134e27bc4a982650232046c02d890711c619544798d9f0e5e25b410d862d0d2620ca72bce5701fa02544924e57856226ba72ace2f0781394e72080650bea17cc7178e3e9ca3253408c88fc9c9f008401c4e4d86da00e248bc91b119a245c6cf8d67832a359a6f2c2831bda37440a18e411c42016c32b871f0cce38cc7208de51c7e0a0c6f68dd10286388402d86550e5e1a4c1588e4f03f2086c7264e4f8506018c0c981d09c9b19fc725c05d00c60a42724c50103ad38fe1418ded0b0a38d60d78dc112890e862ad83a0855f0abc38d4e2d8b0a0a0c6f68931028638b2719c2831bda16144988143135e38b60b08e01123538861318e349bcb01942fa85f3075a005c141806303a137467208353050637b42c28143079e0f1c6c08945136a346c50b8a0d076227bc0ab816111de0ac44ae89270236358a494cde507d51f766d286da8cff19fc3ee89b702c6271a48cc55b073924062f98e2c8733098c1588007001203f41cc81fe8fbb161433f8933050637b44d182b10286180c2ff87dd129e271c0b0891d1ac6045c08c811b1202237c719824d1b3d1f760ab89c68cff019403185f30b2a19fc141862f1ba21f741418ded0c5e19fc2c286030bfa17cc2fb8e211c7e24a44a6831b0562246440a4ca1879a328271fc157050638cc0f3897c8fbb19fc3ee8e2192ba055c50b47dd850619fc3178ded1ba21f7471f89198ab601942fa85f31232055c7178956923301942fa85f3123132862fa85f31c42328271fc94d02ae26ba710c3cf02ae35b26f1caa11405374672289e890670a0c6f689a700ca17d42f98021032a002c0fd83210ab6374233fc5fd0c06059c14180650be6018c2ca862f063637b42c285f50bee378c1428833102e20ec0fb893101ea03c44d781610cfe246a6f1c2831bda01942f980630b2a18bc48a85fd0c06059c18d85850286378c2f985f7050e205c41d85871c4227ba6f1c2f50506079c6f14d819b0227f41e58a049c5327a40b0891e9c4f194c02d4de39c6625b248ace3d04ba269a141c06500c617cc2ca828285c3272c28989ba85070a0c0af82e10f971f2c134826b13191f2e4cf826713dd0b861708a170f960a0c0af82e10b0a17d42f9899b13d2250448a89af0562378c70ec3cd079e35b66b68a029bc724544d78197028601942fa85f300b61954397869303fe156c48cce2f1405245603185f30bee0864489c19b03ba25f23eac55b073d1f2e141815305c201d44ad428385c20a0c49242e1850616142f985f702c6058448f8913123207840ee891d122e382c48d82b11c82249c170871d8b061f2a170c28302c224640f0891d1c8216144898163123e077448b8e0b12360ac4170826702ae245403a81430e3a249c2fa85b50b5a17cc2fb81ff10521a4c296872f1542195449183cd00b51c760b082831232078448e8e410b0a244c0b1891f03ba245c705891b056217dc41585f50b6a16b42f989270a5a156c550892285c3018c2f985f70326065c10c891a85070a0c3ea871d05c23872650c5f50be60f341e78e288d67086c10a42e18b0a32840ee81e104ce050c03280630be638fc4a78de31c4e065c15882e10d661ad438f87130d0e16240e68dd712b938fe0f081571c7e277418789c69ad7018c6b54e4780c6165270ec063050635ae7228d6a8e3b0a0c70e871d1c8b055c0b189528e3b018c1418e1d1ad5168639a871d0b4135ae4f48d6b12b5387617987d5050616146508e1d1c7f017403181e10526271a70ec2670286017403181571c0219a4389869703c207744a78e27051a065c1588d67843607e2650c94102ae24a23eac2831296055c4cd43038bea1f52141c28319420c0c6a9898a86070a0c650816700ca018c2f989871ace16541814ca19942058c7154ca182c619966a989dc85070a0c03a8585028638740f08ca1127226dc04a8e010cfe199408b811b0e5a279c4718641007223cc010896c994338740ee81e10b5a0a0c2c2806500c617d42da85f31c7e06bc499892d1c16))) (q (q (ReplayFast.packedGroup 6 0x2450a897d03f2066427e80330436070a71fc5f30bea2a846ee8a1713ee0f3c132805b0ca61cb432086570e3e1b1c71986d700ae09bc6f183e9140d38ee7248d509c67285c4fb83cf13361424715cd2106ad27764d78ded133627747154ddd8be617d455089f706da0ebc50349dd84da19fa4adc9e7142e280c4ee807500ee01b44ad89c711da34f44f48e1b135e156c1588ddc9c5b14b4414c5091051386e1368e1a93bb279c5018e2d0ccb27a44ee899b0cca18ba4eece2b00ae17dc13889dd05d938b64f38a17079a0534135805b0caa1cbc33786930da238b46f688f1135d38b64f38a17079a0534135805b0caa1cbc349899b1c5a26bc2ad82b1032e07fa716c99b13ce285c1e6814d04d6016c71586530e5a192c2f985f704da386c10a88ed043635aa077c0ef001538a602d86530e5a1b5c703c36d07d1379610f8d6a9bab37544c549d393c20bb418089d29bc70f446e8c08b00d127be68d89ee9b3f267c6cdc1e1139d340e02d8d030ca535ae00e8040922701d403b891312ad359e030829293cf279c6b38d6a8d2b369434a4d6b87ba36e24f3cd67120e279c6b3c27304fa271c6b1c1e11335279e2f989e70b2935761e283231aa30db41ab49e79406281c4f38ca113d1277618089dc9943015c69949e787c227dc1b68323078a01e42f9814d0cfe26bc131805b0cae1c7c3638357123314042c9467f8be617dc6f6867e91bf01dc03688de922734f44df46458c0617fc2f985f7042a0864034819b0c89243e0008038921318042ff83c0920f0f5c6dc48cd843a18aa344c27f05e119fe10c8913133519c61ee85948cbb09fc2ca4645810a095231ac5f70be609e410c80170bea0f741d6417d8be617dc4d58ded04f205f22c2c3d7050717cc0fec2790b2905f610c8995033601660ee897280af17cc03180650b0a0164036807900ae233c49f83b10b2a38fa0bccded135d015e02c806d00f2015c6cd81fd02ae280c0fe815700c601941418db9142e37b44d7815513d20ac42f985f70ab605f46a0405783fa055c02c807900da01dc0768a0300ae271a076c8ed0762281a02bc2831bda016403681fd02ae26bc0aa89e90562054c49280951c82015c0318323142e23b42ad80ed12fa23cc0bc8d8c83fb016403a806d11a201e41dd895881db00840ca863503fd0166141858500ca018c2fa85f301da016449d8aa1120238fa02cc0ed050637b40a1806500c601640fe815302aa055c338890f00b61954397866f0d261b4433f89010be617d433f8aa1135e1914650809501fa0ac432e4645924e19144f7467f924226a44f08645812a18c615880fc83fb016407682830286019403185f50be617dc322816302c219c4720863103fa2a8433f88cd0cde1cbc32a805b0d12372c158881f1ac6161c4ae48cd81f203ec04a82b1123d19fe0318065050603b446646319c8219140b1805901da17d42f985f7120e18c433f8aa11b960ac440f85871232257233fc9fd12aa36041e4811b1b3518c64838e4100c6019414180ed0c8a058c338816100b219fc0a1805d0bea17cc02d86530caa1cb439786410cde1a4c368863112122a84650809501fa0ac44a989e313ce0e84690c0030071328648f892307320e82484c9e105622422483ce4100c6019414180ed0c8a23360b186711bda23344834645850637b43228e4100c6019407686711a36099433f896d9aa62692322ce41050619fc076890f00b237b40a1805b0c8a354c68d8ca112da17cc2fa8aa10286016c32a872f0da2194c396864100b234841d089d49a430194190800306ba34761b38038994303b44e9496d850637b44d246458caa1cbc36886930cde050c2fa85f30c8a03ec07c800712da0ac44f089ef15420e844f1496d8caa1cbc368839b1b6919160a1805d0bea17cc4d786310c8a27843eacaa10cbb1f544f146458bea17cc2fb82b1121225b440f463192ba27bc69082b1043603f400281f882cb197402d405981da0a0c6f6814300ca018c2fa85f300b205540ab89e90ce226bc487805b0caa1cbc33786930da239044fb8aa1142e23c4501405981da0a0c0a1806500c617d42f9816502c6058402c86710c8a32840fe8aa11202372c15886891ac618c2344c927079a248a0fec16102c603b41418ded0286255434481fc994337b44d48901119919c6338826304ca278448089ee8ce337b44d389a912023882322c05902ca05840b180ed050637b40a1806500c617d42f9805b0caa1cbc337869303fa2a8448086450ce203dc002809503fe3574493467182ca016432286530e5a19ec0b181430bea0ac433889528c8b195c38f86671c5907f649089a913c20254703405983fa390402c86319942257202cc2831bda03b4466805901de03c408b867f00ca046408d891907920f346cd890b11ce27c44798d9f12e6086c010819503f21a5438f86310c8a002c01c89fb86420d9c1ae4919823620cc47783c507762832466cdb5079a26d20fec16502c60a0c6f681fd119a245e7108e5a919b05940fe80f101da19fc0a185f50be6016c32a86570e5e1c7c33786930da2199c4838909154223344ae8e4512ae23c61cc8918919b03c408b81610cfe0a0c6f681430232046c70088f1119a23cc48b4909822e255408c811b121223944798d9f1ace25c2483c14300b6195c38f86671c6507f608b80ed0cfe) (ReplayFast.packedGroup 6 0xe6c7248db48cff0e6c50140098cca03bc72883c3029a1f2c02d89f7133619fc1b386570e3e1a1c190800906c214040e64e778caa1cbc349866f029a20cc4b283991ced19fe2f985f51542195439786d11a4239dc1e1806701de19fa73bc6550e5e1b441e180ef073620ca33fc67f14060e844d74d218ca61cb43208d209ca305341e180670be617dc1ee83e113e22644133805b0ca61954396872f0c9619bc34986d10736000c1cc88e59352386c10a88e513bb086c0204971829a0e644d481dd1c1625c2332c9e90cca385c3e583c7029a016c70b86570e3e1b1c329872d0c82285c1b683c71a423544284899a8ccb19944f448fb8d8a1cbc368839a8ccb0db41e3814d13ba1f2c02d86530caa195c396872f0e3e190433786c71ca2199406580390006007c6a889110a1223ea332c0ef00ae1992728c14d00b61954397866f00ce03bc33f8e5693bb0f740a683c707ca18042ff89dd00b6098c13389831c93386c1e049dd87ba019c1e385f30caa195c397871f0cde1b1c0be89191aa11996064814d00ce17cc2fb8013011e025c10c80fd01f20ac4728417d829a03bc003832301fa0ac40be40ef80ae19944ee80ef00d601d403b807912a6253c1388d3d12b238ce1ea806881df19942fa805701de128a4a9c5f513ca32bc4a94d958bee051417889529a07020c73c49d78bea32bc69e89e48e3b17d42f983ac81df277433283df07c603bc4f0871d137618bc4e9c1e113211c7602b80670bee277433283df13a603be4ee866507c60f5407789e50e3a270c31789d583c2266238ec05700ce17dc4ee866507aa03bc4f282ed0602275a077c9dd0cca0f8c4f783db078617cc2fb836d01de09944ea871d0c5e278c2ad882d01e6340a38ec66507c627544ee89ef01de09941ed83c30be617dc72c855b0e3a016c079882c93ab277433283db1b2a278c6a989d49b2b36544ee866507c627bc07785f30bee39aa6cac3c313ba19941f189ef01de0994079805b0e3b194c39686d7125103be33283e313ba03bc38e8ded0c5e269a38ec66507c603bc4ee89ef07b60f7c1e185b50b5a14b44b68d9501e61c74415c5f7105536567248d5b84be09a44c3496d934623460f0898281df27740778ded12da269a077c9dd0cca0f8c4f783db07be0f541e185b50b5a14b473b8d951cf603bc70d89a7130634f41348e331ab618e2077c9dd11c603bc69e814511a139ee30085ff00760f026cac5f71b2939de4ee86650786019c02b85f701e603c471680ef1c36269c1768301134903be4ee866507c627bc1ed83c311b6235c13480ee9c5b007401f864d0e5e1b6449449dd8cca015c2fa89dd00ea01e47168d91195e25566c389549cdf0f541ef89f49c5b19944ee807500da01e473b8077129e39d4158806b00ae39bc73c83b31c5939e613780689cdf19941ed8e6e9cef17d44748caf11a138b61a985f50b6a16b42f985f71c2e14b47168caf12ae25744a5855b105138b64ff8a0d0ab638b24a7c5f5129e32bc4e14e758bea39cc657894d1c362342739c8e91c3626b2738c9b51c3623ba737c9dd00f201b403b86650be617dc1ea8a1513fe270c4748e1b135a39b61588e6b8ab620b2478c66f0d261b444784e2d86a616d42d685f30bee38b44cc4e698bea17cc717c3db1c5d235646a899893bb17d433280571a7e199402b85f513ba0f0c251490184fa240240ac2f51029385e2f98e169cbf0d4c1e583c71b0227fc483827304fa39626cdc1e1132927764ee8263029a199402b85f500b61954397866f0d261b446cd8e6911e2397a734cd9b0cca015c2fa8e65094538fe2f98e3e9ccf09bc6dc42e183c207941704e6587be0f8c4fe4d9b8cca015c2fa8d9b094528061b8836d140212cc4ff4d9b93ba098c0a6805b0caa1cbc33786930da2366c47886530e5a1b5c33283d51c0e27fa731c0611cc3019c1484d959b2a20aa478c14d11e138fe13e85949b372774131814d00b6194c39686d70cca24a402b85f5094628561ea83e3141924a62fa892893bb19944ee85f500ae34fa4eec66500ae25f46cd8a1504d6053433280570bea016c329872d0dae27746f68e3f1cb737b42fa8e5b1aef015c6bb4e5b87aa26b4494c36d1251277650a826b029a199472280ef1cb6277272fc2eb13e1277633289dd1cbb015c2fa82eb1321277602b85f505d6277272dc26b029a39267248e59932a07844df4e4980ae17d44b989871c92394e03384a29c9317cc2fb8219033636f24b9c05b0cae1c7c36380570bea14246ae84a307aa23560f089c281df016c33280570be617dc1368e0b1c36085410c821b032603bc6c386530e5a192c6b588e481df016c32a872f0c5a194c396864b11aa00840ee899511ae0c8c07748d58caa1cbc31686530e5a192c4b988d506460074077c0ef00793916135814d00b6195c38f86c700ae17d44d589831c6638fe17589a89c67015c2fa85091aba26b46eec3d509452856332897d1429366e6c38d80942b26d46f6899f1b3625964da8ded133e07744b249e784ba099c4c349dd83c226ea4bec5f500ae256e1f184a28ccb279c4ad89dd0cca03b6076814d056225f2076c06d00f203b24beca1704ca37742f985f5154227dc1e7805b0ca6195c396871f0c821b1c7198e3f138e25f438ec5f30bee1c724bec05b0cae1c7c36386550e5e1a4c1ab81ed03ce)) (q (ReplayFast.packedGroup 6 0x3bc34483df13ed1a262fa85f7123e26a21ccc2e101de00240be839907be358a1ccc5b50b5a243c4fe42e1800e00244dd82e11aee271a170c00707be271a0bec0570bee1a24004800701de0b840be8ded1c7e24541f183dd07c234844f889e1073226a20bec00905c2245c00385f312a205f44c649519042002417089170be6165413c88d0922f0f844e942e1800e17cc4dd83e11202261c0bec2e10b21002600380ef0b6a16b41a9817d001218bc68d890f8a5a3652004c00900ae17d4699817d121e37b448b482185622082487c00702fa002407783530b5a16d429680570bea128c4e38d950c6b07844cf417d801217cc32e80091c7e015c2fa8d3306da05f431a8821056207844c64635800e38f402d86550e5e19bc329872d0c8207d40778e0d121d05f6003895102fa279c12d898c82fb254400485f300b6234431a82791bae05f24a8c007136e268c31a827912a1002600380ef0bea17cc4fa8ded001218bc69e814d1a4227bc4d383db1ab7278c2ad88749a7b001c4fa8ded001218bc48bc9171c51208607780ed8bea17dc410400980ce015c2fb83e31a7a019c02b85f705e20f7403380070be603b41ee89f51bda019c00385f3134e268c12e800893eb0d4c07785b50b5a27d42968d5b029a27bc6cac5f50be621d42c188729ab7001c4fa8e290f96356c68d49f580ce015c2fb83e313ea34f61788d2093eb019c02b85f705e20f74033800712a226344b8c1e1136d254600385f313ce0022076ce3d0013254402d400780ae00246f6826f000e0f0c07689711b7227d44f783cd1ba21b1a4fac0ef00ae27dc4ebcd8712c925c607683c304de0d4c1e586c71bc6385c6c046c79c6227fa076c3c3078e0f241e28833120238c44f84007801209bc02b800701da05346ca8d3d13ae3482076c00904de015c2fb82f101da001c004826f1bda03bc02b86c71b7236d46e889e48d8f39bc36389f713ca0f4c4f046c787ae0f844fa40ed801209bc02b85f705e2001c004826f1bda03bc02b80ed1b72245c02d86550e5e1b444b886c681db001c0048ded11ca245c02d80ed13ca0f544f440ed8caa1cbc368800711ca00246f680ef1bba03b41ea83db142a0e844ff48e587c62392363c9a713ca27bc6f183a113c5001e004826f00ae17d400386c7029a365469e8d3389463482363c6c70012015c1378d328d8f001c00480570d8e38fc6da89e91b0e27826dacded01de015c2fa8d79894627de2fa85f30bee27dc4d78a17154235e2363c007001237b407786c7122e016c32a872f0da225c44d389ef074238c44f149718caa1cbc36880091bda015c2fa84a301db03bc50b89af01da0e8450146c79cce0022003c00904de015c2fb82f1000d0e8619183a0800f001c363814d1a420f7c4f046c7800e00246f68971122e03bc2fa85f300b6195439786d10d8e269c3eac9e10faa27ba363c0091bda001c07785f50bee1b1c48fc2b110411b1e4d783df1351001e0048057000e05340a58db5123d001e0048ded12e2245c077805b0caa1cbc368800713d20f6c4f1839b86460e6a003c0091bda25c448b805b0cae1c7c36386550e5e19bc13780ef1bba0ac407e80071c7537766f689af0ca61cb436b8e5a9b6b37846a4c013019125c60048ded01de0f8c1ee83e11a4225c44f089a913e2098c1ccc05b0caa1cbc33786930da20e62690c14d13d125c61ee83e3001237b44b8805b13d2266613189ae92e3002413785f312a324640bec6570e3e1b1c32a872f0cde35746a8817d13c524a602b82710bee0bb41808d3d12a1002600488fb80ae3522004c00911f6279402b85f51bba27a247dc0570bea23ec1e184a3125125966c083af13e924a62fa85f31252387450b49298786385a47dc8fb001235dc07785f50b6a16b41ea83df07c6285473789990a5a24a247dc99b001223ec70b87cb01de17d42f985f712e20d4c55089651a4235e61588e37103d348602b89fb940e26bc045839e92cb053402d86550e5e1b44349866f01de25941cc883292e303bc2fa85b50b5a14b44fb8a171253142443948fb801223ec3e5892913ee0f4c50349298b6a16b41a9852d1336053402d86570e3e1a1c03380ef0bea17cc2fb8a170a12207415889af1af207321ccc399073523ee00488e587ae281a02cc5f3123100260048059078635da02cc059131a002402b85f5094603bc1ef83e307b627844f789e30a120c8c47d8d5c8ccb1cbc368405980b20f0c1e383c9078a385c41940598012015c2fa805909450e7e136806880b3053400483df07c61f2c02d86530e5a1b5c02c8929132101660a6805b0caa1cbc36886530e5a192c1ed83df00ce03bc2f985f700b20db473289f1073e0e6c2ad800311c901660a6805b0caa1cbc36886930cde0f8c1ef83db01de01644f88971073501660a6805b0caa1cbc33786530e5a19040778e77029a016c32b871f0d8e259472285091c16357402c40098cca19fc00489e88cff17d42f983c51ad9002600486651c2e1f2c4fb85f30bea2a840a6805b0caa1cbc36880ef0cfe27ec6908e49142d348632a872f0da203bc6da467f9a4219fa73bc2b1121f243c07e467f8be617d455086550e5e1b44077867e9ca3020c034400993d20f0c33280ef0bea17cc0a68e510f96016c32a872f0da227dc5508e77001236d4724c3a1140536d61f286010bfe) (ReplayFast.packedGroup 6 0xf0c02d8d5f1b5d207603c83c300ce001c0d785f50be617dc49d8945154237047058e1b042a24b4467821b00b600846c180408fab0db403c83c30012242c00f8d228f0703b43c182e10f8717d42fb80570d250b862fb80670be617d402b8115002608640478d2d000e06bc3ea83db05c21a260a789271246156c48d42e19c4201e41e18007035e0b843e1805b0cae1c7c33386890a1218ce063892685c301e41e18067001228144ca82e10c66248a3eacd2d0bee019c2f985f500ae04540098219011e01e43ea481392ba352c47747d5800e03ec7108a17135e266c4928633832e18ca3e1c9b50a12260a3c1c0790786001c0d7894504d61e0c6f68dc107b603ec7144783800e25140d7892f0f0637041ed89408f07001c34ece0b03ba24b2322c007128103b600380570c0618042fa85f704e619142f982730b2a1a7407688e48d3b001c1f180fb07c20f0c31c86c704e6015c2fa85f7073224ec1318d2d022a016c490808f0d3903b61f183dd140603b46f6800707c603ec1e186390d8e09cc02b85f50bee1e0c08a801303a614044cc80088f0703b46f6800707c603ec1e186390d8e09cc498826301dd03b61f183dd1406001c1f180fb078609cc02b85f50be617dc0768115002608643c1826304ce260a3c1c6390d8e09cc07740ed800e0f8c07d83c30c721b1c13985f3125e099c0764645927234dc08a80990c8a0f8c4f446d19a6e045404c86458c8a01a2363c00700ae01d4036807912b223a46a5893e8d27045433fc0131bc119160418087028118e61eb8e1682f3001c02b85f50be617dc49c8179134d0e6600380570bea17cc2fb893b02f226a2170c00700ae17d42f985f7127a26ac0bccd75022903ee0a789251a5a2502077c5f301db2464004c6391ab9001e02b85f50be603bc003806b00ee01e400480ed11be270c1d8891302f2346c317867f130e26ec1e986451346156c01b81e501f621120bcc27f1b7d03b6004800700ea24a2004c00700f201dc03a80ed000e002403c807512a627a2004c05701de001c03b806d00f20024170839904de378c0bc806b0bea17cc2fb82b1103e39e41ea8e3700ae03bc003807700da01e400482e100d60e6473c83d5142d0e660bc80ef000e01dc036807900120b841cc88e313de26341d889e30ab61a4c0bc800913de03bc003807700da01e417088e30762278c2ad85f50be600dc0f28845070e27b2349c98d13de17d42da85ad0be614b44f0850910e10e664108179800e01dc03c807501da001c036807900ea39d40bc800700da01d403c8e75001239c402b89fb01de001c03b806d00f2002417085b50b5a0f4c48742e18bea17cc2fb89c313ca283473982b1103e281c2ad89ff07b61b1a07dc3871395002600483d71c2e001c03b807500f203b64a789c68013001c03c807700d6015c4e1827311ca01a2003c00701da002407d8d1b0c5e0a0c0f08da681f7002407683c31b750026076800701de180c2fa85fd0be617dc07d82e105060e6400482b1103e161c50b8caf0636257417a8812801303b417080090bea17cc6e589ef15420f3c4b242e181da0b8413e85f31a750b8607683c300ae17d417084a313d10b86368869305c203ec00380ef00ae180c2fa85fd0bee0ac43c18caf0636204c17a89548f07358c17046d18d260b8407d80ed07961b441d789e28da303b41e5800701de0ac43688e691cbd1b460fa86030bea17fc2fb8a0307620944476821f0f051a4e00480571b2203b400483cb13fe39a450343038f860c0a07dc0ed0012001c02b80fb050618d41e783cd13ae19be2fa85f31ad918d64da8ded0c690e6607680090bea17cc50683cf079a259455089fe850735c44e740fb81da03ec4be89ae81f70f0c14140ed800e0b8407680fb0c5e0e622c2c06705e103ee076827f194103b61708009000e03bc2fa85f3103a16146f6891500b6195439786d101f619bc34980ed0fa91a4e33780fb0012207417080070b0a37b448a805b0caa1cbc36886530e5a192c077869313ca27bc1d089e3076237944714693904219ba076c2b101d919be2c28ded134a16146f68009135a269c40e82e1000e245402d86550e5e19bc07786030bea17f43e18303063632bc0688e5681f7002440e82e1000e16146f6891500b6195439786930cde17cc13e883301f627941eb85990a2a07b44f640fb84fa002407782b101fa03ec0028093022e07e410d821f043a241c48688e912ee38fc017806100a520ce13e8ded0be626b41eb85990a2a07b44d946899b52267a2c2c5850d12078417045858b0a16b42da83530a5a03bc6ca80071b3d16160048585103b05340a289531a4116162c2881d000e38f417080ef00b61954397866f0d2607844c682b101fa03ec002811703f2086c10f821d11ae363c4b0458585c220742c288d0903b0b8400489d48c8b09dc322467f8c5e261c4e786030bea16d42d685ff0be617dc1a985090a5a21c440e81dd0cfe07d42ad81f7137e1e941d882508cff268c13b896885c3001c00489c3138e0f546bb400980120f1c1e483c50cfe25f4419417d8bea17cc6b74009800e05f4004862f05c20e660f08dd4801305f400480ef00ae17d41cc891f1bda35e448b491f85c200240f086899cba266a1ccc17d001203bc1cc8ded0d12245e2fa85f313de27844d38aa11ab51a266f6817d0012)))) (q (q (q (ReplayFast.packedGroup 6 0x17dc6a18214850717f4301807306361d3c14180070be617dc46388a31132156c15888148507279c4c389a30506273c47889c70e5e1a146c38db313751d3e2f9874f0f97019472347c3800e229a3c1c65900b51d461e28da08e9f17d44ad805680e7001c44a8007115a001c45a874f0f9601cc02b81570ea2382c70d8007118e226444e888d079a00940378d848ea31a243a7ce4100e51b1e22584d08d3b001c4564689800e0b8617088a281db001c4634073800e225400388ad01da09b470d8073121218d604583d300d101ce2fb80ed0be609b47058e1b042a086c31a814d1b0201cc32280568cdf17dc334c74f05b61d42322c08b1c6518d60768e1b0c0217fc1e8c639078101ce00388a1117222744468267004a01cc1ccce1500810b8615880070be617dc73588c681db05f40768e35000e16d42d685f30bee228445688b5118e0ac42ad88c11b0e14b441488b081db03b470b42df800e226403e88b882fb001c451417984e60a4a076c3e300af2304003c0ed000e015c6ab4007800e015c2fa85f30bee05f408a8015075a019c16f400781da015c2fb8d4f000e06bc0bc80ed05be09dc13f881d1a3625b42ad8d9a85bf17dc02b82f101d905f6363817991f603b2077c27105e103b600380570bea17cc2fb80ef1272045400a8669000e03bc49c85f50bee015c08a8013035e03b44c68ded134e156c64489ee81f70f8c71f40ed81da25c4077c0ed000e015c2fa80ef02f237b4368817d01f617cc2fa8aa1072a001c02b85f705be24ec08a8015075a0f6c33742df8be617d402b85f705be04543ea8015075a0f0c1e883db00b6194c39686d71c0e281a16fc00700ae17d4499894500ee0f3c02d86530e5a1b5c16f84a312810b7e0038945079e24cc03b83d11c0e24fa0bec3dd1c7d03ee69f80fa82f303b42f985f501de2a841ca817913a605f20bcc0ed01de05e42f985f500ae17dc3638115002a0eb417083d107b6281a0bcc00700ae0f7438e80151a1e05e2077c007035e03bc1cc8ded0d3a34b434480ef073237b434e85f50bee015c08a8099002a004c07687d51c420b7c31a89f11216007c322805b0786128c50146458ca61cb432086448c6b03bc1cc8ded0d3a17d42fb8057022a026400a801301da1f5400381af103a388416f863500b60f0c1e68d268c6b001c0d78ded0ca61cb432086350ab626a447e801f0c8b00e41b381d100ce0d7231ac6530e5a190448889fd003e00e40f68367143618ce28d836087330b7c076800700ae17d43638d2d0732053c07d82eb12410e6607682df0732366c0be439981de1f2c07686c71a5a1f542fa85f700ae0454009808f0c660e640fa864505060f3431a46459b8e086c2fa85f700ae04540478d37022e1f54696805b0ca6195c396871f0c96199c32281e11b8a00f446b82371b791916063891c873319146bb8a1685bf03bc0768007035e0b7c6f6869d1a5a1f5440e86890d3a17d42fb8057022a026471083531b021f0c1cc890b003e016c329872d0c8200e41b68a010f06127a1ccc5f500ae128c710805b0ca61cb433d8641000e06bc2fa85f700ae045404c8d37022e0f543c183991c5a156c40982f502d51f0e00387c3035d20764df89a30ab6273a16fc0ef01da001c3e582df103e03ec40e82e10f05207e07680ef0f960b7c2fa85f700ae045404780131a5a1f5431984a301de1f2c07682df1a5a1f542fa85f700ae0454009808f0c66207c6d146338be617dc03382190c650b7e1a985ad0b6a14b46c08007128a24f4497850910420b7c4154821800e24cc03b8973128103be0778e3f01de015c2fa84a31336207e0f080ed138d207600380570bea128c07d47d580ae01d403b8d7311bd1b1e00381799266001c0f0892e81df03b402b85f50bee019c1f08179022a004c07789bb03c207444c840ef81da17dc03385f30bea015c0bc8115002608643688099000e0f8c07d83d701de074c28085150d8d1b4671e891513451b1e3ea8a0b03da270a1ccc6c711fa26b400f8e4c81df03b41eb88d51cb20f0c07689e7000e0f8c07d83d70d8e019c0774179800e0f8c07d83d70d8e0f841e18067126624f449f893b04ba03ba076c007035e015c2fa85f30bee03b41cc893913de045400a81790ab619a64f183ad07b627a20bcc39902f209b44d346458bea17dc02b8115011e34b400381af079a156c48d80c70cd21c4c32c805b00ea01b44a68d4b11b50e661cc80570bea128c1cc800700ae17d42f98645075a005468789408c8b03b41cc8007035e015c32286d104da1f0e71c89ae8da3180c30085f50bee1b4234ec0071c690e661cc869d00ce03b46f687c3000e06bc02b893f128a378c6e0469d87321a743c1c067000e06bc02b85f50be617dc1ea8a1507b624fc4ff81150ab6004c10c89ac8d3b0e6403380570d3a378c503469d800e03ec07687cb00ce06bc02b85f50be617dc34e8d2d022a004c04782190c6601d403689af1026156c4ab8d4b11cd1a7600381af128a24bc34e8dc0873303b400380570bea17dc3c1839901f6207c6f68e210d26207240fc0070f060e6407d80ed0f96207a1ccc067000e06bc02b8e651b0e0f6c1cc855b13e1207e03c83c300ce015c2fa85f30bee207469681150026023c10c86331542359449046338786001c0d7881f00b6195c38f86670c66156c0638922903f) (ReplayFast.packedGroup 6 0x128228ec015013602741b2851d0a3e1702198c4910c310cbe198832f0b810c4e138830111c90c36189830d0c31239e1e9835e91cb022c14948e387060d7a46fc15f00d1236e185861891af007408d803e91ab15dc2b448d184e60a42467c8710071231e1e486ce918b123c30c48c1860222f6138829291730b9403448b584e2058c322489982c62262458c5970b2a13842b448ad812e0322455c03f114f364c33e48a386560d42450c3e3102522761ef8364913309fc662489587be0d8a449c4dd0ad1198e331864e911f1384294488d864a03e61ef835c80b7016c07c48718c86364c01f42b385320aca422c5010a9920ce24784229057005c0e2482987a60d72410c4a702d9207e1c1835c903b144c1b242498492091c30c4817860a186240acd590cbd204e13f85968fab0c941b2424f8a020d920e3cccf038d092e127861504951efe192838306a11d7e2bb86188e830c941a8473d8d3207ea39dc57904a10cae19583290b811cd61e483e88e6709fc177472f8e721bec254458984d21622004c3cb0011145e19685168e5b170c663436f8a5e0dba393c5f719c51c7e0438cb4855f051c1574719878e354238bc37715491c562fa8cca8e27170c65e47038e4e1c0a37ec7350e65198e38f86628d9f1cb471346c18e5a1b3a35fc6c10d7d1ac636086b08d531b04354468f8d821a3a33cc6c10cf11bee37e86fa8deb1bf437a46ed8dfa1bb2372c6fd0dc919de37e86768e231c6438847058e321c12385c7410e151ade35b87168dbb1adc36e46f78dee1c52340c7130d01002e397800a8bf71cf42fd47398e7617ea399c7330bf51cde39c85fa8c5b1cdc2fd400b8c5a002a3a8c0951a991d3e2e48d0a8be3170c2f846d18b8632fa35ac089197113fe2e284fe8acb17cc2b242bf8bee0afa2f4c5c30bd1108e2e3842288db17d423645698be615a2237c5f508dd11c62fa847088d717d423545678be6159a2b5c5f30ad5158e2f985628bd7170c2f545ef8b8617ba2f6c5c30bd90b162fb82c4858317dc16042bd8bee0af2359c0071a511a6e1968ccc8d27001c45e4689800e22e2343c007116119b600388a08ccf001c44e4659800e223232bc007118919562bd86188ca7139c00c41398e321a6a09bc1390c2e04da326c57f049918de31382cd192d16660a68e00872f055c251431d896e0c560ab84a0835f0c74305831480e701646a982e080b71cb4336405980b201cc003805b116a22b40a88d37024a045c6a58d2d000e17d445388931b5a2234447825d029e008c0d7803d0c9a1cbc32a8751117232bc46041af800e086c10f8dc71145016e00388ad00b206bc6f686d100b601ca181c01303a1016e6968007114e36644498899029e0bd418180070bea34dc08b816b0d021c4c32c805b0786128c460430382ba23020d7c007115a001c45a80730bfa180c02c831b060603ac0d7839713ce34b400385f50bee229c6cc88931132053c17a805b0ca6195c396871f0cf6199c157888f0132382408942af8122031a02cc05900e617d42fb82af02a21a4a157c05900e60abc4f180eb1bda269c0d78de10ab6004c4f78d0f00ca38fa22ac25307a3020c14942af80e603ac0d780591bda01cc00388b511460abc2ad88c685bf057432242af800e22640a4826f1bda17d42f985f7055e18e431b84550a0216640e980650026045202cc0730bea17dc02c8151022a004c16f85f30bee37ba16fc07300b205446a580eb05be06ba170c00711550b7e00386010bfe22d4451855b07a2231a02cc0590d3905c625383e680b3016403940fb836a327202cc0eb035e001c45088b51132099c0a48059118e0f342ad88a31b8e382c70d821b113a223403780250731016600385f30bee09cc31c88b905be0f1402d86570e3e1a1c02c81cd0326065c10c88a280b309cc02c407382e21a740398ded01f60b82337c199191103ee00380fb11810b8600382e1116918de13785f30a2a164a2c3c1990389155e02e80610945115600388a305be22e445888c504c60f14191836b1af90abe1f0890080e701cc0b8c007112901ce34e8007116a0534039874f02e217d402b8caf01da11543e182af0bee115e16d87cc88ab1d3c34442af800e17cc2fb88a10c6e086c10b819b1b550a1e22b84550e350a0e1ef852c842b001c45a41718e9e01cc4f3814d0c0617f42f985f7063605c40318215137e28144ab82f500f6373c3df82b10b0e26ac3598286842b05c403185fd0c0601cc18d874f0be617dc14182150faa17dc3e6830301e2014433742838bfa180c18d89e70be617dc14182af129a39b44ae42af8606115422b814d0bee0bd403d8dcf072e016c32c87130d6a0abc0a68e4313690a0e2f985f7103a38346a041718bfa180c039831b0e9e279c0a685f5050626544df8a0512ae0bd42ab8a03103e26fc4ab807b0c0618042fa85f311ce04f43ea811b00ce1d7c24f8587094a05c22abc9bf12ae0bd42fe8603063617dc4d582b1102d0a0e2fe860300e60c6c3a785f505061f0c02b8813102a252c25185f30bee019c10a823703b62522157c5590aae0abc3df481593ce17d417a88150946267c2da85ad07be14b46b0481585ea05342fa8815103f128c2f985f700ce0f5410a821b046e35a40ed8976902b17d425185f30bee019c10a823703b62602409c5f51ca61f5630185ff0be6)) (q (ReplayFast.packedGroup 6 0x1cfc2e94e098a5a14942a3835c9c0f0fc422484c68e5302bc3944e058a8e1492392c7250ba138063b680af10d937fe0a880689bdb0b6c6954de584da0a4a6f1c76b0ade1da26eec4170b3e0a8a6cfc2ab13b11b561e686d4942f123450b40538bee014a6c1c0791b3d14c62988d828a3b0f8428e400980f200226c2c5791b0935c60498d709adf00946b749558c2a25526ebc56f140925760c2895c934f09c44d3445d88ea11724a2c2cb128937561318dfe87430f2c1d04db384ca36ca6e8c01d1c0937162438dc4893f057424f4dcf82ba13026b9c0231ae526362b7898c93e30aa44f84dcb82c61cca4b0c47b12c135ae0368d6a8e2b001c38a47138c461c4a6e4c5f50bee044c00a85f3022201941d6815b00b124fe2ba893e88cb05742324c9f84ea327a6e2c10708dd3706083846d0b7e33726dec3e304f201a26ddc3df114d36e615d831a9b6b062c5014daf8a6a06cc2b989649b5b09bc0eb4dab8e021a326d4c013001a07126d3c19903a9368e26e857509fd368645680e8954b065c5524d5f805e03026a5c48908450dbe6a5836e8e2f352c55587171561352e6af8d4a88cb029c2324d9f86ee05c26cdc19b03853666202846c9b2b05744ac4d918b820cac6a9c4e50031345668a861a99cf0bc417782c719b932862898ca084730684673423589fa00cc0e18553046a08e42f083b70c312e2e5c581e11aa5363e28a81d6893f0f6c233849e9b0f15dc27383a90ac5164e0af82ee8b23164403385929b0b08241264d8389aa03ea6c0c493028135f666385d49af311dc1ff8414998f1c8c647c47707fe331a37dc61b191e174a256c6fb095923a625988e88983119c08744bd897a130430c416b80de05aa097c12f0c3135de24283c09aeb12cc0704d73823e01bc01f4d71804604740584d6f8446010246dc31111b518f631e85d49adb0b2c0874d698d520a9a6b1c36d189535861bb8c3c9abf0dc41b6837318fd356e2b981b9054e355e4ea84f49aa707745cd430b8616239253dc1db14f5354648684a2919b23340be49c388ee270a6a7c57b0aa535360ee8ba89a97352c1bb837918f1352e638837b18e9350e26b856f09dd337e26d84fe94e3337c5384d418cca1a12295cd07054d149e29585af0a4d34fe1d585629a7b0b6c30f4d3b9a0e0a8269bc1b51b9934ce38081b90ae613d2331c663016134a637086f908f612aa66dc2cb19b5349e23a863e9a4715f430c4bdd87fa1052591c42516452e2e5c581e717b934860ed81dd14fd342e4ea82a099c70bdc35f874899bf076c54146a185a21a8266dc487020e04ea516cb09145a079457e4ccd83d629b2665c1e103ba2e5a663c6e1082933160ef81dd155532fe26d8528997b07846074cb98b7616fc0d54cb585920afa652c487028132861f0835e88cb119408a46f79a1a074236ac39d0b161bdc36a405380a6325e1658ca4866b0cd42e04add864e00c400c4aa584c2073250dc0a30191285e168813d11f6026408a4a15831e0382506c5f7058e1862505c62719b5281e2ce82a4940b135c2764a03891a1332500c15512f9255626e889312aa158a4ffc6090c0e0e941e0445988ea11621a4c2d10afe0144128433986720d2400c49fd8e121a3c0f749fb97aa2fa42ad8bf293ef172431285ea93eb02ac15249f18c4a27be22385ec93db11342f649e984462b724f3c6fb095527961f884d093c71b9420a49e189260f024ebc2a30d521cac2e949d58e0a1a924e9c0ab027d273e6688dcc93971c8c6838dcc938f135c27749c387fe105a4dfc6a90dcd142e28585c093771cdc38284ec936f0a6467c49b5803a00e47018d6a9367060c18c49af830a04f2498c9310c5926b64a584148453341c37e8229054d18762b885830c3926ae0d381a90b81238e19288e2935307b45f849a7810e055403449a5861e0a3a4d1c087133f055c034499b87c20d8a4cccae500462c3a4cac57319a9264664d85d0931b135c2794987811202045644983803a00fa3eec7dd07d12606701803c8df71bec39c497d84ee01a24bbc5770ac902560488095156925ce01984fd038925c6019801892db018402f859480930a2c166857f009209424b4c159013e03224a7c3d9129d0a562ae82d503ea0af2147c29500be0a3a35dccef0d751a8624986a092cb1354277496187fa10b420b495d889a1234265495b8c4a18624acc0990219255e13b82ee92ab09e466f495387c6165a4a8c2a90bd9253e196835e929b17a42d784fe92971b9439c4949890610142114945890a0144083813e8d5f1abc6778dd292830824161472988621ca420b493f89ba158a49ec2d5057d24ee24283ab08d524e6243810708d924ce26f80188e531b9439485d292631b8c20b492f84ee0bb2254c3e5095124b621d841492530b2430c4189831205ec03449278176108a492c2090ac9248e06d813a91eb23d42e7492184120af248fc299056d24760cd8212923723d42e949198de61c942e9491789ae157a48ac27705763722489c3cd0d9d24460408068921f00340df490d890a11c2453c32507020d720b5c16b114e00f2485c02f038924260ab80891c65241e6ac864a920317140e248fd89c2158a47dc48d0281133e22584c9899e182426448f1829e031a449c575112523be0868111014e11aa476c08b0521194e274865291d3114c24d451f87aa) (ReplayFast.packedGroup 6 0x41c15f82d50b8618942438a0d0ada18fa3cbc4910f2d1c3631f82d50e1927c6075813a8fdf0a5409c86250596041c2438c9107f616c42df8405057e0b5415481830bda04ec21580ab0c3e1d0c370841710c91e5e4f885b11d611c3615489b28abb1c342ae428788ea1cc437786fd0e86187c6fe828705aa03ac14b82be8e8b37f4746861e82730a5409c82c19d2a15c42b787b0827304e40758ce50ffa11d43f74139852a202414a8dc119ca0b2c249874505aa0afc16085bf052e07d475887970efe06e409c479788f639fa3a2cce509261e5c3a28d2710e91e5e6728ebb0b7e3ac46938e9f0f2d3aee165886102ee04ec05d863f1d0f11ec50247458372135c30f8e870e893ac605d84470845157626b855c9d5715c43d84e9f88f618fa73bc47b10c9390e2df89569b8315bc74a4ce58596041c64885bf10c2041c165848702ee117409e83b308dd328e05c804d027d255e2438107059621840bb845d12ad324608382cb121a24e41d1845d0941255e2378869876a04f242bc47b1d7d210e23d847510ad1fe668589c68fdf328c6fe433587ba0cd41d643ed87da390a3f4c1b90f511e260d987888e8f09f437b470b806606fa379cc910ba5164e377845a860b1bcc3718d78852b0c1475d8593052a041c67242958b26210c406859310060d2c1a78ce501d61d1c3f7833d10d21fa475387310e161ce437a82cb1d860a543fc47ef88ea1bf439c87430dea11d46e08e770fdd21a61a5847b10b1210e18285c909b60b2c2bd834f19ca13fc07f833d1d563ac40cc87330a49164e1658593020e210c22e834f067a3a9c430ccdd12ae0afa2c9c3051d7a150c401834b05960d3c2c980eb10d20cf47534593869e0c1422c85e30bc20cf44308ea70596337413b82ef0b260554073486990d21d1e2fc8eb31d3e15c46e087b70dea1d1a434c86908f61ce437a8ec11d8711ec6e087a89d8311ec398870b0e721bd414a8dc110e521a675f879d0e621c2c14a88689d7f11d442c4ebd90060d2c18284590bc621ac2f08549051e1ee441d8853050a10e460a492381ba248a75dc62508b133961a78ce49d7301842504eb78dfa18763a1861a89b30bbc67942958c3a160c26c82949b830ffc22d4ce5859637042bd84ff067a33947554eb390d615c43ce4eb19c2206fc14d82bc9d4718f420c4dc18b7a137c670486185960afc14d8eaa909b0a1417b430585960c14083884308ba15ec25083a307be0f8c486833d06860d3c2d885bb0b7e103400c8cdd047238ec2968550908737046e2430586960d0c228845910863acc426830510c121361a7833d0af60b2c426884a90c3060c1a7833d0af60b2c4268ea710c23372421c34b068620fc22884590af6171427e86290932124c2fb8eb111b63a8a41fc83f085a10d4421486192d2039a426ce3b1d55212e75382bc841706ac1058068907f20fc425884c907f218421b883e9d6b0d742934eb38c521162758c49918a52136217884c908710cc4214eaf82aa04ea756cea7057d3aae1658ea70032040c6704ea998ce129c5bc4ea785360a7400c4ea583020382751cbcf155e079c6174ea1810a0fe274fc8750ae21ea274ec5430bdd3a2e2b8877e9cf702ec73d4d1581d60afa20ec5b1083a17a2671cce30c41274e0d882a08e2314a4292855f87c20d7222ec06302c633ca22cc5c50af6325a152c4750e621bbc39b871108ba1164075859b0abe18fc0fa8e8a845710d468a41398c5a1cdc6778139054a08ac01d89d29d37113c3684e998d720bea33cc1690cf2048a694c42d1a513a5e11182a69d2b22142b987b8993b174464e87230b3a34ea279c59d09e519e633c85fa92cb27544b24a0799de281a670ccdd19c20afa749c8011d2311d43fb4e8f97d607845454e8d81d63a2e16a82c09d1316f415e4e878e0613ca742cc9b0b9d3a0e29d8c9c9d0339a44c6493d8c3e03ac49e4cad850a32b2386c70d0c4139fe3f484750fd528163cb84750f3126462b789911409399e1408e669cfb15cc37e49e3940a278c3834cd399a6281273dc1830281325e2fb8c968e8f1d1c73bc5830c3539d61ff89ac9ce7168c2d385229ce3043c17782c08eab11ec3aa493389fe0d3c4994d0585aa3412737c43510b939a64ea82a69b830b2c24283a3020e370423685bf057e0ecc09e8e69140139b6382898c9cd7174c3918701131939a602381810279399e0b382fa9b83121c1658dc0866b0ccc19a4d699ad217ea732c45117d934a669489609cbf05440aa82c09cbb0aac06f4e5b89ae15bc72cccd309dd24a62fb89289caf17242964e539ba61f1a710ce210ba5393603282ee9c9300541d6495b859a256a723c013002a086403383ac9c73018c0328e389c8b03ac48f492d887624b42ea4e4387e601a2720c5c30c46186248bc56f122d38fe0bb80689c7b02ac075813e925b1c8c370892c8d571aac1594d099ba634242e84e3b8352066c27f4e398432005c1d649198876246438b47258e4a1d12425c43d109538de2e98ddd8e46341c3708ddc9c6b02241fc4e338a86136c7164e3182d2048a4a5c94b0835291e2f38a469c5b17242914e298b062142713c58310d1388629587228e2f0ffc22c436f86de1c5a07dc4d70a7a03ea394c3fd0e51387600881c49c37168c30c4e1782a20c6a70acda101cd256e2e1895a9c1b247c3558dcc9c17))) (q (q (ReplayFast.packedGroup 6 0x4f222ec7250c3503fe10484dd0af215a407f834f07523a9a172c2e3117105ee2bc85f3091a282a07fc2d1057a1164184834880a703fc215817b02721234313818b09961b1c26883ef07ea0b2c251810705ca04f42d5804d077a014a105c3df0725061e7178b1682f703fc0c3817b0682117410584370f21082e105899088bb061c160817b068214cc29d87e682f71dfc0c380ff058220342158139030a05ec26784d9087a117442344d989ae06e474187e282f704e424682cb0bee041c09e817b077a0ec40d48dc50b5212e2267c1390b9a10ac1f8817b027212340c285590c0e0fc426786c70596128c03383db09b22c5c4b481291cb9117623b87a2830f164c408417b82721234165810702f6061c430417b82720b2c22e817b0991164e09c8623059612342fb8e4112ba061436387ef1c861bd22aec3ff08ee164a1dacd57054103fe09c83b501fe110c2fb8139091a171c16586270c32062c1dc84d08a6706e464e420b8a761e4a0d4c10708e103fe1da85a101fe04e424682ab0352082c4b480bb01c5082e16586a28353061409c40ff876a04e4246820b02720ed431182cb091a17dc72085a10b8e14cc2ae810701fe128c03383ef07c60f7c17784d1057a049411c82131a9606a41a0841d1cae1532381c05f00ba0bba299c139091a0b2c2fb886108ba05ec299455d891a15722d0c3b5088604e22aec3b9098d0ed62ae83b5052e0b042d087fb0f2e11dc3f843b58e060ed4387856f123611dc3fe470f8b421572381c3b50aba0a5c3ce856f037214f43fc46e384e20bba2aec6e305820ed43f9870f0aba1c0c43a470f8f521c0e23b891a8abb06e42ae891a8dc70ed4165810710ae0afa299c70302790ed629983b50dc51c0e2468619077a280a22dc4170156116c09d46f58596041c4348470830f16fc0c346e38e8a0a5c3fa85a10dc6135c44546e38ffe100423b871a8b4316fc09c848d030d0ed61da8139059612342fb8e410ada21ac2d086e310e90ed609c82cb091a17dc720856d052e1fcc1da86e30f5206e442146e388ee39d22d0c139076b0b2c24685f71c8216fc0838471076a26ba22dc0eb08b514ce29985a08d8f0b2c07f845c8b27164c39845a191161d14165886d0b4221e423b86f48b4321b409c848d0596041c15f8cdd03ea09dc2d0849702f624e46e2813b07f60e5405589170e1e1b8c20c4533827214cc0c582e50e0514ce29986c708ee1fca3cdc5c90f351c0e38180ff0fdf188c246895d089a128c3ddc3ef09a11c0e09c818b0c460b2c24685f71c8204f41de844d09a114ce16087030a651e6e31184490e4f151c2f4470385961bd2299c139091a0b04363818b05ca1c0c2e4870d10ea2164439884707fa14ca386c62308922792381c1390c4611344a842e58596041c15f82e305ca1682363c1390bee0b2c2468e4112ae1ff22d0c2cb0272041c6768069074612546e245338a66278a2acc3f10d8d0a761fa83ef00d10a5621b829c827304e414a870c853b0d044244295852a04e440382950e060a5c2df880f027232443938491053a1fdc2e984010e461c8437885a1191a1564641472782720a5438185bf1922203c21a87f7052e1fb41fe85d312321c8c39085a1191a15662ac861a8e071c9c09c82950e061fbc7484727852a1c0c3f7880f027210d416587f70802271a381c139052a39dc14a81391d5604e414a870305961bd43fb4703852a0b2c08382bf05aa0b0431f4139900621bc2df8727092204e414ec42b124d04e6393829d10de04e4381879b08ea1fea3cdc86f053a0a5c14a82c10f2f17ec35482a103721df2381c491052e16fc165810708e2338405589d682730a7409c87bb0e8a1e5c43b84750e051e5e393849110de16fc6724727853a1c9c3cb843b0fe1061e08381868f2f1c9c14e8797131a1e9c3cd8cc70ba526364c687fa853b03ec14e47978f2e21ba14ec72710de0a7414d834d06760062672c2cb020e11c405d8ce189220ecc09f4ca38b76101c388486f90de200a64dc4e31aa51bd620087390c7e1bd416a8d1508b51e8e2b787a290df203c21a886e8f4706e43d1498d88ea2632437c86f101e0a5423a82c11235271e2e9893d8e461c843788c8d127a116a277ce8509dd26362b9891a90df203c43787fb01f715bc07d486f901e0b2c08382bf086a215e16a8e0a9087342c4c64703837213ce316870319de13cc150480f827220423f7c40519211c9e09c8295110e04e444081390f7a1c9c09c880f02721d140dc847b0f4739b439b47978b7e32423a2c5730ade1eea393c13910d91c3614a887a874f0e9c2ea455d9cd6104c7404187830e11c21d3cc9b138d0a962c9869e827304e44014287809a3602105c5bf1d61061e243810705960e9c6518ea6827304e431285c3052a0b2c0c3855d050e21bc23a872704150a1e14a8139030e15743cb85c30c4a1c9c16588430e1a0b2c15286fd0e86186c2ac82868e1b18943d185710e1915760c382951922101473b87ee830f04e43cb8139030e215c31285c30aba1c9e2b68c968abb1894165870c84171bf43a1861f05aa1cc437786251bfa1d140758cf304da0aa418b4187827232442dd85bf080a339423d87f1020e0b2c66e823903ea0afc17282d519c21c9c2e18625090e28342b6818704160e8c6e283e307be157472b8e2699cb32442df81390596) (ReplayFast.packedGroup 6 0x170c433885d086206d443e48678b8a170c2e3842d086a219a57ec5c30556277a538c02d1d9d29961938350946728cc5d78bf103ba2a42519ca3303ca077c52b4a33970e07ac5334a2d889a17a23d1c2c302b60af222fc4cf0f4504460ae845f02211f1616d87c4945728b45158a3303c22c12515cafd03c628aa510ca7114ca28847788a7114ca288452a4a6594e207a40f581df14c93bc60f18a509ddf10042134eed801e005c1a84463815e118a775c2631ac92bf60f281ed15f932a62bf8ca8970b07442924a238b6616f42914a2183ca07b40f58b84943f28847758a1f043a288a775c21f04422952539c11b02d9294e210835094432884529822314e524ce2bd893291cf253c47383c09dd3005c00a829e9d0b3a146eb4ee7859208c41388cdd02b601a2772c53d1d893b8e0c180bb0d4136e61648db904a10e8e2bf828919060a741d18b169db3171476c4ee18b8a171c3df89b89a77230c69d8a0890270f744094e039c0635aa69dc36d13f1167669d859d09e133062338cc09dbf01e403b89c09dbb39e42924867836a219a76dc3db07c6158a415c03310560d423d5c1b503621eaa76cc23f03813b5e2e285c30aa521762e285c7036a217276ac18b09953b4e6c98d729da30e0c46149bb89aa26ea669c56f19a53b3e2e285c70e810fde307860507ee063426842b7853207dc15b4ecd8af23b2e270856499f306d42c9446388fe33e2199c33308c60eb2764c20505853b1e52e8371177d3b160da8c9c9b8b15f427f49e987c627a25f1c3ab1b892e461f183db11f9245e0ae891694e32e445388a6297232e440f081dd17452e465c881e717c5072630185ff049a07225b6c07900ea2db2761c017001e0b2c4254ec18332242a299c5730a653afe423832700b133d65ee83fd19e919761f1865c9d7b0f4c1b14eb18c4611042f4488f8b2a223c2cb4eab9d623aaa75dc1b503621de2758c5370a7a220a755c8870a6a2222754c53f110d3a7e531837117893a66667890a9d2f0b3c09e4e9593560842477c15b057623ba748c453021d3a3607381611b413a0e28785c091bf237c0734e8186fe377a73fc32307960d5a73bc01d007139d631384890886132c07084231cdb058450d4e6b8912110c268467d9a8e19f2392c017002a1c92012c11b004a00fa72ec2d10af21bd272bc62309a1208603e88209c873aa46344e3f89b6150c27f4e37834209d40e84e2f87b20cb41b24e0d84e6359c262417186d205c26a9c5751aa5382e1d5890c9c0f09f40eb4dfd815e11fc71b4df7878a0fa220bc3fd086218f420b41b7836e37326e0c4790df9215e0198856841b14242828c4284030834100813882630544086412f826204ba6dac57f051d366668681d49b0b146c4714d6f86ca005c0ea4d5786fe2232483c09f1b9d0abe6b98907055d354e26e85649a63120c6cc49bf937e2582697c1b509e9349e270892499fb33f46e94d1585960afa493c491124d342e0788dfc856b0a6415a4cf394ce14245434cf18e4633b63708bdc92430b244904ce5924a082474449258af22492670c48b1c0d1c36245870c8353121c0d44ccb89223ac2663c6271b6932461648d8480e301c46b7446d890e11b24e3c57d138d21262fb8848846b0e3411a42299922089e11382291d31324637e862d0d7233bc74b82fa99070a2c1448068983302bc6e94b9399e2374a5b9c4431a9527a613989a2895705a423e84aa8e7f1cfc2e7463b85320b6c31d49e58b6216cc05448fb859e062c47d49d7880a102408a49c789be06ec27f49af9c7608624c6c151022925765f281dd15091c5e00c81031d59198605d81850886132c09b8465084505560aa8860860b0c1438b46598cc202c2315c7c30c561962466c2991199255e10e82b292a3182c0a04939980e27a45c94919822a04f248bc163057d243e16d876e919b0b6c15a41c98f8601640e4866688db041423648b98c3237dc09e487784da09cc2b2479589ba13fc019879490eb0a140f9462b9a5e18ac10f817c8e170674385487382b60452437c1f71c1921a6009890e90b704f40a088490132365c018805910af0c9c00c41c98be6072446641fb8ab607ea424c017002617d408a8d3100ca211e38e805889b3137426c463b8c760a82407ca8d182a07845f642f985b60be23ffc40107fa216a3f0c1030152034c09d471b8e361f823fdc2db0f811fbe00f80388e631cc452b8ccb170d1ebe0d88dcc8f3f0dac1bc8a868f1b1e3c21d878c8f2b13742b48e1109fd10e63ca87af08721e7a398c7ef0e61136626c85648fef307c54e81e117ed1fd613e81d28fe32fb45d581dd15191fbe0f381db14cd1f8e1558c548f472a4460c81e117e102de2488c85003202dc2114797828204fc0bb81148f2701444f04791830a13223a2cc37182a0bd45b9473197b2332c53b4725853e0caa38dc2db0f9d1c3e243810108e11bd62468e408d8f026c04e85c08d57113c2f446a3830238fa176c15505d9133e2678bd903ca29da2d0cdcd05b61aaa2c9c9cb0ba113662bc84dd0ad2136427f803303760c9c16883b309260d241398293010e00643508099027913662bc84fd09b111b6206846c8a7702cc09d44d985a2094c126804502f1133e0f181ed14cd03fe07f84dd0af208242b4856505a20144249834f06920ea4129827303760a4c04380190206)) (q (ReplayFast.packedGroup 6 0x2b1456883cf029a2acc0a582e7011e004c04a867f157e19ec0e88e371c1e019c55e8d47056203f422984a3159915560a6817301d614bc2aa827d060515564f28a230a4616ec054424f83da2afa0b9c635002a0d7450e8555157605cc55f81ed1b0a2b3a0b9c013012a05cc137824e8aab28740f2831187062b3a0b9c14d15660b9c0478015062209cc137827104da2b4455d8ac3157a053c0b98d7f018a2b241ae8387159e1414552868b0cd623c2188c14d15660b9c047809500d201ac0438ab7028e3592127c63315a214840e941739b62093c552414d82e6053456881ff84e62afc13e818d9dee2aea0a6c14d02e6028c05082e7119623246a88abf04de2aec0ff818d143a079456783110a1a2b12188c3cf1c1e031403a8ac906222ada0c6c1ff029a0b9c0c68e0f1582287403a86b683ff027c55a81731aa22afc1388ac304da2af4158826f1576065c0a6806705ce023c00a8d891a8e07fc07e85550ab6114c1d68ac69aa33bdc55d8a1d0026028405188cb119207b456781d50a323a0a0a6c17300ce027c55a8145029a2adc56189a704f6287455f867383c22aea0b9c0950ce601a40b98ac306062aec77b8abf158233a6180870299cf0c4c560467380c205cc561830315763bdc55f8efd052505ce0b98ce702e60c0c55d80a30142232c46486730a162b3c357c1e514391a5e22984a28ce7165c0b943ed812a01ac062806907ae2b220b9c09502e6084e03580c500d22b241ea8acc82e72b440b98acd031a005444e8ac515820c0c55d8509013e2ad4173814d1afe36946bd86af1c5628720c6c3cf079a38ba0b9cad1013e005404a8ce90b5e084c1f68ab5029a0b541738015001a004c3c186730d022b340b983db172215ac30a85791d5a08420b9c14d011e025403484a30942114c252818d01fa2adc16d81728427027c55a814d05aa0c0c55d80a10026084c55e819705621a5c6ea821b143a07744348ab899d32b4404f8ab5029a0b541818abb01460284173808f002a004c46588c90b8213841098abd032e0ac434b81ff0ab62b1c67487830ce603f42298cc9159933a600a809507db0f241e78ac9158a0fb4414469785ce023c34b8d890ce6383c07e83cf079a114c5628aa1158d084e10c8cb504250b9e12b801303a2095c04a8abb04d22b4477d806912da2aec1308abd04ce2b0c17382bb1df609a45688095159a354420684a285cf2aec12d8abf012a095c77d8267158601a41308abd002633a414582e69df72aec1348dbf95a2339e1f18acc8c6b0f7c566463387920f3c564863515890cae06288cb11920cac01c836706da0de45628633159d23b632086cf1582207e561814f1566052435bc0d1156d18de1398dbe8b3301d401c431186a6160450e808b1196232455d852703ba2b0455c8cb1134a090411e8067097e0e341fc430b875e2b1a0fdc26503f5050e28081431b5a2aea0a1c5010a122b441f184c4812b28741858abb012a07945674095812a2b140328325103d031603c8a1c812b0c440628ac9078e0c2c55d81430b322adc03e8acd02c60574561809504ce35922ccc157159903160628a1c8b1318dc1fc40c5818a0c442c485990d6d16261858abb02860194031866b19b21a2c0ee81e115722afc56088ed196208b455b8abd00ea065c55285890a02131456840c5818a2b0a64cc9ab043119ee03b8a1c86232acc0b08acc8617287402e806303a2066455c81e7157e0a4c50e8ac103ce2afc1878301156e19ec5678a1d00ea2b0c0a1806500ba018c46588c91a2e074471b81d715822ae40d281a3157a146c28c851503ce17045628ad1157e0f3c7818da51c9e0d9c1b68ac911ca0c2c188829119320fe233dca1d00c619ea35bcab502ba2b3233dc1eb1df1155e1168290818b058c566400b83322ae4559867b04f62b340b181930a0203142ab8ac700162b2404581e7157d155e0d081a304f6058c2ab846719cd0cce4bb8332818b2ae45598acd032601a41ea83db15922b1c50e800b864600846ae80090d8a0314005467b83422af40cc8ab904ca2b4477d863184ca2b4412c8abf1e123c1a0afc15f0191162e71b8abc84eb10940638acb028e037455b416587b62b3203fc50100fe2b241378abf04ae1b3c33d806700c62b3425084a509762adc17a817280ff09d455e826f157e09f4568825700ce018c03f83c902ca383c35b8d470b16156c5638acd0946114c2338ab5012a18c2784ca1d0a2a07ac5674f0781162b247838a1d03ba2aec02f8f0b158a3c240e94f0b810e2adc50e814701162b24035836d1c9e2b343208da50d9e3c0c1328ac311422b42784c01700c20d92783c3c5078e38be5638e2f158935460b185611aa13c160a4825d0d9d3c0e1318d7e9deb0f1c1e283c9158a2b1c5668ad11c5e27a477a8abe9e030f5c25984a092e30cac4b84eff83420664164857f04a53bf61808ac09df722645664ef99a2e2ae277bc1e114393bd62898acf0a42078c55d46af81aa28741b88aca8a231abc15a450b8a22142a650c3831941011616880450281213642686bb13a52566211892712b13bce0f681e717a1243e3ec87db85b61f1a3e4c7db05b61f223b8c90f0ee11e8e16487a29de317142c34171878e05c2767c0911ac926d603689b49b3f00a40604b059bee156c36c8665073921f601880c090cf170c6cf485d8b8a) (ReplayFast.packedGroup 6 0x75c318c27b0579184e10781aa8b1715dc64b4557836a3352290c9cb0ba5146621a85d2876b0a641da41138a2a381a086c10d0226057423544c38076087c49c44b7865e0d72251c013002e24cc1a8449b8062228a200c62714190fb62bc895a8787026408743a18ad20ecc12943318aee34fa10bc0170422085c13c8d86863b06d418e82a6865710ec47a43218af208241648252863b275427843119b56350a185c02f01c90c0e6b682bc85cf0f6c4cf42758be6197468d426786461b52130c4011279096e05986a0849f2e44250421382c612820ffc579041215a20e6c3ab11a9065e2bb857f0271063616585f70b8e0cc204ac57f0f25023e03d824e811b0b3c18d407f8c122542026c5910b2e0f742b4400b8596013438b4009874a00162bb88fc8003002c55d807f1566000400480051bb62ae4318858a80172b04004800104b62afc1338ce9158500160c68abe8003002400080051dea261a002c00100160024046807f000a2aca005c00100162b14004806100be0254045863315922b441e2808f158e2aec19686af103a2b3a047c00b158a28741e48acd15a214840ff400b80fe2acc00483c71592261c002c08f159900060028001157601fc004805f143a07440eb8d19157207ac567851b00162b12000c07f156600240358a1d03c22afc045808715922adc0a386cf0c82065c0008d64832f00240358061143a00e41bb836d1596229c562400580fe2acc004806b00c22874561814f031a2afc0458ac9032e2aec0f28005159d065e0c68abf158628746ed8ab9004200246d6807f1566022c564814f00d607ac6f08e37159e068c55e85191e063694195418d943a079c0f0818d1572066455d418d8012017c50e81e103a22aea0b2c4b705cd05360cc8970800b1b3c6bf8d650c8236c40008005007207341b685010741050e1b3869a80ff01fc04a80c8818b12cc65b4009801203140c640fd89760b9a062c009143a03140f68ace818b287407e80091b4e031207ec0fd0012073c50e81e712e62ae207ec009143a079c77c40c583ce2ae2004cabf063a2b3c00480c51576146c6d640c581fa2b2455f809502ca03141e48274818b2afc0a1814d157a098407e8ac9018a065c1098d7e832f2b0455f88c1103d059655f86350011053650e81dd060503f655f8095063a2b3c00483d31cf22aec0a6838707f203f46da828f143a232c0ee8ab9047a2b0472082aa829b0c74567800907a60e1c0cb4009863a2b3c0048165029a0e340cbc0fd07720c820a6c31102ca0c2c562831d02ca053456883cf0012050c50e8323078601d455b83ed06ae1b146c48293051e09b410d8abd032e07ea1f6ca1d06ce0dc41fc84c315950f0e18e8165029a2b441348ac5079e339c149828f158209b410d881f157a196c2ad81970e790c4649b8aba82cb2b1456483c7018a002404a8e79157605941888abd052605e4560827115a22b0c40f8f031b6236ca188c095073d059600480951cf22aec562816504eb2b441398068842736c45524165878e28741b680c5028609a40ee8ab915820c3c1808ab71586052413a8abd11da3c0c6bd8e2a80132b1403382130526050c1e18abb06222b246df8a1d04d22b04180881f001205921e1ce610c2e184c131ce371bb6094a109c06705220f0c0338a1d00fe025410d83ed0c2a0a4c1198241157a2ae40ca81dd15762b046588301156e050456180750292098c32d8de10d323bfc6ea821287db019c14983219196232446d8ac08623019c04a86451599050e0a1817915a20c8455d8509158a1404689831d0621050e1908abb0a020c74567814311a20a4456880670a120e864718ac4828702541448143158a2b341ef80688287050c56643218a0236b218eca1d03ca07ac55d8ddb15710c0e55f8ab904eb09b42ab424f84be35fa0b2c165158d084e0868ab483ff0f7c1b281ff15960ddc062801706420cb456383c503b21fd455e8b0515a107fe44a8389159e36b4127414d83fe28740a68abf159e19cc02f8d8e83ff053455f83d7012a28740f08abb04fa01a20b9c3251941053656783d7119623240458273071a03f4560808b11ca236c2bf829081fb122c1fc40c3811618da047c3c3012a12840618d7480ff02540b98ac501fa2ad403f83cf07960f1c5688acd158e2b2424f81ff053901fe03f8abb159a05cc562814d156602542128acb011e031433d821315922afc03384b304e609b424d8ad1157a14245528d410741023e0b98ac5029a2acc2128acb00fe2aec56680fd156a023c1818147156e12dc1f68a1d05ce2b44563850906460c744848ac90e321b2466c827515810c76033831c860705343358ab280ff0c0c2aa826f157e19ec0a68ab304f62b0c0a7807e874303f455a8173158a114c23383a1158d0fb61f1831c85cf0f6c6604213812a01ac062806907aa2b2207ec0fd04262afa07ec0fd15a20534559814b02e62b14173808f012a09cc1f684a300d2022c56483c71ac9128e07e8dbe8427128c0c640fd81fa2afc33d867e81fb084c0338173158a128c55d814d1566052c047809504da09c455e8ac3056210946d9867f159a2b2c34280c51a8e2b2447480fc8427084c33fc1730cfe2b12109c0950425128e251855580260752251c0131aaa2b0c2aa8acf0a2a128a33fc3cf029a2acc0a5866b811e0b9c6b244a382e6))))) (q (q (q (ReplayFast.packedGroup 6 0x116a55fc48d19f928b61648cf692b30ca455f485b8c02216a496c47b12590cae23d832a8f33188c516466f8a8619ba261c2810985128e00784a280f701ec782479593ae25623c6c5750f2913662bc84d888731e3421c478f8e02375a3c6c78d0f1e10fc3cc4ddf900611ec3f94c8b991621826dfc7ed08f620026dac74b08fa1dda6d5c18b091a23ec04c8e96904b14f4412490d921a36aa6d9c6070c1609326d8c16301dd365623c87fc82bf039c6ca815e8eb3112c3138758921b0d0c4864757900211f43ab4dab8a7a20223e9c81b05b61f4a6cac0e9012e039a6c7c15b0e652ace2df85b30dee2aca3f5cdcd0f8d042e08587eb08de16fc48b47eb821611c23a3c5ab0e8d1d562188e6e8ea71d543f5847d0ea51f8616887e0918b15fc462479f8f3e2a2c1b98c3c921b15043f3475588fe1d52084c40b02122432502cc9b0a49232e06c80db06311e864658a0508ee1e826c2c75d054d0506015802f028135d626d8cbf1adb0c943884ceb891a189c6754c7b8afa282a428cc8518f5205e2a0853710a10bf617e88168cb725b432d4c7b930e2dca4a4c48900ca0f8c63d8949099918ae3158058903310d440c4d698b7a35a2499c33d126535a638584fe92af018403281908a43174c39586bf0e461ab416d852112ae37c20e1c4810c31004600b8011038535961678e7a9aab04745af4ca5859e32926a8c05d1d7118ae039862a99db33b43a14d47891e3514211833b130d35161a68c8489c713942714d418942057423844e38b76138c4c384229a7f09344688250854b11e4152472988fe1ca235dcdcd0d7637c269ec4350df533961648ce494cb02540198a649a4b122c2684d2385a233fe0288493027905660288796811b189c0c5808c81c712340c2813b02b2038a3fdc58d0b1e01a23e8c7fb0fa123f667f88fc9a3732142114cb380be32ca599c11d1ba1252622181908f2f12444a4842308121e5a593cb33164e079c51d4d198d42399c6604cf985a233e222ac4550499343e77484b68cc3056c75742d789221984221818505ad27564ea8aa4860715cc0dc83028b1719ec2c5805299ff1a6c296495b8afe256a67ec44d030a395a67cc57f00a2094a67bc2091d1207fa15dccf70576382a67bc577075607342b384e1114123be49d8be30b7623ba674c3e3094123be24283ab039a23bc2374ce789ba0cc2670c013040a263266cc0871bc924c61fe893098072f3c55781dd18050ffe0ed889e82eb11ec1ff416f8af2159202ac17500aa05ba2acc627031e1562596c1dd1659334675884410b62352a664c0af06392d0e2848b9a881b10345a14cc389aa0c72660c2d100a215fc12a4bb197622e9a658c5c90bd932865d38b87176314245d84c7b8912131a62dc1e714dd288e2028c8a8e8f16f42d985b90b7e14a43a38a229847158c2b482791d2930465cb85e7173d252e66882a30b3e252a5c9c5c70d8e107c46044df89be066427f48558ab63042427c8550a7a150442748559d522152317c62f00b12e461e483cd18f52b4e10e8ad296ef0d442bd8cde96db051c0a78b76958f02445634b0585920af2568c2850f792b3e2128c22881b31842128c68881710342058018815316ec0544acd981e10945994acb884a30f2564c8370a7a20f2563c14f1dd52ade4728067156d2b1604e8d5e95871374560c9f10c8909d613a8058957f107c6614abd83fe0f7449248d180560712440cc87110210b4436473b8af213a410385648b130b24104873a860711fc0578d68858b0c0c1624179811623441eb858902f12aee02e806507f12a9626a81b51549272e4e585ce918b171c4624ab9858e0af23c7c43d08761e3a106cc5b041a2fc22c3c0330b0d2ade04583f8822311946ca811108452ad60ae83db1a1e005438e4ab38b6616f42924965836a34dc29a8964954b14d42784a739b460d0c2a84a538c2e185472a4a1d90ee23922a2c54519bd074e0e981d904de092a506c01500220302090c0f1015e04824f8c58f11f90a9607882a51ba51efe01984fd0f7d02a60548c9a8ff306d43fc4121972604823aec81b015e1d724f2c8090ade203210cc2190495278e67e8d3c935306b46f649a782320be24cfc0a102bd261e05a80bd003122b60a288ac8dab162c36a497d82c63c020b8c07d02e1072629e8cf880df17dc0e4402580de00924a8c18f1ce9216e2fb885a80a713ac029493d83c226a21cdc3cb073519fe313867e87db17cc1f6462b9a8a18aa49bc5f31cb9247603b8b6c921301b473b43f788960fda478c62319c105660ac8d24908f343c04c86031b92180400a8847134e05041388e50846b066c11a471785961c5a3fcc56f0ff123b62b789e291d31724704485b8c06216a330c48d0cc1156624585589197129474348c98d36377c1e048c1805e33fa456c06f14e5225610f8e18903f3ad41af481d82b625f217fc2ff061218623fac4671991158613c856112391e4e24484410c46131a39ec27b03ad1b5609c86c98afe325a337c5c91c6632fc3378cde8d6f1f541c946af8a8e27da34cca1b115a108a345c443124d116e2468cf687ff0ffc22d4685815627c233fc48d1da919ee2bf89288ce71714691466b8a8e3a6a090c0af08fe048232ec8890b06222a32dc3d707f119162b4856304f2165a31bc03114a518d64348d5e865f3ba419746339c6e) (q (ReplayFast.packedGroup 6 0x19fc43988ca8e570984395842b08b60fc43f3843d0ee51cae2ea87230e5609842e68627059e124c3af84eb038215642a981b512fd1cae69989910f71058e0b182f104ee09fc4bb4685802e38721d4cdd30d0a0ad215dc8550e2d0ade2b98d9484c314f4130404f8592082464883210752013c753884b180e39ba130c2b7184614cc3ad87df00b61744391872b1a0e1afc3bf8ac3015e0b242e887f305761dd468c82610ff92b0e15182a7052e06b45614261815609845b94c238ba2342c3ad8c230f99342e15b87de957b013c1a84a0b841233da42ac20f10950ade29e82b68ea717cc2bf848b141616ac2d3845c856f264415b880c85770eac0ff8a2d0b760aea22ec20912422af402482e4856f117415b87530eeb17443908c8d0e461bc43fe875b1006186c2c0861f05aa339468587cc8ea736d42e884790e4511762bb85d10e42323439186ad07561dd43a984051c1603ac30f845d05aa1604672856703ea247c3e64753856e1d4c3ad87f3190e37723bac5330efd11e673e877e856f15dc2f985d10e46122c23c8a0b10aa169c73c8775056e1bf23bac47910aa1d6c3ba877b8ab21f9a3bac5f91cce1fca23cc5d10e46206437e877b09c21d6c23c85330eea39e61988e778b0211723bdc8190a6614c43bd4e758412349c2c78cf69a0b0a643e64c238e461cac68386ad0d7e03ea561c9211a0a3242309c4e90c2504260068108929315d456143338b760cca1d4c4e7075123be2f98c228c7301844a4415985a20562113c5f9044d0aee15d88ee82f318e40bc4ac380ce2b0a737c0831dcd394e2a58e529ccf10f46ee48558b8e2152730c917094139762bc8209124a1e8c3fd804c90ab17cc2bc885484c316fc1304e558a7a1ec2729c73d1465394639e8a2085670b441594e4d83622e5a67dc06719f535965c58a6b14b512462488d649afb1b1c43e47e18fe6321c6be87fc816f3a9c24880b7190a006421087e09c531e7419587ac9af31e746bc87a89bbb02bc6ee85ce9c4f2eac54681e718290e861648209074137963e883550f91054e5d28be503b63032074c0e901ca054c0644dbf871e11420e1c62703853676745880c97c310f46bc495d92ba2e9253dc1e517c111a64728469012929ae5c58a7b14d523f627088fc95a32b4441e43a5874a01a2054c5bd015136560d98e589b17154c1c1852c9ac715d40ea885909bd25561d589549ac332c443d4887853a2c5a2b7c88b0ade221a1f9c3f30ead082e10586b69a43084c3a242178ca6085c00c4841886221023b2c3e30c890ade15b847f08ee1d9268ccd950eb520662b9877e8faf10d465847c5886220623a4c7c50fad18863a4862099fb0cf400c4cf7857a0bbc66ec2bd02b63372527ca4f0f79328e21185b1194520064008a28996315cc3d64c9d82a61a6262dc9571c69311606480de980f019c7264bf79c4e21aa5c7c4e7042f085c1d44aef953631841b68c66842315dc46a82110ac51d7e2f9875e838717d40e145658a2a15921d4c3a911a929d62708976949f15cc4434a4d8aee0132523c553148d224e1d488928e531ca44fd480190022bba523c84f0cad246624983bb1576246232fc65f06a1269e13786f6928b00541a848cd97762fdc0ee8a9c90030ddc1b68aea89af135c40048599c6e044c6a947e58fca299a429ce2910a5215e3128cb090ab122450545038a0614142838c448a072f9c2818bf2900330fc6b18a8c8fcb2f9c1b68bea809b01342b2421184f208423cfc79f1a42297c0f08b9e8f3f2f8462d8b8e8f1f297c5e4836d17811d5e01883508e531ca40f08a748e53301c42a8c1a8cbf0c941b7458584fe362a290c01f003a0002277c0671a2d11b63cf846c89af135c5458369150d135e1b88d6088db2a44627836d188510662a189f6882f019c6ce43a782c6161410941f38d1a07ca16cca4f148e293215bc85908f21d8a159c5f5090e19ca0fbc105003106de6608349012a066c019832710ae1c5c2368e4681f723344d38dd280b7016c40640b18b06202a02dc0b1036e03ec058805b121a07dc3f9890d0ba21c8c370847700b6061421883fd0fbe1dfc3fe85210f9a336c055841883ef061435080ab0fe610c41fe8ea281f702c407d81b78eb61ca43f940fb80b602c40c2890d1a723a2c35080ab082e1fca058c34b01f6202202dc65f00b60d2c6ef405b8cbe17e4486875700b61f946df8cf719fa327202dc7570cbe17e448685d50e46379409c80b100b636fc67b84d719fa13ba02dc11700b62002058c5f908a611d474987ab074d016e20886ad1a0e1e3c3bc87c71ca60adc0db81f701260acc05882d900b51d5e32f85f9121a1d5c3f28ee51b7d1f961a087e48eaf17e43ab8e551ca2175439586bf0e46341c05d8d19132206b474989450fd539562ea87230e02375c6df4e518baa1c8c400c7011bae1f6232fc801121a200c32f87f290030d2c4868e51086a20042b78d389ca324344f288f49c5f166c20d4a89803a05aa420c437108129d65448a930ab629d2496c92d0c160b2c16b492d891a061405d8443027625a4070465f87fa24b202dc05b0cbd1d5e47a8e850ead38663508e099982336467c4def84a637bc12a4ded83c230326f2c90d05821bf43ab8db58a6636d267ec47b0f5533de3f687738a661dca2c5c4930b152256036889486670f6c199445b8c4e) (ReplayFast.packedGroup 6 0x35440ae8dbc831b334c66a89bb03721ed2071c57712760eac0b540c38372030a05fc7fb0a49010e002805b0aee098424985f30b9a13ac021824f085602fc16880510122038c1f885530a7a2bf425f86a1027a050404c8653143a0bf2071c091012a0eac019805105a2124c0c287911b52071409e873b033a057408a8dcb124102fe127842b0086001413085cd017e02ec3458409055603a205fc043017e0fc4420824e817f093c05f8337108102fe130800500b6010c127842b0f220614692860b035e063424985cd09d60aac0e080bf01c602ac1438ac913c62092143c5d10e42323414340bf817e0aec753891700320bbc13d8612850f001421887d30c3d093e002805b04c2093c1688043012213ac0c281af038a1cec2c086fa849f00142e684eb049e0a1c1a082e2850f001412780430b9a13ac14383f105c7154c29e87e2850f093c0218261030a17342758d250c1606bc14383370fce154c32f428784c2001402d8043049e061469284c90c1606bc0c6828f0926173427582ab038214f462a8bab0baa152c39184e10dc20b8c05f828685c7061417480e3186e1d1405587d313861e22127c043000a1734275844b0aa614f412784b305563162127c261000a010c22584eb0fce17342a9853d08860aac17182cb049d0b8e0c281af0e8211b216bc20719f1083e1078cf6850f0aec6e581c8849f00141748c3b0a661dc210bc577162e158c46a80471b7906362bb83ab092a125c58b804700d22b042dd8653020a382a0b5c7650ac5010e29e80428123014416885770926382467c8cc10d4204f4101820711ca026456e89e0808709842498005022e173427582ab02d6086c1688051031a104405d8341027e25a42a98b3f15ca2c3c4cc80910cc6010a0c6cc8704c205ac2e680050556016c275818d18aa1f841d58095071611420c6c0510436154c1c7836715c626d4546416b8b9a001415584eb038205ac64383410aa606d45d7416b89d6070400285cd0556016c2bb82610baa1c8c40c818d0682154c5d787ab0dfa11d43f48405075624ec387824f02d5063640c8479042e246a0b5c0050b9a18a402d881904c215dc0c685c70b9605ac20283ab069a382c47781050ca5085e002826100b6061c2fc873f0fa60cac3a44187859606a42dd867e82d71c8c37e85330eee11d429887a481df14b41c48524800b14f400240c38c5a281c72c40bf820614ea046c2cf1b023a5c059887280a7392408a400b9a6a0c62002c26100163b8c1308183000901261dc83bb10b633aa002c0050c4e002c13085c70b160b5a002c261059e002c0468049000a014c19d82ba811b02fc143400584c20b3c061808d1b0203bc1d98e77000903be13082cf0926023409d8d810016171c06185d10e461c042bb85cd0b960ecc07788ef0c8a01944eb40ef89a6206427640c38ba21c8c3808dd71a661df2046c00b01760982024c00b04c2124c16780bb092206bc09d8661008e023402480530206194c0c3404984c20b3c249800b0176198409d849105aa0bc4024879508560ecc2e789f10e46341c3568e851a660ea43c2408d84c20b3c249800b017604ec48a81af011a014c08182e30ca62932046c261059e124c00580bb02762454330849109d60bc41d3804913ae1e5413f842b0766173c2b3846b0e460b047428d330eee23d423a87a680930efc248400b84c2060c005857f04c201442498e97009216d42d3808d122a0bfc1a4404984c2002c02884931d2e1a842bf82cf0b9a13ac046815b122a365c1a4804919f20a241318309060203bc17f8141038a067472e80c302c6277c6c5854a811b0984005808d0b9a13ac643816a81871f2c0618671012905ae350805104360bcc08b816b0aa60d9c1c7869302ea085c2bf849311b60bf61a48cc10336242a10bca8d1ba22b8a0bac8bb1ba223aa0b5c17516ea30ec572814902d60074548417581b62e046358af115620524544400b8016023427582c10a6638a20b1c5ad1c35002e130818302c613ac0e085770be6098424985cd02ea169c270800b05fa394a0bac08d02ea1f5c762417584c20b3c04681630cfe124c0ba41c99b0e25dc1078018830f1fec1d2416384c2060c046826109260b3c0b184e90ba21c8c0d78217016604ec08281c9030d06be05c828682c72e3c046826109d6139c23c81af07e6105c0b183a289cf02340e4c1c90f8906be2738b8f09d607042bb808d04c2124c167847907560cc40e689f10b1a38dc1f982910ff60e8c0ae81af12461e7a1f9c3ab0aee011c65283f31aed139e04685d10e461c0427387d71a5d139e04685d10e461ab42bb8261092611e41d58331039a19141f181f508de03ac299891f0f0d002e16784e909ce002c38b80311b0106a61d581a882eb09842ea87230dc21bc4299879d0f5a05d43d443a58aee25dc2b18201074919fe24983ab06622f8c0858ce8874715dc1d5833107461fec32244798baa1c8c29987a108f10e8e24983ab020211ba0c3c6e10a6635e2046c2610316189c24985cd09d61cac028857f1d2e1d4c33f815d011a285c0c38db905120a72046c18b0926014474b815d0afe0e8c2338349011a09dc443467f83161a843138cc70cfe0fc42a98a471952036c4ef4753892601442bf8627194e062c74b8dab0d4232ac3a9877302ba058c08a83a301191dce31382cf1276))) (q (q (ReplayFast.packedGroup 6 0x17f405281010b8a041c2348c988207014c35082d119fe026405281010b620d3c0818185198224cc13685d7067a006410281bb03ee1fd448a805b0e360aac61c41f78926025416f846a8377040c168805319fe1a8404c834f030a0cf400c8205198204040c4cdf90229061602986a105a233fc04c809e8207014c35082d119fe0264053ccf9013f0cf4378405380a6027c05980a5867a0d3c37882d70031027e19e82d10926014c05285c50ebe040404f8628814b014c24985c505a21d7c2f9810100a215f425f84d913fe080c0c4409f85a2124c028813f00a617cc2e2875f09ba07dc04f80a7014a17042ed82f880a70404028849305a215f40bb8185069e278419e8207027e38240dd86f1020604140298e4700ce379c1a44207867a02cc0fb41858202081c19e89c7066e0cf412d81770202014424982d10afa1714059813f013e040c05380a51bde0e9c1d7805909f20b8c2e0818505f31764072425b867a096c0c2c1850926040402882d10afa035c09f8e090de213f408183431c6a2adc03389af0691096e19e825b030a124c02882d1066e0d2c059813f013e03941a1845084b70404103c4fd1c1107de08086f11c11014e029833d03ed040608084fd04b5040610384930b8a0144168857d19f233041a581830d4233fc04c81af06860cf442d801919d6256c46d82050202045448c8e3913c1040608084511c29081e12d834f05a20be43508cff013213f467c820719f90be62f984930afa171418684fd1981096e0c1825a856b0b6c02882f90d72341c3568dd31c7a0ad217cc2f91be2059c1408cff198203ac4d443358dca38ba17fc5c505fd0c261e1879e8417112447883f104150bb6408800510110b16229849884f30704100897e828305040df4201836a0802107ce4b1c2d08060d887b283ff188c4f641c98b923a720d5c4dd069e0b24104892503fe224c4258ea71026117473a41978b920e920bfc57d09ba0e820acc4db0a8617243888d1700ce09f41ae8e3282a31c0c45e410f868210140bf8409021e263422385bf0b6e16c42e3815102b2255c25b82c501a2086c4ab8e35093232cc176819715de2c4454d8ae716662d520cbc7d10cd21d242198af31aaa20020a8c40502fe1264087871703820ba40cb8151036a1f445dc4151880a1c5c223817f021e065c0e08499080e054441481b5179e29841b88bc2832f0ba41478499121e0bac60e4151858a1c5c0e08447051e10140bf8499021e054430a8617119209e40da820e82a3034420284990812263422385bf0b6e16c42e384110f2e255c25b81aa821f05fc2238407081210142df85bb032e0724164815502a2043c100806719ee08146a342018d4623a41008630839307240cb817f080e10142df85bb0272255c65988e9047233dc305874f1c6a294a0e4c1970391083e10782eb874620da107cc2915020ddc61741c9881216ec1a681c8832f1c5c0bf8447080a16fc2db85b10b8e0c242478d47032e083c30582c905d61072184c407080a16fc3a7860b068e321410787cb0e66322c430884b19c204e2107c58f041d065e19a87cb0cb625b41e0819703210bae0e085150c250b162238283881203a213cc78f1d8e0ddc1b48a5a835707043958ebb14c105fe2028717035632bc2d884470c4617b4758818502fe0c2420480d10a5e1e6c0b385bf0b7616dc2e38411072e0bac1ed86390506139c603814d1c6e092c2b582c5058209e41f7867f076a1f621f7c2f90d723aec39f427984961dbc3e0872b143d06ae2d88447080a06140bf83091d6214bc20385bf0b761e4c1d78d4707720a741f789f1039e23a40d58279035a070416189e5101213d4384875b0f9a03ec3ef473f8e02341c27a87ea8e571cfc3a2872b10020dc4574474596ae0dc45ae472b8e8a0dc45a3872b16251d165a5872b16311cfe1bb836d10022d645a48b150e5735c440a87508e2f111c20385b10b760d142a18711081216fc2db85c70bd2181c0a68e3e81f71afc35486b101f51c3e16482091ce11bc60de81bb00311a763fb869d03da07945ed469d94f2078c534468b879635fa33fc1b503621e2a338c60b0c0e0a3c6fc839f04a5198e2a18dc48973001402d4217928216f40ff41a980660712085c2cb090e17d42bb83ab03522f8c08585a90b7612e410b466193aa34da32fc2e900b1191631386448ca7343c1ae46458b8a0fca316c22d0381144e289899a8b9f38dc75a453d985e2b3c59b43c3878614f42e781db14d6109451b45cf94b615962128a348a7b2e2c0f381e1164514ee3ce828510610f0e1e18425164a2cb451c45319bf609c46f544ed84820a3a274c4e91776307c0f38a9c89d313a453c81eb173113a60f481ed14b106ae00b84e5035607f447444e780ce359a264c5f705d201641ca869d1bca1aca248c1e314fd11e671b8dad049505560aa8cb4886300344a244178a7214fc44143f38af632521e1ca6b17350ea66ec8c3e85070f8c14143a7925e37ec12843a58a8617aa1d1c2850f610e261298cd904a9096e19e825b066d01160558044866f271c00c81bd12650cae2fa848512b50c661d5878c8613288c1e18b7285ff17cc2ba8cea809b137402642fd89c2327c2b242f1892615ec45c42e389261952061c57301850aee04a8395060906be1678183035d0a1e676861a849f24ec19881cd1c16) (ReplayFast.packedGroup 6 0x10843a0848b0af62322014c421025600940148129064a0e0443e8d1300f62dda095c08f0022009468f8989131604ac5f741298022023c0128a67094a262c5f3812502522fac3f283c700f206241f385010db6369416b89091c9e2b645c38d1f077e122c27e82471c82153a095c4af096a0922094c08f09662fba092c44b011d00960928ad90776049456c812d16d204a45a68145022e023c2528beb00fa05b434186dd004a2f9c1e387e507d50096533812515b204b45b48129169a051404784a5022e2fac03e816d0d061b74012803f876600fc1f34025864a049456c812d16d204a45a68145011e129408b8beb00fa05b4340813300520d9c0fe837906ee2fc45f68421096a1efc03d8cff004a0062092c08f091a045c01d8a67024a2da40958beb028e0d9c0fe87e50c0e2322095c2dd169a04ac0928b6914ce023c4c4898b05be2fb41dc84bc85bf01b408b84a500223a045f383711212190c3238d930d0205b40a48bef17ca0f5440e88b517aa22545ec42dd824a2da4533801d00da023c08b84a5115622b20fec48d09a2280c6dd87e4824b045c0928b4d03fa0b74533806d0c96260a16ecd590ea1097600e837901cf2424036887081370c54073408f811e026c1c5837f04ba2f9c5f682b3884a2cba12ec09b011e032c1c580d99d1a2fba047c0d901962cbc5f780d9011e2fb42128be707be0c52035c07d0022347c1d98be9078a0f9c36d86d91b4a19942cc8e4f00062e1c1ce88f3046e27ec5ec889900d62f9206cc08f01b2039a0a3c07d003a233a06cc09719ae2fba047c09b011e0e045f3408f81b22da40678b2f028e299c5f5807d01360d9c1e38bef071e0acc5a682d70c9e35fc0478bd905ba235c56c408f8022023c12e8bf311322f9216ec0d916d2033c597814717d601f404d838f078e0d9c16b8d7f04ae09b216bcbf106a6299c6bd8da5121200e456c800308be28cc38c850304e637a2159ca6701360d9c24f815d17d20acc6d2890915b2117c519812911e50ace00886db0d16095c03483e30e6a2fca136cde91465096e6fb8be8840f0da43f3409b97de026c0088cb68137026c3f287e6813700c4103898913161d0412d887d1a26136c36385c9107e399203dc09d01360c944c4898b00f5096e059820700621d0419280190406014c12d873109462e1c5f680110522019c47181c9036210e212dc32500221efc22f829100ce09cc40f40258ca201d40088b87094600940f3817315b22f645f983bb07660a445c882570f0509661928234840f081c5f38325068208d607c8bee840f10845f6820717d60da41a087e6840f108419d8bed07760d041d78be915b2299c4148be706e2242432086c10736114c24c8bee83770de43f3407b8a1a0d82038c3c917e627a45f7404181420322008c20717da004456c808100ba01045f384251b422cba035c07b037501060088ad901060184192835d0706117a008c06117de017c0088b6913462f645338041136a086c111821f170e2f540198d9b09fa24f201fc3c517d10046533801d040e2fb45f7804100222fac25385990c8619246c986dd008200445f5806b00ba35cc01f83e715fe0f140384207840e2b641018be714ce00445f583c7008201ac3ee8908840f020c22f8041071e1f9a101cdbb17dd07f60658b2e810b3694484404180222fac030836700822fb41b48dd917cd01c61368be88083010403088a680831f94008c06b1312262c045808501122f6456c8b6914ce00740fe8bf30082079c01c8b8706ce080c159893d101e01c45f38011046a364c5ea83af04b22fa41e58e0e80e307f45f9808b17b2299c0428ad9008224f400e806b00720d9c289404183fa2fcc0448b69010a2b640458bd900d6190c6c9825b040e2bfc5f78a67003a0b5c5f3837300622fc40388041170e086c10f84fd1b362f5216bc2b31b762fb2159c37b06e22fc40b98be68407080c5f78bed06e2355c5f3425b8c86364c0fe8bf314ce021456c808b17b2097c12d426d822e046c5a680990981097e4da80710436087c5c3856117a9096e0458be904b62f9c3f3838708bd096e32086c303fa2fcc0448b6901162f641e58e7f00f614045f288a117dd081e7698642840705245f2897d17dd07f60458bd904be299c0428ad9003a02245b4806b1d022f9c1e781fd17da0dc42cc86410d9e051c597808900ba36820fece8117ce0f3c0458bd904be299c0428ad901122da4035838b0406383c6c987310023007449e84fd03fa2774008420381122da40a28147169a25a459741fd8c6e35cc57f41f789be32220ddc6d71b0506261e3807907ce1b6c6bd8da51c5506162e282e2820727f46d74101827e07d472240ed8a4a14a41f081fc814f058428f40a583820a3c5d1409f8b9217a2039c073067a0d0c04f83bb0d12195c3f3836b06ea1a1c3498dbb00ad027e2fa85b50b5a17cc32b862b072a2a841d783ad0d661a241ee836b0a46214c076407389fa027c301857d067a199c05282550e2a01ca052c5f70be60b74336823103b61f0a04fc6030afa13f4129864d076601ca029c5c505a2014402986a119fe026404f86c919520acc178887300ca3afa04fc0530d420b4467f8099014e014c35082d119fe026404f80530d420b4467f809902023304052834f067a00641028188814b330413682d100a633fc35080990206)) (q (ReplayFast.packedGroup 6 0xf663c3857110590316245807301890f3e6e68d848283062c1678ceb027621240a043cb8b8a35f21e4c43f10bd0f1627e8ba8878733ec02c43b5836221ba109cc0704250eb6223808e874f065c3038e3e874b113c04743a3929e24fa111c2cb0de9087e10f8223172908861d18221044626821d1c963043e259a1d0c939098608845cb439d873a07840f68c04873b29ec618439b80c603221cbc4170fcd09de13b8a0111bd0e2e2428654871326fc153437f98b2141c620436f80a223ea1b4c4e103990aee64782bb0df212a20d5c1ab0b210d1e2e485430f310cde2e48e04866b027c175432d889a023a10bc2090af228b410b8d8f0acd0cae2fb865e8647387c12a431d80323a9c7644101820201e215bc4d50a6a0ada18bc903120a1862047c2a9011d0bc60cc88d0825704ac3f340f985e203e2186c38301f10be60eb80671add0bc61ef889d0a8e1cb2136c05f1c4504ae689836e812f10bc3f3408f811e189465d8809025615243f3862510ae344c2f685ad012d04ae04788570c4a32ec404877f0a9213f43f38d1304da04aa0afc9250f99023e047815f05bf2a940da8e68812f025c26b416d859a0c5c1168ab8811f023c0af8625197614bc42b816d0a921edc6ad888282db0b7c42b816d10fd0b8e1b88ba682db189465d88570a9a13f404787b70fce10cc0d88baa812f0edc4ad408f859a0b7c31285ed0b5a215c2e1816d05e2025c171832b1952126443e8da9011d0b8e16f815f06560b8a04bc62519760b3442b816d05be057c27e82f90656126404b42f98656126404742f18c4a17b42d682cd1189023e0478bad03ba2a3a171c49916190b7e0c7848b03e505b639e8dad062d057e0af816d05bb02bc3ad416d8fe618942f685b1015620ca0afc2cf02da060c0af42d788da1f9a14ac29500b610dc3bd4295990e10d425c8294858f374c411429586960a52159c1e7174d09b61aa880a84bf3534545425d850a1eb212dcdcd104500163bc80050f01096619e8684848f004c6a38430846f172439341038a6a0a140d98102846b11fc112c0af041b06d4153831d066a1a9a105c701036a167203fc607071201fa073c01d01cd080e3cd820a83ef044c0fb41fd9b4e11e20c3c4db0cc5042e08581868213004c08440098b1a00220fdc32d07b21c7428b41299b92180c30085fd109205046f98129038907ce311844d1d1a132a0c4c47d0446089433c416d855205b20b9c2c9141505b631289b282cb0cf419b41579616179c58c414b836a0a1469981f2813f150c04f4147891619ea0a1c0af129504b601984fe825706c45d34129847a01cc33941259bda2a1208fc503041904060ee8bb081fb18642d582bc81b311fc6ee407d87fa10b44f389310e5e1ce475b863f029201f437683c904d63b3c21440cb8b9a29ca063c5c50bee0b1c31383f2818b171463d409795f22c0c0ee8a308127124c1688051020233e2042c48b1c8101ee54981e1183501e66798a9280e30e0c689402d805a1d02035cb9b084a2c9201fc8090efe00e42998039038239541558043051e0bac7264039851e2b440e0820105562e5a011ccf10a31007e53784911561004602f82731db9000e533803f06ce000c57f801f00220dfc5f580790072192436e802304b500fe12c801194ce00445b48bef007e0d9c35a87e4807f000c57f801f00462fa45f383cb007e2fac03c87dd007100fe5f3801116d2008c5f48caf08a60eec1cd8ad9010a1b4a008c01102ce0362012c19503f500465f78dbb004a1f945f7803f00220312012c00315fe299c00f80750072190c6c9806b07760092035cbef17d636ec5f3800315fe299c00f80750072192436e802317d20f2c1f4403f86ce008c5f48dbb17ce0c8c1e5800315fe00441c5838f17d6299c5f8807d003e00e416b86410d8635641ab850311322f940a48f0317aa36f40ae8161169a2cbc04980c68053350424c40238052000c57f83b315b20ebc011811f023a2da45a6816517dd00a601483b315b100a60148b6900062bfc08f803e8053000c57f8029169a047401fc3af004500a65f78467195e2fbc5f6802917ce008c08b8907056500a65f78a67000600a45a680fd0046045c48380e48053000c57f811d028600a2011c03f17da2fac0018aff0046299c1bb80e6807f000c57f802314ce039c10187e48053000c57f802301cd00966b98ad8800700a4047800317d62fbc25d8e8c8007000c5f3803f004a1b6a01fc00317ce00a45f68369078e023c2528a6700f20f9a012c02917da0da4012808f094a36942128bef165e299c065890916d201ac56c400394ce000c7408bea8007000c56c807b00522fb41bb89090c921b7432386810c86364c0368025011e12941f383c9078a2fbc5f98be91b9e097c5a68bd9115a01c45b4400380522fb401280111a3e0eec1d98beb17d20f14533807906ee00fc36d86d91b4a19947278039170e000c4798237073a117c0b9872880f70c9404784a5012e02645978b4d029601ec56c83bb17d6049411a403f87762fac0148bed011e129403c8377007d04961d98be9078a0d9c1c18a6717e201e401f86d70d9e095c13684ce80f7025c5978099169a052c19280111312262c11a836707060dfc5338bf117d601b4484825d0c82046c5b48bef02ae0f7c28e806917e6095c4634029811e04a401481250062) (ReplayFast.packedGroup 6 0x79c1ff4045804622941278966807f009401185c50b86152c75588c301322722012c0230b8a170c012854b1d56076446189c9023a008c2e286110c1a066404540258b8a01a40e080251d76226a012c0450106024c0348025000a00fa049c0050b8a170c1b385531a7500fe2e281c1007e145408e403f8fce170c2e2803f0382169c2d18523071e079c4bc860f0b86171c3ac888081070094022851b1186039c08e40698046184430680e701f9009601186110c1a039c07e8023000a140402288a51392146c4dc8515139a270403488dd01ce259c2d3860d03620ecc4de85631aba08e436289a11b120092034c0231382039c1b689b51c6e0882022c0230b8a18443068093004601a402288a480d307b401185c50c2218340f48093113501160f58966800b001402288bb004627140f68142808b01142e185c707e22202022c045028500160a185c50b86213c04180230c2218341c28069000a03f671b824c800b0e140348e37070a01a40b6827d07ae160421580830c1a22c400283b10401001630786110b4a1814306821d0de6001416a80fc800b17142e186f3000a1dc210ec5c30f790806011822111ba234c10e88d882db0e140a1852f0b8a169c2d185c30a463aaa034c1430a5e17142d385a30b8601a20a1c20102860e440b6424f83ba26120a1c0830402093c1c680230285093e10083f10106226c42e88ba8403020c01185c50b8608042a98142840317142e18553118505d60f0895e82db020c01188c30287272408ec1e712fd03be01181e503c6229204cc1e11339024e0cc8e37011734fc0e040838066008c2e286110c1a0704480805d87760c8a011c08300ba008c2e285c3109e230a02ec02300ba183c3068a711191017601187e70b8a170c02e808b13e60de42a989f88117017401187e70b8a170c1b683730aa6282202ec0230fce170c2e38ed700ba27e41b88a1108a212cc509408380463b5a02ec023008b17142e1884e804702640114039862207ba011c02304de170c2e286110c1a00fc1e882628047008c14983f71aa2170c15589da804709cc2d185a71bf200e401185c50b86152c07782ab1c2900e601c8de704e216ac30885c30556274466c8de7057a102438d4039861e22a40c18307061e0d9c30785c50b56184430285c70c1a00e44b58ed9038236a40b68d5f11c2086c09883171ba2047449a4039831e0c3c01185c30b8e21746df89d880470d9c01c8023008a022c04183f7072610ac02e85c50b4e168c30885c30c1a2bf4217826300d314a4755405d8b8e377c041808b00c201742e285c3051610d4527820104f2226c469896f12ea21b47558909078e140432086c306ae100c4d640458b4e18340348877052201142d3860d00d221dc01180390b8a168c2d585c31d5614a472e8ddb1c6e0da42e185c710da1ffc67c844b015e050a022c069008a008c01c8093086e284a049c27913f2169c30688770b4616ac6418e5d012614a46ed8e3712fe26c40ba824f056227aa127c30113bd05d62e285c3036a209a049c5c31112075c262899d0a122862034c045004600e403482790512024c0ba85951ce5024e0118279051200e404981d71ce60f8c5094093804600e42d385a30a5210a2034c0390b8a169c2d185c31d5614a4739806907c6024c4bd80e780663bc2049c1eb117d01a601c85c30b8a3aac73980450046039c1448594808b008c21f85a70c1a0112011c0690b4e1834011855900b6011643b82928047024c2e385c500861d542e987230dc201146ef80228127171c2e280430fd901a62e285c70072022c1fb8d510726377c21580430ba61c8c3708a13008a008c69e85370b0239cc43140458b8e377c5ee885e8073169c306809310ee02646fc84e700d20fdc01c85c7114e321c43340398b4e18340498877013237e4273806907ee171414a81ad1b5210842e185c50072021c6fc85a70c1a21dc140860f0c22169430285a9107a1aec41780fd05aa0bdc35c824f1a0e1c3c02282a6852b2bf414a896b03d622a214ac5c30555050e2e1882f08960a9443c40998b8a170c176409381260a5448683811421024e0a180990ab2024a04cc5c50b860d6c21c409382860264049444b8b861db2049c5c50b86171c436817501ce0a240348ddf0ade169c2d185ab0c2216542928d171c6e33744178299136e118c055876d0b86171c6ef85c50ade17ec358809285630ac44a1815d142505d62e285c30871039e2e285a70b46170c7258e63052209e40088eaa81330d9c2e285c300ba01840438083051610d4100889b128e234c48486431b26171c0738d73022e046c47b892b013221f20a1c36709ce10fc04183f7114e171c6ef85c30b8a00e42b7886d0436050c4408174887f139c6fc85c50b4e168c2e18069002210e67558428886f169c3068eda886b171464181c0885f170c15585c503823aec4b544098b4e183420442798b8a170c13c44298b86164432e8a188843171431644178b062212204c87700b50e76246839c880f15cc65642238bee088c09c439d8bee0e7207dc0fb0c410ad616882b487bb15d426e85cd019615441ee43c9887a0f221f9c2c10df90fbe27e8730874324e41d08ad315bd0fae1a1881682ab0b2465989571bfe05521f4c5e30bca2ac21cec2cb1c8106e60dc8994803f0e7400f43e786e21f9a1eec12d1c21)))) (q (q (q (ReplayFast.packedGroup 6 0x1ef2026c4171105010e20287fc8013022c02a805300b6013400480430f8e3aec40285370b25016e02d800907d617443918d07019606b40268dcd1a0a274c3c340c78fa604a2026c0c70099026671b81d50e7a3b0a026c08b00aa0b2c004805b0b9a15d426e80ff067a0f742a8804d1aa604b413f884a80ab01541a18098818b02bc3f940498f6e0a1441c4025850a1f7a004c08b01fa016c00483430fce150407183c90baa1c8464680250b02186a004c05b0aea0124270800909fa063c313805b0aea04b40628e110f1a354c1d785811a4a10ac37d400986861f9c2a0805b004615d427085cd0556002407e845f152228741bb8c4e81fb016c2ba84fd009100261a187e70a821734155800880b7038c02d40e797ba1d8a024c5450091031e1a1808a80b7022c063805300b61fcc48680e70876200a063c05b121a17443918ddf1b3a1bf202dc05b04c2080448685d10e46341c04580c7044e34e41ec87af0696342407e80af0e99089e1008261121a17443918d07011608a43fe822708fe0a541a5879c852b1ebc1a5881a845317e448685d10e4611dc6e08228818f031c04542618116031402d422986961d8a100c08b0686022c029857b121a17443918d07091a016c0248201000a06b468289f4844f022c2fa857b00b609243ad40b799f2081419d80b6843f15fc55e83c083df0b3c2498260831311ac3fe413d9a621ff2094c53b05ee20c2046c08d059e060c02886010bfe17cc2fb8def109204f2046c601059e060c09485fd030618042fa85f7059e0c6c028808c825308fc094813c8107014c041417982f208a433c41798bf2089c71886750cee33bc35e82a703120bea0b8ccdb0ff902de1a680b681ab107c3ab40899d021f9c06a81b5054a0abc04485e70d6a2eb2044c1b50fce035474082a5055e13ac044829509d606d43f380d5054a3a04157808f01ae03442ef817911ca3a04047866707760c240eb814303a216fc087800f02e105e606a82a5036a1f9c74082af01a2035c275853f04161b34044808f0d1a0f940f783af043e00dc1b88d6515ea2ca45de8179062633645e38bb3172a0f34563421f8aca0df20f7c2571d021f9c0e581131c6e09ec0f881ef006a00dc1b88bc716522ecc0a783af07762ef456a83cd043e0e62044c0890cce2eac06b85df0562388c04788e50f3e075c0a181d10652003c1a883bb021d0ac625d8bce854b0a9406a42af948a2d845b185e706e22d9206ac1b50fce14fc5d782b117a2035406e8b6681ab06d43f3853f05622f445d783bb15ae036c06a8afb055e2caa158c7e70a7e06d47408e9e854b13ac2a9429585c6295a145c4f701590a26057879c8283188c6924005800a0502140c005065d07ee00281fa84f300143294261800a1d7a127c005134d09360028ab28493001467541c7800a071a11cc0050b1505e60028178845700144604221800a1b5210ec0050cf5084600286c88403001420041cd800a126a0a6c0050299070e00289708367001474c41a7800a1c920bdc005195104be002812e82eb00146cc4171800a228a0b6c0050d8d05960028c9682a700144944147800a36420a2c0051a19050e00286f6823b00144d5410b800a092207bc0050a3903be0028cce81b3001430c40ad800a170202ac2611011002617080090116012427e8c548013038c3f9808b0092015402d84fd0116137408580490fce04b407787fd0012001426e838b039a255415c819b0816382a02ac0e30b9a114417980d9009206b404584a5031e272c71080ab015a037c4b484fd16ea2d4c0a280550cfa03da085c57b0115042646483d31d41038e1a5808a8093022c1a580e301160264029890d0fce01246ef83c91b3a23d207eceb30df90126002805b059e124c2bd890d080233ac0c581c30b5a16d43fe885b009203bc1d98cc708b6016413a8dbb0b0a36c45fb862f0a59038e07187fd01160d2c48687e70fe603be21e863d17c1038e48685d1011613741a5809902160cc42c0890d01c603bc17f822b10bd03be3e98c9281c71c8c370808b09ba0d2c6d181cd07560264029810b0422069c07183fb193e1f9c21e84151bbe0bfc17487231a0e173414782ab1a0a274c3b8815281c7001419885f30a16038a04cc08b06960262073c0d90eb502663f387f3087a37f43ad4093890a1ff2045c0431011020e002818b02f6189c166857f008a0dbc65480511a4600c442481c51bdd00263fe800909ba15d40968da30756339c0e6819b08161d9449d40098c1213742ba812d1b461ff418c89c7081600241d581cd02ca24ec4a481091c26221c01440238aea07dc0114069988607945434045800a051a01fc1b310e9009627080091b0e173c4bb40239c6e3b2a002c069007e140401280050046171430885c30c1a01140e082510116020c45b889f115203bc461855306ce230c768838f076622bc45d88b31cfe10946bd88910db603440b888968107183401186110b8a070469f800f04a236a42e18edf03da07844cb899d0aa60d9c4ce85010b8e1efc1d9898f132601446ae80c10d96020c47c408b80d2183401186110b8a009402281c11a7e003c1288da9007e140400285c30b8e270445289851dbe03bc4e4855306ce3b841d989bd00a2357406086cb11fe020e32487ee80d301a40cd8033120101a60128045808a01a40ba889a80d3) (ReplayFast.packedGroup 6 0x9a46038c3502923a3c01b80351826244c6c6828d0c96277457040ff80b609ac0d6820f088e03fc1e2882a829f0aa4135814f059a0d8c61e84fd01fd053e02d826b041e111c4154149841e053c0a48b3b01a62dc2154c05b04d6083c0cc844d03a2018c033828789423132135c25f0006016c13583a7050e36b46094287850e2ea2135cba904d6304c143c1e7151509ae02d8ba9041e111c54581eb04be313c001854d04de0ad2107c05b04d61b446258a8b07ce30f41078c4c84d7344c6258c3d07ce2a2a097c3bf025d099e02d85dd09ee05b2115c34b0a99081616485f71189067600b819c83df0474115824a833b3a9c1028b04830722340f740e797a2298c1f38bc48187111c02d408f8a76001602d82a90009002e6d68002800b016c19688030016030c02d83a5000a023c215896107fa1b7c374819d1015030e17387f280170b9c062800b0eb5001602d800b05ce10644fb852f000a0cb46ef885f0ece089443d400580b6001420c80c3071206d440440c380b60b9c2528ddf000a27dc29784190a02023c2158865018606d4669879d054e14ac43583ed0d3e1bac3a180930dde187c30d8c811dde09ac133400580b627dc29784190d5e0b9c0028ddf0016039c43281b50372334c3ce886b07da024c162882b1759039e02d82e7000a377c047842b015e0ff43b481b503721d3414380e711da1604373876b0d52349c1e7408d8b7e0bb2005c18300b61894167808d063e392c19682210015023602d8625011a05ea173c3ad00b50b9602d81d7028616ec71642d9820e34520fbc1f700b50b3602d85c90a8635d215dc1d703aa018c6a442b580b6345c0e883a71dd90a7622b87de852328ec2128a8685072a1461b83e71a2630ca13fca85174a079c60642759576316c622427381fe310a034c00300d2117c55b80fe84e314d4487424998e631f41f38aa8842b016c2f485c90255084602183af05d907be34d8188839f071c173410d856a04320c4c0430311071e0318d0082d70b8c2bb831905da16ec0b541af872a0c14171410d821a0bb20cec2ff084d062e1d685fd0b9227bc2fb854702fa1a6c1e18dd882fb179c34985470d0e081c34483af065505ce16c8a4b040e2922077c48f12b615fc2e480d9010a178c2f081731a8e04740778db319f237e438f8e1482e715fc24780d90bc2178c2a3854301aa0a0a0aec14d0342073c22a415b9a7e06646d941058e3e037a07fc0ff06220c5c54540ff86622a4207ec2090af203f42de856907660a6c0d4832081fb08242bc817312421e8c371827f0b120ecc2b340e3945e2c741888b1281970c1c52a40b7860e2a1a045caeb062628a2041c083144a0c1c5744083840e0f9c513406f80de2d5c1838a3e80df081c1f38a4080b3132c3dd869680ab11d421682ba808f02dc02981a9042218942bf805105a20a6c10283231d8633743714009801e004c0604005869a001419680fe800b02ac313848d11f6062c167808302760024266815b008e17fc6e383b100b20a74138800500dd011e05580090c4e062c24688fb099a0ef41244009815623ec02380ab03161234167813b069a002407e80eb0106041412480830ada015431381ee80ab0154166855d0115015607182e500aa0ed406541058be6371c55a827502fa08542ad80e281fb0da42598abe801302ac1b484b3157e0d340c582cf0156123409d83690106062c31382cf06360a440ae8e63108e0924139826f096612343ac836b08ca1a5c08280090b96353c6ec85268013020c148827304de398c13c8009015a14b414f8551033a128a004c083052209cc1678627001206bc0f78645038e326c2a98ebb01fa2f4a1b5c15d0d2e041a1b4c8fb08b612340c582cf027628541de8d2d04910d36055895080130c3442784db001107de38b833f068a14bc0fb85c90a5e35d41a6835d09de061a1a6c52f06ba1a6c2af8d7500ce398c317814283ef172465f8e3309b61d1c0fb85ff0c0e1074056405786960da402b834d199504de1dd8136869b0d5c1b485c90a5e16ec20e86071d020ebc29185291c6e0f5c13e88b080af0d0402b83d50a5e0da41ab85c91d622aec25040579d0214bc1b483570b923ac402b834d075a316a1a6c34d0a5e0da41ab85c91d62111c1238747157603240a3841f01c10da61a58341109d0d9e73680e083130ad40c4435786960d041cb435580860ad42114351901614d4404433d861a202a198c313189d0cbe5c583e70f3d0ca617d84aa8633024c17182f2862f0dac3f3431386da1f9a01ac0350fcd00de01b87e686230dcc3f3430f86ea1f9a186c5390fcd0c2629f87e6860f0ddc3f3430186f61f9a17fc3550fcd0bee21987e685ef114c207411588a60452179c46f0ff90bb623887fc85c70eac3fe42d588c21ff2166c4950ff90af624b87fc820f041c3fe42b9890e1ff215ac4830ff90ac624087fc855f17d43fe42ab89260ad2008c06300210a962028958850f10b414340d586520352011c0231ac5083e192830c80fb11ec03e415b82b6083a143c47b050d09362dc824c852b02bc69442618886351a114cc6b084a2d12113cb6f0bce2dea100c8230f56273a0c7c51b0e6105e62888822820b04143fe412982d205e2004c009111103fe0048e0081fb002432e40e38012222a065c0090f9d022e004886c80b7002440840558012)) (q (ReplayFast.packedGroup 6 0x316a1bbc79900b507ce0f9805a86eb00143714085810a016a1b9c0050ce1043e02d8005021d080e101805a83ff07fc02d42eb800a0baa0acc15900b50dc600283d0814b0014052436f800a13b21b6c00509cd0dae0028df88393072402d4369800a38621a6c00509910ce60028ab6832f065c02d404f800a013a048c00501210cd60028c06866700143a44331800a255a196c00519650c86668805a863f304402d431d800a287218dc0050cd10c5e337805a862300144874305800a1f22177c0050ee10bb60028e0c85d338fc02d42e7926e016a16ace5700b50b4e0028702859f1aac02d42a98e1a016a152c0050fa50a4e3cd805a851f332c02d428d883a016a143c8f100b509ae0028de684d3253402d42658e9e016a12fc72d00b5095e2f8805a848b1b4402d4241800a1c7a119c00505a508c6227805a845f113402d422d9976016a10dc5e900b5084e2f1805a83f3188c02d41eb8bbe016a0f2c5dd00b5077e2ed805a83a7172402d41a5888a016a0d1c005106106860028760833f00141744191800a06420ccc0050525065600282ee831b001441d4187800a20e20b6c54300b505762a3805a82af00143ec4151800a1f7a09ac005051d045e2a4805a822b179c02d40f78bd6016a071c5ef00b503062f6805a80db001441a403d8bc2016a01bc5e500b500ce220805a803b016c00d8ec114ba29f40f48aab0a8e066c2aa805b0a8e07641258cc11b3d006e02d8549003a00cc344801a8067001402d8aab14ba07a453e826f051e0f444e3818703a5007602d8549003a00dc52e401d80b600142a4801d051e008200ec05b003a15240898021955629b40f18a7c803b016c00583450a9228346af8689155629b422781e3072629f427c803d0bb605b2003c00500b600040058007003a0084019806d01c60904089823d005e0d142738d5f089e0e4c35b84f901ee0cda017c05b005e242c3428da9033e030424780d90bb62e4a089c00b01b60272071c037171a07945e5409d801601d602d800509ce1adc1c98325007a176c0188df9012a001406b80b30dc6348c00c8c9b140a06740088595022a0b8a036c005051e00ca01ec05b000a139c3964035800a0542019c03500422f7c00e81e51855008600e80350002008402d8005000e36b46f085c90026068c35586070c16057414740219856001c0f5801b1739007601a80010066016c00285470a92002c2f185df0bce001c06680d702262f7c5fd8b3116d6139c1478075003a06cc03680e3004234743218d93007a0054212836517f100f602d80750016178c003803d1b3e04cc09a824501b100f610d8adb007a045c43e401d800a2f7c147821b00ea001c04e815709da08fc11e80d915b6123c00e8d5f1a3a045c4c04157800a16fc5ef828f043601d42738df9000e038c0108d1d0c82190c3488d93031a2f5c0ab81950a6239bc156832103f238941328c00831b086c1188233045e2b6c06c803d022e046c5a78e9105a9055e5fa85bf04362f5c58281951baa2d3c2328bfc8227016c2a385490016177c0038dad1d82076408981750e7a075c5ce8b35123a30b412b802116da34743208913184a0ccc61440ff854a05d2071cb8d1b5a2e7203bc005051e07045ce403380b607742a382a70d4a1c144058aa50066016a01ac1e1068200d2036c05b001603342a385df088a001c0ba838317f62fe42128b30806b016c000806d006a004c43e8abf00b6377c003800b03da079c5e58b8d0bbe178c2a48547034a05140d0811312ee32ac5e6804d0582063201ac05b00da07b40f38bcb006a2e32036c06d000100ae015805a80db016c005800703da006c5ff802b8bbe178c2a481b301fe2b1200dc05b03323b0427c8da70b9205b419c400180da2c1c1098a2f000206640f08b008003016c07181570a92084c517806d160e01dc0ef821b038a006c01580011ad6193c6d28d1c80db28bc10981df047e0004071852100da347410981df047e000410d8e028427016c071815715ee151c1098b07145e07746d68b0084272bdc0f38a2e83bf001402d80e302ae15241478b0705d607040da8af6833700140da82ea82af016c58e80e3033611243cd8157000a038c27386b683372c6c0028b1d038e3544149815783362c1a071c05b01c62c740ab81df16260f9c517420f89fa20aa0efcd13000a038c58e8a2f0a362c046ec84e703c22c1a071c0e303362c1c00284e71bb1038e29780e2833707b4517419380b6001419a414f957e016a0a4c005042503fe27e8cab038100de6628ccd17fd002e0058036806b151c0ea40338a922022005c05b006a19ac005896900b600d40198c4f0a922cec342844f1896313444e8aca8067016c00280350a5e1c4c6d3800303c6304c6fc84e7050d002e02d80350cd600cc627800b1b4e000c07f81e3182503fe02d8005006a19ac22780330016369c00185ef0b66313c1478e0d045a37e462882c31bf614143e48c348017016c01a8033189e19ac5d481e903be002c6094033806600de01b825f000500de02d8035089e312c33581d50576075c00b8b3b00ce0d94565403380b600d42a486851b520704019831d0032064c0cd81991812001410d803516a22a2c7478c131bf208fc6fd8ae1186a01b400e8dd50d2a347201ac0050552000c135814f00ce018454580ff187a1a6c1f08c4718a2) (ReplayFast.packedGroup 6 0xdac17680c9002a0d94006800312ba0404182400d81060184045807906d6032400a8365001a004c70a826b05da026c043800f06de08f40e28097022e035203cc09b010e0184045800f01061cc4046845f06ca045c03c8da90736165a03cc003024a01e4182409b810e01844b482e10116003c16482bf0b7e16cc05080e3019203a408b836b03661cc2043c06112d20cd4169899f033e09dc16140618116020c0078061066a00d4001880f011a0d9414881e115990186041806105da160400780e501561cc40d6852b0c390186043808300c21f52046c45f0e62045c3424061810e022c030806506da0f4c1ef8359011a059407280b30172006439d81b6811b0f7c1434087801e000c043808d18a6054c148408d81360194030811f07b6058c162816505b2041c15c808c82cb064470a409b823e026c0b1c1f90089026e043800f0006044c148809b02a7078460b4087801e022c08f800306d60db4043839f160a16cc06081f90226128414880e303ba045c5d6823f02a5021e1b580871c29054e1b6836b073e2c142d9829b01820dcc18581c4823f001459c8c33084a30da06ac11f060a30e204bc1c70d2e07e40ff82b102c5022e04180d5001e022c2a681f909fa054c1b58375008a0d2c14182a5012e1fc20a9c08301aa153427e800f0e61035612b808a80e30f94038408383a609140ae80c103f205941b68339001603546ec8082801f05cc71b8185001e074c0e480c105e236ca007c173030a075439e8da705f2381c15d800f0e7606740a98141030e09fc18285831019061e2128b40830b0dac1b68d0282e738dc0fe81d303920304303860b04c6056a0b2c1d3048a0574060814783f2016a03dc3e714ed01e6001807b00f2142465e410983ae071c15d8b3c80b7016c045c08b001601c6038812a8117044c75e808b06960d5c2a68c4307ce2a4202dc2e10226074c0e482450182181c304860b02ca002c55d81090a3e016c0a3416583a60304305824503920b84041805b031d051e0a38153950e0acc607414787ce2a3a02dc05b0381044e08981c9028e054a02dc05b1055054e40785871c4d051e089824502ba0db419c800b01ab03541d44141901e369c713411398a635440e38199016e315c0898c0b028e054c62481410ab620320a9cd5107b6073c690414798a635440e38199016e315c16281870b06063417181418aee159c089c1d9101d03fe0fc84ca81b70b8c10b40b7838e254a038c0d500e202dc61f40d5840e0c4c54640bd891e327204fc27b0329027604f809d060e081c54a40b1862630840f38bc0813f2a5c62e83e718c9027654c831318bd022e04b82fb10bd020e1838207150d01d61fa82d480df3584100402b8a5e05cc1838313044d0086010808b02362d641898a428043020c08d806e803b04d4398401b8492006c5518207155d006e183831318ed001e5e483e7177d0006005800101ae036c0a080010016036c00386890036085429781eb005600c400e856d004213ec06a8247028e0a5c15186a50e0a34bc43d401d800200c4015800b000e036c00d821503d61a2400e816d00ea0354123848f005e02740a98147053e067c199814517ea2a5c0ee8bb4813b1eac03b825d00d90076003800b0002036c00d82150456007203ac00b0002036c00e402b8056001c17d402b8016001c00080db003608540f58689154e00ac20f802f1792079c0ee8c27049e2fea017c4fd036500ae1078bc903ce07746138bfb1bc236b40b68eec8043001c30382150af6153200ec00b000e000400d821503d61a2400e87571dda10c40e6829f02ca283200ec01b013e0004003800b0d1208540f584f70796344c0c282cb0fe6025c0cf8c71070a319200dc0070002002c30380370426077c00d80210256007418b4021800e000400580370426077c00d802106122022010caab18fe0f9c63a801d864a1d5c018812b02b22dda00dc689017a02d4095801b155631fc1f38c75064a37642af841f00ce09340a3401b861207dc4044007800e000400e802b0042006c51e4021819a002a00dc1a500ea006c3ea83df1551006e5368689034a006c005815d04ca008466286070c162974017809d026901d65538425153d00ae03a801d0002001c0588a6d0bee002c0108a7d03b600ac52e40b1803a000400380ff000e0db40ae84c5155a04d41b5807506ea3394058880c81ff29b400d8cc514ba36a40e081131abd01d600e8001000e006c0058a6d0462035c52580ff04a6331452e8da9038201d46af4253833e2a5c344800b03d605741b684c5060a2ab42848a9f05020d9207fc19f152e29f417a8150803b0004003801b00163b043448a5d003a094c53e81e9155607ac0ae80fe84a7007400d8ec104de36b471b825304c9007600d801d1b5a05740e9826f1d8238dc16782538c0e182c09a837104a50016002829c804b00140124271800a09d2034c00500d103be002827080b703bc02d4227844e016a1c4c00508a905ce0b9805a820b0014082418b8316016a07ec00501f9011e023805a82fb00140be805a8283050402d4049800a0122063c005018d0e160028de487030e7402d42238446016a0aac00502a90df61f4805a868f0d1c02d4337866e016a1bdc3a700b503e607c805a813f027c02d4217800a085a11bc23700b50cae002832a80ff001403f4379800a))) (q (q (ReplayFast.packedGroup 6 0x8a024c5890412397c488402383a6086c0fc80090016006c008832d0662090430586070bfa1654126852502aa139404082551b52070a00fc1d30091006e0e9821b03f20044303801b062e0d0c1988dd88037006c008819f03a6086c0fc82410012002c34e401b8006074c10d81f900220cb4198824101ae0024304831b0036007c0058a2b015e1fcc1a08ca2803f074c10d81f90666181c30489c705d206f40118d1b003d006e0e98595003601264e384db1709006e0e9821b0636182400585251456138c0624011800600240e9821b0c16035c068860900360db4135801109ca136c0248127035201fa024c13f009602a200dc00900a2006a00fc05b003d006e001817703a6086c06880d70c163a94004860704a238dc00d80ed09b6012202dc42d054901260e9821b0c16181c0048255064606a200dc1d309c202fa004c0170011005613c801a8013074c10d81f91006074c10d81f91bbe0054004839306a601241ad83150fe604d42168c2e8093023c2168cf4801300540e9821b03f2059c1f28049065a0d0c0e0813503a6086c0fc8ddf0c0e288471b827d00123b2c03782c107e612b435c842d018d012674081d30092074c10d85fd0c0e38dc0e882e509ca370c1d78568802b074c10d81f90bfa005471a826d07ae0f4c1728526802b074c10d81f9026a016c02f808f100610b410d81350bfa181c00f8061037607a400a8a5f1ad221a40a640618006086c2fe837d1de621a4385814c80bf04d402d87f3100610b463f81ed154d016e02d805f18560c0453e405f860e0c3c541405b94fe309c0dd8c3080ab10b420a404f821e2dca023c4eb13ca011c3ad81510ada06d402787cd05b618ec2d08d2b02ce05a40fa80eb01e2200c1718093063208bc03a856702d60af43fd404f89d603f44f2404782a20b9c40182ab0f9a036c02380550fe501063bf89e5009e1f3201ec01d0449005e0a88017125a200c3bf8013094a030c00b8927008604d40d882c5174230bc0e0834505f5005e3bf801702a21d6c0b48df50d7e0d0437f8328802f05443bf81b1050a200c0fc86bb0f9a098419d83410bee0a6c00e803d0696000c0f580c3091e04d40e0854d002e138c056403d8696029200ec52f067a074c1bb401797420c7c73680f900d500560e082eb1d760c2453140098c16181c765815b0271000e0018231003a00f4004854d002e0fba004c009000608c401e8015003a08bc034403d803a000c06182310012074c166803d0082149c29484e10f9610c406440418012000c00e8231059a030c21880c900ca229a01ec0030462002401e80c906d6030c00e820f0e6100f600180c3003a08c41668430803b000c0618231001200740e9803d0a1e0b840208a1b00c60ad2020c143015a018c020403d803a074c001800901a6033c117823112d203dc304860b027600f4064827100ca229c16b403d8012000c00e81d301ee17f406182310142028c05684db0861007615d8008802b0d841b1801500ca032200bc003069a08bc004836b06da0ce40648a1b06c6028416b81e50515003e0d3821e8017182c3038e3702b609bc6ed83888013003c0a880170012002c00180c3003a00f413682b4807b007400180c3007a016c02f81351d76004c5cb403d86f6014c1a78db6803b0b3401e80030186016c00e805f86d20254193875680b729940e0403d80060ce417087310382117c01e817a8093149c447858d1b85005e00182310012002c00180170442026401e8a3300d2117c12c836d06bd005e004849300160b84001819f009207646d681d71b4e07541a4805f00ce09fc00b83f906be0c14177830d07420efc139803d025e036409980de8093124c1708003009205ec02880530afe00f451980690d0a239a024c13508be1cc4006c4fd0a99002600180c300160034007800903a6065c26d82cd0bfa0ad41e5804880130024005800d001e0d3402d810507de117a02dc003141a0d84034826710f900260ea800900b50036005800d001e01846ef87f3072e01e6106880880e305a414a4061801e0034055805b0a9a20ac519405b8016075c024c32d01bd003e1188002801b000c1188003001a00f44048309036a20ac5d7400d83a6002c07b852f001a20246ef820d0fe5003616e87f2801708bc001c00d001e000c12b81170382002c1c3806101063aec0a08731174e0aec2128b268007003c030800b001a044c0018117070e070475d8ba7084a2c9c0538bac8007002c11680e30c1616cc02d835300e2000c02483d50292147c7308161023d01260308083001a0dfc0248c1680e3044c02d84250106042202dc0e30b6608b430586070106003402d804900e2075c0ea873d05f218cc0e384df18c203bc621407180c2117a02dc0610106303c17c845e801f0184007805a80c3003409a400f801e003409a808300c201c417f804880e301ec60a40618016020c75e8c40801f002c25d84b103e5002e006800b03a609140ae80c1026a051a005c00b00e2003409a800f04ae045c0e08809036a2e5c0a88013850a1dfa007c343001e00340e08135101206d45d68b97038e02dc02481d71941003e006813505f2003c1b28d110e61003e1ef82f9001a04d4007811708bd003e00681c11d762eb2006c00f01160184006806506da0324398845f022e36a2006c08700c2003c041809b00f2) (ReplayFast.packedGroup 6 0x283c00f848f01c225a434c8b5f00ca046400a81370635000e00d82fb141e007c001841f155e00bc6018bcf02ea093c0f3851b0a79006e00d8333006e00e4013803f00360ccc01b8039068200cc24480ff1d02003c10d81d3070a015c5be892d07760c6c0888aed02362d6a01bc34100360ccc01b8009064100de003822a804f00cc244804901fd006e1a0801b033e009c061803680530f541d78028806f003c247821b0b62074c2118d1300ae00da013c0271d0200440cf803d00860d5414780b5075e043201ec2c5153631a41f38c60804f067c2448033004e03fc7408057007a00fc024c3671a9500fe019819f001e12243dd8ebf003e107c01881a701fe24b40888489077602d4019800f002e084402c885106d607ba01ec033064200de63180030451009e0198007097602f424e840c8037006c0cf80c3000e0d04689809c803700e4411819f082200dc061803d00362d5407880f301ea187c6348b7918ce1d0c683825b058e009c32c88208037123c01c800f01d625a400d840d01560c94211828d13ae0e0c032835c807b00e409e835501d602ac00d4039801e39aa01bc2c50c3e1d0c68382c7015600da00dce4302f1003e1a086090046006c0078017007a00e4271803f001635b201ec03d0046003c095403f802e1824011801b001e00e4271800b0a5100f6303860b002e07e419c805d007900e60118607068a337c19f8158804b00342c080251016054440487cd036a0a642d086bb03ea004c76688431019009600685811016202400381b5007e0c2401c8049101a396c6a184730e121aa415380ab004a013c3f980c3040a008c651404f88ee11fc0b8875a804b20240da81350382005c3bf87f31bbe0094209822f173d01264048309036a074c69384e1026a070400b877f0a4a1fcc01281b9063e104c6ad40399c6e00e453a880c8073072c0da80390ff2009414b877f0f46027c582403f83a62024118815d0436181c01f8e3700163b2c00b877f04461fcc181875a807f05740e98231043618241498803066e138427189e5007701f43f9400d8092003408b88090b0620340a8803f0b0206d401687cd00761dfc09a81c1004a2d0c081403b8e7615e4164820900763392016c1b512ca1aec0238012801b00fc01680490022160c2808581009e0544406885909ba15d4006832f006a04d418e8ce508ae0272027c845009100fe2808049009e16042c1803f0a99013e1c18048805b012401683830b0214042c18049005a211401fc11707462032016c03f035a01242c1802d02a2203442c81b10efe05fc0cf87cd05b60152016c03f0b06013c01f81ad0a02160402881571d761cec01681d5033e1f6c02a4051836a00fe024805100b6045c40484d50b0620340a8852f0b0213c4384868f007e1dfc39d897280b71404006804880a3012429785830a02160402d811702a22034404814b0efe1cec0ea805080b714042a6880d10b2014202aca950a1229a2028ca510a12296a027c1b5100d012e0e08ebb01cd0126024804b061a013c3f98809036a330c5528661015e1c1c38487cd0eb61b943548239054207e42cf8ddf00aa200a027c1510b061604027404b82a2160c2c0804b009f20346a9857509ba368c0fa8e3b025a06b40df85a102bd012e4048535040601246ef82b70efe011c2ab4049802e160c40685810e7600f60618d46807700d469f403781860d52016cc9119ca249410483750b7a1e8a001c0cd0005008e1098002803f07ac001401b83be000a008c1150005003e01b80028013035c0014007801205740b68007001e16dc2dc801103f600b4315400f800600240b680070096012401d87f3022a122c00d8213098e057429781d302ce067c011800f07b6007c04e831b046a0c42011c00302da1fcc0ae8213022a14bc75d803d0326008a01ec3cf0d4a1a9c38286e509e213d42cd85f9083600f43ae863b034100ee0258049000e006c004816704820cb402787f3000605740b6811503a600ec216882b1dda07443cf403b9bbe208c3b38c19015e048435380930cee003c09182e3007620ac77682188093001c004816d0a5e01446ef824106620cb402782c900921fcc02d87691bc6155a02dc0af00f1013e0048ddf02da14bc02d87f3009e1d3202dc0090036000c6ef816d02ba084c08a852f1d76008c4ca819280a3000c004800702da084c29780451d76016c0284023838204d4011807680b71fcc404857309ea1c143ad847f0e6d0146297874b0fe611fc027c28900f1012e001801b0012084c025814f0441012e00180090426001c0bd801b029e05dc0c08ddf02da14bc75d804b19aa2022025c15d02da074c2b682c105fa1fec47e402381960c7a003c0030012062c08a848f003605740b682130a5e035c00b8423043a23140878d450486042c11d8cb90396146c0cf809d062206d4105868d03e2001c18380b08037000c004815d0426006c0c58017004605ec1bc40238006006c06b83bb009d007e0cf8ebf04f1006e74080030012057435a8213022a059c068820f0036269429e80890325006e00183b70012084c0ae8011077203640b68eed022a091c1d780d10d6a14bc0e982d1043a069c098829f05e6067c17b80ad09a6103418d82a519920c42008c17d0005002600180dd03a6086c30581f9001200441208331065a006c0248595003e)) (q (ReplayFast.packedGroup 5 0x400180530eb50006000800700221fcc057800b0a02000c0068005035600240b18802800b003400280fb0f99002600087f302d210b45c180091641002e005800f0eb5002e000877f03621fcc05782a70d3e3234005400f82a2004c006815119c6000c00a845908ad000e404800f000500560118006801f0b7c057875b000e008c0a8802d04721f32005c00d0c35001e00087f3002a0004005800f000e13ac4018203105500560078007008e01f2007c0010016070409a81510fe61dfc142800f0eb618d4057847f161204a440183430039003e000800b038215ec0d681510efe0a1435d87cd0fe6088c1c0878d100610b40d7400782a2000400a880900e6271c3f9857f001606b40078167000e002431d81d50eb61f3405782c914560214120400f802a20240058259001e200c0fc822f09160d1c15487bb043a097c405833d05fe067c0028c62802b014c404400b8002005c00a830900360a4c0058149046206d400c81a300da10b45e740198002005400b801b0016067c15683090526377c2758019080e1fcc401804100f9006e27583508017000400b8015061208c42758019046e0a4c6ef801f036a2e645db801b0016023c279842d1961007e00b801506120a4c1b6836b0942005c00c81b51771006e5cc81e3171100660a8801709d60b6c00c8573008100660008015002e13ac1a881d306ee00ec4014017802a202400b83430679005e00088090fe6337c1a3856d00fa200a00ac019000a00540fc8045002e005409a837703a608bc510820305f2012a00cc017002a0ddc0e9801b006a006200dc3770b5e074c5dd801b036a233471b8e0702de0134637401b826a2eec0cd8c1e803339442744017802a07e4117857b04d1005600a8151002e20246d1805302721dfc68280051099005e00080151bbe334c0dc880d01221dfa00ac803001f00043f9815100e21d6a001c7f30003123c000800f043a005a000c0030002001c00d84a5033e030c00483550682344c01e400380361294000800706820e1417d80c30012344c1aa82c518ed00061a080c3001e000410d81d30256003c000821b03a6344c24785b1003612940cf802900ae31b41c282fb18f10006247801b094a067c0008003058a390c00a80e115761a6200ac01b094a00040cf8003058a390c1dc800f091e0ebc19580d9003e069c20f834b051e08cc12383bb0062007c01783390496047400c4003891e006c252819f0086060c04e8029075e0622000c01f091e006c25282fb00060abc02183550306069c055802f017602d44c3810d063605141d98c030052044400080210055000e00d82fb094a0b145bf8003163e) (ReplayFast.packedGroup 0 0xc003816d0002202a001c809000e14bc1058743004a186a000c1510016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28092 : (runProg 6 (evenMask 217) (s28092,get4 s28092 0) p28092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h47 h56 h64 h68 h76 h84 h90 h91 h98 h102 h107 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4357 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4358 u27 27) u56 56) u91 91) u120 120)
  have u5 := (R (R (R (R Z4359 u27 27) u56 56) u91 91) u120 120)
  have u69 := (R (R (R (R Z4360 u27 27) u56 56) u91 91) u120 120)
  have u26 := (R (R (R (R (R Z5324 u27 27) u56 56) u90 90) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5478 u27 27) u56 56) u91 91) u107 107) u120 120)
  have u63 := (R (R (R (R (R Z5507 u27 27) u56 56) u91 91) u120 120) u127 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28092 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5488 u27 27) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1051,Z6660,Z1051,Z1051⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7626,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z5850 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R (R Z6836 u47 47) u68 68),Z1182,Z1182⟩,(R u126 Z2377 126),Z3472⟩,⟨⟨Z629,Z6128,Z629,Z629⟩,⟨Z1637,Z7102,Z1637,Z1637⟩,Z2613,Z3776⟩,⟨⟨(R u76 Z795 76),Z6400,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u98 Z1846 98),Z7484,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2825,(R (R Z5220 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5563 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z6719 u68 68),Z1082,Z1082⟩,⟨(R u98 Z2177 98),Z7714,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z427 65),(R Z5980 u68 68),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6865 u68 68),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R (R Z2452 u107 107) u127 127),Z3564⟩,⟨⟨(R Z675 u30 30),Z6208,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1659,Z7169,Z1659,Z1659⟩,Z2658,Z3858⟩,⟨⟨(R u65 Z849 65),Z6450,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u5 5),(R Z7519 u47 47),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z5285⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5669 u56 56) u120 120),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1115,(R Z6774 u68 68),Z1115,Z1115⟩,⟨Z2280,(R (R Z7751 u28 28) u47 47),Z2280,Z2280⟩,Z3351⟩,⟨⟨(R Z491 u90 90),(R (R Z6020 u47 47) u68 68),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1497,(R Z6891 u28 28),Z1497,Z1497⟩,Z2497,Z3620⟩,⟨⟨Z704,(R Z6284 u47 47),Z704,Z704⟩,⟨(R u102 (R u98 Z1749 98) 102),(R Z7256 u28 28),(R u102 (R u98 Z1749 98) 102),(R u102 (R u98 Z1749 98) 102)⟩,(R u20 Z2686 20),Z3881⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6514,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1974 102),Z7548,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u121 Z2964 121),(R (R Z5419 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5772,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z6803 u47 47) u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2328,(R Z7779 u47 47),Z2328,Z2328⟩,Z3413⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z6062 u28 28),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1574 u27 27),(R Z6996 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u121 Z2544 121),Z3708⟩,⟨⟨(R u71 Z749 71),Z6352,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7401 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,Z2761,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u20 Z976 20),Z6576,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2022 71),Z7584,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3114,(R (R Z5441 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z5496 u27 27) u56 56) u91 91) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1058,Z6682,Z1058,Z1058⟩,⟨(R u121 Z2119 121),(R Z7647 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z369 71),(R (R Z5866 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,(R (R Z6842 u28 28) u68 68),Z1210,Z1210⟩,(R u126 Z2386 126),Z3503⟩,⟨⟨Z638,Z6144,Z638,Z638⟩,⟨Z1641,Z7126,Z1641,Z1641⟩,Z2632,Z3783⟩,⟨⟨Z799,(R Z6410 u28 28),Z799,Z799⟩,⟨Z1852,Z7492,Z1852,Z1852⟩,(R u63 Z2842 63),Z5239⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5577,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R Z6727 u68 68),Z1095,Z1095⟩,⟨(R (R (R u43 Z2212 43) u47 47) u59 59),(R Z7724 u47 47),(R (R (R u43 Z2212 43) u47 47) u59 59),(R (R (R u43 Z2212 43) u47 47) u59 59)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z436,(R (R Z5990 u28 28) u68 68),Z436,Z436⟩,⟨(R u76 Z1439 76),(R (R Z6875 u47 47) u68 68),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2475 u47 47) u64 64),Z3570⟩,⟨⟨Z683,Z6236,Z683,Z683⟩,⟨(R u98 (R u65 Z1694 65) 98),Z7208,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2663,Z3863⟩,⟨⟨(R u65 Z856 65),Z6468,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1903 102),(R Z7526 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u121 Z2952 121),(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5687,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1121,(R Z6786 u68 68),Z1121,Z1121⟩,⟨Z2285,(R Z7755 u28 28),Z2285,Z2285⟩,Z3359⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z6030,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u126 Z1535 126),Z6896,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2502,Z3647⟩,⟨⟨(R u7 Z713 7),Z6296,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1754 98),Z7274,(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2706,Z3886⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6526,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z7557,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3046 121),(R (R Z5426 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5780 u56 56) u120 120),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1148 7),(R Z6809 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2339,(R Z7791 u47 47),Z2339,Z2339⟩,Z3427⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z6084,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R (R Z1601 u91 91) u127 127),Z7017,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R u121 Z2551 121),Z3716⟩,⟨⟨Z774,Z6360,Z774,Z774⟩,⟨Z1823,(R Z7413 u28 28),Z1823,Z1823⟩,Z2770,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u20 Z983 20),(R Z6592 u47 47),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7591 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3118,(R (R Z5465 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u69 69),Z6694,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2136,(R Z7691 u28 28),Z2136,Z2136⟩,(R u126 Z3206 126)⟩,⟨⟨(R u1 Z389 1),(R Z5962 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z6846 u28 28) u68 68),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u126 Z2393 126),Z3517⟩,⟨⟨(R Z649 u69 69),Z6168,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1650,(R Z7142 u47 47),Z1650,Z1650⟩,Z2644,Z3806⟩,⟨⟨Z808,Z6424,Z808,Z808⟩,⟨Z1861,Z7499,Z1861,Z1861⟩,(R (R Z2872 u120 120) u127 127),Z5254⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5614 u56 56) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1105,(R (R Z6745 u47 47) u68 68),Z1105,Z1105⟩,⟨(R u43 Z2245 43),Z7728,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3321⟩,⟨⟨(R Z462 u12 12),(R Z6004 u68 68),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1461,(R Z6879 u68 68),Z1461,Z1461⟩,Z2482,Z3596⟩,⟨⟨Z693,Z6248,Z693,Z693⟩,⟨(R u65 Z1701 65),Z7222,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2668,Z3873⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6486,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u102 Z1954 102),(R Z7530 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u121 Z2956 121),(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z5699 u56 56) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1126,(R Z6793 u68 68),Z1126,Z1126⟩,⟨(R Z2289 u107 107),(R Z7762 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3376⟩,⟨⟨(R u76 Z578 76),Z6044,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1546 126),Z6900,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2506,Z3663⟩,⟨⟨(R u71 Z733 71),(R Z6312 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1762 98),(R Z7357 u28 28),(R u98 Z1762 98),(R u98 Z1762 98)⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4953 u27 27) u91 91)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z6534 u28 28),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2007 71),Z7562,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z5431 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5828,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R Z6816 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2346,Z7823,Z2346,Z2346⟩,Z3445⟩,⟨⟨Z609,Z6104,Z609,Z609⟩,⟨(R (R Z1605 u91 91) u127 127),Z7032,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R (R Z2584 u34 34) u58 58),Z3735⟩,⟨⟨Z782,Z6376,Z782,Z782⟩,⟨Z1827,(R Z7448 u28 28),Z1827,Z1827⟩,(R u62 Z2781 62),(R (R Z5209 u27 27) u91 91)⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z6632,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u102 Z2067 102),(R Z7595 u28 28),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3123,(R (R Z5469 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5544,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1075 u69 69),Z6710,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z2160 u34 34) u58 58),(R Z7695 u28 28),(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,(R u126 Z3210 126)⟩,⟨⟨(R u65 Z418 65),(R Z5972 u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6852 u68 68),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R (R Z2448 u107 107) u127 127),Z3524⟩,⟨⟨Z653,Z6184,Z653,Z653⟩,⟨Z1655,Z7163,Z1655,Z1655⟩,Z2648,Z3830⟩,⟨⟨(R u65 Z840 65),Z6432,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z7513,Z1888,Z1888⟩,(R Z2877 u127 127),Z5270⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5644 u56 56) u120 120),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1109,(R Z6753 u68 68),Z1109,Z1109⟩,⟨Z2253,(R (R Z7738 u28 28) u47 47),Z2253,Z2253⟩,Z3328⟩,⟨⟨(R u76 Z477 76),(R Z6012 u68 68),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1481,Z6887,Z1481,Z1481⟩,Z2488,Z3615⟩,⟨⟨Z700,Z6260,Z700,Z700⟩,⟨(R u98 Z1741 98),(R Z7248 u28 28),(R u98 Z1741 98),(R u98 Z1741 98)⟩,(R u20 Z2676 20),Z3877⟩,⟨⟨(R u26 Z882 26),Z6506,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u102 (R u98 Z1962 98) 102),(R Z7536 u47 47),(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,(R u121 Z2960 121),(R (R Z5307 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5765 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z6797 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2316 u47 47) u61 61),(R (R Z7766 u28 28) u47 47),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,Z3386⟩,⟨⟨(R u76 Z585 76),Z6054,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1556,(R Z6961 u28 28),Z1556,Z1556⟩,(R u57 Z2518 57),Z3690⟩,⟨⟨(R u71 Z742 71),Z6332,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1792,Z7379,Z1792,Z1792⟩,Z2731,(R (R Z4962 u27 27) u91 91)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z6554 u28 28),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u71 Z2016 71),(R Z7578 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3103,(R (R Z5437 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5835 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z6830 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2358 62),Z7828,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3458⟩,⟨⟨(R Z621 u5 5),Z6118,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7092 u47 47),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u98 Z2596 98),Z3759⟩,⟨⟨Z787,Z6386,Z787,Z787⟩,⟨Z1837,(R Z7458 u47 47),Z1837,Z1837⟩,(R u126 Z2807 126),(R (R Z5216 u27 27) u91 91)⟩,⟨⟨(R Z1044 u5 5),Z6646,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R Z2081 u120 120),Z7613,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u62 Z3191 62),(R (R Z5483 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1053,(R Z6664 u47 47),Z1053,Z1053⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z7627 u47 47),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z5854 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 Z1187 20),(R Z6837 u68 68),(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u126 Z2380 126),Z3475⟩,⟨⟨Z631,(R Z6130 u28 28),Z631,Z631⟩,⟨Z1638,(R Z7104 u47 47),Z1638,Z1638⟩,Z2619,Z3778⟩,⟨⟨(R u76 Z796 76),Z6404,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u98 Z1847 98),Z7485,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u63 Z2836 63),Z5227⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5569 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R Z6720 u68 68),Z1088,Z1088⟩,⟨Z2185,(R Z7715 u47 47),Z2185,Z2185⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z428 65),(R Z5984 u68 68),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z6866 u47 47) u68 68),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R (R Z2453 u107 107) u127 127),Z3566⟩,⟨⟨(R Z678 u30 30),Z6212,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1672 1),Z7202,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2660,Z3859⟩,⟨⟨(R u65 Z851 65),Z6452,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1899 102),Z7520,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u121 Z2949 121),Z5286⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5670,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1116,(R Z6775 u68 68),Z1116,Z1116⟩,⟨(R u76 Z2281 76),(R Z7752 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3352⟩,⟨⟨Z493,(R Z6022 u68 68),Z493,Z493⟩,⟨Z1498,Z6892,Z1498,Z1498⟩,Z2498,Z3642⟩,⟨⟨Z705,Z6286,Z705,Z705⟩,⟨(R u102 (R u98 Z1750 98) 102),(R Z7262 u47 47),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,Z2694,Z3882⟩,⟨⟨(R Z913 u84 84),Z6516,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,(R Z7549 u47 47),Z1977,Z1977⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5423 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5774,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R Z6804 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2332,Z7780,Z2332,Z2332⟩,Z3415⟩,⟨⟨(R u76 Z595 76),Z6068,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1581,(R Z6997 u28 28),Z1581,Z1581⟩,(R u121 Z2547 121),Z3710⟩,⟨⟨(R u71 Z751 71),Z6354,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1816 u67 67) u107 107),Z7404,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,Z2766,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),Z6580,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2023 71),Z7586,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3115,(R (R Z5444 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1060,Z6684,Z1060,Z1060⟩,⟨(R u121 Z2126 121),(R Z7648 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z5869 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,(R (R Z6843 u28 28) u68 68),Z1222,Z1222⟩,(R u126 (R u102 Z2388 102) 126),Z3505⟩,⟨⟨Z641,Z6148,Z641,Z641⟩,⟨Z1643,(R Z7132 u28 28),Z1643,Z1643⟩,Z2640,Z3801⟩,⟨⟨Z800,(R Z6412 u28 28),Z800,Z800⟩,⟨(R u98 Z1855 98),Z7494,(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R Z2848 u56 56),Z5241⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5578 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R Z6735 u68 68),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2242,Z7725,Z2242,Z2242⟩,Z3318⟩,⟨⟨Z440,(R (R Z5992 u28 28) u68 68),Z440,Z440⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6876 u68 68),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R (R Z2477 u47 47) u64 64),Z3589⟩,⟨⟨Z684,Z6238,Z684,Z684⟩,⟨(R u98 (R u65 Z1695 65) 98),Z7213,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2664,Z3864⟩,⟨⟨Z859,Z6472,Z859,Z859⟩,⟨(R u102 Z1905 102),(R Z7527 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u121 Z2953 121),Z5292⟩⟩,⟨⟨⟨Z290,(R (R Z5690 u56 56) u120 120),Z290,Z290⟩,⟨Z1123,(R Z6788 u68 68),Z1123,Z1123⟩,⟨(R u76 Z2286 76),(R Z7759 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3372⟩,⟨⟨(R u76 Z573 76),Z6032,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1536 126),Z6897,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2503,Z3651⟩,⟨⟨(R u7 Z716 7),Z6300,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 (R u98 Z1755 98) 102),Z7283,(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4922 u27 27) u91 91)⟩,⟨⟨Z917,Z6528,Z917,Z917⟩,⟨(R u7 Z1990 7),Z7559,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z5427 u27 27) u91 91)⟩⟩,⟨⟨⟨Z334,(R (R Z5783 u56 56) u120 120),Z334,Z334⟩,⟨(R u7 Z1149 7),(R Z6811 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2342,Z7792,Z2342,Z2342⟩,Z3428⟩,⟨⟨Z599,Z6086,Z599,Z599⟩,⟨(R (R Z1602 u91 91) u127 127),Z7018,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,Z2560,Z3718⟩,⟨⟨(R Z779 u12 12),(R Z6362 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1824,Z7418,Z1824,Z1824⟩,Z2771,(R (R Z5051 u56 56) u120 120)⟩,⟨⟨(R u20 Z986 20),Z6594,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2055 u56 56),(R Z7592 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3119,(R (R Z5466 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5513,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u69 69),(R Z6702 u47 47),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2149,(R Z7692 u28 28),Z2149,Z2149⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z392 1),(R Z5964 u68 68),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z6847 u28 28) u68 68),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u126 (R u102 Z2394 102) 126),Z3519⟩,⟨⟨(R Z650 u69 69),Z6172,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1652,Z7153,Z1652,Z1652⟩,Z2645,Z3823⟩,⟨⟨Z811,Z6426,Z811,Z811⟩,⟨(R Z1869 u68 68),(R Z7502 u28 28),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R (R Z2873 u120 120) u127 127),(R (R Z5255 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5629 u56 56) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1106,(R Z6746 u68 68),Z1106,Z1106⟩,⟨(R u43 Z2247 43),(R Z7734 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3324⟩,⟨⟨(R u76 Z467 76),(R Z6006 u68 68),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6884,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2485,Z3609⟩,⟨⟨Z695,Z6252,Z695,Z695⟩,⟨(R u65 Z1703 65),(R Z7238 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2669,Z3874⟩,⟨⟨(R u20 Z877 20),Z6488,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u102 (R u98 Z1957 98) 102),Z7532,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,(R u121 Z2957 121),Z5301⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5702 u56 56) u120 120),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1127,(R Z6794 u68 68),Z1127,Z1127⟩,⟨Z2295,(R (R Z7763 u28 28) u47 47),Z2295,Z2295⟩,Z3382⟩,⟨⟨(R u76 Z579 76),Z6046,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1547 u90 90),(R Z6949 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2507,Z3665⟩,⟨⟨(R u71 Z736 71),Z6316,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,(R Z7360 u28 28),Z1765,Z1765⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4956 u27 27) u91 91)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6544 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2010 71),Z7566,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z5433 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5829 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R Z6818 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2348,(R Z7824 u47 47),Z2348,Z2348⟩,Z3446⟩,⟨⟨Z615,Z6108,Z615,Z615⟩,⟨Z1606,(R Z7050 u47 47),Z1606,Z1606⟩,(R (R Z2585 u34 34) u58 58),Z3737⟩,⟨⟨(R Z783 u12 12),Z6380,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1828,(R Z7449 u28 28),Z1828,Z1828⟩,(R u62 Z2790 62),(R (R Z5212 u27 27) u91 91)⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6634,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u102 Z2069 102),(R Z7596 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u126 (R u121 Z3155 121) 126),(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5548 u56 56) u120 120),Z35,Z35⟩,⟨Z1076,Z6712,Z1076,Z1076⟩,⟨(R (R Z2161 u34 34) u58 58),(R Z7696 u28 28),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z5974 u68 68),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z6853 u47 47) u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2449 u107 107),Z3531⟩,⟨⟨Z654,Z6188,Z654,Z654⟩,⟨Z1656,(R Z7164 u47 47),Z1656,Z1656⟩,Z2649,Z3833⟩,⟨⟨(R u65 Z843 65),(R Z6440 u47 47),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1893 u5 5) u38 38),Z7515,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R u57 Z2945 57),Z5273⟩⟩,⟨⟨⟨Z247,(R (R Z5647 u56 56) u120 120),Z247,Z247⟩,⟨Z1110,(R (R Z6754 u28 28) u68 68),Z1110,Z1110⟩,⟨Z2254,(R Z7739 u28 28),Z2254,Z2254⟩,Z3333⟩,⟨⟨(R u76 Z479 76),(R Z6014 u68 68),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1487,Z6888,Z1487,Z1487⟩,Z2489,Z3616⟩,⟨⟨Z701,Z6268,Z701,Z701⟩,⟨(R u102 (R u98 Z1743 98) 102),(R Z7252 u28 28),(R u102 (R u98 Z1743 98) 102),(R u102 (R u98 Z1743 98) 102)⟩,Z2680,Z3878⟩,⟨⟨Z897,Z6508,Z897,Z897⟩,⟨(R u102 (R u98 Z1963 98) 102),Z7537,(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,(R u121 Z2961 121),Z5308⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5766,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1135 7),(R Z6799 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z7768 u28 28),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,Z3388⟩,⟨⟨(R u76 Z588 76),Z6056,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u63 Z1557 63),Z6966,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u121 Z2535 121),Z3691⟩,⟨⟨(R u71 Z745 71),(R Z6340 u47 47),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,Z7381,Z1797,Z1797⟩,Z2735,(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u20 Z971 20),(R (R Z6558 u28 28) u47 47),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2018 71),Z7579,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3104,(R (R Z5438 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5840 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z6832 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2360 62),(R Z7834 u47 47),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3469⟩,⟨⟨(R Z623 u5 5),Z6120,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7093,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u98 Z2598 98),Z3762⟩,⟨⟨Z788,(R Z6390 u47 47),Z788,Z788⟩,⟨Z1838,Z7470,Z1838,Z1838⟩,(R u126 (R u102 Z2815 102) 126),(R (R Z5217 u27 27) u91 91)⟩,⟨⟨(R Z1046 u5 5),Z6648,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2083,Z7623,Z2083,Z2083⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5484 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5494 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1054,Z6672,Z1054,Z1054⟩,⟨(R u121 Z2115 121),Z7628,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z5857 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u20 Z1193 20),(R (R Z6839 u28 28) u68 68),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u126 (R u102 Z2382 102) 126),Z3500⟩,⟨⟨Z632,(R Z6132 u28 28),Z632,Z632⟩,⟨Z1639,Z7105,Z1639,Z1639⟩,Z2620,Z3780⟩,⟨⟨(R u76 Z797 76),Z6406,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1849,Z7490,Z1849,Z1849⟩,Z2837,Z5231⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5574 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1089,(R Z6724 u68 68),Z1089,Z1089⟩,⟨(R u43 Z2198 43),Z7718,(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z430 65),(R Z5986 u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6867 u68 68),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2454,Z3568⟩,⟨⟨Z679,(R Z6224 u47 47),Z679,Z679⟩,⟨(R u98 (R u65 Z1689 65) 98),Z7204,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2661,Z3860⟩,⟨⟨(R u65 Z853 65),(R Z6456 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1900 102),(R Z7522 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u121 Z2950 121),Z5287⟩⟩,⟨⟨⟨Z287,Z5683,Z287,Z287⟩,⟨Z1118,(R Z6779 u68 68),Z1118,Z1118⟩,⟨Z2282,(R Z7753 u28 28),Z2282,Z2282⟩,Z3353⟩,⟨⟨(R u43 Z506 43),(R Z6024 u68 68),(R u43 Z506 43),(R u43 Z506 43)⟩,⟨Z1499,Z6894,Z1499,Z1499⟩,Z2500,Z3644⟩,⟨⟨(R u7 Z707 7),Z6292,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1752 98),Z7263,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2695,Z3883⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6518,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z7550,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5424 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5776 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z6807 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2334,Z7787,Z2334,Z2334⟩,Z3422⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z6076,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1582,(R Z6999 u28 28),Z1582,Z1582⟩,(R u121 Z2548 121),Z3713⟩,⟨⟨Z754,Z6356,Z754,Z754⟩,⟨(R (R Z1817 u67 67) u107 107),Z7407,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2767,(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u20 Z980 20),Z6584,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2030,(R Z7588 u28 28),Z2030,Z2030⟩,Z3116,(R (R Z5447 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5503 u27 27) u56 56) u91 91) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1064,Z6688,Z1064,Z1064⟩,⟨(R u121 Z2128 121),(R Z7688 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z386 u68 68),(R Z5956 u68 68),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1229 u84 84),(R (R Z6844 u28 28) u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u126 Z2390 126),Z3509⟩,⟨⟨(R Z646 u69 69),Z6152,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1646,(R (R Z7134 u28 28) u47 47),Z1646,Z1646⟩,Z2642,Z3803⟩,⟨⟨(R u76 Z802 76),Z6416,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u98 Z1856 98),Z7496,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2863,Z5248⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5581 u56 56) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1103,(R Z6737 u68 68),Z1103,Z1103⟩,⟨(R u43 Z2243 43),Z7726,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3319⟩,⟨⟨(R u26 Z450 26),(R Z5996 u68 68),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1447,(R Z6877 u68 68),Z1447,Z1447⟩,(R Z2480 u64 64),Z3591⟩,⟨⟨Z689,Z6240,Z689,Z689⟩,⟨(R u65 Z1698 65),Z7216,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2665,Z3866⟩,⟨⟨Z864,Z6476,Z864,Z864⟩,⟨(R Z1923 u69 69),(R (R Z7528 u28 28) u47 47),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u121 Z2954 121),(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z5691,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1124,(R Z6789 u68 68),Z1124,Z1124⟩,⟨(R u76 Z2287 76),(R (R Z7760 u28 28) u47 47),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3373⟩,⟨⟨(R u76 Z575 76),Z6036,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1541 126),(R Z6898 u47 47),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2504,Z3653⟩,⟨⟨(R u7 Z719 7),Z6304,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 (R u98 Z1756 98) 102),(R Z7322 u28 28),(R u102 (R u98 Z1756 98) 102),(R u102 (R u98 Z1756 98) 102)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z6530,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u7 Z1993 7),Z7560,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3071,(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5786 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z6813 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2344,(R Z7794 u47 47),Z2344,Z2344⟩,Z3441⟩,⟨⟨Z605,(R Z6092 u47 47),Z605,Z605⟩,⟨(R Z1603 u127 127),Z7020,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R Z2581 u34 34) u58 58),Z3722⟩,⟨⟨(R Z780 u12 12),Z6368,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1825,Z7439,Z1825,Z1825⟩,Z2772,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u20 Z989 20),Z6596,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u102 Z2057 102),(R Z7593 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3120,(R (R Z5467 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1073 u69 69),(R Z6704 u47 47),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z2157 u34 34) u58 58),(R Z7693 u28 28),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u1 Z398 1),(R Z5968 u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6849 u68 68),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2429,Z3521⟩,⟨⟨(R Z651 u69 69),Z6176,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1653,Z7154,Z1653,Z1653⟩,Z2646,Z3824⟩,⟨⟨(R u1 Z817 1),Z6428,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z7505,Z1871,Z1871⟩,(R (R Z2875 u120 120) u127 127),Z5256⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z5635 u56 56) u120 120),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1107,(R Z6750 u68 68),Z1107,Z1107⟩,⟨(R u43 Z2248 43),(R Z7736 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3325⟩,⟨⟨(R u76 Z470 76),(R Z6008 u68 68),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6885,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2486,Z3610⟩,⟨⟨Z696,(R Z6254 u28 28),Z696,Z696⟩,⟨(R u65 Z1704 65),Z7243,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u20 Z2670 20),Z3875⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6492,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u102 Z1960 102),Z7534,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u121 Z2958 121),Z5303⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5705 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,(R Z6795 u68 68),Z1128,Z1128⟩,⟨Z2304,(R Z7764 u28 28),Z2304,Z2304⟩,Z3384⟩,⟨⟨(R u76 Z582 76),Z6048,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1553,Z6952,Z1553,Z1553⟩,(R u57 Z2509 57),Z3668⟩,⟨⟨(R u71 Z739 71),Z6324,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u43 Z1773 43),(R Z7367 u47 47),(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2719,(R (R Z4959 u27 27) u91 91)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z6548 u28 28),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2012 71),(R Z7568 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5435 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5832 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R (R Z6819 u28 28) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2351 62),Z7825,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3454⟩,⟨⟨Z618,Z6112,Z618,Z618⟩,⟨Z1614,Z7088,Z1614,Z1614⟩,(R (R Z2586 u34 34) u58 58),Z3739⟩,⟨⟨(R Z784 u12 12),Z6382,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1835,(R Z7451 u28 28),Z1835,Z1835⟩,(R u126 Z2803 126),(R (R Z5214 u27 27) u91 91)⟩,⟨⟨Z1023,Z6636,Z1023,Z1023⟩,⟨(R u102 Z2071 102),Z7600,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5471 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5561,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z6713 u68 68),Z1077,Z1077⟩,⟨(R u98 Z2164 98),(R Z7702 u47 47),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z5976 u68 68),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z6854 u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2450 u107 107) u127 127),Z3550⟩,⟨⟨Z657,Z6192,Z657,Z657⟩,⟨Z1657,Z7165,Z1657,Z1657⟩,Z2651,Z3835⟩,⟨⟨(R u65 Z845 65),Z6442,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1894 u5 5) u38 38),Z7517,(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,(R u57 Z2946 57),(R (R Z5274 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5650 u56 56) u120 120),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1113,(R Z6759 u68 68),Z1113,Z1113⟩,⟨Z2256,(R Z7749 u28 28),Z2256,Z2256⟩,Z3337⟩,⟨⟨(R u76 Z481 76),(R Z6016 u68 68),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1495,Z6889,Z1495,Z1495⟩,Z2491,Z3618⟩,⟨⟨Z702,Z6272,Z702,Z702⟩,⟨(R u102 (R u98 Z1744 98) 102),(R (R Z7254 u28 28) u47 47),(R u102 (R u98 Z1744 98) 102),(R u102 (R u98 Z1744 98) 102)⟩,(R u20 Z2681 20),Z3879⟩,⟨⟨Z909,Z6510,Z909,Z909⟩,⟨(R u102 Z1966 102),Z7546,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u121 Z2962 121),(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5768,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z6801 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2319 u47 47) u61 61),Z7777,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,Z3390⟩,⟨⟨(R u76 Z591 76),Z6058,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u63 Z1568 63),(R Z6972 u28 28),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u121 Z2538 121),Z3696⟩,⟨⟨(R u71 Z746 71),Z6348,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7388,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R Z2741 u61 61),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u20 Z973 20),(R (R Z6560 u28 28) u47 47),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2019 71),Z7581,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3105,(R (R Z5439 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5841,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z6834 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2364 62),(R Z7843 u47 47),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3470⟩,⟨⟨(R Z625 u5 5),Z6124,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1633,Z7096,Z1633,Z1633⟩,(R u98 Z2602 98),Z3763⟩,⟨⟨(R u76 Z790 76),(R Z6392 u47 47),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1841 u34 34),Z7472,(R Z1841 u34 34),(R Z1841 u34 34)⟩,(R u126 Z2816 126),(R (R Z5218 u27 27) u91 91)⟩,⟨⟨(R Z1047 u5 5),Z6652,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7624 u47 47),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u126 Z3195 126),(R (R (R (R Z5485 u27 27) u56 56) u91 91) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5495 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1056,(R Z6680 u47 47),Z1056,Z1056⟩,⟨(R u121 Z2117 121),(R Z7633 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z5860 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1206 u56 56),(R (R Z6841 u28 28) u68 68),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u126 Z2384 126),Z3501⟩,⟨⟨Z635,Z6136,Z635,Z635⟩,⟨Z1640,Z7123,Z1640,Z1640⟩,Z2623,Z3782⟩,⟨⟨Z798,Z6408,Z798,Z798⟩,⟨Z1850,(R Z7491 u28 28),Z1850,Z1850⟩,(R u63 Z2839 63),(R (R Z5232 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1092,(R Z6726 u68 68),Z1092,Z1092⟩,⟨(R (R (R u43 Z2210 43) u47 47) u59 59),Z7723,(R (R (R u43 Z2210 43) u47 47) u59 59),(R (R (R u43 Z2210 43) u47 47) u59 59)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z431 65),(R Z5988 u68 68),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6874 u68 68),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2472,Z3569⟩,⟨⟨Z680,Z6232,Z680,Z680⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z7205 u28 28),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2662,Z3861⟩,⟨⟨(R u65 Z854 65),Z6460,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1902 102),(R Z7524 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u121 Z2951 121),Z5288⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z5684 u56 56) u120 120),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1119,(R (R Z6783 u28 28) u68 68),Z1119,Z1119⟩,⟨(R u76 Z2284 76),(R Z7754 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3355⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z6028 u68 68),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R u126 Z1530 126),Z6895,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2501,Z3645⟩,⟨⟨(R u7 Z710 7),Z6294,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1753 98),Z7273,(R u98 Z1753 98),(R u98 Z1753 98)⟩,Z2700,Z3885⟩,⟨⟨(R Z915 u90 90),(R Z6524 u47 47),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1984 7),Z7551,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5425 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5777,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R Z6808 u28 28) u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2336,(R Z7788 u47 47),Z2336,Z2336⟩,Z3425⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z6080,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R Z1600 u91 91),(R Z7006 u47 47),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u121 Z2550 121),Z3715⟩,⟨⟨Z758,Z6358,Z758,Z758⟩,⟨Z1818,Z7409,Z1818,Z1818⟩,Z2769,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u20 Z982 20),Z6588,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2052 u38 38),(R Z7590 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3117,(R (R (R (R Z5451 u27 27) u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5504 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1067,(R Z6692 u47 47),Z1067,Z1067⟩,⟨(R Z2131 u107 107),(R Z7690 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3205 126)⟩,⟨⟨Z387,(R Z5960 u68 68),Z387,Z387⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z6845 u28 28) u47 47) u68 68),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u126 (R u102 Z2391 102) 126),Z3515⟩,⟨⟨(R Z647 u69 69),(R Z6160 u47 47),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1649,(R Z7135 u28 28),Z1649,Z1649⟩,Z2643,Z3805⟩,⟨⟨(R u76 Z803 76),Z6422,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u98 Z1858 98),Z7497,(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2864,Z5251⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5584 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R Z6743 u68 68),Z1104,Z1104⟩,⟨(R u43 Z2244 43),(R Z7727 u47 47),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3320⟩,⟨⟨(R u26 Z459 26),(R Z6002 u68 68),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1459,(R (R Z6878 u47 47) u68 68),Z1459,Z1459⟩,Z2481,Z3593⟩,⟨⟨Z692,Z6244,Z692,Z692⟩,⟨(R u65 Z1700 65),(R Z7217 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2666,Z3868⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z6484 u47 47),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u102 (R u98 Z1951 98) 102),(R Z7529 u28 28),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,(R u121 Z2955 121),Z5296⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5695 u56 56) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1125,(R Z6791 u68 68),Z1125,Z1125⟩,⟨(R u76 Z2288 76),(R Z7761 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3375⟩,⟨⟨(R u76 Z576 76),Z6040,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1542 126),Z6899,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2505,Z3661⟩,⟨⟨(R u7 Z722 7),Z6308,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 (R u98 Z1757 98) 102),Z7327,(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,(R Z2716 u84 84),(R (R Z4952 u27 27) u91 91)⟩,⟨⟨Z956,Z6532,Z956,Z956⟩,⟨(R u7 Z1996 7),(R Z7561 u47 47),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z5429 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5824,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R Z6814 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2345,Z7796,Z2345,Z2345⟩,Z3443⟩,⟨⟨Z606,Z6100,Z606,Z606⟩,⟨(R (R Z1604 u91 91) u127 127),Z7027,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R Z2582 u58 58),Z3733⟩,⟨⟨(R Z781 u12 12),Z6374,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1826,(R Z7446 u28 28),Z1826,Z1826⟩,(R u62 Z2777 62),(R (R Z5208 u27 27) u91 91)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z6600,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u102 Z2058 102),(R (R Z7594 u28 28) u47 47),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3121,(R (R Z5468 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5518 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1074 u69 69),(R Z6708 u47 47),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2159 u58 58),(R (R Z7694 u28 28) u47 47),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z415 65),(R Z5970 u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z6851 u68 68),Z1235,Z1235⟩,Z2431,Z3522⟩,⟨⟨Z652,Z6180,Z652,Z652⟩,⟨Z1654,(R Z7155 u47 47),Z1654,Z1654⟩,Z2647,Z3825⟩,⟨⟨(R u1 Z823 1),Z6430,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,(R Z7512 u28 28),Z1885,Z1885⟩,(R (R Z2876 u120 120) u127 127),Z5269⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5640 u56 56) u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1108,(R Z6751 u68 68),Z1108,Z1108⟩,⟨(R u43 Z2250 43),(R Z7737 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3326⟩,⟨⟨Z473,(R Z6010 u68 68),Z473,Z473⟩,⟨(R (R Z1472 u30 30) u61 61),Z6886,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2487,Z3613⟩,⟨⟨Z699,(R Z6256 u28 28),Z699,Z699⟩,⟨(R u102 (R u98 Z1739 98) 102),(R Z7245 u47 47),(R u102 (R u98 Z1739 98) 102),(R u102 (R u98 Z1739 98) 102)⟩,(R u20 Z2675 20),Z3876⟩,⟨⟨(R u26 Z881 26),Z6500,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u102 (R u98 Z1961 98) 102),Z7535,(R u102 (R u98 Z1961 98) 102),(R u102 (R u98 Z1961 98) 102)⟩,(R u121 Z2959 121),(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5762,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R (R Z6796 u28 28) u68 68),Z1129,Z1129⟩,⟨Z2313,(R Z7765 u28 28),Z2313,Z2313⟩,Z3385⟩,⟨⟨(R u76 Z584 76),Z6052,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1555,Z6957,Z1555,Z1555⟩,(R u57 Z2512 57),Z3689⟩,⟨⟨(R u71 Z740 71),Z6328,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1788 u3 3),Z7378,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2722,(R (R Z4960 u27 27) u91 91)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z6552 u28 28),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2013 71),Z7573,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3102,(R (R Z5436 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5833,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R (R Z6829 u28 28) u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2354 62),(R Z7827 u47 47),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3456⟩,⟨⟨(R Z620 u5 5),Z6114,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7090,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u98 Z2589 98),Z3756⟩,⟨⟨(R u76 Z785 76),Z6384,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1836,Z7456,Z1836,Z1836⟩,(R u126 (R u102 Z2806 102) 126),(R (R Z5215 u27 27) u91 91)⟩,⟨⟨Z1032,(R Z6644 u47 47),Z1032,Z1032⟩,⟨Z2074,Z7603,Z2074,Z2074⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5482 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5562,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z6717 u68 68),Z1079,Z1079⟩,⟨(R u98 Z2171 98),Z7703,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z5978 u68 68),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6864 u68 68),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R Z2451 u127 127),Z3563⟩,⟨⟨Z663,Z6200,Z663,Z663⟩,⟨Z1658,(R Z7167 u47 47),Z1658,Z1658⟩,Z2656,Z3854⟩,⟨⟨(R u65 Z847 65),Z6448,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1895 u5 5) u38 38),Z7518,(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,(R u57 Z2947 57),Z5275⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z5665,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1114,(R Z6772 u68 68),Z1114,Z1114⟩,⟨Z2259,(R Z7750 u28 28),Z2259,Z2259⟩,Z3341⟩,⟨⟨Z484,(R (R Z6018 u47 47) u68 68),Z484,Z484⟩,⟨Z1496,Z6890,Z1496,Z1496⟩,Z2495,Z3619⟩,⟨⟨Z703,Z6276,Z703,Z703⟩,⟨(R u98 Z1746 98),(R Z7255 u28 28),(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R u20 Z2682 20),Z3880⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6512,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 (R u98 Z1969 98) 102),Z7547,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,(R u121 Z2963 121),(R (R Z5418 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5771 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z6802 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2325,Z7778,Z2325,Z2325⟩,Z3412⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z6060,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u63 Z1569 63),(R Z6982 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u121 Z2542 121),Z3707⟩,⟨⟨(R u71 Z748 71),Z6350,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u67 67),(R Z7392 u47 47),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R Z2744 u61 61),Z4987⟩,⟨⟨(R u20 Z974 20),(R Z6562 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2021 71),Z7583,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3106,(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5844 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z6835 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2367 62),Z7844,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3471⟩,⟨⟨Z628,Z6126,Z628,Z628⟩,⟨Z1634,(R Z7097 u28 28),Z1634,Z1634⟩,Z2608,Z3764⟩,⟨⟨(R u76 Z791 76),Z6394,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u98 Z1845 98),(R Z7483 u47 47),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u126 (R u102 Z2818 102) 126),(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R Z1049 u5 5),Z6656,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u57 Z2089 57),Z7625,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3197 126),(R (R Z5486 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28092 ok28092)
