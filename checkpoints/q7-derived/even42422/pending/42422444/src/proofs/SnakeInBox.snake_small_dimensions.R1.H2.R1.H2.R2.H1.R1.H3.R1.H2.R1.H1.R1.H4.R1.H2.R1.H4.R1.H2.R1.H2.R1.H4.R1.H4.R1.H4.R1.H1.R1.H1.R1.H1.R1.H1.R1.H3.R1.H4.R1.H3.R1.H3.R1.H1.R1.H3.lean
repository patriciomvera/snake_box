import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s25473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008908580441292858) (lf 57349) (lf 57349)) (node (lf 103915460059277) (lf 8633977048683239768122) (lf 103915460059277) (lf 103915460059277)) (node (lf 5839151171) (lf 8560054952304818077732) (lf 5839151171) (lf 5839151171)) (lf 1007675)) (node (node (lf 81605370723245044590002182) (lf 116560447045686) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 8412697198885266473044) (lf 1499191) (lf 1499191)) (lf 104576584825608357357961242) (lf 3408169)) (node (node (lf 14564139157) (lf 900814488306286632) (lf 14564139157) (lf 14564139157)) (node (lf 175926223028256) (lf 1103472078725873686) (lf 175926223028256) (lf 175926223028256)) (lf 15772442787) (lf 3539285)) (node (node (lf 6778298403) (lf 9150485875051465343020) (lf 6778298403) (lf 6778298403)) (node (lf 57730333745221) (lf 5682263784414951669772) (lf 57730333745221) (lf 57730333745221)) (lf 7315693613) (lf 11543863340))) (node (node (node (lf 1597579) (lf 1008922874092453972) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 1053944574500454458) (lf 4228243499) (lf 4228243499)) (node (lf 51132995510293) (lf 7453376408669798318116) (lf 51132995510293) (lf 51132995510293)) (lf 15973728446)) (node (node (lf 3288604689) (lf 128655343566906) (lf 3288604689) (lf 3288604689)) (node (lf 12953526455) (lf 1026943867054456918) (lf 12953526455) (lf 12953526455)) (lf 6510321749) (lf 3424565)) (node (node (lf 2214846487) (lf 954868679756480552) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1103500666699710496) (lf 5033746499) (lf 5033746499)) (lf 125909316706469) (lf 3514795)) (node (node (lf 56628540153895) (lf 8634085127377715462188) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 6051225687487578062860) (lf 58829979639883) (lf 58829979639883)) (lf 1900720) (lf 15301640199))) (node (node (node (lf 10000375941) (lf 1053965465221333003) (lf 10000375941) (lf 10000375941)) (node (lf 26941189365801) (lf 8412697187890150195264) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151174) (lf 1044936279760633894) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260685)) (node (node (lf 14161191059) (lf 13422608456) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 9150639022727563657306) (lf 102816351084699) (lf 102816351084699)) (lf 14967070927) (lf 3375425)) (node (node (lf 12819095703) (lf 136347495612456) (lf 12819095703) (lf 12819095703)) (node (lf 11953940559313576148996) (lf 1103500667102363686) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1908841) (lf 3539307)) (node (node (lf 1333122667527872548) (lf 8265042165009354391606) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 120959836651660) (lf 7969903243938975268876) (lf 120959836651660) (lf 120959836651660)) (lf 2023651) (lf 5771689995))) (node (node (node (lf 352267) (lf 16643981352) (lf 352267) (lf 352267)) (node (lf 450611) (lf 1053952271081717832) (lf 450611) (lf 450611)) (node (lf 136904298930389) (lf 122058139484240) (lf 136904298930389) (lf 136904298930389)) (lf 3277079)) (node (node (lf 10256777044239291965446) (lf 123159932829786) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691372719) (lf 134699570298892) (lf 106115691372719) (lf 106115691372719)) (lf 1013431976714764448) (lf 3490121)) (node (node (lf 1335331) (lf 8264961094718503436332) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1103500668712976446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1925227) (lf 3506553)) (node (node (lf 26941055131685) (lf 8412697182392592056374) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 828753601236353050) (lf 13893198023) (lf 13893198023)) (lf 7986667575) (lf 1116987274916986924)))) (node (node (node (node (lf 155659) (lf 1053944574500093963) (lf 155659) (lf 155659)) (node (lf 103915460010125) (lf 954865382429720634) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 7969786163542802956324) (lf 14698586323) (lf 14698586323)) (lf 208915397443676)) (node (node (lf 1695889) (lf 125356540198966) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 8634085149367948017748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122610379350171) (lf 3260715)) (node (node (lf 972878685320429716) (lf 1053936877918584872) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691389105) (lf 1103490770423824406) (lf 106115691389105) (lf 106115691389105)) (lf 59930162520101) (lf 3490135)) (node (node (lf 6778363941) (lf 8634031084182186917932) (lf 6778363941) (lf 6778363941)) (node (lf 12101532535098593321030) (lf 6272559594774731063308) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 1648378493627121710) (lf 12482723851))) (node (node (node (lf 873787397950750852) (lf 1117009265149542484) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449600047) (lf 900825484362317888) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 8560181053094384680996) (lf 119311307530389) (lf 119311307530389)) (lf 3227907)) (node (node (lf 10805715085) (lf 12885606464) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261814) (lf 125351171489878) (lf 136352328261814) (lf 136352328261814)) (lf 15101305045) (lf 3359031)) (node (node (lf 4228112411) (lf 1008916274136809512) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 747687706351681572) (lf 15235326147) (lf 15235326147)) (lf 9003056068993060733092) (lf 3457381)) (node (node (lf 88859811120685952352403462) (lf 9150638997438796218412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772278987) (lf 828752500785184780) (lf 15772278987) (lf 15772278987)) (lf 974899) (lf 1138790))) (node (node (node (lf 13221666949) (lf 11543085096) (lf 13221666949) (lf 13221666949)) (node (lf 91880723694654925561987088) (lf 1008911876493148224) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106603593) (lf 7969786166841337839658) (lf 48934106603593) (lf 48934106603593)) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 119860995244116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846779546229620890) (lf 1117015860944093280) (lf 846779546229620890) (lf 846779546229620890)) (lf 53332690051161) (lf 3547567)) (node (node (lf 1318945) (lf 1117012562409111592) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 134702523826218) (lf 117111478853827) (lf 117111478853827)) (lf 66527500755017) (lf 3359091)) (node (node (lf 90068884478223274941366282) (lf 8043735279319965663286) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14765555852) (lf 7305649324896429572116) (lf 14765555852) (lf 14765555852)) (lf 1859763) (lf 125353654517800))) (node (node (node (lf 1400971) (lf 109962706092076) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 8634085142770878251080) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 1071984267011932264) (lf 16711885013) (lf 16711885013)) (lf 3277083)) (node (node (lf 100066162565266) (lf 136354072559706) (lf 100066162565266) (lf 100066162565266)) (node (lf 12953575583) (lf 1103469879568367636) (lf 12953575583) (lf 12953575583)) (lf 1859683) (lf 3342667)) (node (node (lf 3422871587) (lf 7379535393577343860780) (lf 3422871587) (lf 3422871587)) (node (lf 13423403202) (lf 134703462613062) (lf 13423403202) (lf 13423403202)) (lf 109412288176133265261412394) (lf 3375485)) (node (node (lf 26941055082509) (lf 8634085132875273601078) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 828753601639006240) (lf 16040714439) (lf 16040714439)) (lf 2039929) (lf 1026920777309929483)))) (node (node (node (node (lf 548899) (lf 981894679258415176) (lf 548899) (lf 548899)) (node (lf 846771849111306380) (lf 1116994970223034426) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 909828290805055524) (lf 14698569875) (lf 14698569875)) (lf 16376365244)) (node (node (lf 1433759) (lf 105565599039546) (lf 1433759) (lf 1433759)) (node (lf 101717107859607) (lf 9150611997831264501844) (lf 101717107859607) (lf 101717107859607)) (lf 122610245001371) (lf 3440941)) (node (node (lf 120409073901723) (lf 1008906378532012072) (lf 120409073901723) (lf 120409073901723)) (node (lf 869299194305118384) (lf 1103509462121775126) (lf 869299194305118384) (lf 869299194305118384)) (lf 59930162274341) (lf 3359067)) (node (node (lf 125905692565637) (lf 1116987273641639980) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270279) (lf 7231790286609372577804) (lf 14564270279) (lf 14564270279)) (lf 1958095) (lf 13422911560))) (node (node (node (lf 4630618117) (lf 136348770959446) (lf 4630618117) (lf 4630618117)) (node (lf 16040468655) (lf 8412670166292385923136) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 828759099599880230) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3318163)) (node (node (lf 11879587985) (lf 12885737536) (lf 11879587985) (lf 11879587985)) (node (lf 11585104751532957909018) (lf 1117021358502264918) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 53332690034775) (lf 3359035)) (node (node (lf 6375858207) (lf 1008922871206674472) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1103490771363348516) (lf 14161633475) (lf 14161633475)) (lf 61029942616103) (lf 3408231)) (node (node (lf 12215238823) (lf 8412553067204515938358) (lf 12215238823) (lf 12215238823)) (node (lf 129207314800843) (lf 7969732107153134878732) (lf 129207314800843) (lf 129207314800843)) (lf 811091) (lf 16644137080))) (node (node (node (lf 581639) (lf 13422362664) (lf 581639) (lf 581639)) (node (lf 11879702701) (lf 8265096218100487585864) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882121) (lf 909831590682116158) (lf 66526426882121) (lf 66526426882121)) (lf 3326223)) (node (node (lf 1243039678052057092) (lf 128657088397396) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953559213) (lf 1117021358502264934) (lf 12953559213) (lf 12953559213)) (lf 53332555800657) (lf 3342661)) (node (node (lf 12953329823) (lf 125351171489832) (lf 12953329823) (lf 12953329823)) (node (lf 14295834821) (lf 134702926594110) (lf 14295834821) (lf 14295834821)) (lf 66527500738601) (lf 3506547)) (node (node (lf 129205167038635) (lf 8634031089679745056822) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 6272631657866327261206) (lf 6376005711) (lf 6376005711)) (lf 2007269) (lf 819749693805658123))) (node (node (node (lf 1206973497100812292) (lf 123156845821996) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550824099) (lf 1053952271081848904) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 972885277557784644) (lf 16711885001) (lf 16711885001)) (lf 3244321)) (node (node (lf 14563942551) (lf 136354475212896) (lf 14563942551) (lf 14563942551)) (node (lf 12819325103) (lf 134702523645972) (lf 12819325103) (lf 12819325103)) (lf 6778806307) (lf 3260753)) (node (node (lf 15235063971) (lf 8043645201829859950636) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 134704670638160) (lf 44535120453701) (lf 44535120453701)) (lf 131407411962027) (lf 3473789)) (node (node (lf 11068532859376786292772) (lf 9150611981338590085174) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1513262256791076880) (lf 6272640672762163413028) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 206716307046488) (lf 900822189384204346)))) (node (node (node (node (lf 1335429) (lf 116554004594695) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 9150566947541339553850) (lf 3288719399) (lf 3288719399)) (node (lf 51132995625029) (lf 1071957877390688292) (lf 51132995625029) (lf 51132995625029)) (lf 16040845503)) (node (node (lf 1187857) (lf 119859250413626) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1026940568519524438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 990912328639266970) (lf 3211569)) (node (node (lf 981886983952621706) (lf 900822184887795752) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 869298094524989600) (lf 134702523744288) (lf 869298094524989600) (lf 869298094524989600)) (lf 13134568224772871192612) (lf 3539291)) (node (node (lf 125355399856260) (lf 8634058105779951190060) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638012101) (lf 7969660049559096819724) (lf 15638012101) (lf 15638012101)) (lf 1949928) (lf 14630469643))) (node (node (node (lf 1155205) (lf 1053962166686400523) (lf 1155205) (lf 1155205)) (node (lf 12819226791) (lf 981890277923536960) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 909828290939273254) (lf 52232775720983) (lf 52232775720983)) (lf 3547567)) (node (node (lf 5570207763) (lf 13422477384) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 8634103167064992415834) (lf 103916399583387) (lf 103916399583387)) (lf 15101321435) (lf 3506491)) (node (node (lf 14966595743) (lf 1117009263874179112) (lf 14966595743) (lf 14966595743)) (node (lf 55530236715075) (lf 134702523793446) (lf 55530236715075) (lf 55530236715075)) (lf 108203214782563847118798918) (lf 3359083)) (node (node (lf 57727649128487) (lf 864791190858891318) (lf 57727649128487) (lf 57727649128487)) (node (lf 13624713357) (lf 7969759128750899150860) (lf 13624713357) (lf 13624713357)) (lf 2023669) (lf 102263909990440))) (node (node (node (lf 13422952580) (lf 15033172008) (lf 13422952580) (lf 13422952580)) (node (lf 11879686289) (lf 9150539933640156676168) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769417) (lf 972886383511928902) (lf 66526963769417) (lf 66526963769417)) (lf 3326229)) (node (node (lf 1237015) (lf 15301640278) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 1103472078054785036) (lf 35738356211743) (lf 35738356211743)) (lf 12986944728738600517664) (lf 3260743)) (node (node (lf 15100813457) (lf 7379517379178834346028) (lf 15100813457) (lf 15100813457)) (node (lf 14295801989) (lf 134704671424600) (lf 14295801989) (lf 14295801989)) (lf 15638241481) (lf 3408249)) (node (node (lf 8633859947400709554314) (lf 1026920777310191670) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 6272631660065350516762) (lf 7449731147) (lf 7449731147)) (lf 8121147479) (lf 981879282806915083))) (node (node (node (lf 11611021453) (lf 136350985551916) (lf 11611021453) (lf 11611021453)) (node (lf 20669939748) (lf 1026937269984608340) (lf 20669939748) (lf 20669939748)) (node (lf 51133398278171) (lf 1044943972181082182) (lf 51133398278171) (lf 51133398278171)) (lf 3227943)) (node (node (lf 1319061) (lf 15704342630) (lf 1319061) (lf 1319061)) (node (lf 7084410014100092207262) (lf 1103503964429336596) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15772459235) (lf 3391829)) (node (node (lf 12013887651) (lf 8265042159511796252716) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 1103509466550960216) (lf 57729796874311) (lf 57729796874311)) (lf 130857655943338) (lf 327691)) (node (node (lf 103915728511147) (lf 7822320309438543102010) (lf 103915728511147) (lf 103915728511147)) (node (lf 5839167571) (lf 828755800930730020) (lf 5839167571) (lf 5839167571)) (lf 1121531563521802424) (lf 102260353220619))))) (node (node (node (node (node (lf 548869) (lf 1026922976333217803) (lf 548869) (lf 548869)) (node (lf 103915728511141) (lf 954865381355978810) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151123) (lf 828759099465662500) (lf 5839151123) (lf 5839151123)) (lf 1007725)) (node (node (lf 1187979) (lf 12214517814) (lf 1187979) (lf 1187979)) (node (lf 30239992635415) (lf 8634058127770183745620) (lf 30239992635415) (lf 30239992635415)) (lf 104576584825608357357895706) (lf 3457321)) (node (node (lf 1515681) (lf 981879282806915112) (lf 1515681) (lf 1515681)) (node (lf 175926222913568) (lf 1103473178237517846) (lf 175926222913568) (lf 175926222913568)) (lf 1053967672365564066) (lf 3359063)) (node (node (lf 3020234789) (lf 8043735273822407524396) (lf 3020234789) (lf 3020234789)) (node (lf 57730333810761) (lf 5903624713299868942348) (lf 57730333810761) (lf 57730333810761)) (lf 1957999) (lf 12214255623))) (node (node (node (lf 1335443) (lf 1026937269984591883) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 1116994970223165498) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429731908) (lf 891802891542118436) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3162371)) (node (node (lf 5436088337) (lf 136351925076026) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184567) (lf 123152148201558) (lf 136902151184567) (lf 136902151184567)) (lf 15101305051) (lf 3473717)) (node (node (lf 4228128799) (lf 981890277923356712) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 1103503965234642976) (lf 13356277955) (lf 13356277955)) (lf 128108474179749) (lf 3375461)) (node (node (lf 56628540203047) (lf 9150593961442522431532) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 6272586616372495335436) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1007735) (lf 15301640203))) (node (node (node (lf 11074117765) (lf 1117015860944044043) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622121) (lf 981890278728876096) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511405016791359471638) (lf 1071957877524906022) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293453)) (node (node (lf 10403111059) (lf 128656283091016) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844221098) (lf 1026943867188707424) (lf 855787295844221098) (lf 855787295844221098)) (lf 14967070879) (lf 3408193)) (node (node (lf 14966579351) (lf 1026940568519524392) (lf 14966579351) (lf 14966579351)) (node (lf 11953940565910645915652) (lf 1103503965637296166) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 66527500755045) (lf 3285391)) (node (node (lf 1400875) (lf 900819987877920822) (lf 1400875) (lf 1400875)) (node (lf 13557596300) (lf 6051207677487115059220) (lf 13557596300) (lf 13557596300)) (lf 2023635) (lf 119852807553035))) (node (node (node (lf 614411) (lf 100067101294636) (lf 614411) (lf 614411)) (node (lf 483379) (lf 1117002666804428872) (lf 483379) (lf 483379)) (node (lf 15101272277) (lf 1044953873154637912) (lf 15101272277) (lf 15101272277)) (lf 3326231)) (node (node (lf 10671546515) (lf 125358956118106) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 1103500665357533196) (lf 106115691372703) (lf 106115691372703)) (lf 123709958095008) (lf 3162443)) (node (node (lf 2617548835) (lf 8412535047308448284716) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 134703328395332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 61030076604459) (lf 3539321)) (node (node (lf 26941055131661) (lf 9150566945342316298294) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 7453250302382673575962) (lf 14966972619) (lf 14966972619)) (lf 2040055) (lf 837769590141796363)))) (node (node (node (node (lf 286731) (lf 1053944576715079738) (lf 286731) (lf 286731)) (node (lf 846773498580123812) (lf 9150539925943575281722) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916739) (lf 8560081973902582349860) (lf 14295916739) (lf 14295916739)) (lf 2007261)) (node (node (lf 1302667) (lf 12214648886) (lf 1302667) (lf 1302667)) (node (lf 11437512780695877238806) (lf 9150593983432754987092) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 121510733373595) (lf 3309867)) (node (node (lf 1269787) (lf 1116987273641295912) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 134700241387542) (lf 106115691323553) (lf 106115691323553)) (lf 55531981545509) (lf 3178841)) (node (node (lf 6778298373) (lf 9150539918246993887276) (lf 6778298373) (lf 6778298373)) (node (lf 119310502125765) (lf 6493920523659648335884) (lf 119310502125765) (lf 119310502125765)) (lf 1958123) (lf 12483387450))) (node (node (node (lf 1089541) (lf 123151745466379) (lf 1089541) (lf 1089541)) (node (lf 11879702699) (lf 8265042170506912530496) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 972867685371740196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260675)) (node (node (lf 11879456909) (lf 119859653066816) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 1117018059967332438) (lf 1531963) (lf 1531963)) (lf 1843421) (lf 3408183)) (node (node (lf 6375596059) (lf 1117002666804314152) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1103475378200330276) (lf 13624729795) (lf 13624729795)) (lf 1099004218327990436) (lf 3506533)) (node (node (lf 100067236438178) (lf 7379535399074901999670) (lf 100067236438178) (lf 100067236438178)) (node (lf 14698504387) (lf 7010501415318493364236) (lf 14698504387) (lf 14698504387)) (lf 1007715) (lf 15704342539))) (node (node (node (lf 13221798021) (lf 12214255656) (lf 13221798021) (lf 13221798021)) (node (lf 11215841098488869093392) (lf 1026926275002662976) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882133) (lf 7969903260431649685546) (lf 66526426882133) (lf 66526426882133)) (lf 3244303)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 9150639026026098540640) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332690018385) (lf 3178821)) (node (node (lf 1297071879269629968) (lf 1026943867054456872) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14295802051) (lf 1103500667370799146) (lf 14295802051) (lf 14295802051)) (lf 66527500754985) (lf 3391859)) (node (node (lf 102816082665643) (lf 8265096208204882935862) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 7969732111551181389844) (lf 1695823) (lf 1695823)) (lf 1728691) (lf 9328967720))) (node (node (node (lf 1663115) (lf 116559775957036) (lf 1663115) (lf 1663115)) (node (lf 12550856883) (lf 9150593976835685220424) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930377) (lf 891820483728162884) (lf 136904298930377) (lf 136904298930377)) (lf 3326235)) (node (node (lf 1237141) (lf 125359358771296) (lf 1237141) (lf 1237141)) (node (lf 105015911309487) (lf 1103472078591655956) (lf 105015911309487) (lf 105015911309487)) (lf 6913040483) (lf 3178833)) (node (node (lf 11208532131) (lf 8043618180232095678508) (lf 11208532131) (lf 11208532131)) (node (lf 13826064583) (lf 1103500669249847366) (lf 13826064583) (lf 13826064583)) (lf 109412288167125515646877738) (lf 3391869)) (node (node (lf 59926672416805) (lf 9150593966940080570422) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040845519) (lf 909828290536620064) (lf 16040845519) (lf 16040845519)) (lf 1693419988264484952) (lf 1026920779927552054)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026930675532202056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846773498580074636) (lf 8412697184591615311930) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 981901281160872082) (lf 101166076264484) (lf 981901281160872082) (lf 981901281160872082)) (lf 16577847519)) (node (node (lf 1695903) (lf 109963645616186) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 1053958868151615572) (lf 105015642742935) (lf 105015642742935)) (lf 999920078253867210) (lf 3457325)) (node (node (lf 120409073868947) (lf 1026920777309929512) (lf 120409073868947) (lf 120409073868947)) (node (lf 869299194305118368) (lf 1103500666297057306) (lf 869299194305118368) (lf 869299194305118368)) (lf 13134568226422340206660) (lf 3391835)) (node (node (lf 94569074278532) (lf 8265123224305089069100) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012103) (lf 7305577262904345001996) (lf 15638012103) (lf 15638012103)) (lf 1958063) (lf 14227767307))) (node (node (node (lf 2483200005) (lf 1008926169741606923) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 954868680964603968) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 855785095410728998) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326211)) (node (node (lf 1204243) (lf 128655746220096) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 8634085152666482901082) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 53332690034767) (lf 3391803)) (node (node (lf 10805829787) (lf 1026937269984591912) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 134701180911652) (lf 15235375299) (lf 15235375299)) (lf 57731273252903) (lf 3424615)) (node (node (lf 100067236438178) (lf 9150422830154240180278) (lf 100067236438178) (lf 100067236438178)) (node (lf 129207314768067) (lf 8781388846397831544844) (lf 129207314768067) (lf 129207314768067)) (lf 811059) (lf 100059182333963))) (node (node (node (lf 1187973) (lf 14227767336) (lf 1187973) (lf 1187973)) (node (lf 12953460911) (lf 8412670170690432434248) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332425) (lf 972881985465417790) (lf 53332287332425) (lf 53332287332425)) (lf 3195157)) (node (node (lf 14295408787) (lf 136353669906516) (lf 14295408787) (lf 14295408787)) (node (lf 105565801365676) (lf 134704670924888) (lf 105565801365676) (lf 105565801365676)) (lf 53332555800609) (lf 3162439)) (node (node (lf 15100813471) (lf 1117018059967332392) (lf 15100813471) (lf 15100813471)) (node (lf 15369576645) (lf 134703329247300) (lf 15369576645) (lf 15369576645)) (lf 57731139051561) (lf 3539315)) (node (node (lf 129205167055019) (lf 9150539923744552026166) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 828752501456273430) (lf 7449747535) (lf 7449747535)) (lf 2007253) (lf 837764092583575563))) (node (node (node (lf 9887652990688889487364) (lf 125355869110316) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 1117002666804559944) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454554312) (lf 1044942872669454404) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3277089)) (node (node (lf 1515671) (lf 15301656676) (lf 1515671) (lf 1515671)) (node (lf 12819325087) (lf 1103490770289606676) (lf 12819325087) (lf 12819325087)) (lf 7181492323) (lf 3342673)) (node (node (lf 11476983971) (lf 7822320301741961707564) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 134705073340496) (lf 48933166964805) (lf 48933166964805)) (lf 131407411765419) (lf 3506557)) (node (node (lf 11068532857727317475340) (lf 1116992771199909942) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502259728) (lf 828753601907441700) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 136904835801273) (lf 954865381221548043)))) (node (node (node (node (lf 1597573) (lf 116554004594699) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 8412724206189379584058) (lf 4228259887) (lf 4228259887)) (node (lf 51132995624981) (lf 7305793448880598712356) (lf 51132995624981) (lf 51132995624981)) (lf 16510730462)) (node (node (lf 2214731789) (lf 123157785346106) (lf 2214731789) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 119853613269078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810525) (lf 3244337)) (node (node (lf 8043618172539877081226) (lf 102260353220648) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 1103489671583268896) (lf 4765294659) (lf 4765294659)) (lf 13134568226422339960868) (lf 3277151)) (node (node (lf 1026915284114751620) (lf 9150566939844758159404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143177) (lf 8191020978444014092300) (lf 15638143177) (lf 15638143177)) (lf 15973810352) (lf 14630871130))) (node (node (node (lf 1220741) (lf 1117012563684425818) (lf 1220741) (lf 1220741)) (node (lf 16040452263) (lf 1008911876090413120) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 101166210482214) (lf 48934106488855) (lf 48934106488855)) (lf 3178765)) (node (node (lf 1812127763) (lf 119860189937736) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 9150612001129799385178) (lf 105015911276715) (lf 105015911276715)) (lf 123710025195679) (lf 3522875)) (node (node (lf 10671579287) (lf 119852807929896) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 101166210834470) (lf 55531042021443) (lf 55531042021443)) (lf 108203214782563847118798886) (lf 3391851)) (node (node (lf 57727649128485) (lf 7822320307239519846454) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832722061) (lf 828759097855049740) (lf 14832722061) (lf 14832722061)) (lf 2007267) (lf 105562444922920))) (node (node (node (lf 1138699) (lf 15301640232) (lf 1138699) (lf 1138699)) (node (lf 12953460881) (lf 1008916274136924232) (lf 12953460881) (lf 12953460881)) (node (lf 12691792317210438565960) (lf 999907981276201030) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3162391)) (node (node (lf 47832447049751) (lf 835670) (lf 47832447049751) (lf 47832447049751)) (node (lf 11732412989545260630046) (lf 1103473177566429196) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123710025212065) (lf 3293511)) (node (node (lf 15101075617) (lf 7822239236948668891180) (lf 15101075617) (lf 15101075617)) (node (lf 15369543813) (lf 134705074077790) (lf 15369543813) (lf 15369543813)) (lf 136904835899593) (lf 3424633)) (node (node (lf 8633913991695816810634) (lf 100062403936310) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 6493992588950267789338) (lf 6375989319) (lf 6375989319)) (lf 8121147447) (lf 1008900880973791239))) (node (node (node (lf 11610988677) (lf 102266795671606) (lf 11610988677) (lf 11610988677)) (node (lf 20669939732) (lf 116555078352980) (lf 20669939732) (lf 20669939732)) (node (lf 52232909840411) (lf 8560262136579375169606) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 12416458901) (lf 16643981414) (lf 12416458901) (lf 12416458901)) (node (lf 1581121) (lf 1103509461987557396) (lf 1581121) (lf 1581121)) (lf 15369789635) (lf 3424597)) (node (node (lf 15235113123) (lf 8412616112101741101100) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 1103512765085892696) (lf 57730333745223) (lf 57730333745223)) (lf 129207784521898) (lf 1138728)) (node (node (lf 97318390292621) (lf 900822185827434554) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 7010528450110397169700) (lf 6107603027) (lf 6107603027)) (lf 1121530463204868280) (lf 102263910219834))))) (node (node (node (node (node (lf 155655) (lf 1026922978950807610) (lf 155655) (lf 155655)) (node (lf 97318390243469) (lf 8265096210403906191418) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 7010555471708161441828) (lf 6107586627) (lf 6107586627)) (lf 1007709)) (node (node (lf 1302673) (lf 119858981978166) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 9150566961834990714964) (lf 34638307581975) (lf 34638307581975)) (lf 104576584816600607743361050) (lf 3195179)) (node (node (lf 1777825) (lf 1026915279751708712) (lf 1777825) (lf 1777825)) (node (lf 106115691421881) (lf 134702523662358) (lf 106115691421881) (lf 106115691421881)) (lf 1876069) (lf 3408215)) (node (node (lf 55528357437477) (lf 8412670155297269645356) (lf 55528357437477) (lf 55528357437477)) (node (lf 99135754527527676485877828) (lf 6051198665889813790732) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 61030076833871) (lf 12214255627))) (node (node (node (lf 1597587) (lf 1026937272601968724) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 9150639005135377612858) (lf 4228243495) (lf 4228243495)) (node (lf 12544200349672429731860) (lf 7969885242734605287460) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3187075)) (node (node (lf 5436219409) (lf 109964048269376) (lf 5436219409) (lf 5436219409)) (node (lf 16711622839) (lf 1053965465221333078) (lf 16711622839) (lf 16711622839)) (lf 14832853205) (lf 3506485)) (node (node (lf 6375612447) (lf 954873077803057192) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1103509462792863776) (lf 13624713411) (lf 13624713411)) (lf 1099005867797004484) (lf 3391845)) (node (node (lf 88858040197222780681601030) (lf 1026915279886385196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175328513094792527882) (lf 828747003226963980) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 974947) (lf 15301959780))) (node (node (node (lf 13221601413) (lf 1117015862219309152) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605737) (lf 9150566950839874437184) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777753) (lf 7969885243834116915238) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 12013756563) (lf 136352864600136) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844221082) (lf 9150612004428334268512) (lf 855787295844221082) (lf 855787295844221082)) (lf 1008928926708908190) (lf 3440961)) (node (node (lf 14966841503) (lf 119853613269032) (lf 14966841503) (lf 14966841503)) (node (lf 11953940565910847266820) (lf 999890384996515878) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 57731273498697) (lf 3342703)) (node (node (lf 58827831877675) (lf 9150485880549023481910) (lf 58827831877675) (lf 58827831877675)) (node (lf 14765605004) (lf 7453178241490100633620) (lf 14765605004) (lf 14765605004)) (lf 2023603) (lf 123151745089547))) (node (node (node (lf 1155211) (lf 102266124582956) (lf 1155211) (lf 1155211)) (node (lf 417827) (lf 981894676775387208) (lf 417827) (lf 417827)) (node (lf 136903762026697) (lf 1071975470918910040) (lf 136903762026697) (lf 136903762026697)) (lf 3195163)) (node (node (lf 12282159251) (lf 14630568026) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 1103503963892465676) (lf 12953575607) (lf 12953575607)) (lf 123709958062240) (lf 3195211)) (node (node (lf 2885984291) (lf 8633895976193365557292) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 1103500669115629636) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 109412288176133265261609034) (lf 3187075)) (node (node (lf 24741897609229) (lf 8412724203990356328502) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 909828290133966874) (lf 16040714443) (lf 16040714443)) (lf 16712130743) (lf 837769595577647158)))) (node (node (node (node (lf 548875) (lf 1116994971498381370) (lf 548875) (lf 548875)) (node (lf 792728653582860428) (lf 1026922976333447226) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 855785095276511268) (lf 14295916691) (lf 14295916691)) (lf 2007229)) (node (node (lf 1433739) (lf 128655075131446) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 1026937270118940756) (lf 101717107957927) (lf 101717107957927)) (lf 122610245066955) (lf 3375405)) (node (node (lf 10404224882845061103626) (lf 954863182198259752) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115557171377) (lf 1103500666028621846) (lf 106115557171377) (lf 106115557171377)) (lf 59930430971973) (lf 3277145)) (node (node (lf 88255274378863047984037892) (lf 981879282807259180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 828743704692031500) (lf 128106595147973) (lf 128106595147973)) (lf 16040943823) (lf 12885426187))) (node (node (node (lf 1409392645) (lf 123154631229526) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 954868679890862144) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 8781695104366632828964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3285391)) (node (node (lf 1319057) (lf 123158187999296) (lf 1319057) (lf 1319057)) (node (lf 34638576050203) (lf 128649974825046) (lf 34638576050203) (lf 34638576050203)) (lf 1810645) (lf 3424567)) (node (node (lf 4228112407) (lf 116554004594728) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 134702523777060) (lf 14161600707) (lf 14161600707)) (lf 1099005867796758692) (lf 3539301)) (node (node (lf 11678310562) (lf 8043618185729653817398) (lf 11678310562) (lf 11678310562)) (node (lf 15772246211) (lf 7305649320498383061004) (lf 15772246211) (lf 15772246211)) (lf 1007699) (lf 15704612970))) (node (node (node (lf 188423) (lf 12482723880) (lf 188423) (lf 188423)) (node (lf 11215908654132681310224) (lf 1053947873035337792) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287348809) (lf 909828291610361904) (lf 53332287348809) (lf 53332287348809)) (lf 3260687)) (node (node (lf 5704425491) (lf 125358553464916) (lf 5704425491) (lf 5704425491)) (node (lf 12953559227) (lf 1117018059967348836) (lf 12953559227) (lf 12953559227)) (lf 53332690018337) (lf 3227973)) (node (node (lf 1297089471455674384) (lf 123152148201512) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15369543875) (lf 1103512761998884906) (lf 15369543875) (lf 15369543875)) (lf 57731273269289) (lf 3424627)) (node (node (lf 129204361732267) (lf 8412670160794827784246) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 828753600833699860) (lf 5436465227) (lf 5436465227)) (lf 1108019663920054450) (lf 128649974317067))) (node (node (node (lf 1155085) (lf 11543429164) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 8634103157169387765832) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 7969885260326791331908) (lf 15101272265) (lf 15101272265)) (lf 3178785)) (node (node (lf 1319063) (lf 15033221216) (lf 1319063) (lf 1319063)) (node (lf 105015911309471) (lf 1103473178103300116) (lf 105015911309471) (lf 105015911309471)) (lf 7181475939) (lf 3211601)) (node (node (lf 11476967587) (lf 9150422824656682041388) (lf 11476967587) (lf 11476967587)) (node (lf 13826056386) (lf 1103503967784779846) (lf 13826056386) (lf 13826056386)) (lf 109412288176132714901618730) (lf 3416479)) (node (node (lf 59926403915789) (lf 1026920777444524086) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396644407632502259728) (lf 972878685319921696) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 206716307161192) (lf 1116992772475125814)))) (node (node (node (node (lf 1138821) (lf 109960491745352) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 981886980193992762) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 972878685588357156) (lf 1744981) (lf 1744981)) (lf 16577847487)) (node (node (lf 1695919) (lf 116560715481146) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 1117009263874326612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 999920078253867162) (lf 3522861)) (node (node (lf 837756402512576650) (lf 100062403674152) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 869299194305052832) (lf 1103472079396962336) (lf 869299194305052832) (lf 869299194305052832)) (lf 13134568226422340206628) (lf 3440987)) (node (node (lf 125355869642914) (lf 8412697176895033917484) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668906181) (lf 7453151215494289850380) (lf 128107668906181) (lf 128107668906181)) (lf 16040943823) (lf 14228217940))) (node (node (node (lf 4630683653) (lf 1026940568519524363) (lf 4630683653) (lf 4630683653)) (node (lf 12819226795) (lf 8634031095177303195712) (lf 12819226795) (lf 12819226795)) (node (lf 48934106587159) (lf 882806693175001126) (lf 48934106587159) (lf 48934106587159)) (lf 3449251)) (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559979) (lf 9150593986731289870426) (lf 105016045559979) (lf 105016045559979)) (lf 52232909938767) (lf 3440955)) (node (node (lf 10805829783) (lf 116555078336552) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 1103500666968145956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 56631493189671) (lf 3457383)) (node (node (lf 26940786663461) (lf 7822284278442500816950) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 828753600296828940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 679987) (lf 100064886702120))) (node (node (node (lf 1646725) (lf 704552) (lf 1646725) (lf 1646725)) (node (lf 106114751766673) (lf 954873079011115080) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 1044939579503476798) (lf 66526963769429) (lf 66526963769429)) (lf 3227925)) (node (node (lf 14295408773) (lf 14630469718) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 1103463281961631756) (lf 1564735) (lf 1564735)) (lf 53332555735073) (lf 3211591)) (node (node (lf 123708011454623) (lf 136347495743528) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377215173) (lf 134703463465030) (lf 125908377215173) (lf 125908377215173)) (lf 66527500509225) (lf 3252619)) (node (node (lf 129205167022243) (lf 981884780365398070) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 828753600967917590) (lf 5302214727) (lf 5302214727)) (lf 2023543) (lf 837764098019508268))) (node (node (node (lf 1206988890464952330) (lf 11543560236) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 837769598262853778) (lf 9150639012831959007304) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 8560262135479863541828) (lf 1794139) (lf 1794139)) (lf 3326241)) (node (node (lf 1777815) (lf 128658162139236) (lf 1777815) (lf 1777815)) (node (lf 12819292335) (lf 134700107169812) (lf 12819292335) (lf 12819292335)) (lf 7181459523) (lf 3277139)) (node (node (lf 12013854883) (lf 900814489246040108) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 134705744511056) (lf 57729259987013) (lf 57729259987013)) (lf 130857656139978) (lf 3539325)) (node (node (lf 11068532859376786243596) (lf 9150639002936354357302) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1513262256791027728) (lf 8560036937906308562980) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 1121531563521933528) (lf 954865384912748602)))) (node (node (node (node (lf 1204363) (lf 116557561380948) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 9150593969139103825978) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 882795692287361060) (lf 46734814781461) (lf 46734814781461)) (lf 16510730430)) (node (node (lf 3288473613) (lf 125356808634426) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 1053962166686400598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510321755) (lf 3375413)) (node (node (lf 1302559) (lf 981886979388424232) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1103490771094913056) (lf 5033730115) (lf 5033730115)) (lf 128108474425541) (lf 3318163)) (node (node (lf 125355869642884) (lf 8412724198492798189612) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044953874296258756) (lf 8559955859918876213260) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1949872) (lf 15033171979))) (node (node (node (lf 1351813) (lf 1026943867054456839) (lf 1351813) (lf 1351813)) (node (lf 16040583343) (lf 1026926274868330560) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 972878685722574886) (lf 47834326425623) (lf 47834326425623)) (lf 3195149)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276699) (lf 1053962166686498906) (lf 105015911276699) (lf 105015911276699)) (lf 15101321423) (lf 3326271)) (node (node (lf 12819095707) (lf 123151745466408) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 1103490771497566246) (lf 55531042054213) (lf 55531042054213)) (lf 108203214755541699262988326) (lf 3441003)) (node (node (lf 10920940892388331929636) (lf 900819986804178998) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14832672909) (lf 7969786150348663422988) (lf 14832672909) (lf 14832672909)) (lf 2007251) (lf 109960491499560))) (node (node (node (lf 106507) (lf 835624) (lf 106507) (lf 106507)) (node (lf 864788446912544912) (lf 1026930672914841672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900407449987481672) (lf 1044943977549987910) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3211543)) (node (node (lf 10256632915856606773254) (lf 15704342614) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691405495) (lf 134702523580428) (lf 106115691405495) (lf 106115691405495)) (lf 123709890961569) (lf 3342663)) (node (node (lf 123708011454609) (lf 819749695953223724) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670170696942895236) (lf 134705745166440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16712016073) (lf 3449251)) (node (node (lf 8633913991695749628042) (lf 1116992771199778870) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 7305649328194964455450) (lf 7449731143) (lf 7449731143)) (lf 7986798679) (lf 1008900880973791243))) (node (node (node (lf 774698310208405636) (lf 105565330604086) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 169328146415636) (lf 1053958868151484500) (lf 169328146415636) (lf 169328146415636)) (node (lf 50033349713947) (lf 1044953867785797712) (lf 50033349713947) (lf 50033349713947)) (lf 3309863)) (node (node (lf 1515669) (lf 136355146301546) (lf 1515669) (lf 1515669)) (node (lf 35738356162593) (lf 1103512760522489876) (lf 35738356162593) (lf 35738356162593)) (lf 15369789603) (lf 3473749)) (node (node (lf 8338730055520019054755) (lf 900814490319781932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 1103509466953613406) (lf 48933703852101) (lf 48933703852101)) (lf 7315742821) (lf 11543085063)) (node (node (lf 103915460059301) (lf 8043681238323460374586) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704933395) (lf 7453250307880231714852) (lf 5704933395) (lf 5704933395)) (lf 1007723) (lf 981886979388424203))))) (node (node (node (node (node (lf 548871) (lf 102263910350906) (lf 548871) (lf 548871)) (node (lf 103915728511117) (lf 8412670162993851039802) (lf 103915728511117) (lf 103915728511117)) (node (lf 102157552558725185994768402) (lf 7305703376888051138596) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 893021)) (node (node (lf 1433745) (lf 123157516910646) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 8412724220483030745172) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 104576584825607806998102042) (lf 3244331)) (node (node (lf 1777849) (lf 94564845453352) (lf 1777849) (lf 1777849)) (node (lf 106115691421873) (lf 1103489670912180246) (lf 106115691421873) (lf 106115691421873)) (lf 59930162520133) (lf 3424599)) (node (node (lf 6778331173) (lf 954857685848326188) (lf 6778331173) (lf 6778331173)) (node (lf 12101532535098123534404) (lf 6124985642184786214924) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 61030076833839) (lf 12214951990))) (node (node (node (lf 1597603) (lf 1053958868151468043) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 7822320312737077985344) (lf 7449468967) (lf 7449468967)) (node (lf 12544200349672429617172) (lf 8191246171619522560036) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3195139)) (node (node (lf 1187981) (lf 116561118134336) (lf 1187981) (lf 1187981)) (node (lf 16711688377) (lf 1117015860944044118) (lf 16711688377) (lf 16711688377)) (lf 1810651) (lf 3522869)) (node (node (lf 2080595991) (lf 109956934729768) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1103473179177041956) (lf 14161584323) (lf 14161584323)) (lf 1099005867797004452) (lf 3424613)) (node (node (lf 88859811084653856798556166) (lf 9150611975841031946284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 6272631652368769122316) (lf 14698537163) (lf 14698537163)) (lf 974931) (lf 835595))) (node (node (node (lf 11074183301) (lf 125353654534244) (lf 11074183301) (lf 11074183301)) (node (lf 26941055115281) (lf 8412724209487914467392) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332287348821) (lf 828759099868315690) (lf 53332287348821) (lf 53332287348821)) (lf 3162383)) (node (node (lf 14161240211) (lf 14227783764) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844155546) (lf 1053965465221382240) (lf 855787295844155546) (lf 855787295844155546)) (lf 1843297) (lf 3522881)) (node (node (lf 8191210140627843104918) (lf 1053962166686400552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490495683) (lf 1103512761730449446) (lf 13490495683) (lf 13490495683)) (lf 57731273498665) (lf 3482023)) (node (node (lf 90067113590792198824411146) (lf 954863182332723254) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120959836651660) (lf 828752501322055700) (lf 120959836651660) (lf 120959836651660)) (lf 1859795) (lf 125351036780555))) (node (node (node (lf 1269899) (lf 105564659515436) (lf 1269899) (lf 1269899)) (node (lf 417811) (lf 1008916274539659336) (lf 417811) (lf 417811)) (node (lf 14564368585) (lf 1044957171689521246) (lf 14564368585) (lf 14564368585)) (lf 3244315)) (node (node (lf 12282224791) (lf 128657491050586) (lf 12282224791) (lf 12282224791)) (node (lf 12953575599) (lf 1103464382010146836) (lf 12953575599) (lf 12953575599)) (lf 123709823844512) (lf 3244363)) (node (node (lf 2886000675) (lf 9150404810258172526636) (lf 2886000675) (lf 2886000675)) (node (lf 113263121064130) (lf 1103509465208782916) (lf 113263121064130) (lf 113263121064130)) (lf 109412288176133265261609002) (lf 3219847)) (node (node (lf 59926403964965) (lf 1008906378935009334) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972615) (lf 828752502127362080) (lf 14966972615) (lf 14966972615)) (lf 2023607) (lf 900819990360948790)))) (node (node (node (node (lf 548883) (lf 1116998270033264704) (lf 548883) (lf 548883)) (node (lf 846773498580123788) (lf 102261427191866) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569923) (lf 891813892295540772) (lf 14698569923) (lf 14698569923)) (lf 1810621)) (node (node (lf 1695883) (lf 136351656640566) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 8634103163766457532500) (lf 105015777091751) (lf 105015777091751)) (lf 122610245066907) (lf 3391789)) (node (node (lf 10404368998033136959498) (lf 981884780365135912) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115557105825) (lf 1103503964563554326) (lf 106115557105825) (lf 106115557105825)) (lf 57731139018789) (lf 3342681)) (node (node (lf 125905692565667) (lf 1008900880974135340) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 7010429357724455305228) (lf 13490512069) (lf 13490512069)) (lf 16040943791) (lf 13422362635))) (node (node (node (lf 2483134469) (lf 125353654517846) (lf 2483134469) (lf 2483134469)) (node (lf 12819243183) (lf 8265096213702441074752) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 828755801064947750) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293443)) (node (node (lf 1450129) (lf 125357211287616) (lf 1450129) (lf 1450129)) (node (lf 11585104751532957909034) (lf 136347495743574) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1826911) (lf 3522871)) (node (node (lf 6375596055) (lf 981901273039798312) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1103486373316771876) (lf 15235342531) (lf 15235342531)) (lf 61029942616135) (lf 3359079)) (node (node (lf 12215181474) (lf 8264979114614571089974) (lf 12215181474) (lf 12215181474)) (node (lf 15772377291) (lf 7453223273088327909388) (lf 15772377291) (lf 15772377291)) (lf 1007667) (lf 16643981323))) (node (node (node (lf 319495) (lf 12885426216) (lf 319495) (lf 319495)) (node (lf 106114751783085) (lf 954873077937373256) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 972878686393663536) (lf 66526963769431) (lf 66526963769431)) (lf 3293455)) (node (node (lf 5704425477) (lf 14227914836) (lf 5704425477) (lf 5704425477)) (node (lf 12685107373) (lf 9150639028225121796196) (lf 12685107373) (lf 12685107373)) (lf 53332689952801) (lf 3260741)) (node (node (lf 10625756967207516225552) (lf 1117015860944044072) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182403) (lf 134702523875376) (lf 125908377182403) (lf 125908377182403)) (lf 66527500738633) (lf 3473779)) (node (node (lf 102815948431523) (lf 954863183406465078) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 7453250299084138692628) (lf 5436465223) (lf 5436465223)) (lf 2040053) (lf 136348770959400))) (node (node (node (lf 9887652990688889487364) (lf 119858310889516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 9150611991234194735176) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 8560181070686570725444) (lf 16711950553) (lf 16711950553)) (lf 3211553)) (node (node (lf 12416458903) (lf 128657893703776) (lf 12416458903) (lf 12416458903)) (node (lf 12819325111) (lf 1103478675661520916) (lf 12819325111) (lf 12819325111)) (lf 6778806339) (lf 3244369)) (node (node (lf 12013838499) (lf 7822284272944942678060) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1103512763877933126) (lf 1646665) (lf 1646665)) (lf 131407411962059) (lf 3441021)) (node (node (lf 11068262641749675245580) (lf 8634103147273783115830) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1513254010252492816) (lf 999887084515360800) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 206716307161176) (lf 900822184887795723)))) (node (node (node (node (lf 1204357) (lf 1053952273296474184) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 8634058113476532584506) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369429) (lf 999900283352629284) (lf 48933972369429) (lf 48933972369429)) (lf 16577716415)) (node (node (lf 927837191354318986) (lf 12482953274) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9076653869361651925158) (lf 9150639019429028773972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 999920078253801626) (lf 3178801)) (node (node (lf 981871590588432522) (lf 1116992771199516712) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 869299194036617376) (lf 1103475377931894816) (lf 869299194036617376) (lf 869299194036617376)) (lf 13134550210374361710628) (lf 3490139)) (node (node (lf 1026915284114751620) (lf 981879283612598316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 666609716033650700) (lf 14564270277) (lf 14564270277)) (lf 16040927409) (lf 704523))) (node (node (node (lf 4630814725) (lf 1026940571136852058) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 9150539929242110165056) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 891813892429758502) (lf 52232775721031) (lf 52232775721031)) (lf 3514795)) (node (node (lf 1812111379) (lf 116561655005256) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 1026940568653824090) (lf 105016045559963) (lf 105016045559963)) (lf 12913153249393488019486) (lf 3473723)) (node (node (lf 12819112095) (lf 1053958868151468072) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 1103509463061299236) (lf 1613893) (lf 1613893)) (lf 61029808136231) (lf 3539303)) (node (node (lf 57727112241189) (lf 8043645207327418089526) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832722117) (lf 828755799320117260) (lf 14832722117) (lf 14832722117)) (lf 13651140118577370775602) (lf 102258474024971))) (node (node (node (lf 1646737) (lf 14630469672) (lf 1646737) (lf 1646737)) (node (lf 12953460909) (lf 8634031099575349706824) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 972885284000301124) (lf 66526426865737) (lf 66526426865737)) (lf 3277077)) (node (node (lf 116558232961156) (lf 15033172054) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244535) (lf 1103464381473275916) (lf 35738356244535) (lf 35738356244535)) (lf 53332287299617) (lf 3227975)) (node (node (lf 12953329809) (lf 1117021358502264872) (lf 12953329809) (lf 12953329809)) (node (lf 15369674949) (lf 16443179088) (lf 15369674949) (lf 15369674949)) (lf 16712016101) (lf 3375481)) (node (node (lf 6862972516324592599178) (lf 1008906378532274230) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 1044936278686892054) (lf 6375989323) (lf 6375989323)) (lf 8121147495) (lf 954857684640038923))) (node (node (node (lf 9731940485) (lf 128654404042796) (lf 9731940485) (lf 9731940485)) (node (lf 3422855189) (lf 1008922871206690900) (lf 3422855189) (lf 3422855189)) (node (lf 51133398278219) (lf 972886377069412422) (lf 51133398278219) (lf 51133398278219)) (lf 3227941)) (node (node (lf 14564139159) (lf 136354743648356) (lf 14564139159) (lf 14564139159)) (node (lf 12819292319) (lf 1103500665894404116) (lf 12819292319) (lf 12819292319)) (lf 7181459491) (lf 3375445)) (node (node (lf 15235080355) (lf 8043681230626878980140) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 1103503968992739416) (lf 48933703852103) (lf 48933703852103)) (lf 130857656139946) (lf 3383707)) (node (node (lf 97318390292645) (lf 8043645209526441345082) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 6494019616045590200356) (lf 1728595) (lf 1728595)) (lf 1121531563521933496) (lf 102260353220615)))) (node (node (node (node (lf 1335435) (lf 981901273039798283) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 8634103149472806371386) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 7969876235535350530084) (lf 48933972254741) (lf 48933972254741)) (lf 16510599358)) (node (node (lf 5435957261) (lf 12483084346) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 1117012562409111638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241869909) (lf 3391797)) (node (node (lf 2214846491) (lf 1116994970222805032) (lf 2214846491) (lf 2214846491)) (node (lf 5570601027) (lf 134700912476192) (lf 5570601027) (lf 5570601027)) (lf 128108474425509) (lf 3490145)) (node (node (lf 1368103) (lf 1008900881376870444) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8781316788803793485836) (lf 1663051) (lf 1663051)) (lf 15973810352) (lf 15033524320))) (node (node (node (lf 1613957) (lf 1026943867054456843) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 105559962075200) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 999900283486847014) (lf 52232641372183) (lf 52232641372183)) (lf 3244301)) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 1117012562409209946) (lf 105015911211163) (lf 105015911211163)) (lf 15101321375) (lf 3350935)) (node (node (lf 14966579355) (lf 6845808680) (lf 14966579355) (lf 14966579355)) (node (lf 11953868501719538221060) (lf 891803993939427366) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 108203214782563297027211302) (lf 3457387)) (node (node (lf 1333122667058085924) (lf 8043681236124437119030) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 14765605060) (lf 972878683977744396) (lf 14765605060) (lf 14765605060)) (lf 2007219) (lf 116553870016523))) (node (node (node (lf 221195) (lf 15704342568) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 109958008586312) (lf 1466419) (lf 1466419)) (node (lf 123709622493385) (lf 1071965575314260038) (lf 123709622493385) (lf 123709622493385)) (lf 3227927)) (node (node (lf 10256777031044682629126) (lf 16643981398) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575611) (lf 1103490769752735756) (lf 12953575611) (lf 12953575611)) (lf 123709958095064) (lf 3457353)) (node (node (lf 1008911880453079184) (lf 8043600165833586163756) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687899719) (lf 134706147819630) (lf 56630687899719) (lf 56630687899719)) (lf 136355080077512) (lf 3473785)) (node (node (lf 1417261) (lf 8265123229802647207990) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7453223280784909303834) (lf 7449862223) (lf 7449862223)) (lf 7986798647) (lf 1026915279751708683))) (node (node (node (lf 647215) (lf 109963377180726) (lf 647215) (lf 647215)) (node (lf 20669825044) (lf 1117009263874195540) (lf 20669825044) (lf 20669825044)) (lf 104576584825608357357961290) (lf 3326247)) (node (node (lf 1777813) (lf 819749693805658152) (lf 1777813) (lf 1777813)) (node (lf 175926223028272) (lf 1103469879702585366) (lf 175926223028272) (lf 175926223028272)) (lf 15772442819) (lf 3490133)) (node (node (lf 1351717) (lf 8633977040986658373676) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 5534689831825006821388) (lf 57729796874309) (lf 57729796874309)) (lf 7315742765) (lf 11543085067)) (node (node (lf 95119232770189) (lf 900822186901176378) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 7969759141945038684196) (lf 6107619411) (lf 6107619411)) (lf 1007707) (lf 981886982677020730))))))
set_option maxRecDepth 524288 in
private def p25473 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2436346bb8d921aea353c6c90d4d1a5636486948e3f1c8438f47178e421c5a384c7210e111bfe39086fe8dc31c84370473f8e8e1cfa39ac7470e691b7e3a386de8e531d1c39446338eee18ca39cc7770e711cbe3bb872e8d7f1afc3a2470f8d7e1c3a379c6bf0de51b4635f86d0880f1d0c203471b8e861c6a386c7430e1919ce3a186728c4f1d9c31346098eea18223b5c7730c111d4e3b586088ea31dc4304474f8ede18222dbc7530b6d1d263a885b68deb1d3c2db46338e9216da203c6f5080d004e31980128c5f18bc009462b8c56004a314c6290025189e31380128c47188c0094d93846a162c16f81dc9a2f013c68b4d21817601346904d91823e3642240c5ff090133660348cd899af01a466b45278ba2149a0eec06903b9075e03481d683b301a40ec41db80d2076a2fac5cf0be910b62e9842c80fb019403e452d8ba214b2294c5d10a5114ae2e8852a8867174c219442f8ba610ba215c5d3085510c62e984308bef173c2fb45f98b9e17e2646c0671919045e0338116822b019c08a4cb3865632ca650c03d1941364602f80b70219363e27f80289b1b1a8c349c7470d253556168820a825304a402782851aa9362e37583f08d13162c31046698d1219a26c4c60f06211ba635f86e89b0f02d406e4d858a1e2a826c1c4d707d936060c38c949aff05ac0cc4c9780d2325a326c03d00b1020632680809afb03cc14f4d7b88da139a6bcc0af003235de1c9805880e734b40394d75899e0fc232bc7430cad052e17e814a9ae7019403583c49a2f087c68b4d718dd60fca372c7670dc935be034822b012d35b612c80969ad734bc1e24d278102349c06f43b580d60ed26b4c22d012d359e116859c8c8f08ac2ce46258102189432346518ca2020264ec4cf1939359632380809ac7193c0d3474b8eda1d2c2db4d6184ae0c52126c2fd0499357e26783f29a3b197c333471d8026020468e86268d171c743454d1f80d2347a366c7550d9935760ca81991ab705b410746dd8d7e1b72696cd2d010119263248080993b02041f98c9d0c8d356611885989aaf095c1074d55817603720e3c2ad038d120624e83ff096212026a9c061038d354612283028d671db43594d4f8cbe19c2344c7430d11353637986bf0c89190e345871d0c85352e055820504b934be03280ab040a34ba6a4c15b09cd351e3ad86c4835708b40d54d458bda350e30487590eda1daa341c6a30e8e1a0a31bc6370dfd1c4e3b687129a83160c2cd475b8eba1d6a37cc76d0df134fe131827a9a7b098c13c4d3b8a86325269cc0a71a55344e042808b1a2534d61318d349a6f059c29b81a88cf31d5433c4d3584f233c415846b18eee1ac2699c2791a2b340c2f6463d8ece18f2125cd15049532662db860919321d22698c5151a3316dc68c87229a5f010c03e46858ece1a1234cc04f0d3134b632387650c7534ae032803900f934a643a818911e5192e32580808daf1d5436b467d8cfa1c7436d469982ce069a124c06f049218f43b386988c5b18b4040465f8eaa197a693c65f0eaa192a316c62d0c9934960328d128cb71d9432d4d238e8619a2330c187154118b6316866101b9348609380dc8ccb1d9c3324d1f82da0772369c7650da534763b386488233019c08c4d1b810a097233dc6610e8619ea329c7670ca534663bb8748833b01a40ce4cb180d632c2318c6310cf91cee3b6873a8c9f19f404086310c9d067611a81da832b065400c819c8237019c08d4d1782ce069208dc0c30235345604086970eca191a689c04100f90da619183689a23006c01381928ed31da43044d0f80ce046a357c5d306a212b421546398c721aba678ccf10d6134360ba81770b99342e2f18d0988d2341e2e782a70bf118de31b87609a0b174c3084d038eb21a7e3b6869e8c6b1d6c31a86c505fd34062ce8cff847e0bfa312c6250dd60fba67ec5dd06be110267dc5e519f3173c15285f899ef17942e782a30bf133d60b880288d531ddc3544cf388e2339a350c6a1060218d43624cf18eee1a7265ac27b0c1232d43504cef894e1842676c26103420a1a3a6c74d0b6d1bee3ae86fa99d7178c30e47118eee1c42674c0b104b9339e2e7855d0be9339622086f70e071ddc3814ce3858a0b1c13881d899c3336c2e64cdf8eba1a8266ec25b04a7094c04b4cdb804600942814cd982f608dc0ec4cd78466076266ac4ad06ae0efa669c33f00261b2c3b2862299a3129c1d783be8a4b17442924ccf889233361fc8422999705bc0b682c899930f9c6544cc785be0b12662c06b07c20cac1da4cc3859e0b22660c0850112131265fc3e70286131265ec2d10c2132ee36c8cb98e86198265bc6090e4e32d63ae876e82e305bc0b885cc99670f841b34cb187c60ed2657c5990b4208c4656c3eb012d32ae25583c4995304e42624ca789560f222fdc5cf0bf532962e785e30bf1328e048815e994302bc02c4c9f8732016264ec7650dd5326e30482ff0ed61db43614c998eee1da264bc23703b532562f6851519271d64392c76d0e4932460f886090d261d1c3b84c8f89561842646c0c7022d322e2ed85ee881b102c2068028991317bc643c5a904f13216300826905ae0aba641c173046606ca640c49d0bfe12c41ff847e945732042278451145532065148459147531fe63f89bd08b2275a63fc44f08a227021c2c35f0709) (q (ReplayFast.packedGroup 6 0xc167568c05060a1dec00f81df002a064c0c1808d003e06cc041801500d22fc43e48bf703721ed460047c980d2023400f81b306122caa3dac55900b11ab611f859c860b30141828ead054e1ec43da87c903be007c00a8197011a06cc03486ad030a2fc43c381a10f511ab63f585db04d20abc35a86ad050e068442347c983be007c00a819705aa3ac4046801f036601a459547b583be007c00a8197011a06cc30080690f6a1f2413485811ac60abc16a8eb117a1358e24d8d629d673acc3e485430f953ace2a58551108d30160e28e9d0f592f662e88610860b3ab41824b2b97a21e1a186c7590d3e34f2182cb2b060a0c340ef8015003e064c04681b300ca01a43c3877b03062f645e882ad1756078c6024eb1830606243e44eaf89da14525fdc06b00ce12e424b4b2b80d601a430885bb0af6005400f8dd900d21dec3d68183038a2caa5e8cbfb17a20a145f84bdb80d6019c2528eae97b30194034806717422f640f18bda9d5f102424c4d579aae3aaa756c08b003a03a2755c2d100ca0054034801f197a37641084ea98e7e1ada753c7510e52144a752c73f0acd3a8e1088ea1802a007c0cc4e019c02159a6abc60f00ca01a46ab4e9f8c021c8274ec06b00d236fa745c6011d153a6e2ed82891d3317bc74bc6390ec53a5671e84229d27162c2ce4e9184663a3e0b981ac9d1b08b47434e8b8afe07143b486b1055d3a260bc817b0b993a1e0b581ac9d0b02ec68e4e8381623a0609b80969cff02c409c80969cfb0fa41b54e7b845615d40ec4e79845607dc0b681d69cef04dc117830b05f139d664985ec9ce713b428c4e719cce025c03382c89cdf350c6454e6d88f60e8a735c22f05f139a6117825c9a6b00d469a4e6780d208d404b4e65847206ca693c0b501762e0268ec04d1a4d0436093810d1a3a037a731c25505a2398603c820e9cbf0f7429783629cbb025404481ad1cb7006402c4e598276030c0744e5799be1b1272ac2dd04d60b0a729c4eb0a2939461fc84470849393e2758d309c9b12a42154e4b8bca155c2fb4e49817e0452723c5c70a49391620486ae9c8710242154e418e4e1cf271fc2610d4e09e271ec6ff0ed5136624e84d89c771294204842c9c7315f46f64e37881210c271ac5590a4938ce2048357086138c622c85ee9c5f0d542194e2d8162137c09c8cae9c571d4439f856a8d1b1ce43464e2986ae14aa713c6b519be34fa712c1d11985388e2258e190849388627c85749c3f129c1d784929c3b13f40144e1b8b06166270cc6ff1c2f1d842f74e158eb217ba709c4fd09f600a2708c409092535b61288d6c9c1f0b3c3084e0d826e056404b4631893e18c2705c593012d0c066a383009c13118c26f4e078d2a07ca702c2b70c21380e2258de89c031cfc3a84dff85aa0c026fec1d10aed37ee27c85269bf3350c2f54df783a20b0a6fac2570b3937ce2c5861c9be3098c1594ce788ca339a6f7c16d03b137b603180610db537ae3ad873c9bd3350c2f74de789021c543ad85ee8db713b42b5463187f61212005c04f0db61b5c318864b0016069a6f2c0650152025a6f1c0170325378630783be9bbf129c24c438b86460e2c1b346f58e6a1bd26eec3b5064a329a6edc02d009a026c03787470cb618ea6ecc5d10331375e03384bd012d37562478c8c9ba711b4272466f80de19bc0a64dd1815e327e01f8c9e81bb04b414280dc8653087c0b383289b9f045408c80c70925373601e839b00b1363e2808d8e8cf700941b6432f8bce186a196c32f065a17320d2c4ab077d04a614281290cf606926e5cd37055d0c3e18786109b93081c69c4dc78b22186a6e2c3d10dc5370e18686109b8313e42924dbf8b1615e26dec49d0e9d36ee118825c9b73051417c429d828a36aa0c6c16503920a740c64db786360d826dac58d012d36ce0a680710cdf18f43374db1864e0d726d7c1a700220d8a6d6c3e706d936ae11e8cac9b530f9c1b54da789f215ea6d2c6550c7d368e1918da187ce0d9a6cfc263055d367637983f49b3712b42164d99804e06626cbc2790d3e1b0c17f4d9589ae05326c3ccb90c55359610486109ac71ac43b44d5f8b9e18426a7c4cd087205346a780de9a6f1aec2db4d35883e03423bbc0df1a3a043a3b2c76505f11dd606887738cae18aa3b8c32306d91dbe25686108edb0c8c1b347678c661a723b2c23d0c351d7618d83628c871c243a4432980de190c0e4432786520c9c2e646778d521a7214ec6770d0d092610c81b5013a00bc0f48248852b0a542e2829c8cfb19f41b1424980ba0922039c05d00e51d560278d62838f01840e3475387a2357a126c21b04991d360288d368e8f04846c347458c0234d22b6c5fd0ad915a62fe85688ad717f42b545678bfa159a2b2c5fd0ac9121e2ff8486890717fc241447f8bfe11fa086c05f0219069602781a4839301840e4410f80be043a1b1c05106c501be02e806e874b018c1d2436180a20d821b2c05106c906a602781a8834f013c0d340df809a037a070c04d01c1037602680dc8747018c1d1407180ba01c203ac05d00e90abe30082ae890b17fc24242b38c020aca158c60105611d0e3ae874c8e671d7439947078eba1c1a356c75d0d591c9e3ae87268e431db43a9468f8eda1a3a314c7550c5119de3aa86768cab1d5432a46e38eca3592311c7650c451b263b286e28d8f) (ReplayFast.packedGroup 6 0x3dd619e8cce9b9715742d046379ea63dc425384950b8e170c2de83f7094e0e9c31b8f730c3d18de25381c30c22187c0fe82d51b9614ac29383530aae0cdc2a088ef11fa23e453186371009372e46e88a111ea23e430082630bba13ac6e54f7389c605643fa4f71894e12542de8e0e9c4717647114f6f88a6111c5304f6d8d4e09ea180c30119153dae1ad81910a553da666f827a9ecf1d0c39e4f6582b6138a7afc133012d3d662a48ac29ea73d647aa8f5f1ea53d8e2268a7c9ec308dc2cd423382e608cc0ee4f5f8032005c0ee809102293d56043808503ba008c08a4f539eaa129c1e48f5306a601627aec5e30c3d298e2298455088e298a7adc2a902113d4e1d38f55094e0f241d5835d1ea607e41cc85a09eb3129c16782bf1ea13d5625383a700f23d52754cea90ad93d5e0e58111012d3d561008f5380d63d4c7a8cf510c213cde79b84cb09ae2c8a7a9c235027a025a715c5fd0afa13b47154d439a8617c27a8c5b90c3d3d1e11b859c9e6f2c842678b769e5b0aa45ac466f813619ba6a7c1251a9d202e2a1880a9b67026c6d943c197b60f02760c31d1d810c162a583049baf04fc6eb4129844a04a233dc3e90cf53c062e48f3685b7176416d4dab80ca36aa017c02f1e0120062be88008fcb129c3f24f21813e01c2741c22f1d05043605d810c9e2b00b403741c78442071a3a9c0a30ea50936050824c8e9b088c3a64bf789522fda75dc3cd1e5939ce09f8f149ca302ac7904dd58afa39ca6bbc4a11ca11d1e026874699b302bc6bb4cc7859a331a063c13f018d210601c8eba907f04fc6ea45718ae233623eecf5100ba01843ee883f1e8e21026f6c05d00c21eac3bf8ded0f453d463ee8189107d3d3e02f80611be13d361f58237012d0e2e1f3838a9e9717141614f49831207ca703c45f09bd37b66f681891c0e1d027a3c1f30d1a37b27a2c26b052d3d0e39385149e830b942474f3f8a8e06142c08e529e7b08b40d84f3b8e4a1a0279cc023002e066279bc2c505960b3c66c4ee181563b826b3c1b10476359a79ac16b035d3cce2e5829a8353059c0d442db88960fe422140c7818e0b6a6d5c0a71b553cc620484949e5f04fc7244073813e0f4c0394f2d863a0e8a66bc17319ad3cae01b837f0a1e0d02197c32f05f13ca627f83ad0ae93c9e7938183030e21ca793c8490312216a792c1d104153c8e11681ac9e4307ec78fc04500f9202e2eb84eb101617b278ec26119313c6e27585430bda1d64392874b0c06144a0d3c537034d3c6625684309e2f127c1fd84229b6700b46d94f158922045a789c12101423472788c1930a553c3e20985cc9e1b12ac2734f0b825e3c2621f80de9c2f129c1e247098bb211043848e169e0f00b404d80709e0b00b4068466781a219543334da5805a026c6d24f038a4a3ba62e38430870f17ac77483869e0307a40374eff8ebe17c277ec7630be13bee2ec85ee8c6f18dc2114ef98bda340c13d451b8b02062413f8bd10a351a6610f86989def178c2fa4ef58242053a779cd150f15362e3718d8a9d5b3ab469f4ef18b5209ea777c69f0f153bb636c86d71972192c00480de9dd713b42be85149dd31b843b04ee78d3e09fa772c12116fd3b8e1d785749dc3081c12e4edf8c321662742c1271d093b763ac8edb8d3e09e276cc1871a7936960388da501a13b5e1fc8cfc9dab179415185f69da7178c2fb4ed1854e32926cbc2611b2d3b3e3b382789d9b2f4413c4ecb85aa33aa764c2df059a0c52321c5dd0c8633f2763c5c70b9605f2762c2cf05893b0e18d837306c1069e11381a69d830f341d1833f0d9a1b9a687c3e906cd123e2f3861c85b7123c6874131826208a416d4ebf815201f275ec3330b9906a610f81a88eef049c05d87769d77029c02c4e558ea238be39f8564979737746554bc98e721a725e1c2cd1ca92cae5e48bcb08762f0a405c7590e4a144a403c2cd0c2120162eb85ea88cb11943574801867a1ffe27685128ff7179c172861e8feb04dc73345b18b62107428c47e5875e0f1a0e6c4f9039a15da3eac4f30ac91ee62c08185048a07d23d6cc2f1872158c6214305834231020f3cd57032f079c0cb880d0fca1f54595878110021fec18287590e4217f474e880a860b128424e87f517b61ffa0cbc1e70faa1f941828015003e38bc2f185f7100e155c40281970f7206140d08bf283cf079c3d687b09d7307a45db47ad8bc60c142fc8469060a1eb42fb806b00ca008400a855706ba0f0a717c08d003e06ca1e0c4a700d601947178395078138be0358065004200542ab835d078d1eb62ae85f68f4b09d42e6478788de17e23c0c4ab1ae5079e6b981e709561e7a3a4c74903db1bfc21141e78f021e1c0f38bdb0c021e6c24e81ed0c121a9c3d687a5031234f23d6cbdb0f36127430081ed0e421d6430486a7095a176c69f85ef0196111422c8e2f0f2107b603580690afe16043d68da70f49079e18287870bb6180403280690f2a128422a85ef0eb21a7c3908d3d03da079c5db4eb7898a188275ac58305aa18725fdc4a317f50c161828d570f013ac613d8ead8d4e1d8c2f74d638b061872602c065002a01a400f8199042130060328069041d2fde22f842a97e314545e8c7290d451e2e130827a860b0c143c547fb9916113c3fd4b2b80d601a42bf85811016369c402484799be34f23e4c1891929))) (q (q (ReplayFast.packedGroup 6 0x1d063af87350a711a4e2538e3d1f3e1d0443b88f511f222342c0818909d63ecc35187290d26145428c85450a860cdc4618fcd11f91d062538fdf0b06122c71e839f0bfa3fa42be84ed0aca1cf4393874110ce22c443e81890bbe098472a8dd508321d0a3a0c57d09da15943a086c70e7a1c9c3ad8e5509423fac4388f8f09c63d740a48dfe9fd706243464f8f90ea21e443185df1f1d3fa62fe887311e622242bf84f30bbe09847f3c5650e7a1cfc66f87430ea2106c13d4d3b8bae34ea7f2c2611fc73d9c2b24fe184c2177c3194e2f9c5e1e2a7efc6210c36170c2dc8e0509293876296852706b638727eec2d519fd3f6e7b9859c9fb31ca479f89369faf2f4413f4d599ab216827e8c4a71fa13f561528e4a9fa7112c22b8a5a9fa30d4c7e7cd3907913f366e583c9047e01b40fa4fcb8bca3f1276ecedd19151a36276857d1baa145419b8541079216642d0806d0b0608fc2b2868d03e90c0e0a483029f93115c6454fc78a9e20027e2c2a50bed3f0e2f1861a9f8317f472a874f0b06337c30d85e313a63ed44c54fbf831209e27dec5df0a863512717ce2f0d45122e166848a9f77175c7c74fb988aa37a27dbc15b09c13ed60c48fb384c209e275ec3311d793ec62ab85989f5f0b346af4fad889611545504333804e006c1994f11812a02247884fab8b7a184271fce3f0c113ea6166826b05ba0b12788c25d13f10cce19983251e213e7e167814709363d443da8e0f0b7a16e424a861b057e3e7a7d2c2611f4909f65e8827c9f4f150c4024fa582fe09e27d1c411022612527d0c1871ca53e6e22588d889170b7c7a8861f09163e4e2e28cc69f1f150c2f64e3d85de109e2f3861e876f38f4213432f865e2b120a3c2cf028e3e3c7c98f9b07760edc10782111f42024c1da83331f453e860a382cf1f263e6c1db83bb041e08447d28f9f1f4216627d2c2c30b923e8e2928fa18ab232827cfc06b07ca08f47304f93828e3e3c167806b1f360eec1088f39059e3d2c1798f93022e371c2e282c89e973d2c30f4f9d8afa1c827cdcf9b059e051c7ce813d1f3d3e761678f9d05853e6e16781471f363e7e1648f9d8b7e383a7cdc2cf1f1e045c012830507693e466b68f91031e082a7ccc5fd1f2f13b42be8f95996e145276ec2611db93e4e6b68e61047a16727c8cd6d005201ec1074f8f859e129c1d3814700d61ed47a882f11cc139562fe84ed0afa3952730cd6d1cc2025a7c3c0851f0d3e3604483b49f1715542a489509f1307e42ce4d039a0617c27c3c117011200941da4f81864a3e027c2c2d11abd3e0e39e87270ffd3e06234842a9eff11642288aa49efb12b42e98e0e9ef7119c3574f578226073c2568f57005201e41ac83c89ef30b3c0e58dc70c3e0ed415d82f306620ccc19285cd1ce2182c03c83c89eef032c13d4f73847e0c0a36dc57d0db50cbe2238aaa83fb35b42ce414783fa051c1974d938bfa13cc2eb874b1b253d962558f64865f3d4c310823503ba009c1da80931bea0cba7a9c3e5046e3d4a7b8c3b506660c942924f5383ba009c1da4ef18896115c5304ee788962a92754c2610ece1e2a715c2991c4704ec06181169be33b742f84d938eb217b26c0c7210e9e1d6466f8ef10bd928162758f1c8feb23f422a85ef0eb21c4c3fa4a038d3a09e23fac8e7190223720a3c1fd073e280c0a383e50fea12ac1db859d0b3207dc2a08a051b01293e2278459149d362e77387589b0308fc0e18dc70c4217042ea85e71d220b5429582a91b1638ac47588d911c6216c4798d811111362e45982ff0d8a1d6c2f688fc9b0312c40d08c3e9447133c6c54a058bc6371a3fac2cf060b281c6e3414780d60c140a38d6d05e628120a3c30503fa0ed41998331028e17442ce87f50b8a18547624147839e07f41da801b0332051a3fac5cd0576187a3dac2f31ea1051e18282cf04260eec03581cb00f2025c167821300f2051c3fa8f50828f1ed417981468f6b0b3c0a08f50860b07f41da832506660cc4501839f05820afc3da81fb03ee3d7429583c90c1617341828a229a8f15446c04305838618842f38e910b2e0aa471588f710b623cc18288889a6f0c0c6a385ec944718842f38f3d0b2e0aa447e885f111a0c1447c47b583fa0ed40128117010a006c1928333039e0b3c51182131a6e1ed42924d37876a33c600d819894470afc16783bb1ea1281e2dc86109407073c167825713f20ed40128a030b3a364c502cec50b8a187a501c2bf022e04cc18a49f987ca167235bc3f91c4518de6f88cf11a7907f62538f53092a0fdc2de85c30b8e3dc431b84a7074e0e7c0e186110c3e186c0fe82d50b063dcc4688e2b140e14ac293833706a615042ab8a0313f2367c35b873f0ada13cc46749f9940a28244fc8a0b0bba11641af8386940717f45018a7f14f6098c6cf85d7141b13cc69b4a078bfa281c5068f7715191bde2ab85268c6f3d4c37b86368ad71d0c39e856a941f05b429546f79ee2129c24a85c70b8616f41fb83a7073e070c308861f0c3607f416a85831ee63aa42958527066e0d4c2a08557141e1bdc223844b089229aa37bc4230dfa1bdc37f873f0d621d842b68d9f0b4a13cc2f58a22941f283c2118a6311ad283e37e86f70e7e1ac42b68d9f09e6283a754ce2b141a17f444e8f7711e528365068aa91b3e13cc7544f7784c6367c27985dd1a6d) (ReplayFast.packedGroup 6 0x223a3edc111059e3d5c7c847d59bd21d3c2d48f688f93051c20484a5092a03ec1ab8431019610ac22285d309a21df6702861e89a317042ea8e290bde05fc6c544c980da329a07dc1470f9203ec264860711ee0e7c252840910f20624276877d0aca134439e477d894a24ca264c147126e1322268ccdf0e4e2002264c1470f9203ec1cf89a70afe12942fe87690e723f7c56685830fa903ee3e489b50c0e051c6f68409094a3dec155839f0fba1df43ac87db141e111426884d3099238ec5f780fb18c1283e7dd85f10a9e23023bec4ed094a1024392869f0e76283c36d8565030206240c582230efa21a46a9854f0d0e1ffc19b8339086218a4065826704f51f7620484a51ef622fc46c8fdf0bb223cc2c1874189e61d023edc7dd09be1f244da8147081212941cf82ab0c0e3dec3ee842b066e38ec0658a3103121f6c4bc8451131d1f7622284630fb71f743ed8189141e1d642f88fa70a9e299a507c4a50812283a3edc4ed094a10243ed89790a9e17c43ac87250d3e1cec28a85130db615940c0818b066e0ce411184311aa6032c343827b04ce18a251bc4511541252e0c1894a94633f5c6ea4a0f8e4a1a7c400cdd5100209fa4fcc739126615924dac7c9028e274420484a51ef617f43a78cdf0eb61c9c4b789b5088a10ac19b8f271ba925be45f896f088a116426f88ea93a315f42bf8872926f12941cf8936936b3eec6948c8892df37a464485d71a5124de72a89338b063f7a400c337019610c23e4cf7d028d0c1602384308607113c53e4147828e234418183050f923f9440087c9060a051c18189d11be20e7c3da85831eba0b542fe8e5514622614499857f048a326a3dacf110f691f267ec830590020c12349ca0f03b10c160a383030d2628dc7a881471c7a26d451984f30bb628c42be8543060a1f244b7469386063d440a38303060a38f43498d370956138c49b83e51b8e27e431085d5047e0b545638d97152206244c54d379c7a0e7c69b8a8515222a2c2be849d1f8134de71e8693073e176c56385831bd634dc7c74df1919212744654d37893639544664ac78c421ed416a83e513f2166411f85410c6b18d42f64ab384d60b2a556c57d1cea1ffa3fac3ff14fd051e18188011ea2051c4008e3d0fea3d7416a8305116621dc4468f2710be09146cb47f5828e200418183050fea12ac2718149126e0f946e389f90b32175411f8541116634dc47e47f5860638f40a38305156623d43fa8ad113ea2b044d484eb0bbe17fc1fd85811e391fd61818147060a1fd44f4c5d70bb22ab23fac7f511e926862c087208feb38f41cf8ab30fea239c56389a113d217fc2c08fbc828f051c400c303060a37c20a3c303028e12ac1828fec83db0cf440081ed0e5539861fc8a9e828f0c0c73081471ea30c1434641478ba2201c24d8303028e37c2730c303060a37c47888e3d073e1ed42c18fe31caa3fa23dac3b5064a009c03586210c360bc417985c503b2025c7c3859d059202ac30783c8860b0c0c03582cf1fa2383c1828f510f6a16e41788f791cc137c616682df0c423d2c1f285931be20ed265bccb70ffd3fb62718f11126d283e27e8a0e9fd71a9c6434ab3893e12845594fe586660ed41f28fb09fc7127c25088e09fb3173c7078fd18936051a7e6c4ab1c1d28d643c8a3511ed24de1da89371bb93f2639386c49f3f175c6f44e1584c21d2c70a4df1804e0762549c45513c9274678889d0946b06247cc49d189560ed46ee893709c5256e1f28598926f006c75f47338956137a346c3331e220ed2245c01903550c0e0358f9f0756129c7d18e3d09163f7c2c183030d1a3f443998989146a2a4c4e88a5714fa098449b8fc9152d24de2a484511be2060c49b47339c7a256c4358733119d3f262ab8f5d1c3a168416a817f047e365a399c57f00d60e7c27985df0aca1cf466f87331f6605fc0c18e1d0a8214e4492835f12591d061af854908a21d024adc39f12b6273c4e389bb0afe13cc2ee835f0aca1cf439985390a9a2432346c3031c7a3e7c3468989151e2a4c4e881891f663f64351468d894e3f7c2c18e3d073e17f47e48f5d1abe0adc24a83f71f9a09847f2857f0d1a2a342798fe29fcf178c6794fe58bfa26144c3857d09da3f8e2ef8fe29f9b0e7c4ad868d13993f261cf8deb1f1f1a344664dff8b86187a346c57f09da06242b28e410d1937ae4c2898b130e15f42768fbb1bd61592349c9d312b627344e785430afe13b40c485d719290c0e2538e3d1f460eac7cf806b0d263f4418188dd10ee23e444688c30bc209842248dff11fa155c7ae8e1d05aa05fc7d9869d0d520a1c0d0885e9bff09842a48df10306217a181c4a71fbe160c2458e3d073e17f418188a910ce22c443e83f90bc215fc2798fe4860717f425385d10c223f7c2c18e3d1f460e9c1d5806b073e37fc2bf83030aae3d7477b82d5056e111424a83f70b8e149c292817f066e168411f8e8309c63a546cb85698942221a181c57f1f1e098418188fb09e6177c7e6430384c215fc2fe85db1f9a13cc46088db08923f246f487590ec6128434f873b0d8e23b47d9856909c607841814fcd8bfa3f9a7c7c88f1106222c43f85d708ae1524279835f0e831d042f7472f8e5e1d5a6ffc5fd10ea218c434886d09e6177c1af826107f237fc31988790d3a155c7d9817f1c3937fe2ef8fc90a92)) (q (ReplayFast.packedGroup 6 0x9541278096989f128c62750478956138a822c2df062a095467150438bc6186c11e8f5ca08312fc2714e0d847a3832705c5911c1540fe1d38492a07b12f46e3503b862239fe1188e7ea0730ba417380969f6f057418a4f1188c63eda627c4b909c52efe1668f108493313c60a8bbf049230f281bc06500d60f1a81ac06700d61262629c4fb069e14924ddc9bb18a540ce27e818f0a4d406610882130a56094427e84f903b93ae6108821304a20772624c58f205e16720f8c1c503e128a680c844b08ae28a25e4c1c520462f242b34c47869e102c2184bff80ce01a41644bbd988e3ae45fc46bd80d61af25dcc14505892ec65d88c49177a07946044bb1976207840f48bb897632ec40f18bfea063020c046825ca0530254814502f845608c42bb502d838a0aba815c04b0a49346e0488d1aa053022412e502186660ed2790c0311e41064e2e4816f0325378e0e286368d7f008c6f146bd864a00a22c4c5890d7e1af2004c0df00121b8a758c0b501bd294612b821293bf3ac44ef49bb94a211644dd46a18d4209e219ac5cb0b920cd2730c2390359271627c8e210af605b481049c187560efa3fac7f51cc22a124ddc9bb138211544e250278306409612281ee837b060c0de5023830634f2810c57b0b1e075a136c26d04de00a27c7c23b0359314e7c789d297db314c62782fd17d9407e13a8326a03b11c42fa4ac9929e06845644d9785ae365a80dc6150b9937766ee8caa9de33bc452b845114f9406651384511459405e19e8cb6866b0cd47a8501589da1592809c23f0b413fde7fb81f49bbb0f8c6ee4d0788de341a808c2f1201f164c30e500d897a18823fac3fb0fe939d61788e750585402e1d5802884fb062413e8dd4a013337418c4147828e1452803c351077d40161a58430a007028c3124eff9dfe1452766cecd1ba927e617785e713f1324e2be8c929bcf113c6f350018b0215f44d44fff8a8634647294f83814a0fba77fc7291dfd3abe7c18ffa9c2b176c70a49898b0215f44c44c938bd6324c75747b980da1ee24a5c94b1f6527e613589f91e893b3e1308ece9ffb3d747f284c492df061c4b7474384c217843a146e18dc21caa7fdc4ed0acd3fe60c38ff4996f17f465b4ff78d2a1cb2229c453067a3c5a7facfb317a23aba7f9c1891fe33b347574f3b9e7607027f7c5ff0bfa2ae27f6c4f313493a963a884ed1d493fa60d0853a9fcb33ac1f58f5c9fbf0f8c2624fd987ca3af41da41938a4a012c0c9455b88e2156c77b4de78bb2379a7ebc095046e3ada765c5831d953f4e1cf8337077d3f4614782c29f83008c013841299c70b7c6714fbf8b2216627dec1650c521a1c6a94fa78c461b2c1a04e038bb2380a7d1c5c50c3938662ed8e191e2d3e4e2c884c49f2317fc2fe8a829f1f27ac22989c49f0f09842ed82869ef3091417f4a519396115c4e04a4f94a2298c5278f789f033d441614a5194a22a2e7e98f8094a329dc545845114a13e065358449154d3de653f844d14b13dde1f183e51f853da616282c700d23d427abc06700d20b1a7a8c27104e600a2671c2c7058a01a42e28ce29e3b3e4c6f64f1185be0c4a76dc5ff0bfa2b02758c3ff13ad338e16f8ce3058e39d611b861c9cab17642ed89d69c7f02542624e2f858615c62b885cc9bdb0b7c30f4c6b87ee16d46354d8b8bb211446f44d37830609e2635cf77086131860b881929213061c4844a3584d60bbc1624a0584d60bbc16149e983063eca220c4410e0e1c523eac7d50b4616bc758468d992a1d642d98eda828f16a476640fb828e1f7407d44d19b1617c207dc68d01f6051c2688c61095a174c71e8e0f146a27a45588ac1141e26a45678ad113ea0ffc2f085ff0b0228124f4c8ef11ea34dc6358c8913d217bc6f487590bfe16bc34f8fbf133134de222844f08b21abc5304c6b893a239a346c14709a21ed425685d31c1e1a32268cc6b09a11df60c3827e89a3051c2528409092a044407d85d300d60e9c71e8fdf0efa383c2c9809709a210242528f7b1bda0cdc69b8acf135229d456889f5031216042a28fb31c0b2f447294d3791f223d469b88769bdb0f240558deb8abe1682268c357086210ac065844509a223f269dc44f08b2298269bc58110152b1e2c08ac6991323d42c0887681f703ec0a38c8918c134a61ff847e98c3174c2568c61076a0cc47c04c8981f631ae0a385d30812129424a85e30ef931864038e0f1e212fbe2f2846919f103ee0a387dd01f528d62e1840b0703371c1da40fb81f60e040a387b50ba612b4707868d073e283c47b8e550b0616642a08a34958f062471f4a318312061c4854a0f91e2127447449f999ae0b0a4dac2c9058a08d40ec4381828e0e043dac5d3095a201a1c0c0fb028e174c25687dd0f6a15f42768e0f070227e424e886f136a23924fcc87111da26d60c48d3a92df06244814937893a215a3dac14701f61f7425685fd0ba638f4707868d13a2238c47588f31112127427985d71e3a1d3c6f483f719be1d6c22286af12dd0e0e22c8a5c87030e7c72a85830f690dee1c1838106f631aa499c5c905851f762568e088fb7324c2f547c981961e2a07dc1470812129424a83a707561f2407d8fa300d61f6c3ee84a50bfa0e7c43c88fb0afe13cc4fc87689003179c2e647dd881212941ab843101960e7c47d84f30c0e3f7c71e85831c5e) (ReplayFast.packedGroup 6 0x183c2e584988f2b1e5425087810f3d438622f84e6a1bf12b41ab90369d673acc3bd50dd80d601941a983c2a1b70714752501d844218b2423c2cd17fd1dee3bd87b08f5315fc0f888470d211dee2f18541203a1dea3c8c69f1f651dee3bd87a90a9a1e42046c08d0116065c17c50d9970a143c5c850d79dee43560838ed2a1a701a403390d185de2aca866c06b00d215ea862c6d706c5430e0f390b780d2019c16682c6a16311c477b50a18c1e0d4c2ac83c90a5a34bc2d04f898b163e24833508b99660f12807c027004a09d2805c4090862035479780d320153fe625683571dd13db62be8ff89e371ffc556872d0b523db2782c89b094222526efc025081e377c84584928fb71f6c3ff4d9991a612844784d878c0e2dd62a890b096d312844664b258052044c7b44b1f89fa063c7144a8b83f634e220bc5bf0c1a01a40328bff041e065a009c417002642dc2e98b1f164a2a2c056841f16ae29dc265900f16b52d8e09b861e9667009c1b64b258206004a58fc417163505a60b1816904f12c6e2e785d3149d2c5e5aa8a7d879e0fba329ca91030e24e220bd0b72186194c20f8417218a3c6c46d46538026430c222815902a642dc2e885bb0ba629e440e86530d1a15f453e87331892025c1f183eb0ae92c1e2ed8d151f652a2e5a9839916b9298e0258d9906b920660c388608cc3198449e470f8b6609e2009d0b7088a182c009841f0e1e20642738b7509ae235a40cd0b70026107c387881907322d4c5b180f3160e412c090865f0ce2365240cc4450c16139c2e78a6315151c3e222860b0b9e174c5928b1b0732139c52740138026194e2e885d3125a061c53c4013a19a42dc0098819165a03cc58080b52096197433186530e1e2c5c4208f0515b12c5e1b7845b09ae2cca40cd0b7162a0dbc40c8b5d01e62c4482586630e1e116c26b8b7490332c542e8803d033205b40b08195219e206258ac5d1007a06640b681950c1a2104650820e90330dbc1cc881901e62d4c5ab8b5509ae0f3c22d8ec30da61c2a40cc5d31032206c53b84d716c62da45858035063602d46c390a0802717442e785d316322c9458a80f3032a00f457f8b1f0332013405a816102da2c5c03090cf163a293c1cc8b1b006a076c18d8012a19f18341c98cd91082083a866c4452197182c2734a878ba2174c5438187126143262c090b29e3713ac2eb85ed1e361d6413b87250a2d346668c8512a18f18f47834f3780f2084a5b9c4451e6e2dcc58f4cbf8c1616f465f8e59002212625b9c4cd09ae2dca860c5d10b9e430447b4eb1825a3ac2753c4eb1d4d43162e888d8996f15f465b50c38b9e237a860c5d10ba63eb67d688cca17f173c3d850bd8c1638b285dce7f0b3142de85b88550ba2173c85c8aab0a8e2aba85cc541088a182c2e884550aa22a844178e2d8b4238b427350b78b9e174c53f85d10ba629e42a8892ca0770564273500f8b7204e40af903b05ce403a81dc13902be42d42dc809707d640ec30e506d806a41b285ac60b0b7a023c81ad035098940ee185859c96db10ec21c8b6c9fd3098c159c1c505653c762ef8fe898ab162c2cc4bd7a0fa3cf42cd468398822f5c1428c54837b1a0c0de4bbf827204cc78e448d85be3f947ae8ceb059a40ec5df4331866212341da4d03819634fc2228d029e5f377c7978492a167062434650b1830e1a32857c4ad06ae10aa73fc3eb1cfd2ee609f8bb8a15b129c249505d8342417283ad07505ca123c18b81571c1542ae2e984a50c2142a6307820e9c33115470c50a7809210aa672cccd07f23392852c1d1058e0b0c2e480c51ce615ea851c0bf01821252850c43b2095427e09180a30ca1427611b81dca137177c0d0904ea13340e430f5097895a10ca84ac1870306258a849c03d18c102ee05d80de9a0b12a46825091860e1842847c43b08b542362ed85d9137942262549088856309a4158508b827e0452844c46309cd2e8e030805f1745407e0138025203d421e36886449b2b028c6ca50859e7203a23aac88710b2068447643e195862a3422a8acc80230f84195836c8017002c1b1800d00221d526c1c3771b05420e026804f051542061d78ddea0ff128c25c8494a0fb08ec0d8468d8d1a051e2d281468d1b1a342f644d98962136283dc3cd07dd41e6025819a9c0f12a47035077895a0f2237ac6f50a7141d60a882e3062d41ce3538d3ca02b13b4394873f202a14526b0c2d11ac11af602586bc98bb14dc2988c5c80271b7400950719a1a06ba0edc3cf08763b0a0ebc3d506420d820bdc1db03ae05ec2ba506f818639ca836c31b06e641ae20f833e8a7f13e42bb443d8a7e10f414550698b16166a833c58b0aed3cc62528f30a0cb11a4652443d887a18ca831c2d720bd19f61ee81630cf9418678e8117094e16e4403505f84c60ac282ec269050d416e1aa8e34a0b305fc26850578c0241561318632a0a71a7c30082630c661c8424d8c6aa0a30e54218504f84d20b5c14350159fc605fc0e1820aa00f095c2d04e218b1638826fbc2cf1bed3ba6774852a9ff715f480a4fe38afa3fea7a9c4ad200d37c67f18df09e4b15cc7a947ff8afa1ffa6d5c1451b5502761678f24805f02740174f1581363c52721c4a51c8541362f282a50f0d18b6026862c9ddb0134776467d8a6e19f40d3504b82423ac2742c05f1d09412601e8cf4849f)))) (q (q (ReplayFast.packedGroup 6 0x2cb46bd806102ca038c0198a8701ea0e441cb8b0506522d5c5aa8b53009a048405a8b5101460f3c18d82210e3900ae02a80ff0056089c02a8107038e18343278c8303562c145968af104222d240b0804d016a1d1c019884100c219741c883970c4e2d5418d8b528c9f00ac1138055020e071c30585b90b7e096414c8329007216ee01f83c88653041c0a4860b00b235ec1c8839707361664596832916ba16ec5ab84cf16b516ee2e88b0516aa2d4c5ad843f1b090ca614e81452169089e01e8226838f03d402ac1490c16139c0e3802b065203ac5ac8b1b00aa089c09443298292071c00e85d3053604220e3c0fd0056095c2e782a90522071c57b81490651071e07e85cf04ae00ac154828f052205240ef8347161a19f45b08121016a1d1c0fd8205108219743318b4b166a0dbc34286f302ca071c5898b7101461d4c80e8b6f16ed0d1e07e82570b9e0aa414883298c16173c2e984e7149e01541138661036f06dc0d4c3e90351089e2e88d7e83532ccc7c7402b8b7216fc2e7825703be00ac0d48b4116720aa407e80f3053e2bb458180131bb610ec21c8adb167a2d0c4208dab036f0e4c2cc41a9820e2ce2015c02b01d603cc57881490056095c07a90cb01e609445ac823f03be038c5968d4b03ee2b745a4809b1e2a00b419490c10c7e19e468b81a90a8e3cec775402b83be06dc0158227020e2c146ed80ff020e2bc2113c10715b900ae01581b7003a095c0ef8227068e193c2dd8adf1612376c57945bb814601cc37786ed0cbe18f456b80e1824210ec07043478ba60a6e01d80d6844f16e42df8a870cfa03f414d4073879e360a015c5bf0b72095c2e781b7068e0aa414f80fd020e077c33e81490c16173c2e984e70c9e135c0158ae70026232c22588f08057135c05181490c16139c02781df02421d3456a85bb0b2e336457e802b044e01ca2ddc1490c16139c12c81df0b322bec3bd829d0b751d362e8825903be038c6ed801315b210e4750864d15ca0e4c0a28cae8cfb2b8c5868ddb15ed193e5708af51bb62c2a2ddc5bb016a376c6a78ae48b772bec57c84390ea90d1e305825903be2b745828ddb15e200ec02c838f079106de0db85bf0b7608140fd817d003a0194305803910820e3c014832b077d06de32785bf0b7608140fd817d003a095c0db8065007221040838029068e0e720dbc5b90b7e0a6c876894d165a06dc48a464f840a07ec0a4859716f6193c2cb820503f621041cd8dd10e9a0dbc33e464f8c9e1d3601c90ce8c9f2d340a4860b0ba2173c2af8d7b01fa0e6c330864e8c5b02d4316464f809e2d2c5b58b71161a01843a683cf014604843274b7b8b2e08140fd860b00722104867839b1ba20dbc6bd8b7b0cfa03f43304b4d843e089c5a6501d80c2407285ec43b002542e602080d69e5b22fc751c55110a1158e83d85630dda1b941d24b6f879604fc5874b5f8a662c9a56bcae71e2a2b5a587c5d10c1a09646b68d6f00ca3a8a543c5cf1e5904a65968af101c719ec009401d8ba23ce400b801d0046182c12c825104ae01641b781290b2e33641cd8dd1035a038c6b683cb150e19f40768d7b16322d5c5968b5909ae19ec46b4a878ba23ce4059860b0b9e0aa407e810301e60a046bd866116e22dac5868b7b16822c8429b8227014604843d3862c8cc3198433d8b0108762cc233dc5d10b9e19ec543844b158a061c4a7467b8ba2173c2e98447089e194a330c5d100262bac57a8ae909ae1982071c5d11e7216e42df85cf0b7a038c33e82a901fa19ec14f467d8ba22cb45a98b5f16b22c145aa8b39063610ec29b867d030e2aa253bc43b086e2c3a3aac5cf0ba629dc49e90b9154d19ee09e80c88253095c12882590b32007401185b90b7e06b409490ed01ca0a7c14d8b11053a03f40838b7d15f62de41f0c439002504a61288023035a16642e88f39004a0f840948b270a660db4598412987c2094401181ad04ae16e42df867b129a04a40728107053504a612b8251004606b41f082590cf625342cc801d0b7216fc85e8755053e0a6c14e80fd16da14cc5818b4115da04a40094b6d96122dac5798b6d002525362e782a916aa14cc59c467b8cf616621f0c599004a0f841b6c3e906d90f862e88f39129a0f840838b2c87c3174479c894d1662094401181ad003a173c2e990bd166a0f843aa8b0108762dba4a6c259003a43c485e894ca1e3005c02c85d1072e041c07a80ff21e22d4c5ad8b0516aa143c21f8aa8929b094401181ad04b2173c2e9875521e62dac4a68b3c8eab039407980ed16322ce45ab8b5909ae1d52879d0f30b9e174c5b7812916062c344a6c1b7126a253422a89548253166400e843f08762ddc5a08caf053a04fc0b181b716c204a45894b6f955e154449f4b47968e14c42998b6e968f2d1c2978b3ca1e717442e785d312a20f840db8b4094bb112c52e50f1803a16fc2de8caf028604fc06443ef9a9a0fba877c0e7053d43b62e782a916b9347668e8eed21d7003c1b050e9998604f416150e782a61392767c15309c13ace0c9819498ef1284429482d818a045240ac0af0f9700fc02c437f86fe31da3bdc82d0f961dec2aa882d1d66437440a482d8ef6152c759854921ba1ef2410c4ed0bb63b3a40ec81d08961154416481d903a113c41050e580d6019470b50e387f2112c212479f80d601a403382c70596) (q (ReplayFast.packedGroup 6 0xd1c5c184d70cc105ce090843b051d058e1e783710eb903be5c98b8701de2e140b98163173d03be10c8051026a0f2c0448329173e0f941f58b951736018c190871d01de002c32585330dae2e741b084371b9a2e623a3c4f90a55089e19182268cff02241b340e181ba06e4070466f83ba3b140ec46519d8a335c165412f8c3617042ba40ef825e04945bf80ef170514a60928a8681672e4c1b785290a5e14dc5ce8b8707363a345cc8b8501661d4a294cb9306360f3c1b7836386c61b5c3778752899b2e445c9831b079e0144035836f026a03741f184cd173e0d1c5c180af120a35a46b7822f170e2e245c78537024643143a344cd87c603741c6c23112090d961e683ec855b0fa406e8231120a00543bd8cd91739069e031838c82c72e5c3278135170e2e4c0b181a70cfe1bcc1a38ad6851f3bb41b0425d9b4206de19583230785047606e8215043a03864828b8a81bb03741b78b97010a2e340838b990f960df45c840dd972e04741e68b9501c22e4c06e8b9902830e4465940dd836e2e1c5cb811d07a22e6c0a28b8f02862dfc09c8b83027e349c09a84d701ba3674331411d972e047409ac0a306c904760708b93172e0d1c5c1814107260e3c1c88b9d17222e6426b813501c22e4c0088b97036e2e1c027811d01222e5418e83ed0dde1bb437586cd0dca1b8c79583a5043e08645c2856117122e2c0b681f703b105060708b9301260daa09ac0630cdd03860708b7f028203d409a416586e236da09acb9701c22dfc09a8b8302862e6c2678b9909ca0ddc21b8a5a82832e5c0708b7f02762e0402f811d036e2e1c02781351706028c0a08b8f044a050c5cd836f150d03863278365172e028c0b281b7170e038412e828e85233a240ee428f850a2e3a146c0a106c9097608e8141027a05145bf8d271e122e6a0dbc1b7052214a20dbc62704ba06dc56c425d868e04245cc8b7f170609745c9843b051a2e6c26690e712790a36294828d051e0974748813f17022e3c1568b888a53097404881b3190605d40db8b89172614a45bf8b8d020e2e6421d8651028a04fc5c78b81055b0b2c156891a8ca309746418091036605d40db8b930a522dfc5c68107173210ec1a38b8317361334272893c8a532e240a0813b028603d45c78b8105962e6c5cc82ad086e246a12ec74d068e2e0c04280911d0e06b40d88b850032009c1408059129a2e740dd8b8d1716041c150825d173214a45c98651172d25361a38b830736327c4a68b9917222e4c5cb80e11976076a56cc09103592b5e0398b828ca3028c070816580e61bcc33140e9879a0c741d240b3806e0c6c05183cf00a21bbc37986d703b63b0c5bf843717363a440a18b8900c2059411186290ca202cc14980e895ab00640d642938242048c5bf8293171d2a1e1e88c9c942f02bc1c985a080131bbc375865f001125361c98e5d06cd245600a806b01061dec5ca8b9d00b22e5c1c985871725241605780968eab048c10d86e28e8f0184110864a81df03bc5c6466f80222e522c3c71d0b0e1d1c5c5458781460c841e680af0cde2e6c2c381230242047c5c78b7f170203d40338b99053a360c5cf86ef0dae0d8c29b8e5905262e1a2c3c0a306420f342c383630dae1bbc83d45878c9e028c1908051079a018c6c186ed0dd61b9437183a50b0e165c5cf466f81460f3426783ed0dde1b5c0eb843f086e19ba3a3c74702421d3614d8b7e8e8f19f40288063079a028c37186eb0c4e028c0398b988cfb085410b821917123a3c5c3417384320f3c02880a507d60f945cd8b9500c605cc5c18125099e1b8c375867d0e3b0ddc327467d879e0fb2337cb7f0cc303d45cc417380c60f3c028866f0cc21b5c325812f0cf9007e0b9816b041a007c0578fbf1ad11a161f485988a5305cc0b5820d1af21a120dbc16b00322e1429481b700b11a160d485988a5305dc0b98b8902fe02240578b8b041a07843428393071e2e7429490d903762412342c02706cd19860eb86610cfb03b45bf46618876198233ac0a507e519be1bb8661820a2e62148c2911719122e24580588cbb170c30d433187c60cc21eec38f0f950d965c1834782062e32194c53707ba02945c6810702062e645c1807306ee1bbc36b836306ca0c841948437172a0d1c5cd464f9732189e0838b8c871b32cc5ca43478242047c5c0906f16fd0ca6006821d014a0f3c0288624853703cc5c64227871a343a0e3cf791cae34da0d5ce4908590586705859c81c717f40714129859e43a2071c5ff0c02285a015c55f0b31007600e85cf04ae04a41548b1900560414543402b84ae173c09482a9003a2c640768b0500562bc4009843b08722d545ad813901c504a6015801d0b7216fc0948103020e03cc5748b2115fe0d1c009843b08720a7c58e8b23028a038a094c01d163204a40828b58825300ac578801d1632004c076801d163216e42df8b05053210ec21c813716aa2d6c071c3e7161d015659a8b01166242f4575402b803a03f407c8b18803b00742e9829b005500e66ce86748057095c2e7802b05020aa457881df00722b7478a86410ce6052430585d116ae015458280f5150e139c0948d95023a421202acf150c8a1bcc3208673005a026c2e782a90ba604843378d95098e2a1c239839106de2c5a01cc2570b9e00ac14082a915e20524305825903f6081442080391692) (ReplayFast.packedGroup 6 0x11343218cfd09d213ac38288f70d3e06ec69e4ba38b16186a1c6c60f07192e7e09f8118973b0804104852b077215ea5cdc5db1df12e661e5859c972f3a241064b95815a19325c9c5d70a9617b25c8c8e3030e215a259c8c10a962142158c2d704d2322c1808e9b0eb21d8c09280b520961acc363865f190a0ac417f867100c2085c3bb80a11e2612cc0a64b8f826e1a62416c82d19c204525c6c263030e2d72456c8a7094222b25c5c207079108861128221185d063610b818c971317142df85cb05212e1e06980d50051049e08f8126801b028c0064073814601ca5c2c3ab1bbd2e0e16790a483e315fc0f84b8187a63e0a5a4c09116912bd62548af482cb0f3c0b2448b815e122a5bfc4ad20092dee12b8d5496df1294708413b80ba2e8a08dc13b02352d762be8ff096b715fc7f94b4d8afa3fd25a5c5811e912d261738fd69383129c4e04a5185a229425a1c4ab1af52cf62be8eae96670b346714b238a9e3e2a58ec195033205b4854432989220ca258dc04719e9049e04d814c8177049c05d4b1782a20c5a589c49119612c3e2e18f32847308e40d8446588ca170c6734b0b859a4112584c0d31c252c0e2ab8ed495ff096c2ac85a095fb13046e34af988ce391257ac46108590d261a4842a95e7179c51a826b05de38aa576c39f077d0116823815302b2382c30d86210b3a16e42f3822f05f2411c2558e0f01f606941e280451d7d2ba62548f1095cf13ac2a2853895cb01e46ee42ad85a20ab2571ce6519060b0a405c80b066e3eec3ac90530ead0f1e25383ab069a0f1a097c4c3025d2b8604b84c10b2a04ba4bcc213041a0b3c84e490186a638d23bed0bb0b411c06256842a850f2404380895904c21df4351869d0e6a1aa44bc85410aae25ec4be84eb0342177c78e8ecb050d25e63be86a50dfe032c77b897508de11a44bc8d7712e505f60ea817c8efb1c043e489588e03032c152904d194a25e44ba846912e635dc38086a71c9624043be897a86230c4430f4adf8bb6351256ec2df062237b20dfc681037d2b6e0c3870e95b31804134874a95af14243a5403180620cfc84380708e1f1d4430487290d4e1c3a543c58103121c9434f870f8e1e145252dc4a11f7124665ba89189447113c77d4a179b1e15ea124cbed049125365f98c0d050a2f4a48dc4eb0bba16da3f2c409075e3cbc21841a78afa405a0b9c4f9034e1d1c3f2816d008607fc0b9491586a614b23b2c5430bae34ca188c313062239fc30e475d80da078c5de4753847236e23a6c023004e38741ae471d8792129c1da83c28dd3162c7a0469b8ab237ea34cc7650c3d1a5e1eb8e6c8b571d3c2d585128cfb0b4485546798af60ee410846758bc6157a335c3af1b7d19a62c583af025d198622a8df8818f0afc06346559fee1452327c1d1059e0842320c18704c634ca313c4ad1abd163e2be8ea48b0f0b7c7f244cd8b1e36d225bc3591e310fa62d58c9487970834109860f059e3c941e2438d87920f1419283b486c70b3418943478c1e0c4a194c13f1fbd0c6e2e185cb05310ab612b831085370b3408a4293a07a0a3e81d8096851b07bc6c6827884bb0d4484b424d86aa10bc2e38e34847b195406842198cd2043a0ddc17f1c5106e60e8857a836f00a428081d5034f0ebc2bd417380fa021c66881d8829f17242e08296826b08f4740411d817e045a077c3d1013e11ec087866b1a461ba432083a3000601c2070c0a31b8903760438e868167133c25b401f889e1154516400b9a1a06b2004c173172600245ce877b068e2e0c00f8b870a6603740438089013202bc0708b8b172e02cc10c83cf06f20ca4772800a81bb05cc5c98009173a007c5c38533023a2e7c3bd8347170603740778b8b04620e345cb8097172a0f3c1bc83eb06420d8c5cd40ef970e05cc0048b9d0ef603740dc8135012e03bc5cb413580122e740dc8173172614cc08e8b9f068e2e0c11b823d17122e3c0d38698803f04745cf8009173a1dec1a38b8301ba08ec83e8e911f1e3a1c1498b8900322e140db809700b20dbc00f8347170604745cf8b9707d62e6c2678135079601840b98b9300a20fcc54386f1042e19cc5c5814f05f640a20dbc06102e62e4c0288009173a02640578b8b172e085c0f081bb079e092a0b9c11d173e05cc1f48a1706d505ce08e8b9f07d200245ce877b01ba05cc04b41a78cf21a6c1264173868e2e0c08e8b9f047a2e3c0918237171201841568b8b00122e7411d8b870372013c10a828d172e093434b86e3079a2e54195836c823b160c0048598816708641e783790a6619d437786d70cf236ba004c009173e02cc5c98393036e343a059c0b3171619f414d8b7f172e0d1c5c181350c9e00361e7812106ee10ec0b9800d1a3900260598b8b0cfa2e5c09a834717060a6c5bf8121009a0f4c08e8b930c4e2e64039843b001105ce1bb8172823b0e4c0d3839304ba2e5c09a83d305362dfc02680b3171619f41a38b830242288a059c3471706245408e8b9f01662e3208ecb97068e2e0c06e82ad071a2e4c2c38b9481670d1c5c18915023a37445c88b97068e2e0c1c98b930166161c5cd84cd172904766e88b9105362dfc0838b99023a10ec21c8b9304bb09745cd411d972e2e641be83471706135c1e9813505362dfc0908a5b09ca09745c9858706360a3c5ca83e302390e361f2838c8653))) (q (q (ReplayFast.packedGroup 6 0x373e6e784969253361c49445a79d2a169c6f44e09854e3b4a702c4b91ec9377e25c86698cd20112683c5e31a0d376e2cb90749407061c27582611fc2280a6e6c8b7112622ec45f83fb056a21441318ed911821a9c48d88b895cb1e0425f8d6d0b3a162c5728e0a971f178c7ae8b8f208d371e76c86a71235371676c8bd197a23cfa6dac2571d2536be2be8c9d118536160ee909d046a18726c1c4ab0e66139c6ee80a91d7e16dc00d8cb092ff16042be897e9aef127c45d4c9d8b1600aa283cad90a0e3c5a570d03d03f92b4e22a8d42942f42040898e1f075e0afc50b8579053a01dc70b493383a224cc0dc42b58bfa0ad446147d5894e383a15acd77056a178c2e78d830adf162c3ea42b58bfa0ad446142bd8b163b8a15ac2b5057a293c15a82bd08e635dc2c58ad31b0615bc2e087d595c237ca2b7c58b1dc6360a15acd83056a128c25c85c70b82124c2b78d84856b360c6bb84a30972162c31090671b0a0ad450343b3831222fa15ecd8308122f6c6bb83b30faa0af40dbd081022606da15ecd830812129415e90048fab360c15e8409094a0d642184605894a38ca2d5c4f920cd0ece2fe88c2857b360c25284091aee032c1d985e308d217d42158337057a150430285fd0b5e180c13d86a319be1ca42d5855714d90af62f184a508122f6c2e98c9d075e173415e84988767360c1d984a5097238221d9cdaf1b062f6c06587d5193a12942048d770766126415c857a876735dc6c18bdb01961f5464e83b2857b0af46f94dafa156360a1d9c3b3170e075483347d58c0a17f43018a7514d2298422787d49b1312e426f4d858972186a570c4a7075e15e415a861087630ec45704d838bfe22ea6bfc3290ae935e612d859c9aef180444941ab897241fc76781aa9adf019485c8029081a35561a587009a9f0afc08c4c6598b230f429b8c64982f2f9c60b84cf18252d0e0ad8b429a9b129471b4d4b879e0d825cdc261173530666078bf30a6e306256ec10b20fd2b36065843294e712a48704a6f859a0b7c7ab8adc92ab40e4188492b92562554566855314e525562a6854714dd24ae49589530a8a25525c4c2351711302660185f31811349e1ab84ad1e05348e05681050f9610ca126c467049919de33b828a82d713f40b585269a3b0b5c82e8e971725345e3ff8cfd9c823fea668c03b00b131f642083c298f7019c7af4ba98106016218cc60d063119fe1c7836883c307845d4437f86460e3c33f40dd807a334406e805886eb0dd41bf4c7598ea31ec1b88c7c825b02d40964cf5859e0b0a037c3cd07da35340374ce388be12a42194cd9881a10c2668ccd102d6167a668c55919a1335e208840f0051167e7918f8f0b3d24f62258455127904b6096901c99a300f46bf421f89ce04e426f41c981f2139a0ccc0430331059e0b3821f039132ee16781d1041d32d60348f4c826b183c6c4831902ae04d264ec4ff0a022e1a5cec55d18a90c3618685ea8edf174c3b74b8b85be2dbe16682c2961303ec5b74a0d941a21842a1885c941b151c2a888fa922331a462e8c408f63187473f861e8deb32ec05d46e19222245c22a890c8d4312ac2d083c5015616da32ec1d10a7d16de1e28f1f077d134e80089a70afe2b3a157c1871db2151c70241bb91f60abc47b88df0376234c1fc82cf1146098c30086e112350abe16888b510c2428446281bb11a60b3c45188df0c1e0abc47888fb0a9a134c2ee860104c61c44474844907f2190c257835f0b6e1bd435d85830cba2c22269c4e909e63e2447e42af85a222d446f81bb11a64284462844907f20b3c45182630c1e23ec2ee8203055e08fc0fc820707920cdc26984e909e6149c47e85970a7d134e30086330e921b0424f86a0855f080c43090a1118a23ec2a688df06be17740dd88d307f20b3c45182630c0216742c182af0dea13a42798b9d11f90abe2ce88df0bba06ec46983f9059e228c131860105a222d465583cb041a0ebc26981c311fa283415742038c1e18346b282030792148c2d046df8c1e11b471646a191d20bfc269c2d7111e0b542f384b90c3d06ee26988f7037621840c382cf1146098c35088fd1d260b3c4518ed90d461ca40c38207194e23ec19b84eb0a8e145a350c60f16ba3b342a0833717161682269c60f0c1a0d5c2698d650791134e1ab87b10c1e38a42e384d2870b42bc2e38e2883770e14850838511f623c43d882cf1146237c46286df11d20ffc25881ba870b0e1416888b5059e228c13188f710c2061c35082d505ae223c247858b11f623f42a38b5c961312bc24a810b20be418c16a8427111d1c4622683ff0962190a370c6a71db2218236fc2cf0c1e1b7a269c4310a560e2606a8b08870b23ec47882cf1146237c1c28d3f0d3a1c441c488e907fe12c464081bb073e3d4c4624389859e228c69f82630c021ec43078af9118a0e2465a86e108120b3c3078cd10afa0cdc3f288fc871323c426a84d30d461ec446f82cf0c1e0d7c1c486e191ee1b7e1ab8b1f20150e2636f854507110e1647882cf1146237c30780cb193a102471d8431088a119c19b88c519ae181c26a835711ee13ac2a283850dc2144a66bc0cb1c76119c462860f081210c419b8cd106ae23da668c7b10a8a32dc47e83af1c3e420409f8e17040201e42668578993b23c447483ff096206ec462870588ce09720ddc2630c02) (ReplayFast.packedGroup 6 0x25a669d8a6892b310242528f2e925b0d441ce49198ef61504461cd6d0b410a5e6be8296918324b42278930917f0bd404b42eb85d60bb404b4893895a2084216842b06962e1a410c4ad081610345c38359086506661058199041d205e00e8d1a902716840558ddc9023429c21647f199d2139a3f3c7fb07d63d02147c46d043e0a3a1b1c2dd06c51ef624f88e28e730b9439c477d8bfa287a3a2c2e3012d19f65b488ea8cd3384445b450787f6141a143ca5d14a506ae2be9014822b04540d58d0b050d150e6f982e90b16174c2568d7921220582143c1ab022a2fbc143451584d6050c09f8651053d0ad6711829e850f06ac08a85150ba60ad42528e0f081211a477b8541050e22fa28ac1ab022a11a477b8541056a19a428a8543117d19a60d5811508d23bdc2a082b50bc612a44bd8e9d10261f9c40b8f6d0f79150e428887f1eda230a15ac2b5022a06ac1698626856b04540d588bf056a2f6c2f18afd0a8635b425284090ba604bc5c2882d093211a47218e3b0772034c5c38b1b172d150e2618f5d027a3cc21d9c4c50d310c362c58a671f850ad615a8893118222e445d885104c60ffc6e342c58b1637cc34485c50b8235fc16241ab918a25cc0d582cd15ad06ae45f8daf12e606ac45f8115061a21a475190c8861b19f445d41ab835622fc18683b312e6150c7a085830dd20ad443488bd1186127486d454385ca1fec6ab8d610abe1df21d9ca6d035622fc15a887f10d222f424e8ac6861b246445f41ab917e25cc3f883b303561fec4088ad48357045433481ab061a09a40c482790eca1a743588a7114ca3fa42048adc861b09a40c4876514ca102425c907f0d12042c16a8744835742344df8189035611144e18543061919a62e984a9197a25dc25c8ae8876725cc1d9878115a90ece45f87f1022a174c4b984a9197a19a44ac8969056a22e41d988c307fe20824b4c97303ce0454254897315d2118c10f84bd0abe33748344959a11a0ad44de826303120ffc4e184eb1ffd19a684682b512ea25641ff897d09d6150c3348fe1088a1d5c2f5456b838a15aa3f8c1150ba625cc2548cbd117e25a40c487f113fa12e43fd89aa8fe304543f885d312e612a465e88bf08ea28044fd8ad58bce1fec81e84bf19ba37aa500c96903121ba44d5c9ab04c21d944ff49fb856a27ec4b489fd140226ac1ff8189104129b608a8a5f12e529ae2f387fb05422bf42618cdd20e9297e168876e92e725cc462497b843e2b524b9ca6b14be2b5c167897314d6297c56b82cf12f615fc64e8a6c95af1dbc08a4ad5a0220a4a334c5d904c613ac2a1866894d722fc52f8a6b1126098c2be82b5118622f40978ea3117622e422785d914460ffc1868ad70eb129ae45f8a5f022a25cc23181ab0f0229aa566c2d30c21202e27585d71015297e52f88be94d732740228a67897a2b9252fcb7510a12956169876e92ff07147f14973993a25fa408c4b910211ce62f382a106211c8e39187391fc506ae25484090355032606484b7005124a60438ca2924f098c5ad408d85ca023481c4925897e187a48dc3370a3731ac70a4287885a10ac0658287066e146a334c91b1a321a9c19b8acd1a7d07f6533844f14bd04560fe811505be42dc33487b9854e12323a6c04b0e391a5625f83c11f6e382a334c11503fa0b7c166855f0cd205446b081950d2a2ee409f85c51be62cca34ac08501220b7c85b82cd0d123d2c07d81d900321d3403e83c28cd30b3416f90b70cd2096c12b8cdd1c16187431085c50b8213041f18b6f198e045c0118e7a8cd30c540ab856f9c16166a1e0c25b19ba382c80642a385be0a8c6f643b7907e045c1398e2e83fb22dc45281fd076e22f422388b8876f0f042e7811503fa178c45f8669094e383c1db856f12fd0ede2538e11056a182434a8869076e0cdc1e487b910a119a628a86691c220ad43a7872710a2061c46085471ca514562f1858b1d3a10446f98fc305e61314044902902c10f060fe8115117e0f04250892914d50f0645c8a4f118a17641e085810afa230c43484118b1637f40e885c90b8236fc66183290c350f0615a8de885473e4c30e41fd822a07f42f1901108de12ac3c0821f052507f6462878103fa377c6bb41fd822a22fc25582b503fa16e42f38e0f10fe2b1c43441fd8f0240f40fe90470c36383430f41fd856a12e457288b910d2160470141159b9a129c0fe81150546294c44983c10b023e144b943c1924a0abc52a43b189d6061c28a90730e590a8e6e684a7117e07f408a88931b9a0ec47c2897f05460f044de8a61124e297c2a38f6c8783104446042a39daa0a8c67b8f410782376a208c5dd09d60fe415a88510a8e098c0c38d30822b22dc6e684a7117e224c6e681fd0762045470884108ed3061c7cc4411882219a62be88c288230ad43a78cdf1db2214208ac5e315fa173c25c8bfb1b12187c821811520fe103c8238b8f01e23a0c09b85a11bca17cc1e48b0f15aa0d7208ac13d022a104441643b1825e37320fec8b71b9a04bc7158893117e231470882b5118613b42be87690cd222e2097c58b1d3a0ebc1d88235025e07f2715c4b917f6411c0ac81531c1600aa334c2b507f2176482a42358b160ebc3358ee302f6170411a8df28b6312e45fd866887630254044809307610ede2c082b50e9e3a541db8727031216c2708c4a11179)) (q (ReplayFast.packedGroup 6 0x17f46f48795119a1ef425c8044819b09342ed801f096617b43ab87030ebe1cd42fe82890cfa233446c80cd050623ca144c5db19261f6c01b85ed0eb21cec71c84ed0afa1d5c35486b30d3e17f4130878b030237a470a84772106101c20084030ee9036e16c80db0511093612684b308673c9c583424d8bb6007c25985ed0ec61b1c3ac869f0a16111448a87c9095210cc12684e7073205247b985a0922b12cc285844507022452285c01f0a16174c25984ad0bb617b43ab86a90eb21a7c42d86351c1e0b5c44e450b8966176c2f687590d3e17f42be850b0fb524563b98383922a0e0c550491588a20452454c49f11551e4686f8b1f104242ba315c7350a790d5668d903120522412126c4a908c6348c273401f8966007c31585e9055222a42ed85ed0f220934225835508da1564631424d8ebe1cd43ac869f0bb628b47d9817f0eee09323c8c5db0bda1d64231869f1a163eca315c791096618aa452c973008918ae45788a5145218aa452c36f0bb617b43ac8eef0bb62ab42f687590e4a3bac01b873b1c7213b42be87570d5217f4130818115be420c3a588a9083202e42008cd28f770b3c68e47918f22007a0e4c4a908c607223c8c4b30bb612a42318b9b019610cc19b8aad115d09365138a331912248200fc01f096628ac12683558bb617ac3ab87030ebe1cd445288a9114e0a0c458424d849a12cc2ed8a2b0bd6314c3ac424d8966176c51585eb0eb2353c2598a2b095a246c457401f8bb612cc6bb8559049a007c2f58759122a05fc3c8424d8ab2119c126835520b6035407e80d31e6a318c7098c41135606843dd4d778bb612cc698801f0bd61d646a7c8ad115e34ee2fe8f9c9a63119c1c0caf90d5e3d4c2e1840b19620e02693c57d1a89347613881cf059204a408e4813902632ba533c35114ce1dba486cd871219342e0bf83848ee7176c2f687590d3e1e2c58387570d52098484180330bda1d6439d85fd09da38e455681810e9602e418f87731a69063e0c7852a93830d344e04cf7830e3eca674c913219223fa651c889109613b42be81871dfd18d62ed8fb30c6a06d47c34c9d996203ea644c4f31911322e0bf8ff8991306841af853c98a71a7c7d985150f151dde2ac89148c57176c2f587590e4a3bac2be87570bfa09840c38e6f0832248223cc777051111de2be8c8b0eae17f42ed8261083237a2203cfb5006e38e427685fd0bb609843c581811c2a420c18f80b90c5e18ac345840708ee11e47fd86db20c6088c6a9428387f2176c2798d9306be14f414182da97ef0fe46c94a6797ee37841988e068a172b7c24d850a8a372764864895c8a2b05fc0658ff88a173b7419b850b0a3512ee15090748947128c25d42ed85da1452046c2df011925ce25c8a66925725cc4954b898bae34721f4c5a307d102ce1e880b286ab15641aa4b85827a353a499c2cf12652dfe2538b84949313ec5244b6f85762e22592c40b16fd272e2fe8e008ac70f342b146558b021952320c5510c81198625086608b1f17f42c743e98c060fa23aec23f0eb91f9625387e48eab02843aa40e1824a0382059c125016503be09580ee8a271e7c59244ef9eae3e0219cc33909de144a48dc5f10eb21a7c39285fd09da246c3ff441989da2ab420c8632938f127447147a19102127c44244f7939a12844f244f585e60bc473840cf8e9e351439385a50bb2176c28989d8819b176c2f787590df21e8c3d088cd11b22dbc1fc8ccd019e033470a84f709ea3e9a4bbc9c712ee272a4e3c455089e271a5fdc0cb1a992e5e2ff85fd11cd2e56440844b11052e3e46784a111d92dbe46690e311b128862338a2086ab0d542964b6982a235821a4c467085a119c1a48b8693af176c2eb89ec8607115418149778896275a259c4b30a823efa24cc1110932125c2e58bb88933044424c44b3896615045748976963703ec24b456f8ef615046b6856e961f3efc574c91506a624042d08d2f15bb13ec38e46958c321a52547c9891bd115262eb854893df279c22a89ce8ad315a444044bb82aa12ea4b1c9ef12c615f44b249ef8afe16044f74a6d808e00a24c4c9d1191126164c489850afe2a3a498cadd18ee24c2510c3511ea63914536456b84d215aa4edc6010bfa28822a4c5d90bb6276a259c4b30a92155442e4ae59d323e1a1dbc13f076d169e2d385ad08452b76250885888af114422b8a7895af055c8044ad5812238fa563ca710bce12a44928463052529ee1b68dad0c3529261a68524927b3a4449e40e592ee29241a98a7b01c929264bb8a4901c929ee2a08ca10b4129264df85410a4a13ec7df8a7a81cb25dc2a08527149203943bd89770a8213f42cf85c90bce0a7c17b85a10b3202bc7054a7b8a821684697871c94e30bd42c9848e94db33141ce493d835a08b410548c1927a2302532c4f9120112ee25d84e2945f07641158f6085c70a8417180e781ce0a5200fc01f1476112c5174a5d86da16620c9c5c90325294e1ab8e47215d256e4ad83c294931dec2a08a1f8a5a0d3470e41938326149a500cb95021127f662983571a4e14944fdc4fd170d270e044809302bd24962f382f71249153e2a78f58937f150462a49bd88aa29ea4d5ca49089e28fa4bbc97710b6152c479497d9d223a1c10549778bd228324bac15b1af51df6300877c86370c6c005497396463cb20bdc17b0af1) (ReplayFast.packedGroup 6 0x2556102807902c1248617b88be9237040c27347238e463baa48ac129022d0ace50e8a0b088e2842134c269056507160e28e8b1d6a272a143c455050d10d621a8d428eeb3a246c244358eea3512145c43505150cbe1978a90921b24344ee85dd13e524362ef85e1155d181618882e915fa2b5c4aa43698c0a0da2477cee7151123ae5588acb088e2a5a467c44713a505de0d78c8302ee419a459c8c1129e250422389388ad715fc2b548a58ab22c3a43fc5ff0c0225aa422c87110da32044374829938e23aa412c01900f9207653f8a9506be29623edc58b0fb637ca28cc5ff0c0227da11dc5191baa13ac56841b38366399411d47eb8c0217f4512419d992e067430e47db9b72186a193c3271e1d1f2603580830b6d1ef62ec85d7155116962d28f948f0711fc69483fb14f11dd62eb85db13dd1dce435849f10dd1d064da86e102391cbe1a890768dc302440ec86db858604f4164441d8892234a1bdc49f11a90de656f841c86eb0dd41bd86db18e60ddc637437598ea0dd4638837918d91b6e1be837318f11ade2ff860114311a0640e8829108a111c4184635875a15ea311c5230abd03be05b80ee8b4f00941ae453189fa14aa297c4a91979146e28d85310a66317a28dcc370a5e310a28ac15d1c15142e7788ab1152e112453a45078a9237e227bccfd1dd513466d48e7d1f8511e662f8c430a6631a223bc47714c2295c2238a6888ef11dc7b78449154911de7b18a8883831a040e044198e5e17b21b4c3691ff1101e4b984e286d3437c1ab84ad188e0f240218cd9163e01f404483b519a90a4e25589250bce1e0453882928513215c24f8852849b1c9439d87ff1fa63fea0c8c7bd119903661358b7f04d903362eb85d9147d00de2ec8740803f007c44680d9006e007c06685b10f410336259801f0bfa00dc0c8857f10c60a2406c403781b2118c0668037003e2222067d0c910c500de00f84b3006e0da43ac8725080e3baa01bc01f08ee0934067801f0966077c276849b0c0e17f42f68aad192a1d643ab8337006e1a7c39d890d08420cec20c87831a7e099c5768222849b007c12684778bb2220a126c4b301b2118c55683371c9a390c20587331962069211dc23b0c39033e259801f019e17f423b8191972a350a067c01f0966036423185fd019e15f44b1801f0fd62292067cd810196033c84b40d981b2007c12681910ad1093612680d9003e15a4259801f06ae0e240bf8887093a22145fd84d08713437c7fc83891c510b6e69e89ac849b0364303801f096617a4651819109ee2dd43704191910e116424e888515f221fa06cc19108f2007c2fe84b312ee350c12680d9110d09362bf801f10c5036644189770be21d5c38187590e261be42f485d911021adc1fc80cb0552222c2798d9320ae097c13b887b049a11cc43f8c1506be280406c82da849b0b3c66683370eee093444284b9894e2f6223cc191003e17f425985e908f210742be8adb0dc1064600f84b90322111463f855914a50646259801f0bfa12e46a1857f10c612cc86f8357095a2c7c0c880cb01a6035470990591c5106460c88ee88973007c2fe84b308f212e44f2857d1caa351225cc44f08b212e42be89d8897317f408a87050196360223cc01f0bfa12cc6a184778afa222222bcaf91bd5033e19b80ce883b2a4c4e64407a12a33a21b4c5ed0bb2146a0c6c8d1094223ba00fc01f031a176c25985ed0eb21a7c43b89e910bd0c7e8648876850f1be4283418d83be007c25984070a0a174422b82870956063470788a0831b176c2f687630d8e1d5c35487590d661a7c58382611df200cc16b8c8505fe18d40c642878bb6007c25984570bda1d5c35487590df21acc583817f04c2101c20e88d111de128422a83691142180416b9063050e0c7c23c4369803e101c20e88d111de115425084b30bb617b43ac86f9160e05fc23b860306d111de167801f080e107446888ef08aa12842ed84b30bda1d6437c8b0702fe17a452d85a7066e14ac2e484fd11f22b8c154885f03422cea22bc01f1165107613085db09661e442228ef90a2a3b72203c01f0966176c2f687590d3e23d467b885e88072104109436991ba0a1e1fc828719990d0e7fc8357163e06460c88cd8863f11541fd8e19050f385419b84e90a5509366f38c8102160e7c66181ff0785088e71c8ffb0db6088c7de41698b8a42745b7861c819b12ac3c883571f9d007e0b480cd0bb6007c25985ed0ec61b1c12684451e1a1e040a48153050d0936583817f088a0e142f48777149d06c622c8451154505a606681690f0212cc583817f0eee011425c88411bb905a612680cd003e12cc2fe85db0bda1d5c35487590d3e17a41308b070f16420c0bf80330eee11cc1548169066e0da462c81b1063e19a45c7835f034231dc46b41b18bb62b9461e82d51e7a06c44948bec863f176c2f687590df20c7c66688db0342215218fc8c7119e0d7c45b41698f161744282852b0806315c2e384e90b82385483880b9063e30f41a181690d961e4c31144038a56315c274841d1c2910064208dd104250b661ff8fe0849b12cc06685db0bda1d6434f878b0196322c58340cd803e12cc12680cd088a1dcc7d68f9b0bb617b43b186c709562094273821f02920a1e0ac8e0b1fb50a0e22b8286819b093400f80cd05062624144c78111490a0e25982890bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4e83e875290fb2afc4f181a1129104a616785d1037213e432e81d11ed613fc2778f511c4a04a4646901a830b061448b4421895616842ce8541084121be25985ec90c7021c04282f890970dc453e43db8cb61b4c21f83db21d63c2a424cfc102e121162388840904304dc09c8f5c865b0cb453d475399d61d4c7e1481199063cf410645a7802e169a3f8c087010a0be47fe46fd8dc2045c4da46e7845e33aa345c23920fa33aa343cda91cfa186a137c26f19c1198668a827e8c9f4144216462f873e13da2f2cde5042513f67488e610585063e27e818e899b3f6430d447d80fa005c0218a1e869f15642e887771202292435f85c70b824122182c5d90bae2a8a136c4091c8620441a7826d13f5066e0cd90790609117e0d68fc100150d361a6835b04d90c46188860f12e90c3e2668598843f12a42e9845f14e60c3c10f431b88fa21c214ac5e50b9e0c6c14a45bb8fce13143fd45b781120ea42db4405867a10122b3c49f03db0fe422481ec89eb3794107440586be17746668ce50dfa12bc39a84050c350d262f38348894709ac1778df6893b12b41df447d894221aa22ac49d089e2352203c3a902f510162c18ae687fb21042dd805883fb21041e441b1836207f21ecc39f066e345a010c01500420d7481b40e785ee039a1a4c2ef1e890c0e18188ee8617130481f428796ea230210ccf290aee07540144181804e33c205cc4ad08ce20841a4407f8172150403f8c55003d059e0c48a7e81b716040c48c90819f0b3c0e8864f00f601e427f80651ea213bc36d84f5099a0ea42bc40b980fe007c0678e9d01720b3c0e88a591b7e0bcc1d4896a817301fc00f812f019e077c2b082870a920ff42f687590d3e101c1ec82610f162c1c0c581810bda1d5c35490830eb21acc18580db093a3514284874b01720ffc20288970f2e18bc642904f0d16059a06dc89911aa3214831904f01b6059c05b821887b301fc00f812f0a9217b43ab887b1106221444583ff07b1101e03f85490bda1d6434f887d19ee213a1fec5490bda1d5c1fe830b11c223b453088d687fb26bc4f389df07b313ac82b428782f225cc3448e771d250276327809d00f63d42067c3d921920a1c06785ec850f01fc00f812f10de17fc3ac87130eae01fc00f812f050e21bc4318875108a21b42758fe108fa379a097ce9d0b1604bc77185c70b82285c6f943d980fe007c2c5859d1d3a14141f4846d205212ac1ec43e98b160cec2cc43d99e1a1fc474185c10c390cee2f4855e80ff01fc129c9bf096501fe03f85d3095a32f403f87b507d1051e19b8b3c819f17642ed814712b901fe12984070cc2033c03f84ed0afa17f444085db1a8e24c456f407f83be0aac276857d0bfa11542ed82610bda325455687590eae062c0c0833b0e761d2c3548e3907f60ff4841862904461a1c37383a300fe0f646a9856688ab13b42be888708aa128c77f469596f6295c52840cf8cc2033c1294661880e150e16682df1eae323c2dc8ded0d2a1872210c5830499101e12984071eda10844294407880e094c2be85fd0ad2221c5698880880f101c1f444218bb615f42fe8adf1de6108455644a3830e212a067c57d0bfa033c2ed826116b621c4330886a87d3094c1f482611eda2d6c42443e990c6249c43d425384a636d41f4888c880f12ac75581790a2a37d21f4c937160d0f065a18114863f361c144430b8bfe27da129c253061643244b28909160d0c2e2f485050a86162c2e18f7b00550a1e4cf8961131e29844c94147831216040a3415d859a12ac30885b90b7e0b7c6638b8b1cea37b430e8dd70ae6057465583bf1ca20c52129c253050e280418f42878616223443b85db09562a1c3ac828686171e040aa42878bd611146a4425387d214141298989216621da129c0cf025e37c42ed90c90bda21fc432886b10de21c43ac828715bd05561298e9302aa0c2c1e04253a08e12ac2c58e93208212f46bc825287d3065c25183e90b02218c583818710910fa620385051e4e0fa2251c4a30a2a313a0d5c2d104ae06aa49bc18710bd24ce3648d708947128c3c084ab1af216742db83a719b906e61d781b91266171c50b4859926e216253fc86f093a21c2138c025022d05f6138817c94eb09ac04e48bf924a179c266861b091e12f445f4a698bce24942c58e9d15c102766fb8fdd013928761778a1c94c313ac16c46359b02168c2d78ef8880f43243b9417d8a0205f20bcc4ab080d05a60bc816889ff13fc31a440b88163552064cb25019101163c08044808301046b747118bfe1c42294c0a30a51158e18e85628a873a742a14a5b82ae0c5a1bcc3791a8529660e88b831e95295e16f81cb1ac22efc6f28a538b2237d22d2c2a105ba0ab20d5cdf50b0606aa1b1c2a106c514be2e9852e87d30fa42d28d44947f403c75e449780ce01ac24b4a33998232d2037c09f00dd26b615a89ad15e527ee2e885cd13f610b24b4cf7f12d128b65c38d4c94570fe482b4a2987fe415a513c9ad053d28762c5848e94172f0c7d48e911c460a52188c2e50bce0c42500c2cd05be0b123b3c4f30ecd14560aa8514843f1674273821f02ba13324fbc601113119e616781d10cf127ce4208dd1041927be3078212938f060c58347f1a05e1fc215ac2b51d8926b67488fd0935715046fd84b292ef3f04686496b9ada3a4a2c7c5830b1d) (q (ReplayFast.packedGroup 6 0xe45f080bf027e39cc0018116807330ec07f8c3d09ae028c037836f00721bbc1fa4039800200e461d80ff187a135c0938bb51a4a042c0518ef500de1b5c32f81db1a4230dc1f3839318820b5c0a2856e85af310419b8c3305ae0bf46188d2f151637245f9852d058e143c50d4039987601bc07f8c3d09ae028c1b7803886571bd40b2406f81fe01bc61e8ca5149d087621c8da1187d01be037800119a10126000837d186a012402c406f81fe30f410e8393186e01bc10e832b072630da195c351186a0dbc07f8c3d187610540b286d90e1a116c26b81e2843b03fc49680111ea5085e26b84cb17d2332461f41e381f22fa208dc3cf01c3027c1f7807080eb3a2433740078e361bc41f94003987211d41e689331d7500060538bb51876000c61a8001187a02b45f484d707a602647908d9d0c89000e001837f186d000e61d83cf015a2fa40538bb5000230f41e980730dde1bb436b863d1e0e2f34003800306c201be21d802f81d62f52003c0a7005e2ed2000c001000e30dc0538bb5187602b45f480af18620f4c03a8c4300de2e0203ac05118760f3c23e80ad17d202bc618805d07a630ec04c821b02461892037c6ed0c7a1622017c09900e1001e00083911b51000661d8c3f0002133c0034001987e000461b80a7176a001c02e805118760f4c294806f18760f441e980af1862086c10b8c33185e038437786ed0dae1b9431e802f18720c840eb8697074610fc5f0847517aa0afc08d402f8132021c2b9802f17e637bc0ef807480df310c23d805d00a230ec1e9821d0a52001a000c06f187e30ec1e880010c8a1bcc0704001987e00040f18c390656020c05780ad18622fa410e8217188630bc2b98cc5005e3c1c2538bf3179a428c0b68a6c83c730ec1e880e10dda1b940f1847b815e30c20f1cc3b0436085c6198c2f03c60dfc61a41e39d7611d423d8b8517c103861e98c3b01320fb2000c00100df029c5da40018002001e0568be88003017461d8c3f07a20f4c04384fd0d9203840008007015e30c42c68c3900de0e940ef81e903c615845f98def185d163602b8cb289fb0f4c61d80991ae10f4e61d808906de0f4c61e837d06ee30d43b68c3687a713f41b78e7d188630ec1e984fd06de02646598c3900c6041405780a701ea2fa46188bb517aa162410e804d024234b227ecc3b013230dc05780a7015a01441e78c31176a2fa402e85890c7a13f4621821d0cd113f60578c3100a230ec1e780ad17d2029c5da805d0b1218ec3aa8c330b1a13f2334c6490242195607a8bd48b1b029c5da8c3b015a2fa42c486450de60f3c04c8d748b133c1c07f8bcc8ad339cc5f044fd8c3230fa23ec6191865106e2f18fc31b7218721d8cafb0c210e1e68886bf08250c6e7e48f3e83eb09140c186070eb21d8c347869f09fa07d20dac0e521910636303868c82e724c424d81b50cfa2f645c790a10cd205cc2b481a10a9a063416782cd063606f4456418d836a19f45c7849b1be22f6485086690a9a05cc2b481a1025e063427985df1e0a11f41af853d0e621cdc34f863913d2426c18d82d1115906d60b9807f1b322e3c24d8d5f0c0e06d418d82cf1e0a0abc49841b582e615a41308b8f1be204bc0c68b5b0a8e24c20b9c3870cfa126c0b98d5f036a36621c3c49b02e62f620dacd87126105ce0b9854101ca3f2c6cc4173926205cc5c78589063611f42ee82cf1e0a181c1d8867d214219a41af8fd51b32293c1c34173971e162418d847d0bba0b3c7828df1066e163433e90a102e624c4334818d06be13cc0da8d3d0d461a9c39a87630a722e4c2c18fb11b3106d65c783371be2163433e8173031a13cc23e90a10cd20d7c498841b0bba06d47ea853d1b321cd43af8b928b1b2e3c2c4831b059e3c1430383b1126111f646384a111ad106e498858906360b3c782826308fa2e3c32a81870cfa1e5469f858d0d8e0bfc16a848f0b0642842c58fd50cd206346cc80371b26106c463458d8caa061c33e858d171d1e5632a81870cfa2e3c353858c8cab162418d82cf1e0a11f45c78df10c0e34f435186a70d3e1ca43b186c30bce394c5c982ff0cfa366416a8fe50c3e130c3ca85571185162623e8b8f126209140c185890cfa13ac2a38f3f0caa1cb435384fd9a6e09fc13384fc8b132e3c49888470eb21622423cb8f126211f40c182450c0e1a3c34f81f51a6e09fc13384fd0b1b1d8c2c4cb931faa366227ec6c71ef235440918da5094236ca23ec8ad05a20b34782893104c60c6c5c78d370d461a9c39487631e7e2e4c33e8b031b310f7e2248ed686c73b1c66b42dd83a216aa119c5c9058a0aec8334169846629c40b487e70ff636140ce829f028605b46b08de514a1074e2ac835315d211f44ad414f89d21492088cfa91786074c0888573029e167412d8c7b06c504c611483df0b1204c20a7c3a902230b345e181d504d613f416e81110542053a088c2cd178609ac0e988471f520b742ba858d12ba044466e83151bca385a4aec2dd0542282a025c04b0785254e0ca8b37124f28c44a98183134d1bf601280270df924263048feb1a8919e627c86790e8d19de13081a10cee27a2477c1a1037b27a412281bc91db15fc5e448c1888a0a4a0f8c18303e2363481148979ea20b2a443c2d31d660b2a442ce790b3522062ac88810a5637442ce48819942167243fc5f30b41) (ReplayFast.packedGroup 6 0x3b141648e6700f201ca05bc09b07560e9c248806b059e008c00b82730a262ee41648e671ada01e410984a717b23ce204dc4a7092e06e407d84a7059e3eac2494073859e083c10983c9039e1af2038c17f0e4501be1b48357095a118c06a840b0f2201b61e4807d1f1a1272024c1a1000100e61418b431f5900d62eb84190a7500c618188ea805f1a7c67b400f9ac2055c0a88e0b1be9001e12b82d105ca1f9c3fd85e714e21ba46b0813902d213d2002c55718a9000e62e84788003000406b8005187a30ec000802d1872000c5e68c35006a0c741be841f067e3b0436586cf08ea1b2438680e90ac2001c1c98c41096611742638216800f00b463e4005800a04145f44001800a2fa40768c37000a2fa45ea80010876041461e400197aa00b461c8c370002075c0028be9020a30ec1bb8c3c8003000c5e680b5005a30e419083d500022ce436a86d90dca32e41d28f0b01763ac42b08c3f17c230cc033829d0f5a031c15f86170ee9001603880051876133c051802d18720f5c0018bcd06de001c61b800f186a00d418e83ed0dde0e44366906b1879003e037800786de00b461c8321000a30ec26780a307ae0fb437780070dae352a003c049000b00b461c8005079a30ea002c02f187e00c40038c43001e30cc0178c3f0292000c000806d000a01cc1108cb502860422002c02f187a30fc0018bcd000a014461b8039186a107c04d4073801e30cc0178c3d024600b461c80630dc619b46ca8c3a800f01cc0178c3f000e00c605b8c3a800f00c461a800f186608a40178c3d187e00e461b8051187600b461c80630146135c84f86f3000d00c60178c3d00062f3420f8031000a36945da80bd013700b461c831d00062f3401a833f0d9e195c0684031805a30e4031800f1866048c1148003179a00c405e8bb50136431c32440bd86de2102018c02f187a003c619803100db028c61d4031805a30e4031812304520c740018bcd083e00d432586cd067d003e0078bb5005e30f461d80a3187e000c5e680b7017a30dc0188c3500da41b2018c02f187a30ec0008c3f001e2ed4032829d188602dc05180bd186e00b461c8321006231041cc80708063397c36b8030817b0004032829d188605140168c3907ce399c61785630ee230d205bcc3d06de0df41bb8c351b4630da017cc3f005e01c60078841176900be1cb802f072e00b40d2402f805e0e6c61a802d187230ec051836f186e31040388be1027e212c37786ed0dae1b940b18ebb0a3611d47c94071805a30e461d80a300062f3459d884b023e02dc05180350642014403186ef0dda1bc436b86cd0c52199433981d702c60d0413284f1021e0ffc2ee850d029a135464c402f87220f9c1b38003071600b41e18b25005e2114239402d80e6046c0708be9187602f461a807117c2017c08f8127024a00b40358001042a025c0a28c330452088410d8c43186215cc0fd882503b1049e1b883cf00a2400a038c02d000201ac0388125987602f461a8371079e03845f480a3187e133c1f686ef0dae049a016cc3b01c22fa405183e3187e00b409284cf029900b6016814b028230da0a5c0bd186a19c436b8c3f024f01240b2411b802230da070c1050059037e1b883cf1e1610fc33186dd1b6d02f61dc8073801e2ed2016c00f176a0ee461a8c3b187a000c5e6802d186e41b436586cd0da61bbc0ed807317aa03b45f4402d801e2ed40018bcd187a0ee461a841f006a30ec1be9097005a2f8405b80bd17e634d445b865907261b44620850f068902f60078bb501be0eec05e40df801e2ed40008d2a813f02dc3338d90805b003c5da806b000200b461f83e300e3124409f80971ce604640118017004a031403e8b131bee072c167829d045e07340cc406d8d9a00c63778072805b003c5da8c3b187a132c2578003179a0ee461a9097083e1ccc465400f9876027c0018bcd005a01b461e8071186a0df420f8f21006218fc007823c80e301c406bc00107b901c60368c3d1876000c5e6802d186e0ddc08d406d9876027c0018bcd005a01b406b8c37072232cc61c83cd00e2191437983f101be04141c58be9099e30fa06fc39119660f0a06bcc3b00062f3401683cf01ae30d41b880e081af00041cb87ca816702840a54049886e10fc32a8c3c807716846508526805f00041ee802f072232cc0d2402f986a30ec61e837d00062f3420f88b7072631042fd885311a615442598dc11199000e01d800301fe00940178c3701f236b4272403b800603e401d908901ad00be0178c3501fe30f400184c706e6012420a84a9085603040758bd50876423c38586d30cb60f6c0eb80bb187e15a461c404980922ed406f80b317a9037e00184ab01fe30f40178c3506e610ec45c8c3b077e0cac5f080f9017e39cc6e9404980061324017cc3b009230dc07f8c3d079e0ddc06f86eb01d603e45ea8be90876048401740df809230dc07f8c3d01f201cc5f4404981fe30f4191838f01d62f5410e8c3b009222e205ecb391ac9001e1dc8006816702f485c406f871e30da01cc3231b59000e07c8003186a03fc61e8c3b00de0dbc5f4838f01d630dc5ea843b079e048401786eb00e500be369865b06c2003c06f400786ca30e2001c0ff187a30ec037836f000630fc07c8be9005e0f4426584390166028c003400383c600bc61d80ff187a135c051806f06de))) (q (q (ReplayFast.packedGroup 6 0xd4e7138f4e854f1e6402d82a71da211c423483530e321aec7a7848d06a61c5438387f30ff21fbc25883df0f4d0d4e02f80630c62320440d434f868e017c031884310663b4441583ff069e11a40b984851f5e1c6444d86bb1e9d0d3e41583ff00b6017c031849b090a1c6435d8f4f0f72226a1a3c7af068e178c1a78789054e29ba1a7cf4f04c61ad466f8d370ef10d1e2f1805b0efe0a9c168860482cf1ba40b341b5836a01fa170c2e10e890c7e2538cbc84e313bc13882c6862b356c10941ad835a3a1c298431184b63a4a16ccaf10c2105be09c8cac82db05bc0b6891519950a1e2ff82d88507382c67541a78942069a136cc25183e0dc46154185807a2c720adce830f6101be14e8314808311140b38041060601bc22881850a5e056a0c2c385078101be2228041050e01fc037838511b101be181806f05a2059c0adc045032901be0208d0502cd010618181850072059c037844b04ba176402084b31a4e059c2f4815a80df059c2f4830300de056e5a1850a80df0614181831102ce0c0c0ad806f030a010422284b304da01fc15082e5068e3522136c283105e09b456f89d8862315f401c4303803e0a1e460816684db0a84188406f82ce17fc2fe815900dd09760ac8f90830b01140b3c167030a3eb42f48a4f088a0d4c4808559073a13ec52e418582ce0c0c2be828680db12b4205836906ae0354721806c82cf059c222838082cf059c0658041096625a431a857d088a0e0c1c2817f030a06c20b3c16708b2113c38288b882cf010422284b304ba425c1b48969066e32dc1a740c18bce0b3c51a82ef140a38f409f8a330c3901be54e844b15050106060806f063e01bc282804102ce1144136416780de361c42a406f818201040b3835b00de23621adc37b118d059e060804108a2059c037826d94ce04520b3c045032103060ac8041888a010422c844f08aa0d6c45c404182e6126c22284b304da235c2ec8451117a1abc1a8825d0182032c2f68ef90eb2098c34f889b04fe05fc1e48385008220a43dd816684db05cc24d844509662f6c71d8e4301960cdc1ad8969173631fc78d834f070a09b40bf85d50cc10d6e7228172869f28dc08a4345a1ba0d3a1a1cc551d260e540558ca6868312fc5b19040867f382c04b861d045e1672195c2310dcd0c8e2f183b2864329240c0431d8412349218dc7b506ae370400f430d8b520c2e07285ec85d713ac67b81870a8e2fc216bc31b1ef10b2e22484048167048c05942b79e6a204215ac4ab0b6d07260e48ce284cb05641864235800608d20b4d0df02d108f686f89fc8457129c18542298a922432110c3b7173d01960328954843b17f42b542178732100210ac39913e5078e3628cfe83b73ce408b407380e637ea0ebcac913d5073e2ce848f05ee35b20e6cdf31fba3a4a0e5c5411f7e24620e0c5d1197906664bf8eb5205906162eb866082d312b41a14165830e091454381c082c711a477b41599c0a16c20a9c331099902ee05d8966829b000c64e414b89f2416a0a4c5911c16130c84c4111822201fa0a0ce3d003e3b2416f85970c41049e8158526821f09ac15a409b897a12fc66e4045813601148238c4f021e3774092c5591081047e1998cb08237273c49a89e9130d044e3b98289138e1e82087c045189e12ac82090470f02026c409410989e623b2063c00305a501160a98159018e1664022861d0b822202022c15902a60114063859d02b625cc73440c78f02382a022c15b008a026e74984f90ba212ac308809b040e34bc055852b06b601f204dcca71d2613e4480881480eb137426d873280e7221429f406986ae0d442af402d8a362442001c073094e000c0ca8bd9025e00b407d8b1b09260adc6ff402d894e000c039819517b200b46f085231ad61682016c4a7000601cc0ca8bd90ba2201c0978d1116260cc4034851f0aae00b41358800805b007c79a8075055223ec04d81a1005901a60348edf110d01a60b68a2e800704bc25380690ba2201c06380030226007c0338a1f0aae23ec1548075013606846b380008137007c4474075803e2182001c069094e2c6c00186f702123ec2001c4a71636026c03483c7094e174440380c70552000c293852b06b6220430c85930c2635cc70b88971ea20cc403a40038eee129c84585d1100e007c47d85c70b8204248388001000614741e441098c323c02063c4a700e6031c034810906b627042538d730ba201cc07d8b13066209ac17785e70c3a15c444b410980d227042538d7317b201cc6f0852b0a620e9c07d8b130b820bb4084808703b24342084c2eb012e3c043238ab281af425447f8189122502de1ae83c880d3026c25380690cd602dc07d83ab162601cc06b83c90212186401f88968213129c04d83c90b3a37442cc40e991fa23dc4478f6d10c103867d182ca81af129c3e440d1924e2cb2063cd39078902ee0c289f080d302dc1d780fb098602ec30680b7075e03ec1988073074e01a41158f4680d301a40ec8e890c2624142ce40bb816e0ebc25380bb00e6357c3088b33146a0aa47938b2c8177124407d40b79c2e026e69c8073894e0b3c04d80730932184400e80b70426082c03c8cb50b3902de03984a7059e18445ec809b016e07fc70b40b7803a16fc1678c05041e33d403c829d0b3901ce04d82cf094e12441d380b70c220b3c2df801d1772) (ReplayFast.packedGroup 6 0x1eda01ac09d051a00d403e8357032901f6146869f022200d40bf827f019609e42da809d0d1e01740308d4d00fa1f6481287c280fb1c4c347805f00c6017403084850c0e07cc3bf4035851a036c04e803506b21d1c347805d00c21e8c5a5877e806b0a3406d8035075a0d2c24e403580b60a3406384ad013a1acc7a787130e4a036c2b0805f00c6017406185b30b6a098401a81d5081a01f47fc8cd902d20cdc07281b7010e002413b8517175e2e8441a8573057e121c5d981311755021e256805b01b600d40ea8cd900be018c07b83b9178a09dc5ef407d806a016c06d81d5170d00d613085b301b6016c064808700fa04ec05f8d8f005238a401a8168810f036c02d805f00c601845f1857b017e363a03ec0db00b60ea41dc874702d200d401480bf00fa344c043835a82d305f406340c984c216cc25680c700b63fe406481690772336401a817d80fe1fa20b4c06300c22ff413b8bce819301740308ba704ee002201ac0c701ca036c02d802302fa140410c819f0f4e160c01a40c3851a036c02d80c30b8e10340ea906701b5030e146869f04f6032c7fc805b02d212b404e80db1b3610c417d81d501860ee415c80f701910ae6088805f00c62f9475f82bf1ca20bf2061c05f00ba030c5d280f785721dba061c05b01b6075434f827b0196366c0b480c3019303dc06440c380b6036c0ea80290d3e05a415c82bf01860d3c2f38a26869f031c03f87a285f70a3404e8d390d3e09ec0658d9b00c201740838bb682d3172c12f827b01962c9425b8f50813b044414687630d8e1a7c06d805b03a213fc04e80db059e016c0dc816903a205fc13c825f1c4a1b6c0ed41698cf205fc13f80cb02d10a3635980db00b60a3417d8f4f0fe606e41a7812910450d3e06382fb00fe039414687630d8e207c389869f018e017c031834f02fe09e434685b50c0e121217dc28d0e26017c031863105f61e621a7c0db018e04441b28a7500fd0bee06d805b03720d4a0f7c68f0222017403087d703de09143df428d8efe1a3c088805d00c20a3481387be851b1c4c02f8063046b18c40e9c69f01b608d43e1836513d228743c240db818e044417d801f01b61d643b186b30e761b1c3d3834f05aa0bbc14681d30b0634021a7c7a701b61d6439d80c702220bec00f848f0b061eac0e9c06300c20dea088c34f03a6031c1cb807f0fd2176c088886e869f074c063839700fe1fa42ed8111137e17b20e9c111018e0b0402281d3018e017c3e187c51bce1f020e9c39703a604441c88045069e031c42887b30f8a176c7184391818e01fc0e98111022a1fa42ed83910aaa1f1a0e9c1110f1a031c02d805f00c2000c0e9839700fe1fa43e388030bb618dc1c881830a82401c3ef4397818e0394088878d0dd2010440287a683a72bfc2ac8901200e13e40e943918bda031a1a7c111018e0b065c987a682231e343ac82c1069e1cec35983911c720444063807f0d661cec71c86e90519044606381110f550e46001837e869f0d3c3ac438b9f661fa21a7c73b0e261acc063834f06fe38e414686e900fd0dfe7a7880286cb1c4c359805f00c60dfc7a7836486ff1acc7a787f2869f031c02f8063059a0d3c71c8111107218c43b78826869f0b3402f8063106a18c43b7882285830dfc1c8875905821a7c3c28fa5018e1744403875f0e6a1d6439d806300c219e44d58a510f4e0ef46fa852b0b0613a42b6834e86530ccc0a642c1818e17a402282cd00c6018416f8a01166601043b788a508e60b047a5832918950b0616685d1100e01145008b330006018c02e82c116921bf4349814d07150e46001895c87170ef45e043818fa61c4c34f868f00be018c02e806102fe07cc13c86070afe16d44048485138a0ebc3fe437f86a61d621bdc4f30ad90d9631887fc86a71acc1c0434f9e3a1f32153c1690fe50a367a7880881b7031c25980410be1031e1a987af00ba01843bf80c7069e1e14153877903060a342d7904d054a05cc06d8364854f0a9c3c683530efe09143bc434f854e1e341a9877f0ef2098402e8061048a060c14640c7818e12a41a9877f0f5e016c02e8061008a0d3c3d1878f0f4e16045a581890a8a13ac7a18690818f0dec3cc82a706a6031c855437b8f3a1ebc03185e319ce1e9c3c7879706c312c464083ff0bba0d7c226844086a7018c1b0835306f61e643ce879719021c6435d8f4f1efa1e221bdc35302e60d8402f80630f321e743c985ff0c621c5438c871719be1aec3b58f4f0f1203041bd435386c20dfc1a98799093e1e4a1a9c7af06fe126c23084df095e0d842e783531c1e1e221a9c7af00be018c7a783530d72032c38b8af507ee121c3cc437f8f5e0d8402f806306fe12a423084df095e0e2c38c84830f310e2e1bf87af0b9e12a470786bb07033d3c3c4437f86c21e643d7805f00c641343c987850ef218c438a8cdf19ee01143d14367946a122471e43618f5e0d843c485cf0fa90d8630081590f3a3d3c35a86bb19be0d843c981730c120d9c1bdc7851f661e5c0bf86fb07f2111c3a18ccd09d2142419b852b0f450d9e7a786b50df61ebc02f8061054a18dc3cb8447199a14441b2ce4b0f450d861a980cb1e9e1ad466f81690f463b643bc42fd98a22fac17e8c4c86b7016c04b80a702750d3e235855d1c590d1e0c187be854f0a9c68387ae854f0d1c1a782a70f5d)) (q (ReplayFast.packedGroup 6 0x1d6c186827883df24242d185af1a6500d601a862c83bb00d43aa4081806a02020e5c035049504a60948b58838b01142af41bf808a0b3c5ec83670181069e0c18de2831b25646a6411b8b021c3a061ca71120902f608d80c3017a40c468d90290bc602bc19f4169820e17d208dc18d017a25bc08d805d0a8a05a42c08e530e5a1a9c282819501860dbc2688fb5136e243c0df89d4831b069c0c641bf848a0d7c603418d80ba0dbc05e818d12de046c0b484d10a0a06540618c09038a06fc61241c5817a14140c6819512de302402e836f023605a426880c30be6303c0dfc35f1276091451c4169831a046c05e805d0bc605a467d85f30f0e41940b98983059626320d3c44519f505a605e8903023601740b4895e831b315402e811b0a8a030c05e896f038a1cb4353818d124625c44f48fcb136d063605e896f00ba046c2a28505032a302c1b784d118520d7c49d82451319046e08d80c3017a290c4cb81651289046e0df805c821f16040c48bf11f65030e76880c310420ba4675810f020e0c5a087c59721a9030e02e81bf017a25bc2e78d070b761a2c0c681a7012a16447bb8fe50b0e043c06181cb060e42440bd849b038a1cac39686ff0d4e3dd43b7811b125e01244e441cb817a341c2dd818d034e3f9408781ca831b341c0c6825b0397178c68385bb0d1601740df80bd12de3a4c68480c302e6071439586ff1eea23220e2ceeb157a266479f8946836f3b4443f8316834f02348618282831b043c7fe40bd8a0a02f412b8d571b6a16742c88593036e20841748d60817b178c3cd80bd031a162c6f981451f8506360c688e511ce069c2be8627059e22641578856837f154c2a28944834f017447288e111ce23242a281a6827b04f409f8f5c817b01742f18505037e02247bb8161017a36fc0fc8d5f0ede126c46a88c90596239205ec50500ba06fc7bb80bd038a183c1e241c5839601746af876f0936235446481ed11cd06fe6b681bf1d2606da0dfc18d0bc640445388322836f35b404b859d00f20f2c1c6803d1ab906362f1903d02f225cc13280610f022084821809682ab0a447e081dc821f3b442f983090b41017e2a688ee80bb043c0f7811500be2e7455d81b7037e017450e818c80bb2e740aa8173156a23ec50c8a8509d62a7c3fa85dd088e01720dfc155173a23ec3748a0113c61adc3fa81c482ab3a745ce8155129223ec0c68a69143a266c6e28a18836f07bc08a8e9d173a2aec0db8a73043e3a4c05888bf031906de5ce8949030e06dc522818d0bce287450c8d3d0d3e1b0c0e6418d82ee06320dbcb9d1292061c47d8db50dd228044cd8bd1036d017e08781ef022a06fc2a0855d15822aec47d89490afa017c39686a7046a07cc507876883e72b0423385d31292061c69e8a19107612a4707899b03e625ea11ac949030e2b042be88fb00be1cb43538d3d14323b6c13887f5140608d44f14271929215f40b98ada83e7170c2f3842b085a278c19b80cb04c209f20dfc10f03de04547f38abb144206fa0e9cbbf1d9106fe5608edb037e16643fa858311f62a7c2ee857d107625240c3854714061c8c72789e30386098c50c86df140906fe47d8ac10afa3b6c0b987510e5206fa0e2ca03129106fe02f8948833f15fc13181c4831b23ec4a482a90092278a087c10f117505f62d28006821f05f40f2818d04a6238c03f85e705ca29c4374819f05a2095c003897d021d067e0da8a7f12061da44cc418d808a0f02039c58b00e505f60c681ef04a606fc5098a150bae05f40cf41bf84c6238c42b81870eca23920c6c1ef031a074c0df801e831b07bc12981d303e625bc0c6423585de123c2c88a7121a607d6255828e831b06348648f99133107ce4ca8a41156e2ae47f789430bae15fc5c981f51a89074e2f48a1d02ee01fc15481d283df22ec0f2ca651149074e4f08ab70092250a0dfc2cf0bce0bbc5028e91021d06de7d982da833f17b43ac869f1a7a22620bec187123905a60d0854d005e061c0df413b8ae60f0a098cbbd0eba0794601412980262bc208cc1170536036a088cfb30d461a9c39486091ca617f456740f78982130c66e40db8b7233ba064c8fb13e2245c15789b2818f23ec43e81d709622774024894081872a6c4ea8049127502fe633853318b502760438b1702c1021e12d8a5a80fb052430e40638232045c00b827080c301e45e5405f8a8e3e8202ec60104c6415c3a48c990d3a144469e4035818e00d43ac805d0616175c3d3405d80ba1ecc06380350eb2176c2f6854118aa036a02ec0c7006a1d64160405b808a226a01ac03502fe01741a980cf01b500d601a805f00ba1a7c06d80c700b604a403f838a80bf017425180da806b00d4063805f0d661a7c7a7807c80bf0184185405d8e26017c031805d013a021c11a81ee813b017404e83470fad02763bf806300be1c4c318805d03a5021e01a869f018e3ecc13c830d0fa101f67d987e280c31a7c643405d86a600d4063877f036a1e8c3d385d7061617b42a0831a806b0a34359868f01b601740308f4f006a01f43e98b4b06fe13e41c08e2880fb00d414686b301b6021c0bf807d06fe0d5c3a3407d851a00d404386b31e9e01f2043c6b31e9e031c20a87130d3e1c9406d805f00c609fc13c8fb3019616cc2da85a90fc60a9c072837f0a2e325419b86070fca12143fe407d830e) (ReplayFast.packedGroup 6 0x278410d89631402035c092408b80fe275c2a7899d13ca17ac3ac869f129501ae03584bb0116006412d805881173d0403587e719ba3e3c171406b80d601f404585ba80d70cec07b806b0d4103de3fd809b0676168206dca3f076901f62f4807d01b6049c5ed80f708ad049e06d84a700fa000c26084c3025e049c3e48041027605640b98a6b00fe275c547412785a2301450381011c16164c7318d1f04290406080861c824b34f476e89b0820335e481c40db81b62e8c06d85c31c3d036e00180db094e32f424b85bd0b7208ac24a861f20723d5473140db894e036c08085830c42186c6bc85c30456023206dc0030ff601fc03e877d0966056424a898901b504063fd800300fe01f40ac810b094e2624259804113ae17ac3ac873b0d661df406d8493111223d444e839f04d23fb42b240db881205cc1bc407d824e04942e88101059a0b7c3cf880701b6187c244807d02ae2c2a080c0410a82056408081730276053c08f81638a0e054e02085490bd61d6434f8153114215fc432415384c6054c69b857f10bd054e43b886d10d62fdc43a413b8c0217f44504127829e0252092c14f0295040625281c10201031e0eb80050ab6031c2d040838bba28aa00ac0150106437402c4065800a40cc0d78216807700ec0028045024e019425c403b800a00b40328bd90126130c7b88125027600ec29083c2807700140f2803a8277001410285a0824b40cc29683bd1d71019600282030a4e1704022860f0b8e3efc2d08259040e0194261838c80cb3efc81a80b2805b0b3c0028065005a17242e08bff1f7e049430f82f31185049616780450249049e7df84c4805b001400781bf003e01940168fbf05e616846b690dd018d00b600285250a4e003c02281270c42187c2c887710059049e1678f57000a049c2938045198202b41908f68815b04fc65740658ba21f52002c065000a02b4291815303ee07fc09d859c82a70014056851f0ba215dc6d385970c220eec1074065815a148c30782090791001600280ad0a46147c2e88163048a179c53881ad00ca129c5bf8afd1aca1c72032c0cd0eb21a7c0bf806504be09e2032c5e70b9a07cc0328153078507ce2f381f2848b06fc0024163800a06fc2ab88a30aae011447882630aae23ec2ac85d10376231447e84f319de23a438888de800b09140b1800f000a02b20b1c0ad048a058c0bf85410bae17b43ac8b070d3e092669e887a82c702b40078f350aae0aa40b1424585ba02b479a8557042f003c154801f02c723ec4308049111d04965dc84c4815b02b416786790ab2155c00780450ba2085c0c7852b127a17242e081bf04960cb43b782a9024a007c527816318ca23ea11ac23510c1085e05682cf042d085612c8f36815b04942ab824b070a15640228215149e003c15482b7048a09640568863049109162ac82450c1e327c1e4424b8ab2155c022824a842b15642ab8045042a092e1c48472842b01142f385590aae17441c28173149e092c3078d7310820f2419b834d0a3a08542e681c31d220fdc14b81bb05aa03343ac86b30df2108c6cf889484e3130c213424b8ab2091610b8841203108d647d81a1111d058e2cb8978829f0b4425c400f8ba20c7c52f800e80b723a41b088de801f01142e88db50122095c6ab859d0b22003c81c82df0c2a05547314005911622c446d817f1f661a7435880051b2e32140e185ab003e23ec2ab9012800b05fc7d986a50dfe1a742f0826100b623ec00289db008a155c0b190b102e628244ff8ccf07f20cdc0a78632800b05fc02d800511f5016e7d986a70ec6288c02d417d82fa047a0f7c0e503dd086e2ff8dbc8237062408d41e38afa3a7a017c4eb0a9a177c01786ab0e6233b47658f1c83af155c0a541c784c2071a0b5c4451dee0aa4459800111f6075c0d08123919e2772059cfbf012e382c2cd822f0c390206091821b016619cc0404167834217741308fb30d461a7439a86a90879052e0b385250b82052a0b3c5a1068a20520a5c5d10a5a14942e39092823f3f5408f834502d6052c1a2884103c6025410f808915ba078c10f808902960d1442080950a56344438e414b829614744408583068a01143118841017e293c04a85e702ce06746e88bb110ea21dc4368879006e21a210fca71012e05843f3902883c7179c1a280bf14e2174404282f7084e130c0a1845f053e17240c9c64d0f9614aa0a5c5e70296064c0f181f385ee43ba0f1c34502d63efc0d8ca71120a16820b5c0151751059e02285e7012a434c71e82ef05da123c70580031981052e0b5859e823f011405f834508e5031e65088150a5902fe080809506ae1dbc24e832905a500b62f188fb0bce0aa479a802d0002184c06380be82030d5c2e8811f17b6129472184091a9a201c7978333145a0e240808171079234946bc8615010d011e0238c60823f025408f85912042335208fc59d023e1884183876e823f025408f849c812b01142c58095140201cc27c8880812b13e404a902f06a902562c584f9110241a2048c091012a0b9c2c98eb6819b033407285f1043e1ba402040cd819a03940b385f0819b0c2c2eb85d901ca17c406689bd0609033607285f10616175c0d8830b0baa03942f883031be60b542eb85d9029624fc3de80cd1d26061c0f981e2843f179c81e84450606162c74e8df30b3a3a0c78641f399be)))) (q (q (ReplayFast.packedGroup 6 0x20c28280f700fa03343ac869f02e600cc390857d1312217c0c38ed904f2228412f82ef00060b3c4d6408381ee020c00ac07d023e001401d80151f7e109c17b88c2810703dc03e80cd0eae1d640238173119a23d447985fd09e6175c39089d10216000c44e808311b1042e47183fb20ae030444e40f781ae001c07b85e902160aa444488f3115e216c5c481a10a9606f4024889d10e608e40d781751bed042e06687630d8e035c00380f70066073445740f780fe03343ac869f036a03dc42e88751db2128c44f40f78066175c03f80cd0ec61b1c0038df3143a3a4c16a823f05fe213c3208890813f17a413c8b070d4e26ec77e40918c0607ba045c595080d011e0ac80070066011c04580e5019a1d643b186c7008a024445381cd013e261412e872081230114045804702b203343ac80e5006602444c4809f172e1c8204fc77321920642048c0cd0ec61b1c3ac8007039a28744548519115e2684433408b806617a403e8781008e0ad4030c4ab0b1616642ce8341067e056c78683430389011e3c0804714e200cc81e8a69124a05640308096808f00cc03e858b12e6186a019c5e3006600c42e0858b0aea16641d48c49038a3a740fa40338bc6179c03e80310b7200cc0dd8c8e8067178c2f380310066056403e87f5008e23ec06d8edb0baa134c045811511ee0cf42a28d1904c222344ee856713c5022e018815908da360a03ec007003d011e0228030806700c4022803102b2178c2f3803311f61fd44e98a9100fa24e2019c5e700fe2332018c5e70baa00c40238007003e01fc07b88cb114e17bc3ac87570ec21a7c38986a90e3e022c4e68a8d14f21e2c7d9803301222a0425884d909020a1c1ff8709013e14d482740f78bce011c03f8007003e00c40b985d50b8203dc2ff83fb011617bc3ac87570ec61be438986a90d8e10942c58575073e121423f812b095e1a2416a810b1586279441e8aa1148e3e7c6768edd1f0e0c0425a82ff034602840f581ca821732044ec8a3d056209840868e9a8117011c2f380070116007a07bc5e7000e007c07b808b812a022c03940f78bce001c00f809111c5016e2e085c500b5036e27584f3159d02462e085c31dc6184c70f405b9bee18546fe4047808e016c04880d78b16025432e80728123178c47d85e713a624e40d085d500ca2a5c4c5814b09e627a42a085590d462074315405b808e178c47d80310bce17542e1805b00e601943f5814b0a821564048826101ae253c4a0890b12ae214448f83f909e608743888643073e252425790ac81af035c5088991156219dc0f881a70212090412385851d09035e13087eb07f2035c4b68a250ece27a206bc3f90342035c4c089a906be13cc56c87310a79035e1fc90230d3a415c27988fc8123245c4ee8091136501ce04a800500e502464fa806509e6259c041869d2045016e2f385e3111e016c023408b8bce178c208806480b7178c47d803103ca000c3fa88f111be098447488c50bfe12c4321805b09e60e7c71088fc808f178c47b80470116178c430408b8bc623ec03e87f50b5a151c0c384eb0b82022c1fc8f6d02ce2a5c2c18ee28117178c47d85470b823db415e8ab080fb280c30182ea808f178c2f3888e8063178c52785e70062010403f8a651f5900c62f188b30bce01f409188fb0b82170c045803120ce05dc0e180490552011c500832f0566061c30086371406042c84087f48117178c52785e70ac2022c2ac80650295022e2fe85e3116623ec0b9832f030e151c7cb407d8bc6293c03e8ac50ab2179c5eb814b001e05aa03ec8cb0bc62a9c1fc85e713d623ec282808b00fa10e421d8a030342061c6b38b29167e2d140c08dac811714142f185e713d623ec527836f0d0205cc2ea807d140619dc0c385470bfe180c30089a3022201740dc889a80fb178c4a7406d92ee06ca035cbbd026207845dd4047801e0252003c007001e011a031c3e501b5011e003811f000e01f404580470712024425981130082038c0b140478116001c03185d100d60da4023842900d901ae048800700c6174403e80d700d6147c0a540d782fa001a048c08b000e018c2e8807d059a0b7c6f68b3304421872045c095000d01ae35f8849070e1e92031c007008a001c04a807d012217140038063059a2ccc5c5814b03b2008c08c8bbf17720502031c4b3000e02fc0b985e700fa038c0a984348073187c1f5861c800f00e437480068073018c06b819700fa01fc0458829000e01ac1b7805d13ae094c2c58311012205ec203839f020202342e18689095e3dec01c85eb0eb21c4c3c140d79b6a001e0038a5f00d6026e69c872e800f022c031807d00d60dbc02e85ff02e6026c06680070eb22624390409b80c601fc4eb81e701ae026c79382d11bea08542c88e0b20722da206bc06300fe275c0bf809b896601042f587590d3e0492045cb4300d5018e04582df059a01ac03e809b1666035c0318117004607645a18b4881af01f4045809b00822ccc259806b06de01742ff8133027e1fec823807f10522624283409b82ba2802045c2df00fa095c6fa86951ac2150c0e9859119520a8c79c906080d701ac19d900680d7022c2a1808b00d60cec0cb80d70136168206bc06b032e022c19d80d70a2a166c73b862081af411c045c06b00fe0e0c4eb8115011617bc3ac869f0eb62c8c219807d00fe) (q (ReplayFast.packedGroup 6 0x3bac45040dd908203741e488410c1e27bc75c80af1cb503760fe884119420612015c0bd0a0a0fa2008c58b001a00aa003c007002103562ec8a288023011c52a85050021034e09b8e830bc9034603e8d0f06e903262378ca502063c32031c26d00c630741b98c2280c70ddc1be8c1a802f006400b801b003a09d42098034805f178c46d802f00c502f6006804680c733cc03e40098012018a036c00900d902e60048cee816b00240aa40b3801209ba005c0090015029e004845e814b00243ba40a380120c9a04fc0090441026e004882c8127002480f4091801236c2046c0091b8501ce0048d0c80df0024647405f801205c201ac0090b990036232809b001212b41a8903701721c14065805f003e00d40c78cbd001a24340048af90026007c02f8705019612b41a890370172063c65e8035001a23dc233842b07ee17fc03989b300de3aa2039c01f00be1c1406580b906a2063c01a800d11ee12b4233842b07ee098c13d869d20ae01be27588fa801b01fc00689d7136227944ec844f1d59017e1a881c8803f119c205801f095a0d44233842b0b8e1c1406a80d3219a162c10c405d8012184201ec009159900d63978d391a621c141a884ad077e0ea439784670856171c86685c30b9601e407e80eb12420a6200fc14d1ea5007600c801b0a05004e00f8045006a00f40378abb12864134237801d04c22adc0d085df00ba178c345903d06de153402f836b132a004c132835f1fde2ae462284f30a7a1cc439b874b0c720a2a037c0bd11d200f6023803d00fe007c2318292807b007c022801f007a20dc56340578012383a00fc01f018e238c05e801e806b00d4455401f91d2015c03780d700ae00d400f8073113200b408f407380ae01be44c80350021015e02b817f11d234f43538763055600d4066801f00e600f202bc263006a01bc69e86a70ec623a4066801f007a1a6c4d58057013d01be4748b91008e015e4d583851a063fe202ac0091f9900f603f88e2806b001c47480c7017a238a00ec0c713c1004e0638a988023011c00885e7143a0bbc21382ed21a6123c2c88003158e1312008c00d00fe2222006c281003e31540238281003e17a44df8b9b0196157c00484ad0c223154397864f1d26171c8178ee08013028c006800901e6041c07e801100260e4c1cc8b6d003a02345868b7116ca2ddc05a80de803b003408380fd01e60044004801307262db4081860b09c203242e78b7314ee2a9a009c01d0022003430680fd020e03cc30583b116f22c441f08b7c8023003430680130ba2065401e8dd901fa004418a80f3014e3a8408180dd001216e42df829d053e015a009c0090022004c1cd85a0802701bc00480c90ba2173c2e9801d006a004c1c9838f166e2d9c20f8652802701bc01a8055002500d600e80c900de42fc0658009001a00442e8860d0b9e2cd45bc839307322dc45b58b65124e084c10580a7020603cc11b8b21161a048405a80df16ee0a744be803480ab032c004800d0c16040c07980551af619ea00ec541003901be006806f011b041c048406f888a003430580fd15d6246c04640098022183458a84031082003407e810700fa03242e785d300de00240498b35083a004a004c01115d62bbc0f4800880df173c43c405780ae00340798107002218342e78f5b082e01ba048c0fd15ed003600880a5016616841cc8b5307362d641c98b5516ae00445a7860b0c1a173c2e9809116320c6426b88cb083e0b640758b051166003421d8243147502ce0598e7d16a902ce5ab807d01660dc45a940b38c1617442e9803f06ba0c9442083c4814b004430585a101660e6c0528b551b52041427140a580221684059839b00fa2d3c5ab80a5098e182c2e885d300a20f3c1b88b53020a00fc1ae84e316320c941f883c50dd636ac0ee8b5081672d5c00885a10c16139c5ac80d101662d52068c22707262d4c1be807c816700445ab85a106ee024403e40a380221672049c5d10b9e174c07b401d8b42004600880af02190046008860b1ae5004604980110c1617441cd8975003a065405180b3012600442cb85b906121872059c5d10ba603445ac807f1f59028e1508b59011a2cb201acb0d16422dc45a08b6116d62bdc14280a3044a0f3c01a4093812608b40594093812602ce00e8354812716e42df822f003a0a5c085409181da0e4c1cd80f9160a2d545ac843b025102362e885cf0ba622cc33d81871f5a2aaa008c0af0192024408880c9002217442e7801d032a249c59880b3012602342e788fb17ae2d7a059c5b90165044606480110b9e205c048801d205236ec6b48b4711f5024600e80908193174c023408d8c1a0a840688255049e0b840a8831280230234088860b00221dc41df408d8ba6011c30585d10b7216fc30685cf0226007412d8975032a134c4938fbf0e7202cc04685990c3e32fc59781a917722c0459382850191044e08980ab0022182c1e241138d0a205c2dc8097045e08c430e41118126022418740d18ba2173c0ca80d0821b182c1fe410b8b9e0aa42e885d3032a2cb407bc047124d02c6058815e812317442e7895280fb01f4063811480fb03dc08a811f118a024403e40f7822a001411e80471189024606b81148107234402388fd0a0a05cc0198cf311f211dc46e84050229011e023808301ee01f40b9810b0bfa24dc048410b808e) (ReplayFast.packedGroup 6 0x13406381950d16006409780530136125430c808680a7014c1b1405f809a0b4c05c4051894e35cc00685e315fa0cac02885970202106a028c00d094e178c05c804d0bee0234169404d801a3f9c00684a71f0a178c00c812f15fa031c6b9804d0d16164c0288065012e1a6403c83c5079208341988f3900be1af2032c4a7010a04f426184950c9a083403d836280a3178c2cb85f5020e17da026c00d1bea1674128841a803304bc00685e3014a10240ce8d850032103c06384a7017207e41008dcb016d012e3ed8ad5174501260c48d3d0d461a7439f86b104c60662020c49b0a8a04340f684ad01f100366b3800d008200ae154812b000100360948015005602542c58195024e01242e080310aea0034659892b0abe30a45fa85371859012674e858b174637cc0a28e93045e39ac0458100805704a402384f30092003405f892b0262049c0908bf10055012609484f3002a05cc0198049017a067c03f40498066040c09484f3030615fc02480df02121ea42c186ac809304a42ef89e905d61a8c34e81310e6a1aa40a58ced0a820b546b18f1c808b035c03281290552042c0c18049019900ae0158d3d017900ae7b68d3d01bd005600a80c9008a04c4015804b0252151c03f404b802a032401580b300de1e0425580450262013402384ed02b2012c2d085990b061644094824d071a177439880ab0a72382c1af84bf068201f47038032809705640098015019200ac059804d0096111402380450262014403483370ffe1cac37f8f1708c603b2034c0690f0212ac0228ca7015619d481e8341067d01a60ac804d08da012a028c159009a012c00a80c9008a04c402384ed0842167439885830252177429c835f00fa0e540d281270c5d00ae01580c9008a04c40c4806f0f0212ac026804702b201a4019903d06820e3419f80ab0b4201442a08b4c80d305640268463009500ae064804502620624037878102b201340258015008e179c5388925207a025c1c68077015616842ce85410b062d7427b825f073e069401580690121018604f861c802b03240bc8973002a1f7402ac0330c3d013602a858b008a00342cc86751d3a032402640559d3a0324019804da07a0182025c73312e6360a021cf7d00860134014c2cf005a30140018f39030205b40a6802900f6012a026c043008e00b4098857d059e010400180130bfe015403a820b047e05cc16a8c9b0195010e06782cf008601d402a8233059e299400186db03b60b22021c075008604c42d5802c808701f4001801300aa010c02381290a8a13ac054804d019e05fc28b872b0dfe114c09940a9867a0132021c0550ac2010a03ac1d100aa011c0168131000604640e180750a82163c2cc407583a200b417780e88087000c0098119008e17f40168f7d026215f43a786fb026604c4229804c802b04dc00a8043008201540584043802a096409b80411cd6179c021804514d240f409880471ada15bc06a8071971a03da021c041026e02c400ac5a1000a04c40208137008601c42d08541002a3a4c17a859d008e057c4e185830c3202a403a820d13de070c0a383c880eb05fc68f84f7041e42a41cf8dcf0719006e00c801b0e9a25e2038c2f90b261672021c015026e01041678c011252057c4e180a901a6083c65d817f0386011c016813109da15f42fe80431f2a272c2a08d4080873df40b94015808204dc021859d1d26185403a8014808701d402b40418082095c0078dea808301046da80468083003c09882d104ae16842ce85410b06010473180710429010652982570b3a00346ab90391ac2010411b816f00664262020c00f02620b4412b85a10a82355c81c82ad03561a8c5bd820f02fe010c0c084ef05420102038c1c300e1001e00388188267001c4784131800e23da06dc00701b504ae00382348177001c05d40e9800e03a2094c00711f5049e0038926824b001c3fa4123800e08ea090c00709a504660038a0e822b001c3f64113800e20c2088c007101d043600389dc8217001c4304103800e21e207cc00713a503de00387ce81db001c4c540eb800e268a072c0070fc1038e00389ea81bf001c4d940d5800e2032066c00712cd032e00388b4817b001c48f40b3800e264203fc00712150146003888e809b001c4694047800e23f2008c5e705de109c176826b059e3b140168057107e0d9c0598116800f001c2f4804701ae0042020cfb3049100ae35083950349005681e815900ba1e041c682d300f20cfa003c015000e00aa01bc92104e2025a003c007008e17a446c800d00fa23cc2af8e1b006d00ae47a8007808e00ac7be8006805700ac05e807d00fe03343ab87030eb21cec34f872501ca001c0ef80d5094e037c30383390d1a062c07187ff066e03ac0768d4d031a31ac02080cb073e09ec2d482670446013402884430fed03b607580e300fe03343ac8725017a01f47e3889481d7038c03f80cd0eb2039439287ff066e035434f8d3f0196353402340df81be038e015807f019a1d6434f88a1126e34f206fc07f019a34ec3ac40d5805602f403e807f019a1d6434f87570026038c06f8d3d01d603b406a85091b1503b6075807f019a1d6406f802b03c62372075c07f019a1d6434f80df1a7a061c009802b0eae181c07580d50512202c46d40eb89da217a06fc0df030e213206fc07f01ca03343ac802b0e4a))) (q (q (ReplayFast.packedGroup 6 0x37cc0bb82c501c233ac2e185c10062183c0ea81290aea066c1cf83e3098a050c00c801f00f9006609884eb00362534071836102190006002800d0a82005400080310bc6003e05f8018800300440038009001a1874780800f010a04e4011806d000200842ac8192800300342cb8005018e157426881950002013c7938be7181a304c6018c0f01420f3c0404023800a02fc8328021800a00342a080150033011c08c8018803704c405d818904c203ac38880b2801f00e400740118026002c0038009000a00340338e23107e04fc08b811d00460094139801b1962004401090110c3a012c026803503b2382c06380450a3e02640238c11181a2f1c4a68bf917a60e8409640218036001c004813f022e09cc011811d107e001400680150062184c56a81d90586183c2ce8dd10861006e00a858b1be617046bf4011802e04fc02586130021005e0058007018e0aa2008c007001633ac154400b802a001c0048a01000a2ccc16f82cd00061dbc01980611bd9001e002800d023e00840138597000e0b942af8ed1036e03c40084007801a006c02e8021000a047c169855f1c7a09ac177800d0042001c002811f14e2179c00b85f30692194441f800a804f006c002848f1e820bbc01e4021800a047c006855d025204c4010848f1e820b5408180cb05ae042a010c00d000a047c2ae81270262001c023801b0bce15042c1805d0e46070c01082d305de38f455982ed0006012a010c007001a1574002811f003601742cb85e7059a012425d401b800e001408f800d0a82126c00d855d008e006600c81308037183c00285e70036123c30d82f7017200542628cc1011e087a00dc60f01720034002811f0abe2fbc2cb85910bce001c307801b0be627e40ce8a71002a029c07384c5003b065469c810500d621c47938c168037001408f800d002f179c67c855e802329c400685f30529001e0028a710bce162c74e8a1d1be62e8c0bd814507c6025c0578e92800b00140038ba31be605142c5800d002a04bc74984c5075215e40fd8dd10785001e2f3805b0011001600680050a82001c2f385e301d1001e0038009002e015c167800d000a0054001876f0022187430d82f30086012c2ae859d00520bcc34384c51eee006c66181fb0786169c048801d0145006e16782bb0076084403d833480230034002800700120b3c3b78003002e015c2c185970052082c5cc821503860ef403d83bb00de0cd412f86870aba0162003c02f0036001c57e800d000a04c40088041094e00342a08037039e01e42c183c907b20f12003c015003600bc08c800d000a04c42a08006803701440088bef001a1574002802100a62bf4013803716fe073c03c801b0e3a03640484053801a2fbc2ae80050042357c1528a71014e039c0298079040e0582029c3c51eee0e32028c01117de00342ae8a71000a183c05c80b501ba00ee30783bd14c60842017c00d000a005402388f517de020a007c015098900362d08c55005e004c0068009047e0144063811f0076003c7df8129008e096421384f305aa248408880d502260bfc1ff85dd20ae1b02028cc55001a00242f38015005e3f14098804702322834003c0071f3100de2f38afd14e200da024c0470262039402480d480831dec06a804700e204c2017c00d0012179c2d090e515fa00bc26180c2805f1684006800914e2179c57e90e5084e0bdc482402784b2179c57e892104e235b2006c00d00ae005c2cc85a10b2235b41798027094a130c02a402d91b221540178882804f005400680170b3216442d08d6d01820bcc12c858318aa00b41679007004e00cc037806900ca097c05685f7058e011c0e18052804f3df4006cc55002a017c03985c30062178c05f8129008e04c4006805108ce009c03e8545020e03d407f8431008216642d0861509161a0a028c01500e600c462a8b090c261662013c0730bc6005419b8129006202fc098807d0a8a315402385fd02420464753400d98aa017c03985e3002a00c405f800d1ab216642d08591120a009c1668d1a804f01cc30a858300a2315400a8031017e178c0908131008e171437082c3004e070c7f1873d0e4e01d419b8127024501d61ce80d080a3005403980310b8a170c62a867f00a2390c217860f0e821664013836c80e740447df85a100e640c468d890480e7168462a82df166637b412d90b7015901be0348bb91c1501a630d861f05e6382a032c1690551017e2f382ef0072315471e82ed21a606c202cc04700a7004c2ff81290262036c11481251ece3f8a028c5c3085600c2025c117191a03140284019824e3e6200bce9d005a0b3c602400d8ef604a4023813101ca0454279810e8013002486b800c801300342f180150012006406380530096005c3f8855d00b1014e0068469001a178c00c801500a63d746608ce700121d4c3e580650e01012e0048019001a178c00a804a80a700342f1805300121d4c4318ce700be1f2c032c627095a40dc84b83c905a6224c18e82011d8d017e0298701001a178c004886319ce1f2a029c469001900260068ed108d20034029855d001202247bb87cb18f9002600685e303ce014c76885f30aba006406381010b1600242cb809d026a40e41e283bf00ee024c1ae40539c120032028ccdb0069013603981b2803301442ce800d0bc6129c6b9805f029202142d08ed10be6) (ReplayFast.packedGroup 3 0x4008858b0c3203ec00685970aba001400a80170be60064234803f01220aec00e40199a720f0a00bc00f0bc6001c2fc80c70012000417980110b16012c30c80fb001a157403e8005032a34e407e80f3005a3c9c1af8b2b175a2f746118c2701de3082008c00f018e0014793800f0bc600342ae8687001e178c30d800d0aba00140638195000e1a2c60c85f300fa003400a8cc10031003e0008007001608e40154001800a00342a0801500021a2430f8f5d001e00c2000c001002e00140068015198200442ae84d10be6065403e8f270033327c03140118016001c15440018022004c0038009000a005400080d70b16)) (q (ReplayFast.packedGroup 2 0x3c063800105aa002c00380050a820054009801713da26940e38a4a802f00540068541000a003c06380110026005c0b28874802f0014005800f000e00540068541018e0044009800900020bc41aa89b91eda3a4c5264013802617fc42c890702362542008c00d001e15742f18687001e178c06380070012) (ReplayFast.packedGroup 0 0xe00240018011001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25473 : (runProg 6 (evenMask 217) (s25473,get4 s25473 0) p25473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h68 h76 h78 h84 h90 h102 h104 h107 h115 h120 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4396,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1110,Z5528,Z1110,Z1110⟩,⟨(R u57 Z2097 57),Z7510,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z317 7),(R (R Z4956 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,Z5762,Z1341,Z1341⟩,Z2318,Z3509⟩,⟨⟨(R u76 Z588 76),(R Z5061 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6178,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2551 121),Z3715⟩,⟨⟨(R u26 Z873 26),Z5256,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1832,Z6885,Z1832,Z1832⟩,(R u62 Z2790 62),(R (R Z4056 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),(R Z5577 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2154,Z7546,Z2154,Z2154⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z4975 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u76 Z1426 76),(R Z5796 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u62 Z2360 62),Z3566⟩,⟨⟨(R u7 Z710 7),(R Z5117 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z6334,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2596,Z3763⟩,⟨⟨Z926,Z5294,Z926,Z926⟩,⟨Z1885,Z6918,Z1885,Z1885⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z4097 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4659,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1183,Z5626,Z1183,Z1183⟩,⟨Z2210,(R Z7595 u28 28),Z2210,Z2210⟩,Z3376⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4997 u14 14) u78 78) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1490,Z5833,Z1490,Z1490⟩,(R u127 Z2441 127),Z3614⟩,⟨⟨(R u71 Z748 71),(R (R Z5163 u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1735 u38 38),Z6434,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2666,Z3809⟩,⟨⟨(R (R Z996 u4 4) u28 28),Z5447,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R (R u102 Z1972 102) u104 104),Z7023,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u121 Z2955 121),(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5676 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2280,(R (R Z7760 u28 28) u104 104),Z2280,Z2280⟩,Z3427⟩,⟨⟨(R Z518 u12 12),(R (R Z5029 u14 14) u78 78),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1584,(R Z6082 u104 104),Z1584,Z1584⟩,(R Z2503 u128 128),Z3658⟩,⟨⟨Z811,Z5215,Z811,Z811⟩,⟨Z1787,Z6586,Z1787,Z1787⟩,Z2719,Z3863⟩,⟨⟨Z1077,Z5482,Z1077,Z1077⟩,⟨(R u71 Z2016 71),(R Z7322 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3034 57),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4407,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1119,(R Z5546 u115 115),Z1119,Z1119⟩,⟨(R u121 Z2115 121),Z7518,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z322 71),(R (R Z4960 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),Z5770,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2325,Z3522⟩,⟨⟨(R u76 Z595 76),(R Z5069 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1637,Z6206,Z1637,Z1637⟩,Z2567,Z3722⟩,⟨⟨(R u26 Z882 26),Z5273,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1843 u4 4),Z6889,(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R (R Z2849 u56 56) u63 63),(R (R Z4067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4584,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1149 7),(R Z5589 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,Z7550,Z2166,Z2166⟩,Z3321⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4982 u14 14) u78 78) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5802 u107 107) u115 115),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u126 Z2386 126),Z3572⟩,⟨⟨(R u7 Z719 7),(R Z5131 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z6351,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2610,Z3780⟩,⟨⟨Z943,Z5308,Z943,Z943⟩,⟨(R u102 Z1900 102),(R Z6949 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u57 Z2941 57),(R (R (R Z4104 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,(R Z5633 u115 115),Z1203,Z1203⟩,⟨Z2244,Z7639,Z2244,Z2244⟩,Z3384⟩,⟨⟨Z436,(R (R Z5013 u14 14) u78 78),Z436,Z436⟩,⟨(R Z1498 u125 125),(R Z5845 u115 115),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2455,Z3620⟩,⟨⟨Z758,(R Z5170 u84 84),Z758,Z758⟩,⟨Z1740,(R Z6454 u28 28),Z1740,Z1740⟩,Z2674,Z3833⟩,⟨⟨Z1046,Z5465,Z1046,Z1046⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z7088,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u121 Z2962 121),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4925 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),Z5689,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2284 76),(R Z7768 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3446⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5034 u14 14) u78 78),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u127 Z1589 127),Z6110,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2507,Z3670⟩,⟨⟨(R u1 Z825 1),Z5223,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1815 u67 67) u107 107) u115 115),(R Z6634 u104 104),(R (R (R Z1815 u67 67) u107 107) u115 115),(R (R (R Z1815 u67 67) u107 107) u115 115)⟩,Z2743,Z3873⟩,⟨⟨Z1088,Z5490,Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z7413 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3071,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4484,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1127 u118 118),(R Z5557 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2128 121),(R Z7525 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z330 71),(R (R Z4966 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,Z5777,Z1375,Z1375⟩,Z2336,Z3530⟩,⟨⟨Z641,(R Z5095 u84 84),Z641,Z641⟩,⟨(R Z1654 u128 128),Z6226,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2579,Z3733⟩,⟨⟨Z909,(R Z5283 u107 107),Z909,Z909⟩,⟨(R u68 Z1853 68),Z6893,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u127 (R u120 Z2859 120) 127),(R (R Z4076 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4616 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1165 71),Z5611,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,(R Z7578 u28 28),Z2187,Z2187⟩,Z3326⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4986 u14 14) u78 78) u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1470 u30 30),(R Z5812 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2402,Z3589⟩,⟨⟨(R u7 Z725 7),(R Z5150 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z6374,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2620,Z3786⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u115 115),Z5425,(R (R (R Z968 u67 67) u84 84) u115 115),(R (R (R Z968 u67 67) u84 84) u115 115)⟩,⟨Z1911,Z6955,Z1911,Z1911⟩,(R u57 Z2945 57),(R (R Z4116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1212 120),Z5665,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2250,(R Z7735 u28 28),Z2250,Z2250⟩,Z3390⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z5017 u14 14) u78 78),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u126 Z1541 126),(R Z5864 u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2465,Z3641⟩,⟨⟨(R u76 Z790 76),(R (R Z5178 u84 84) u115 115),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1749 102),(R Z6534 u28 28),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2681,Z3840⟩,⟨⟨Z1058,Z5469,Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z7203,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2996 121) 126),Z4195⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4930 u14 14) u78 78),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u121 Z1279 121),(R Z5698 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2288 76),(R Z7808 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3471⟩,⟨⟨(R u76 Z579 76),(R (R Z5040 u14 14) u78 78),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u127 Z1594 127),(R Z6130 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u57 Z2516 57),Z3692⟩,⟨⟨(R u65 Z847 65),Z5239,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R Z6674 u104 104),Z1819,Z1819⟩,Z2758,Z3877⟩,⟨⟨(R Z1098 u30 30),Z5497,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2054 u38 38) u56 56),Z7489,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4553 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),Z5564,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2141,(R Z7530 u28 28),Z2141,Z2141⟩,(R u127 Z3257 127)⟩,⟨⟨Z334,(R (R Z4971 u14 14) u78 78),Z334,Z334⟩,⟨Z1390,(R Z5790 u107 107),Z1390,Z1390⟩,(R Z2346 u125 125),Z3546⟩,⟨⟨(R Z649 u78 78),(R Z5103 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1658 u128 128),(R Z6310 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R Z2585 u58 58),Z3741⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5288,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u68 Z1860 68),Z6897,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R Z4091 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4635,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1172 71),(R Z5617 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,(R Z7591 u28 28),Z2196,Z2196⟩,Z3339⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4993 u14 14) u78 78) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1481,Z5824,Z1481,Z1481⟩,(R u127 Z2430 127),Z3595⟩,⟨⟨(R u71 Z740 71),(R Z5155 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1715,(R Z6410 u28 28),Z1715,Z1715⟩,Z2634,Z3801⟩,⟨⟨Z977,(R Z5438 u115 115),Z977,Z977⟩,⟨(R u102 Z1957 102),Z6978,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2949 121),(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R (R Z4914 u14 14) u78 78) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u120 Z1224 120),Z5670,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2259,(R Z7750 u28 28),Z2259,Z2259⟩,Z3420⟩,⟨⟨Z493,(R (R (R Z5023 u14 14) u78 78) u107 107),Z493,Z493⟩,⟨Z1559,Z6046,Z1559,Z1559⟩,(R Z2477 u64 64),Z3647⟩,⟨⟨(R u76 Z802 76),Z5210,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 Z1756 102),(R Z6554 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u120 Z2704 120),Z3859⟩,⟨⟨Z1072,(R Z5475 u107 107),Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z7308,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3021 57),Z4223⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z4935 u14 14) u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5755 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2302,(R Z7825 u104 104),Z2302,Z2302⟩,Z3501⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R (R Z5047 u14 14) u78 78) u115 115),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1600,Z6158,Z1600,Z1600⟩,(R u121 Z2538 121),Z3708⟩,⟨⟨(R u65 Z854 65),Z5251,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,Z6694,Z1824,Z1824⟩,(R (R Z2769 u118 118) u125 125),(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨Z1104,Z5522,Z1104,Z1104⟩,⟨(R u57 Z2086 57),(R Z7502 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3120 u128 128),(R Z4387 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4399,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1113,(R Z5542 u107 107),Z1113,Z1113⟩,⟨(R u57 Z2099 57),(R Z7512 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4957 u14 14) u78 78) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1355,Z5764,Z1355,Z1355⟩,Z2319,Z3512⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z5065 u84 84),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6182,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2556 u115 115),Z3716⟩,⟨⟨(R u26 Z875 26),Z5269,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1835,Z6886,Z1835,Z1835⟩,Z2825,(R (R Z4061 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4567,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R Z5579 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u58 58),(R Z7547 u104 104),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3317⟩,⟨⟨(R u7 Z343 7),(R (R Z4977 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1427,(R (R Z5797 u107 107) u115 115),Z1427,Z1427⟩,(R u126 Z2377 126),Z3568⟩,⟨⟨(R u7 Z713 7),(R Z5119 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z6338,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2602,Z3775⟩,⟨⟨Z935,Z5296,Z935,Z935⟩,⟨(R Z1893 u38 38),Z6920,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u57 Z2938 57),(R (R Z4099 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4667,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,(R Z5627 u115 115),Z1187,Z1187⟩,⟨Z2213,(R Z7596 u28 28),Z2213,Z2213⟩,Z3378⟩,⟨⟨(R u65 Z424 65),(R (R Z4998 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1495 u125 125),(R Z5838 u115 115),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u127 Z2443 127),Z3615⟩,⟨⟨(R u71 Z749 71),(R Z5166 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1737 u38 38),Z6438,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2668,Z3823⟩,⟨⟨Z1023,(R Z5449 u115 115),Z1023,Z1023⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z7039,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u121 Z2956 121),(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4922 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5678 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u76 Z2281 76),(R Z7764 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3430⟩,⟨⟨(R u76 Z520 76),(R (R Z5030 u14 14) u78 78),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1585,Z6086,Z1585,Z1585⟩,(R (R Z2504 u104 104) u128 128),Z3661⟩,⟨⟨(R u1 Z814 1),Z5216,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z6610 u104 104),Z1788,Z1788⟩,Z2735,Z3864⟩,⟨⟨Z1079,Z5486,Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z7337,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R u121 Z3045 121) 127),Z4315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4408,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1124 u118 118),Z5549,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2117 121),Z7520,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4961 u14 14) u78 78) u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),Z5772,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2330,Z3524⟩,⟨⟨Z599,(R Z5071 u84 84),Z599,Z599⟩,⟨Z1640,(R Z6214 u104 104),Z1640,Z1640⟩,Z2570,Z3725⟩,⟨⟨(R u26 Z884 26),Z5275,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1846,Z6890,Z1846,Z1846⟩,(R u127 (R u120 Z2853 120) 127),(R (R Z4068 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4595 u107 107),Z35,Z35⟩,⟨(R u71 Z1158 71),Z5591,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,(R Z7557 u104 104),Z2183,Z2183⟩,Z3323⟩,⟨⟨(R u71 Z363 71),(R (R Z4983 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,(R Z5805 u107 107),Z1447,Z1447⟩,(R u126 (R u102 Z2388 102) 126),Z3574⟩,⟨⟨(R u7 Z720 7),(R Z5136 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z6354,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2611 u118 118),Z3782⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5419,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u102 Z1902 102),Z6950,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u57 Z2942 57),(R (R Z4107 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1205 u56 56),(R Z5638 u115 115),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2245,Z7674,Z2245,Z2245⟩,Z3385⟩,⟨⟨Z440,(R (R Z5014 u14 14) u78 78),Z440,Z440⟩,⟨(R Z1499 u125 125),Z5848,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2459,Z3632⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5172 u84 84),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u102 Z1743 102),Z6478,(R u102 Z1743 102),(R u102 Z1743 102)⟩,Z2675,Z3835⟩,⟨⟨Z1051,Z5466,Z1051,Z1051⟩,⟨Z1977,Z7091,Z1977,Z1977⟩,(R u121 Z2963 121),(R (R Z4172 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4927 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1274 121),Z5691,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2285,(R Z7798 u104 104),Z2285,Z2285⟩,Z3449⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R (R Z5036 u14 14) u78 78),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1590,Z6114,Z1590,Z1590⟩,(R u57 Z2509 57),Z3689⟩,⟨⟨(R u65 Z840 65),Z5227,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1816 u67 67) u107 107) u115 115),Z6638,(R (R (R Z1816 u67 67) u107 107) u115 115),(R (R (R Z1816 u67 67) u107 107) u115 115)⟩,Z2744,Z3874⟩,⟨⟨Z1089,Z5492,Z1089,Z1089⟩,⟨(R u71 Z2023 71),(R Z7447 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3092 u58 58) u64 64),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4492,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1128 u118 118),Z5560,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2131 u107 107),(R (R Z7526 u28 28) u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z331 71),(R (R Z4967 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,(R Z5779 u115 115),Z1384,Z1384⟩,(R Z2342 u125 125),Z3531⟩,⟨⟨Z644,(R Z5096 u84 84),Z644,Z644⟩,⟨(R Z1655 u128 128),Z6278,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R Z2581 u58 58),Z3735⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5285,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1854 68),Z6894,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u127 (R u120 Z2860 120) 127),(R (R Z4083 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4623,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1167 71),(R Z5612 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,(R Z7588 u28 28),Z2188,Z2188⟩,Z3327⟩,⟨⟨Z387,(R (R Z4987 u14 14) u78 78),Z387,Z387⟩,⟨(R Z1472 u30 30),Z5819,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2403,Z3591⟩,⟨⟨(R u71 Z733 71),(R Z5151 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R Z6382 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2623,Z3787⟩,⟨⟨(R (R Z969 u67 67) u115 115),Z5429,(R (R Z969 u67 67) u115 115),(R (R Z969 u67 67) u115 115)⟩,⟨Z1914,Z6958,Z1914,Z1914⟩,(R u57 Z2946 57),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R u120 Z1217 120),Z5666,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2253,(R Z7737 u28 28),Z2253,Z2253⟩,Z3413⟩,⟨⟨(R u76 Z470 76),(R (R Z5019 u14 14) u78 78),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5939,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,Z2467,Z3642⟩,⟨⟨(R u76 Z791 76),(R Z5181 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u102 Z1750 102),(R Z6538 u28 28),(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2682,Z3841⟩,⟨⟨Z1064,Z5471,Z1064,Z1064⟩,⟨(R u7 Z1987 7),(R Z7205 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2997 121) 126),Z4199⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4931 u14 14) u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u121 Z1280 121),(R Z5700 u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2289 u107 107),(R Z7810 u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3472⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R (R Z5042 u14 14) u78 78) u115 115),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u127 Z1595 127),Z6142,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u57 Z2518 57),Z3696⟩,⟨⟨(R u65 Z849 65),Z5248,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R Z6678 u104 104),Z1820,Z1820⟩,Z2761,Z3878⟩,⟨⟨(R Z1101 u30 30),(R Z5501 u115 115),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2055 u56 56),(R Z7491 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3117,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4555 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),Z5566,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2143,Z7539,Z2143,Z2143⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z336 7),(R (R Z4972 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1391,(R (R Z5791 u107 107) u115 115),Z1391,Z1391⟩,Z2348,Z3547⟩,⟨⟨Z651,(R (R Z5106 u84 84) u107 107),Z651,Z651⟩,⟨(R u1 Z1663 1),Z6318,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2586 u58 58),Z3754⟩,⟨⟨(R Z915 u90 90),Z5290,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u68 Z1864 68),Z6898,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z4092 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4644,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1174 71),(R Z5618 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,(R (R Z7592 u28 28) u104 104),Z2198,Z2198⟩,Z3372⟩,⟨⟨(R u1 Z398 1),(R (R Z4994 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,Z5826,Z1484,Z1484⟩,Z2431,Z3596⟩,⟨⟨(R u71 Z742 71),(R (R Z5157 u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,(R Z6411 u28 28),Z1720,Z1720⟩,Z2635,Z3803⟩,⟨⟨Z983,Z5444,Z983,Z983⟩,⟨(R u102 Z1959 102),(R Z6982 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u121 Z2951 121),(R Z4140 u84 84)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4915 u14 14) u78 78) u84 84),Z194,Z194⟩,⟨(R u120 Z1228 120),(R Z5673 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2264 u12 12),(R Z7751 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3422⟩,⟨⟨Z512,(R (R (R (R Z5024 u14 14) u78 78) u107 107) u115 115),Z512,Z512⟩,⟨(R Z1579 u63 63),Z6050,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2484,Z3649⟩,⟨⟨(R u76 Z803 76),Z5212,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1757 102),(R Z6558 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2706,Z3860⟩,⟨⟨Z1073,(R (R Z5476 u107 107) u115 115),Z1073,Z1073⟩,⟨(R u7 Z1995 7),Z7309,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3022 57),Z4225⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z4952 u14 14) u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5756 u107 107) u115 115),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2310,Z7828,Z2310,Z2310⟩,Z3503⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5049 u14 14) u78 78) u115 115),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1606,Z6162,Z1606,Z1606⟩,(R u121 Z2541 121),Z3710⟩,⟨⟨(R u65 Z856 65),Z5252,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,Z6698,Z1826,Z1826⟩,(R (R Z2770 u118 118) u125 125),(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨Z1105,(R Z5523 u107 107),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z7503,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3123 u128 128),(R Z4388 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4400,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1114,Z5544,Z1114,Z1114⟩,⟨(R u57 Z2100 57),Z7513,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z320 71),(R (R Z4958 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,Z5766,Z1358,Z1358⟩,Z2320,Z3519⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z5067 u84 84),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1633,(R Z6194 u28 28),Z1633,Z1633⟩,Z2560,Z3718⟩,⟨⟨Z877,Z5271,Z877,Z877⟩,⟨Z1839,Z6887,Z1839,Z1839⟩,Z2837,(R (R Z4063 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z5582,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u58 58),Z7548,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3318⟩,⟨⟨(R u7 Z344 7),(R (R Z4979 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u76 Z1430 76),(R Z5798 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u126 Z2380 126),Z3569⟩,⟨⟨(R u7 Z714 7),(R Z5128 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z6342,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2607 u118 118),Z3776⟩,⟨⟨Z938,(R Z5298 u115 115),Z938,Z938⟩,⟨(R Z1894 u38 38),(R Z6922 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u57 Z2939 57),(R (R Z4100 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4668,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,Z5630,Z1193,Z1193⟩,⟨Z2242,Z7614,Z2242,Z2242⟩,Z3380⟩,⟨⟨(R u65 Z430 65),(R (R Z5000 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u125 125),Z5841,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2449 u107 107),Z3616⟩,⟨⟨(R u71 Z751 71),(R (R Z5167 u84 84) u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1738 u38 38),Z6439,(R Z1738 u38 38),(R Z1738 u38 38)⟩,Z2669,Z3825⟩,⟨⟨Z1032,Z5452,Z1032,Z1032⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z7062,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R u121 Z2957 121),(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4923 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5682 u115 115),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2282,(R Z7765 u28 28),Z2282,Z2282⟩,Z3443⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5031 u14 14) u78 78) u115 115),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u127 Z1586 127),Z6090,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R (R Z2505 u104 104) u128 128),Z3663⟩,⟨⟨(R u1 Z817 1),Z5218,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,Z6614,Z1790,Z1790⟩,Z2740,Z3866⟩,⟨⟨Z1082,Z5488,Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z7356 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3048 121),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4416,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1125 u118 118),(R Z5553 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2119 121),(R Z7522 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z4962 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,(R Z5774 u115 115),Z1369,Z1369⟩,Z2332,Z3527⟩,⟨⟨(R Z620 u14 14),(R Z5092 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1643,Z6218,Z1643,Z1643⟩,Z2572,Z3729⟩,⟨⟨Z887,(R Z5277 u107 107),Z887,Z887⟩,⟨Z1847,(R Z6891 u28 28),Z1847,Z1847⟩,(R u120 Z2854 120),(R (R Z4071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4596 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1161 71),(R Z5608 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z7566,Z2185,Z2185⟩,Z3324⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4984 u14 14) u78 78),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1461,(R (R Z5807 u107 107) u115 115),Z1461,Z1461⟩,(R u126 (R u102 Z2391 102) 126),Z3575⟩,⟨⟨(R u7 Z722 7),(R (R Z5148 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z6362 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2612 u118 118),Z3783⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u115 115),Z5423,(R (R (R Z966 u67 67) u84 84) u115 115),(R (R (R Z966 u67 67) u84 84) u115 115)⟩,⟨(R u102 Z1903 102),Z6952,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 Z2943 57),(R (R Z4108 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1207 u56 56),(R Z5643 u115 115),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2247,(R Z7691 u28 28),Z2247,Z2247⟩,Z3386⟩,⟨⟨(R u26 Z450 26),(R (R Z5015 u14 14) u78 78),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u126 Z1530 126),(R Z5855 u115 115),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2461,Z3635⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R Z5173 u84 84) u115 115),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u102 Z1744 102),Z6490,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2676,Z3837⟩,⟨⟨Z1053,Z5467,Z1053,Z1053⟩,⟨(R u7 Z1981 7),(R Z7097 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u121 Z2964 121) u125 125),(R Z4175 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4928 u14 14) u78 78) u107 107),Z247,Z247⟩,⟨(R u121 Z1276 121),Z5694,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2286 76),Z7799,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3469⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R (R Z5037 u14 14) u78 78) u115 115),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1591,Z6118,Z1591,Z1591⟩,(R u57 Z2512 57),Z3690⟩,⟨⟨(R u65 Z843 65),Z5233,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1817 u67 67) u107 107) u115 115),Z6642,(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R Z1817 u67 67) u107 107) u115 115)⟩,Z2745,Z3875⟩,⟨⟨Z1095,(R Z5494 u115 115),Z1095,Z1095⟩,⟨(R Z2052 u38 38),(R Z7449 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4496 u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z5561 u115 115),Z1129,Z1129⟩,⟨Z2136,(R Z7527 u28 28),Z2136,Z2136⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z332 71),(R (R Z4969 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1388,(R Z5781 u115 115),Z1388,Z1388⟩,(R Z2344 u125 125),Z3534⟩,⟨⟨(R Z646 u78 78),(R (R Z5097 u84 84) u115 115),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1656 u128 128),Z6294,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R Z2582 u58 58),Z3737⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5286,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1858,Z6895,Z1858,Z1858⟩,(R u127 Z2865 127),(R (R Z4084 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4627,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),Z5613,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2193,(R Z7589 u28 28),Z2193,Z2193⟩,Z3333⟩,⟨⟨(R u1 Z389 1),(R (R Z4989 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1475,Z5821,Z1475,Z1475⟩,Z2412,Z3593⟩,⟨⟨(R u71 Z736 71),(R (R Z5152 u84 84) u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,Z6386,Z1706,Z1706⟩,Z2629,Z3789⟩,⟨⟨Z971,Z5433,Z971,Z971⟩,⟨Z1923,(R Z6961 u28 28),Z1923,Z1923⟩,(R u57 Z2947 57),(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1222,(R Z5667 u115 115),Z1222,Z1222⟩,⟨Z2254,(R Z7739 u28 28),Z2254,Z2254⟩,Z3415⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5021 u14 14) u78 78) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,Z2469,Z3644⟩,⟨⟨Z794,(R (R Z5185 u84 84) u115 115),Z794,Z794⟩,⟨Z1752,(R Z6542 u28 28),Z1752,Z1752⟩,Z2686,Z3854⟩,⟨⟨Z1067,(R Z5473 u107 107),Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R Z7217 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3018,Z4200⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u38 38),(R (R (R Z4932 u14 14) u78 78) u115 115),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R Z1282 u90 90),Z5703,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z7813,Z2295,Z2295⟩,Z3475⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R Z5043 u14 14) u78 78),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u127 Z1597 127),(R Z6150 u104 104),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u57 Z2524 57),Z3703⟩,⟨⟨(R u65 Z851 65),(R Z5249 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R Z6682 u104 104),Z1821,Z1821⟩,(R (R Z2766 u118 118) u125 125),Z3879⟩,⟨⟨(R Z1102 u30 30),Z5504,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2056 u38 38) u56 56),Z7499,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R Z3118 u128 128),Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4556 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),Z5570,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,(R Z7541 u104 104),Z2145,Z2145⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z337 7),(R (R Z4973 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1392,(R Z5792 u107 107),Z1392,Z1392⟩,(R u62 Z2351 62),Z3563⟩,⟨⟨Z705,(R Z5107 u84 84),Z705,Z705⟩,⟨(R u1 Z1666 1),Z6322,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2589,Z3756⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5292,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1865 u104 104),Z6899,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z4095 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4649,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1175 71),(R Z5619 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,(R Z7593 u28 28),Z2204,Z2204⟩,Z3373⟩,⟨⟨(R u65 Z415 65),(R (R Z4995 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1485,(R Z5828 u115 115),Z1485,Z1485⟩,(R u127 Z2435 127),Z3612⟩,⟨⟨(R u71 Z745 71),(R (R Z5158 u84 84) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,Z6422,Z1726,Z1726⟩,Z2637,Z3805⟩,⟨⟨(R Z992 u28 28),(R Z5445 u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u102 Z1968 102),Z6988,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u121 Z2952 121),(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5674 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2268 u12 12),(R Z7752 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3424⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5025 u14 14) u78 78) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1580,(R Z6062 u28 28),Z1580,Z1580⟩,Z2493,Z3651⟩,⟨⟨Z804,(R Z5213 u107 107),Z804,Z804⟩,⟨Z1762,(R Z6562 u28 28),Z1762,Z1762⟩,(R u120 Z2709 120),Z3861⟩,⟨⟨Z1075,(R Z5479 u107 107),Z1075,Z1075⟩,⟨(R u7 Z1996 7),Z7313,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3032 57),Z4227⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z4953 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5757 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2313,(R Z7844 u104 104),Z2313,Z2313⟩,Z3505⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z5052 u14 14) u78 78),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1614,Z6166,Z1614,Z1614⟩,(R u121 Z2542 121),Z3712⟩,⟨⟨Z859,(R Z5253 u115 115),Z859,Z859⟩,⟨Z1829,Z6702,Z1829,Z1829⟩,(R u62 Z2777 62),(R (R Z4053 u14 14) u78 78)⟩,⟨⟨Z1107,Z5524,Z1107,Z1107⟩,⟨(R u57 Z2093 57),Z7506,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u62 (R u57 Z3129 57) 62),Z4391⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4404 u115 115),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1116,Z5545,Z1116,Z1116⟩,⟨Z2105,Z7515,Z2105,Z2105⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z321 71),(R (R Z4959 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),Z5768,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2321,Z3521⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z5068 u84 84) u115 115),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1634,Z6202,Z1634,Z1634⟩,Z2566,Z3719⟩,⟨⟨(R u26 Z879 26),(R Z5272 u115 115),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1842 u4 4),Z6888,(R Z1842 u4 4),(R Z1842 u4 4)⟩,Z2838,(R (R Z4064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4575,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),Z5588,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u58 58),Z7549,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3319⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4981 u14 14) u78 78),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u76 Z1439 76),(R Z5800 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u126 (R u102 Z2382 102) 126),Z3570⟩,⟨⟨(R u7 Z716 7),(R (R Z5129 u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z6350,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2608 u118 118),Z3778⟩,⟨⟨Z940,Z5301,Z940,Z940⟩,⟨(R u102 Z1899 102),Z6947,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u57 Z2940 57),(R (R (R Z4103 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4676 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1194,Z5632,Z1194,Z1194⟩,⟨Z2243,(R Z7633 u28 28),Z2243,Z2243⟩,Z3382⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5012 u14 14) u78 78) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1497 u125 125),(R Z5843 u115 115),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2454,Z3619⟩,⟨⟨Z754,(R Z5168 u84 84),Z754,Z754⟩,⟨(R u102 Z1739 102),Z6446,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2670,Z3830⟩,⟨⟨Z1044,(R Z5464 u107 107),Z1044,Z1044⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7085 u28 28),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u121 Z2961 121),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4924 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5688 u115 115),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u76 Z2283 76),(R Z7766 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3445⟩,⟨⟨(R u76 Z525 76),(R (R Z5032 u14 14) u78 78),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u127 Z1588 127),Z6102,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R Z2506 u104 104) u128 128),Z3665⟩,⟨⟨(R u1 Z823 1),Z5220,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6622,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,Z2741,Z3868⟩,⟨⟨Z1083,(R Z5489 u115 115),Z1083,Z1083⟩,⟨(R u71 Z2021 71),(R Z7401 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u121 Z3057 121) 127),Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4464,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1126 u118 118),(R (R Z5554 u107 107) u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2126 121),(R Z7524 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z326 71),(R (R Z4964 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,Z5775,Z1372,Z1372⟩,Z2334,Z3528⟩,⟨⟨(R Z621 u14 14),(R Z5094 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1646,Z6222,Z1646,Z1646⟩,Z2576,Z3732⟩,⟨⟨Z897,(R Z5278 u107 107),Z897,Z897⟩,⟨(R u68 Z1848 68),Z6892,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 Z2855 120),(R (R Z4075 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4600 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1163 71),Z5610,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,(R Z7568 u28 28),Z2186,Z2186⟩,Z3325⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4985 u14 14) u78 78),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1469 u30 30),(R (R Z5809 u107 107) u115 115),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2401,Z3579⟩,⟨⟨(R u7 Z723 7),(R Z5149 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z6366,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2619,Z3784⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u115 115),Z5424,(R (R (R Z967 u67 67) u84 84) u115 115),(R (R (R Z967 u67 67) u84 84) u115 115)⟩,⟨(R u102 Z1905 102),Z6953,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z2944 57),(R (R Z4115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1210,(R Z5663 u107 107),Z1210,Z1210⟩,⟨Z2248,(R Z7693 u28 28),Z2248,Z2248⟩,Z3388⟩,⟨⟨(R u26 Z460 26),(R (R (R Z5016 u14 14) u78 78) u115 115),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u126 Z1535 126),Z5858,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2463,Z3637⟩,⟨⟨(R Z783 u12 12),(R Z5176 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1746,(R Z6494 u28 28),Z1746,Z1746⟩,Z2680,Z3839⟩,⟨⟨Z1054,(R Z5468 u115 115),Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z7112,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4929 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1277 121),Z5696,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),Z7801,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3470⟩,⟨⟨(R u76 Z578 76),(R (R Z5038 u14 14) u78 78),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u127 Z1592 127),Z6126,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u57 Z2515 57),Z3691⟩,⟨⟨(R u65 Z845 65),Z5237,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z6650,Z1818,Z1818⟩,Z2757,Z3876⟩,⟨⟨(R Z1097 u30 30),Z5495,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7480 u104 104),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),Z5562,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2140,(R Z7528 u28 28),Z2140,Z2140⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4970 u14 14) u78 78) u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1389,Z5784,Z1389,Z1389⟩,(R Z2345 u125 125),Z3545⟩,⟨⟨(R Z647 u78 78),(R Z5100 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1657 u128 128),Z6302,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R Z2584 u58 58),Z3739⟩,⟨⟨(R Z913 u84 84),(R Z5287 u115 115),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u68 Z1859 68),(R Z6896 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 Z2911 120),(R (R (R Z4087 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4628,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1171 71),Z5615,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,(R Z7590 u28 28),Z2194,Z2194⟩,Z3337⟩,⟨⟨(R u1 Z392 1),(R (R Z4992 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1476,(R Z5823 u115 115),Z1476,Z1476⟩,(R Z2426 u63 63),Z3594⟩,⟨⟨(R u71 Z739 71),(R Z5153 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z6394,Z1712,Z1712⟩,Z2632,Z3792⟩,⟨⟨Z974,Z5435,Z974,Z974⟩,⟨(R u102 Z1955 102),(R Z6972 u28 28),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R (R u57 Z2948 57) u58 58),(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R u120 Z1223 120),Z5668,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2256,(R Z7744 u28 28),Z2256,Z2256⟩,Z3417⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z5022 u14 14) u78 78) u107 107),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1554,Z6034,Z1554,Z1554⟩,Z2472,Z3645⟩,⟨⟨(R u76 Z801 76),(R Z5188 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1755 102),(R (R Z6550 u28 28) u104 104),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u120 Z2703 120),Z3858⟩,⟨⟨Z1070,(R Z5474 u107 107),Z1070,Z1070⟩,⟨(R u7 Z1992 7),(R Z7255 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3020 57),Z4215⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R Z4933 u14 14) u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1296 26),(R Z5754 u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2300,(R Z7823 u104 104),Z2300,Z2300⟩,Z3491⟩,⟨⟨(R u76 Z582 76),(R (R Z5045 u14 14) u78 78),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u127 Z1598 127),Z6154,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u57 Z2525 57),Z3707⟩,⟨⟨(R u65 Z853 65),Z5250,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,Z6690,Z1823,Z1823⟩,(R (R Z2767 u118 118) u125 125),Z3881⟩,⟨⟨Z1103,Z5513,Z1103,Z1103⟩,⟨Z2083,Z7501,Z2083,Z2083⟩,(R Z3119 u128 128),(R Z4385 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4559,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),Z5573,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z7542,Z2151,Z2151⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4974 u14 14) u78 78) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1393,(R Z5794 u107 107),Z1393,Z1393⟩,(R u62 Z2354 62),Z3564⟩,⟨⟨(R u7 Z707 7),(R Z5113 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1668 1),(R Z6330 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2590,Z3762⟩,⟨⟨Z917,(R Z5293 u115 115),Z917,Z917⟩,⟨Z1871,Z6900,Z1871,Z1871⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R Z4096 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4651,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1182,(R (R Z5620 u107 107) u115 115),Z1182,Z1182⟩,⟨Z2207,(R Z7594 u28 28),Z2207,Z2207⟩,Z3375⟩,⟨⟨(R u65 Z418 65),(R (R Z4996 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,(R Z5830 u115 115),Z1487,Z1487⟩,(R u127 Z2437 127),Z3613⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5160 u84 84) u107 107) u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1734 u38 38),Z6423,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2639,Z3806⟩,⟨⟨(R (R Z994 u4 4) u28 28),Z5446,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6997 u28 28),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R u121 Z2953 121),(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4917 u14 14) u78 78) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R (R Z5675 u107 107) u115 115),Z1235,Z1235⟩,⟨Z2279,(R Z7753 u28 28),Z2279,Z2279⟩,Z3425⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5027 u14 14) u78 78) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u127 Z1583 127),Z6074,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z2501 u104 104) u128 128),Z3656⟩,⟨⟨(R Z808 u78 78),Z5214,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1773,(R Z6566 u28 28),Z1773,Z1773⟩,(R (R Z2716 u84 84) u115 115),Z3862⟩,⟨⟨Z1076,Z5481,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z7314,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3033 57),Z4231⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4954 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5759 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2316,Z3506⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z5058 u84 84),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6174,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2550 121),Z3713⟩,⟨⟨Z864,Z5254,Z864,Z864⟩,⟨Z1830,Z6884,Z1830,Z1830⟩,(R u62 Z2781 62),(R (R Z4055 u14 14) u78 78)⟩,⟨⟨Z1108,(R Z5527 u115 115),Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z7508,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z3130 57) 62),Z4392⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25473 ok25473)
