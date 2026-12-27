import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s35709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 6493992588950267789338) (lf 57349)) (node (lf 123708011454609) (lf 109963242962996) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 8855355988668131672116) (lf 15235326147) (lf 15235326147)) (node (lf 53332690001951) (lf 9372026973210245202010) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1188989885118226438) (lf 15435874315) (lf 101166076461092) (lf 1188989885118226438)) (node (lf 101166211170440) (lf 15033172054) (lf 101166211170440) (lf 101166211170440)) (node (lf 40136939708425) (lf 8855464078357723643962) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 828753600028393480) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 1026919680415924276) (lf 909820590599782442) (lf 3288604689)) (node (lf 62126769446957) (lf 8412616103305648078876) (lf 62126769446957) (lf 62126769446957)) (node (lf 936861435992506508) (lf 1008916274136924232) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16174940336) (lf 7305604284502109274124) (lf 16174940336) (lf 16174940336))) (node (node (lf 85232590957989897410068490) (lf 1053962168901124186) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136352328261812) (lf 7822320301741961707564) (lf 136352328261812) (lf 136352328261812)) (node (lf 14698569923) (lf 8634058127770183745620) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204357) (lf 3277145) (lf 909828290133966874) (lf 1204357)) (node (lf 11476983971) (lf 12482953274) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150469) (lf 1053941275965440052) (lf 55530505150469) (lf 55530505150469)) (node (lf 1144037465621381278) (lf 9371981942711529554020) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 80999653353768227677749252) (lf 900805696709787676) (lf 828759099599880230) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 131956428636256) (lf 102815948431523) (lf 102815948431523)) (node (lf 7047028745) (lf 8043735284817523802176) (lf 7047028745) (lf 7047028745)) (node (lf 66527500755017) (lf 101164197462024) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812111379) (lf 1080966172666970123) (lf 909834889216999492) (lf 1812111379)) (node (lf 106114751766673) (lf 1008892084881113116) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972619) (lf 8634103157169387765832) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 828755799320117260) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 1117015862219309152) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1053936877918928940) (lf 1564735) (lf 1564735)) (node (lf 52232641372183) (lf 8855473099850629562452) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326229) (lf 7674755343157132083220) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 7453232291282698944544) (lf 2483101701)) (node (lf 125906229436579) (lf 126456722931776) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 8486529193584326639668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 6051162634893771505672) (lf 7181492323) (lf 7181492323))) (node (node (lf 385041) (lf 810742500255236140) (lf 7305793449980110340134) (lf 385041)) (node (lf 26391299309580) (lf 139654083887216) (lf 26391299309580) (lf 26391299309580)) (node (lf 99739700883462732043010058) (lf 9371927879724791709760) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772434602) (lf 909801898499457032) (lf 15772434602) (lf 15772434602))) (node (node (lf 46732801122323) (lf 954873081225707592) (lf 7453367415764194721854) (lf 46732801122323)) (node (lf 12148170899) (lf 8634103132980131954716) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 1026932871938097228) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2040054) (lf 891789699013197836) (lf 2040054) (lf 2040054))) (node (node (lf 2214846487) (lf 1144046255204073483) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117023) (lf 9371999926323713490988) (lf 140200686117023) (lf 140200686117023)) (node (lf 1794139) (lf 1053965465221333078) (lf 1794139) (lf 1794139)) (node (lf 3293473) (lf 6494019608349008805910) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13221666949) (lf 13691314252) (lf 8191264183819008819232) (lf 13221666949)) (node (lf 15503515811) (lf 116561923440716) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821732469624815622) (lf 8412580091001303466042) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139264549) (lf 7010438362724686807048) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1695883) (lf 1080958476085461003) (lf 7453277332776530870314) (lf 1695883)) (node (lf 3154468903) (lf 8486313007608072929308) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 9150666030031676768320) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332567834670) (lf 7674512144379207122956) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7822230220957683957892) (lf 1008922871206674443) (lf 936856481612562500) (lf 7822230220957683957892)) (node (lf 101167217803412) (lf 8486313016404165951532) (lf 101167217803412) (lf 101167217803412)) (node (lf 8265082710607389065360) (lf 8855473095452583051340) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162371) (lf 6493947549655459119124) (lf 3162371) (lf 3162371))) (node (node (lf 12819095703) (lf 136349911810076) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 9371810779537410097204) (lf 106115691323553) (lf 106115691323553)) (node (lf 1794261) (lf 1144050653250650198) (lf 1794261) (lf 1794261)) (node (lf 3211569) (lf 891795196973989910) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548869) (lf 3244363) (lf 6272640667264605274138) (lf 548869)) (node (lf 8265006124671624773776) (lf 119858847760436) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161633475) (lf 8043735278220454035508) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 8855464099248444571744) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1138699) (lf 16107266160) (lf 7453376408669798318116) (lf 1138699)) (node (lf 25841543503907) (lf 16107044950) (lf 25841543503907) (lf 25841543503907)) (node (lf 7047028807) (lf 9150639005135377612858) (lf 7047028807) (lf 7047028807)) (node (lf 127008828350631) (lf 747672312316477448) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715085) (lf 1080962874132037643) (lf 7453367408067613327408) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 8633995046589074866204) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376005711) (lf 1117002666804428872) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 7010483400919983849484) (lf 974899) (lf 974899))) (node (node (lf 120407194820755) (lf 1144034161448697946) (lf 120407194820755) (lf 120407194820755)) (node (lf 34088820293674) (lf 9371846803936382615596) (lf 34088820293674) (lf 34088820293674)) (node (lf 5704933397) (lf 8412724220483030745172) (lf 5704933397) (lf 5704933397)) (node (lf 3293453) (lf 7010528441314304147476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3318163) (lf 7453340374375221149722) (lf 1335431)) (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904068) (lf 8265123228703135580212) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510338081) (lf 9372063007504822370404) (lf 6510338081) (lf 6510338081))) (node (node (lf 95117487743109) (lf 85771235803164) (lf 882806693175001126) (lf 95117487743109)) (node (lf 129205167022243) (lf 128658162139236) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912455598217) (lf 8634031095177303195712) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 855758703373565960) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5570256915) (lf 1144016569262653498) (lf 999907981276201030) (lf 5570256915)) (node (lf 16174817457) (lf 1080949679992782876) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434573) (lf 9371999941716876279880) (lf 62127843434573) (lf 62127843434573)) (node (lf 991351) (lf 765688909849247756) (lf 991351) (lf 991351))) (node (node (lf 17594132365324) (lf 1080989264223535204) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362592303) (lf 8855419034664868462636) (lf 4362592303) (lf 4362592303)) (node (lf 8120885333) (lf 9150666041026793046100) (lf 8120885333) (lf 8120885333)) (node (lf 3277079) (lf 5903651740395191353366) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 136348770959367) (lf 8191147090228696973344) (lf 4630618117)) (node (lf 12148056197) (lf 139650862661696) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 9371972909123995729972) (lf 1630279) (lf 1630279)) (node (lf 7181459491) (lf 7010393326728413020168) (lf 7181459491) (lf 7181459491))) (node (node (lf 647179) (lf 954857684640038919) (lf 8191246172719034187814) (lf 647179)) (node (lf 97318390292621) (lf 7822194192156302082076) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206509478091) (lf 9150593972437638709312) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856929895) (lf 5534689831825006821388) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10182836931262867980292) (lf 1008918476045942860) (lf 891817187206545470) (lf 10182836931262867980292)) (node (lf 29140480991253) (lf 8634112140179386712092) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595529) (lf 1144026463994560588) (lf 132505178595529) (lf 132505178595529)) (node (lf 2039992) (lf 999876090070286348) (lf 2039992) (lf 2039992))) (node (node (lf 4228112411) (lf 94568469331996) (lf 4228112411) (lf 4228112411)) (node (lf 1144019871287689390) (lf 7822257255745224917044) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 51683154083914) (lf 1035953265466703958) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162407) (lf 8191147084731138834454) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 14228217940) (lf 936836690403262496) (lf 188423)) (node (lf 12416508069) (lf 126457528238156) (lf 12416508069) (lf 12416508069)) (node (lf 127007083520195) (lf 9371810782835944980538) (lf 127007083520195) (lf 127007083520195)) (node (lf 55531914428452) (lf 5903651732698609958920) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1433759) (lf 1144008872681259052) (lf 936849888971980842) (lf 1433759)) (node (lf 7449468967) (lf 7084387479601361141788) (lf 7449468967) (lf 7449468967)) (node (lf 42336164282380) (lf 8265060189303468556360) (lf 42336164282380) (lf 42336164282380)) (node (lf 110621361574202983892762670) (lf 5682272791614206427148) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 86871553228934) (lf 1080980466318344203) (lf 909835983762571334) (lf 86871553228934)) (node (lf 4228177943) (lf 9371783753541599313964) (lf 4228177943) (lf 4228177943)) (node (lf 8855446076609772716176) (lf 9150666036628746534988) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3227907) (lf 7453178241490100633620) (lf 3227907) (lf 3227907))) (node (node (lf 35736342749213) (lf 109962706092076) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115624206496) (lf 8265042163909842763828) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843405) (lf 8855446081551400173658) (lf 1843405) (lf 1843405)) (node (lf 3162431) (lf 909809595483504662) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286731) (lf 3244369) (lf 6494019610548032061466) (lf 286731)) (node (lf 2617548835) (lf 128654940913716) (lf 2617548835) (lf 2617548835)) (node (lf 42336097181763) (lf 8634031088580233429044) (lf 42336097181763) (lf 42336097181763)) (node (lf 140202833862863) (lf 8855473106447699329120) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 614411) (lf 16644137080) (lf 909817291662245924) (lf 614411)) (node (lf 58827831894059) (lf 125358956118106) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874309) (lf 900825484362317888) (lf 57729796874309) (lf 57729796874309)) (node (lf 127008761233574) (lf 7453250292487068925960) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 11879456905) (lf 864793392365174842) (lf 7674755358550294872112) (lf 11879456905)) (node (lf 106114751783085) (lf 8043735265026314502172) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731147) (lf 8486484168583169130568) (lf 7449731147) (lf 7449731147)) (node (lf 64877763379250) (lf 720652913172807692) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 8043492070650799079562) (lf 1053965467167572064) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 8412670155297269645356) (lf 105015911276715) (lf 105015911276715)) (node (lf 14295802005) (lf 9150593983432754987092) (lf 14295802005) (lf 14295802005)) (node (lf 3244303) (lf 7453277320681902964756) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3228009) (lf 7453376403172240179226) (lf 1597579)) (node (lf 55528894341157) (lf 139650460008506) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747322053) (lf 9150566944242804670516) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321425) (lf 9372026979807314968678) (lf 15101321425) (lf 15101321425))) (node (node (lf 6346382602072256233604) (lf 1008892087766876188) (lf 999900283486847014) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 128658296356966) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 110514207752328) (lf 1008911876090413120) (lf 110514207752328) (lf 110514207752328)) (node (lf 13282196226605860044872) (lf 882780300735184904) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 14161191059) (lf 1026926274868150283) (lf 999910180299456586) (lf 14161191059)) (node (lf 1466419) (lf 9150566931048665137180) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 8265096220299510841420) (lf 62127843418185) (lf 62127843418185)) (node (lf 974951) (lf 882806691430170636) (lf 974951) (lf 974951))) (node (node (lf 10537361557) (lf 1053968765970890854) (lf 10537361557) (lf 10537361557)) (node (lf 4228341791) (lf 9150593961442522431532) (lf 4228341791) (lf 4228341791)) (node (lf 6510256201) (lf 1026940568519524438) (lf 6510256201) (lf 6510256201)) (node (lf 3244315) (lf 7453205264187376533526) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 12080701492) (lf 7453340377673756033056) (lf 9463472261)) (node (lf 125906229502117) (lf 119860189937736) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151028807) (lf 9371981916323250487348) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789603) (lf 5534689829625983565832) (lf 15369789603) (lf 15369789603))) (node (node (lf 81605370723245044590002182) (lf 981879286095626284) (lf 909818391173873702) (lf 81605370723245044590002182)) (node (lf 96768634470540) (lf 8855211860285916020764) (lf 96768634470540) (lf 96768634470540)) (node (lf 8043708269824413548682) (lf 9371972915721065496640) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856897103) (lf 6124985642184786214924) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117110136283283) (lf 1080976070084001868) (lf 909831585716060222) (lf 117110136283283)) (node (lf 3557064724) (lf 9150638988642703196188) (lf 3557064724) (lf 3557064724)) (node (lf 114912724066449) (lf 8486511192379956658252) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826908110910) (lf 6272568606372032331796) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 6375858207) (lf 116558702215196) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 7527136372163099492404) (lf 1581121) (lf 1581121)) (node (lf 14967070923) (lf 1144039658134208598) (lf 14967070923) (lf 14967070923)) (node (lf 3309863) (lf 7453340372176197894166) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 14630871130) (lf 87968313049120) (lf 1237127)) (node (lf 12416508041) (lf 119860995244116) (lf 12416508041) (lf 12416508041)) (node (lf 8486430125394151096454) (lf 8043735281518988918842) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369781412) (lf 7453178234893030866952) (lf 15369781412) (lf 15369781412))) (node (node (lf 1187857) (lf 900818890849321012) (lf 7453340383171314171946) (lf 1187857)) (node (lf 12819243183) (lf 8486340029205837201436) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082829) (lf 954873077937373256) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 7453160222693544607756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 119856096297046) (lf 999907976310145094) (lf 1269787)) (node (lf 64875347197990) (lf 8043645201829859950636) (lf 64875347197990) (lf 64875347197990)) (node (lf 5704933443) (lf 1035944469373567060) (lf 5704933443) (lf 5704933443)) (node (lf 3318163) (lf 828750302298767380) (lf 3318163) (lf 3318163))) (node (node (lf 10625612834976808796176) (lf 119858310889516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033730115) (lf 9150485879449511854132) (lf 5033730115) (lf 5033730115)) (node (lf 1679517) (lf 8855464095949909688410) (lf 1679517) (lf 1679517)) (node (lf 3195205) (lf 6125039693076896153626) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3342675) (lf 828759098794573850) (lf 548899)) (node (lf 11208532131) (lf 105565599039546) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 981883680853770292) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144037465621479630) (lf 9150666047623862812768) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1663115) (lf 810733704162213916) (lf 828755801064947750) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 139652607492186) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57729259970569) (lf 8265060184905422045248) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 855785093397463048) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14027202705) (lf 1026922978950807610) (lf 891817192172601406) (lf 14027202705)) (node (lf 132504104607919) (lf 8634031075386093895708) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027448523) (lf 8634085142770878251080) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 828753600296828940) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 1080987065200279648) (lf 1286173) (lf 1286173)) (node (lf 104466155454618) (lf 9150539918246993887276) (lf 104466155454618) (lf 104466155454618)) (node (lf 7986733143) (lf 8855464092651374805076) (lf 7986733143) (lf 7986733143)) (node (lf 3178773) (lf 7305793440084505690132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 909811794506760218) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 12885606464) (lf 11611185315) (lf 11611185315)) (node (lf 125907571875973) (lf 8634085131775761973300) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709957996704) (lf 9372063014101892137072) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 7527046286980775231620) (lf 1080949681804935196) (lf 7453340380972290916390) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 131957099724906) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 8486484164185122619456) (lf 50033081294923) (lf 50033081294923)) (node (lf 60480320979018) (lf 891787499989942280) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14161240211) (lf 1080969471201902603) (lf 122058139566174) (lf 14161240211)) (node (lf 3557187603) (lf 8855446047466539712540) (lf 3557187603) (lf 3557187603)) (node (lf 101553310987325458780586000) (lf 8855392030659290234956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 855760901994168332) (lf 17114783975) (lf 17114783975))) (node (node (lf 10537312397) (lf 1080992562758418538) (lf 10537312397) (lf 10537312397)) (node (lf 106115691405487) (lf 8855473077860397006892) (lf 106115691405487) (lf 106115691405487)) (node (lf 1549291054145634376) (lf 1117012562409111638) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3178785) (lf 7305658333195195957270) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000375941) (lf 12885426187) (lf 7453376406470775062560) (lf 10000375941)) (node (lf 1368103) (lf 128656283091016) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 9372026952319524274228) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442819) (lf 7231790284410349322248) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433745) (lf 1026915279751708683) (lf 999890383721447462) (lf 1433745)) (node (lf 3288719403) (lf 7527082315773431414812) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478159274122) (lf 9371981922920320254016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 7010429357724455305228) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 810733704834072708) (lf 116557561380948) (lf 104460987465790) (lf 810733704834072708)) (node (lf 101716973625493) (lf 7084360466799689891884) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085524113) (lf 8634103159368411021388) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114775742) (lf 675621314945531924) (lf 17114775742) (lf 17114775742))) (node (node (lf 14966595743) (lf 125354795368476) (lf 14966595743) (lf 14966595743)) (node (lf 35738289045536) (lf 8265006135112823734324) (lf 35738289045536) (lf 35738289045536)) (node (lf 122610245066907) (lf 1117021358502264918) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 7453367393773962166294) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188959098322862084) (lf 15301927012) (lf 7453250307880231714852) (lf 1188959098322862084)) (node (lf 12416589961) (lf 131955623329876) (lf 12416589961) (lf 12416589961)) (node (lf 1646665) (lf 1144016568389910586) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 6493992579054663139336) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 1008905281637974068) (lf 891806192090267690) (lf 5435957261)) (node (lf 1450033) (lf 8043645193033766928412) (lf 1450033) (lf 1450033)) (node (lf 14027432133) (lf 8486457146985404858440) (lf 14027432133) (lf 14027432133)) (node (lf 62129386946608) (lf 6272586616372495335436) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 50031738740763) (lf 139647305891926) (lf 111058057232458) (lf 50031738740763)) (node (lf 12953526453) (lf 8633941012189639344172) (lf 12953526453) (lf 12953526453)) (node (lf 6107586579) (lf 1144030862041071700) (lf 6107586579) (lf 6107586579)) (node (lf 3227913) (lf 720657311621971988) (lf 3227913) (lf 3227913))) (node (node (lf 106113677910173) (lf 131952938975276) (lf 106113677910173) (lf 106113677910173)) (node (lf 3615931174303144902723) (lf 8265060178308352278580) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 53332690034767) (lf 9371981937213971415130) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162439) (lf 7010483408616565243930) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 828752501724708890) (lf 90117)) (node (lf 864779649745649808) (lf 112162266251316) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624729795) (lf 9150503893848021368884) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701855) (lf 9372063002007264231514) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 13490004101) (lf 15436177510) (lf 7453340379872779288612) (lf 13490004101)) (node (lf 101166882275464) (lf 15301640278) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436416071) (lf 9371972912422530613306) (lf 5436416071) (lf 5436416071)) (node (lf 61029808365607) (lf 7010510420318724866056) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 5436088337) (lf 1035926879670681652) (lf 93465871188010) (lf 5436088337)) (node (lf 62126769446929) (lf 9150485866255372320796) (lf 62126769446929) (lf 62126769446929)) (node (lf 1695823) (lf 1035937872303800392) (lf 1695823) (lf 1695823)) (node (lf 16174940336) (lf 7453178237092054122508) (lf 16174940336) (lf 16174940336))) (node (node (lf 102814874558611) (lf 1080983766665396314) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 900814489246040108) (lf 1531963) (lf 1531963)) (node (lf 14698569875) (lf 8855419056655101018196) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 7453232284685629177876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335429) (lf 3342681) (lf 936849887898239002) (lf 1335429)) (node (lf 12013887651) (lf 119859250413626) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 1080962874132316212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144036915530023070) (lf 9150639028225121796196) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 81000833945388945089052676) (lf 918820095219302428) (lf 7453277330577507614758) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 136354475212896) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455614661) (lf 8265096213702441074752) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642341) (lf 7305766411889671651336) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5570207763) (lf 1080966174479351866) (lf 936856486981271620) (lf 5570207763)) (node (lf 132504104607917) (lf 1026906483659030556) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972615) (lf 9371972920119112007752) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 7010528436916257636364) (lf 8523817079) (lf 8523817079))) (node (node (lf 17594132414484) (lf 1144037459983581280) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362592315) (lf 1116987273641639980) (lf 4362592315) (lf 4362592315)) (node (lf 4353854987594686316566) (lf 9150621005030519259220) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3162391) (lf 909808495569223700) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7453250305681208459296) (lf 4630585349)) (node (lf 12148121765) (lf 128655746220096) (lf 12148121765) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 8634103146174271488052) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024067) (lf 6124949611188743929864) (lf 6913024067) (lf 6913024067))) (node (node (lf 647185) (lf 837764092583575563) (lf 7453367402570055188518) (lf 647185)) (node (lf 24741830492172) (lf 139654620758136) (lf 24741830492172) (lf 24741830492172)) (node (lf 99740291179273090748661770) (lf 8412724209487914467392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772237994) (lf 909801898902110216) (lf 15772237994) (lf 15772237994))) (node (node (lf 29139004465157) (lf 981894679258415176) (lf 7453376422963449479230) (lf 29139004465157)) (node (lf 12550824099) (lf 8855464061865049227292) (lf 12550824099) (lf 12550824099)) (node (lf 114912858317001) (lf 1035940071327055948) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712122552) (lf 7674755338759085572108) (lf 16712122552) (lf 16712122552))) (node (node (lf 4228128799) (lf 1144046256076603504) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866543) (lf 9150666019036560490540) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909905947) (lf 1080987063388209238) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326241) (lf 7453250300183650320406) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221798021) (lf 13691347020) (lf 909815092638990368) (lf 13221798021)) (node (lf 15503581351) (lf 13690912844) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848774) (lf 8486367067296275890234) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 7453160220494521352200) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1302663) (lf 1080958477897957420) (lf 792726999885283370) (lf 1302663)) (node (lf 4228243499) (lf 8633886960198017777692) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 9372026958916594040896) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 8191020978444014092300) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087519248516) (lf 1008922874092453972) (lf 107759522349124) (lf 954862087519248516)) (node (lf 4228276263) (lf 8633886968994110799916) (lf 4228276263) (lf 4228276263)) (node (lf 8855378520966094717072) (lf 9150621000632472748108) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3187075) (lf 828747003763834900) (lf 3187075) (lf 3187075))) (node (node (lf 14966579351) (lf 139648446742556) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 7527172400960118521908) (lf 106115288670369) (lf 106115288670369)) (node (lf 1794253) (lf 8412724223781565628506) (lf 1794253) (lf 1794253)) (node (lf 3244337) (lf 7674755344256643710998) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 828753601236353050) (lf 155655)) (node (lf 1008911880453079184) (lf 123157382692916) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235375299) (lf 8265096207105371308084) (lf 15235375299) (lf 15235375299)) (node (lf 105785658228184424664121374) (lf 9150612004428334268512) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 106507) (lf 16643981319) (lf 8191246171619522560036) (lf 106507)) (node (lf 32438747504683) (lf 16643981398) (lf 32438747504683) (lf 32438747504683)) (node (lf 4899528713) (lf 9372026955618059157562) (lf 4899528713) (lf 4899528713)) (node (lf 135805189808295) (lf 6494019600652427411464) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 1080962875944468532) (lf 7453376415266868084784) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 9150503880653881835548) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449747535) (lf 1144024264971305032) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 7305631306099873546252) (lf 811091) (lf 811091))) (node (node (lf 120409073901723) (lf 1026943869671735392) (lf 120409073901723) (lf 120409073901723)) (node (lf 34088820293658) (lf 8633995055385167888428) (lf 34088820293658) (lf 34088820293658)) (node (lf 5704818709) (lf 8486511196778003169364) (lf 5704818709) (lf 5704818709)) (node (lf 3326221) (lf 7453250299084138692628) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3342687) (lf 855768598575562778) (lf 1597575)) (node (lf 29140078338083) (lf 128655343566906) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111478853827) (lf 8412697181293080428596) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332689952801) (lf 9150639029324633423974) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 95118293082253) (lf 981870486713761803) (lf 891813892429758502) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 131956697071716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114362699792580) (lf 8855392024062220468288) (lf 114362699792580) (lf 114362699792580)) (node (lf 13282196226605860044900) (lf 7305793433487435923464) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10134659219) (lf 954868679756480523) (lf 108864000032838) (lf 10134659219)) (node (lf 16174686353) (lf 1116978477548617756) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412361) (lf 9150666034429723279432) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 7010555458514021908492) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521223397525) (lf 1117018061242564708) (lf 88521223397525) (lf 88521223397525)) (node (lf 8523358271) (lf 9150566939844758159404) (lf 8523358271) (lf 8523358271)) (node (lf 6510272585) (lf 9372026969911710318676) (lf 6510272585) (lf 6510272585)) (node (lf 3326231) (lf 6272586621870053474326) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 10469212171) (lf 792721502327144480) (lf 2483200005)) (node (lf 15369412773) (lf 112163608428616) (lf 15369412773) (lf 15369412773)) (node (lf 43435608825923) (lf 8634112153373526245428) (lf 43435608825923) (lf 43435608825923)) (node (lf 15504023779) (lf 7305541231908302716936) (lf 15504023779) (lf 15504023779))) (node (node (lf 385031) (lf 954857684640038923) (lf 891803992664358950) (lf 385031)) (node (lf 97318390243469) (lf 774704903586414620) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206375243971) (lf 9371954901322555981888) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574827) (lf 5682263784414951669772) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10182981046450943836164) (lf 1026932874555457612) (lf 7674755366246876266558) (lf 10182981046450943836164)) (node (lf 3557179428) (lf 8855473069064303984668) (lf 3557179428) (lf 3557179428)) (node (lf 132506252353743) (lf 8265123241897275113548) (lf 132506252353743) (lf 132506252353743)) (node (lf 2089087) (lf 76973196771340) (lf 2089087) (lf 2089087))) (node (node (lf 6375596059) (lf 98966515908636) (lf 6375596059) (lf 6375596059)) (node (lf 1144019871287689374) (lf 8043618184630142189620) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 51683154083866) (lf 1053967664244621398) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211559) (lf 909828289865531414) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 1106006) (lf 936836690805915680) (lf 319495)) (node (lf 11208532105) (lf 136353133035596) (lf 11208532105) (lf 11208532105)) (node (lf 127007486189767) (lf 7822320309438543102010) (lf 127007486189767) (lf 127007486189767)) (node (lf 57181383196708) (lf 6125012661583527231496) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1695903) (lf 864790088797028363) (lf 999900283755282474) (lf 1695903)) (node (lf 7449600047) (lf 837755298369716252) (lf 7449600047) (lf 7449600047)) (node (lf 43985633050636) (lf 8412634141893413404744) (lf 43985633050636) (lf 43985633050636)) (node (lf 1974385) (lf 6124994649384040972300) (lf 1974385) (lf 1974385))) (node (node (lf 86871553228934) (lf 1080980468130512980) (lf 936857581124190278) (lf 86871553228934)) (node (lf 7986470935) (lf 7379562415175108132908) (lf 7986470935) (lf 7986470935)) (node (lf 1728595) (lf 9372062994310682837068) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 693635713857699860) (lf 3252619) (lf 3252619))) (node (node (lf 35736342732817) (lf 112161729380396) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115221553312) (lf 8412616116499787612212) (lf 106115221553312) (lf 106115221553312)) (node (lf 1843357) (lf 9150593986731289870426) (lf 1843357) (lf 1843357)) (node (lf 3211583) (lf 8191291199919214952470) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548875) (lf 3260753) (lf 828755800259641370) (lf 548875)) (node (lf 2885984291) (lf 131953475846196) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 8855392017465150701620) (lf 46734412128323) (lf 46734412128323)) (node (lf 140202833862815) (lf 9371981940512506298464) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1155211) (lf 17046757502) (lf 909817292064899108) (lf 1155211)) (node (lf 58827831861283) (lf 126458467762266) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535120437257) (lf 8486403099391829803072) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108012517094375590) (lf 7010555456314998652936) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14026940553) (lf 918836587893719098) (lf 8191264192615101841456) (lf 14026940553)) (node (lf 132503030849709) (lf 8265096193911231774748) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989319) (lf 9150566955237920948296) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7010501415318493364236) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539944263818) (lf 1053965467436007520) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 8486457131592242069548) (lf 105015911276699) (lf 105015911276699)) (node (lf 117112082825364) (lf 9371954912317672259668) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260687) (lf 855785094202769428) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3309929) (lf 7674755346455666966554) (lf 1335443)) (node (lf 10773132750418740527108) (lf 109964048269376) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840344261) (lf 9371927873127721943092) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321377) (lf 9372063008604333998182) (lf 15101321377) (lf 15101321377))) (node (node (lf 7526974222789667537028) (lf 1026906486276390940) (lf 101166210678822) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 131956831289446) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114362699792520) (lf 1080969471202082880) (lf 114362699792520) (lf 114362699792520)) (node (lf 13282196226605860028488) (lf 7453376393276635529224) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10403111059) (lf 1026926277485690944) (lf 111063023288394) (lf 10403111059)) (node (lf 434227) (lf 8412724189696705167388) (lf 434227) (lf 434227)) (node (lf 62128917192781) (lf 8412670172889455689804) (lf 62128917192781) (lf 62128917192781)) (node (lf 974935) (lf 909828289194442764) (lf 974935) (lf 974935))) (node (node (lf 88521223348365) (lf 1080990363735162982) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523341883) (lf 9371954890327439704108) (lf 8523341883) (lf 8523341883)) (node (lf 8120967253) (lf 1035947767908483158) (lf 8120967253) (lf 8120967253)) (node (lf 3277083) (lf 8191075027137100775446) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 12080734260) (lf 7674701306558673305632) (lf 10000343173)) (node (lf 125905692565637) (lf 123158724870216) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687899719) (lf 9150639001836842729524) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772475619) (lf 5682263782215928414216) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187979) (lf 1008900880973791239) (lf 909818391576526886) (lf 1187979)) (node (lf 95119165653132) (lf 9371720694350722990108) (lf 95119165653132) (lf 95119165653132)) (node (lf 8634004080183119200394) (lf 8634112159970596012096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856897071) (lf 6272559594774731063308) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339626117) (lf 1117004866834595916) (lf 8191291221909447508030) (lf 99516339626117)) (node (lf 101716973740197) (lf 9371999917527620468764) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353741) (lf 9150593979034708475980) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826907979838) (lf 7010438369321756573716) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 10805829787) (lf 10469687324) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 7822284277342989189172) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070875) (lf 1053968763756265558) (lf 14967070875) (lf 14967070875)) (node (lf 3326247) (lf 8191210135125922136086) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1368199) (lf 15033491552) (lf 828753601907441700) (lf 1368199)) (node (lf 12416589989) (lf 123159530176596) (lf 12416589989) (lf 12416589989)) (node (lf 1035937878814244998) (lf 8855392020763685584954) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 125909249589412) (lf 7453205256490795139080) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1140957193) (lf 918833289358835764) (lf 855777395071238186) (lf 1140957193)) (node (lf 11745452199) (lf 8855274910680699322396) (lf 11745452199) (lf 11745452199)) (node (lf 13758980293) (lf 8043735289215570313288) (lf 13758980293) (lf 13758980293)) (node (lf 62129454063665) (lf 5903651734897633214476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 32437673631771) (lf 123154362794070) (lf 936859780147445834) (lf 32437673631771)) (node (lf 64875347197974) (lf 8265006130714777223212) (lf 64875347197974) (lf 64875347197974)) (node (lf 6107619411) (lf 1053958868151484500) (lf 6107619411) (lf 6107619411)) (node (lf 3326211) (lf 7010483405318030360596) (lf 3326211) (lf 3326211))) (node (node (lf 10625756950164884652048) (lf 123156845821996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6644342851) (lf 9371846808334429126708) (lf 6644342851) (lf 6644342851)) (node (lf 1008926177527169180) (lf 9150612001129799385178) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3227973) (lf 6272613645666841002010) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 7453277323980437848090) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 1008905279020646452) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926708908190) (lf 9372026976508780085344) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1155085) (lf 837755301926486044) (lf 7305676356389798494246) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 125359358771296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047094345) (lf 8486421113790339317824) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498697) (lf 891813890416492552) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7674638256168252833928) (lf 1035930178205564986) (lf 909831590682116158) (lf 7674638256168252833928)) (node (lf 12953460909) (lf 8855392004271011168284) (lf 12953460909) (lf 12953460909)) (node (lf 14027448519) (lf 8855446071655795523656) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 7305658327697637818380) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 1117015860944044039) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155389082) (lf 9371900847131911159852) (lf 104466155389082) (lf 104466155389082)) (node (lf 6376054807) (lf 9150611997831264501844) (lf 6376054807) (lf 6376054807)) (node (lf 3195157) (lf 7453376399873705295892) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3285391) (lf 999883786651680794) (lf 1089541)) (node (lf 12148056227) (lf 119859653066816) (lf 12148056227) (lf 12148056227)) (node (lf 125908377247941) (lf 8855446060660679245876) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 5460866824533992112136) (lf 1859683) (lf 1859683))) (node (node (lf 139275) (lf 1116978478823964700) (lf 8191210143922015158310) (lf 139275)) (node (lf 24741897609229) (lf 136355146301546) (lf 24741897609229) (lf 24741897609229)) (node (lf 50032947060803) (lf 8634058116775067467840) (lf 50032947060803) (lf 50032947060803)) (node (lf 60480320978986) (lf 891787500392595464) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 7748434236364146507923) (lf 1116998270033264704) (lf 122058139615326) (lf 7748434236364146507923)) (node (lf 483379) (lf 9150593952646429409308) (lf 483379) (lf 483379)) (node (lf 101553901283135817486237712) (lf 9150539935839179931724) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139654621749478) (lf 7305793435686459179020) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 720662262378037388) (lf 1117021359777448042) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691405471) (lf 9150620983040286703660) (lf 106115691405471) (lf 106115691405471)) (node (lf 1549304248285167688) (lf 1144034160575987798) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3211553) (lf 7453232285785140805654) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074117765) (lf 12886040640) (lf 8191246169420499304480) (lf 11074117765)) (node (lf 6912532515) (lf 131954818023496) (lf 6912532515) (lf 6912532515)) (node (lf 56630687948871) (lf 7527136375461634375738) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772442787) (lf 7305577260705321746440) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695889) (lf 1035922481624170540) (lf 999890384124100646) (lf 1695889)) (node (lf 3288719399) (lf 7822230220953321111580) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 8855491103254022799424) (lf 1679437) (lf 1679437)) (node (lf 61030076833839) (lf 7231790286609372577804) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 954848892909928580) (lf 981901276328181844) (lf 7453376426261984362564) (lf 954848892909928580)) (node (lf 101167217918116) (lf 7822230229749414133804) (lf 101167217918116) (lf 101167217918116)) (node (lf 132505178546321) (lf 8855464088253328293964) (lf 132505178546321) (lf 132505178546321)) (node (lf 140204243140798) (lf 6051225691885624573972) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10671579287) (lf 126454307012636) (lf 10671579287) (lf 10671579287)) (node (lf 4362469408) (lf 8412580087702768582708) (lf 4362469408) (lf 4362469408)) (node (lf 122610245001371) (lf 1144042956669141078) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 7453376400973216923670) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205138888510980100) (lf 15301640203) (lf 7010555471708161441828) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 136353669906516) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453701) (lf 8412697184591615311930) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273482279) (lf 7305649318299359805448) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 2214731785) (lf 1008905279020367883) (lf 7674755355251759988778) (lf 2214731785)) (node (lf 35737416622125) (lf 8486367050803601473564) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 8634031099575349706824) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974480) (lf 6493947545257412608012) (lf 1974480) (lf 1974480))) (node (node (lf 85231410240267290920763402) (lf 1008926172627337306) (lf 114356592115792) (lf 85231410240267290920763402)) (node (lf 136902151184565) (lf 8855301941074556616748) (lf 136902151184565) (lf 136902151184565)) (node (lf 102157552558725185994768402) (lf 8265123246295321624660) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3260681) (lf 6272631656766815633428) (lf 3260681) (lf 3260681))) (node (node (lf 123708011454623) (lf 136350985551916) (lf 123708011454623) (lf 123708011454623)) (node (lf 13356277955) (lf 8412634130898297126964) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701915) (lf 9150639022727563657306) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211591) (lf 7305631313796454940698) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 7305649328194964455450) (lf 155653)) (node (lf 1008894837821505680) (lf 116560312827956) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161600707) (lf 9371864822732938641460) (lf 14161600707) (lf 14161600707)) (node (lf 52232909938767) (lf 8486529217773582450784) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 13490069641) (lf 15704612970) (lf 7305793448880598712356) (lf 13490069641)) (node (lf 101166882259080) (lf 15435874390) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729796874311) (lf 8855473085556978401338) (lf 57729796874311) (lf 57729796874311)) (node (lf 65428391780423) (lf 7305658325498614562824) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 5436219409) (lf 1053941278180196404) (lf 909828291610361904) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 8412634117704157593628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 1053952271081717832) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 6272613637970259607564) (lf 974947) (lf 974947))) (node (node (lf 120409073885339) (lf 1117012563415990362) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 8265042159511796252716) (lf 34638576050203) (lf 34638576050203)) (node (lf 981901281160872082) (lf 9150566961834990714964) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244301) (lf 6494019607249497178132) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597573) (lf 3162463) (lf 999900282681540634) (lf 1597573)) (node (lf 15235113123) (lf 123157785346106) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 1116991671688151092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 9371999957110039068772) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 954848892238331932) (lf 792724801264680998) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 139653010145376) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 8412670166292385923136) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 7453340364479616499720) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812127763) (lf 1116994971498381370) (lf 107764488454212) (lf 1812127763)) (node (lf 132503030833297) (lf 1035913683047989276) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 8634112164368642523208) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 7453250294686092181516) (lf 8121147495) (lf 8121147495))) (node (node (lf 17594132414476) (lf 1053967666459263076) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356244511) (lf 1144008871808516140) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510272597) (lf 9150639019429028773972) (lf 6510272597) (lf 6510272597)) (node (lf 3211543) (lf 909808495971876884) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 7453277327278972731424) (lf 1409392645)) (node (lf 11611185285) (lf 131954281152576) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 8855464075059188760628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913024035) (lf 6272523563778688778248) (lf 6913024035) (lf 6913024035))) (node (node (lf 253963) (lf 837764098019508268) (lf 7453376409769309945894) (lf 253963)) (node (lf 26391299260428) (lf 6641602571436743295004) (lf 26391299260428) (lf 26391299260428)) (node (lf 99740291233317385855918090) (lf 8486511185782886891584) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129207784521898) (lf 936823496263729160) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46732801187861) (lf 954875280517398604) (lf 8191246185913173721150) (lf 46732801187861)) (node (lf 12550824083) (lf 9150611967044938924060) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595533) (lf 1080976068271849548) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712122552) (lf 909804097522712588) (lf 16712122552) (lf 16712122552))) (node (node (lf 6375612447) (lf 1144050653854679160) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866527) (lf 9372026947921477763116) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909840411) (lf 1117015860944044118) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 7305703369191469744150) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 14228185172) (lf 909815093041643552) (lf 1105927)) (node (lf 1035923583015338118) (lf 123158993305676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768159698950) (lf 8855301948771138011194) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57181383442500) (lf 8191029983444245594120) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 792727000287936554) (lf 1433735)) (node (lf 7449468971) (lf 8855247889082935050268) (lf 7449468971) (lf 7449468971)) (node (lf 43985633099844) (lf 9372062987713613070400) (lf 43985633099844) (lf 43985633099844)) (node (lf 110621361578709332567638062) (lf 666609717644263436) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1237015) (lf 1035944471856726100) (lf 7674755370644922777670) (lf 1237015)) (node (lf 4228276247) (lf 9150395803058917769260) (lf 4228276247) (lf 4228276247)) (node (lf 8855446076609906966672) (lf 9371981929517390020684) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3195139) (lf 7010456383720266088468) (lf 3195139) (lf 3195139))) (node (node (lf 14966841503) (lf 98967589650476) (lf 14966841503) (lf 14966841503)) (node (lf 106115624272048) (lf 7822320306140008218676) (lf 106115624272048) (lf 106115624272048)) (node (lf 1794205) (lf 8486511200076538052698) (lf 1794205) (lf 1794205)) (node (lf 3309873) (lf 8191264178321450680342) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3178833) (lf 7010510430214329516058) (lf 548871)) (node (lf 1008911880453062800) (lf 125356405981236) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8338874188302428700867) (lf 8412670159695316156468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105785658228184424395685918) (lf 9371972933313251541088) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 221195) (lf 16644104312) (lf 7674755351953225105444) (lf 221195)) (node (lf 32438613270563) (lf 17046683734) (lf 32438613270563) (lf 32438613270563)) (node (lf 57729259986953) (lf 9372062984415078187066) (lf 57729259986953) (lf 57729259986953)) (node (lf 135255434215622) (lf 7010528434717234380808) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 14026940557) (lf 1116991672963498036) (lf 8191246178216592326704) (lf 14026940557)) (node (lf 11216124835161333678096) (lf 9371864809538799108124) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5302214727) (lf 8265123239698251857992) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 7453205258689818394636) (lf 811059) (lf 811059))) (node (node (lf 120409073868947) (lf 1035951066443415559) (lf 120409073868947) (lf 120409073868947)) (node (lf 34088820228122) (lf 954857684774584364) (lf 34088820228122) (lf 34088820228122)) (node (lf 46734747664404) (lf 8634085149367948017748) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162383) (lf 828759098391920660) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3178857) (lf 7305793443383040573466) (lf 1204363)) (node (lf 55528894275619) (lf 131953878499386) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571876035) (lf 8486484157588052852788) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510223393) (lf 9371999958209550696550) (lf 6510223393) (lf 6510223393))) (node (node (lf 112711552868493) (lf 981870490002604060) (lf 909828290939273254) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 136354743648356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936859236700815496) (lf 9371900858127027437632) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282160193960349040712) (lf 7453367386077380771848) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10403094675) (lf 105558888153099) (lf 108864000081990) (lf 10403094675)) (node (lf 132504104607889) (lf 1144000075715493916) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843434569) (lf 9372062992111659581512) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800663) (lf 7453277316283856453644) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521223397517) (lf 1144039658134208523) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956063) (lf 9371927868729675431980) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120967255) (lf 9372062998708729348180) (lf 8120967255) (lf 8120967255)) (node (lf 3162395) (lf 828747003898052630) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 10470121500) (lf 792721502729797664) (lf 4630683653)) (node (lf 15369281669) (lf 116561655005256) (lf 15369281669) (lf 15369281669)) (node (lf 56629748359235) (lf 8855473082258443518004) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772459235) (lf 7453115184498247565320) (lf 15772459235) (lf 15772459235))) (node (node (lf 385055) (lf 954857688331354156) (lf 7674755353052736733222) (lf 385055)) (node (lf 96768634470564) (lf 8412490002516081475612) (lf 96768634470564) (lf 96768634470564)) (node (lf 129207314784459) (lf 8486529200181396406336) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929871) (lf 5903624713299868942348) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516339626131) (lf 1035940073810214988) (lf 8191264200311683235902) (lf 99516339626131)) (node (lf 3557179412) (lf 9150620974244193681436) (lf 3557179412) (lf 3557179412)) (node (lf 123709085556937) (lf 9150566957436944203852) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438225983) (lf 5682272796012252938260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 105563585773596) (lf 4228112407) (lf 4228112407)) (node (lf 1144019871287591070) (lf 8855274923874838855732) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 51683154018330) (lf 1080989262411497558) (lf 51683154018330) (lf 51683154018330)) (node (lf 3227943) (lf 999900282413105174) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 1138774) (lf 999887085186564128) (lf 581639)) (node (lf 12416589991) (lf 139651667968076) (lf 12416589991) (lf 12416589991)) (node (lf 127007486173379) (lf 900822185827434554) (lf 127007486173379) (lf 127007486173379)) (node (lf 125909316706469) (lf 7010456377123196321800) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695919) (lf 900818886352863239) (lf 101166479114282) (lf 1695919)) (node (lf 11879702699) (lf 8043618171436002656284) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 8486421118188385828936) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913489) (lf 6272568601973985820684) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134634630) (lf 1117009264881107028) (lf 936857581526843462) (lf 10134634630)) (node (lf 7986274327) (lf 7822284272944942678060) (lf 7986274327) (lf 7986274327)) (node (lf 5839167571) (lf 1008922871206690900) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 6125039689778361270292) (lf 3260675) (lf 3260675))) (node (node (lf 53328528777233) (lf 116559775957036) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 8486403092794760036404) (lf 1597507) (lf 1597507)) (node (lf 1745101) (lf 9371954915616207143002) (lf 1745101) (lf 1745101)) (node (lf 3350935) (lf 999881587628425238) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3293521) (lf 7010528444612839030810) (lf 286739)) (node (lf 2886000675) (lf 136351522422836) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150531) (lf 9150539922645040398388) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202699612367) (lf 9150639026026098540640) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1269899) (lf 17046790270) (lf 90167336304676) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 131956025983066) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047028805) (lf 7822338327135587500096) (lf 7047028805) (lf 7047028805)) (node (lf 135255433986214) (lf 7305703361494888349704) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 11879587985) (lf 981886982677020730) (lf 909823888732012592) (lf 11879587985)) (node (lf 12953460911) (lf 8412670146501176623132) (lf 12953460911) (lf 12953460911)) (node (lf 7449731143) (lf 8412724213885960978504) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 7453223273088327909388) (lf 2023635) (lf 2023635))) (node (node (lf 8043618171440365453450) (lf 1080987063388209159) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 8634031084182186917932) (lf 105015911211163) (lf 105015911211163)) (node (lf 5839151127) (lf 8486529211176512684116) (lf 5839151127) (lf 5839151127)) (node (lf 3293455) (lf 909828289731313684) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3342697) (lf 8191264180520473935898) (lf 1597587)) (node (lf 10773348923200854310916) (lf 112163071557696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377215173) (lf 8412724202890844700724) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025113761) (lf 9150666053121420951658) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7527046280383705464964) (lf 1035913685531148316) (lf 101166210727974) (lf 7527046280383705464964)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (node (lf 114362699776136) (lf 1144019866924793920) (lf 114362699776136) (lf 114362699776136)) (node (lf 1925227) (lf 7674737322161552801800) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 1035933476740448320) (lf 111063023337546) (lf 12013723795)) (node (lf 3959857203) (lf 8486511165991677591580) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192777) (lf 8486457149184428113996) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114800375) (lf 999900281742016524) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805813397) (lf 1117019160754192486) (lf 10805813397) (lf 10805813397)) (node (lf 8523341871) (lf 8634103141776224976940) (lf 8523341871) (lf 8523341871)) (node (lf 8120868937) (lf 1053962166686400598) (lf 8120868937) (lf 8120868937)) (node (lf 3293467) (lf 7453223278585886048278) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074084997) (lf 12483387450) (lf 8191210140623480274976) (lf 11074084997)) (node (lf 125906229436549) (lf 125357748158536) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834057990211) (lf 9371999930721760002100) (lf 47834057990211) (lf 47834057990211)) (node (lf 15504007363) (lf 5903624711100845686792) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187975) (lf 1008900880973791243) (lf 936839988938145830) (lf 1187975)) (node (lf 96768634421388) (lf 7084360458003596869660) (lf 96768634421388) (lf 96768634421388)) (node (lf 8634058124478226456714) (lf 8855473088855513284672) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574799) (lf 6493920523659648335884) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136348821) (lf 1117004867103031372) (lf 999903577860980798) (lf 117110136348821)) (node (lf 101716973740181) (lf 9150666010240467468316) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178579089) (lf 9371954907919625748556) (lf 132505178579089) (lf 132505178579089)) (node (lf 140204310257855) (lf 7305586274501646270484) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805829783) (lf 119857237147676) (lf 10805829783) (lf 10805829783)) (node (lf 4362584112) (lf 864790090273521716) (lf 4362584112) (lf 4362584112)) (node (lf 14698504347) (lf 1080990361923141718) (lf 14698504347) (lf 14698504347)) (node (lf 3162411) (lf 855766399552307222) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1630343) (lf 15033171979) (lf 7453232293481722200100) (lf 1630343)) (node (lf 11879620745) (lf 125358553464916) (lf 11879620745) (lf 11879620745)) (node (lf 1035941177416278150) (lf 9371900854828492554298) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 125909249589412) (lf 6125057697579801018376) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 2214731789) (lf 981883684142137396) (lf 7453367404769078444074) (lf 2214731789)) (node (lf 12819226795) (lf 9371783744745506291740) (lf 12819226795) (lf 12819226795)) (node (lf 112713566560397) (lf 8265096218100487585864) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129789796432) (lf 6051225687487578062860) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 50031738724379) (lf 126452897726550) (lf 999910174930747466) (lf 50031738724379)) (node (lf 64874541793302) (lf 8412580083304722071596) (lf 64874541793302) (lf 64874541793302)) (node (lf 5839151171) (lf 1080980466318360660) (lf 5839151171) (lf 5839151171)) (node (lf 3178761) (lf 7305631310497920057364) (lf 3178761) (lf 3178761))) (node (node (lf 87046201075363972919820304) (lf 125355869110316) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 7822338320538517733428) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 9371972930014716657754) (lf 1826911) (lf 1826911)) (node (lf 3260741) (lf 6493974574551758274586) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 792718203792261146) (lf 1106053)) (node (lf 12013838499) (lf 112162668904506) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 1026919677798563892) (lf 55531042054213) (lf 55531042054213)) (node (lf 1144037465621479582) (lf 9372063005305799114848) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 42333143932933) (lf 864776894657298443) (lf 7453250308979743342630) (lf 42333143932933)) (node (lf 102816082665643) (lf 126458870415456) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436416009) (lf 9150503900445091135552) (lf 5436416009) (lf 5436416009)) (node (lf 66528037642343) (lf 909828288926007304) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 1053944576715079738) (lf 999903583229689918) (lf 1204243)) (node (lf 11879686289) (lf 9150539909450900865052) (lf 11879686289) (lf 11879686289)) (node (lf 14966989007) (lf 9150593976835685220424) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 7453232280287582666764) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816283967642) (lf 1008900880974135340) (lf 102816283967642) (lf 102816283967642)) (node (lf 5839052823) (lf 9371972926716181774420) (lf 5839052823) (lf 5839052823)) (node (lf 3227925) (lf 8191246162823429537812) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3309935) (lf 7453223284083444187168) (lf 872488965)) (node (lf 15369281699) (lf 123158187999296) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 9150593965840568942644) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 5682227753418909384712) (lf 6913040483) (lf 6913040483))) (node (node (lf 139271) (lf 1144000076588236828) (lf 855775195645329446) (lf 139271)) (node (lf 26941055082509) (lf 139653681234026) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829040083011) (lf 8855419045659984740416) (lf 58829040083011) (lf 58829040083011)) (node (lf 58830449360938) (lf 7674755336560062316552) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1220629) (lf 1144019867797536832) (lf 12348932200) (lf 1220629)) (node (lf 12550840499) (lf 9371954881531346681884) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298487312) (lf 9371900864724097204300) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2039929) (lf 7453367388276404027404) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 1144042957541720170) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 9371981911925203976236) (lf 140200686117051) (lf 140200686117051)) (node (lf 1549304248956272712) (lf 1026943867054456918) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3244321) (lf 8191102048734865047574) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221601413) (lf 13422878792) (lf 891800694129475616) (lf 13221601413)) (node (lf 6912598055) (lf 136352864600136) (lf 6912598055) (lf 6912598055)) (node (lf 98530627489893313900199942) (lf 864793388808405050) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8634112179769926238370) (lf 7453151213295266594824) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302667) (lf 1053936880133685292) (lf 91266847932454) (lf 1302667)) (node (lf 4228259887) (lf 8264952078723155656732) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 9150639008433912496192) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 7305577262904345001996) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087519248530) (lf 1008922871206674439) (lf 7674737355146901635140) (lf 954862087519248530)) (node (lf 101167217918100) (lf 8264952087519248678956) (lf 101167217918100) (lf 101167217918100)) (node (lf 132506252353681) (lf 9150611993433217990732) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114579134) (lf 6125012668180596998164) (lf 17114579134) (lf 17114579134))) (node (node (lf 12819095707) (lf 128653330300956) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 8486367063997741006900) (lf 106115691389105) (lf 106115691389105)) (node (lf 999919527894007962) (lf 1117024657037197398) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 8191246163922941165590) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205138888510980100) (lf 15301959780) (lf 7453277329477995986980) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 139652204838996) (lf 101166882275492) (lf 101166882275492)) (node (lf 4899528773) (lf 8486484160886587736122) (lf 4899528773) (lf 4899528773)) (node (lf 61029942616135) (lf 7453223270889304653832) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473609) (lf 1008905281906409524) (lf 8191264189316566958122) (lf 3288473609)) (node (lf 62126769446959) (lf 9150449837458353291292) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432077) (lf 9150539933640156676168) (lf 14027432077) (lf 14027432077)) (node (lf 1974448) (lf 828747003226963980) (lf 1974448) (lf 1974448))) (node (node (lf 85232590831888008332066826) (lf 1026940571136852058) (lf 122053173510238) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 9150449846254446313516) (lf 16711622837) (lf 16711622837)) (node (lf 14295916739) (lf 8412697198885266473044) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 7453223277486374420500) (lf 3293449) (lf 3293449))) (node (node (lf 106113677893777) (lf 139649520484396) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624713411) (lf 8486421107193269551156) (lf 13624713411) (lf 13624713411)) (node (lf 53332690001999) (lf 9371999951612480929882) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227975) (lf 7453205266386399789082) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 7453223280784909303834) (lf 286725)) (node (lf 1008911880453079196) (lf 12080300084) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15235342531) (lf 954862082821095476) (lf 15235342531) (lf 15235342531)) (node (lf 69825364451415) (lf 8634103170363527299168) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 900799099506311300) (lf 16107233392) (lf 7453367401470543560740) (lf 900799099506311300)) (node (lf 1400875) (lf 15704342614) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 9371981919621785370682) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 7453232278088559411208) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 1080962874132037639) (lf 7453340386469849055280) (lf 9731940489)) (node (lf 11216124835161333678124) (lf 8486421093999130017820) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5436465223) (lf 1080973869248593992) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 828750301761896460) (lf 974931) (lf 974931))) (node (node (lf 102815008776339) (lf 1117012563684425818) (lf 102815008776339) (lf 102815008776339)) (node (lf 32439015923739) (lf 8486403088396713525292) (lf 32439015923739) (lf 32439015923739)) (node (lf 1744981) (lf 9371927890719907987540) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 828755799856988180) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3244383) (lf 7305766421785276301338) (lf 1204359)) (node (lf 8338730055520019054755) (lf 125356808634426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 1144013269855027252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338129) (lf 9150666049822886068324) (lf 6510338129) (lf 6510338129))) (node (node (lf 81000834017453136398098442) (lf 85767678558219) (lf 855785095410728998) (lf 81000834017453136398098442)) (node (lf 129205167055019) (lf 126459138850916) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455614601) (lf 8486457142587358347328) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500738633) (lf 855758702970912776) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5570224147) (lf 1144016568389681163) (lf 909835988728627270) (lf 5570224147)) (node (lf 12953460881) (lf 1053928081825906716) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412365) (lf 9371981927318366765128) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147479) (lf 765688909446594572) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944663597068) (lf 1080989262411497483) (lf 15944663597068) (lf 15944663597068)) (node (lf 69823350956091) (lf 8265123224305089069100) (lf 69823350956091) (lf 69823350956091)) (node (lf 5839167561) (lf 9371999948313946046548) (lf 5839167561) (lf 5839167561)) (node (lf 3227927) (lf 999880488116797460) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483134469) (lf 85771235328007) (lf 7674638256163890004000) (lf 2483134469)) (node (lf 15369347237) (lf 136352327729216) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167501956) (lf 9150611980239078457396) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181459523) (lf 6493884492663606050824) (lf 7181459523) (lf 7181459523))) (node (node (lf 385035) (lf 864785695783780396) (lf 7674737338654227218470) (lf 385035)) (node (lf 97318390292645) (lf 7527046286976412385308) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385788735498) (lf 8855446067257749012544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207784521898) (lf 999873891047030792) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46732801122309) (lf 981896878281670732) (lf 891817186803892286) (lf 46732801122309)) (node (lf 1482805) (lf 9371972895929856196636) (lf 1482805) (lf 1482805)) (node (lf 123709085573321) (lf 1117004865827684428) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712122552) (lf 909804097925365772) (lf 16712122552) (lf 16712122552))) (node (node (lf 2080595991) (lf 1144050654123114616) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299262110) (lf 9372062976718496792620) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 50033349713947) (lf 1144037459110920278) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227941) (lf 7453277321781414592534) (lf 3227941) (lf 3227941)))) (node (node (node (lf 73735) (lf 14227767307) (lf 8191291205416773091360) (lf 73735)) (node (lf 11879637157) (lf 125358016593996) (lf 11879637157) (lf 11879637157)) (node (lf 113812943986883) (lf 9150449853951027707962) (lf 113812943986883) (lf 113812943986883)) (node (lf 57181383442468) (lf 675614717875765256) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1695879) (lf 1144008871808172043) (lf 909828291207708714) (lf 1695879)) (node (lf 4228243495) (lf 9371756723147742019612) (lf 4228243495) (lf 4228243495)) (node (lf 43985633099788) (lf 918844280918343752) (lf 43985633099788) (lf 43985633099788)) (node (lf 110621361578709332299202606) (lf 666609718046916620) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10256777031044682629126) (lf 1053958870366240852) (lf 909835983359918150) (lf 10256777031044682629126)) (node (lf 3422871575) (lf 7084387488397454164012) (lf 3422871575) (lf 3422871575)) (node (lf 8855446076609906933904) (lf 9150639015030982262860) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3219847) (lf 7305604288900155785236) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 105564659515436) (lf 1318945) (lf 1318945)) (node (lf 106115624272032) (lf 8043681235024925491252) (lf 106115624272032) (lf 106115624272032)) (node (lf 1843413) (lf 8634085152666482901082) (lf 1843413) (lf 1843413)) (node (lf 3326257) (lf 909809595080851478) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 7453232287984164061210) (lf 155659)) (node (lf 1335331) (lf 126455917625396) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 8486457135990288580660) (lf 1613893) (lf 1613893)) (node (lf 140202833862875) (lf 8634112177562782056544) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 352267) (lf 16643981323) (lf 8191264186018032074788) (lf 352267)) (node (lf 58827831877675) (lf 123159932829786) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436416069) (lf 7822320312737077985344) (lf 5436416069) (lf 5436416069)) (node (lf 135255434215590) (lf 7305676339897124077576) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 10805715081) (lf 1144013269854748683) (lf 891809490222497840) (lf 10805715081)) (node (lf 11879702701) (lf 954848888681562140) (lf 11879702701) (lf 11879702701)) (node (lf 6375989323) (lf 8412697192288196706376) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 8191075021639542636556) (lf 679987) (lf 679987))) (node (node (lf 6862900449933387776138) (lf 1035951068926492768) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 32438948806682) (lf 8265096202707324796972) (lf 32438948806682) (lf 32438948806682)) (node (lf 14295916693) (lf 8855446078252865290324) (lf 14295916693) (lf 14295916693)) (node (lf 3211535) (lf 7010555462912068419604) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3211625) (lf 7453367395972985421850) (lf 1335435)) (node (lf 29140078338053) (lf 136351925076026) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377182403) (lf 8855419039062914973748) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332622835744) (lf 9150666050922397696102) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 112711552835717) (lf 1008892084880637963) (lf 936849888703545382) (lf 112711552835717)) (node (lf 8633913991695816810634) (lf 139653278580836) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 936859236700815496) (lf 981890277923536960) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282196222757368004680) (lf 7674728314962298044424) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12013707411) (lf 1008911876090232843) (lf 936859785516154954) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 8486484144393913319452) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192783) (lf 954875276960628812) (lf 62128917192783) (lf 62128917192783)) (node (lf 1040503) (lf 792710507210866700) (lf 1040503) (lf 1040503))) (node (node (lf 86322065875085) (lf 1144039659006836836) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341807) (lf 8486511174787770613804) (lf 4228341807) (lf 4228341807)) (node (lf 8120885321) (lf 1008926169741606998) (lf 8120885321) (lf 8120885321)) (node (lf 3195163) (lf 7453178242589612261398) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 11543863340) (lf 909828290536620064) (lf 4630814725)) (node (lf 99517413499013) (lf 13422477384) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 9150620987438333214772) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789635) (lf 7674476113383164837896) (lf 15369789635) (lf 15369789635))) (node (node (lf 647199) (lf 94567328825388) (lf 8191264187117543702566) (lf 647199)) (node (lf 792728653582860428) (lf 8633850931400998748188) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129206509461699) (lf 9150611986836148224064) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574823) (lf 6051198665889813790732) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525670547) (lf 1053954472319729740) (lf 909831585313407038) (lf 117108525670547)) (node (lf 29140413874196) (lf 9371981903129110954012) (lf 29140413874196) (lf 29140413874196)) (node (lf 132505178579145) (lf 8412724216084984234060) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826908110942) (lf 5903633724897170210836) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 6375596055) (lf 109961632350236) (lf 6375596055) (lf 6375596055)) (node (lf 1144019321196232862) (lf 7379562419573154644020) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 50033282596890) (lf 1117018059967332438) (lf 50033282596890) (lf 50033282596890)) (node (lf 3260711) (lf 7305766419586253045782) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122439) (lf 14630469643) (lf 999887085589217312) (lf 1122439)) (node (lf 11879637129) (lf 14227783764) (lf 11879637129) (lf 11879637129)) (node (lf 927851487757353094) (lf 9150485882748046737466) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15369781444) (lf 7305604282303086018568) (lf 15369781444) (lf 15369781444))) (node (node (lf 7600842271574581133446) (lf 900818886352863243) (lf 7305766430581369323562) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 8412553052910864777244) (lf 11879702695) (lf 11879702695)) (node (lf 14027432139) (lf 9150503904843137646664) (lf 14027432139) (lf 14027432139)) (node (lf 62129856913457) (lf 7305586270103599759372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10604437638) (lf 1117009265149542484) (lf 999907975907491910) (lf 10604437638)) (node (lf 34088216215574) (lf 864785692227010604) (lf 34088216215574) (lf 34088216215574)) (node (lf 6107603027) (lf 1026937269984608340) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 6272613642368306118676) (lf 3293443) (lf 3293443))) (node (node (lf 53330676293661) (lf 11543429164) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 8633977045384704884788) (lf 4765294659) (lf 4765294659)) (node (lf 1745053) (lf 8486529214475047567450) (lf 1745053) (lf 1745053)) (node (lf 3178821) (lf 6051252716781923729434) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 7453250302382673575962) (lf 548883)) (node (lf 6644129827) (lf 139650057355316) (lf 6644129827) (lf 6644129827)) (node (lf 55531042021443) (lf 9371900851529957670964) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699612319) (lf 9371999954911015813216) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1400971) (lf 774704907143184412) (lf 6494019617145101828134) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 136354072559706) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4899512329) (lf 918839882871832640) (lf 4899512329) (lf 4899512329)) (node (lf 62129454243941) (lf 7453277314084833198088) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027071633) (lf 1026922976333217803) (lf 909823889134665776) (lf 14027071633)) (node (lf 16174686383) (lf 8486457122796149047324) (lf 16174686383) (lf 16174686383)) (node (lf 7449862223) (lf 8486511190180933402696) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 6272640659568023879692) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539877081226) (lf 1080987063388209163) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454634) (lf 8855392013067104190508) (lf 104466155454634) (lf 104466155454634)) (node (lf 6376054855) (lf 8634103163766457532500) (lf 6376054855) (lf 6376054855)) (node (lf 3326223) (lf 7453340371076686266388) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3162479) (lf 909811794104107034) (lf 1597603)) (node (lf 10773348927598900822020) (lf 116561118134336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111478853765) (lf 8486511179185817124916) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101206689) (lf 9372063010803357253738) (lf 15101206689) (lf 15101206689))) (node (node (lf 7527046286980976582794) (lf 1053928084040663068) (lf 7305766428382346068006) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 139653412798566) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 8265123235300205346880) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 8191246156226359771144) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013756563) (lf 1053947875249963072) (lf 114361558220880) (lf 12013756563)) (node (lf 3557187619) (lf 8634085118581622439964) (lf 3557187619) (lf 3557187619)) (node (lf 101553901350691461298487368) (lf 8634031101774372962380) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16712130791) (lf 7453340366678639755276) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805813389) (lf 1144040758518464614) (lf 10805813389) (lf 10805813389)) (node (lf 96114251527134608856825886) (lf 9371972904725949218860) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8120967241) (lf 1080983764853276758) (lf 8120967241) (lf 8120967241)) (node (lf 3326235) (lf 828753600967917590) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221568645) (lf 12886007872) (lf 7453367399271520305184) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 126457259802696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151012419) (lf 9150666023434607001652) (lf 56630151012419) (lf 56630151012419)) (node (lf 15504007331) (lf 6124985639985762959368) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302673) (lf 1008900883859898412) (lf 936839989340799014) (lf 1302673)) (node (lf 1433647) (lf 7379508363183486566428) (lf 1433647) (lf 1433647)) (node (lf 8634058123378647646346) (lf 9150620994035402981440) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574767) (lf 828743704692031500) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283269) (lf 116557292945492) (lf 999903578263633982) (lf 117110136283269)) (node (lf 99517816152213) (lf 9372026939125384740892) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353737) (lf 8486529206778466173004) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114775774) (lf 7453160227091591118868) (lf 17114775774) (lf 17114775774))) (node (node (lf 12819112095) (lf 123155772080156) (lf 12819112095) (lf 12819112095)) (node (lf 4362584096) (lf 8043645206227906461748) (lf 4362584096) (lf 4362584096)) (node (lf 122610245066955) (lf 1144040757645852758) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 7305793441184017317910) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 15033524320) (lf 7010528450110397169700) (lf 1122313)) (node (lf 12416491657) (lf 126458065109076) (lf 12416491657) (lf 12416491657)) (node (lf 1035941177349128326) (lf 1026922976333447226) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369535652) (lf 6272631650169745866760) (lf 15369535652) (lf 15369535652))) (node (node (lf 3288473613) (lf 1008905279020367879) (lf 7453376411968333201450) (lf 3288473613)) (node (lf 12819226791) (lf 7822284264148849655836) (lf 12819226791) (lf 12819226791)) (node (lf 13758980237) (lf 8412670170690432434248) (lf 13758980237) (lf 13758980237)) (node (lf 62129789796400) (lf 6125012663782550487052) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 32437673615379) (lf 128652189450326) (lf 999910175333400650) (lf 32437673615379)) (node (lf 64875347099670) (lf 8486367059599694495788) (lf 64875347099670) (lf 64875347099670)) (node (lf 6107586627) (lf 1117009263874195540) (lf 6107586627) (lf 6107586627)) (node (lf 3211529) (lf 7453205263087864905748) (lf 3211529) (lf 3211529))) (node (node (lf 10625756967207516225552) (lf 126455380754476) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5570650179) (lf 918833285802065972) (lf 5570650179) (lf 5570650179)) (node (lf 53332690034775) (lf 8855473103149164445786) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342661) (lf 828750302701420570) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 882806692369694746) (lf 1138821)) (node (lf 15235063971) (lf 116560715481146) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 1035926877187522612) (lf 55531042086981) (lf 55531042086981)) (node (lf 9371954918371161129118) (lf 9150621013826612281444) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 42334217805837) (lf 864776899690758172) (lf 765703203500408870) (lf 42334217805837)) (node (lf 129204361732267) (lf 128657893703776) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729796874249) (lf 954868679890862144) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243913) (lf 101164197412872) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1543675923) (lf 1080966172666970119) (lf 104465953521726) (lf 1543675923)) (node (lf 16174686381) (lf 9371900838335818137628) (lf 16174686381) (lf 16174686381)) (node (lf 13893198023) (lf 9371954905720602493000) (lf 13893198023) (lf 13893198023)) (node (lf 135255098540210) (lf 6494019602851450667020) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 15944730714125) (lf 1117015860944044043) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 1026915279752052780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232641470487) (lf 8634112170965712289876) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277077) (lf 891794097059708948) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 828753601639006240) (lf 1409359877)) (node (lf 125905692565667) (lf 125357211287616) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 9371954894725486215220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181475939) (lf 5903588682303826657288) (lf 7181475939) (lf 7181475939))) (node (node (lf 253969) (lf 810742494416699403) (lf 855775196047982630) (lf 253969)) (node (lf 26391299309604) (lf 136355548954736) (lf 26391299309604) (lf 26391299309604)) (node (lf 58829979623499) (lf 9150566950839874437184) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772434634) (lf 8191264170624869285896) (lf 15772434634) (lf 15772434634))) (node (node (lf 29139004465171) (lf 954873077803057159) (lf 7305793463174249873470) (lf 29139004465171)) (node (lf 12148170915) (lf 8486529180390187106332) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 1008918473160179788) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121139304) (lf 7453376395475658784780) (lf 8121139304) (lf 8121139304))) (node (node (lf 2214846491) (lf 1117024658312331376) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117039) (lf 9150638997438796218412) (lf 140200686117039) (lf 140200686117039)) (node (lf 1549304248956256328) (lf 1035951066443415638) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3277089) (lf 747680008495218710) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074183301) (lf 13422911560) (lf 7674755349754201849888) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 139651399532616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 8265006138411358617658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 8191020976244990836744) (lf 1876069) (lf 1876069))) (node (node (lf 1433739) (lf 1080958476085460999) (lf 7010555475006696325162) (lf 1433739)) (node (lf 7449485359) (lf 8412526031313100505116) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 9371999937318829768768) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 7453151215494289850380) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087049461892) (lf 1008922873824018516) (lf 891820485338775620) (lf 954862087049461892)) (node (lf 99517749035156) (lf 8412526040109193527340) (lf 99517749035156) (lf 99517749035156)) (node (lf 8855446076609906966728) (lf 9371972922318135263308) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140204243140798) (lf 6272586620770541846548) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14966579355) (lf 131951865233436) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 8855301945472603127860) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843419) (lf 1144046255204073558) (lf 1843419) (lf 1843419)) (node (lf 3178801) (lf 891795196571336726) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188989884648439812) (lf 15436144742) (lf 909828290805055524) (lf 1188989884648439812)) (node (lf 96768164659336) (lf 14630469718) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259987013) (lf 9371954898024021098554) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 6272640657369000624136) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957257) (lf 1026919677798285323) (lf 909820590197129258) (lf 5435957257)) (node (lf 35737416605713) (lf 9371810766343270563868) (lf 35737416605713) (lf 35737416605713)) (node (lf 13758931085) (lf 9371900862525073948744) (lf 13758931085) (lf 13758931085)) (node (lf 16174940336) (lf 7010456379322219577356) (lf 16174940336) (lf 16174940336))) (node (node (lf 85232590957989897477251082) (lf 1035947770391609434) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 9371810775139363586092) (lf 16711688377) (lf 16711688377)) (node (lf 14295916691) (lf 8486484175180238897236) (lf 14295916691) (lf 14295916691)) (node (lf 3326217) (lf 6272640663966070390804) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454621) (lf 105565196386356) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161584323) (lf 8633995059783214399540) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701911) (lf 9150666044325327929434) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260743) (lf 6272631660065350516762) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p35709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6c3ec88410ef201e298cd0ad262f0da47e5480b8fda202a98ac8430f594c4e42088450f8e1f343f0823504be4c4634b8308a61f00d4222530d812a077c97a530b83aa05a2984c1d501dd4c1e01b8444a4db49b414d519d80ae4672982c72f0e214c0e2e38710a6030af407b920ea5ff01ac12f52fd820a142406852fb84ee0b323c9c79301a14be608c92f78a3603ba97ac11925e7147407747d18fa20292574c3ab15d14bc618b80eea5df03b41e7479f90761e7a976c2f1079d4bae378853aa5d30f4c0f852e78ff21dd2972d2250ff54b8e0cc8202a5c3001c03c52df8ff6201e4228806a5bb025c17680ee89ab026426a52db80ce03443c688430eea01f40039210864b0c9407752d987c6080a91ac0d1246a059a969c0d10f1a1e4442188410eea1ff4969845c89b3026426c52d780e60bbc07752d5892614e2969c00900f94b4614d801502f54b3e3998710a59b00f405252cba4c61f62964c0fd0a1a1daa963c80d0a751e5e3cb80d0a58b03443c688430eea01f2961c06702cd4ad606b80dd25694b061d181f0a57f498c408476b891a019c3b552bd856e0c1295dc36b06ca1c4295cc78d01a12d9e5b383b316fd4846908825ea563019c95852b7a4c61f8a95ac4fb016511be1fd846ea567019c04052b1808201e2957c06724554ab60338043093201ea955c3d306194aa6315853ea54f48dc3d85223803603449118764a54b20a43ee52a382564a8603881e302d54a7e42087f2a53b04ac93a48038fda200a3e8c7d101a14a6e3c780d0a34f034429f91a70f194a662168240a52f49940f8529580ce03cc050807b2527498c3c24295870a0a52948c5730bee172a947c08f05294a3606885f903e94a2e41d87daa513205c3f6878aa50f0284942c7dd10521e22941c09302160b2c92d47958f2a0342940c3350699474e3ea91d3060949fe39685ff0ea549f60ee83cea4f748c41f5527986760ecc1c55231821248c23cdc79b108a1dda93bc1070ee1482606b80dd241149d603881e102d149ce1ef810f040549c619a834aa4df0a5c936c0d124461f5a935c8430fa949a61e8830ca4cf21043e652658f7a498e4208778a4bf01ac92f526181d60f3a91dc7d724760c228e4c0532391497e01f80788f0721143c1520da41a0c220bcc78d0faa03440bc829aa4bb043492dc05b01614966047806b042a492414b87cb24af21143eb525580d64922919c1bf033a034405187d18f1a210c3c047718126014405847638f921f443b187710eea200491952538f2203423b5c0d10f1a1e443b1876b0eea1ff4919d23300f94946068845f0f22493e42087fca49b1f24924524b8fa220a44005249842a097a923c1e1248b01c40b752438366080a920c3f50b42119291fcab315821b6455c523d81420c143c1923b908a1f8291cc0990a3203ba91bc8410f4d48d63d388410f211f963b887e4a467002422f5231812606cc904522f90861e8a3b3c0690ecd48b6034804101f648ae03c920b81a2482c3ba522990761eca90dd21b0f91489e42187c8a44b21143d747f990861fe2911c8450f1d48863dc81f2a43f07c4068920b0f71064e04a81928ecf0494068878d0f1e1e443b187670ed61ee43d787a703e605f42fb81668f9f04ac0b447a98f5220ec3e7521d8f46486e4218774a4331eec90bc8450f3546fe04c91bea42b1dc43e852138c7e1ae2908c7d101a21dc43ca4197812a04cc0cb520f860a483606887df2417210c3c6520980b202c2903c0d9079d48163958750a40702540cb43cb8e461cfa1e4c3cb01d20f227f0cfe11f7219fc7ef52018e6a47fe1bf8742a3fb05d40d151fb8e461d4a8fcc2f907a947de3978752a3eb07bc1eb51f38a4a1bea8f8c7350eb147be08b83eaa3db0cb418c80eea3d700cc01a865ca3d30bd415551e785e60ab28f2c7130e8115a62b785790846006c3f788430ec1157e2af80db0ad1478e39783ab06e1478601080350881477e1cc839d012e086c17a82aca3bb148c8d851db877a0e628d2c5e9040e08140eb83e49ac3100c8d24d5d8132147c20184d89ab70de41ad4d579aae356c34b86a31ac5356e6b486991ac1355e6ae8d5b0d3a355a8ecd1cd1d8a122475a51d7861247563e491d390861f7a8e8c52303c6186a3f4c8430fd1473e06d80eb0409473624d84831d71472e03a846ea39301bc0878086a38f1ffc8e2c83b0f51470e19e835a843f03840738038843b087410f871ea38301d428f846ea37f148426c51bd86b205628ddc0750e821cdc23b51b9821e46de0ea8202a36b04c42c251b38a3a46c60ec861a8e8f1cdc3a351af821e0754102482590862092106c12b02b5081e10680d7040d46b639a8744a35718d428e8566a35314e43fc91a7908620328d2c0990a3e13428d1c24b0ced46860ec86330409466e04c83fd2335187628d807509460fec23846198c3a03ac30c51978a36465a30fc1d90c6a147430f519f80de146c2538470a33b01bc08984a9010d466e276851909a1466628d84a708dd465e2538566848309541208038a32b12fc2e4519384420aaa8c8c4bf0b9d463e2a3855901dd463609c81909aeb35d46c785a91b8535d62d685b31ae9462e2be857f0071462618086f8a2af0cec1d18388a177455c8a286872175461e11082f304c946162fb91838ae617228c0c301057d45fe29885351aa5) (ReplayFast.packedGroup 6 0x5ec3d887b3108220ec3f987db05360a6400c800704260ad483a80b504ee136c1ae82570cbe10cc21290c2810302040b090b9220e43c47e8911b20520dac8288125038e023429e810108ed14f615b8277210511de10a82db00d601bc14b92590fb21f5c33c8841108a1e9c3c787e102ce0344184845b0a06450c23a84a7229e1bcc8a5436b811a0dac79b84770a57420c13b911a88ef0b6c046821505720a5c3eb88450fc21f6442087c701ee011c92c8309046a1a5c8a7436b821e0b6c0378051223609dc1b59083010e453c08282b722964964253868122850dae028810f042a0b6c03782772106021c8a782b724b21a0414b91430fae129c422914b0fc21bcc184416182c2428c1b48fc682c3058423b836b05ba023c10a83691f5e3bc41c2829b0fb21f5c42088450f8e1f343f08fcb057203dc10a806b04ee3ed40239249061208d434b8fe688ef0b7484e900f1f763c7404781c9070a01a409280f705720a643eb87dd108a20a43c787e10f6a03440bd8199033a067c8208f83021e472418283d10406076486792fd0a260c2e86684a7218905860b0830b06d70da47e1430b86164c7a1b2c08f020e1ef43ec81f1052e066415a87708617085404782dd070a0a6c3ec87d70fba210442288290f9a1f843da830b020a0da410a806b00a2041c16e806f1fc6021c7f384a704be1a047ed430b870a072416e931906d20c2c13b8fb11f6a0f4c95e430ba63a041c97d877082c30144083806f213a403c7dd806902c2030c08290cd06161f6442087fd010e467423c84a7218643142ce83ef08b90c2e1c2808f05ba0a6c109907504ee4c6210bc635236505867dd8125039242741c2808f05ba05840cc817b0f6620ec3ed829b042605e683a827721590586028806f020e021c04982dd0ee202cc92d82b50fae21143f0830506120f441e99041040e43442a686f32199020618582172172441c81490f11d4a3f4488d8365038e03f410a808d05b601ac0bc8f9702c205e47cb8059038e03f410a808d05b601ac0cc81b320a211bc040836b021a452c24f914e88df04940e380fd0eea1de442188410f461ef4961918503e50dae07e808108f20dac14b87d7108a1e3c3dd87e101a207cc18485030c4a14ac375856722950dae07e8079008645040408093056a02d426d84fb2296113c243914d228601d4291846e82f3049407e8215011a0b6c035803f24be1dd442187610f9205e400d825f0a060fb422b914300ea11da1b2c1c701fa085404682db00d60d94828836b0332066c7cb816182c2496414b86790fb21f5c42088450ef21e3c3f0807901020344184804308a24ca20b0c0fd042a0b6c0358093056a0adc841805b016202e406a80db021a0d648a5853d10821e4406885072286058423bc06b08de11dc3ba8679108649320b0c0350bda0582237c0790102010c23c846f228114f603587790f9a020412f8479090e19e423a9142889f4bf4284862b0f1a210c3dc880d03ee0c0429e436b824a071c046806b02fa1ec43d78841108a1de43d387cd0f1e1eec03c80812586097c06881f30086113c33c852b264d0d9609281c701fa085404682db00d60d9492c82970cf21f643eb87dd1082211441487790f4e1e3c3da925f256201e4040816701a205f47cb9083007611e42278503033246f48a18027006a11c21b2c10901fa023404982b5056e48c48418f9700b6497c05887750332210c3d6817c842f0c2c30f90a3213a3a1c8078fbb05ba023c1c2806701fa0724092836b06ca1b540c0817b0b8206648c1904107a6085c86785c30fae21143dd87eb03ee0edc312874b0c31170e07e8067011e0b7414d925b000e0434866807921a21de437988410fc64aaa10bc125011e170c302829b042e1c428c1c19900ce023c16e810924b61f6442087a72636460c0b3531b8fae21143c787d910821e9c997525b811e024c14d829904260ad492d90748c0b1f643eb8841108a1e9c3c786048dab03f40338385011e0b743d887b3108220ec3bc87db0da94b8603380788dab4b8414d461f861601ac17383691f5e3f1c7318fc3011a072407e8385042a0a6c3ec87d70fba210442288290ef21f343c787e10fd61ed412f80d10cf2187c7f2931b1f620f4c95583b70daa3fa298dc1c90212076498d83d104064c760468199036605ec0908f56a63703f41738305056a48c492f8f568c3f03f406892fd0a263f8c7ed861d1fb2010c03e84991fcd104638986c48617104498e85c12636428c84e8e87201e3eec78e82dd011e0e1403380fd0392049401e82b905321f643eb87dd1082211441487790f4e1e3c3f087eb0f12034496680a103320674820932f219e0c2c1e882070c6a433424e807a86170b741db830b0e9614a430f90cca65f03f403382dd0c0b03443028166a6370da498d8faea65b0fb422b86790a064cae885844b80ea11da208d0b9220e40a48788ea51fa23cdc03582db011a085407e81c7024a00f415c829724b21f643eb87dd0cf2210442288290ed21de43c787e10f12006c03e80d106120294208844b265314b4993d141228618748a55325a5160a6a991c1d90c414c8636287130eb54c7698e900f263f0da47d7531d811a072498d90a3213a3eec78e82dd070a049415c818105324a2e94587b2a637023403582e706d23f1c7318fc31de203f41c28215007a)) (q (ReplayFast.packedGroup 6 0x1db400d47698ed2006a3b2c76500351d863b0801a80f303ec033807882df06fc0b7514d80ba4ad2889c1d724e5441e04b91e68fbb025c8f447d780ea46623e6c113232d1f2608b91aa89a3026426840b9812602e205ac0930169134e04c84d289af026426b426580e60992159c09705650aae04b82aa855b025c15642af812e0aba3dac09723250ac604b82b088e301d4238408780de021a059c093016502c604980b0816f024c05b416b80e205aa3d6c0952319064604a8190831f02540c74195812a0652239c07508e511d603a84748f1f1cdc3a046d18806470229ec073230d0dae028830b83661dc2068c6ef21a50206869850b0a2a0c2a03ec08100fa42e4883902921e20b6c04682150c3e414408080d11e6e0ae40ce82970fba20a43c480a1007a011c2958ea481a3441c30f9051205243c40688ea502c21e347cb425fa3a60a5a0b0c101037e085404682db00d604840cd803f24be1dd442187610f5a1f2400d816102dd03460288107220e187c8288101205206fc8788215011a0b6c0358071010e49140f1914d01a21e3c42287d7052e14f488d40d181a24bf4289914b094e450a0b6c5710e2105860be92490c8615dc1c387310e2101f6040816100fa05b480d90a321c23cb404681c905ce0e1410a829b0fba20a43da825f08ee1f320b6c2dd0c3e05b48078f03202e3ff404582b9042a46f20b6c1c906d605b43688e9080f34a5c03c416d85ba01c410a91b302d90dae04682dd213a3a1c8208f1d070a03f40ce803d05720daa3eace5d033e39323e7c1d502d301c43e7407d810201f480d90a321c202340e4838505ce085414d87dd10521ed40b487cda08a05bc3c68f9082df0234090819b02f505a603881d502d2008408e816e80fb0584040807d202e427474881c90c3e1b4682183d30da21e347c547a38cb200e23c6c12b0ef301c40b646d181fa066c94b925e80fb058404087a300e2444c03e8e711ffa1b448e48f688da30f4c0e180fd042a01ac04782dd0126497c3ba8779108621043c687d50f7a1f8c068829703ee07c495582b5056e14bc0cc900724ba40ca03ec07100fa4724368407d85ba023c10a838505361f5c422878f0fb221043e687790ed2072403581210c0a066c73980fd007e0344924801b00fa140c33c83ed089a11e423890588da30b740478215070a0a6c3eb88450fc21e3c3ec88410f9a07240358e5d1eee03f4068924925561b447d2511385ba01c4743900f208203f40e4838507a6444c7c191c9825605b2889c19b0b8607c23f9c0fd24bd05be08480930c0a06640b747a38c3e02023b8c109012605be05985e90409058604081612036428c870808d03920e14173821505361f7441487b502de3cb412f8477208a03d40ce87f3057641f413b910488ef01c4985425f811a0474095817b033e3e420b7d0e105ce023410a838505361f5c422878f0fb221043e681c904be4114028810700d601c40439249222a1a0488584a72222040c06885092226078c0b7425f80e2075423b816903320474302416181020b740b087a3202e02340e4861f208604041e9825f1e4a06748e4877121cd472601d805520f20af491e47719e4a405c046806b00e24724095816901ae078c043827721fa41e43b89300a3933c947c580452086405c0ce8101011a48f415e827720f1097e82183d3202e072416e90e700a2041c8218101202e02340358071010e09dc12f812b02d2078c87e845703321dc4068878d10861ee431481f48ee3142428990fb094e43da22bc107059a1dc212fc05100e209dc83c821121fe041c04380932086040480b808d1f160484025825f056a1dc42f880b484bf01ac182920f0fc621043b487c70f9a006c11a825f08ae198c87b84a521e91fae03587d926261f5a3d1c2dd011e085430f87a30fd63c0c7fe82b9237b0a5c3eb88450fc21eba3f5c21505ba1fac799904f01ee0ae40ce87f2a367047409586052307460c0ce819b1dbd460e786819f1eed1fae10a87eb05720adc3fec2771e291fae16e808f070a0a6c3eb88450fc21f6442087c70f5e3c3407b87f3033e1fac0298f768fe7023c1c2829b0fba20a43c48605000a02823d7c2dd0f5d1fae0cc8f0d033e3ddc0958159068e0d6481e804704651e8e3f59021042a023c16e8277200e0adc3d182968fd70854047806b05ba07241c2829b0fae1f7442288290f1e1eec3da87eb0c0a05fc08e87f305ba01c4827810107a607d40b480d103c617e489847f38fae21143dd878f042a023c03582dd00e21e8c0b482b704ee078c81e908f02020f4c94647eb820e08540cc8771056a1e8a3d9d04f03363e523d7c10107a60c123d1c7d7108a1f843ec88410f9a0144083806b05ba01c4043825f0f460414080905f0f4f418c253868120b11e8e16e830506120f4c83186810de64164253905e8f230a5c3eb87dd108a20a43f08789060a02841e892e28dab0ae415b8f148c3f01c40ea816e8c0b023c0e48385264a05ea23bc10f23721dc497d83e482c30b7484e900f03920e140b0904107a604041c282dd08ee42b22e1c08f0f7e1eec41d88450fb61ebc9684477811e09dc83a8213056e474c14d4161811e01c40ea8169006600b4010811d026a04ac7c181611e3a03dc15c8045033e0dae943829882c301c4087808702c246bc2f480b282c311e4087808f0332) (q (ReplayFast.packedGroup 6 0x1ddc9359217052e0a6c15a931b033205cc0588835021a417c3b8c50b20c90c1e12f807d257a075c07e83a1060e41fc02d81b70ee14cc6931807aa65f0fec238436b81fa12741b5532981fa0b6415b9294a64f075c1ef932584164c7e2f58202a627085416c9313056e3df409087f3007e4c763ba877724d6485c14d931ba4e20522989c0fd042a0b6494a82971efa1f6493187f2882f3e848468121082d4c063d3883ca5fb1bcc89952d1a556021a926cf43250a42323d3d1330d02449a183c3d72499097e03e825f01ee0c1c78687a71c994ad61f7845e8f4f03dc79980f107be4bf4889430784be04140788081060e39cc82f92d1056e20f402887a7010d0c1e03e8307020a3af407892b51d394b563728ec2a57318dc10452b583ae0f7c92ec63704151f8628d844a860f4ae403e808124ba09dc10a82d9052e495c3f0805103ae04140788087256a0c1c1e8820b225e155c3618ab8a56b09dc95a525d80a2075c078808704fa0f7c92e820b06060b3405a89f90a9a1c0a92ec3df059a279a12fc081042a023c03e83a124ba097c925cf0d0572492a12fc21500d60b64047825f1c9a0ae441e82970cf21f6495292370f124b543e78e63038e04940b3879508b6140c759844b07da0fec3b780491d594b5672687d525aa3972955c2150daa48ec16c8297107a4aac9428f450fd61bcc0278f43233a3cf212fc3a104be09dc980530b8aae1c0a980cf3305720854047924aa5fb075c97cc5eb0415097e1d0821507ae023c926825f05723c5296ac04501414976040807d24ba4be473992d5037249da97cc215011e075c084923103660ad412f83d104054976040925d25f239ca97dc54f0e0548ee16c923b052d4be67bb812125aa49dc0cc841725a34b4481e52d5859a4b4613b904e882f085416c82b7107a105c14b52cd856a4b2e93b92c98be202d292ec07d24ba4af474e52c3901a14e295ec3df0212075c0db8202882f085416c87d90f8e1e74952806b011e012c3f58416a4bb497495cc2b5036e49da92ec07d24ba020295ad2b52265105e025876f046a052c32184170cc94ad63779134a55742443798681211a129c844416d842a1f6439887c70f3a4a94035808f00961dbc119814b0c860d240b652a99f461bcc3408fa1094e3e6a92ec215011e097c1d083d6853304940df87810f0e4c543df817b03e203461c183d1078d02060689041020201f40408e8705323c7415c819d007a497214cc29921594a1e93192b285330e849438f83253a3eec02c810105320ad415b907506b24a5c0cc846f25c24acc02190c32552433408684fb01694aa624f90d088df04940df8775262a11bc0be529780b2058c2f680b88533040414c92b30942434214cc2d9024a1dd4917926b10820a64399838706e14a561098041251b0a5c96592e0a50f019c08081bf05b2023c0cd8121007e4b843ba87770ef64c5441a92170f7e05f40a581f30ade05e62fc85c881030344820810105b201f40408f1d057206740bc9285808e084c8f4c0a1250a0a5a040d04100a2041c08081bf010e47a47c180812159493604782b70426097a040c2d9011e09dc94e90751f760adc1098069052e495c040929aa3d3040485682d904ee41d486882b70426012c14b87d924ae1f1c3f082350612198c8f440d180fa034492652738296169c0b3524da49a42b292fc117040947a637991e8a49b0e8478e924d20ea03dc15c81d705b20f7c13b8e87007a497c06c8117219a43441e38383093e0a64965807aa4bf00f407b82b90406066492ec0a10f0a496693192e0a49b03dc15c81e7011e084c925c3d704bd49262f48208a48310041ff871ea47b072c41a40d181a242b21b5c6f10a1614ea068c0d11d0e03f403e81d706d648f41858f82a47b0f7c08481d70406066401f812125c21ddc90b814924670ccc1a5436b81fa0b6402082b704260a5c3ec925724c61f1c3f0807b046a0c2435290d081a301f40eb836b1f060344856522d846648463e387d881a30b6413b907521a20adc109804b01a20a5c3ec92570f8e1f8411a83090cc604148f4d0c3233a43328f3c19f2399474e90587f28617016418551cd824218128e4d24b08bd113e082844e8ecf072c3b3425f85b2097a3e8c08b0fa147060359210a37b03d491945698aee15a28d5c09125911d8e0368762a34b0704916460585c6181214ac08f0529466607f92d4a32f1424954519385ba4aaa8c6c50f2481461e0459294908b17c48d2484380ea4be2420c1c1258520fe04592cc907b0b8492c483b893a473203fc06700fd01ee033807a82f702340bd40a58116029214bc08f052d05f6046817c830302340c0446180da118222fc06d08bd028604580a089870244261445d80da1172232c06d08c9118e036846282ff02340bf416780d2059a260c0910981131604884c48147022c05140a78116029a41bc53309c90a6e047829a898f02442634299811e0a623b4c8410ed120c64208830903f210440f47c790821f1a3cec8410f3920d642192b88ec3210c3b04805908620da3f6c843100915ee3f6857a90671fb441f482b8fda20d2414c7ed1055208e3f68822902f1fb440b47f78fda1fda410c8291079206641488328fe320ec41047bf90761efa3b2c8450ec91f1642287f08ee721143e2457b903215ea00dc77300351dbe3b7801a8edb) (ReplayFast.packedGroup 6 0x85416c853700fa0e84357810102da39c49898f6900b24a747d781c106ce456c15a80b509f640bc02192e10eea49ac1c5829a82db115c08686af222e01f40b692971d81456e080810d042a01ac16c808f052e20f491d87d924ae19e4375926325364b849598503008611e4228856309f611d48ad5297a53a0164086934f23ad4a3602192e0a3af06fc080821500d60b640478297267a20f43ec92571fce19e493192372536049442092b30a06116c23c847522cd3b06946805b021a475c99e82b509fa02d222bcec1222e14dc03e84571ce240cc965903688af3b040849337222e01f422b816ca2e74d0c3ba508d87f6472a22bd31d253a4ca4296908d2596115c0cc91731fcd424e1fd844088af0ad494e8059037e03c406b80d9042a01ac16c808f252e3ed409284570e964d24849529786b24a5a846c52d056a4ca4846835903724a5a98ed31d23ae4b2e07880d701b20b6424f86f325661dd4965877ca66f097c7fe5173820245cc24e846f256545ce080917308de459625092b28a5b06fc080821500d60b640478297107a14b43ec92570cf2498c94d92b30a06114423c847522c94c760b08fa09d83445c29b807d07423b0473893131ed24ca499b9006a627085416c87f30eea49ac14d92fd86760e2a760c6af222e05b4760805900b64a32296c2d9011e0a5c91d87d924ae498c94d852d25654a36994931303363df2760d28d1d824ca499b9090a51b3b048ebc1611f453b06946933c8d5f445c10a82d90a6e01f412f8e711ffa075c1ef8203061606647b49245007e3ebc08f9329263a1fca29bc5370d5e428c87082e100a2041c043919d04ee11e42539109222a41f48858663009e1a041f7883d24aa0ad43e580b50f8a136c21246af8a6e01440838ec1213a0b6c35750f585b619fc37791d725fd1abe043919d04ee11e425390f521fe41e487b804f0cc6084434083ef25fe1f2c3e987c5100620ac21384610b521aba760c53700a2041c88b8ec1010e09dc2539037200e40c415b86811079445e040900e8a6f01f497e90a322224d4480d808d21c20b8410a91150a6e41140df81032602470229bc10700a24454043847921c20b840eb83df04161894980883d24aa0ad43e980b5102e136c9a885370dda445a9a8c50b222d4c0633f9116a5fb01f497e909d260243ea9a2c83524414c060829017011a0b6c0358051020e021c13b847921fe41e43799301056a02c405a84db268a410c0df934d258f20d4963534d8a1644029a2c1990de6041480b82db03ae0f7c10592310c4a49147c585411f8604844078815038e48943f2817b22ae0c32980c21105b60c243f187c724ce4bfc34090f7094a43d4027866304694bf6760900f206608540828277206e401c379934c9d8301dc0b6436580a2021c03780930202085416c92fd094e09f498082b5016202d42a78365268a3b04362865926a10d960df821507a20d9493387a724a94bf6028934f25f94d460a6823b00714bf6080923b25fa44ba999c58b02951f060408051010e1f04253928d26011f06028825f020206fc040821500d60b6404787c10f2a4a9494682968f83097c3e0819b00a2020410a81bf26664a3615a928ca68b290c1808ab8a667040416c829724761f6c3df912f0a5f14bc0f9416d84be020403e816d01b2035c083810d1d7a04040df821500d60b64047924b0f2a4a943f2829b07060f1c1e893450619115e1e78383073a4a2c19e8345033205620b6c07d0102097c0b681b900fa020412f816d08ae4ccc13f534f856a06e4058445784ee06e422b534d856e48ea2fec5fd0bf2059c953817ca69706fc3ed925724521efc94d817d03e6140c2e085f90c4a3afc0f2861aa693142c378879510421b923e0cfa10a163e920b6c1bf042a0b640b68107021a397475e819b02424a2c1c180d701b204040df83c707a207c43e093458de23b0a3e0c0d701b20b643e087b925971f949349342a553491c731416d842a0b640b68297056e4aa295ec79f0ed94aa615a84171cfa016c946d2c901613b06362864d0cb6095a20bc051259505b616c87d924ce495420b816d1d8619fc760416d85b21f64933925500a2021c13b84a702da4244340908882db0b643ec926724aa040410a82b724764aa40cd812102d9105e16c806b0202023c0df92572536105c75e924b8a163b0a20bc21505b21f649339255020201440438277082e48ec15b90910cfe424a20bc2d90fb2499c92a806b0202023c0df925725361f6c3df92a9033607cc2978416860f0fec225425f81020854047807d0742097c07e830724960c1c12f808100fa4af406c811701fa085416c934525194d1e970803d1e654d160eb80fd05b20f7c9a1877525c24acc01e8f43093e3d129a1c21524d64d0614d933f87060f1a946cf33057200f4946533d81fa085416c883d052e48ec3ec869f250d4c9e33c844b1e7d4af6040821504be01f40eb8791060e4c9c799479181fa0b6404782b9007a1e423b8c5c1033205f2183c30704be020403e92bd209e01ac3b8533ba0b24ce633c844a8ee34a747d881c7265240f407e82d9011e4cdc086905f26721dd43b88834a6734acc24f9062a66f06e4999528b82f64a2c14d5335870605ea999c35900b602cc2f68162a57b0c1c12f9329207a016c07e8081042a01ac16c808f1eee04843f9803f0eea)))) (q (q (ReplayFast.packedGroup 6 0x44143ba92e100fe03fc866910b0c0a42e417881d71086431424690d0a217084c1399074a20b403c09083e3213a4c5486190b905e2075c3578fbb078e071c99a50c3870a07240bd50a383323f1e02f810b201e427403e8fc7217241161f0901b83ae080a7e3ce87250641d4020810b05c60e1492d87d924c64b8403f80ff219a42b408583e321a21264861914d040501f603e90ac9f230eec0774f7d85e2079497a423584260a5c90882349e5b01440888275016617b474bc15b02c604bc1ad47eb8ca61b123e0c62d0a711e261f7845c80fb09e402fc05f00fa441229bc2e1107a495415a921501621df401d807e8a5b19e4238452982d600d48e5407d80be01f4873446f807a067403c444f8a46112a185c2db0cfe1bbc371425f8a4611d20b6c64d0d8902063ce878480fb017c8108081042a0b6c03e82b9052e4a943c480f7011e01ac02f825f037e067429b87950fd6029c0248e9d224246748978529247501f602f807d2041058695992bf0a7101f602f8f3304be020402f807d02da3a740b0830b089e043489792cb2265113e0b08059037e0404227915b056a02c405a819909f611bc9469120889f06fc080808f05b601ac897852d056a02c405a819909b611bc22792e1256644c40218479090e4484893852f87f60d9629191ca82c305847ca430ba53a3f2a0b6c30b00be02040b6825e8617041c02f87c082db041c1b2405f80fa05b402f90a320364384796808d061641140df80f51efa3a5c01e852f1f224a748858fc6a2134c540be507d81ea1dec3df83d503e13df679690a305c2406c822819d01ea20fc13b907c907f0aec942430ba1c2406c796830b1d2e03cc01e852f1f224a747e381c722291ff6931879d246e49cc03d47eb807a03cc8f4452f833e048401e80f3042a0b8497087750eee49ac90b829705360aec98d430b87be075c08792f92225017e0b6807d01020b6c185810100be405c781821505720a5c3ec92630a5e39c43c8c03d25c114be0809017042a0b6c78182b9052e09dc80380470fd640da02fc52f00be3c9401e819d037e04041d0807925c21dd43bb9315242e1e447c5929d1f8604948ab817a8f23048488b405f85b6085402f803d0a6d017e0b08edf253a4ca478a835905b6040404681bf1de2049422d80431e7a058476f93291e2a475c7a282b500be066423792b308f2127c2468f431e7e1b5628d908c80bf017c0ac81630066095c336843509421b1452c445b842a01ac9708775245e489c41a87611082495428183ed08b64c9a297c1010a5e3c94748819d04ee1b5402390788ee3138c05146d585b609dc87f907904220af405087850f121f1c93387e5046a4c4497f452f842a04040f382db00d61b543b8803b0ffa14bc0898791253a3bc4043819d04ee4aaa3fece4d1cc6011494e8e5c8a5f0404297929d1de20ae40ce928504ee3ed2297c10103ce14ba36ac21502020b6c03587710076442441f811304ee021c36a92d1094e20f40ce8f3f0d023d123c8c2db23061e443fe804504ee3df2884c125011a040472682b9033a4d2c14b483f842a040416d82770daa48ec41f819d250a49343799090907f3d0c78a82b724761bcc7a2452fa3061e4429780450ff914be0f39183037e02340808edf1f420ae414b923b0fb6495c3df852f25351e4615b928500963b7a3b8c21502020b6c29b8e4d0ffa085416d82b7052e1fac7a245378202067415c91e88617020416d816d00fa0c2c80b8f031ffa085415c80f703ae0a5c3ec92a524c61e2429b8e71007a01ec41f923b0a621e4408b90328a6f09dc889900703324a12185c08102da01f412f8f2520860c2c74881d701ee0b6c29b92451f8514de01e92e10eea48bc1ef81d7011a01ac0e3812502ce20d49a690fb022e082c31a859b21f90c2e07b82db04ee444c83c819904220af402380a10f0a1e243e392670fca08d497f83090d2e43fa040d00f010242720b6c07d0a6e05b4851901b21c23a5c18590450ee2442488853138a36472a884c0fb037e02341708215074244249708775244e49ac92a829b06761cc41b99115811a442e0929114a2130434170821500d600ec021910909f602d415a8297107a1f6492b867924c64a6c30e92b308a2442a88ac2e1042a01ac9708775244e20d43b0932d24a91dc607d81bf222a3f1c94e87711f214c0631681f28ee300fc0df808d0ee14456092808d2602010c88493130eea4acc24f9114a6270b840359227106a495428185070cf20c1c885530185c2085403592e10eea489c41a876124aa140c28383ed26250c2e870830b1f2200fc980532b82ce4c768e2876ca6034c0488a53138cf24caa980c2e1094201fc3ba9227260249528e9c51b0ac11dc607f82e100d64b843ba9351106905b629b807d02da4274748806b05b603f43b88f8b23a643ec94bc05908ad474e94e8fc3202e071c046934d106a1dd4959849f21fd0c2e0eb830a8ee3405c1d08121007e1dc4821819b0fe61dd43bb9315242e445e0b781491d830cd41c447719d8243ec0869017024203f404682db00d6075c1ef86af1f86071c3f98775262a20d4880851721fa18d410b877104113b0607e9017011a0b6c0358ec1208606fc3f98775269a20d2760c0fd202e023416d806b269a1abc7e181c723a51abe0eb924488af04340dc84fd016505b622b810d222e) (ReplayFast.packedGroup 6 0xfb422a86790896450a3b3d2831de105fe15a82cb252a420a094c07d00be04a40bf81788623145c81c417f85c208540bf80d70222042c08a8e4d1ce606740df83111cc63a7494e8fe51cba0e0c090928a862306fc17882e1042a04949458383078e0f7474e417f82fe4aa474e82e1062239341f98e73033a20fc1398e7c87e70f740eb836da5c614aa188c3dd024a071c17882e1042a023c1888e7306da4a2c1c183c703ca3afc3b385171d850db61ee83111ce604940e382e1042a023c03581992082066c94182b51cba39f414b80590fb2495c05992372536059c925836d06ce3af427d8ead009e1da42ba83f30e210c460e382f103ae14ac0cc85c303ae492c95c8ebc82ff0c440bf4f2da45e4882188c31105c209e47f48f2ca18719343374fe9833a413a188c2e107c209e418891b903323cb641f827520fd0c460eb83e105c24b8c41f852b236505fe188817f1e593f960f082f11f770f741e3417f862247a403781e105e2024c077850305c205fc0df81cb20c23df4291906520be416434392550fa620cc37186ed20c505fe03781e105e2024c077850300a20b8410a808f00d605fc3ca92a5052e0ad49644f2da3d2024c738806f05e20b8410a808f00d63cb48618fb11f763f943ca8793254a20843df829b052e07c41c182b507a20f24197874b0dd61b947f44fe583ca3f9428b8fe8a18709e40498e7100de0bc4170808f209e3eec0f291310ece145c89a4fbb85c2023c03580ef0a06170c1e8921e9e5b09e473882f105c208540358199208205fc15a81e5052e1f6491b81991ce23eec7d8819b1e5a3d5a7ddc12502ce166c8984e71837e071c7d8431186220f84178813583ae0f1c23b81350739170e1708215011e01ac3ca92a526810c4618881991f7614ae0eb83e105e20b8410a81c7024a149e99f928a8623075c17891131f960b8410a806b038e3ccc0bfc06f011e024c93b80ef056a140c937412980fa0b8410a808f00d6017c09481110216045408c8e711d4a39cc72690751d7a0e140ce85c325160a6c86181f3000a495c3c0929b0a4e028a094c05f025205e67388279204104a603e82e1042a023c035805f062214ac83a85f9236e3a9473983850c0a170c14d812903e61f6c92b9229253605e40bf51b785c220fc13a827920fd46ce13a8fb48bf3026c1708215033206748c18e7320a2014c1c2829b0fb21f1c1b48fb1236609d40ac903d068e011c15d82328a5708547e3852b1d4a479c1b48e5d0f9e398a295c2e1107e14ac10a8605023a11dc2fc4fc7813606640cf8f431d4a1f541b48fc7236e398a7a1d1d70bf246e41f18fc71f2917e613c9318862301f41708215011e01ac7a1831120ea48447528e73070a0da42e1829b1cc607cc3ed92570c4a48a494d817f0b8217e475f91d11d661454761521180fa017c88bd1d7042a18141b4811d0ef23eee13c8fca86233d0c03e821500be0c447528e4d0c0a0da40908e631cba07540d98fc704050c467a1807d042a0c4479b860506d2047423b8ef086233d0c03e805f04f20c4488b8fba8623017c13c8f4300fa0c4488bc1b3220b446c10a860502423e527a1c05f00fa0b8410a808f00d606647a1910520ea445c7528e4d1ce60e14049819b0536397492b8059253602cc1b485031cc601c407781e31d7e142427e8ebca22f445c8f4c2791e65445e83a819905c20854047806b24ee0ad414b92572536445c8ebc2792235445e03780930a0603bc0cc9277056a01440599283222e13ec890c2e104f241fc89991210cc6013c11a5117a22e078c13c91310a1244ba88bc279262d442e18d9276a20b3d0c0cc807d05c20854047806b1f763a9472683850392024c14d925725360da42818e63219f01c49844fbb80fa0b8410a808f00d6017c0378fbb1e6e0e140e4829b24ae4a6c1b485031de20754077839b10a93eee93b831b237209e47c1d31722353d1e0e481c71fa13d0e0cc807d00be0c447a18ea5070a0e6c3618a2a9e8741d41708215011e01ac7a18fbb1e6e3d1c8c1838500a60a6c92b929b0a2a3cfc25380869e870b8410a806b1f763e0c7a14fbb83323eea83ac1c9037e4142820c19924ee02c4739805903363972188c05f0622403e07482029f770c3c93b431186220f8c79992771d393e0e0478f371e8e0e140e4850b24d93c7626d80a280fb4274882805f213a01f47c18f1d1f76403c8208e86a08b18f43345041a08203cc41f907504e642b2820c199033a410408a9044a1730b949294fbb80fa3a1c7c18f1d01e6427480790b92222403c84e807d1d0e3e0c78e80f3007a4b840ce9041217207241c282e301e6019c0468775262a49ac41a829b002a06042e08fbaa19b18d41044fc787c61f3c98c4fbb8a06434c2858517219a433c31a91b09f07017c085809300fa3a1c807909d1f8e410407d910b222242e41788fbb008200fc83a8f8303724a0a7ddc0fb037e019c046807925c20f443ba877b24c648bc98a87bf03e6445c7dd8125108205ec0be85f70706433c8adc1e5078d445e03881e101de140c8829252a22b019c0bc8834a223430c3ba92e1000a001c30250c3870a0b8c98a926b2186005414d510b81f6042c0cc819b25063e0c83a805901620ad494a910585ca434a7e3cfc72159428e0db92829f8f428c049807d1d0e4274807805f1f8e06cc7c18121007e)) (q (ReplayFast.packedGroup 6 0x1f5472680f51ce614ac954420984f208241a4cf3301ea413a104c27901e20f840eb820925f246e2104c1d707c203c4971852b1f9504d607881351cba08241a48e9d018202fc090821525160e0c17883dd248e398c188c3c7079207943a58ebf062248dc1d8c59b02cd0c4606180c101e21f6441c8297056a0cbc37592d48413075c1f086af06da398a09ac0f1018204d413c809305e2085410481e1209e040c8978843082e0ad414b883d0fb648a418d83c7070605bc7d286871f35082605d80c101e2413c081912f04ea41fc7e58051042a04947ca804b04121f6496682968413085403592670ed249541f68679233e1e9a09ac1b9033214ac1f082f104f204d47e541b983ae0f84028820902ef17a4059412b82560c4403e805f222e1e340bb412b862204f403e812901e2017c0dc85f9025647a4726412b80be01f409480f1062204f40dc83b11d3a03c409e81b920820ad40cc805901664a0c0cc8f830256056c8908431010d0ec602c82791ce6040c22b8ebc837306647a181b91d390c4603e805f025203c4188910500fa085402f812901e20c4413c8ea5239a3972188c3110f660c4474e81991f8e3e0c8dc910b1d863cda188c31104f20d2672e819b1ce50c460cc81b982fe09e40bbcea506d2398a094c07d00be04a40bb81b921ce0f7417883a1202e0be41888f8b253a3f0c0e3812506923c9401e92e10eea4c541d8817b070641f41e381d720850ec61ee8199033a410c08a901a86933e2c94e8fc3024a071c1ee82f1021609cc02c90790422010495887750eee1dec1b3922f262a1dcc3df8167046605ec0be8383078e07940eb90fd208617dc0f94233833202c415a834d04650c4680b803f25c21dd498a83111e4a067c1fc8fc306ce0ec2188c03f25c21ddc90b8775262a405c090827320f20c440a4834907623f0c1fcc6af1fca410c1c1816e876300fc9708775262a04841d081c7071205ea188c10b07ba06640cd901b208506e609490e7025201f40bb805f21e20b9c139907921fe08449588775244e4bfc33f910082ef04a402f8e9102cb09e4873412980fa017c094816502ee408417882e107ba09cc80392b103721dd40de934283730bc4170808f00d64ac43ba883526860c440f2903482ef06e40e581bf05c20854047806b08aa0ec47869061007a4b843ba922724d6495414d867902ee1d841f690650d0e113c82c43b188aa0ec40dc81bd05e20b841f083f888ab0ec40dc845b08aa042c04981cb037e033c17882e11ce241840388f3f1efa148c832905f20b21a1c243876324a9116e0df81bd05e20b84958877526860f8482743b1837206f417882e107ba4d0c3ba92b10ae24aca0dcc1b908b60ec22e1c50910690ec61d883a105f23ccc82783d508dd116e0dc83b105e20b841f081d707f34d0c3ba9346876308541708f3d05360e0c17883dd1fca0ec4139821505c23cf414b845b011e01ac2e187750ef620d49a187bf03ca40f41fc8fb50bfa423a22dc2e1011e010415d8ef11e1a049422d45c3a5624b8401e8f1487630f7417881d7078d06e61d882e10b861dd410a926b052e0ad414d83830ef61efc3c8904f03723f447ca41b985e2042c02c80b1033207c41e881b9078d3cfe03881e101dd1e462e18775244e0b8492a821524d60a5c15a829b07060bc41ee83c703721e4479f8fd120c53cfe33f8fd120c906e60dc92088bfb07cc09285fc8f233e8c33f8fa48b874ac497092b3007615c4085907f25060b2c964457184e6128484843b185e20b841f081d722e64ac41d88455a14641fa1d8d2b103ae0f84085809305e2170c959850301de01d41399089091a42420b2c12900fa017c0b2902908aa15c43c883b10ee91e463c88f028ecf18d410545718252059402f807d08aa3c0c17082151e7a0a5c15d900704e6408222ad02908aa070c7fe83b10eea4ac49709007007e4a0c0d98f6887630b8410a926b07620a6a22ad02908aa3ff481082e1042a15c43b387750ef649ac3df92c105351d9e9588273200d15c608582e1042a06649419007252a4ac415a8777016e02c43b987c509b6016402e8f69205e40dc0208663093208dc0a2842888ab40a41b4861f1f5d104e94980a287f33c540ce903c870f1d9c799417f83aa4b620b9cef123ce3d5a0b2c12900fa0b8410a808f00d6017c22a81651e7e072483a817f1e6e00f497087750eee489c9358783242e495414d817302ee1f3c05187611f2e190c0a5857108260fe4340914e82ff072483a82e1042a05fc9188f97007e0e1c9704f3f80fa04a417082151e8e3cf414d83851e6e00f49708775244e49548a8867f229d3cf6170808f00d61f6492b926324ce4a6c97092b324aa140c021803d08f2114433c8f3d265e3cfa7a3c05f00fa04a422a8f4722363d1c0b2883f05c2085495883878eea489c935925505361cc41c383729fa30b8410a808f00d6048401f819b25c21dd43bd93150ec21efc0be81f30aee44527a3c2e1042a023c035838522220a6c0cc87d924ae4a0c931926725364ac497092b324aa140c021847908a219e4843932f21113b0e10a8f330f9e1d9e8f38f9488ab0b8410a84551fa20e14888829b03321f6493192b125c23ed401e876688ab3d1c1b4911b024a115441fc273210511561708369042a023c035804125621dd49179227106a1d840b392550a06) (q (ReplayFast.packedGroup 6 0x67c7844eff9dfe3fe2885c5fb0b9544164b385b3132544061d183d69ecb00b406e816a9dff3d940d08efea1ff066c0ce8ed8a1fb18ec38850fb8db2481287bc28f0711088e11182250e3d433638f82250739428e04782d90f29424e28683f508ca4b7c263509182321592847c51107ea1a1c23250878d0e118a841c1251fd141fe048850f106941f617381d124a541e6313860ca0eb042c16480b4a0cb07741ca818ea0c304540eb80eea0bf045482cc1d901dd415e17682c720a3086c155504f80aa021a821c63f0cd1410629e827ea07b40a40778095073940e626f84dd1db540de18083d486db0db422e4709822e042477043778a0e121c1b6846286df0dbc3848376a06b1adc0bf5033807a137c0514f1d81e600f422b86350ac2066478e5031809a4cca817c6b70dc940a604b82f501dd406e3608d5ca02f162c2dc479b892e162c3cd807aa00f047c0928eca8f371e6c0a54fe980d248d27f2c1c702f64a9c0b34fe384260aec9474fdb85b2084c15b82969fb3145433e845e9fa31bc41864fcb83b63f1e099816a888f147c2234fb583ba0e5417a83c69f630e543ee4faf8d763e961d08287072d3e5e08580b49f1706d41f34f838c7a199a7bbc37f0e91058e121835a82bb058c010815c9eaf1b2c3a84f47886619ba7a2c7190cdd3d0e17a83cc9e7f04342b24447880611c221fc43f004a111a79ec3fd08813cde3a087130ce13cce38d86749e2b02440458593081e13a2786c33d07390e361d3838c907f022c047883e9de309441af4ec386521bf275fc24b06c13af619983ab06e50ffe38c86710cde018c1ff84409d5b0a941ce4e9d8c9a1afa748c4350cdd39f6198834c9ce717ec2e64e7186520faa192c6510c9e00e2189c313064939360aa835e907f0c0416047db828a069a0d2c1e703491f56125835a8f9f0a9436047c78c9a19c23d9c2a5072d1e9e8f984e68f47086c15647918122023c2b846af86360f92302c08d011617f60f781a48bf314742ae80ee8ae318fc35e45378ade173a295c2f5072a49f2293c06b1002493c90a925300224bfa22dc0910a2220d222cc05d0165115e08b90cc88ab1e0c3fd444f87ea12341c3444d83b2045c979441783420282202c04301fa126403d43f98ca61afa1f9c04309020e1e22f836da5ce01ea1a4cf0d09c6415a0dcc051016506ce376867d0dc501e61e981c300f105fe15b8213247505e688591b882cb010403d41358cb61e8a095c51d0c4104a6178832e80fb101c202871e80bf017c03e812901e2030409581351d2203ec07f80f3208643ec792929702ca41e413990e682cb3e2c01f80930422059417881d7108643dc87f848d0d0201fc0b9d21b25fd059687883691f86439c0db817e826b017c0b2812b82520304078807d00be04ac07d80ff01e604d47fe90331e0605cc94b8f6882e7024c01f817305e20f840eb8843268640c43ba807f091a40da0b9d02906d23ebc81081d507c6497209ac129025603cc07d80c101e201f402f81351e1a05cc0bc8f3703ae0f8494e836d1de105e61b487cf1de105ce76f812102e63cdc0eb83e105e200fc9a1877500fe12847a24173842a18140cc836902e605fc1c34135825204ac07f80fb01e2017c0bc81b3026a4a5c82f41b382f20164094812b01fe03ec03e805f0366115c82f41b383661f3c0dc834906cf4c6488d434987c618dc10341b9a2960da47f14179825204ac03e805f02f203fc07d80bb017e030407881b91eee417c827803f02420bc410a83dd20c60d240cc928b07063f947d883c701d60d9c3ba879900fe052c23c8499091a161c82b905900ba13ec8494367842a01ac91792270ec2059c92a83ed08b24cea1a4c2f107ba418c1b3807f06921dd47d881e126850d9e0498499091a415c82c914d10850d2610a806b00fe14dc3ba8679245e1d849a1816707da03ac22c844b20b106e605f80c101e20f840eb86af03724b8c17881d702420f8410a8526846b490422041b983ae0f841b68f5682f304a409580ff01f601f410a80bb018201ac0bc90511eee417c1c28121007e0a6c3ec926324ce1da41f6807f24aa11e42268679041241620bcc129025603fc05d80c101e201f402f817903723e54090803f22360854035838505361f6493192670ed201fc92a83ed08f2113433c8209224d06e607880ff02f20f8c0dc81d524b908ce010816a837303c406080ff02f202ec0dc8121007e08cc41f821501760304035914f046a009402e9141093201fc3ba92270ec249541f786790fc2450a11ac1b7018203c405880b3056a13ec11a8663228108ce10a806b070a0a6c3ec926324ce1da403f836924aa0fb423c844d0cf23f6c104c51b08e106e67cb83691ead05e610a914b1f420484302819906d23f8c0bf912e8257017c0958178826b0f84104412b825203c403e805f025604d40dc82331c9a03d47398e9d253a0fcc731423384f208cc1a443118bde057a119c27901e20f840eb827504060664295816901823ccc83f8fe701f2011c15d912f046a46743318fd8837304d40dc8e9d00b204f407883dd253a398c1048e7302063af409282f107ba09cc73e8215017e0304078836704664a2c1c183108467066482080b3056a13ec14b8ead0fb2013c3e382328413075c92141b981e206e413c904f02064a5c89741b9836606e209ac1350412) (ReplayFast.packedGroup 6 0x12d24c9c63f0cc9262620d86a70cc9261e0eb902892f3258c38586b892ef192c33749718ce219bc0318f3c92df027c2754967868205441af49638bf617224acc6c90c821ae24aac42d087200e24a7c021261d25261d583d6928b017405c47eb8132025c3f548d79d0242a424090aa919f426485686b7216922ee45d82c0917b024c04b825105a522ee04980970636090c16748b784860d82436c40f0b2505ce0b9807a897317d431742c190aa12e4160884f0bd6213402380e101ba025443685c102ea1d1439a84110c46409445b828f12ee181c4de48b7812e0254809486d8bbe21c2208c099012e1042160c4b90bd60b0402388e5117617a4049809512aa027c2ef88b7130d12e616084b9008e21b42f685e1130e239445e85ef117522f64aa8093012a027c45bc1751df922c639886410e2121b616084b910da23942f185f1130e22ec0ba8ef7222a26ea456c7390eb1228e19d83b321ed21b643680e101a63b0c2b2486d808e0b0425c88e5134221b44b389be90db25544b780990062007c04b853310da26ec0b689ab088a107c891486d851e43a225cc4b910d9171e29886f48973011c25c85c70bca46b445145c7808e46b42e3446f837e11ba2e3c04701c2037c06e83cf0c4244741d988948973011c07080df01ba025425c861b0b8e1cd41e788a3204a44741d9911b02ea22f2451c8a312f617fc4c448a38bee181c4d145c7808e1d0a25cc0470e860e2e07080dd0132025438a87350c421772160cf65008e12e44ac8971058217842e3838b0bce25ea1c5c093012e02540ba833b20263bf47d682b905764064801838b06d2099c80545c78bce22c21c7c6a30e7d0b0602384b912b225c404c80971292177c2f485c7051e0b04456897911450b0619d828f21ee0e3c1d082c11ebd171e25c8959008e25c44a485e90bbe0cec39488b70b8e44544a78f5111ad22de04c8097114a22b445b856f1df5171e19d8093012a171c4a78f51119d171e39480df0132024c04b802f012a05b4362863b0ca6099402f8945013e1c4477e85c712b6260c4be86a3128f107c3324945928a1c442b7894692930cec3948099012e22c44b189490bc625ec2b781751dee264c77dd0fd0d893bde19d8ff29293011c4588949013e258c04c80930062007c04b80951e423bf41478f8502da262c222841f1e6125e625f90e692e317ac43b495992b225e44b84ef5897e46124bcc5ef109925c62d9886892cf0ca438149598b66259c2d6895892cf0cec2f0896712e20e2a4b3c5e112ce25c60ba897092cf17844b389718b5a25c24b3c3b30742178402384b90b66259c31280e101ba026404b929112f2186c99049678676066431289670bc23bd44c08f51252225da77ac33b01c2037414790f7071e0e840ba911b1de7186c3ae496792ce0a3c87b838f074205d44ad85e3128a0b061f2809f05f20b02467c09f1df912e646784b89ddb092c33848cd9ee23d8c0ce8ed6897312e446648d78132024c018801f012a3bf481084e109be407c81185570881233e2f088d10bde179c44b88d702ea4a444674047808e444442744b98b52233a1d7cf051ff20e1477b428d848e0b3a145c093012e0c8c16841ed86660d32023c85506fe22447b28093012e02541bc81ed06220f8c1ef828d05160de418883e307be0a3406f80990126022404b802f09720ebc0238ef3057a3bb41b48f169de73f041b49096808f09941388046875f024c04b90df057a3c8a023c67903920ebc1d980471e4a3bb478f8f271c8a01a407e8f290dde3bca023c679057a011c7e08e8b21c6438403480f321ca116c77987750d5201ea779c5110dce3ba6410879489730de49388852851b0ad404c8093003e025c017828f09720e14795828d1e2512e614782b50132007c04b802f1df63bd4146c25702da22120f6c3791eca0374069802d003e05640f683e307be0814426828d09723d6c25dc5e71e9d12e6016801f02b2024c0ba838509723b6415c8f8e851b0f7c1f1802d003e05640498097012a0a2c0ba8f6f09723b4c15e828c897312ec7a7428d9e9a3e247bd836904d23dfa145cef91f56404480a8369057a40241348ffe83db21341bf889106f200b400f81591e0a0a34145828f1eca026404b81ed0d863e120f6c02d003e056478280990126022404a8f5b1e9e179c2f68f611e063ba4779900700d2070443b886310a607b40a184b90977178443844b9897212ec9114f6185720aec0d08ff504e63fba7adc093012a3b2c15c82bb1ec209cc7ad4ef78126025477b8ff89f0b3d442f085df22093dbe04980971e3e067c7c24f2b85760adc7954f5f914605d44a34efb8126025415d82b71df53c4e78982b920f53d4e1478f05812e3d7c782819d033e3dba782cf5f0126025c769819b1e093d4688b88b69e9b3d447a683df1ea53d3e4268853028a21a27a6cf4d1d9206747a74f519ea20e147a64fc3851e12fc8788fc306d242727d4c63f051e12fc35e4311812600b400f8095062206ea77ac093012e025477a8fff0572400277bcef706d23d347d481a11dd13bde04980951fe23d740d08ef69fe70a3c1c74f5f8126025c04a8ef91fe606847af512187460ecc49e511b87662622227c50d089d444604b80932221445e0ba8980a22b026404b86c2a2230c6c16850ff84860b4a7fcc093012a3bfe77f90ff1ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x22c27c2c5b31429257e34c895e9e5703fc7c2480987e22022789cf2b1e253f460828fd0a0fb01ac83e517381f607ca83cc50920f10dde07f8376836714540d950db8e360e6284ec1212139421e03590daa013122c80449798d9625e2793c1cb1e4d418628a90868ee303e43b84fe585e2418220bc1251fc90b8e0228416852b0b8c14a51718206465a8a8c10123254536036918ca29700f48c34ffb8a0a3fea8a1c1df10c1436602290d89f071a5c7c1445783b2115a75fc3791d7d450619e83968bb3077c2ec47b585e61ed289fc2ad05da1c0289cc2790e0144ce3438386a263190435e512f8452103c31d8672a2531c5c1cb5127883e13a2891c69d0e7d446e396874ea22f1cdc8ff51118e2a1d02887c3bd0eb1441e969800300260db2882c71b0d2543f619e839888c30fbc23047af821a02da3b1c2b70f5d0e1e1c387629ee70e8c0f78f72a1db44cc89e86b721d943ae20f9042a1d3107c4b750e58232045431c50e38c961a32870ca5d0d3a295a7ffcfff23b1432e1ce82c723bd2c065f58cf7028a2c027ffc48b1ffd358e6d1841f1ac5176609c85d88373041c0dc420d80a60832812cac7159a107c56450238cae00e27fdc3f109ba13027f9c39d079d3f761109106884b013c248866308493f5e09992749edf196426586be9e830a9416649738de6469a4afc7250e7d255e4b9895f0b5a255a4b9c5b30b5225ca78ec3330e210a663438f6e803b007414c848b00e201bc2448e669e3706b40594e598f964bfa430c5db032120ee0e081011fd11fce2c2871e85333fec00e4177a27644c435b90ea81cf073c032c5a102cd007643080751fe605dc43080751076408c7eb81771cb2218400e807508f2039c06a82991e3500767ee80fd08f2039c07180d500ea01cc0328fff1e82007425090cb22ce0b6c3f987750eee1e0c1b4914707be3c74812916e803b00ac00e90c189da466c816c5e108813d062508f40a04b073c83f4fdd80ea01c48124fd790c201d48044fb986020f6a41dc07508f2039c06a883b1e373ffc31b85609ddf09cc338483b87c6038c06a85f124910a667ff84fb201105de430807502ee128482e4177907605dc0e0807100ea07147ee88611cb218c4038807501f600fc23c80e701aa158426d8fdf09323f5c97084fb0eee3bbc3c190d882ef218472c80fb007e11e407380e301aa01d401381770ac2136c78d8fb90be2178c27c81911e020a6424c902d0f0a43647a0502d81f600fc92c429981ca038c03a80711e763f5c81690d905320da489f4fb981ce035423c84fd0ac13c6e07380d508f2158443080751cb201cc7dc8f1b09f6430424c90ca9f7301c403a80731f72047c07380d50ac2136c07d803f034243643fe878482ef218472c80fb007e05dc92c87bc82ef189443080fb03e6038c0cc802700ea39640bb8f010bbe06420bbc19901aa00740bb50d98342436286dc08f042a1d9286cc0f5014543261398ff4a13b01140cf814a9ccb1e743d848619cca179c2f4886508f201d4037802b003a218422084191d55020602280f50101425e3ba92e0a107182441487aaa0f70a3c8ab4f998d9e0eac902460d8f5620a43064e5988f200ac00e8e650bd217ac2f38441004e00740ad807500de396472d84971f313966245847d1cb1399623c8e64a04b12847ef50238942443a810c0fd05b620d47f48775000a4b8280fc489092a3aaa804c4970942457a41dc07500de20ec80f90091d69407e244848b1d89406610a91c0a0270b847f1501185c24952804c0751ffd400e75c847d1d6140061e38ea29fff1274250916a9ff716744354ff58c9619c234ac08d23791a4634a87130d213fce250848b22553fae0098464810306840404f019e023fec0cf8f0a9e0306840cd8f009f7b133435f4fad84223dfa734c7391f5939561fa84c09ca7071c8414e3f9c7a395471d819d1ca538f671e8e3f033e39a271ec1a1033638f2040c0a30102052a1c3c019000e0e1a75bc7c50eed115622a80a28e8b4ac43ba825d106910c621885251cca01d403784b287e70fbc1f9443188621d143a04e6590e621742d5886a8e8b039c0718ff2886321ac0388eb71fd61d14732807100ea3f7424580e301aa082c7d980fb10ba21cc2d2886500e201d47ee80731f7a1cf407380d500de4acc2588fed0efa10c434088190aca1bac358474586fe1d1275bc74506fe21ac2ce807501c601cc86480e506d245144d583cc9ccb01d4038806f1cca167475b47459fea1d127e6c59d1f7925d639586cf0e9d1d16038807500e644a47e690b10b3a1d1439b89750d0244e27fac0e701c61d147f9c7350c413fc67f890d9219219f486d4ff19fe245bc33f91709fe31a04343917c9fdf0eac8fb4fc185f209fa7d6c07500e61a527d5c5f104093e3e03a80731f13192c3494f858ef61ffc243845d001201ea7bfc2db23811d8e3b192fe9ef70fbc23e845c96672c8c2d68b329ee308447b7c2e925fd3d860af85ef02b13d7e99888109eb7014408380869ea300940158031006e462c2c948098a0a13742608423253e20227a6c6530d193cf627a8f3187fa1342794c121033e05f22ecc5d924053c9e2e281809e4301a40e787949e3f102c38f4f178bb63582774cee90dc53bee50689d9028a29d277bc09f035126ae39a874093471ce43ab49a18d460f2a3f0c4b10fc2) (ReplayFast.packedGroup 6 0x369c56d47a78056262499e84191b3e12dc5638b6d0f4e3252563c75d07422b169a383d4883300ac4c485e5134610645628ac716122b3c5a48b41083e2bde1189044958f12dc2f289a315ee4d645828ac695ef2cfc56cc6410e620ccc78e858906992b162f284b715b24d6456f44198056262490f84b716c6268c99b8383096e106456293592492311a562d249180510665628af71fc6027c27484e7081e106429284ab17d52bde5fe895f17f52b165af895f16c126262f28ac513122c7c56d84b716324d6c58b93370d2209647618b9b15ed262699e802b158a26245ca8d37013e304425b8b271b2d262699e8ac500562622583c05b0171262625b9337131233dc5a284b726b634f46ac82311a6a027c5834d35a66e34d46b38d3a9ab34cdc6cd8d671b2934f699b8b991ace2e4a67bcb5b17ea1e9e04f87a6931326245a287231a7a356404f84e909ce149467b823115c60b1267bc40f0e7e12542558cf69ab3369c6994d3da6b62e4c3488d3d1d862db269ec25917370ccc8f14b459a7a2e6c6ce809f164f08c4583c4e726aa0b12571c2f90e0126265ad8bf5182e303404f863f24261b6460784e909ce2624207852517ca1c04348826f095d2b162f2802b164e2b145718b09159e2c1c99e8b40960f08c420f929316a219a431e878f16912b8e99e802b0bca2c9c56284b715c62c1c6ac4b0d86664c12583d337096e2c1c5c58b47168a4d6c99d8b3f1e3e134a583d337096e2c2c586933b26b6134c5838f1f881649626acc4b7158e40948f94ae38bca35645714b05960a369e11892329ab335645c58da69ab32c145dac23126a2162c8214ae38bca2b1c9ac8acc958b4cdc25b8ae7158a2b8c5da929d09a61464968935b15c12ed625b8ae315b22b7c5c5c41f0ae213a415d90ea964f4cf40158b2726ba051499b84b717162ed404f912709d2139c20784190a4a12ac6904bb5a6a635625d0c4091e3d2e2e5c58bb5083e16342b68ba0a6bb12dc99e8b62a5a33fd434882670e0139f61148ff4964f2c9c96881450baa39f41ce4d67a4b21bec2058d66964f2c9c99ed29d26794d6e32086d90d714d6620f91f3a3e613929abc26d0df92c9e9689337070612dc2ea839b073a0e8438b871b26ae2c9c7f1cfe30ae14d5e62490fb0d1a3102916c5570df52c9e602868d164d3f8e20f921305ca13a4875809f013a084c9168fe2a6ab0be4625535397164d461188333069d4b46015933b09a600dc621d2d105592ffe04f82c296c72d8c6218bff083e4d3e04f84e8a69b016c0594b0f8b5a2c3a9a5c33323194d268fa8c0aa68f0be437e534385f20b32015c5e30bca00ac18f82cd05a21c0c1229341821a02ca99ac5ff23f52c9e5fd8bfd0db2484a015c5e3164e0c7c1508dc109a600ac01a840b266a25c299ec4d32677146437d53358132255433786770816094c01c518d84520d2a7bcc2851ed706e416a4e07a53a134a6e5cf6b1ef206747734dc18a321bfa6d3c5a91645367e1de875b0baa35ce38b91da964f2cdc5934d678a32134a652c09b05a9312e2928702966f0c8c37e4b27850e179425b8b272492268c59b8c4b0ae232946d2895f1b3d32962b88dc1243e2d42625c9a3166e312c8c68d969897312c8988d94989744c490f8b3e966f4cd459b857112be312a59bcc4322623102387c70f0b192c9e14385e3266e12dc5938ca5166e15c46d38d730bbe3634610c5ff1fdd2cde6cb8d6f2262365435e863b24b2366c2d685df1b112c9e61082870bca12dc6b385df0f1e372c2b8921f166e16945934dcba67644c46e585a51c0d4cee70285a51b91359e61082870bc6179425b933b0ae237045a88d671bb2051420f856d0b1937062ef8dc0a67712dc2ef82871b824b8e9718e0aa31b388c2d48dca98430a1c25b918d0bbe4cec61c85a518414cee2b88c350b4a307299bc4030a3e134a6e0c5b30b5237042b88dbca66b311c2b88c52a667091c1665129a2521d6a998c3330ae61c42997c3ab1b0d4cb62fd83ab23f53306660918519694ca62d48b20a64f0e5c0ee8190a64307bc54d531b8c0e172298cc72d0c0e1d4a98bca9b0b6e2952988c0eb079927760f789dca61f00cc90145518aa203ba984c5ad1add4bd62d48dbca5c716946e752df863e0b5296cc72f07561d4296ac7290e7d154e2a986faa5a70c4c37f529d88164a72968c2ed0df948861129220a59b1a741e552cb886625da964c1db02660642963c40f12ed4ae62f492ab8b664aa62d48c1aa54f1ce434652a5a3d2385294ec3fd0cdd4a561de875ca52716a4593528d8b663042945c5ad1ae54a1638586bca4fb18f478e527588664762939c64b24b149be3038dc0835307bc0d4526d8c7a1a5c332525d8ade163292dc31b2399496639b868ca4ab09dc13c82d499a7336c3678cd2a49b05144f1524b8ade258a924c7350ead36fe3038dbea48716a46e0523b820a4b1a652cca90ae23292190c32105a948d618d82d4a463154c3815221843619c290fc14503d9486e3679204a423074c0775209828a0d328f4c5a51bb1479e0a28350a3b3091c33b51d78b6216cc58151d1848e19c28e6c24705a946f60f781a2a37315b478e51b78e6a1d6a670c1ef19c146ce2d885b30b4a34228d3c5b10b4a293a8cbc5ad14dd464e18f8702a31b30342b88c108e1f1c3c1a651878b6216cc5f8517d8ada)) (q (ReplayFast.packedGroup 6 0x2a021ffcd191a3e340430391948483136c2f782ff0e0e0cf49d0818327320ffc5f78241128316ac537424189b633ec67f8941097e4d6c67c873704812fbe2f784db05fe1c1c19e93a102e20ffc9ce8c9487ff17bc53885b114a109560a9825506bd09060d883ff06be1c7c32782408e0f1c1c61f8c39185212fc3c78d3c8e0f30243838c11097e1e3c60747078b621c1c5f74c09981216c45f34ca186f61d22383c4bf0e0e16c45f94c95a21616c469442ff868e25847bb896113560bfa2e6c4bf0b9a17d492442ff8bca0bfa4cdc6cb25b10bfe4b085ef0be20bfc39b8f8f12ee3fd43a18063133610b49bd911b26f1266e031864b08820fec134869285ff17c465482ff0bde266c0b88c95194237e46c38dbb0c821cc48dc4ca1a52235249ce8d78992b325465083331a5e32e48be8cae9a5f0eac96c927f0db236ca65dc7170e8532866bf8ca1265e43ea64ac707221617ec25f8fef192932a617f85ef133605c46548dfd2522376a654cca9221632ec6108db4995336049af8ca898ab0e747a1839897e30c0437b42ff85fe26ac4b044e9857613a22e4c22925090bfe2e4899a85f70bfc17d879293372fc49108671066246322e4c18502e217bc2f885c913362c24547856f2322172c612c6071a7d2c266aa939d1bd9267e1768396933735ec69891910ae635b22e4cd8d1bce385c2b785c892c317942bc48f98a42134a2bcc57911f230c42f78c090b52306247cc5ef0af223e460a85f1180630f42b78c53184a465247cc5f10af223e42f789610b662fd425f8f1e92c317bc946495d82e2315247ecbf5240a305a47cc5ef11974aa460548c991f223f49c1870b82e20d0e9108b0906860d144aa45998a921bea2bcc5ef0be215e42cc86739b0a37ac2d28db88b3319cc2b792a50b3216946a384bf232a189c272858b03d9166633992a50ade06641c18d53133e266c5d8919524660ccc117822b069a37142cc93a28ce717bc6c88da51a7612fc7f145798af219cc2d985ef14e119ce2f786499af616a46d745798be24e942bc85b3248619cc2d48729173a16a42b79191011a06641c1841706661c441a5834d06ea1924117806b274519ce2d48d3e8b9349bc2e545798bde06644ae89611a5e4a2c25f83830b92232c46483330e5248cc1a6804b0ce61c2c2bb85790d7a052c10992bc8ce748cc02583331e3a19249d145c9897e0ccc1a582290b92103c339871317e205c42e685f50ead34be4b0895d0bde4a2c25f870714f925864ae85ef0b5a34ba4aec5ef08f2066432f838312c225745c78d8d1a6212fc1998729069a0d2c117822b27461c2c2bb85790d7a1d8415d87ef084e13a29d1d1950e2246440e5864702424e8a9d2c5ef159d4a1620786768b9312fc27284e90c4e0aec94285c8a74705ec914876c98ab442c29b8c05097e31529d0cbf123be4d440118037088219ca9cfd10b0a6e35ac25f8e36a73b15bc8c8539b804600dc220510b8ade442a9cbc24d0ced46ce328864f26f1461e199872906e12fc638d865126a12f965f28bf1187a16c460a4be5a366461c2db8be4a3672fa42da8c0a90bb2a8c52e85b114f5007600e885ca23700cc2c2911a99eb4dc41cb4acf959e46cc9be8a7a959f33d4567939699eb35b46c885af19e94e6604a802f26a14e5e68e85a71b894cf6391933ca4434d44910839ca72b0ef48f8539384960d7a9c8c6410d921aea612c5f718494e3e50085ab140d30ce9c78c330bee309a9c7c5ff0bf6306298dc4bf26354e362348690a71705c48ef5389a70a282a9c3c3e704e60fa29c2c5ad140d4e0e6148bf9232230e28bbc5fb0db212fc8bb538187320e6c04b9370a6ff025404b839aa6fb16b42db8a4ea6f7034c06e820b06214de69b8803903064d428a9ca530b5e2a02829d05322a618b482a50538c52189c829537186860d1401c4d739ae64dc29bbc3bd07cd298e54384bf14c54dd6076861aa6e7052c90c81f2a6e30ef43ad536f87fa134a902c4bf0e0d446e1a186510e3d3ebe25f89789b17190436c8faf240934de2ff911a961319bc584867692c734dc1a547078bf639cc4b181710e161c1c35e8753050e362a98dc57326354db6299809f09cd4dae3258672a6d308c4335536787fa135a593c72b0d9e2c9a9b2c1ab03214d8e2fd87529c0f146470352f1887619ba5b1c31704f500ae01592f10bda2d8a9b0ccbf0756380a9afc5fb1fdd4d7632b871ea6b3042c37f53558c0e17ec6e25353987e16b46135351873a0e6417a82aca68f1c5c1cc533d8e4a1c9c6eb533b89361254244915ca60b1c6c1cb52f18bc200aa2fec09f0bf94a4e328823d0ce108fe328823f0ce147e63688690a24f0eac1ea4c0f982e4d6c60750458e2e1a4a821cae307a940961e683969fc746146bb4d8b87420e6a6b8cd8b0b5a35c279ac5731aed3c7e8c28c069b3f15bc6cbc56d1b71359e41088009ab305c4143839c9a7b4d6c61b4d3786620e5a69ac5a91b8d33de0cf84e8988f107c2c64b95855a0e5a5b6c09f1e6900ae0158b4916c74cec26a4b4989de1bea5a2c7170e361a325a0c81910012c9e2ff874e8057178c0154b1f874247e258cc32907c92c562d68c0696131c6c8ef4b059dde1d0a567c5a90b6a3402564c32925f52b1e19580ee931308c48f347a786564bc220cc54f0df500ae01585e5267a10643d38ac9162a) (q (ReplayFast.packedGroup 6 0x162c211527f821a146427880b3004a1342937c6530f9d46e628a82112371492625b86bea48705d4948443190e610c42d6886a8863223443984310e6a224c2ff886aa4430cec1d18370a40b0be41f251f180ea01cc34851e98f9e0a9498251c9886a25da7e8c2df1fa10b8e07a82e28e8b01ac3a251b98d0e472414c4f2b838237b21b6c493008601ea002cf2b090e47144208017000a0db2729c08d1ca546ce03091e102b5469e1238ff4a2fb014c043511b96ca22b2885c66f25262552883c20121bf0f041df80ee9ddb192c77643218bf647da055c0ab0641433638a8717027541de18b8700a047041c05a50218c9e10bc3374fe3887a4e5a7e0c8770b6e217a7c8d2250eed3e3e28c8560992317bc2f58ace991b32346724c8f991e16a42da8c909e871ed48fc4f35812a025c1ce4f1fa61e0aaa789cf1321be3c8c15e90769bfb02646fe4ef383ca0e6275ec2ed0d813ae682b86c09ce30bb4155477180921dc2733c21b0561385e19e835c9bfb0ff401c4dc187fa37042684ded823e059a6f3c6b7052d102620484d09bb74d546dc85ff1bd5371629184709b771cbc75e4c8d874632326cbcbb11b2e36126acc3ab1ab136d601f807a9b5b0fec5c04d91a6fa454a6c6c6710e360d6a6c3c6710e36193c328835f1b03053401c4b81867e0d0401c485d970221726bfcbb3175a17dc5d24d7b8a3a15826bcce670b423ae26b6c06b204135661d98c669aab259c1af833f0071352e0aa8360995f32bc5234d3d874628c24c2c985151e181c540470ba34e1c2a69dca990bee2a32698c06d220d34be39d871e9a530e9c1c44cc9997e17ec6644d1f825e04c438f4d018c9a474267fc2a519f719343604cf987723e42657ca370b5228e2654ca710b5229fa64ac5230965169e2d38a7a94df16d45374b8d93da16a44f74b81970216d42d48b8297032e342d78b80991f323c2d78c9e8b4f29742d38a8a989b1a643518c4c98a717ac0d84c3981b2035c1e64c2587f611ca607c5570965300e1bc8e70958f268c4568ac7078617e2563c9a3115a184438083c3158d2f162e6835a976b181c3a74bb18ade3cd25d3c3c30eb1195632a9022830b06141cc4ba3938a29ca4aec607173906c62f781b08b9b08ec12480388483369c5e241b192ba06c42e6824125ea36225ccc5b326112e3e1b883d504b23f02120c95d048206c46cd81b104824b8a5b2c9a30dfa3df437d4b098d4629e24aec95d16122e3c5b28b990b52369c5ce4b9992ba2c245c792a916cb090470a8dc5187a15b431f8c1096132c242d98b0912ba09042f28b650b4a37645da8ba296cb2d946188c53181e17c46014b8b86562d762ad8700961325741208b09162a48cc11885ad17192c265cc8da7182925762f285cd048225742f889c51c2a37ac5d88c0f1aa527162d48a8092bb17942e6833d1b1a35b46bd85730be2257469845cd848217342d988fd8b4a2a2a2e6c241232e29ea120c5cd048206c454d45cd8b9a090454f45cd8bca09042e693950be223f458489c516ba2e7469f84bf171617bc6b64b5d8c7e1cb42b98607232a3c745fc49c58c7e30a46d7872d066617bc4e2871091fb23f42e649c58ada35ea4aec4bf16b91736120895d0b9a179431f89c5161230945d388c91739309612085e512ba18fc2e689c51612369c61488c918352c265848bb296bb173c6ac85709613369c61f49c5999632dc6588bd90e5a4cc24aec5cd0bca09042f885ef147a2a3c19e89c512ba2c249ce8c251fdd25766b68d931193181c7f745cd8bca18fc12088c902e247c41c985f10bde25744a08b5d1b4e30a42e68bf896bb32545ae4b8f971e302a4aecd7b12ba34c2464c5ef0e6a179431f824111920cc419e8c39171e0d2c1188c95974e2e742b78c10971f369c5c74c399852306c605856f259d09067bb824098230ccc9674c09897e15c25f7c34526a109062f889ab048230245f74c0f897e2e2a604d35f14da2af477a8a8c97df09044d585e5153226147f74241848217bc51b49c586fa4e2c1ad499d874240da4c8cf5b04fd26162fd85ff14fd25b6866935092c318fc35d45518a42186a2a1c5430aa1257625f85711ab217324a9cda713d525061be91ac91934d441ce8033006e161411147d58a621392385c941149906c62f281b08e0f1c1c52942418b4a28e20d8c1b112c226ac12041b1867a48840d893928af3424408c80ed065d0d0e0768ef285ff03ac2b2424185fe1cf42bc82410bde255c1a142ff84820bfc38587d5187226441a147d58e161f542f791e91b491f5617f87d514211c2e3858241119215e44c2834291930bfc3ea8a088e1717c43858241119215e44ce8342919317bc12082ff0faa302c2b788c891fb0cf41bd835b06ba06c48ef470b8be209042f788fd12a6271c4e28dad0e164e7a4a9c2ff0bde254c3ea8c1692a70bfc2b787d5180a30cc8ca48fd848217bc47e857912a625b41a1495391fa15e42fd82410ade0d0c8ca895291fb0bfc2f787d511fa257438b874092bb257491047d5867a1f521a1c33d273209548d983430cde2fbc33847d586fa1f525f7c183253116c628c84d487ff485c3fd42418bde2b3c2f8824105fe17bc1ff8bf91a6235546a5833d0ade4e8469f81710c0e172a1ffc5ef0482298412085b1149509062f7824114e60ffc3838d0c87ff15bc1ff87078b4e) (ReplayFast.packedGroup 6 0x2540dd930b2749252e1bf8271008e007c069808708f21bac06e802d040605644a58f4f0e821c542c984a92271252e00f802d02b2213404980951e0a3c1c7ae868120221ac441587d2808f26ac02348e39d9e198c76d438b8bbe0e2a023c0e101ba011c7868ea2808f00b406e874102d6037c017873704ca104404a80970e2e3fcc1cf87150132024c2ee874904f209dc023837d059e238c2f4894d1ece252c4a884bf12fa1a5c4c14951934a1a5c4dc494d81be00bc1328099012e25fc48d894d13623f0c46d48e381321c5404a85dd0822025c06f80dd0e2e3fcc1cf8737012600b44a893a50bda4e9c0dd8f4f11c6246c4c789351ee622d2471c8e3135e1a5c4e148e3931626a44858da711c5262e049809503761a5c3678dcb11652546879898b1297252c34b8950931702644c589c3133226e48bb898293171a5c4d7898b134a3ebc4be50f39366263c4d889b712fe3ebc4a650018db243ca735c097012a39fc1c28e6a852b4004a0d8294a83b0ecc3a94e8981be00bc13280991d0e025c744541b81be00bc1328099012e50747438e89a8363a2433e86c3136150763408882a5cb026404b86c49cc73d9406f802f04ca025c73192e528361a044db83b31235506e73f86b71d114b9674686b71d51398e06f802f04ca02647528e6306d23a1a809c19d03e540063c788909e1b177c3104e9987563a62357d37f0d5e0b0275dc097012a0e6c0234eb3812e02547864e8ba29a4b947934e7791c626e414789229c8b391473b82bd1d153a1639c8f4c852b506c14a87eb1d0a26ea751c0e101ba188a74ac3851d453a1604b8e8f01323acc35b8eba852b1cdc3a18737012e3a3c049911706fa0a5413682691d2a0b3c73d82b7109d0a5633c80951cde025c74780df01ba007c0178e850d260854808871b0f96495c8098e7b04ae0ad41ce82952001404e04b8e8f042a025473780931c96037c06e82bb20260a541c19000a837220c06f802f04ca506675d867f1d09505ea0880971d1e02647598ebb0d6e26ec93989b0a82b15cc608535d8e724d72a09c2c905e20e740ee80eea823025c04c816ca81f0a947a0940d85a6042c059540b84860b32a04c339027e0d32a03c2c924ed5016551853314d5500e14582c0a8031a6455953ff989a310434e8c44a7fb176c8d8470d8e1a0d2a9fdc7f910354fe66b38462a7ef271454e52e7a5ce4af29fac31f25f54fce973807ea7e31fe43f753ef89f6116222ac0f9257a137c22a53ed839a37b2332c63d0cc90db607f836ca7d71a7455553e9942a08c455653e78b662a726d1cd9b1b521a5c6d153e58d2e2ab25c7c3330e5e0eac9198229171d4f8e34e86a31b294f866cc86991b414a2e026928a9a77261469d8aa4a7bf0554539841f0be229929eec379163135ce0ec81d31ae54f6e1668b1f22814d0e1d1915707aa446e1439342938b271454d911b154226ac9eb8aa2a7b3347c01c53d58ca64f529ebc6a325a94f5639c868ea7a70ef41f2515384621c1288dc87310ee446a4e2c64b13562a8c4e2915313562a8a4e2c9c50cde10d453953d1870209f2779c1df1de5429617282e105b2429295bd2b725614f3e3518b3ea6e7047c0e09372a79b177c2f58190a047014481153cb87660cec1c453c98ae646529e3c2a507360e5c38d813722861b127fbc6530d813bf69e38ff71df94f1e0d08efca233446434090a6a78b486c56153c38d024e72631ccd90766318a899c515226545a62ce8f2aa1a703cc03d50d18386040c3cb50c58a3611d27bad0df0eb53db620d86649ecf3d9c86891670d0e45e27b3cf67218a19f48694f678d0219fc8b44f5d9eba3b72783cf071da13d767ba819d1ecd3c1e7ae819d1ed93bf6783819b1df93fde0cf8ff6a78300f405053bf824a059a7d3c5210bb63cc27cfc5211e613d667ac8fa70b423e7a9dec5c103214eee250848b1fbd4ee611187dca56f4adc18246d589461b529dbc3f50a1a117a9dac03d00f54ece06b80eb0ac54dbe28c936ea763027c4fd4443804200d422153af9db23b249d6c3691da14eae3fb878aa753282c50385ff142d4c060819300a74f014c0af53a5821e082a9d1d2450ef2035c0108086a743147c201844aa73f19fc7b887d310561ab29cec52708be4e66009801923814e5651c81ef13a54e2e5248aa503de278a3e0c4830f81359e6b386e28dd3145c374508780d201ac1ba4e59a10e396213dcf5b04f54c761ba935f00d24c722bad2370ed215d46f647058e7e1c14333530780c64c1c12b53838a0a14ea9bdc37d049632ec1ad5379a0ee0f1a9afc37106ea07340b353558a4213425c6cb8d13f54ca60878204a40b3d5c1d09204a41f0c6c7a043b583a20ed49074b13a6522c4a998d11706fe14f413e520f820a1424907530f80c637f279fc4f11e7d44ae2e2900a90171a1c33f912a814f0fd4286806d0122071c3cb929b1016495c3c184c1251e05d405352eb820a4baa962c06725894c2608283090a76205c3f34f91807e04840cd80fb02fa3e4403d442589ba1092982c1cf0b3637b27bdc5131ef54bd6283859d1ef54bce089806f03ca4bca971c4031aba406c329844aa59f025c17980eea57b14341fa845ca553128c29752a5824206fc0be4225855e0aac11286bea53318a40e29172a52304cc8a1479b807e1e6a946c1c702cd4a2e1f7847d250b)))) (q (q (ReplayFast.packedGroup 6 0x25c7c394111f1a0a3415c88dd11a212fc4f548bb8d5e225e44488bb008d21260238849112e22ee351887c912f1abc444484981ba034c10588490126496a424c0dd01a6081404c809710923cd40d8871b0d8d216e39187509093037406982c104151abe06e80d30d5e082c102828b05820a2c79a81b10e364b92357c6af05160b049bf83e10c6e1c0a357c0dd01a64c7a208c0dd01a60a4c99243d981ba034c2f2838b8bbe081214ac0df01ba0f3c14a436787be3aea168c5e1005a007c2f2815a85233acc1604047808e2242070c099012610cc28040a786761c42023c04701c200c48dd409d863e1bf203bc1ef07b1011e16882911d66037c06e802f04ca0a4c1e38047124a244448d837d235a24a41d59118808f0a4414982d1008e01dc053893b013a24d2149ceb31175029e1688291008e01dc1e883671122027606f80dd1d660f1c017826501c2026404b809506fa46b4140912104860a4c3a184110716188c7b3809d2176171405388d086cf037c06e82911d660f441e382d1005e09940238077136a0df41d1828106ce090c46d828f136210443a142d185220b441cfc37d0e8d0d9e049809706cd0b4633c82911d66011c0498097124a1a445a282d1058223944be893b07461fac4dd828f06cf3c8c01e80f30132025c878844f21dd0b4604980970486058c13682ce85230a444484293a04e1a04806429185220c4414980dd01a64be2148c29301ba034c10182908527037c06e8097012a47fc14a87170e6a3fca148c01f005a05644d580df01ba024c04a884d112a3ddc1e6885b07563bfa07bc1ef07b5029e48a828f1301027604e867f0cfa426a04ed0f90d02427a023c047013a029c07b82751fe903de168829301ee3fd413382908527192c06f80dd012e02549bf83bd05250b4632582d123a20b02168c0df01ba0f1c07bcff5115a09cc939893b1d32271a053c09d008e504406f8093012e00bc13280a705a203dc1cf897d0d5e0d9c1398897109223a448682bb118a26dc463490d9cf61a0473a48e99d1e1a0473f489792fa025c48d89351362236c14783a31d191abe168839f12fa011c04e80a712322694a0b439f808e027407b80a7012e0254357898f073e1c5c38d8b048d5f011c06980df05a2027407b941118a63acc053802f04ca0374016801f079a0d9c13981590406220c0498097012a212444b86811d1e39ec3578e5a912f024c04b80951cfe39d472b86af857638f444b4367808e027405380df005e09948d689b51d021a0474d40f7808e027416880a7012e025416080f707390b46023809d014e504406f80dd0126025c04a925b23a20c7c38d8713073a0f1c3ac8919135e24d2053c093012e0254053925b23a209e438d8713073a0d9a053c27504f20be405386710e361c4c16883678e86037c06e83c7005e099449d8925136a0e8c88c42d181be037404b8095073e0e841e691ad07aa24ea053c097012a1abc4c5832905820e841ce8cbb138e26d490d89be813b011ca0880df01ba025c04a809d0742029c1b382d111d20ef47f9871723fe26ec4e390fb136923a61b38eb301be03741e688e901be00bc132890d26964f4249ecf011eb90b46023809d014e0d9c75980df005e099413f822905a248cc48642d193560b42424ce4b0d02390a1b3c093239a25f2168c0a7013a037c06e8097012a0f347f980f792321c5c8ff89b4814f027402380df01ba025c04a864b01ee0a441468951014e0a4e7f987170d19029e4be83bd1276231c8d68269014d0a4606f80dd012e02547c4894d0e723fca07bc0470c96027406f80dd07a24a9c1e640a78126025c72280a71c820adc72340a785720aec73c409d808e504404c80930112025c04a82d106ce26cc42489bb12764dfc7b28925127a0e8c7368e8d1c923a947498e6105220a3c14980f70a1a0fd40e38125014e1e4c91184bf245202740be498f9276037c04b802f012a26d4132898f136f24f41d186811d0526ce023836705a2037c01789b324e6099449a937f122224f43408e6b1d0526ce4d5804706ce504493989190dfa26ba48cc0df005e099448c9418935f26cc4db89b10d960eac75449a5808e50447318919136124f604b80951d1e3a5473749198d023a221b3c91906ce23a64d291ac86cf24f44d78f652822026404b809511d20e9c4dc833b0e5e4dec4de827704d6270c3a18367120a1cdc1c5828f11ea240c80a86412605270e1149270937b024c04b8f1293730a3442748e993720a3447449b9a82241ec4de49af927a4dfc06f802f134a46b43a189290e6e0eac1329119123524f69bf82d1127a24424d4c2770ce124f6168828d12791a4e1388692927b504449b88c7051e24f44d2c2771e6d24f649b8097235a1d0c49e87370766400449a42d18126025c9bf82d10581246606f802f123209944a8c26b1fe9246614688e5052a24eca0889bb12a226d432589190d26249439c833b051e34a44e3498f87362492146c093012e0a3214acebb0d5d011e023829492a324ec4a883a326fe24924a8c093012e446413b8950808f011c448498b877a0c6c160497d81be037416083c692a30b3c78988e4929b1c5c8824919812e02541cf90db20890ebe0498095037622cc1d78918808f011c4a5c37d0e91011e3a48047005a09e41bf894b129a17bc9d3494d803e034c04380dd0126) (ReplayFast.packedGroup 6 0x1b8428585170e963b8477181e50d62001c10a8ed305ea4bcc71d807b0efa1f9493483cc8d631bbc33f82db25fe1f4c41591fb0d610abe377867f05b6213c047808d00223b4c76590f525fe0e5417a82b50fa60abc41986b50dc5213e16d806b23821e54906820f042a208415a8ed30dc63ec43ee86b507224d423f3c67f02e6213a3c8c1bd019e1e4429288e90e123b340df81c50fcd23a628f80750dde19fc16d90291da6085480890f50fa6489c15b88330eea3b3c37186b5266e13b476d8405100338ec3efc2771dad1e460678ee100263b743ef88010f223b62400c1d103921f9e77185db1d951f7e201851f0dde358426c84db0d6a14ec185882110291e460de87911d96071c9228ec88f23176c77181cf1fae3b220b9c003002205ca300c0910a0a4b6a22fc3691d9106ce0b58ec880271f7c7e8867d090a0b7c37881050a0e01b4009845f1002493c40c882110221ab435881b30dce14fc3c887e724a5004e37882df020a19f4242850700da004c30084631002493c40c88211022494c35886e70a7e1f9e1d6860323f5180600986f105be041433e84850a0e01b43f388111072494c29f86e70c021cb41d687528fcf006400486f105be04143ef8309056a19f4242850724c6499c418807b25fe1ac471d8ed104d63b3c15b8ed31fba1ad40d98805101a23a23efc67d090a0b7c37881050a0e1f8c3ef87e7249e201440b8fd908c606cc37392eb0a7e0fb41fa85ff0d6a136c76f88f91dc50dde76a82df020a121c8998ed106ee23c61348ed686ef3b54772867d090e1bc428381051d9e010403d83770efa1dfc40c88170d6223a62d6853e91cb145477348dd837a491246dcfcb1d95234600f86ed0dde3b8476a82f11085233634383ef0a2a1192463c33b21ed231618f940a91833bf446648bb98c60e8c64348b999a20e8c64148b587560ecc63048a98756318a452cb6707560e8c5b448a19a7a292244fcd591919226e1d98c5e913303ec0f844fd89fa29f244bc9ed139205144f2488991123e842708ee09113138c26e8ede910b03fc7af885291070fbc7ec487d9ac6387a434c5070c5a120c29f48638c221d5a42fc4dd10a61adc40788070985214e26e9382909f0ba496d484981fe12747af853e8f034a2429d46bd85ca40ba0c5c18b21f91abe00b845c8ba70e740ee83968ba3077c2e9819289fb493450b44bb821a13f46bd4411826e063a1ecc11322f90d9e63a83a319590c4663c83a319690b4675e86fc82f7015c043415f824a1e043c393150f7e4b040bd40e192e210fa06ec4f30ba23e7a023c5650969007e0238093012a038420880dd0d7a504400f815f062223d4485890505a21a740dd89031132192c78291d1051e2302188c01f0d7a0374023831105a2214c4c1869d1fea25fa188c6bd117a057c1c1941101ba0384357804682bf007c25d8eb3122a1794149889b10be244200fc0e1005a007c2e0815f06ce0c440ac415f82be1af406e80471d66248c34e8eed1235057e2e0815f10920d9e0708093012a06ec35e941101ba10441b383d89093057c1c186bd01c222f402380dd28221abe357869d1dda024c04a81bb116a26c47a988da82bf037420880471092057c48588b902aa17ac4b585b31331057e42486bd0822011c016801f0d521a74427815b02be17ac4298ff527ce2592429c24b0d79213e4278903239223c2427c155114222d4125843526d5212609e86bd005a007c0cc817502b2056c45e85ed034e218c04f884e8d7b037444b46af812602540dd88b91cee3c1206ec6af01ba504444246af8d7a037606e80e10d5e011c049809503760b440aa85eb1092024c2f5809503760554434813d0ade163443e85b327bd1af63578eb310aa1abc45e884f01ba038404986af0be217ac04a81bb02aa0b4402388490d7a218a424c95b0b6625ea35ec28f01c2026404b84bf01260374357809503761af431d867106b2439a357c0e10622037606e84bb8822214a06ec0e109760b4475982930d5e0374424485f81c23acc14980dd90aa0b4406f80dd078e0e8c7fc48498976178445280470b5222a2357c293113e3c1475989110d5e504445e8937051e231a357ceb31222025c426885f0d5e3fdc14789368d5f300c46344bb89761abc42491151d662134427886310fa21c44428fa910a9217e02389330d3224d2426c093012e43fa424c6af097610440708047005a007c04b815912020f6434c8ff712051abe25d841101c200b400f94110d5e05641ec46afa82212ec45e8871109a213c75986af10aa0a3c44246af9d66218c04c8093012e025404f8f251df212fc0ba891c87b323d444c88f3120a12fc1ec44bb8df6011c2f4854f1f8110461a380e1005a007c20885e10d5e06640ac83d90bda011c04b887110c612fc442941109750f6604c8093012a460c1ec8ffd03423c0a357c34701c20c4442644bb90fa3fdc34c8882882303841a3801f005a057c049809503763d3c0f643d98132024c04a91831ed10a3622584aa81c31abc444828d008e1a8c354887d10be037406980e10a9a3eaa1b3c04712161a8c354869d120223c49658902851b212406e80d3263e21240ff88bb051a104425d428d803e00b4208884903fe05641ec94110132025c04a83671ec63e1c7ca828d07c20e6c7c98385122a244c25f891c851b024c76b80991f2a)) (q (ReplayFast.packedGroup 6 0x4bfc91387752561121e174850b084a083c8e04029805e00a40e781c1039a3b8c7668ed90a463f92173c50b0a2a14447708edd1dbe0264421425d8a160bac929423781f601ea032c2e51bcd00160328e3b046e11e400282e71db908de4748ed1046e3b8412e85091919097611b8ee1084a23a476881bd090e3b343b9825d1db207840ee81e51d92401c771862b0b363fa40b382e90f56208c41485bd10b641e2173c0eb01ae249212ec2371dc2109412e8e3b0ee6121c76688e91da201ac0de82e70f261efc4158ec903c63b8c315888903ed24968e588e3804a021a444c3d312511dce4748d591da109764748ed11ab2121c76682371dc2109412e88e91da206f464192db1dc60b9c16d862b25661dec3df83d503ed121e11b8ee1084a09744748ed1037a24cc0e981d71c763b2c76c808d05ce4b6a212c0ff0206318212ec679000a3b7411b8ee104ba38ec4dc8ecd0ee612947728edb0c5a121c0028edd274208dc77088e91da201ac0de80e91dbe22241f885391022203c406929f100e20d421284c305c20b6c76786b51da63b5410d82c705591dce0028edd01d611d212ec77311d2097476847739dca387c0018d62890f024463a400591d23b440028ec903c23b6417382371dc2075476681030ee638ec243850712760e1a3b9c0051d921dcc9d147cb88f61e223b9c2371dc2141c0028ec903b63b2c04681bd11d23b4403581d51d9a040c0f08ed905ce494c92781e31dc611e42cb90611dcd00164748ed1000a168477181e51331001611b8ee10f963b34081850711d23b4403581bd10563b640ee8ecb011a238c0029253249e2544231400591d23b4416d8ed5046e3b843e58ecd0a0e040c002877291c723a449d8ed0905723a49d647cb91d23b440eb8998846f08dc76a80650ee7249471d42379dca019471d89b91d9a23a476881bd05b6040411b8479094e3b743408cad2739159e2ce8ec8846f03ac06b82370ace17a49d9423780ca38ec77287df046e4674471867714a90c3623a8edc846f1bac0328e3b233a3b9447188e91da23b3c10882f904fa019471d89b91d9a040416d8ee501ae3b6c027847f1dba021c012919f0cf24bfc3e587d324ce1dcc41587e3046e1aac18683470e7a0f441c040659dca23a4768806501f63b340ea81d718f1019665a88e91da206f46e58edd0d0212349ce82e71db2019490e92b29b97372c76f8091196a387e4748ed119063b8c25092b30eea498c917907d1db207840ee8ec91d96166c803928c9b9723a47688cb5037a1b4423c87e71dcd358e4748ed100d606f49158d59811a3b2c0ed81dd18f11f9e17487e69a7b088c1594cbb8ca61a3a65accb51dcd320e4748c831da132d64748ed10a2e3232656c8e91da2144c646cee31907078c0f28c7993323b2263ad3a11dbd2d0624f8b4091d3317c4748c63820203f4630cecd137238ea474ced704e238ec7728c610efa1f946318ed911d23b240ea8ecd07a62d9c7734c6383c23b24474c8e91dcd01960de81e103ba0794764900700ca3b8a5b3c2df16cd31867728c5f01fa45925a0c5092589271e3d5880308c523a64e381d711d23b324e3c9b7138e023476581d316823b324e3ce3b1db20bac5a08ecd03a607647658ee30a2e31840208ecf04ce271c07e8ed498c30764771851705d601a40de922b01fa317e5b48ed49683317c77248e9936e0794771851703ba3b2c71d80fb168223a262fcee71c7603ec76c8b691daa1bbc8a887e311e2498c9588ece96d309b476b4b678dde0c324e3c08d037a271c9574b4181d6035c0718e3b01820b9417582df1da63b6476a898703c207740f28ecd1d92401c77182671d9e01049708775245e166c42048e98b36394a3c8c835000e425a185c075003e03bc81482d705ee0bc47698ed11daa023c10a89b325fe03f47bf87d30f2220cc24f830b1dc21adc4748ede8c070ba428185230a36147c3738ee31dc23b7c24f80ff0c02180c29f4b058cfa12349f98462938f01044bd49bf822a433a4dec50507e2130a48acedb07de24524ddc26f12363b524dcc933136f09c476b4933936e015c772810f010e46742528ee112663b724dbcee51da23b9c76d89b9092a1f7c4db49b99dca1bbc49449b79d9e238c9cf49b588f2126423883fb1db526ce33f8ee693630bcc769808f05de3b54773806905ae03b407481050a161bc43cb929b1066489437186e70d6e1d2c3a68edf1dc6188c2e085db1d96401c1c2818090031bc408282d705ee0bd47688ed310023b3c80891d5123126be04782151efd269617782f11da226661b48ed8931f1bc491d40d185b20adc95b80d1251d262e2d081b293074acc71d49818a163b824bfcfbb1dad25ee76b82691d9d25c63ef8ece92d701bc08880ee92cb100c3eb495b837a07040df8ec91f8e3b2a4a8c4851dc924ee3408ee491b7073c0e588db1d9124de2858ee687c70f8c76b493581fe01ea499cee7002624a676a892584f23b5a48ec1050de614fa48dc0131dc9246615b8308922b19f476d88e308fe3f645a086ac87230e443a580db05ea0b1c865832f0d6a1bac3708ee69227023c80c490d9da63ed476548019002242e08282e9090e44ca482c4ed26dd20f615b883c9207007c77249018bb635723c8c0bf0cfe40443e988330d621ad435b8edf0f223572358c3a10dde19fc00f82db0616) (q (ReplayFast.packedGroup 6 0x7c23c851b00ea149400280ef1086150c07887091daa4cdc03d8ecd0dde1ad43ba877d100a1f9435891511db1009e09c8edd11ca3b9c37381831dc6009c0b28ecb0f223b549868ee102723b742408ed10d0e149c2b389331d9220ac0c081c11d9a26e463a479182723b742408ed10d0e060c77186e70a4e159c4998ec91056009c016818103823b344dc844d1c76242c77046e78ace120476881391dba24cc76486e71dce1a1c1b48ed905e20bd476a8ed31002404477087d31006423c4668edf23363b6a373cee702ca3b2c0c18ee30bb63b7c2e0856709023b4409c8edd12663b24343836921263b6435b82f51da5159e09c8edd1266159a240c9331d9204e476e859d09020bbc76a8c6312663b2417b8ed9039a0bcc769808f0dcd120677384810f2238ec09c8edd16d20dda3c8c13913763b723b5c52127f912060c18ee30a4e04e476e89331d92009c01680051dc2113428e8ecd01de07040898e3b0b3a060c77181651d9604e476e89331d9220ac08e8fe91a6202442408edf1db6176c8cd4527804e00b400280f1084a03bc28e8ee088e3268c295418383063b444998ec9039e04e476e85a110562da476a8ed718c609c413484711c763b3c020807b0efe379c96288030cf23faa238c2711dca123471d418383063b342388ed502723b74773868712663b244158ed70ed603ec293476b839e16840c0418388e23b543b589331d9200140c1836912fe3b623b5c9330f223b220c1c1651d96060c3b5479185e226623b5c4711daa04544998ec9000a0da476c8ed707ba080a373c82b023a3fa2293c2791c7511c663189331d92073c09c8edd0b4220ac49d81818a4e4e6423241659dce059476889331d92071c09c8edd10561a1c28a818106d2260476c418182723b740b28ed10d0e24cc764811d004e00b4002818101e2109463180ef1dc23b541b4851d0a323b6476b8ee31dbe0f7499f8e8a830304e476e851502ca3b444998ec9038e0234034882b0f2a48540c08ed512e20a643c88e3a830324cc76481651da23b5c09c8edd0a2a071c415808d00d21e5490a868704e63dc47674165806605940c08c631daa0abe1778264830306044998ec9038e023409c8edd10563b9c76b82711dca38ec33e876a830304e44728edc82cb05c44998139219a2d143468719027504e64998ec900d220ac6e5867902ca0abc7688ee71dca04e4765808d038e20cc3ca87e51042060476c8b691daa1bbc5b3839187561b9a0c0c9331d9201a40b28dcb055e3b4409c8ecb038e20ac04688330f2a208494d92251dca3b9c131868b0cf2047401a8021004e00b400288d107220e0c9b888e90b06060437386e308e21ad46ae874b0c462222419cdcb055e3b441318027005a0014078842501de146c7704391879e1d2c3ab86e70a4620cc07780f10f2d04e609b813911d10abe4928e3b1b9619e44998ec9006a0da41578ed91dae02fc0e781c1038e3b8c7668ecb0a460f7c7da8ed32022489c3ba8cac855f00d401689331d920da476c882b1b9619e40b289251c7626040028ed7055e3b541ee83c710863b8421283cd00d2244c7698fb51d9602348e092db0f2a084423c88211d9e0e448e542af98c605944998ec906d20abc76c498185e20bd476a8ed318c6244a492c9331d9226042ac80051b9605944998ec913723b340e089af124a3b842128ed704f23b54157cee5055e3b9a4d7c67905e2098c17a8ed51da23b4c63189ae93033b641b48559936e3b420b2c1651c7600d477387d7130105960b280c30a0600d4656416582ca24dc7704165806a140c08e80cf12663b243ba922f02ce472c6e580051dca166c7718e3d1daa05942ac861b0c4217844d589c50b4a16b453d41658efa1f943ba92270186140c013802d000a03bc7208ed105ee4b3c7738ed91da62d9c1d181649c83372c33c89331d92009c002836920223b648148ed29c7b24cc7648027005a001471e4dcb806a372c2254e3d9efa046476c92d72759387e0218425110a14ec76f84db1e2d379e415853d1da6023c9624dcb92663b24415811d0a06148c28f851b1dc63b7c77081cf012210947f489331d92148c2cd8ee29ac7128c77292ad1db50b9e1738ee69907320c773416582ca3b546ac8cb596d23b420b2c9331d924eb40b28ecb027204dc01988e9196a03b41324cb582ca3b2c09b813911d232d26acc93308bd05964998ec9039a0e8408e8d59030217042388165275d11c6291851f1dc6171476f4165811e20ac4998ec9039a01a41438d632146208477381650cf21a2480d8ee51dbe1bbc35b86e282cb24cc76481cd00d220ac9299263006a11c423c8ed704e209a471d81651d9d358e2818ee70a224b8c76f4d5992663b240e6808f00d220ac3d8922924c61e4c773850b1dc2140c01a87d7239638ec23c92b2996b00d4225497198c61a1c7d689708fcf1f9c7724cada56611e48e54c8d800a320e1858ee498f33b7c33c93a098eb120c8998e3a98c30e0c79349518cfe3b92499c005248923a6344868b0e3d20ae77388e910552496013802d02264bda474c2df18bd22267718f271dbd20ae768877385d23b9a301c757090f1c4c35f402f8cfe0ba497f87d3102e20cc3014029806600140d9867900520984768402980521094107802f000a0ba4243808f01223b4c76f82ed0436147c767896b1c76) (ReplayFast.packedGroup 6 0xfec76f8edd23563b920b5c9331d923b640e684851c76019c00980f100f248aa06fc4851c76010c06f40799db224cc76480791d9e0da44788ed081bf004c078848525c238ea03cc2f9090a08a413f80131db201e47668709011e3b4c29e8679090a38ec00980f125621dd43be88050fca3b9c77286ef07223f4203cc4851c76023476580911dbe003c00189331d92073400980f1004e00141e98079256206643ba877b031e450c3f4922f0f7e0e0c771884103ee17fc1db4071893a4aca014c5ad0b66327a009c0711dba004c014852311b63b8a014c0711dba121471d801312663b240e68ed901be0014641401382d63b8406f80711dba00a40098ed105b6121471d8c6303023b6c0218493258a05cc0488c788303037c0388edd0052004c76882db090a38ec631806707f6060492980911dbe3b9c0d9867902e6074623c86d08367004c7688951110106060388edd0366472c0d9816b1dc2037c0388edd0052004c7688c630a3e3b9c76f86f1012211cc33c8181109e3b620d9c4851c7600a423c848083070704766418180263564768416b80260014773816b1db23b4401381b282d701c476e851b01be12146468e3a81bf01c476e80750052004c76884851c76318c00285031266117c76c90291da624dc77080df1dce187476d804325c21dd477292270cfe404206fc00500e23b7403a8ee70a223b7c281802900263b4463184851c7624cc22f8ed920523b4c33c90110da2489c3ba8d6280e33b9c2428e3b0052004c76882db18c6122c899401380520be42428e3b1dce0604770801306ee3b72009c0df00263b9c01481811dc20bdc76c82f31da60b5c63184851c763b9424f818304c63b3c223807081bf004c773802903023b84378850b05e63b4c04782f71db20b5c06f807318c6121471d8027000a11e40c18ecf0432246c76e8ee503a23b8c225867902d63b240e689b083a3121471d8067004e07445a088350076203433a4183811e019c02082b7042601ec3ba877d24d61f947ed928f03060c141d286cd1069060600982f31da63b9c0148c63090a38ec77286ef11e23b3c0bf81830d6a1adc3f18edf24c624142028eda80e3086401484851c76004c1798ed31dce0b5c07680df00e6009c76f86b70302101476d806300720fec2008edd0d8e123433e82631a49004e039800500263b8491c8edf042a01c476e421580263b8403980050a360852038c0131dc201cc00280711dc6147410ac90301dd01c67728029090a38ec773867d05be236c8d5401380e600a417c80051dca007c07780710442004c76e4071890a38ec772802918c6009c00282151dba148c28f8ee71dc63b7c130816b00e2159a10ac0290027004c773418385b22462038c1cf1d9100a60148ed4805f13b42b140299dca32d44d984851c7600a4038807300ea0c2c7688edd091a3b5c1398ecf008201ec3ba82991dcd00a6773801f090a38ec00280291da200bc96e80ef1da6060c80892270eea4acc24284a11c7500a610a8ee7003e121471d8027000a4b5c0148edd04ce3b3c1c3816b061500a628182ef003e009c00288430a4611b47708ee3084a00ec014821e884b121471d82ef003e00144218ee1093e1bb421289350efe205c313853e842b085465a4387890a38ec24680410a06009c002844f00f63b7c3ba85210ff23b8c4c58462842b3b9c00f84851c760014174802f25ba03bc76981832022489c3ba82151dba14541c34215890a38ec4da86b0805f0ba400f84851c76001407685030d7a0e1c76e88430a46147c7708ee31dbe1bb424f8601005e072c0e882151d963b64769839520ae08447674387891a0e1a35ec4851c7624cc18546b1890a260a33ac03907f6100c76d8edf0922214a2acc2df24a5121649487df1dca3b9c00f806f090a3b8408980050cea146c0778ecf0ab23b9437782d718c626e4766867f04224bfc87a9267056e1f8c769915105ea3b620d9c369036519d67738edd090a3b8477286ef0fbe467448a44858ab2009c00281b305b6318c77289b91d9a070433a8edd0a0e12149e146758cea1ac44dc8ecd03823b94631849b126e0b6c03589728d630b6c77280910192004476f84030a3e126c48e881124ce4ce497f4675937218b4766447b8a0e11ec95a42219daa1bcc631851f1dce3b7c132821904423b3c81a8ed28acf127c033809105be140c4c792c5207200ec1fd821e88972da42918ed508960fec76d804308063b7c24e88850a4f1bcc7724299a44e1fe414c80191fb11206631928687c7193433a43ada0ca3b2a185cec9003e318c76a84251dc200140c188431dba123407d8ecd01e20c2c3b3820b1dc61684435918f149d0c2e6318ed501f60f8c766418392663b2463189a51da906060028073259e3b4c3be87e50eea2014033801f01de4b5c17b8ed51dce3b6463186ef0a22116c5b383ad0d7904e609c8ee682cb071483f413982723b7c03a8ed11c76128c76d8ee5003e11e428d8525000a14440b280ef01e21c243f3895b1d9905967728ed10cfe144471d8043000a03641858ed903023b4c1768ed518c61f9c0e688dd1d9104e676887731c76128c76d80431dca11e4773867f0272059476a82ed1da6060680892270eea01fa0b2cee51da219fc71d82f918c61014377827f0eea1df411492270fca404416183088273128c76d80431dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25465e18bc724362eea1c5c5e5021e075c1c549479c6638e434b8e28927700fc07d92e08e0f364452e46e78e0e1b9a129c253047e255249bc5970b363f3a49ac7170e361a3a101c0db01d6080a499c2a3044d24a63959362924b077c0c9491b8866430a3e8c0f90fa124660ba9278864b091c18f86770e06214c16a42cf83720b3a129c66f064a094c33b491582ea4bf2122c91315d108e611c82450071244e1d183b315fd2436538814514111f4626f85050fa1242e53d89e1028a2852481c3a325f923f647e90470dde41aa47ec6f30dda41323cdc79b153d23c65508a4503de277a45cce1919c22d5245ac8b511711ea697e83890fce1ea480848e5826e065246ecddb1c051fa60df87e891b706fc7c84869820621a2468c0fd25651d9e0ec8766909f213c456434381d20d0a466c50d1ca9228626e89bc819f01bc06747cb8a0e1f2a25dc6310975226601e90d29113146479f48858b2e3dea441c19b25490e1e03992ce835706ac1c3419783b6065a429c10d27dd1ff608f87fc909f39a45b24343877e0d0a2d3c6bd0b4d21068418dec9067042422c482b8946474a400c1091e3508662ed82188fd303d480947e7838e4efa3f2c4a707b11f8e15c93c0805f146401747df8bb646fa23fc47f11051f4e3e9848b090611f475747d38fa6125c2478eb48fa7457424e8eaa8f37277452147958876476237ac6cf0de907f619381fd07d51e461968b5c8efb17fca0e4307896a0c1c25947738d3618f47b6476384e61bf23adc31b26651d16300853d072d1c2e1188f828e1338040ba8b568e0f1c1c71786d91c691c1e36586cf1c551b9e7198e390d9238da30ac61501de185c7ba46158c2a1d5a370c09f05891b360129312839b1b3c0e646bd8d7a16bc53746bd949a1ac62d48a4e8ceb1c2c3838a728c430aa41134385a1320e14853460185ee09922ecc1dd0799170e13386fc8acf18f44a345638a661be22acd1fb0aa318a41eb45278092108c9d580a28a030c9c1f544d98e72218a256c4330ced121603a8dac8903008c019815a88db0bdc8ad445f81b2403a227c153029a1952225c9db14ee051450744258bc6136428040cf821e261a061c5b91036207c3fc87bd08ba033c06181f2880b144c314859708ba4fec2dc44018e721d6a1efcd6107a612b21eec66300fe3adc21343d38a3213421dbd301243240c21d6c1210f3509461288d54874b04b40c8439180b24d021c3c12d03a606421bbc059016506ce0d98f3306bd0c5e6ed8e1c856300dc7b782b0861b0e542ec430b854a0b4a184c24525bd0c1618b86fc85e7442c949832512aa4e5a177cb8106bd0b9e18e827e82b300d4012815885b7146427884d4856f4f9c6b842998132148482c424f9b6617fc6f24221842a087e55188fd14f508660ef8550842b2e8c2d9919683ef298453285b314d5073634b86f4836710bc21e85911aa9063e1a0814d1de1060e21a8f450b2506063ce814a82e70ccc8c687c682d70dcc2cd91f682734914866411b83ca188206fc2a50d89034626686c480f3093c0ab835e80e3074c78f8e17025a4d9201dc1010ab1004e45083ab07662862003c1030b8500160098ed116d2001c00240138ee60012003ced505be3b9a002c013000e001449b8708800b001c242803b0026046c0388edf1d9a239476e800502721b42038c5111dcd00164bd84851c7600ec76a801301e2036400292b10eea1df493587e500e23b4c3b180d11db101c63be87e50eea201401d8ed5002603c429e86791dce3b943778b67061245441e882b51db230e47ee874b0d6a1b8201dc0070026036400282e6804f0cf41af400792663b2401d8183002600ec038877524d624cc76481c71d9601e40038ed102d6037c76a80f101b2121471d8027000a05cc76980d112f505ce83281fd1f69034610980d0807701e40038ed102d6037c76a801301e2121471d8067245600ec021804102e63b6a0b5c027000a023c048808d1da63b7c76583950baa480a003c07912663b2400980f101b2121471d8027000a063c7678211000e1dd43bd926b0f7e3b5c0c08ed501a23b4c0b583d107be3b340e08899234a066404683ac82d7121471d8005031e3b3c108801301e2036403c80070eea489c93581811daa034476992ff12663b240b58fb50e8a071c765418f80f224cc764801301e2121471d8067031e0f4400387750ef606cc3df8ecd0382226441a808d034d001e00980f1090a38ec97080710006001a0d9c3df1dad063e0c08ed500f224cc7648013090a38ec0b5800703823b3438480710eea1dfc9138817031e3b744858ee6831f004c4998ec903823b3438481cf1dc6071c76580db01aa034c2428e3b004e063c0d98edb0a4e387a0d9c06307f600e410792ff0cf20c1a0c7c01312663b240e08ecd0e12121424e8e3a80e3004c4998ec903823b3438480f1090a01c471d400783023b544998ec9002603c406d84851c76019c41a9253245635b43ba9267000e4acc97f847908a619e4186418180f23b5c1ee80df02d7023c046890c81bf24cc7648013022a3b340e081191dc203c42428e3b00ce20d43ba807080f324cc7648ed9275a317c4998ec91db24eb44998ec91db207342428e3b00ce004c0788079106a1dd406f8edb02d600ec02081739d9e086400980d901aa034c2428e3b004e099433c80391bfa) (ReplayFast.packedGroup 6 0x192c97885b70b5e1cf44bb840f19222d9c5908ea91a7d390e2d78e429d53126c4b74d9982ba00126aacd990b523732280c75916d2355428046cd8d9a021a752c5cd004d3a8e2da8a749d370eac5624e998caa1a3a74ac2030c713a4e8708a5a9d1f3dac13f4e8d9a3e056a2a2c5450e053a2e15b869d1ae9308e2d48c229d134a4c12680389d0703640768564996342448f7856484a3388c1284ca396e6027c64c4029805232c42d48ca29cff276c0f78a9c9cf723e401545558bee384a2a2c5550a8a03ba70fce1f150539e65c580b69cef2764533809f13e939d64a29023096929de53b8e6f8b522a12736c7a704fd39ae18f8f4097332e6454d4e698b5a2a12731cd231cc31a847104e5b98da1c7a72acefb0462225a729c437096a014c2c9455b8a92156c0774e4b991a1bea724c6310df5388e0ab8e2295d72bac3038aec9c8f4394722c55d0e05390e52786a71505390650285a9140d38f618f930a9c772a342d48a7c9c732a342d68aa49c6b16dc3538a9a9c6731d425a4e2f954216b45444c3b987616b46114cb3998e16b46594e27897e4d6a711c1510071387e2d48a7485cf02141734e1d95c6449a70cc2010a01380e19e8d5b06f209248ef8e171a1f04b40ad4d098a6625ba637ccf919e9317e2f08d0e86430ecc1904b038f522c0c68e86b11a5a31bc397877d1a112c0e3d486b11a5a31bc2f58b031232317a700d3dd180633c60eb8865a40e08123d4cdfd0f52219450d85e1123229424e7c72926c5219664889ce8f5337f44328a5506760ecc39487a902d633c23d4c5a906760ecc394837306e2257c3d44b899b4e2e226fec6b114bd379e14789609bcb3d3428f83f89bbb3f2c87e4dad83de3bda112c2250eb1345e4d18dad115921ce3ac875d0e2e1c4c4398398970f369c5c34d039a2e16b46814225844a21aa072d3d714a901c607280708d6326ac35887069b9715cc8c84dad83ca4dd41e34d87861e0c7407746b18bce1ac26c0c97d1ab135e62fb862e92d709f44b582809ae312041af4c3f987e273a038c3bd06f201c49e9937703160c9c1024185877a061403840e58bbe01c61de90fd01ca0cf41bc93d326ee058c18a8070958f268c3098ac68d631ac45264b41821602da00ec01d16812da600e8b688b0300742c04239803a08e2129c01d04a5185600e86148f4f00743d34251803a0942177c01d05dd0a6600e82988cab007432a444f803a113a0d9c01d036535b600e92389ac700749874d5d803a504a67ac01d19e9356600e90de9aab007488342f3803a0bca698c01d1b0d349600e8dfc99f3007467c4ac7803a2b1a5c0c01d1701150e00e85428b9b00742e64d0b803a4dc2682c01d2701255600e8954930f00744c34ce7803a4b72670c01d20bd32d600e9028995b007481e4c9f803a3f92189c01d0625113600e844c991b00747be4c83803a4c3263cc01d23d903be00e80ee98eb00748c74039803a00e2636c01d2315318e1528c6298d71f3c152871b0e261b0c1ce82190ead1ac64d586b098c721ac3ab46b18d62297262fc5df1a2530fe0a28a00986716b46824b858f5e4d6405b4b83970a16b45c14c298b5a339a07bc30101ed303e3ee86c085eb0acc17a875896932d243014bc5850e1b024bfc3a323e9224e19d83a30e5248842d487a906e517e600e88630bf24b4a112c2f5044a10249dc486b8d8621ac3604603803a1bec37e91150c061afc7be87130eb1026e04d81ba911b3a14443cd6107f1102638a84090ead21fe05c894500b60f8a09ac01d0269183e307875690f300745e2487384321afa435c65926a9219663685a918d5215e1ca819280e700740a98d80803b0074039837f18512146351915288630fbc21140e5867a25fa071c50708b903562e0817c80eb090c726401da3e20072039c88d10d616a42d688650bce21ca037c24b0f8d007643f807300de10c4607801c80df01bc43c80731356039407183cd10ae221c44986970d9e0eac8ac407380ea2232037c075111a30cc03780d50e821c4c61480e500e60df48e8832f04fe08a491988509867007403a8c0f111a10c6218874092af456485f8681229101d639280752246221a03ac95700ea00724abc95f003a21e4607843512ad01d603a806f096126d64da8fd2981f01d40378c0e9853007403a806f09621d24446801d1852219421a887912be47c443f4c298e9222342d4886a984f07140f94185867a06125e3c71d06b92e8e21a91a2973b10d48614b69a1be1d625b3cb9d0b5e2e125b2c7131d212d5e2f481b89683025490849839866260c6144ae9813e001254fc4a5184929be3ab83ce94130fec25280db2395175e38f84098bae148420449c7938e059a4eed04b1e5e067480e49bd8a2a118a052c50509be14e494480a49377023c04580911e4926e61d98c64936f16742cd910c936b166c2ce914492f3382c7148e271c4625e46f949b388d22d124d8c06d0a2a4942213c58b009a109a2c0c71f0b06160401c46238eb2188a4d7c50b0de214fa4d2c4ff08b1266670c8ddd0b4a36a24c7cd791d8d196e32d82a30d81262e2d48a78922706342c1813a8823023491e439383ba0e4c2084245848a244c57a4983987e181c60d49818bf617dc685497f877a0e5a4bdc06900d63efa4b9c06f00a64f624b8c0570889202e89e880b2165256e61385a9182d)) (q (ReplayFast.packedGroup 6 0x16a44e9413f827e1d92469c00511751d963b288cb8d46387a45dc98b1511060e9c482150036060c35e86ac915306e482048939c121a64708486596961a645a1482fa70a30d240cc8cb0b662c523d7c5f527911d9600287650edf308c60947658eca2c6c2d48b288ecb487c53c46bd8d461ae654185ad15351ab60028e2e8d5336542d48dc88ca332343ab4647886a19da2ecc73b1a3d001604e80048b2b1a642b5458394fa16cc69a457b896612d4234844486270c7c462853d04863a3a163c313058e174a2bbc035004233d4682829d030e03ba2b5c8a91175001600d856b0bce001421a91a32712060e0c1813d03d90016002857715361a6454e45778b5a39a42b8c699150515ae00d922d042913a62c1861703121772212c54f095a10cc7a392fb2506193c212424f849e17ec6df44bd8e360cfc1a089550cdd0ea6194930a856f39fc1eb41f7856e1a645cc418d831a2fba0a9c3451225001600285ef02a5069e21b842b170106960398249047600a20a9c0050bd60852039c35b06c2054c5c0402980e62e041ae4005800a3bb400f884f003607dc2ab9077034a00a400281a715fe2b4c5a9907b20862bd41d091410bce0ea20d3c01b03ee155c0d28e1d034d07de01481f7167a16b459641f783ee1cf4274822083ef06944e68029805207dc2f38e3a83ef00a40fb801b06cf155c70e41f7805206940d3c73d0bce32ba014c73d005208842748e388053001400d81a503ee12f40148e39034e0e841b391f6834f17b4002833d034a0e640b881a7027a0fde3b18026834f068c0d38ca30b5a4e520fbc1a507ee07dc274938b00260f5a274cfef06cf17844c241f787ee069400d867909d207dc1b391f51b26224c63f436787460d9c2d98c7e83ef0be439486eb1fde0eac2a887511292145c16f810103d21c04292854f03ee2354469920c83ef1cf40fb8a7321d24c82274d12707aa0f6c1d181ef18fd0fde0d2802900260fdc8fb85e11a7512f600f833d2386385c10891df025a098c9c685cc87ef31a45bf88c719bd084619e91c3042217648ef4211867a470c3d18396834b001400d81a518064f7419481d70422179c5ae820484234f7460181d70422380c43243cf81d20ab412a43a9a27e1e8c1bac33f1ae109561dd91408423300c9ee81d70aae41dc70183ce800b007c4278211000a2b9c7618e9b15a9001600d800523924b2c00f884f1fea08a41088ec306ea4c2c17c825512b6449c5ac4375803e213c8e492ab0af50846002813fa6963fd2002c13f000a050e2f39388827f04fc00285e7166604fc00285e713ae369c2d68aca827f007c4278005097a0dd419986790dd6006c23c83a90d5a20bc4168819069a48bc09f8143069617842f383f7042208ac8c38b7507562eda1fbc33306961ca4843801b08f20fdc7068e25135a357c6fa85ad0eca12fc9af8647273e1ae21d4cda713d6369c1998729069a04f409f81430696178411686630cc21c442b585e71e2a164c2748b7f17662f045d685ad23ea12fc2bb931d075239642b844e989d22e3c8ce8e1c89d32dcc5bc8b71097e33dc7394375803600142f383330e5212f433c86eb08f20dd43568819069a04fc0a190870696178455783f7045627d21fbca6715522a6c43d8a910bf61dbc2bb919486eb006c19483330e520d346d3813d027e050c4f5834b045208b433186610e2215ac2c98f150e06149425484e504fe0fdc12c83750b2a4c721cdc46b0c35069645683c10d51001625e801b003e00142748c0d15b6069445689a30742079435486bd26922f4a0d2cb5b14222fd400d8c1711462f240d28bd3075615ec2ab9042834b027c19487af0cc62ffc143865107360fa40b881a48ca3007c1dd83b90ca11ebe625896e800b13a44e584e9141a001425e84e9142243ac501400589d216a42d98c1d142212f400d86630366280c0ae89e514164d3c04f85df097e243400246bd915a268c0f28557158e4de2354c01f06520efc328c55b0e0112f62f6801b1592007c42784bd0bd213a42bdcc1717a6154460544e9a4660ccc27444bd897a16a42d985e9164113a672a834c897b487c95c425584aa2fd460386e10b5a0be49858c0a84ab16a42d98c1b17ee4c2c17c86e083671ebc73a401b96ce06cc00d873d1d2506ce354801b0d422d9c559401b9922006c12a873d003e092c94986710c9e2b3c71181b284ab12f45b3801b09ae007c4fb8e43049634c4338871b04a9135e4628243063e14f44c882d480371af42f38baf16ce006c681869d1a0d006e00d8baf1401006e35e85ef00360c9462f44bd96ce295c34c8a5480371af42f38baf003630cc68c401b975e346c19986bd18be40846ea87250b0e0d34458813d024615ac84392330bc2164c114804b09ae103c4a286710ca2310c4dd8c29170608ac00d84e92261006e25f84bd1a1a006c2d6857a985330a46744c5f9baa1a645d786bd16ce1ac46908e630bda33ac7138c5e9bab2ebc5b38a56975f1a843548b67175e16bc6ea4baf8d7a17bc4fb83251c8527de5b38baf0bd21a8424a849b13b629a44b789f6975f1a845b38d1b092a126c2db8b35175e25bc6a84d1b8bda1af2683cd1b0b5a341a69fc3a1072d2d9e6488b668aa33fbc1d5855096cf2d9c39e870696cf1af42f38b67234e38d2086c10d26992d9e5b38c918bce1af25b3ce430d7a) (q (ReplayFast.packedGroup 6 0x101c2ef8392880f0c5446993870c6a32546704393806a0e4c0fd8c75096a17a422243938e920be401a86390bd20f4c3618b2121da00146ab8abf080e2ab215dc37904aa2ccc3a48315052638641c981fb07ce07942ef82ba872703bc63a846b09650aee12a837907ce18e41d085e907a61b0c15d429584aa2ccc6ad87170e36179c2f58e8d01060e4c18d829487270de414242959666356c38d8255067e0de48e185e70e2e17ac7468083004a2e3c3a18e71052a0e8459685df0bd2134436382bb8d7a0a4214ac315052a0f9c0fd8e328523278454b8915145d09561bc825506ba385c38b87430522132c700429186f209541ae87170e86132c242837904aa385c599804f04860d741488249170208ec3ee89b316521c5c3a1871b0e3a092c1c986e7080617743638b5b25060aec00289471a762afc4ba8ab48dcf0de412a8e1716b60de4599804f04aa385c1ae82430522121459687170e8609d411085ed034e424425744cb8bde0882242c37904aa2ccc1ae87170e86013c121829104922e0438e83e5099612142c98220899709d4258842b044111be26586c485770f4413a83e10c3234ec7a48ec720da11bc81d425586f2095415d81b507d50dee32c86c684ab0954373804f06ae0aec124815b025a0884027823b06f20dec1f28b5b16ba473c067839c8dcf09541bc87470441095615d8293009e0d5c11d824306f215f40a889550dce3ddc2f0873b16b61c7c32c82548dcf0544149804f04760de44aa8b3308d210ac258826b0d210aee15d86ad8bde3ddc11042bb809e0a4c11d824906f20aec59e84f99942088225ecb3d0441101e34b86a3169a1b845dd43bb877643f218bc4f90889093e1278df90bee375a170c24f1c250aee027827505260d5c1248b33006a056c2be842b1eee017e2588469080e34ba027c37916660d841ad82930e2e1c6c19f8b4512e6013c19493dd04fa26cc300404f86f20d841ad871705262d145998085009e017c5b483eb036a2eda0bbcddb062e23742fb8de080bf0de40bb85ef00bd05de1bc804f23862d6a027c04f0bde0de402fc35b0e2e1d0c110404f86f20d6c19f83610e2e1c6c1498b4512e62ccc04180850e3a3a5c0d3804f16d2119c4b6840c809f0de41498b33168a020c533835b06c23a5c0d3831b24ee1c5c38d833f12e625348e18315055609bc3a184bd0e3a17b42f0861911ca1b04356840d08ce1f344b581bd009e00144a38bd31bb605da027c97b00be1b9c027897880bf38bc71c805f009e1b3c3658e691c1d013e86e917b22c642548818f4b05c2013c15d87d080bf017c36591788d5b4e84356497997a6484c4bc494d88d225325a2c379050a0de41ad87170e860c9c18a837906b61c5c1498b3305d22d645b4846b16892d661bc831523860d6c19f831b05561c6c36086bd151628bc5618aa30efb1ccc3be496d8a421d5a174c35b05020cfc13242e185d20b8488144a192da128424a849b1d5d2d4e804901f16b125b64b68497091e3b124b6ceb1093a45821e7cd2b19de14cc68e4255879e088c4b6825507490f3e19e9351079e0e92599cb330bce2d4a5e9ce3716a2322448c8dfa97932a2c54b860715852f1e941927a96a73284383cb530e0d2f062af8ffe976f473c1f54b3d97022cf25a9cd9116a52ebe5e38592929b09bc4a64bad975a19fc340912c975b42ac33e90b49747491c6ee4b998d821b0c04c813486f70dec1f54b8f80c23a325c1c63724bd2dfe2778f8e96432ae45908ab096f300d4012815a96eb3a5c1b04b71867a009c9a880611a1d2d9e05980d91a792d76141860107c92d6e1f58cf107c92d66804900296a72a8c2d58a8a967b388c1ae4b339942169a596c0ed24c12ca60f292ef02352c867c18aa8962b16bc5414b138d622fca587d3f715491c161148704960b3a8c52a4ae787220b5256dc39d0ba60e92217c42f170100ae8df802a84a7094c26b427b863e09ea192c10326e5094e192818f917a063c12949af845209ee16682d50a7a09ea128c8bd204208fc33b843d04a1217e4ec9321147d15de01685768f531cf43d44857877a36023f1c105135d1f0607987e28ecf040c3e041dd83ba215a08bc1170ecd15d63588d2282d71cb40b54127824e15d21eec50510bd0ebe7b283ae808301041ee4ad98a2a2c1256ac0931ab9057e0e4815e8ffb00fc3fe4007838a001a53bca7715691f0628387c095a74dfc67a4acb962616cc5874a678f1a1de41a0835c9423018425849f7943e16a451049d384c2089a4e2c5d320490ace16a82d3061e0aca4ddd24113230184222441d883a106c530498b8e72195472d49858e7a36444adc5e70b4d255671185cd06c123562db89c491971b2c90286f690f30f141e18cac8aff0f1477984008afb0de438e857f0afa21e235ec00525a91ab62d884aa8307001439f413f990a1a64640401b84c22352002c6ad000a1af42f3800511961ab2002c13f00364724002413f827e0852002c13f0306006c002813f17463a2a09fc9550bd604fa4aac5e704963fd4356869d14ed234e0f292ec85970b2c7cb450186f21402356c8d30bce1ab24a2c9191529244ea008aaa8a031ce426c8500827f060c09f890d8bce3902432c8650d3a4f3a09fc1830bce04fa46ac2a1044d04fe09f88d50d3a112c0f648d5800a29e4002813f15662b6455c476593a2) (ReplayFast.packedGroup 6 0x291a1ddc3bb13c12116023837d0e0d1f467598e231d491f36023837d159d1d961d28c548dcf431437d443da09e09d4722442f887a10ba2a1c3b30756316a1e7c3cf22fe2afa023c0470bd6150a1f5c3eb15860eac523466b956a1b3c56145dd957628bc5568de713f50ebe1d78ac286b70d6c44f459581da4c4213ec025006a00dc5cc859502c6090c18f829f1366099413e45959ce21bf22c6c9931c5515f633f867d216d069604c840303490ac6158846e8a8f31fc1d18cca8a87011c2f784f98e920882188c4f9062114062f7867489f30ecc1d58c5c85c3349c69686990ae9093e12782e0899f4cec26791610906457a267c48f08fa45aa174d40d05990abe91682ba85232d2c64289191bed0a169f08da884ab367c2c6404f850a0abc140404780520954023804f0e920a4419e91c31c2e058c11482491a1e0e641ce83a1050e48b41748abf13f6460452342e980521d2419e8163171a32bc81b88ba8523013c3a4804700520a4412188b716ea016417482d3097b0a1c242ccaf22ae27da233c5df1ac110361258d8c85d328bc56189e11232177c54b429184aa013c9168029008e0ba4114824b0026101c55f89fb148e278414883010dc2178c53544079176387c4d08e3a87d72afc9e28ab487cf40dc55f43af8e5e1d421adccaf075638ea174c029008e09541ad871b16ea020c198837505d20a141abce710d81013e3a4804e864f36845c99181194d09ae34b8abe80bf1a8c489404f8442011e2f3804f049208ec12a80470e92017c13a86fc842322d42ca889e80bf0fac1ae805f1d660c9a02fce2318da10ac02f40478052081c02782490496090c11d8255008e0214135835706ba05441d78eb31c4631b42f6842b0bc204c407480eb0e9208442b2813509561c7c234873a875f00a4027824904760f241d78c6d003e447c8908854875f00a41e48255009e090c1258207008e09ac1ab835d04ea49dc124823b075e025400f911f048a229489089dd12460c0448843af8bda17843a4831502a20f9c09a837886af08a419e835707922ebc20781a7003e19ac1d74047809e08ec12a802907d60d740a884071d66388c2f6842b0bc204c406b80eb008d101e10383c90bc218640098d3b20aa47dc9c543eb867a0d5c19381a7175d0f9e71186590d2234ba1ddcaa303de291a027c5e7009d0ee63518e2e864f178419342558e9209542d3437ba6262d4a1bccd610d7d09562f3825486c31af414a432790ee225442a832110e10c5635e8a2f06760ba635e801313f628bc87b8aba85773fdc7a183f885274c5c55642558e921c1a0c2c0e901ae0cba098c19118a901c673f8a40809f00a48e185e10792004c30c8d3b223900a601485eb005217a4014825506f20a4c70c8b330262013c30885470576092c1218071049206142f38b8106ba177c09e89410c72079c14a8765195247f44fb429595762a5c5178aad14d63ea44fd413184aa0de414980291c3201c415d823b02621c4c1218c0f052a18443ae42bb830a09541bc8293005214041b08d5b0e2e1c6c19f875912e60efc174418584aa01c41bc82930052386401a80250bce056c1ae871702631d645b483bf07821844537404f9ab20f9418a813080530a4c12a894106f2013c11d8249097a09544a084cb006a0de412a80290e2e0d74027824905262ccc15d815b1d8610ac2f684b5077212c2098cd5901de0f9c0ec875c805309541bc804f030a08ec124824b05262ccc3ac83bf07820dec01c8b3d00522e0415d835d1d1a04c48f583bb0a8612cc23588e91ab20c9c14143bb929e15ec258855b0773146c658437b86f609544a084ca86f70dec27c4393928208821bdc37916660954149804f030a0aec3ac83c10afa10ac1bd835d0bda178438d8393176e186c3ab4393864e2da423384af0b6210321bdcb3308560d5c03e84b085ef133c35f42bb810a09d45db8d5907c90616027824304760a4c12a837905761c5c1ae837b034a06140fe8f8b0fba0bdc6ac437b84aa2504110804f048609541bc824905761c5c1ae807104762ccc76181510bda1ce41bd87dd17310dee1f383e5239e09d4848830685ef133c1bd42bb84aa250411083790526013c11d824916662cf42be842b0cb21c7c1ab8592851b1cbc7ab91f71c2a17fc6ec4255851a2ccc194930b04a90a361bc828d04aa0d841248e1706ba17ac59987170e863afc14985e7170226cc2ef82f705760f9414a827508ce151c25942f784520e4a15dc3a105210a5670c83e5270e0c540fd80ee851b09542f58255052a0a4c2f382490496090c11483791c322ccc0ad8bc7057609d41f283eb0e920e840eb828d077233e42f48c750bbe253c255852308d60e4c17b8950851b095414a85e704960de415d827507d609240ad80351c320a344228444851b0a5412a8379057609d41f5863707760a5412a85e706f20aec13a83e5165a2ccc124815b006a0a321ddc25506f20a5415d827507ca090c11d87dd0e920e847fb86bd0bbe0a4215dc2950496095414985e706ae090c15d8e030bd22ccc124815b025a0e7415383bb18ea253c25a8b3285ef27845e48b6d14d50aee14a824904aa08ec2f3815b025a090c1bc835705760f941f587dd03ae3fcc17b8282872729dc45d8f831c3d0aee14a824904aa0a4c2f3815b006a090c1bc824b04522ccc18a90570576)))) (q (q (ReplayFast.packedGroup 6 0xaa413c86fc826305dc014804706fa178409842b391ba07da154c02716f2062c00d84191322062c0bb802716f21f820fbcd53161647d464e41af83ee4b520c5c047003606bc0c588450ec6006c0bb833d1d6600a415485e706e90aa63a288a5062e39b20c5c04706fa256c0c541af84ee44e41ec80268317006c0238763008e0df40bb833d1d66009c3e6896702ae2e6409a82a90d7e388c39d8ba0830f4d4418b83a482ef011c19e801b06fa062c35e81870566090c18f85eb0bca009c16a81af073205dc1d091f715850ace0c3818b18a5061e00d82b3030e090c18f802705aa2e2c380854f06ed061e159801b1dda48b400d80470ec600a4023837d03161af4159801b067a061c348833f08d611a47598027044e259c71181571d3219544e98721050e17b42f081770d7a2b0c3a988b511ba30249b0433f9c1638a46678c211b9d089e013833d1d660dd49a883171a1e1e9c11342b38036027442285e7003600a419e818b030e1a44023876305650c5e07482ad0ba50ace19e802706ea2de445291ca8317011c00d87630566011c7fb82a91d66009c0c5801b0566011c1be922d04410ace023801b07f24d5c8fc401b808e0df419f86bd00362afa0c7c24b095a063c8ec91d1047e10e438c871305662d9c174401b808e0df419f86bd15860d0419f804706fa006c7cc86bd15690a861508316868300a4023833f0d7a0df4523401b9dda006a19fc06f00350c5e121833d0052271418782cc859f33746c58cd685630cf40148243054a3d0418789c4803700a4023801b06fa0fac15881398bce2392098c33d1d6605440ab8131026a174c1548138856300a4023801b06fa0fac99e873f00be244c34e86a8851b3f2c62a81e1073104e66368d2e8253107c936408384f20b3a00dc029008e0df409c86bd0036227c158401b8252090c023837d067a006c726835a803704a4121833d0036011c0138eb3112a020c0c5ce23124611a434882710961020e02381290486009c19e813906fa22540c5808316f21a4413884b1096601842a6844481071af4561828d07420e6468780831421006e32b801a831704a41218027008e062c136868b0d123a3402c82d4831704e444a846b008e04a41218eb3067a009c18b829d00520df435e8aad027a08841a0827f1b0e0cfc1d0818b26c22ec42f488dd188e29ea1a0c083010a1f940ad80ef0aee3bcc8898638867f00a4023837d0252090c13f82f903090a3635e828d13310c5e1ce85d31a1e361c113428d8d7a0a32131c85f1c5225246674129808e0df409c81290d7a098a094c04702520d4c1348359027222541be8eb323be3f2c34884690b9a054c35e8ac30e5e21c45e4874e856321c41d741298052011c1be813902520c52131c8710bb9089e041827e825304e4629802902720cf40c38691112a04e40238029067a061c0948eb3004e05440ab86550d7a0df42348e23044e0a1c43b4129804e0cf4014848116e24d446878083096a04a413f418784c63f744e24139808e04e42f7837d06b506161ea8cae8273011c09c8243030a0d7c1a0833f0e2e1fac32988950d1e0fe44d9826d04e200e416a805d015e12d41ef85df111104e602381390bda17840c38269110e1a420c3c1850562194c1c88186856322540c281390bda011c01382691746194c0138eb3062d061e49a835e8273194c0c3813906f20ac449a83918f6a1b021bcc8950052011c1be824904ee004c2bd852512210ac60c2835e8273061c32986c102721ed438b8cba82731fac0c381850ca60ac47de86c10f6a32ec1af90510b9a03a40c98138862f1a4423485cd02a60de20c3c04706fa0614013827704922e8c18b822104d222542bd80271d66194c348868f08d2173486681870d820a9c63a4185830a011c1be815506b717ac1104185808e06141388391112a011c1ac8355030a09c41ad837d07ce00a400985e10792101c2f382071546186482944078bce38bc35c89a11c710f9e0a88621271a1f421adc047030a09c413c889501060d541ac837d0052343c18b81b905aa0d6c1c8c7e50d210d6e1c8835b171a32bc20383e6872331541cc8ef3222618e41104317808e0df4130c5e904410616023835506b222540c28317072205440ab85ed04c210ac25186c70fd6234c7114261896211a423585e72122159413f80d304c2388a1c8c3170052011c1be81850eca0e44292835912660b4c1438caf22ae27dc517493386b624423b2c65309de1afa18bc3170b221d92472ce2f27ae1ae218bc76516f20184222865309e61afa0c2c04706aa0d6444a8eb311ca0184310892316f20c5c0c249238856388a310c6530c410616472806124de22545bc84450bc6061425948e5912a12c444a88e5008e0d549378eb306b20df401484690eca1494094827f04c623a42f38c75236a062c1d0891192222e3465783e71c3e1a8c45d4911971a32bc8c488bb157d1d9625a8894830b011c1aa8359005246d4474827f030a1d92472d26f008e0d541ac889506fa00a425a812904fe09842588eb308d2388c1104447888e1afa46ecc9d075635aa469c65304c224ca094c1190252267c19748b587563372452c0ed0b2a2e5244ac8450bce2252310c2610c412256023837d0b4d1b1e348865304c21ed469286c690ef2aec4388961155921c655d8abf0d962b0a42acabf206e) (ReplayFast.packedGroup 6 0x14f471182f712460b9c1bb856505aa09e425a41f78576179c0fb8cae84db09e47b5424b85ea020c0d5827f061e1d641e386130ead06ae3008758805b0df40118243004e01cc014826c8047006c011802d062a0d641aa824b067606ac1ba8b7913220cac9a88d0f00a61f84358837b04f90cae37e86030bbe1bec13c832b274212c45bf433b84960c541aa83590036008c0d5837516f2061c18ec60305670f4c37d41ab80520c5409e807306fa0aca067cadb040606ac1cc8c9f019e09fa18ac02307ee092a169c33d004e477c0b8837d00e617845358a8b152e372c55d424b80e60df401680230052006c12585df04f5092e1508360831f1c4c360415b927a123471f402d8036008c12587c70ce219dc3278305031e01842c891b302b616645c5802d09a603bc274922d0be5063e12586710e360d7a011c37d00e6063c177818f05a612043c6835506b20df4039802300521f1c55f89fb148e29ac55a8a8b14f62aec4f081a7060219042b688b1013e1d141ea92bb06c63baa169c37d00e6063c16982ef957e29ac55a8a7b02522ab2169c37d00e600a412587c7004e069a0c7c02906fa01cc0c782cf827a0ace2f38265948e27ec53589e11b5a2a8a0c7c5e7056600a41be80730046063c55f837d00e64f9455a418f840e063c6b48bc316aa22e404f8f1080472c1c5a09277016e02e413f80d900460992159c01b049619dc01393930e2e10bc4be8758814f2ab455f8a770e6218f41598dfb19122ec405342b385662584364887c856f184c1e342b3a4da163213ecb79236611cc3e9427b948e2a8c4f080a923e909b65179343148d069e51789fb148e41ec55d41a5a06e27ea0c7ca4713f650148c440e985561f7407480ed0c461d7a09cc6c10d86196426840a9874628ba039c73d00e617a42f6822080e7063c12180a90d7a006c03983f90e7221349ea8e851bca22340d28f79063a04e496b40a9831e1af400d80730cb6194c39c884d048602a47b793d504da0b5405782ef1a3e00e2054c18f0d7a006c03983f90e72213412193d51d0a37944468403015209b416a40a98cb6194c39c80a906aa01642c040a99fee0bbc05483870273185c4d1407380e617a410a85ed00e7063c35e884d0486069c8e182b300e604e413e827a8567063c15b831f059e1ca415986b900be1cfa167c18f0052179c12181a7116e0adc18e837705a60a1c8e1873d0909069e39e81a70bd6132a0d3c18f0486069c09c831f15ce1bfa15dd40f00b20c2a09cc1390566098a09cc2b30271069e0d3818f04860d7c01380290e361af439e84bd0d81069e0c781a704860d7c38e8592834f063c121835f0e361af40d3831f0bc2370435f41a7831e090c013873d05660d7c35e884d034e2c0c38d8447056e09e42f38bc0856f063c12182d51152502a0c7c18f0567092c158c7c70d790abe92087f285534d5435f42258552089437f871306ad0aa611283d3090d0a4e39c86530d1e1ce44d1846d0eb1063e13485e70d7a0a4c134873d031e178400d85ed0543089438986c10d7e1bf437d8e71006e0f4a149c13904d104fe351813e84d31cf41348220844b08943ab426984c61cf491685a684a71cf4353825284c7387c9eb88ba831f3acc00d88e510e60f0c1e286fb0ab61c1a0bbc6590e7201f4346413184d24f5200dc26302ee092c00d87c71dda04c40c784d684c700a4023837d026205dc12587c7062905de01481770262004a0fbd343145d05de00d8ac502ee17ac0fb8029008e0df457e813118ce33940bb89190bbe32fa0fbc029003605dc0fb85e71c7a323a0fbc029003604c40bb86bd055e07da129d22d160507de51f895f148105de023837d02ee1af456181f70036094c13188c5050e455a131c04706fa05dc35e82531576228c4fd4253808e0df409881770d7a28ba0fbc029008e0df409881770d7a006c66e8ce518ce07dc5be88c5050e4f2a0fbc89f118e319a0bbc029003605dc462828703ee28f48ab8131144907de023837d026207dc00d8177118a0a1c014817f19ca4f2c63341f78b5a07dc2a88e3883ef00a451c418b8a8e0eac44d417782ee011c1be84ca82ff455c51741778d6a011c1be80290262006c37581770316227c5568a2f06760e241438ff7156a18f43988371148e0f5c1ea938b020205fc3a8867f0ccd062e0c581f7267a094c108873e84a74cf41e481b304a61cfc34c82b71481094e103885f1cee3c220fbc3f91fee1ed43488d61035f1784110418b96060aec0c5889f03ee2ab43b98ab483174cf4581818b052505de2f1804706fa05dc00d8845035e00a409880130a9e2ad4561872b0ea6410c66441af82ee17b40d7418b8d4e1cfa0bbc01b0262106415d4131803605dc09882530262011c19e837d031617ac03a8220831704c400d817703160c4a113ccdd16a246f470a418b8bda04c4121802700360c7c16a805905420ac40bb804706fa2de40ad865d0bb104c609885ef026217ac023837d044104c60c58131049619dc3e3864706ea2dc2098c177067a011c1be80290262089c2f386bd15860b3c55a8d8b0f362522113c029008e0df409886bd03160cf400d8227004e08a413991df0e0205c42a785570566098c53d90eb19ba2efc5a885fd1c29089e0c58177067a006c023802906b212043a288a5044d04c6023801b0ec6011c00d80270262)) (q (ReplayFast.packedGroup 6 0x162478e82618cc248ca125c01b05621cf496a86a327fe219490f85e70509092615892d504921a9c34c86bd0036092c9168ff70f522f8c15289528497006c5fe8ced1c7a254a124c6a70d7a006c1258249245a0fe437d8b13096e1494130424984961a9c158922d0d620922129c01b245a2fb2125c6a70036089435e824b245a0fe437e86fb096e0be4292825304c31394331923284a7449c5e7424b8d4e1a6411286bd0562094c735824b245a1a9c34c8b868497006c5ee836717d90896158822504c21ae2112c273044a092c13e826104f5092e1308273044a092c13dc3b925a9092e03e8329115a0ef41e0897d0e0223542ad86b0844b092c139801b05624b5400286a30d32089413d42658c7a099213ec28b109d09ce13082b10d72098413986a31d8638ba13dd3ff1b4e2ee2139c3cb04c238e2132c2310ccd098e378930884c3179c76182b104c5095674285df110d09463518a1284970c6c91a88a90599092639e82e10d4e3982121c65908dd08fe5b287408477006c9e8412780d2049a11ac3f107b9010624c8040844f042c56a42258c061bf41918319065a1bec6b683c10eb21d7438b8c830c2e476c1504223854a4f1c894421f854a503c01085e10f9e1c6c9938eac83ef2e445af921f159906be63c8cf907c9029607c80a4835749243ea41a79a8616b46a841a588121afa0d1c4d90e720fe43078f30831f0ef44394185877a19349bb8eef07d105d60ba8c2e82ff1f1c0024177839e21020b1c0d705fd055e54b84bf14d5055610c929482a31d542fc414d854a063c63140f780b60b2a053c73913461d6434681e50735020e11182f480fb0efc4564079850e12dc0b6407580ea289203bc52107f101d62d68a2080b31664212402998f21bf2013d0c30009008e1a190508037006c4a080290bca0164011801b0e720cf40138eb30052113c38f814d02aa0abc2c2807d00ea058c2f58acf0d2612c203ac07518a6016203ac059067a05dc0114029805201ce2ef81ae805300a41108059067a009c56d80290902008c00d873916f246d438f8653030e0a74121864b1d6613642f4857f137603bc2d38c7505ce021434484ae8053008c02c8eb3067a006c013815702a2262c2c7935c804f01d4110807300b2009c011801b048600a47598ac7115a0e8455f81a5148d01d602c80270036385c01181310bda0164013824305a6385a02cc023073e006c05385e501ee020c03a8073005201e412188b71d2e016416a89e1148e2a8c05482f900ed01e6014807300f103de2f080a78036020c01180291a2d020e2f480290046006c03a80730106090c0b188b7234e0cc409e80cf014e177c6a58aad157618fc53d8d9f04aa1c4420f87331a8d033e7fb89a3115a0a7c15b40a78046020c2f3807300ea006c01488b7048613645ba889100b20b5417c8d870c2610041d0818480eb029c11085ef00e9029e2f58074810701cc014801b00f301e401140758052008c00d80750e36268c39c88ad08da1a3a03ac02900e609ec039801b004600a403a824300f101d62f485df005201cc011801b00ea01e4053873906be179c24082f501062de44dd91b51122169c25884b511d2268c3ac8c8d04fd029e39c86531346175c1fc40798526069a03acff50045011e1808b9e8047252c0238023019e008c05380470bc617b42f8833d00ea01e419e8eb31c2e009c11d8273062e0c142a240758036011c5a48022808f029c19e802301ee011c03a8260808f029c07b804718a503de0398029148e011c07b80230bd200a40538243004e04f419e807327b60a1c0bf83d707420e640b8822703462d349c88b54808f011c2f88022808f029c19e8023008e03dc121830b1d5a009c0578d0e81ef008c2f4802900e627ec4f08a47157e03dc551417f917239fc9c8879a814f008c2f880a6826b2c7459585a51675033e9fa84d6814f00a401185e900e609ea037c2f91949011e2f68022805b325418340238046011c016806f072500b62f5802c80df17bc016c023005a011a027c66b157d00b601191ad009e177c0148073004600b419e81631c2e04f4132404f809e008c8d6806f0be6029c016802323860cf40b18e17049201cc0148d0f07320e849168caf034a2afa053c5a700df01cc011802d067a058c01482cf1c2d013e0118046805b008c0238941005a06bc2ef802d809e01bc01191ad00e600b2027c023235a01cc2f380a700de008c0678481052a090c0278b74819f01cc053806f004622dc14a40a780461032037c023235a01bc38d86c1050e00a4039817f148d01be01191ad014e033c037404f80a6013a067c0730bbe087a053c5e100df029c0678b7900de12040118163044a01cc8d682ee819f008c8d680a70046058c0148073059d029e011835c80f312040c3402386fa01e4265802280f317ac011c07306fa01e410f85e1004501e62ef802386fa01cc03c8023005b29ac5458a9715463bd455d402380f200b41aa80230626090c1be8073019e179c1ba8b790b4e2644053874505ce0ddc16a82790fc1029e55f8aad14ee1a5c053828701061f82067c01b004601e40168355048600a445e823f23a209448d1871300c208d40d5824b1a1e033c1738ba707320f1463a80ef0c2218e203cc02d0046090c1be8073005222440fb8707043e0d54189824300f2054417481350546) (q (ReplayFast.packedGroup 6 0x3052113d3f1086107de02f85eb1d8609ea0f4c5f100bd05d62f7805e815f17ac02fc01b00bd02b68a386872179017e02f86bd027e05d40f480af269602b2057c1e925aa02bc3518da713f107ae0f5918683d34b54057825082eb4b5405781f700be1af435a813f02ea08e40f4934b044d07a635182410d321a8c11d8da711be23840f4423b9b4e2b4211cc17525aa1a8c05786990d7a1ad44848ae5120e07a462c4175a5aa02bc02f86990d4607dc35e8bdf19aa369c9378b7a815f4b54353813f015e034620c86b0815f017c35e813f015e194c1fc926f0aa63ef4068854f0e020be40ba8239224e369c5d985ad174908e64c18fef26a505d60fb86bd015e017c937813f25aa154c34c81751b4e2dbc2d68b7282eb092c5f040d183ee1af496a86990d4e1a8c35a91f904b203440ba8b9b171105d656b8bf311da23bc0f440d1979e369c5b540af80be4b5434c81f70d7a1ad409f80af0bc617a40688ab70756156434c88810d4626340f440d1969e2cbc9968b34815f1a64353801f0d7a04fc5ee8c930a9e41dc6d38b77054a089c129824302e9017e96a81f70d7a091405782930cbe017a057c245015e4b540fb86a30d7a1ad409f82390476194c06885e304ce09cc384890284e71a8c4a242678d321a8c645891f124207a2068cc6519c624641d98cbd01a20a1c760423b848a4b5409f85e30475091609f92d50d4e197c20c87a884734b540fb86bd027e091434c82390bd2099c7fb828704e6455c57a8aeb1fdd09ce57f89d7139e2be2133cb4f165e2bc41908b3484731a6426683f90bda2c5c2d48b24815f4b54353865f0f521a8c0fb813f04721064057423988322b920bac345047102be5ef8bcd0bc605d448140ad854a0c2c05780ad0486024c6858ad310f213243614227854a3d041858243012602bc6858ad30b2a089a124c33104520922129c2a5138907de00d813f25aa07dc2f48b37077108ee3518699052238c2116c653014d07de0fb813f0bda4b543518d75045a1cf45f28da710b908b6564813e83ef17a409f41eb874222b20d2c7ed258505ae5e293ca827f006c025934b02d623cc0d28bd103d604fc3518699180208ec1d5827c83d705ac09f86a30d4e30049168be282d7012c9a581f707a204fc0b58273045905ae0fb83d1027e1a9c4af816b03d631320b5c6bd009605ac12941f783ee08969a5804a83ef04fc35386a3034a2f7c5e7922d04e5069609f8ec304a105ae37e922d07f2099c8fc413f8e0a012e158813f009605ac6a785ad1a8105ae02582b1027e35042d485e71a65012e00d804b052a07dc112829d056204fc39486bd0b5216bc39f85ad1a2a36246f181ed066615cc09e816b1e3a383431d81a51c121a740538e04834b09fc0d2886c853b07dc158813f00960a72150c77700fd0a762d485ad0bc23622112c2b1027e012c41741f7856204fc14a86bd009636f459181ef23ea0f6c1d182f918ee3d0437e8b9f1f723732025c295027e0894158804b053a0a8415185a9055e4b5455785e70d7a355434e8d95019e22b44ce81f6855f012c15082b1027e0a74151922d0b5e15d2151c2b1027e0ccc90485e71add0a8614e82b1044a04fc14a86bd183a31241508c4525aa4ffc06788ad133a2d7a150c5af245a2faa14ec2b1027e0a5414e82a1066605aa150c3cb1d36449c96c86ef1b990a761e58e9b224e4b643778c4480970ac409f829515be04fc158833316461ca411286bd0c4a05ac5a3804b15de4b5414e8b4310ca033c456899d15990a765a388b3158e2cfc91686a10ae9012e199927107460f542d481ed00960f5c080937306e505ae1d5816a834b1c640d24295844a0ac409f8a3e851712dc14386c484931ecc58f8f4084230c042b141a78b823582067d26f019d04fe12481a700361af415892d50d4608b41458211052a369c14e89f9043e07bc4a486a323ea0e8c2f0813f111a322a14ec6a315a2087c9a18af2852b1af415886a3045a084439e8da7052a487c0f78285172e49bc8808c72852b16cc58d42118d461a6435a82b1112626544cb8b39243e07a46c782111c350a2e11286a3196508b63518c3a8423178444641a78492084496a801f0d3208b4536884f034d08ee5fe884f180908b6112801b0e7a08b41d5827d0666369c4f5831f047609648f1427d97f24cd45fb422d80361af45e88c991b4e27ac64b8e6b0a864cd2108d2d50d32007c11286bd04920ac4139822d04fa08b434c86bd1b4e48cc331827f0516084213fc27f0c05084635e873d1c262d3c5de91f51cd6084213ec2251b4e09f41fc884f096e160c66585e1198109f604e8b76845b0ccc6d381ed246619841168b0d0b1209f41d5912723c64b641eb810121e909f691986631b4e1ca434c86bd04fa0a2e1fc827f896e47ca13ec74b0d7a1cf46538cc516ee17847358cb904224d8a139c699003e1af400d824b04e6213c61b85ad183d09ce00d935284971bac35a824b0aa22b7447b88fb03d1092e5ec85ad17a90926124824b25aa1a8c13985e71a7109ce2d48d448497092c00d92d5044a07ae2f3827283d325241d583d503d207ac42d91fb05be145c77442738d461ca435e876f04e609f46d58333115a4f541d0825906e109f690f89de84e71a8c1398cab163625a41d591271fde0ccc6dd92d9281225240b582df0a2e20ea139c41f0e1e) (ReplayFast.packedGroup 6 0x3e43c080a281a7124485940a588ee3eda006c4e30a4d002600d815c8007236c80540018006029406980db00020364006903f19c242840048e810676044c85788990efe205c1b590b481e3141485640a58002044c85784df215a138c06e90a8801b0024740803d00020cec08990af0c5a08dc3bb877b0efe1e0c3df88170fd2402c00690a901e2136c26f80a481e30cec08990af01e2035c86c80a30a723e04282832a801b0024740803d067608dc3bf88170eee1e0c08990af0c5a000406b84e30ee20abc86c832c8013000419d8113215e03c406b8107021e3c6481f862d001242a4271800d033206840ce8f81201604641d290ad0b8214140d28ffa801b041c78c8113215e002485484e3021e40fc316811121420cec07887710f16205c08585408013002450490aa8013041c78c808b021e40fc08890a10002044c85780f103ba42a400484db09be42b41fe8f9f04561704805819d037e00340be811d024a4a847db400d8a0e01b431687b724524c5440b87930f7221a417e81f48013044c8578507021e40fc0838f1900020cec06b87671022203c92788070f0643647c0800d001211742ce81691f6d00360838f19021e40fc86c8f8101e2035c051800d033206742e083a520150776087903f020e3c6419d8113215e03c427180490ece2044407924f253e1e0c97a84312516028c7db85871f0206641064115a01602967d390ac801b03c406b90d901462334196400380063c62000c001022642bc858862b207e043c08a8282800342c400090ab00063c6408990af0a120cec07890b503ba42840888e81014a42b426f8539001a2042052d0b503ba42840888e81022a40fc036833b022642bc10182b7014a45c215bc1dd2142045481f81c502223a0408990af0a120cec07880db0da61b5c15b90a9001a204441385390c16136c2e08f30801b0cec0064203a07e022c08990af0676001c3ba820283bb022c0368113215e142419d80f105be1f8c40688350822073c190410b8de642ca001c10b020e0a0a000c00100063c640858108800742c400080031d020444084d0a1019b0b7c85a40a59022003693188988007000c85680cd022642bc284833b01e200343ba877f104a205c29c853f09b635842e0860b0dae42d2006c33b1131000e08990af0a120cec0018811101e498c4038783001a4284085811104063c62006c33b022642bc16e82d9214e42640068f19014a42a444c8a091d0102967fd87710b8217140cc81dd2015003619d810711a23a02001c33b022642bc078853909be3c64085800d2141000608990af2162142419d80011e32041c085810921420034740903f022642bc19d80f1000502167e5900a8007019c408880d24c6001c001807a8003044c85790b10a120cec078808b00023edc03481cf106a1e5c40688290a72136c26f90ad1ac217042cd86088003044c85790b10a120cec07880db01b2034c000903f021e26fc74090a1007a01ec3bf8817001b247485940018116044c85790b10a120cec06c833d0fda001c0338001001a3a0408890a1010a42b426f80a509860ad415e82b90d6a41cc3d19098810b019c74080850da10cf619d8113215e03c43ba880d0a72138c26f90a9215a1b4425293b51d010cee08990af01b611e4247848321524234855432d9f020cae08c90ac864706847968f2a8643402c7e58fb686331264859411983320674805812d10c1044e08981190505080e44c8e808277080c22f801d219e04ea037c1ef07b601bc0d442458e1e09148f34317850e0e844b14315a4e208a41ea911b1d810c4e2b78333161a0d3c897925c85f7492492542e3987e2932144ca6d158214cc552422b8bb64d520f8c7870a1e024407a82e30f2607c4115828905f60afa187c307005a18e42f58202839b283450b81cd14250c2e2d28a0a860b40dc4f2423b8476006c50642ff811e42e2137c44905fe09bc13a8bad210242cc8dc913c85ff3a8433e8e9e85ef170430c42f59d3a358487142ef935e3e0a173c2e724650bb612382b085cf08a415842d38ca60fe43689258859f1cbc1b842b3939627943708a02826b2b2c09a421b8df61464703864d21863cc4159855704350ace1598e07059e1d043268e9104410b3e1598e070c9a430c3e3823d0a323cc404c8d63059e4d1c75c86fc859f0624168855a8567381c86185191e62193410dc5e101c101562f882cf245a0b9c10d85e5059e0b4c012805500c60acc1fc87e085d3006c1c042e78bd60b3c16990c3085a17941598e9c85c312841048b5285a706c473342cf8bde17ac33a42cda0ae1bf210dc21b0036095a09cd1150c061bf437d81190a3204e416686c10e2619443ac42cd85da339c30b875d0bca0f14828804a8273180c37d85190dfa04641e98139006e0bb467382ab078a21ca165c3bd23d10b1618082c4857727ec1478a2e821b179408642b789c646a423d42af8a0a13748cc42a58fda3fea151d22f0ff2168428986af01cd0a764db8fc90b2e3f1214acaa5075628f2148c937136909fe9ca8a8084fb097c23a90c51d2909ee888859284e70c5c0c8935084cf11d423980db11c5094e9f489fa84a342ac28990b0849723f483490710de2412a0acc1591ea1090e12189fa848b103c11483e2848729ac0ae890b016e2ba44f042418a3e1afa11dcc570d2e313a11ccc3d1f0a))))) (q (q (q (ReplayFast.packedGroup 6 0x18e246803d8daa42aa00bc121010900360048f81002e003485780091f02011408383fd022200f474081671132136c3bb92170296161c085828100c612cc220410b80123e0402290af001a041c088803d1d0222643bb921702920d1c0a585870eea4c548a582b502ce136c1fe80990a3e4cdc6b08281260e19b414185c100123e040008ebd01de06f47448f290312402a01ec00d020e0d1401e40a387fa40b46b0403da15e0034083811100123e0402290ab0146136c01e814b0f321e8498a8823021642c42cb86270b71042e1fe80091f0208ac7cf900b0b82220c794903f03920e2c853403d8146136c85790ab0a0e0034083811107fa026401e80010b0e25c432f90b302160c842cb859d0b5242c47db852111f2078c32680ef1d7a428448e86f3102220c43594321a15e00f4051810b21660adc85790ab0a0e041c08880f90a7e20449278181975a118a085c5870c4a14cc08540a3a15e42ac2838107022203e40048f81008a028c3c2878b249e1e7440b814b0a7216942318169975a42ca088c48303a242aa083d0af01f200247c08045215a137c05187850f3a052c0b4800d00123e0402290af215a137c0838e8100ae161c07c80a30f16205c28285390c4e1694858845521560fec2528dc508821d1c2f891d6820f12740b3400da15e42a406990af215200240068f80802f047c0908320801b1dc43c2879d01f2162c8188017001900f685780f900123e04022803d2152123c2c58771001a1e1400b8180807b1bac85780091f02011401e90ad09be14140b48106807b04441fd86eb215e00247c0804503a200f485886270a12041c42484db1d02358402b84a5205900f608881d1215e0d0c81f862d007a3a041a2c4a50da10d0e000907705310d0604c80091f02011444c816709b6358411585c10416402a088c6eb215e03e40048f81008a42ac2418507020e137c85683fd068240fc06e90af2156141c24186eb2162189c29f880d054604421a0c50700123e040228483020e137c85684db01f218b443488130f7e07cc3f481c5201608ac858401d811600247c08001023e073c7f48ded05ae1e9400e878321b240fa105c0091f02067c09087750eee4c543c1817d00123e040cf80010396072485890a70a42261c64f820a864717c496441f1838200247c0811f00d2068407a80450122000479583230f4a48dc8e286250f06485c3de90d90296052426d84e10b0e42a402b84a9088235ec1f690b103e21db219fc00912763e0219dc0091f02066c090833b20623a0419e90a882df00046b6851900123e043d8816f067e428467382f107090cfe0048f81024206fc3d8817d0b8204040f986250a3218a430d90b0867b0ff402b84a921810cee0048f81037e4c0485780fb25320eb485890a92552466c85585c10916236a195c1bf00123e040908fb706563a0407d87fd075a1ec4854817d065b17048cd432b80123edc7c08121233a42a48188799245e45a417ec96521550b7608092e885b3047c2d0860d01cd0b4644283ff206108e6000823905a2075e02b81d685a308e41fd8625215e00247c08e81007e03fc16891cb0a0642cc24f8f5f05710b468578e8101fe00247c0803f0c4a11e403d90b30efe205c15c850b21690ae629f82b78dda42d2157c36d257e0aba11cd0a900123e042c590b30e9229ec00290c30df62c2453a4227892a42ca021c633216100b60218236801300b42f38008834b1b5485740a188f2129474080ff014100260d28008841b467474040f189b613d40788538807b03cc44c803d0ef642c43df8c26841742643e090a083af129404341a58bd600b20b3c89901e6104a0b0c8190471057e16b80ee805b00b427c41158ff248bc22e801702cd028626d84f5215a14140b0403d820600f444c87770ef61e0c3df80a320661fa426d8114805b0284857802d02d2294c0af90ab034a0fec05090af005a189c1b290b0834b075c74080a1215e00b40af90ab21521784155836d0efe205c15781a483af00b4000917c82d3126c859415f814242bc241802d041a293a024c7cb0092138c113402da166007c05090af000217b415b8435057212940af802d08d605a43168627207e42c40ec820b26461ce45b4416995362a8c2f7813e805b42cc183802d03ae03ac85881690b363eda0afd1ad0bc2057a15cd0b3215608343a4869103ad0ade85790a90bc212ac6b090ad09ba2994155c62d0c4e40fc8ee90b084d709ac9f58aac84d71a6413541a58da242b2050c591014242b42f090a90bda057c0d291ad04664a5c78c84e114ca16b4535423394c629fa0d2c15f235a000485990c30c064f542b281d70a3a146c858819d8b2e42aa0afc6191a7642c2050c5ed000214642b085650b22161c2f084d10b62358401b803507da102c85585ef014216742cb8fb7254242c2050d0a9252e3c6402490ab08f2146404c90b309620b4411981a5207e03d420290b122864bcc0f1900b214e3edc0ce841702be02841c182b505561b02119c6eb0d6a007c855800101de0b5c85a8bad0a2a4fe2106c59d0b2e3edc95190b084074fec2dd41f589161674973889883bb122485941d7950a15c454541b58466021a0d2c01b036a2e0c10391cf02ba075c2f68b191961049607b8280823306dc81f4113993e0a0a088c61f1f6d043e30f903e821735d43a48998820f) (ReplayFast.packedGroup 6 0x208485486e307f61294296404988f2123c24190a90a5e42aa021c0070002079465a88ce801b00247c081a1001900be4038ffb0b821ac430c402180123e0408e811f0149007607385a10f56200c3c440198bd602ca003c01d1e320084028802f000e42a427a84a50145001e0218199005e100c28f80072016006485881cb00123e04090801d1e3240c43cc922f262a4c140be8fb70b82134427890af076e043a021c02f003a3c640108051003242c4003900b00123e0400080b309e213d42f690af2152123c313858b008616e42df859b0e7a08e47db8135235e066c81f40438c4e14242478051000202cc26d80091f02048440e881b103e485c917881120624c1429c819b1f6e041481f8179214100be00c90b12156165c8598bad0d222a12010c0192162007478c84b71d0200bc06a80fd01f642bc850903f09e2042c07b90ab091606dc2cb80091f02214c02590a90b16080c44240198032007427b8f18803314840048f81000e402c090801d1e32000406e90a9003202dc05a9023033200947409031075a13443cc80bf0b82442200cc0091f020374854804d0a42001c8058121011a007478c8001056a0064012805100b6134447c8e8120e6170435a8067092e236c81f829905ae0a7c84c8213052e1f64931876906da01ec1f790af021642aa00cc0dd2152007478c80010166066408c80091f02001c805812120621e740df83b7215e010c0f1832a800f007478c8099000201248578007216214842ed81df01de3cf416b90a9091e00640cc91430326008401a8137016602c43ef87b309b60ad417890b52142142c1314019809242bc00e8f19000e42c429085db1e7a42a424780091f02162c02681df0002026407780bb1f6e047c81887990f4249ac3fc87f725ea42ac6b0890109b6108c00c80bd124a06b481f862d064902f635a82d707060a9c14d90988177001c858808582664a82003c049215e007478c84b700123e0431380d5017602f40d6903f038a021408181f30f7a1ee43e19237103e205c9828fb703b604cc00390a909ea04448b881070132030c26940078206189c0e281f30f86205c3de881f0f3a1ee404c84b700123e04000848f206245c4005800f020e057c00340bd8176007478c84b7009242bc06a80091f0206e427a90a90bda162c4e840bb803a3c6425b8049215e0354313850900123e040cc81b909b613d4854804d0b16123c05d853910224a7c40f842900be16fa05dc049215e007478c8199096e03540dc84f52152123c0048f81009a136c93b86270a1205c405e80bb0206041481f90a102920b249418fb7213241cc2cd821302ee15a42e740d59d0203fc01740498baa0122061c0512046196c01c40858c5200247c083ed07fa100c85490ab0b1611f42cb80c28093000400e8f19009242c4278851900123e0493f8f3d1ac213440d690a921560fb481f858b08fa1012024c4f10bb6077c11582db006a009432c92030f9e02d200ec0091f020004022801d207e03d40d08125001a42c4024900b0bb6077c8cd8d6d2152162c0428fb726e6189410c40858bb61464191819709aa0a9c4354049803a40fc09290b100123e040d0800d024206fc19581e300861e74818833b21521eec8cd922501a9010e3de816e803b02640048f81003a3a0407980492156122c44c80432016067c1d6820b001a0cb48544043803a12dc08990b10bb6085c25b801d022642c42ed8e81009242ac245852101e642bc0068199252246c40218fb6809312dc00e81132162076400082990a423a0404c80090806012480585db1202021400681990f5a06440c98021026e0a9c637813a810b18d410c4049880600247c0819f03a20d0200ec04908061f5c02483452152147c0048f81215e00342718199033e402c0a48fb7003a42c478b85db0bd246c200ec0f90a12166c00e4049a1560124854833d215e120c0b34049a156021408b8fb70b3a00247c0858b08fa01240c090b2822f00040ea81b4810b42ac0048f8108f2059c292833d215242cc2c581811f6e045c85888850ff6485c84e8084822f18d408b91af0e9217bc53d800503ee430c53a4181a15600247c081e70b3a06040c48bad08c106262c587ff0fe218bc2dc4181a60a471c4424167a15600247c090af001a03e40cc819f201605247db80430ed642c43138166808700247c086250086059e2ce811f0a0e073c15189c705b2203440d853f259a16f20a4c1d3235e04cc9e64125896e044c0048f8101ea07140d08629001a07cc19e87bd2152493c44282fc82273a04079802e821713c436884a71d0203f409290a0805f00bc85641078ff2189c856851f215642d42cb86ed137a1a1439f85bc805f00bc74090af093a00247c0803f00f61dfc40b86270a120ae4859400380123e040ea81db000640fa017c5f500123e04740803f0002146401784ef0ac211e403d87750ff248bc40293051f6e041c41590ab04a242cc2cb8180820f1464000856500123e04854858b110a42ac99b8d610bc2041c81f862914e5041e35a86eb0132000486782d7216a145c372874d0226429a017c0091f023a04017854d09da17b485484970b162932017c0091f023a0401f92e10eea1fe401790a9110a119c855402f9d02466c48285e1005e155c070864d087d00be0048f81007e000401790b3094642ac2cb8ad92169)) (q (ReplayFast.packedGroup 6 0xfd428687fb0ffe201c8e284c301ce1f9c9f686b52162402c85388cf061a14ac1ca8755010500360048f811f6e047c00390ad21561434001903f0002136c00690af002e42a42708f19012600b446b801d2162147431a844d0aca46c40868b62805b00247c0811f000e42b42868003207e01440dc88010332402c0e3847d0b3a40c408a8798802f3edc00690af09b642ac001903f0002005c78c802d1d0212a402190b1039e00f2021c6351af500f62ce80091f02001c8568ded0f56200c0ee92bc805b001c0fa90ac802f00348578003207e06dc429400d89b6001c8568003207e137c26e8f192152002e0db88328007000c0068f19005a002c03380168017002c00190af0c56040c00390ad0a1e07140488043268a0664001800d1e3200f485480011349010e85a82df2142000c0068f19007a42a402e82e5213213fc83a403d805a000c0068f19001642bc3158007215a143c0e280091f020fc426e82af1d02034c00d804d020614e44088813253e1efc21181f3028a06645ab8be8805b002c00190af0c56040c00390ad0a1e00247c08479005a42a402683f109ba14e4408929f250900b601e90ab08f2000c0068f19001642bc31581c500123e0400084a51d020124050802c807b11e4001800d1e32002c857862b0206071400390ad00020fd401e90a90b2e038c3ff924f0f7e20440329300807b001c85683f50016000c857862b0206143c26e85391022016c92780e2805b066422c40198032474a00bcf5b1d01000e0018007215a00f4854800b0a1e071404880091f0200b47408017201601147e58042808b001c8568091007a42a4005850f038a000c0168e8100123e042c583f108f2129c20290aa802f04840cd85c520623994441400380063a040058017008a000402d86cd2155016e2cb800a808b129c0ce400381820b5c01e90a9000e42b4005850f008a016c00190ab02d20fca001c47900123e04000851b21664c1400f8fb7000603ba02dc03d00c5000e00390ad03b644ac0014017818200f485480171d02016c18c8a4e80c742a400580091f0218a42c5849714a6179c526405b80123e0401e90a9009a002c23c807b0ef61fc43149016802f016c7db80091f02005c031909905ca42d2031c05b1f6e033485082d7007a42a400580091f02025c85a82eb214e078442190ab05a200247c081990342501c78c405b81960b5c00390ad007a42a41f880091f020134005850f038a024408f8f2b26561e9440380451d0207c478c810900a2083c00390ad04ea41cc1099099059241d415684db0d6a130a022d1c50ef60cfa01ec03d233a3a0403190b2807b011402d900b012a00f40ed820d000e42b4005850f038a00247c0800100ce00fc07d807b0eea1dec3fc87ed02ca1efc16b81f301de146c85a90ab07ea4af49db85f70db6131a01ec00b00123e047db919d1d0200fc07d807b0eea0a8c01e405b8016001c85680091f02171446d820c809300fc11b926522e501160048f81033206844298f188017001c856800b0a2242d2021c0091f02162c00390ad1f6e047c7ad805b1e31005611390a8801742d402190a7038642c400390ad012200247c082eb001642a400a8f19008a03d40d0800d009201a495490ab00da0fd44d8845b04de1ee416e90a080d3019c0344049802a3c64006800b215242c495481dd2155005600590a92162000400a8479009242bc28e84fb0101005602190a705d6070c00390ad012200247c080151d02019c01f80fb00d3482c11b4015801642a402190a705d642c40008015215601b403490af0a3a13ec25480818c621582034c1c3000e42b40488001020618b48689345102e01960cc80f108b10056252852e8017010c85382eb0386001c856809100123e042c5802d1d020054034800b00da3edc855805b1e32089c03284db09ba06e485785ef094e24fa032c007215a0fc40048f81009a108c3f787f50fda1e7c260814b0b8206640cd92c92015016e2708080802b089c00390ad0122010c85381c305d600b474090b1002a040c07a8101215e3c6485090b300b61fbc3fc847f2156129c25d405b800e42b41f880091f02162c02684270846198c26d80f720e5005600390ad0122070c175802d1d020fc40048f810b160134929929b08b61e7494f92570f72108c26d84e11e3201440dc902303320ad416e90312142005483a8065213100b6033849701f6482c0164043a16200040f280430a3a32d484c805b215202647408067092e03ec0169263216a0bfc0df81c1201602147db4099813242d2051c121201502660048f8100b642a402690b103ca0004021851d196a42640f38007215a0b9404c8c8d012a024c80581bb11823c6442384e10d290266850909905ca001c85686b7215242cc24a86ef013242ac25386fd14b5026623f867d1acd016e85881e50002010c28e8cb52132001c85692a921560fd4859801f0912323485a88cf214a2eb48508fd90dde359a021c007215a00247c08001215e0034081862d1e3242d40218e81007e0abc24e8237109242a43ba877f0de201749358817214203c405a907501ee0ad484c907304260192021d0af2162003478c90b50092040c31680432156001c85683f521661bb47ec924f102221a2021c001012642d40f28007215a148c02180ef196a0b5c178909921421f8c3788815046a) (q (ReplayFast.packedGroup 6 0x145c0e28fac807f00fc3e3407f9eda106c31d81aa80f70c6c3ad8247266101b65ff828b269d01a6118927080cf0ed437b40638bde2cc2028c5e10d6a2a5c0329184809b006c0f6801c8057178c0154045803600760228a151356006600e8019271e282a00cc5e70031007600c801d0286285200ec01900c6284c50b823f141a3ddc0268019047e17a4028401980c6285c00c8a0300ce283400e8a1500fe01a2033c0191406018c509806d010201ec7bb8a150562009c11482470bd6103c03389e4810327fc0318a13142e0eac18289ff142e018c50991a71f32283a036c0631426285c0368a0f0d9e02044ff8bf113ca091c8e882b10e261d0450a4081942e01b4507872b1eee1cfc50a407b940a282c7bb8f8480db285c03689ff222e0f2c50a406da34e27940318a130602449c50b406793960acc379896e80c7018c03380198bd20062033c06300ce01b403f801880cf01ec031ca170bda280c0408063142a0074506801f2711018e11f8a0d00fe018c033408189b64e3c505801f141a007450a807f9eee014203dca15003a2834036c01f003101a65098a0b0a66197c3a581cd141e019c88b83ab13fd019e503872d0e964ea43a94063803a28541d58f7713fd013600e8a150e964ea44ba804c80a32834501878f141e01442f38a050252284c2ab874922720c3a028c78f141e28345018773140101363c78a0e808b24349c4401f8bbe007a020d14f1faa3a9c79c81f5228d007e034878f0bce01a403d867100da48b42f485c300a201049b38085008a007c39e80631c92197c375801b00ce01fc04086ab105a1fe4026848d1cba397c8a68e508103114c026407f949e123472e8e570d02020a028c07b0ce2170c916806900da018c2f4804126ce01443c78045003e293c2468233150a1a047434051803e014422980690f1e006c0404051a45a006c2f582e2809b294452c8a4b0b2e4f22022c01f089217a4020806d26ce01a49168e4900a218943c780930bce0114042804d012e01fc04a9174812f114c5588a9314d24f2425f80958b423f9a026c04d149d02168f08778809b08cc5428a8722ea418c7f38451038a4d6c16c4045a3c24d9c7d187791eb208ca00fc5e9008201b49b3806900c648b4724801f0f1e1b9c8b385e723c201fc11987790099007e034878f003e01a403d8671045201b4031922d1c9217a402880410dce024c2f3808523c24e6c00d86391c8e1d042a585eb134a1c5c171804502b6065413982c70df9024e00d80678bd6019a042d22d0dce17a4020806d26ce39242f38f9b1f3a47843bc8f550b3608ca041cdd31b6612fc6a140818bd6112a03fca5114b212fc525407ba3ca01a2036c06923ca19ba034d22d12b5019e2f3815c80cb055c55d4063a45a17a421e86710cee193c02b85e70881016e3a487631e6d014631b86fa809b263c9dd848b0093166c8b740418bd20102022d2331395010e53593b113c101069168e9d0c9a19bc2f380e0807f0b3467d403d8066063201bcbad101500be4858d98805b009c39f40218346430a00cc019140d007602f85ef1c8100661858a04802f00dc0128256802b4ffc11d400d84523e0a005c5e90bd6012a004c28f0d75001e86a917b0d0e45aa001d0d70d0245b2000c003207e002426d80012152003400a84a3215e001c85684df00163c62004c0171d02005423c80091f0200fc00680012152128c85780ff00f61dfc40b8007215a141485982b70a75000600a847900123e0400b8e81007e0a840048f810b16005c7408007215a0fc400a803f08f242cc0209073000640fc00087c5242e108c26d84e11e324d340cc81ad014640c200ac003207e000401690af002a006485881d90c6a14041024015803a005200cc0091f02005c740803f00fe293c00390ad0a1e006400e90a907e21dd43f684c10c0e37f200cc02d215e003401091cb004a00748548007215a000426d84e100323c62016c007215a007485480171d02124c1b682af0eea1ddc31287ed005e1ac47fd89812161008600e90a9002e3a040068007215a146c29190af2162124c1b682af149e1dd42fb82a4803b00341fd801d23963094001903f0042187c00685232162005c74086d5215e03fc85a85030cf200247c0803f000e42b40488fb7039e00f401690a105be4aba01ec1cf002e3a0407f90b500ce001c856809100123e0484c88cf05fe0b949318f21253636d441088070dd21b8c3038531098900b6006852321623edc0e780171d0203fc85a80eb01da019c001903f000e42b4048802d0eea498c98a825d214e0f8423883c718c2402a016c0171d0203fc0048f81007e4b8200ec00d034a42cc00b8e81093e293a00bc00d0002075c00b90af001a001c85680091f0242a402683f1091e13742c5842310121fbc3fa85c10fda1fc445086b5216600142df86250555005e00686d5001a129c28d8003207e005c7db81d50a51005e00b80091f0242a42c58007215a0fc4026800d094e146c001903f000242cc3a4801f092a007478c84e108461fbc3fa922f0f3e4c1484e90b12016076422b87c9035e174200ec1b9003617b467e80052186017c5804017801217bc7c090a90b1600342538007215a3d6c78c84e10be22982006c003207e187c8558fb70b3a001c85690ab1f6e003400b83f50a1a05a4232401780123e0408f8007215a) (ReplayFast.packedGroup 6 0x6c55f8aad016a3e0c2b3822904a629ec2f7821e818f01cc046808b00ea014455f80cb155a031c3298d610f8e05b406f8229050e46044fd40cb8ca6006c00e8073011a014455f808b00ea0f4432f80c71ac2037c4fd82530193215418b9180818f000433c801b003a3a140408ac280a3022c03a8073011a006c00e805107f249bc6b089fb018e369c55640c792ee466c9684051956a022c03a801b003a01449a58e6a80a3014404680c7000227ec00d801d14d601cc1e8888b155a094c3b98af706960d4452e8415083e108419c83370ec229ec3cc85e7029617bc0d98bc90c322a8c04f81ef040e3c3a063c9fb14d619343e3866f0452103c67d806d00aa2782028c01b003a0234039808b00ea053402892328117006c00e808b24e2094c1149342811b023403f85f1015201cc54b891513c103162f6890a811b17c404680918bda29ea046c9e1003600740468aad131227ec904824923cd023600d801d028a0912045c01b01260072044d1a71569014611487c704a500460288a8a801f0b84004400181221ca439f800102fe08a4007808d01c233fc91980ca8003003c00080910e521cfc34e88810d460234070926f11b1003e045883f00030384048808b07a21cf4394873f01120eac96c8fef001e19e433f80cd19f614f41748000801f038435a8011001e032406280c70dc620e491b926725fe0ec41b740cd81221ca439f895f0cfe461c066408981221ca439f80e1011222044af86a101a603544d680d114aa1bf4916831f0271035604680e119fe007c06a80e10122037400d86fb0272153c47740d585ce0242069c091011222044af801b134e0b9c50940898122038404489c100364f54509808f84b207aa044c0e101220234044926f109e239c06e8da705ce26b2046c0910116023404787290e7e249c07080d307aa0e8406a8921115a00fc440895f122d0356048808b011a023c394873f124e03841e8869d05262202069c0e10116024417c86fd12420c0435188c31a02245a047c08b011e455a046c0d3011a023c1c6808a81a7024439e8074819b006c47f408b812203340fb887b0122034c39f80cd003607dc173808b11fd034e3948090811702440bf8229048e022c45f402ba53a00aa066c0d3012203341738930819b024439480cd071e24e2066c0d5019a17ac44e40e18d7a024206ac091125e033444e85ef0b6624aa045c08b011e0b0a066c09103320334497801f00be24c2066c0910b5a24b2065c01b117d024606a809101c2033406588ab115e461445340cb81962164066860510e903362f3801b01aa212c066886681c30114065808d0116038c07085e10fb624aa070c0e30c0a0382071c0d5109503862ef887481bb006c48740d58bca17bc046809110de14dc43340d3803623aa066c08d01161f6c00e40cb9eee223a061c1750429030609f85ef00361cf46d38160817f1cfc91993fe814f192c05340bd83f20fa205dcfff184a1282019c033029e04bc0c340b7850a4f8c6d140b584d62acc55386a3156902c64e489e703de27ca051c70d0cd1021e5ce86bc80ff01d403f8f77143101fe510807f144a028c6108a3080ff01d47bb807f010e48b4516408780ea1e3c51480a314623e6450c407f8bd2287400480b5144e106c058801b003a021c03a936900f601fc51640b5801202c450e80a31462021c00f864d145a14c437a8a29258e06aa058ca1d014628c40438a2b0162289c00f8a2d0d96171a058c0870836264a052c5ab0011028e4d58074810f01d40438a2113561d24518837f00264c642f08a22810f006c00e80871456287c510856d00ea1e3c51486411821021e0518a27143e021c5168a21014a002491685a51449029603a84790d360b4c51440878146289c34b808700e9028e00d80a280eb28bc00d801d00ea289c5108727010901d65178a21003601d439385df144615cc00e83330e22098496a40878f1e28a203dc00900f60d1c2f485eb0bce177c20e889713da49744f8407b8bce17ac32f8009166e01ec21f831f0e0615743c7827d16a63d6c184808680f70c7c91840098036002452c807b14aa028e3e38229014348cc00e407b80360074919807b14b6006c00e8231013a27a203dc04500f62974072934b00f60ac452e407b81420dfc88b8a57014627a403d831b05de2952051c0a1222e295c599801d00122964385817314a9028651986b114be02847cc8a56814328cc00d801d0d62297c0508a551b4e27a489382f900122964051934b1e81028e33c8a33003600743588a5f0756449c1998009143648cc694883d059d0286004817314b1002605080091356297a004c009146602c405280a3001228cc96c86d90dfa432452b40a58146006c00e80a10e861c4c9a5867080130284051801b003a47fc1bf911700f61c5c39a8a5713d2297c52786410db20ccc0048a1b014a00dc862825f184a1b4413391372276449489a8ea10bfe0aba052c2590a7a34fc16740a381421ac452a8a5f014602941bf9117166e295c52d872b0d2e232a052c6b114be28cc05280b19336296a052c09d0147295400d801d1b4e27a2050c6b50d7a2972040c3ab224e0f5c18180808133063c0d8402b805639ea04bc61302a1025638982a8810b48cc11480848127270c3e3408582fe1cfa041c14523ce1724387408186664b647f7923323c6)))) (q (q (ReplayFast.packedGroup 6 0x1c0578b0525aa001c39c8735245a02da01cc735002100c602a8cff007d001e39a82208007000c003402380d20bb435e80690046193435f84f3218601a2011c02300d2019c15880310d7a193435f8409043a03a467d4031a21e008e03480230e7a00e401880350bce0bcc2d34039807201a4158807500de33ec35e406f80d201cc158806720a2399c1df806e80eb0ef49c34039930a01a4158824d047a008c0fd9245040207fc3898067003619bc2f3842d02ba00e41de91a10eb900e61608193219a00e2039c5e90047008c03486bd0e2e476c0aa8e9c804701a415886bd00ce008c67d406983ee01a435c406f812a1d72034c5eb00d201bc35e8073009608a412a8729003602fa039c5e900d101be1d481f7162a1ac2034c1f70d71019e2f085df0429018e1488a8500c6255a001c0030cfe19f486340658dfa1d647258756809f4b647f7851707560ccc1ea83d72466478c08081c5009d018e2be80ac80ab015474e929d218610ec2f0831c80ab006c67d80630f8e01540ae40639d3a4a7474e864d28221f1c33786fb00c600fc37e8e8909da14640a987a703c2086a031c66f23361bea000c001010100ee000803a80b3000498e40518002049a027c0011f5900b6000883a805726e467140298b2a046a005c74b13562a62002c005152a2a64002800b00521ac44d58df3005617b46a686fd003630c417c831f175608c43708062805719cc9858329005500a60148a51003e01443a0802a805300b459b804f280616643c8885700b200a419480bc80b3016411f801080b301643c8801b159247fc1214059803e014638987351d2219ca027c01f013210642f98b65221d00b69008d128017002c016804f00a237a42d68db6809f1ac400d804f00b223d4615884f00ca30b202cc04f00b231ec00f80a718fa0196392803f03050166916804f24e208a4158804b1bc616cc2f78d7c809f48b4061402d805a0162005c00b009e0166358841903d237c2027c00b005b013c52d92cb1bee1c94219802c809f17c4027891b00b1013e00f89431a1a213c2d98d1119e61c9421d802c8017002c358804f0d7a2a5400f8138809f013c5d48df1018201466db85a90bce360a027c6bd009b48b409c400b829a1af2002c04f00a20bb454c804f00a200140058a9927ae1af406780648017030c6f185ad1b61001600582ed0d624b5400286a30d3a08b46f7400b80ce013400585eb0bce08a49388aed23ce31c2033c2cb0d79014654c89ab152d013e54c89ab009e00ac54c804d13e2214435e82e725aa1a746f7808f27a900ae0158cbe809f2a6402689ab009e0b9c008404f80a237cc54c92d5000a1a740278dee80cb37bc34e92d480a307dc6d38baa809f1ce49ea87591fee0ef43da404d803626ac6188be7009a006c00286a30d3a30ac61692cb0e720bd2026c9ab003630c402687271831013600d89ab0e7e30c2017ca8f0b4a29fa008c043154601340178abb00220884021c5e70bd6278400d806f003900be0278aad00360074017809300fd00be0158a47005e17ac356402f8056291c032804f155a014400d8cff030a35cc0268a6b008621fc5c1802f173a179c00483cf2652393c24b84ea80cb013c556801b003a2b0c03285eb0bbe179c54b8a7b12160c4a032caa300ca27840278aad009a29ac0288abf19fe1f1c4fd804304524db403c82c280cb2a8c561804f155a19342f28a9705f6019a027c02b148e006c00e865f009e2b0c032806900ea0ef41118253246501a603289e11516006c00e806900df487c53d40698bce17845519243152d019632f80510be229ac0328ab5016a159c033c5ef14f50196032802b148e013c561889113461ce43ac81fd00ee3562032c04f158600ac5238051157e224403289fb0bde29ec2f88a6b083e019c9368ab480cf01f439c8131111a02ac30a40658036369c00e404f8002014455f874b0cbe00ac00d801d111601943298ab5016a013c4ba921b0dea0994033406580ca05ac03f40658036197c0158a4700ca08a4907825280cb006c050405180563b0c523402b80e62a5c0288abb00562ab431f801b003a5054545402b805601bc55f801f00ca29ac3ca9275159d01960398a9700de2afc00f8aa300a22aec25f9185151500ae0378abf00a201cc00d83d113f6020c535806500d202244f08043269e139c20785250116007c0158aa30776081c1a481a901723f8c485408b93f6006c1298ae30dc10226034805118a501a602880730106019455d801b003a01fc15d806924e244c455682291fea2ad2041c051157627ec00d801d0106314c03f8335015243da041c01b003a022455689e101060242044c05113f6006c00e806918a627844c4809080d327ec00d801d00d201fa037c04d00de2ab43758051157601cc54b8a6b00ca484c43886c9156a2a2c3d789a2809b013400d808c80df006c00e808b011217c44f0808d06a208a403785e9154502362f880c48113022c0288abb00e601944ac80888117014455d808b00fe0aec8ab408b93f60c04375801b003a0f440458a6b011a215418b82be811b014455d82291fea12b455a80090d921a7c5f8408b93f6014455d8073152e12fc4ac8ab51cfa006c00e86eb07a20322028c01b003a0f44046808b00ea014455f80c701961f1c114834b066233fc4fd88551f4a4602065cab514d6) (ReplayFast.packedGroup 6 0x1fc16a8d8b0452028c5544053955e49b4560404da24e012651c8a3d164e2912021cab7009e290201ec1b924a900e600385ef0bda006c01e815900721d0439b826d009500f63a480068073001c13b87410e6e012a012c007047e016c2af400f800e0094007878f086e164c02987e0801f00e42c98053001d00e62f385ed00ba00e4184855e8073015c01bc0070e821cdc026400f800e0094030878f001d00a60098040802f15b4396871080232a143038554801b3ddc0034009800e1e3c00385e7081e00240068011002e00a401b801b1eee00e42a785250bde00747bb85ff146a2734275862f034207b201cca3d006f006c01ac015003900a601085e7154a17bc00b8f770042179c292938b1af200fa00bc0210bce2a145468a811eee28e41d58929007d00460048f770bce016c0108010801b002402d80210bce3b0c006801195062abc51f8c21153500360088a85014a2a72004c5e7001218742f68f771356058c74183cd025649140068a4507562b02006c2911511002637585e7002e0034004855f08762a9a00bc6eb0bce149420785ed086a058c74189ab1eee0f3400b8697006a33647098d650036314401480370ad6321c940910125fa25fc275813d03ce05c404d8b4e805338b40148836806f33642f791e9169e2ef4118809f058900d634b89ab0dd63ddc2f681631d060f3439780350d9600e464d8cc519a600dc2b585ef23d22bec6848b76806f00dc3a940399fde00de5428607007d00d634b92d91eee331469b8a38802f26ac7bb8017006a330c6688ccd164e28e201ac9ab006a013c710403593563e645574017802e006c01c8f99188100263528008806700f40194029897e00fa002c00504f21d22002d19d0036016c01087410e923ddc13d85e10e2e09dc13887e507b2014c3c68f610bda179c2f78e790a9200d409684d1000a0e841cc8012800b081c0108619000a012412780710b3a3eca002c619000a0a740148043006e017c844908b0b8a401202fc207057a198c42f8f0a8087081c30c80b10086416a024c05f0d02165c2ce8fec8053451c7ef80290091017e2cb8fcc80b3165c2cd8fe080ab12ac2678008809b02ec004404b8fc2003a010c9ab000d004634d8008800f001c008401fa05645542e2914e800f001c2f380070042021c00f86b8800f09a40038723010a0112003c0071c75010e0028d7f0bf6257201fc5e1000900de84282bd1e7500c64ec866513b500be2f28004805b177c00240278792018c188818b0ad617dc7f840218bce3642006c69f0011002e629807e800b00142f78a71000a17ac0174005803600b400e8a3b004e0014021800d1522016c0058a94801b006c00e8da7001a2a5400d801d004e001402189f11c7a01ea006c01b005a007451d8027000a010c005c00b00022a62002c00500162a640068d3b1fdd0056010804e800b00b40028cb7197e1af401f802d0b66005451b4005800a37ac35e80051bd6192401880090b5e36ba018cb9d007d0016008803f0d7a001400acb9d26f9001600286bd002a16cc5884015806216cc99791f4800b2a54002800d805a28ea002ca8f001a006c00a8bcb18321df42d58004802b2a3c0008a99000a16dc4d58014801b2a3c4ea800d005a28ec0f791f507420eac54c8005152a46dc29a84b8801b003401689d50d7a32fc6f581ef1292001400ac5ab1b710036016801b13aa00346ff801514250036016801b001a2f5c65f801585ce0052006c00d0756009c8fa8dea801b00140168045006e00546f98deb0d4a14d437c82f906022eac9378f41001a2ad201bc2e71bd607bc67f8fb91755009e013803e805b00dc016803f80be2a4201bc027005b3ddc008402785ce011200ac01500be28fa00bc01b17b50056394802d004e005439f805f0d3a1a840688aaa802b009c00386bd0096005400b91150bce31ac03286fd0e263ae200bc02d00be1ca49f5873e802b012c114873d003600b433c801725aa48cc00a40178096009c00d8017005a19e435e804d0ec6170c37d8209006d009e013805f007e009c02f8058805b009c02f802d00aa01666e885a90bda367202ac05f004e00b401fc04b0452006c9198c488073006c624402d804e001c02f85e7150616b458740278e521cfc74d91270756009c02f8aaa804f1bbc42d4023874e0c52010c72b0c7a3c7496c81ed075636ec7f783d7224e048c36f86dd0b3e00b2000cf990001007e05780c2800f08542f585e9000e089435e802325aa006c00f8a130c9a012c11480270d3a00842078b6117fa01b4570402380be012c114801b00462d7c5ed8adf17f61b8417c83010dfa284a003c5df000e1af401c875910c644543ab8613012e17a443580d9196900e617680230e7a1af406780b525a9001e01c800700aa006c01f87390e42016400f8a13224639ba02cc039007e1ce47378039000e015439c87210e7e006c9ff86a1245a1ac202ac039007e001c2ef87390e421d2c2da85a9000a2a142b785a91e3a0ccc96a81ed0c86191433d81470282016201fc0070bbe006c39a873900aa2ad46c28c151aee00fc6d28641282900fe01f873500aa006c0b98c1480ab0154003803f003e006c39c872100461af415882290e7e33ec14383270d3a48cc5094055807e1c4c8e8403f800e177c00d87350e721c8401f8ab51b2e305493e8d9a807f)) (q (ReplayFast.packedGroup 5 0x3451f4031801a2732014c00d1489009e0068a3c804b00345214023801a292200fc00d19b5004e0068a40802300344f3400f801a2dea004c78f000d001600389ab000a006c60b833309fa0d32002c00d000e28dc002805b008a005453a40058036007453c800d000228da001c0071eee17b42f385ef007e1d243a089ab0e2a1c8439b82f7040e001400780030a4a00942bc80090022004c00f86070bee332c7dc8bb2803f41b482486ef20dd004e0038f77158223246bc8cc6802328e454280111292377a008c0110d9e37445d28d491b8e1a5c1084011a0e2413434b80468013217c478807101624e2c00486970d9e2fc451c4003800e1d0438a87490bde00140078f770bce1cdc3908713135600fc2f68003006e12cc18380ed01b609041978011001209fa008c0071eee081c4d582f704962a2491f801115410026478807127161b3c0044011800e3ddc10385f720ce1d3c1444003800e1d042f780051eee179c103803f13560bdc39b87170006491c14680108007001c3a085ef000a3ddc2f38207007e26ac17b873700060f24008c01114722a141889053006100460038f7713560f242f785e7040e00fc17b80110026414a008c18b0045000e00387410e2a17b42f385ef007e1c5c39b87130e9226a4138801f1ca6006c007800304f601547b081a70d7e00ca001c0070e821c542f685e70bde00fc38b8737000a1c4c3a489a904e2007c729801b1356103c2158a9f000605c401385730b9601640084027800e26ac17b8a8500523fc2001c0070e8200147bb85e7007e26ac17b87371a0a0e840138a39150a000c7f886270063371c7cc8dc28053014c2fd8a80804f001c3a085ef1356179c7bb803f05ee1cdc01185f71fe2010c00e4023a6324e2c1eb8cca803f001c4d582f71eee099c9d18055088605ec06b8c39277a0e640134005800a1bea004cbb52715001600387410e6e17b42f78023170a016c7bb85e7040e00fc4d582f70e2e006c0148005081e16448ce8009065a007c146803100723d6401e81a12716181c7a4403da0ba165c836403994722a3413f8948800b001c00d802300b61d0439b85ef02b2012c002801d13de369c5414029800e1b5428d81592375008e00385ef0e821c540078748803f001c4d58f77003d003e0078039000e179c00d803f0bda103c3a087170e261cdc8e880230daa4674429832d0012027401e401f879200a47e58013003d00f600389ab05ee3ddc0b18e83079a4914014801d00820e5c02182950a7a3fc42fd80528047001c3a0871323a21cdc38b89ab1eee006c8c9803d006e12cc18380db048202cc00e804300a60124026802305f2) (q (ReplayFast.packedGroup 4 0x15cc017400d80422a3400a803c801700840038aaf0066003496c4007800e000600d80210002002c0018a8d14fa15b400e8333246608a43e38abd1162002455b400b8036002c00c80211582002c000801b003a05cc1d58ab921f6013a005c0010042008c0058d01004a003c013803d0006169401c400f8bd200f4007802c8017006c01080230002007400180110072487c919803104521f1c01288a30015003e98d80368003003c2f5802100022a940018a7d0b4a2a32000c01b003a003c00f8001000600e42f580270b4a00f200fc021003600745608aab002a00a200cc0010039003e002801b003a0084007803113c600044ef400f8036487c00e400580060012006c00d00361d2c00c400d803e0034343872b00561d341b4800f0b4600f2015c01f06661cac1b9803d0056167c3a9402b805618f4586401f802a00aa006c33323c60ccc395800d06e1003e00180390ada00f2006c03b0db21b3c3a5800d013a0042006c3a1003e003c8f4800c8077369c015c02b006600ac3678007005100ae1d583d500561cac36e8b9b246608bc035868304b636ec199871103da0eac1eb81c100a200ea015c6d90d9e00ac003809d13e900ae55c8aab1a0227e2003c05b000d0036006802a807f01ec003403d801a28e201cc00d146d00de0068a348067) (ReplayFast.packedGroup 2 0x6c0038009004200045538005006a000a002c001156d000e0008009002500060058005003a369c000803f000619d2002c00b003a0034005863d003a0ccc00285a5002e0004010801d154a38f46d389fc800b000c0058021003a29f431e8005161a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35709 : (runProg 6 (evenMask 217) (s35709,get4 s35709 0) p35709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h44 h46 h54 h58 h61 h64 h76 h84 h91 h107 h110 h116 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,Z7309,(R u1 Z3 1)⟩,⟨Z804,(R (R Z4787 u12 12) u76 76),Z804,Z804⟩,⟨(R u65 Z1695 65),Z5370,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2408,Z5836,Z2408,Z2408⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4031 u12 12) u76 76),(R (R Z7529 u28 28) u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z4869 u12 12) u76 76) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1822,Z5574,Z1822,Z1822⟩,⟨Z2623,(R Z6808 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z342 7),Z4292,(R Z7677 u119 119),(R u7 Z342 7)⟩,⟨Z1197,Z4996,Z1197,Z1197⟩,⟨(R Z1973 u118 118),(R Z5673 u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2929 u116 116) u119 119) u128 128),Z6925,(R (R (R Z2929 u116 116) u119 119) u128 128),(R (R (R Z2929 u116 116) u119 119) u128 128)⟩⟩,⟨⟨Z625,Z4636,Z625,Z625⟩,⟨(R (R Z1443 u76 76) u91 91),Z5248,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u121 Z2126 121),Z5764,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3729,(R Z7356 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1731,(R Z5386 u107 107),Z1731,Z1731⟩,⟨(R Z2452 u107 107),Z5856,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨Z268,Z4076,(R Z7578 u28 28),Z268⟩,⟨Z1054,(R (R Z4886 u12 12) u76 76),Z1054,Z1054⟩,⟨(R u44 Z1838 44),Z5609,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2674,(R (R Z6847 u28 28) u119 119),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z392 1),Z4411,(R Z7742 u28 28),(R u1 Z392 1)⟩,⟨Z1222,(R Z5022 u107 107),Z1222,Z1222⟩,⟨(R u71 Z2018 71),Z5694,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z6972 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z663,Z4668,Z663,Z663⟩,⟨Z1553,(R Z5281 u107 107),Z1553,Z1553⟩,⟨Z2207,Z5780,Z2207,Z2207⟩,⟨Z3420,Z7158,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,Z7417,(R u1 Z38 1)⟩,⟨Z899,(R (R Z4833 u12 12) u76 76),Z899,Z899⟩,⟨Z1760,Z5403,Z1760,Z1760⟩,⟨(R u57 Z2518 57),Z6717,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4192,Z7605,(R u7 Z305 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z4902 u12 12) u76 76),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1893,Z5631,Z1893,Z1893⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z6872 u116 116),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z450,Z4474,Z7770,Z450⟩,⟨(R u121 Z1271 121),Z5043,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2056,(R Z5719 u107 107),Z2056,Z2056⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z7020 u116 116),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4727,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1589,Z5309,Z1589,Z1589⟩,⟨Z2295,(R Z5798 u107 107),Z2295,Z2295⟩,⟨Z3473,Z7227,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4006 u12 12) u76 76),Z7476,(R u65 Z70 65)⟩,⟨(R u84 Z947 84),(R (R Z4849 u12 12) u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1789,Z5515,Z1789,Z1789⟩,⟨Z2564,Z6755,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z326 71),Z4243,Z7637,(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z4947,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,Z5650,Z1931,Z1931⟩,⟨Z2847,Z6896,Z2847,Z2847⟩⟩,⟨⟨Z491,Z4563,(R Z7810 u116 116),Z491⟩,⟨(R (R Z1340 u94 94) u122 122),Z5203,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2078,Z5744,Z2078,Z2078⟩,⟨Z3317,Z7057,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4749 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,Z5351,Z1640,Z1640⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z5816 u107 107),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3546,(R Z7277 u119 119),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3665,Z7320,(R u1 Z7 1)⟩,⟨Z808,(R (R Z4791 u12 12) u76 76),Z808,Z808⟩,⟨(R u65 Z1703 65),Z5374,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,Z5840,Z2423,Z2423⟩⟩,⟨⟨Z194,(R (R Z4040 u12 12) u76 76),Z7546,Z194⟩,⟨Z1024,(R (R (R Z4873 u12 12) u76 76) u107 107),Z1024,Z1024⟩,⟨(R u44 Z1826 44),Z5582,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2655,(R Z6817 u119 119),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z362 71),Z4303,Z7706,(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),Z5008,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5678 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6937,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z638,Z4648,Z638,Z638⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5257,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u44 Z2140 44),Z5768,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3378,Z7109,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,Z7364,(R u65 Z26 65)⟩,⟨Z864,(R (R Z4821 u12 12) u76 76),Z864,Z864⟩,⟨Z1738,Z5390,Z1738,Z1738⟩,⟨(R u44 Z2461 44),Z5862,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨Z285,(R Z4088 u107 107),(R Z7589 u28 28),Z285⟩,⟨Z1067,(R (R Z4890 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1857,Z5613,Z1857,Z1857⟩,⟨Z2683,(R Z6855 u119 119),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z405 1),Z4420,(R Z7751 u28 28),(R u1 Z405 1)⟩,⟨(R u84 Z1226 84),(R Z5026 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2033,Z5704,Z2033,Z2033⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z6981 u119 119),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4684,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u27 Z1558 27),Z5289,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2245 44),Z5786,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3427,Z7173,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3966,Z7441,(R u1 Z42 1)⟩,⟨(R u84 Z904 84),(R (R Z4837 u12 12) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1765,Z5407,Z1765,Z1765⟩,⟨(R u57 Z2525 57),Z6722,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4213,Z7615,(R u7 Z310 7)⟩,⟨Z1105,Z4927,Z1105,Z1105⟩,⟨Z1900,Z5636,Z1900,Z1900⟩,⟨Z2826,Z6884,Z2826,Z2826⟩⟩,⟨⟨(R Z461 u12 12),Z4528,(R Z7781 u119 119),(R Z461 u12 12)⟩,⟨Z1296,Z5047,Z1296,Z1296⟩,⟨Z2062,(R Z5724 u107 107),Z2062,Z2062⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z7034 u116 116),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4734 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1601 u91 91),Z5330,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z5802 u107 107),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3498,Z7245,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4012 u12 12) u76 76),(R Z7481 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z4854 u12 12) u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1794,Z5520,Z1794,Z1794⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6764,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z330 71),Z4252,(R Z7647 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z4966,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5656,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2851,Z6901,Z2851,Z2851⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4579,(R Z7822 u119 119),(R (R Z540 u76 76) u91 91)⟩,⟨(R u27 Z1358 27),Z5234,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2082,Z5750,Z2082,Z2082⟩,⟨Z3321,Z7062,Z3321,Z3321⟩⟩,⟨⟨Z761,(R (R Z4772 u12 12) u76 76),Z761,Z761⟩,⟨(R (R Z1656 u94 94) u128 128),Z5356,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5820,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3606,(R Z7282 u119 119),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,Z7332,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R (R Z4795 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1713,Z5378,Z1713,Z1713⟩,⟨Z2435,Z5844,Z2435,Z2435⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4044 u12 12) u76 76),(R Z7555 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,(R (R Z4877 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1830,(R Z5589 u107 107),Z1830,Z1830⟩,⟨(R (R Z2662 u116 116) u119 119),Z6823,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z366 71),Z4372,Z7718,(R u71 Z366 71)⟩,⟨Z1210,Z5013,Z1210,Z1210⟩,⟨(R u7 Z1993 7),Z5682,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6944 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z647,Z4658,Z647,Z647⟩,⟨Z1484,Z5271,Z1484,Z1484⟩,⟨(R u110 Z2180 110),Z5772,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3385,Z7122,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,Z7377,(R u65 Z30 65)⟩,⟨Z882,(R (R Z4825 u12 12) u76 76),Z882,Z882⟩,⟨Z1749,Z5395,Z1749,Z1749⟩,⟨(R u110 Z2482 110),Z5867,(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨Z294,Z4096,(R Z7594 u28 28),Z294⟩,⟨Z1074,(R (R Z4894 u12 12) u76 76),Z1074,Z1074⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5618 u107 107),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2691 u20 20),(R Z6861 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z422 65),Z4447,(R Z7756 u28 28),(R u65 Z422 65)⟩,⟨Z1235,Z5034,Z1235,Z1235⟩,⟨Z2042,Z5710,Z2042,Z2042⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z6993 u28 28),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u110 Z685 110),Z4696,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u27 Z1565 27),Z5296,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2253 44),(R Z5790 u107 107),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3445,Z7196,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3986 u12 12) u76 76),Z7455,(R u65 Z62 65)⟩,⟨Z908,(R (R Z4841 u12 12) u76 76),Z908,Z908⟩,⟨Z1771,Z5411,Z1771,Z1771⟩,⟨(R u121 Z2542 121),Z6731,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4224,(R Z7621 u116 116),(R u7 Z317 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4934,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1919,Z5642,Z1919,Z1919⟩,⟨Z2831,Z6888,Z2831,Z2831⟩⟩,⟨⟨Z476,Z4544,(R Z7786 u119 119),Z476⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5052,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2069,Z5733,Z2069,Z2069⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7041,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4741 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z5341,Z1606,Z1606⟩,⟨(R u110 Z2323 110),(R Z5806 u107 107),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3505,Z7259,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4020 u12 12) u76 76),(R (R Z7488 u116 116) u119 119),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z4860 u12 12) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1814,Z5543,Z1814,Z1814⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6773,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z334,Z4268,Z7654,Z334⟩,⟨(R u71 Z1163 71),Z4974,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1954,(R Z5663 u107 107),Z1954,Z1954⟩,⟨Z2888,Z6911,Z2888,Z2888⟩⟩,⟨⟨Z599,(R Z4592 u107 107),(R Z7831 u119 119),Z599⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),Z5239,(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨(R u57 Z2091 57),(R Z5756 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3326,(R Z7072 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4776 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1666 1),Z5361,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5825,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3633,Z7294,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3706,(R Z7343 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z4813 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z5382 u107 107),Z1723,Z1723⟩,⟨(R Z2448 u107 107),Z5850,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4060,(R Z7568 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,(R (R Z4882 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1834,Z5601,Z1834,Z1834⟩,⟨Z2668,(R Z6839 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z370 71),Z4400,(R Z7734 u28 28),(R u71 Z370 71)⟩,⟨Z1217,Z5017,Z1217,Z1217⟩,⟨(R u71 Z2007 71),Z5689,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),(R Z6961 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z652,Z4664,Z652,Z652⟩,⟨(R (R Z1496 u94 94) u125 125),Z5275,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u44 Z2195 44),Z5776,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨Z3412,Z7145,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R Z7387 u119 119),(R u65 Z34 65)⟩,⟨(R u84 Z891 84),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1754,Z5399,Z1754,Z1754⟩,⟨(R (R Z2505 u108 108) u128 128),Z5872,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨Z298,Z4112,Z7599,Z298⟩,⟨Z1079,(R (R Z4898 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1873,Z5627,Z1873,Z1873⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6867 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z431 65),Z4459,(R (R Z7766 u28 28) u116 116),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),Z5039,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2052,Z5714,Z2052,Z2052⟩,⟨(R u121 Z3055 121),(R Z7007 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u110 Z696 110),Z4712,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1581,Z5304,Z1581,Z1581⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5794 u107 107),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3469,Z7220,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3999 u12 12) u76 76),Z7468,(R u65 Z66 65)⟩,⟨Z917,(R (R Z4845 u12 12) u76 76),Z917,Z917⟩,⟨Z1779,Z5416,Z1779,Z1779⟩,⟨(R u121 Z2550 121),Z6740,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4231,(R Z7630 u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z4941,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1923,Z5646,Z1923,Z1923⟩,⟨Z2836,Z6892,Z2836,Z2836⟩⟩,⟨⟨(R Z487 u76 76),(R Z4556 u107 107),(R (R Z7796 u116 116) u119 119),(R Z487 u76 76)⟩,⟨Z1328,Z5195,Z1328,Z1328⟩,⟨Z2074,Z5739,Z2074,Z2074⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7051 u116 116),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4745 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5345,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2334,(R Z5812 u107 107),Z2334,Z2334⟩,⟨Z3521,Z7266,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4026 u12 12) u76 76),Z7506,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1013 84),(R (R Z4865 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1818,(R Z5558 u107 107),Z1818,Z1818⟩,⟨Z2613,Z6795,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),Z4286,(R Z7672 u119 119),(R u7 Z338 7)⟩,⟨Z1182,Z4983,Z1182,Z1182⟩,⟨(R u110 Z1961 110),Z5667,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z6920,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z615,(R Z4620 u107 107),(R (R Z7842 u116 116) u119 119),Z615⟩,⟨(R u84 Z1431 84),Z5243,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2102 57),(R Z5760 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3353,(R Z7081 u119 119),Z3353,Z3353⟩⟩,⟨⟨Z787,(R (R Z4781 u12 12) u76 76),Z787,Z787⟩,⟨(R Z1680 u161 161),Z5366,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2403,Z5831,Z2403,Z2403⟩,⟨Z3642,Z7298,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z7310 u28 28),(R u1 Z4 1)⟩,⟨(R Z805 u76 76),(R (R Z4788 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1698 65),Z5371,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2411,Z5837,Z2411,Z2411⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4032 u12 12) u76 76),Z7533,(R u84 Z183 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z4870 u12 12) u76 76) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u44 Z1823 44),Z5576,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2626,Z6809,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z343 7),Z4296,(R (R Z7687 u116 116) u119 119),(R u7 Z343 7)⟩,⟨Z1202,Z5000,Z1202,Z1202⟩,⟨Z1977,(R Z5675 u107 107),Z1977,Z1977⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6926,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z631,Z4640,Z631,Z631⟩,⟨Z1447,(R Z5249 u107 107),Z1447,Z1447⟩,⟨(R u121 Z2128 121),Z5765,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z7101,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3732,(R Z7357 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z4818 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,(R Z5387 u107 107),Z1734,Z1734⟩,⟨(R Z2453 u107 107),Z5858,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z269,Z4080,Z7582,Z269⟩,⟨Z1056,(R (R Z4887 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1845,Z5610,Z1845,Z1845⟩,⟨Z2677,Z6849,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z396 1),Z4412,(R Z7743 u28 28),(R u1 Z396 1)⟩,⟨Z1223,(R Z5023 u107 107),Z1223,Z1223⟩,⟨(R u71 Z2021 71),Z5697,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),Z6973,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4672,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u27 Z1554 27),(R Z5283 u107 107),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2215 u171 171),Z5781,(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3422,(R Z7161 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7428,(R u1 Z39 1)⟩,⟨(R u84 Z901 84),(R (R Z4834 u12 12) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1761,Z5404,Z1761,Z1761⟩,⟨(R u57 Z2521 57),Z6718,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4199,Z7606,(R u7 Z306 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z4903 u12 12) u76 76),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1894,Z5632,Z1894,Z1894⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z6873 u119 119),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z457,Z4484,Z7776,Z457⟩,⟨(R u121 Z1279 121),Z5044,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2057,(R Z5720 u107 107),Z2057,Z2057⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7022,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4728,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1594,Z5310,Z1594,Z1594⟩,⟨Z2308,(R Z5799 u107 107),Z2308,Z2308⟩,⟨Z3475,Z7232,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4008 u12 12) u76 76),(R Z7477 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1790,Z5516,Z1790,Z1790⟩,⟨Z2576,Z6758,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z327 71),Z4244,(R Z7641 u116 116),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z4948,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,Z5651,Z1937,Z1937⟩,⟨Z2848,Z6898,Z2848,Z2848⟩⟩,⟨⟨(R Z492 u76 76),Z4564,(R (R Z7817 u116 116) u119 119),(R Z492 u76 76)⟩,⟨(R u27 Z1352 27),Z5204,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2079,Z5745,Z2079,Z2079⟩,⟨Z3318,(R Z7058 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4750 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,Z5352,Z1649,Z1649⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5817,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3547,Z7278,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R Z7322 u28 28),(R u1 Z9 1)⟩,⟨(R Z809 u76 76),(R (R Z4792 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1704 65),Z5375,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2425,Z5841,Z2425,Z2425⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4041 u12 12) u76 76),Z7549,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,(R (R (R Z4874 u12 12) u76 76) u107 107),Z1025,Z1025⟩,⟨(R u44 Z1827 44),Z5585,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2659,Z6818,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z363 71),Z4304,Z7712,(R u71 Z363 71)⟩,⟨Z1206,Z5010,Z1206,Z1206⟩,⟨(R u7 Z1987 7),(R Z5679 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6939,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z641,Z4652,Z641,Z641⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5264,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u44 Z2151 44),Z5769,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3380,Z7112,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3757,(R Z7368 u116 116),(R u65 Z27 65)⟩,⟨Z869,(R (R Z4822 u12 12) u76 76),Z869,Z869⟩,⟨Z1740,Z5391,Z1740,Z1740⟩,⟨Z2463,Z5864,Z2463,Z2463⟩⟩,⟨⟨Z287,Z4091,(R Z7590 u28 28),Z287⟩,⟨Z1070,(R (R Z4891 u12 12) u76 76),Z1070,Z1070⟩,⟨(R (R Z1865 u108 108) u116 116),Z5614,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2688 u20 20),Z6856,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u65 Z415 65),Z4431,(R (R Z7752 u28 28) u116 116),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z5027 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2035,Z5705,Z2035,Z2035⟩,⟨(R u57 Z3029 57),Z6983,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z679,Z4688,Z679,Z679⟩,⟨(R u27 Z1560 27),Z5290,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2247 44),Z5787,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3430,Z7176,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3975 u12 12) u76 76),(R Z7442 u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z905 84),(R (R Z4838 u12 12) u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1766,Z5408,Z1766,Z1766⟩,⟨(R u121 Z2535 121),Z6724,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4215,(R Z7616 u116 116),(R u7 Z312 7)⟩,⟨Z1114,(R Z4928 u107 107),Z1114,Z1114⟩,⟨Z1903,Z5637,Z1903,Z1903⟩,⟨Z2827,Z6885,Z2827,Z2827⟩⟩,⟨⟨(R Z462 u12 12),Z4532,Z7782,(R Z462 u12 12)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5048,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2064,Z5725,Z2064,Z2064⟩,⟨Z3211,(R (R Z7036 u116 116) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4735 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1602 u91 91),Z5332,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z5803 u107 107),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3500,(R Z7251 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7482 u119 119),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z4857 u12 12) u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1797,Z5522,Z1797,Z1797⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6766,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z331 71),Z4263,(R Z7649 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z4970 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5657,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2878,Z6904,Z2878,Z2878⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4580,(R Z7825 u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨(R u27 Z1360 27),Z5235,(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨Z3322,(R Z7067 u119 119),Z3322,Z3322⟩⟩,⟨⟨Z772,(R (R Z4773 u12 12) u76 76),Z772,Z772⟩,⟨(R (R Z1658 u94 94) u128 128),Z5357,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5821,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3608,Z7284,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R Z7333 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R (R Z4796 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,Z5379,Z1717,Z1717⟩,⟨Z2437,Z5846,Z2437,Z2437⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4046 u12 12) u76 76),(R Z7556 u119 119),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1041,(R (R Z4878 u12 12) u76 76),Z1041,Z1041⟩,⟨Z1831,Z5593,Z1831,Z1831⟩,⟨(R Z2663 u116 116),Z6830,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4380,Z7720,(R u71 Z367 71)⟩,⟨Z1212,Z5014,Z1212,Z1212⟩,⟨(R u7 Z1995 7),Z5685,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z6950,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z649,Z4660,Z649,Z649⟩,⟨Z1485,Z5272,Z1485,Z1485⟩,⟨(R (R Z2186 u108 108) u122 122),Z5773,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3386,(R Z7128 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,Z7383,(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R (R Z4826 u12 12) u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1750,Z5396,Z1750,Z1750⟩,⟨(R u110 Z2484 110),Z5868,(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨Z295,Z4100,(R (R Z7595 u28 28) u116 116),Z295⟩,⟨Z1075,(R (R Z4895 u12 12) u76 76),Z1075,Z1075⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5622 u107 107),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2692 u20 20),Z6863,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u65 Z424 65),Z4448,(R (R Z7757 u28 28) u116 116),(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5036,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2044,Z5711,Z2044,Z2044⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z6995 u28 28),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z689,Z4700,Z689,Z689⟩,⟨(R u27 Z1566 27),Z5297,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2254 44),(R Z5791 u107 107),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3446,Z7199,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3988 u12 12) u76 76),Z7456,(R u65 Z63 65)⟩,⟨Z909,(R (R Z4842 u12 12) u76 76),Z909,Z909⟩,⟨Z1773,Z5413,Z1773,Z1773⟩,⟨(R u121 Z2544 121),Z6732,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4225,(R Z7622 u119 119),(R u71 Z318 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4936,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1920,Z5643,Z1920,Z1920⟩,⟨Z2832,Z6889,Z2832,Z2832⟩⟩,⟨⟨Z483,Z4546,Z7788,Z483⟩,⟨Z1316,Z5053,Z1316,Z1316⟩,⟨Z2070,Z5736,Z2070,Z2070⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7044,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,Z5342,Z1614,Z1614⟩,⟨(R u110 Z2325 110),(R Z5807 u107 107),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3506,Z7262,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4022 u12 12) u76 76),(R Z7491 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z4861 u12 12) u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1815 u107 107),Z5548,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6787,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4272,(R Z7659 u119 119),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z4976,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u110 Z1955 110),Z5664,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2897,Z6917,Z2897,Z2897⟩⟩,⟨⟨Z602,(R Z4594 u107 107),(R Z7835 u116 116),Z602⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),Z5240,(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R u57 Z2095 57),(R Z5757 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3327,Z7073,Z3327,Z3327⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4777 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1669 1),Z5362,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u110 Z2396 110),Z5826,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3635,Z7295,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,Z7347,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z4814 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R Z5383 u107 107),Z1724,Z1724⟩,⟨(R Z2449 u107 107),Z5851,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z247,Z4068,Z7571,Z247⟩,⟨Z1049,(R (R Z4883 u12 12) u76 76),Z1049,Z1049⟩,⟨(R u44 Z1835 44),Z5603,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2669,(R Z6841 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z386,Z4404,(R Z7735 u28 28),Z386⟩,⟨(R u84 Z1219 84),Z5018,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2010 71),Z5690,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z6964,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z653,Z4665,Z653,Z653⟩,⟨(R (R Z1497 u94 94) u125 125),Z5276,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u44 Z2196 44),Z5777,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3413,Z7152,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7395 u116 116),Z35⟩,⟨(R u84 Z892 84),(R (R Z4830 u12 12) u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1755,Z5400,Z1755,Z1755⟩,⟨Z2507,Z6713,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z302 7),Z4116,Z7602,(R u7 Z302 7)⟩,⟨Z1082,(R (R Z4899 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1876,Z5628,Z1876,Z1876⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6868 u119 119),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z436,Z4464,(R (R Z7767 u28 28) u119 119),Z436⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5040,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2053,Z5715,Z2053,Z2053⟩,⟨(R (R Z3069 u91 91) u107 107),Z7009,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R Z699 u94 94),Z4716,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1582,Z5305,Z1582,Z1582⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5795 u107 107),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3470,Z7221,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4000 u12 12) u76 76),Z7471,(R u65 Z67 65)⟩,⟨(R u27 Z932 27),(R (R Z4846 u12 12) u76 76),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1782,Z5510,Z1782,Z1782⟩,⟨(R u121 Z2551 121),Z6741,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4236,(R Z7631 u119 119),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z4942,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,Z5647,Z1924,Z1924⟩,⟨Z2838,Z6893,Z2838,Z2838⟩⟩,⟨⟨(R Z488 u76 76),Z4560,Z7797,(R Z488 u76 76)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5198,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2075,Z5740,Z2075,Z2075⟩,⟨(R (R Z3260 u125 125) u128 128),Z7054,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4746 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5346,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2336,(R Z5813 u107 107),Z2336,Z2336⟩,⟨Z3522,Z7272,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4027 u12 12) u76 76),Z7513,(R Z163 u12 12)⟩,⟨(R u84 Z1017 84),(R (R Z4866 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1819,Z5560,Z1819,Z1819⟩,⟨Z2617,Z6799,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z339 7),Z4287,Z7673,(R u7 Z339 7)⟩,⟨Z1184,Z4986,Z1184,Z1184⟩,⟨Z1963,Z5668,Z1963,Z1963⟩,⟨(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),Z6921,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z620,Z4624,(R (R Z7848 u116 116) u119 119),Z620⟩,⟨Z1433,Z5244,Z1433,Z1433⟩,⟨Z2105,Z5761,Z2105,Z2105⟩,⟨Z3355,Z7083,Z3355,Z3355⟩⟩,⟨⟨Z794,(R (R Z4782 u12 12) u76 76),Z794,Z794⟩,⟨(R u65 Z1689 65),Z5367,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2404,Z5833,Z2404,Z2404⟩,⟨Z3644,Z7300,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z7313,(R u1 Z5 1)⟩,⟨(R Z806 u76 76),(R (R Z4789 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1700 65),Z5372,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2412,Z5838,Z2412,Z2412⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4036 u12 12) u76 76),Z7539,(R u84 Z186 84)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z4871 u12 12) u76 76) u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1824,Z5578,Z1824,Z1824⟩,⟨Z2630,Z6811,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z344 7),Z4300,(R Z7691 u28 28),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),Z5006,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5676 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6934,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z635,Z4642,Z635,Z635⟩,⟨Z1461,Z5251,Z1461,Z1461⟩,⟨(R Z2131 u107 107),Z5766,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3375,Z7107,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3750,(R Z7359 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z4819 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,(R Z5388 u107 107),Z1735,Z1735⟩,⟨Z2454,Z5859,Z2454,Z2454⟩⟩,⟨⟨Z270,Z4084,(R Z7587 u119 119),Z270⟩,⟨Z1058,(R (R Z4888 u12 12) u76 76),Z1058,Z1058⟩,⟨Z1848,Z5611,Z1848,Z1848⟩,⟨Z2678,Z6850,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z398 1),Z4416,(R (R Z7747 u28 28) u119 119),(R u1 Z398 1)⟩,⟨Z1224,(R Z5024 u107 107),Z1224,Z1224⟩,⟨Z2030,Z5698,Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z6976,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4680,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1556,(R Z5284 u107 107),Z1556,Z1556⟩,⟨(R u44 Z2243 44),Z5784,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3424,(R Z7162 u119 119),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7438,(R u1 Z40 1)⟩,⟨(R u84 Z902 84),(R (R Z4835 u12 12) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1763,Z5405,Z1763,Z1763⟩,⟨(R u57 Z2522 57),Z6719,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4200,Z7612,(R u7 Z308 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z4921,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1895,Z5633,Z1895,Z1895⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6876 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z459,Z4516,Z7779,Z459⟩,⟨(R u121 Z1280 121),Z5045,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2059,(R Z5722 u107 107),Z2059,Z2059⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7025 u116 116),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4730,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1595,Z5311,Z1595,Z1595⟩,⟨Z2310,(R Z5800 u107 107),Z2310,Z2310⟩,⟨Z3489,Z7241,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4010 u12 12) u76 76),(R Z7478 u119 119),Z88⟩,⟨(R Z969 u91 91),(R (R Z4852 u12 12) u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1791,Z5518,Z1791,Z1791⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6761,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z328 71),Z4248,(R Z7642 u119 119),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),Z4949,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5652,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2849,(R Z6899 u116 116),Z2849,Z2849⟩⟩,⟨⟨Z493,Z4572,Z7818,Z493⟩,⟨(R u27 Z1353 27),Z5206,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2080,Z5746,Z2080,Z2080⟩,⟨Z3319,Z7059,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4768 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5353,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5818,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3550,Z7280,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3689,Z7323,(R u1 Z11 1)⟩,⟨(R Z810 u76 76),(R (R Z4793 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1706,Z5376,Z1706,Z1706⟩,⟨Z2426,Z5842,Z2426,Z2426⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4042 u12 12) u76 76),Z7552,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1028,(R (R (R Z4875 u12 12) u76 76) u107 107),Z1028,Z1028⟩,⟨Z1828,Z5586,Z1828,Z1828⟩,⟨(R (R Z2660 u116 116) u119 119),Z6820,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z364 71),Z4308,Z7715,(R u71 Z364 71)⟩,⟨(R Z1207 u20 20),Z5011,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1990 7),Z5680,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6940,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z644,Z4653,Z644,Z644⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5268 u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5770,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3382,(R Z7118 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,Z7370,(R u65 Z28 65)⟩,⟨Z873,(R (R Z4823 u12 12) u76 76),Z873,Z873⟩,⟨Z1741,Z5392,Z1741,Z1741⟩,⟨(R u44 Z2472 44),Z5865,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨Z289,Z4092,(R Z7591 u28 28),Z289⟩,⟨Z1072,(R (R Z4892 u12 12) u76 76),Z1072,Z1072⟩,⟨(R Z1866 u108 108),Z5616,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2689 u20 20),Z6857,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4435 u107 107),(R (R Z7753 u28 28) u119 119),(R u65 Z418 65)⟩,⟨Z1228,(R Z5028 u107 107),Z1228,Z1228⟩,⟨Z2036,Z5707,Z2036,Z2036⟩,⟨(R u57 Z3030 57),Z6986,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z680,Z4691,Z680,Z680⟩,⟨Z1563,Z5291,Z1563,Z1563⟩,⟨(R u44 Z2248 44),Z5788,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3441,(R Z7178 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3976 u12 12) u76 76),(R Z7443 u119 119),(R u1 Z44 1)⟩,⟨(R u84 Z906 84),(R (R Z4839 u12 12) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1768,Z5409,Z1768,Z1768⟩,⟨(R u121 Z2538 121),Z6725,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4216,Z7618,(R u7 Z314 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4931,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1905,Z5638,Z1905,Z1905⟩,⟨Z2828,Z6886,Z2828,Z2828⟩⟩,⟨⟨Z472,Z4536,Z7784,Z472⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5049,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2067,Z5730,Z2067,Z2067⟩,⟨Z3231,Z7037,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4738 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1604 u91 91),Z5337,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z5804 u107 107),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3501,(R Z7254 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4016 u12 12) u76 76) u107 107),(R Z7486 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z4858 u12 12) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1803,(R Z5523 u107 107),Z1803,Z1803⟩,⟨Z2596,Z6770,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z332 71),Z4265,(R (R Z7650 u28 28) u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z4971,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1951,Z5658,Z1951,Z1951⟩,⟨Z2884,Z6905,Z2884,Z2884⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4582,(R Z7826 u119 119),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u27 Z1361 27),Z5237,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u57 Z2086 57),(R Z5754 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,Z7069,Z3323,Z3323⟩⟩,⟨⟨Z773,(R (R Z4774 u12 12) u76 76),Z773,Z773⟩,⟨Z1659,Z5358,Z1659,Z1659⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5822,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3613,(R Z7290 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,Z7334,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R Z4797 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1718,Z5380,Z1718,Z1718⟩,⟨Z2441,Z5848,Z2441,Z2441⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4048 u12 12) u76 76),(R (R Z7566 u116 116) u119 119),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R (R Z4880 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u44 Z1832 44),Z5598,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2664 u116 116) u119 119),Z6832,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z368 71),Z4392,(R Z7721 u116 116),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),Z5015,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1996 7),Z5687,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z6953,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z650,Z4661,Z650,Z650⟩,⟨Z1487,Z5273,Z1487,Z1487⟩,⟨(R u44 Z2193 44),Z5774,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3388,(R Z7131 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,Z7385,(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R (R Z4827 u12 12) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1752,Z5397,Z1752,Z1752⟩,⟨Z2489,Z5869,Z2489,Z2489⟩⟩,⟨⟨Z296,Z4104,(R (R Z7596 u28 28) u119 119),Z296⟩,⟨Z1076,(R (R Z4896 u12 12) u76 76),Z1076,Z1076⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5624 u107 107),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2719,Z6864,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z427 65),Z4452,(R (R Z7758 u28 28) u119 119),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5037,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2047,Z5712,Z2047,Z2047⟩,⟨(R u121 Z3045 121),(R Z6998 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u110 Z691 110),Z4704,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u27 Z1571 27),Z5299,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 Z2256 44),(R Z5792 u107 107),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3447,Z7209,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3996 u12 12) u76 76),Z7458,(R u65 Z64 65)⟩,⟨Z910,(R (R Z4843 u12 12) u76 76),Z910,Z910⟩,⟨Z1776,Z5414,Z1776,Z1776⟩,⟨(R u121 Z2547 121),Z6733,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4227,(R Z7625 u116 116),(R u71 Z319 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4939,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1921,Z5644,Z1921,Z1921⟩,⟨Z2833,Z6890,Z2833,Z2833⟩⟩,⟨⟨Z485,Z4548,(R Z7794 u116 116),Z485⟩,⟨Z1317,Z5054,Z1317,Z1317⟩,⟨Z2072,Z5737,Z2072,Z2072⟩,⟨Z3256,Z7046,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4743 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5343 u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u110 Z2330 110),(R Z5808 u107 107),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3517,(R Z7263 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4023 u12 12) u76 76),Z7495,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z4862 u12 12) u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1816 u107 107),Z5550,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6793,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4284,Z7661,(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z4978,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1957,Z5665,Z1957,Z1957⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6918,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z609,(R Z4602 u107 107),(R Z7840 u116 116),Z609⟩,⟨(R (R (R u27 Z1365 27) u28 28) u155 155),Z5241,(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R (R u27 Z1365 27) u28 28) u155 155)⟩,⟨(R u57 Z2097 57),(R Z5758 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3351,Z7075,Z3351,Z3351⟩⟩,⟨⟨Z782,(R (R Z4778 u12 12) u76 76),Z782,Z782⟩,⟨(R u1 Z1672 1),Z5363,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,Z5827,Z2401,Z2401⟩,⟨Z3637,Z7296,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R Z7351 u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R Z4815 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R Z5384 u107 107),Z1726,Z1726⟩,⟨(R Z2450 u107 107),Z5852,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z265,Z4071,Z7572,Z265⟩,⟨Z1051,(R (R Z4884 u12 12) u76 76),Z1051,Z1051⟩,⟨(R u44 Z1836 44),Z5606,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2671,(R Z6842 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z387,Z4408,(R Z7738 u28 28),Z387⟩,⟨(R u84 Z1220 84),Z5019,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2012 71),Z5691,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z6965,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5278 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u44 Z2198 44),Z5778,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3415,Z7155,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,Z7405,(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R (R Z4831 u12 12) u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,Z5401,Z1758,Z1758⟩,⟨(R u57 Z2509 57),Z6715,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4120,(R Z7603 u116 116),(R u7 Z303 7)⟩,⟨Z1088,(R (R Z4900 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1877,Z5629,Z1877,Z1877⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6869,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z440,Z4468,(R (R (R Z7768 u28 28) u116 116) u119 119),Z440⟩,⟨(R u121 Z1268 121),Z5041,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2054,Z5716,Z2054,Z2054⟩,⟨Z3071,Z7010,Z3071,Z3071⟩⟩,⟨⟨Z705,Z4720,Z705,Z705⟩,⟨Z1583,Z5306,Z1583,Z1583⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5796 u107 107),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3471,Z7224,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4002 u12 12) u76 76),(R Z7472 u116 116),(R u65 Z68 65)⟩,⟨(R u27 Z935 27),(R (R Z4847 u12 12) u76 76),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1787,(R Z5512 u107 107),Z1787,Z1787⟩,⟨Z2556,Z6742,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z324 71),Z4240,(R (R Z7632 u116 116) u119 119),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z4945,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,Z5648,Z1925,Z1925⟩,⟨Z2842,Z6894,Z2842,Z2842⟩⟩,⟨⟨(R Z489 u76 76),Z4561,Z7798,(R Z489 u76 76)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5201,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2076,Z5741,Z2076,Z2076⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7055,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4747 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,Z5347,Z1637,Z1637⟩,⟨(R Z2347 u125 125),(R Z5814 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3524,Z7275,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4028 u12 12) u76 76),Z7516,(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4867 u12 12) u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u44 Z1820 44),Z5561,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2619,Z6800,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z340 7),Z4288,Z7675,(R u7 Z340 7)⟩,⟨Z1191,Z4989,Z1191,Z1191⟩,⟨(R u110 Z1965 110),Z5670,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R Z6922 u28 28),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z621,Z4628,(R (R Z7852 u116 116) u119 119),Z621⟩,⟨(R u84 Z1435 84),Z5245,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2117 121),Z5762,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,Z7089,Z3357,Z3357⟩⟩,⟨⟨Z798,(R (R Z4783 u12 12) u76 76),Z798,Z798⟩,⟨(R u65 Z1692 65),Z5368,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2406,Z5834,Z2406,Z2406⟩,⟨Z3645,Z7301,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,Z7314,(R u1 Z6 1)⟩,⟨(R Z807 u76 76),(R (R (R Z4790 u12 12) u76 76) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1701 65),(R Z5373 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2413,Z5839,Z2413,Z2413⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4038 u12 12) u76 76),Z7540,(R Z189 u76 76)⟩,⟨Z1023,(R (R (R Z4872 u12 12) u76 76) u107 107),Z1023,Z1023⟩,⟨Z1825,Z5580,Z1825,Z1825⟩,⟨Z2632,Z6812,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),Z4301,Z7699,(R u71 Z361 71)⟩,⟨(R Z1204 u20 20),Z5007,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u7 Z1984 7),(R Z5677 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z6936 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z637,Z4644,Z637,Z637⟩,⟨Z1464,Z5253,Z1464,Z1464⟩,⟨Z2136,Z5767,Z2136,Z2136⟩,⟨Z3376,(R Z7108 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3753,Z7363,(R u65 Z25 65)⟩,⟨Z859,(R (R Z4820 u12 12) u76 76),Z859,Z859⟩,⟨Z1736,(R Z5389 u107 107),Z1736,Z1736⟩,⟨(R u44 Z2459 44),Z5860,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z271,(R Z4087 u107 107),(R Z7588 u28 28),Z271⟩,⟨Z1064,(R (R Z4889 u12 12) u76 76),Z1064,Z1064⟩,⟨Z1851,Z5612,Z1851,Z1851⟩,⟨Z2680,(R Z6854 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z402 1),Z4419,(R Z7748 u28 28),(R u1 Z402 1)⟩,⟨(R u84 Z1225 84),(R Z5025 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2032,Z5701,Z2032,Z2032⟩,⟨(R u57 Z3021 57),(R Z6980 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4683,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1557,Z5285,Z1557,Z1557⟩,⟨(R u44 Z2244 44),Z5785,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3425,(R Z7170 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3898,Z7439,(R u1 Z41 1)⟩,⟨(R u84 Z903 84),(R (R Z4836 u12 12) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1764,Z5406,Z1764,Z1764⟩,⟨(R u57 Z2524 57),Z6720,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4204,Z7613,(R u7 Z309 7)⟩,⟨Z1103,Z4926,Z1103,Z1103⟩,⟨Z1897,Z5635,Z1897,Z1897⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z6881 u116 116),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z460,Z4524,(R Z7780 u116 116),Z460⟩,⟨Z1288,Z5046,Z1288,Z1288⟩,⟨Z2061,(R Z5723 u107 107),Z2061,Z2061⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7026 u119 119),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z716 7),Z4732,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u91 91),Z5312,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2313,(R Z5801 u107 107),Z2313,Z2313⟩,⟨Z3491,Z7242,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4011 u12 12) u76 76),Z7480,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z4853 u12 12) u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1792,Z5519,Z1792,Z1792⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6762 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z329 71),Z4251,(R Z7646 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z4951,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5654 u107 107),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2850,(R Z6900 u119 119),Z2850,Z2850⟩⟩,⟨⟨(R Z515 u12 12),Z4576,(R Z7821 u116 116),(R Z515 u12 12)⟩,⟨(R u27 Z1355 27),Z5222,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2081,Z5748,Z2081,Z2081⟩,⟨Z3320,Z7061,Z3320,Z3320⟩⟩,⟨⟨Z758,(R (R Z4771 u12 12) u76 76),Z758,Z758⟩,⟨(R (R Z1655 u94 94) u128 128),Z5355,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5819,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3551,(R Z7281 u116 116),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,Z7326,(R u1 Z12 1)⟩,⟨Z811,(R (R Z4794 u12 12) u76 76),Z811,Z811⟩,⟨Z1712,Z5377,Z1712,Z1712⟩,⟨Z2430,Z5843,Z2430,Z2430⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4043 u12 12) u76 76),Z7554,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R (R Z4876 u12 12) u76 76),Z1032,Z1032⟩,⟨(R u44 Z1829 44),Z5588,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2661 u116 116) u119 119),Z6822,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z365 71),Z4311,(R Z7716 u116 116),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),(R Z5012 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1992 7),Z5681,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6943,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z646,Z4656,Z646,Z646⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5270,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u110 Z2169 110),Z5771,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3384,Z7119,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,Z7371,(R u65 Z29 65)⟩,⟨Z881,(R (R Z4824 u12 12) u76 76),Z881,Z881⟩,⟨Z1746,Z5394,Z1746,Z1746⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z5866,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z292,Z4095,(R Z7592 u28 28),Z292⟩,⟨Z1073,(R (R Z4893 u12 12) u76 76),Z1073,Z1073⟩,⟨(R Z1867 u116 116),(R Z5617 u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2690 u20 20),Z6858,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u65 Z421 65),Z4443,(R Z7754 u28 28),(R u65 Z421 65)⟩,⟨Z1232,Z5031,Z1232,Z1232⟩,⟨Z2038,(R Z5708 u107 107),Z2038,Z2038⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z6990 u116 116),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z683,Z4692,Z683,Z683⟩,⟨(R u27 Z1564 27),Z5293,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2250 44),(R Z5789 u107 107),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3443,Z7182,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3984 u12 12) u76 76),(R Z7447 u28 28),(R u1 Z45 1)⟩,⟨Z907,(R (R (R Z4840 u12 12) u76 76) u107 107),Z907,Z907⟩,⟨Z1770,Z5410,Z1770,Z1770⟩,⟨(R u121 Z2541 121),Z6726,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4220 u107 107),Z7620,(R u7 Z315 7)⟩,⟨(R Z1125 u118 118),Z4933,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1909,Z5641,Z1909,Z1909⟩,⟨Z2830,Z6887,Z2830,Z2830⟩⟩,⟨⟨Z473,Z4540,(R Z7785 u116 116),Z473⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5050,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2068,Z5732,Z2068,Z2068⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7038,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4739 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u91 91),Z5340,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z5805 u107 107),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3503,Z7258,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4019 u12 12) u76 76),(R Z7487 u119 119),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1813 u107 107),Z5530,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6772,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z4267,Z7653,(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z4973,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u110 Z1952 110),Z5661,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2885,Z6910,Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4584,(R Z7830 u116 116),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R u27 Z1362 27) u28 28) u155 155),(R Z5238 u107 107),(R (R (R u27 Z1362 27) u28 28) u155 155),(R (R (R u27 Z1362 27) u28 28) u155 155)⟩,⟨(R u57 Z2089 57),(R Z5755 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,Z7070,Z3325,Z3325⟩⟩,⟨⟨Z774,(R (R (R Z4775 u12 12) u76 76) u107 107),Z774,Z774⟩,⟨(R u1 Z1663 1),Z5359,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z5823,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3632,Z7293,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,Z7337,(R u1 Z16 1)⟩,⟨(R u1 Z830 1),(R (R Z4798 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1720,Z5381,Z1720,Z1720⟩,⟨Z2443,Z5849,Z2443,Z2443⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4056,Z7567,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R (R Z4881 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u44 Z1833 44),(R Z5599 u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2667,Z6833,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z369 71),Z4399,(R Z7722 u119 119),(R u71 Z369 71)⟩,⟨(R u84 Z1215 84),Z5016,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1997 7),Z5688,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z6959,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z651,Z4663,Z651,Z651⟩,⟨(R (R Z1495 u94 94) u125 125),Z5274,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u44 Z2194 44),Z5775,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3390,Z7139,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R Z7386 u116 116),(R u65 Z33 65)⟩,⟨(R Z888 u20 20),(R (R Z4828 u12 12) u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1753,Z5398,Z1753,Z1753⟩,⟨(R u110 Z2495 110),Z5871,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨Z297,Z4108,Z7598,Z297⟩,⟨Z1077,(R (R Z4897 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1871,Z5625,Z1871,Z1871⟩,⟨Z2735,Z6866,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z430 65),Z4456,(R (R Z7762 u28 28) u119 119),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),Z5038,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2051,Z5713,Z2051,Z2051⟩,⟨(R u121 Z3046 121),Z7003,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u110 Z693 110),Z4708,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1577,Z5302,Z1577,Z1577⟩,⟨(R u44 Z2259 44),(R Z5793 u107 107),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3449,(R Z7217 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3998 u12 12) u76 76),Z7462,(R u65 Z65 65)⟩,⟨Z915,(R (R Z4844 u12 12) u76 76),Z915,Z915⟩,⟨Z1777,Z5415,Z1777,Z1777⟩,⟨(R u121 Z2548 121),Z6735,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4228,(R Z7626 u119 119),(R u71 Z320 71)⟩,⟨Z1129,Z4940,Z1129,Z1129⟩,⟨Z1922,Z5645,Z1922,Z1922⟩,⟨Z2834,(R Z6891 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z486,(R Z4554 u107 107),(R Z7795 u119 119),Z486⟩,⟨Z1322,Z5055,Z1322,Z1322⟩,⟨Z2073,Z5738,Z2073,Z2073⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7047,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4744 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5344,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2332,(R Z5810 u107 107),Z2332,Z2332⟩,⟨Z3519,Z7265,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4024 u12 12) u76 76),Z7503,Z141⟩,⟨(R u84 Z1010 84),(R (R Z4863 u12 12) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1817 u107 107),(R Z5553 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6794,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z4285,Z7667,(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z4981,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u110 Z1959 110),Z5666,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6919,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z611,(R Z4608 u107 107),(R Z7841 u119 119),Z611⟩,⟨(R (R (R u27 Z1366 27) u28 28) u155 155),Z5242,(R (R (R u27 Z1366 27) u28 28) u155 155),(R (R (R u27 Z1366 27) u28 28) u155 155)⟩,⟨(R u57 Z2100 57),(R Z5759 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3352,Z7076,Z3352,Z3352⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4779 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1677 1),(R Z5364 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2402,Z5829,Z2402,Z2402⟩,⟨Z3641,(R Z7297 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R Z7354 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R Z4816 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R Z5385 u107 107),Z1729,Z1729⟩,⟨Z2451,Z5855,Z2451,Z2451⟩⟩,⟨⟨Z267,Z4072,(R Z7577 u119 119),Z267⟩,⟨Z1053,(R (R Z4885 u12 12) u76 76),Z1053,Z1053⟩,⟨Z1837,(R Z5608 u107 107),Z1837,Z1837⟩,⟨Z2672,(R (R Z6846 u28 28) u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z389 1),Z4409,(R (R Z7739 u28 28) u116 116),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),Z5020,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2016 71),Z5692,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6971,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z657,Z4667,Z657,Z657⟩,⟨(R Z1499 u125 125),(R Z5279 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2202,Z5779,Z2202,Z2202⟩,⟨Z3417,(R Z7156 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R Z7413 u28 28),(R u1 Z37 1)⟩,⟨Z897,(R (R Z4832 u12 12) u76 76),Z897,Z897⟩,⟨Z1759,Z5402,Z1759,Z1759⟩,⟨(R u57 Z2512 57),Z6716,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4191,(R Z7604 u119 119),(R u7 Z304 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z4901 u12 12) u76 76),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1879,Z5630,Z1879,Z1879⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z6871,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z446,Z4473,Z7769,Z446⟩,⟨(R u121 Z1270 121),Z5042,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,(R Z5718 u107 107),Z2055,Z2055⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7016,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z707 7),Z4724,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1588,Z5308,Z1588,Z1588⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z5797 u107 107),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3472,(R Z7225 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4004 u12 12) u76 76),Z7474,(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R (R Z4848 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,Z5514,Z1788,Z1788⟩,⟨Z2560,Z6745,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z325 71),Z4241,Z7634,(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z4946,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,Z5649,Z1928,Z1928⟩,⟨Z2843,Z6895,Z2843,Z2843⟩⟩,⟨⟨(R Z490 u76 76),Z4562,(R Z7801 u116 116),(R Z490 u76 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5202,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2077,Z5742,Z2077,Z2077⟩,⟨(R (R Z3263 u119 119) u125 125),Z7056,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4748 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,Z5349,Z1638,Z1638⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z5815 u107 107),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3545,(R Z7276 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4030 u12 12) u76 76),(R Z7525 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z4868 u12 12) u76 76) u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1821,Z5571,Z1821,Z1821⟩,⟨Z2620,Z6806,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z341 7),Z4291,(R Z7676 u116 116),(R u7 Z341 7)⟩,⟨Z1196,Z4990,Z1196,Z1196⟩,⟨(R u110 Z1968 110),Z5671,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),Z6923,(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z623,Z4632,Z623,Z623⟩,⟨(R u84 Z1438 84),Z5246,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2119 121),Z5763,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3359,Z7095,Z3359,Z3359⟩⟩,⟨⟨Z800,(R (R Z4786 u12 12) u76 76),Z800,Z800⟩,⟨(R u65 Z1694 65),Z5369,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2407,Z5835,Z2407,Z2407⟩,⟨Z3647,Z7308,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35709 ok35709)
