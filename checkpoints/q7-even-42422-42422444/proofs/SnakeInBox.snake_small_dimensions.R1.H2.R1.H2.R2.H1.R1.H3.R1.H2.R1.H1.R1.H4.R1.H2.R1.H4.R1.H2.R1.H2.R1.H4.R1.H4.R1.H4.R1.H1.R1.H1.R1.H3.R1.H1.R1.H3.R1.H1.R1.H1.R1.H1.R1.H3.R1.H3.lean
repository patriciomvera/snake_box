import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s29827 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116991671687872523) (lf 90117) (lf 90117)) (node (lf 10805829787) (lf 105565196386356) (lf 10805829787) (lf 10805829787)) (node (lf 140200551866543) (lf 7453151215494289850380) (lf 140200551866543) (lf 140200551866543)) (lf 123710025179345)) (node (node (lf 95118293082253) (lf 1080987063388209163) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148056227) (lf 8412724206189379584058) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 6051252714582900473878) (lf 1663051) (lf 1663051)) (lf 16175161575)) (node (node (lf 14161207443) (lf 8634031073187070640152) (lf 14161207443) (lf 14161207443)) (node (lf 97318390292621) (lf 128657893703776) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 8191246185913173721150) (lf 123709085556881) (lf 123709085556881)) (lf 16712122552)) (node (node (lf 88520954912905) (lf 8634085118581622439964) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 8634085152666482901082) (lf 1482805) (lf 1482805)) (lf 15101272277) (lf 3309873))) (node (node (node (lf 1335431) (lf 1144019866924613643) (lf 1335431) (lf 1335431)) (node (lf 53330676293661) (lf 8265060178308352278580) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 7453205258689818394636) (lf 106115691323553) (lf 106115691323553)) (lf 15369789635)) (node (node (lf 647179) (lf 9371648634557661675544) (lf 647179) (lf 647179)) (node (lf 6912598055) (lf 8265060184905422045248) (lf 6912598055) (lf 6912598055)) (node (lf 1053962173263995074) (lf 7453250302382673575962) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1144046262452797614)) (node (node (lf 99516071190675) (lf 9150620972045170425880) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 136355548954736) (lf 11879702695) (lf 11879702695)) (lf 1794259) (lf 3227907)) (node (node (lf 50031738724379) (lf 7527082324569524437036) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228276247) (lf 8855491120846208843872) (lf 4228276247) (lf 4228276247)) (lf 50033282596890) (lf 3342673))) (node (node (node (lf 11074084997) (lf 15704580202) (lf 11074084997) (lf 11074084997)) (node (lf 123705863905425) (lf 9150566944242804670516) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624729795) (lf 5903633724897170210836) (lf 13624729795) (lf 13624729795)) (lf 15369781412)) (node (node (lf 927837191354318982) (lf 7084387477402337886232) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101166882275492) (lf 9150611986836148224064) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758980237) (lf 7969741125347505913888) (lf 13758980237) (lf 13758980237)) (lf 811091)) (node (node (lf 7822230218758660702340) (lf 9371756723147742019612) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124835161333678096) (lf 8486529206778466173004) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14564368533) (lf 3293455)) (node (node (lf 981886983952621714) (lf 123156845821996) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711688377) (lf 9372026982006338224234) (lf 16711688377) (lf 16711688377)) (lf 1745101) (lf 918817895927611416))) (node (node (node (lf 1122313) (lf 1053958868151468043) (lf 1122313) (lf 1122313)) (node (lf 15235063971) (lf 9372062981116543303732) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 891813891221798932) (lf 125908377182341) (lf 125908377182341)) (lf 1108012517094375590)) (node (node (lf 14026940553) (lf 123155503644696) (lf 14026940553) (lf 14026940553)) (node (lf 129205167055019) (lf 123159530176596) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712335) (lf 855785095410728998) (lf 1712335) (lf 1712335)) (lf 1040503)) (node (node (lf 48929945346057) (lf 126454307012636) (lf 48929945346057) (lf 48929945346057)) (node (lf 16174686353) (lf 9150593983432754987092) (lf 16174686353) (lf 16174686353)) (lf 16577716423) (lf 3195173)) (node (node (lf 10537361549) (lf 8265123224305089069100) (lf 10537361549) (lf 10537361549)) (node (lf 104466155454618) (lf 972878683709308936) (lf 104466155454618) (lf 104466155454618)) (lf 14967070927) (lf 810742494416699403)))) (node (node (node (node (lf 155659) (lf 1116994971229945914) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 8412580087702768582708) (lf 10671579287) (lf 10671579287)) (node (lf 1144019871287689374) (lf 666609717644263436) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 15101206689)) (node (node (lf 112711552835717) (lf 1117018059967332359) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148121765) (lf 9372062984415078187066) (lf 12148121765) (lf 12148121765)) (node (lf 58829979639883) (lf 855785094336987158) (lf 58829979639883) (lf 58829979639883)) (lf 17114734823)) (node (node (lf 1220629) (lf 8265123213309972791320) (lf 1220629) (lf 1220629)) (node (lf 96768634470564) (lf 126459138850916) (lf 96768634470564) (lf 96768634470564)) (node (lf 1008921229322190992) (lf 972881980096708670) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2089087)) (node (node (lf 119309428007061) (lf 8634103132980131954716) (lf 119309428007061) (lf 119309428007061)) (node (lf 29140413874196) (lf 9150612001129799385178) (lf 29140413874196) (lf 29140413874196)) (lf 15101272217) (lf 3227973))) (node (node (node (lf 1597603) (lf 14228185172) (lf 1597603) (lf 1597603)) (node (lf 87046200935750735069642768) (lf 9371864822732938641460) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115624206496) (lf 7010528436916257636364) (lf 106115624206496) (lf 106115624206496)) (lf 15504007331)) (node (node (lf 647215) (lf 8043555118842196099096) (lf 647215) (lf 647215)) (node (lf 1035923583015338118) (lf 9150539929242110165056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 7453277323980437848090) (lf 44535388921869) (lf 44535388921869)) (lf 1144042963649282222)) (node (node (lf 86321931657349) (lf 6641602571436743295004) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226795) (lf 8265096220299510841420) (lf 12819226795) (lf 12819226795)) (lf 14698569875) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 9150395803058917769260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34088216215574) (lf 9372026976508780085344) (lf 34088216215574) (lf 34088216215574)) (lf 14698504347) (lf 3277151))) (node (node (node (lf 13221601413) (lf 16643981319) (lf 13221601413) (lf 13221601413)) (node (lf 8264866511433774596240) (lf 8855446060660679245876) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15235375299) (lf 7305604288900155785236) (lf 15235375299) (lf 15235375299)) (lf 1892455)) (node (node (lf 2214731785) (lf 105563317338136) (lf 2214731785) (lf 2214731785)) (node (lf 101166882259080) (lf 9150666030031676768320) (lf 101166882259080) (lf 101166882259080)) (node (lf 13758931085) (lf 909828290536620064) (lf 13758931085) (lf 13758931085)) (lf 2023651)) (node (node (lf 2080579607) (lf 9371783744745506291740) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849709) (lf 9150621000632472748108) (lf 132503030849709) (lf 132503030849709)) (lf 14967054547) (lf 3227927)) (node (node (lf 15944730714125) (lf 131952938975276) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 5682227753418909384712) (lf 1531963) (lf 1531963)) (lf 1826911) (lf 981868287690473483))) (node (node (node (lf 1188963496369373188) (lf 1117009263874179083) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12013887651) (lf 112162668904506) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 7674701299961603538964) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 66528037642341)) (node (node (lf 7674638256168252833928) (lf 131951596797976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1053944579064430763) (lf 131955623329876) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14966972615) (lf 972868785957175334) (lf 14966972615) (lf 14966972615)) (lf 2040055)) (node (node (lf 48930482233353) (lf 139648446742556) (lf 48930482233353) (lf 48930482233353)) (node (lf 434227) (lf 9150611997831264501844) (lf 434227) (lf 434227)) (lf 1108007568621060294) (lf 3211559)) (node (node (lf 720662262378037388) (lf 8634085127377715462188) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 8191246156226359771144) (lf 1564735) (lf 1564735)) (lf 17114587295) (lf 1008900880973791243)))) (node (node (node (node (lf 548883) (lf 12886007872) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 123157382692916) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 5903651734897633214476) (lf 1581121) (lf 1581121)) (lf 6913040483)) (node (node (lf 918828891648401540) (lf 1117024658043895920) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15369412773) (lf 123158187999296) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 6272613645666841002010) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17114734767)) (node (node (lf 29139004497941) (lf 8412724187497681911832) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8191291225207982391364) (lf 1728595) (lf 1728595)) (lf 8523595838)) (node (node (lf 119309428007049) (lf 9150620974244193681436) (lf 119309428007049) (lf 119309428007049)) (node (lf 99517816152213) (lf 9371999951612480929882) (lf 99517816152213) (lf 99517816152213)) (lf 136904298930329) (lf 3260743))) (node (node (node (lf 1409359877) (lf 15033171975) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 8486457135990288580660) (lf 123705863954585) (lf 123705863954585)) (node (lf 5033730115) (lf 909828289194442764) (lf 5033730115) (lf 5033730115)) (lf 1876069)) (node (node (lf 1433745) (lf 7527082313574408159256) (lf 1433745) (lf 1433745)) (node (lf 12416589991) (lf 8486484164185122619456) (lf 12416589991) (lf 12416589991)) (node (lf 43985633099788) (lf 7453340374375221149722) (lf 43985633099788) (lf 43985633099788)) (lf 7584153648)) (node (node (lf 117108257235077) (lf 9150359765465805717532) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564847) (lf 8265123241897275113548) (lf 1564847) (lf 1564847)) (lf 48933972254741) (lf 3227913)) (node (node (lf 120409073885339) (lf 9371783753541599313964) (lf 120409073885339) (lf 120409073885339)) (node (lf 64875347099670) (lf 9150639028225121796196) (lf 64875347099670) (lf 64875347099670)) (lf 999919527894007962) (lf 3342697))) (node (node (node (lf 73735) (lf 954875276826345483) (lf 73735) (lf 73735)) (node (lf 8265006124671490523280) (lf 8634103146174271488052) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 55531042021443) (lf 7010483405318030360596) (lf 55531042021443) (lf 55531042021443)) (lf 531481937547378758)) (node (node (lf 5436088337) (lf 8412580072309605793816) (lf 5436088337) (lf 5436088337)) (node (lf 58827831861283) (lf 123158993305676) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465223) (lf 7453340377673756033056) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 10671546515) (lf 8633941003393546321948) (lf 10671546515) (lf 10671546515)) (node (lf 12953460909) (lf 9372062994310682837068) (lf 12953460909) (lf 12953460909)) (lf 16577716441) (lf 3195163)) (node (node (lf 17594132414476) (lf 8043699245025388494892) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820293658) (lf 7969660047360073564168) (lf 34088820293658) (lf 34088820293658)) (lf 12913153249393756454942) (lf 1116976278524854283))) (node (node (node (lf 684626317392527492) (lf 1026940568519524363) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 29140078338083) (lf 125356808634426) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736546106338197510) (lf 7969903248337021779988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7181451338)) (node (node (lf 5570207763) (lf 8043699234030272217112) (lf 5570207763) (lf 5570207763)) (node (lf 26941055131685) (lf 125358956118106) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 972881985465417790) (lf 62128917192781) (lf 62128917192781)) (lf 2039929)) (node (node (lf 101715094462613) (lf 8412670146501176623132) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840803) (lf 9150621005030519259220) (lf 3959840803) (lf 3959840803)) (lf 1108007568620961942) (lf 3326247)) (node (node (lf 4228128799) (lf 9371972904725949218860) (lf 4228128799) (lf 4228128799)) (node (lf 4362592287) (lf 6051198665889813790732) (lf 4362592287) (lf 4362592287)) (lf 53332690018337) (lf 12080701492)))) (node (node (node (node (lf 1204357) (lf 981890277923356683) (lf 1204357) (lf 1204357)) (node (lf 35736342749209) (lf 131953475846196) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738289045536) (lf 7453178237092054122508) (lf 35738289045536) (lf 35738289045536)) (lf 7181459523)) (node (node (lf 253969) (lf 8412417942723020161048) (lf 253969) (lf 253969)) (node (lf 125905692565637) (lf 131954281152576) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314768067) (lf 7453223280784909303834) (lf 129207314768067) (lf 129207314768067)) (lf 17114685615)) (node (node (lf 46731190509573) (lf 9150593950447406153752) (lf 46731190509573) (lf 46731190509573)) (node (lf 3154468903) (lf 139653412798566) (lf 3154468903) (lf 3154468903)) (node (lf 12470404363979179180050) (lf 8191264204709729747014) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 140204243140798)) (node (node (lf 7969822186296669536392) (lf 9150666010240467468316) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 828761849185206420) (lf 8634103170363527299168) (lf 828761849185206420) (lf 828761849185206420)) (lf 50033349713947) (lf 3342667))) (node (node (node (lf 2483200005) (lf 15301927012) (lf 2483200005) (lf 2483200005)) (node (lf 123705863938201) (lf 9371900851529957670964) (lf 123705863938201) (lf 123705863938201)) (node (lf 13356277955) (lf 8191210129628363997196) (lf 13356277955) (lf 13356277955)) (lf 55531914428452)) (node (node (lf 1695879) (lf 8486313005409049673752) (lf 1695879) (lf 1695879)) (node (lf 11879620745) (lf 8634085138372831739968) (lf 11879620745) (lf 11879620745)) (node (lf 14027432139) (lf 7969903251635556663322) (lf 14027432139) (lf 14027432139)) (lf 16174940336)) (node (node (lf 117110136283269) (lf 8412526031313100505116) (lf 117110136283269) (lf 117110136283269)) (node (lf 62126769446957) (lf 8634085144969901506636) (lf 62126769446957) (lf 62126769446957)) (lf 48384216432660) (lf 3162383)) (node (node (lf 837756402579759250) (lf 9371810775139363586092) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622745) (lf 9150639029324633423974) (lf 12416622745) (lf 12416622745)) (lf 1794205) (lf 3219847))) (node (node (node (lf 1122439) (lf 1144026463994478603) (lf 1122439) (lf 1122439)) (node (lf 2886000675) (lf 8855491096656953032756) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 7969714097152671875092) (lf 125907840311491) (lf 125907840311491)) (lf 127008828350631)) (node (node (lf 11879456909) (lf 9371810764144247308312) (lf 11879456909) (lf 11879456909)) (node (lf 102816082665643) (lf 131955086458956) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 7674728328156437577760) (lf 6375989319) (lf 6375989319)) (lf 8523817079)) (node (node (lf 13745439023113) (lf 116558702215196) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607917) (lf 8412724220483030745172) (lf 132504104607917) (lf 132504104607917)) (lf 16577667223) (lf 3211553)) (node (node (lf 88521223397517) (lf 8265096202707324796972) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 7969669054559328321544) (lf 105015911276699) (lf 105015911276699)) (lf 12913288357382577569822) (lf 10469212171))) (node (node (node (lf 614411) (lf 1144034160575987723) (lf 614411) (lf 614411)) (node (lf 10773132750418740527108) (lf 136351925076026) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13893165251) (lf 8191327227616722354196) (lf 13893165251) (lf 13893165251)) (lf 15772442827)) (node (node (lf 12013707411) (lf 9150503878454858579992) (lf 12013707411) (lf 12013707411)) (node (lf 26391299309580) (lf 136354072559706) (lf 26391299309580) (lf 26391299309580)) (node (lf 123709085573325) (lf 936859785516154954) (lf 123709085573325) (lf 123709085573325)) (lf 8121139288)) (node (node (lf 119307817394327) (lf 9371900838335818137628) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 9150666041026793046100) (lf 12148170899) (lf 12148170899)) (lf 53332287332377) (lf 3178801)) (node (node (lf 6375596059) (lf 9372062976718496792620) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405471) (lf 828743704692031500) (lf 106115691405471) (lf 106115691405471)) (lf 53332622901280) (lf 954862082686615563))))) (node (node (node (node (node (lf 155653) (lf 864793387331960843) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 7527136372163099492404) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866527) (lf 7674512144379207122956) (lf 140200551866527) (lf 140200551866527)) (lf 123710025179297)) (node (node (lf 112710479126669) (lf 1117015860944044043) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369281699) (lf 9150593969139103825978) (lf 15369281699) (lf 15369281699)) (node (lf 58829174317131) (lf 828750302432985110) (lf 58829174317131) (lf 58829174317131)) (lf 17114734827)) (node (node (lf 12013756563) (lf 8855392002071987912728) (lf 12013756563) (lf 12013756563)) (node (lf 95119232770189) (lf 131956428636256) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579089) (lf 7969930293024530235454) (lf 132505178579089) (lf 132505178579089)) (lf 136905708208312)) (node (node (lf 119307817394325) (lf 9150593952646429409308) (lf 119307817394325) (lf 119307817394325)) (node (lf 29140480991253) (lf 9150593986731289870426) (lf 29140480991253) (lf 29140480991253)) (lf 16711885013) (lf 3326257))) (node (node (node (lf 1597575) (lf 13690830855) (lf 1597575) (lf 1597575)) (node (lf 53330676293657) (lf 8412634130898297126964) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 7231862344203410636812) (lf 106115288670369) (lf 106115288670369)) (lf 15369789603)) (node (node (lf 385031) (lf 94568200896536) (lf 385031) (lf 385031)) (node (lf 10847144907794593103878) (lf 8412634137495366893632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053962173398212802) (lf 7674611231267590848538) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1080992568866095278)) (node (node (lf 117108257235091) (lf 9150638986443679940632) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 139654083887216) (lf 12819243183) (lf 12819243183)) (lf 1728707) (lf 3252619)) (node (node (lf 50031738740763) (lf 7822230229749414133804) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228177943) (lf 9150639026026098540640) (lf 4228177943) (lf 4228177943)) (lf 14967070923) (lf 3342675))) (node (node (node (lf 13221568645) (lf 16107044871) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454617) (lf 8412724202890844700724) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161600707) (lf 828744804740546580) (lf 14161600707) (lf 14161600707)) (lf 125909249589412)) (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (node (lf 96768164659336) (lf 9371972915721065496640) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027432133) (lf 7010528447911373914144) (lf 14027432133) (lf 14027432133)) (lf 811059)) (node (node (lf 7822230220957683957892) (lf 7084387479601361141788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124835161333661712) (lf 8855464088253328293964) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 119311307415701) (lf 3326223)) (node (node (lf 1286173) (lf 125355869110316) (lf 1286173) (lf 1286173)) (node (lf 136902151184537) (lf 9372063010803357253738) (lf 136902151184537) (lf 136902151184537)) (lf 1745053) (lf 918817891967762443))) (node (node (node (lf 9739988966106397196292) (lf 1080980467862077524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11476983971) (lf 105565599039546) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 936849887495585812) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129454243941)) (node (node (lf 11879587985) (lf 125354526933016) (lf 11879587985) (lf 11879587985)) (node (lf 129205167022243) (lf 125358553464916) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 972878685722574886) (lf 13893198023) (lf 13893198023)) (lf 974951)) (node (node (lf 18143619751945) (lf 128653330300956) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607889) (lf 9371954912317672259668) (lf 132504104607889) (lf 132504104607889)) (lf 14966907031) (lf 3227941)) (node (node (lf 10805813397) (lf 9150566939844758159404) (lf 10805813397) (lf 10805813397)) (node (lf 104466155389082) (lf 7305766411889671651336) (lf 104466155389082) (lf 104466155389082)) (lf 17114587355) (lf 864785690750451723)))) (node (node (node (node (lf 286731) (lf 1116994970222805003) (lf 286731) (lf 286731)) (node (lf 12819095707) (lf 112162266251316) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 5682272791614206427148) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 123709622460577)) (node (node (lf 112711552966797) (lf 1117018059967332363) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611185285) (lf 112163071557696) (lf 11611185285) (lf 11611185285)) (node (lf 58829979607107) (lf 972878684648833046) (lf 58829979607107) (lf 58829979607107)) (lf 16175128783)) (node (node (lf 29139004465171) (lf 8412697165899917639704) (lf 29139004465171) (lf 29139004465171)) (node (lf 96768634470540) (lf 128658162139236) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080978823360118928) (lf 999903577860980798) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8523792478)) (node (node (lf 101715631349897) (lf 9150611967044938924060) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557064724) (lf 9150621008329054142554) (lf 3557064724) (lf 3557064724)) (lf 16711884953) (lf 3162439))) (node (node (node (lf 873787397950718084) (lf 14227767307) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87046201075363972919787536) (lf 8043735278220454035508) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115221553312) (lf 7453250294686092181516) (lf 106115221553312) (lf 106115221553312)) (lf 15772442819)) (node (node (lf 81605370723245044590002182) (lf 8264916047727113371672) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879637157) (lf 9371900858127027437632) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 909828290133966874) (lf 42336231399437) (lf 42336231399437)) (lf 1974385)) (node (node (lf 99516339658901) (lf 94568469331996) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433771) (lf 8412670172889455689804) (lf 1433771) (lf 1433771)) (lf 1744981) (lf 3326211)) (node (node (lf 85232590957989897410068490) (lf 7084387488397454164012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 64875347197990) (lf 9372063005305799114848) (lf 64875347197990) (lf 64875347197990)) (lf 122610245066907) (lf 3318163))) (node (node (node (lf 11074183301) (lf 16644104312) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671624773784) (lf 9150593965840568942644) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8338874188302428700867) (lf 6051252713483388846100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 57731273482279)) (node (node (lf 3288473609) (lf 7527136356769936703512) (lf 3288473609) (lf 3288473609)) (node (lf 1400875) (lf 9372062987713613070400) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 972878685319921696) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023635)) (node (node (lf 10256524826167014998022) (lf 105563585773596) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953460911) (lf 9371981929517390020684) (lf 12953460911) (lf 12953460911)) (lf 14564352199) (lf 3277079)) (node (node (lf 18143888187405) (lf 136350985551916) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 5534689829625983565832) (lf 34638576050203) (lf 34638576050203)) (lf 53332690034767) (lf 1008889885857349643))) (node (node (node (lf 1188963496839159814) (lf 1144030862041055243) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839556) (lf 8191210134026410508308) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1621361844068098150)) (node (node (lf 1204243) (lf 136349643374616) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 136353669906516) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1695943) (lf 7969849217236121141290) (lf 1695943) (lf 1695943)) (lf 17114783975)) (node (node (lf 396334361072549908) (lf 8412634117704157593628) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 3959857203) (lf 9371972926716181774420) (lf 3959857203) (lf 3959857203)) (lf 999917878626533526) (lf 3227943)) (node (node (lf 1302559) (lf 9150593961442522431532) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 5534689831825006821388) (lf 4362592315) (lf 4362592315)) (lf 9371954918371161129118) (lf 1116987273641295883)))) (node (node (node (node (lf 548899) (lf 12885426187) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 125356405981236) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 6272586616372495335436) (lf 35738356162593) (lf 35738356162593)) (lf 7181475939)) (node (node (lf 918828892453732493) (lf 1144046255204073483) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15369281669) (lf 125357211287616) (lf 15369281669) (lf 15369281669)) (node (lf 120410282221763) (lf 7010483408616565243930) (lf 120410282221763) (lf 120410282221763)) (lf 17114685671)) (node (node (lf 46731190542357) (lf 8486511163792654336024) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 128658296356966) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 936856481612562500) (lf 6107603027) (lf 6107603027)) (lf 17114783967)) (node (node (lf 6789122479188201341064) (lf 9371981903129110954012) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 9150666044325327929434) (lf 101716973625493) (lf 101716973625493)) (lf 1117015867454554264) (lf 3293511))) (node (node (node (lf 2483101701) (lf 15033491552) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454623) (lf 8634031088580233429044) (lf 123708011454623) (lf 123708011454623)) (node (lf 6644342851) (lf 936849886958714892) (lf 6644342851) (lf 6644342851)) (lf 57731139018789)) (node (node (lf 1695889) (lf 7822230218754297856024) (lf 1695889) (lf 1695889)) (node (lf 11879637129) (lf 9150566950839874437184) (lf 11879637129) (lf 11879637129)) (node (lf 42336164282380) (lf 882790196339834906) (lf 42336164282380) (lf 42336164282380)) (lf 7583957040)) (node (node (lf 117110136316053) (lf 7084360458003596869660) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 8412697194487219961932) (lf 1450033) (lf 1450033)) (lf 48384216547396) (lf 3260681)) (node (node (lf 102815008776339) (lf 105564659515436) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526453) (lf 9150666049822886068324) (lf 12953526453) (lf 12953526453)) (lf 1843419) (lf 3285391))) (node (node (node (lf 188423) (lf 981896874993221643) (lf 188423) (lf 188423)) (node (lf 1335331) (lf 9150611980239078457396) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 7231844334202947633172) (lf 55531042086981) (lf 55531042086981)) (lf 531481937547378726)) (node (node (lf 5436219409) (lf 8486367048604578218008) (lf 5436219409) (lf 5436219409)) (node (lf 90067113590792198824411146) (lf 125358016593996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 7674701306558673305632) (lf 6376005711) (lf 6376005711)) (lf 1728691)) (node (node (lf 711652314142883974) (lf 9150449837458353291292) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879686289) (lf 8265123246295321624660) (lf 11879686289) (lf 11879686289)) (lf 14967054487) (lf 3244315)) (node (node (lf 15944663597068) (lf 8265060173910305767468) (lf 15944663597068) (lf 15944663597068)) (node (lf 34088820228122) (lf 666607518621007880) (lf 34088820228122) (lf 34088820228122)) (lf 12913288357932669026334) (lf 810733703893778460))) (node (node (node (lf 106507) (lf 1053962166686400523) (lf 106507) (lf 106507)) (node (lf 55528894275619) (lf 126456320278586) (lf 55528894275619) (lf 55528894275619)) (node (lf 1468229558381068294) (lf 909808495569223700) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 7181451306)) (node (node (lf 1812127763) (lf 8265060162915189489688) (lf 1812127763) (lf 1812127763)) (node (lf 24741897609229) (lf 126458467762266) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 104465953521726) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 66528440295513)) (node (node (lf 119307280507029) (lf 8486457122796149047324) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840787) (lf 8855491114249139077204) (lf 3959840787) (lf 3959840787)) (lf 1108007568218308758) (lf 3162411)) (node (node (lf 6375612447) (lf 9150620983040286703660) (lf 6375612447) (lf 6375612447)) (node (lf 8523358271) (lf 6124985642184786214924) (lf 8523358271) (lf 8523358271)) (lf 53332689952801) (lf 12080021515)))) (node (node (node (node (lf 1335429) (lf 1008911876090232843) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 136351522422836) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362469408) (lf 7674539165976971395084) (lf 4362469408) (lf 4362469408)) (lf 7181459491)) (node (node (lf 385041) (lf 8486204919017992585240) (lf 385041) (lf 385041)) (node (lf 125906229436549) (lf 136352327729216) (lf 125906229436549) (lf 125906229436549)) (node (lf 981897982156300482) (lf 7453232287984164061210) (lf 981897982156300482) (lf 981897982156300482)) (lf 17114652879)) (node (node (lf 46732801187861) (lf 9371954879332323426328) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 131957099724906) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 8191291226307494019142) (lf 1745107) (lf 1745107)) (lf 3162371)) (node (node (lf 7969822190145161576584) (lf 9372026939125384740892) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 99517749035156) (lf 9150612004428334268512) (lf 99517749035156) (lf 99517749035156)) (lf 51683154083914) (lf 3178833))) (node (node (node (lf 4630814725) (lf 15301640203) (lf 4630814725) (lf 4630814725)) (node (lf 106113677893777) (lf 8265123228703135580212) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624713411) (lf 7674755338759085572108) (lf 13624713411) (lf 13624713411)) (lf 57181383196708)) (node (node (lf 1433759) (lf 8633886957998994522136) (lf 1433759) (lf 1433759)) (node (lf 12416491657) (lf 9150593972437638709312) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082829) (lf 8191264180520473935898) (lf 114912724082829) (lf 114912724082829)) (lf 974947)) (node (node (lf 6641530511650192507012) (lf 8486313007608072929308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446929) (lf 8855446073854818779212) (lf 62126769446929) (lf 62126769446929)) (lf 119311307530389) (lf 3211535)) (node (node (lf 981871590655615122) (lf 112161729380396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622837) (lf 9150666050922397696102) (lf 16711622837) (lf 16711622837)) (lf 1843413) (lf 702645113813434392))) (node (node (node (lf 1237127) (lf 981901273039798283) (lf 1237127) (lf 1237127)) (node (lf 11208532131) (lf 9150639001836842729524) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 828752501322055700) (lf 125908377182403) (lf 125908377182403)) (lf 16577781959)) (node (node (lf 14026940557) (lf 112160387203096) (lf 14026940557) (lf 14026940557)) (node (lf 102815948431523) (lf 136353133035596) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 7969885240535582031904) (lf 14027448523) (lf 14027448523)) (lf 8121147495)) (node (node (lf 48929945346069) (lf 119857237147676) (lf 48929945346069) (lf 48929945346069)) (node (lf 132503030833297) (lf 8486511196778003169364) (lf 132503030833297) (lf 132503030833297)) (lf 14967005383) (lf 3244321)) (node (node (lf 10805813403) (lf 8634031084182186917932) (lf 10805813403) (lf 10805813403)) (node (lf 105015911211163) (lf 828750301493461000) (lf 105015911211163) (lf 105015911211163)) (lf 15101321423) (lf 954848891969896476))) (node (node (node (lf 1155085) (lf 1026943867054456839) (lf 1155085) (lf 1155085)) (node (lf 10773348923200854310916) (lf 139650460008506) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777987) (lf 972858890352525332) (lf 15503777987) (lf 15503777987)) (lf 15772442795)) (node (node (lf 14161191059) (lf 8043735262827291246616) (lf 14161191059) (lf 14161191059)) (node (lf 24741830492172) (lf 139652607492186) (lf 24741830492172) (lf 24741830492172)) (node (lf 132505178595533) (lf 114361558171728) (lf 132505178595533) (lf 132505178595533)) (lf 8121024600)) (node (node (lf 101715094462601) (lf 8634058096983858167836) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824099) (lf 9372026969911710318676) (lf 12550824099) (lf 12550824099)) (lf 66526426865689) (lf 3211569)) (node (node (lf 4228112407) (lf 7084387492795500675124) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117051) (lf 7010429357724455305228) (lf 140200686117051) (lf 140200686117051)) (lf 53332622835744) (lf 981883680853491723))))) (node (node (node (node (node (lf 286725) (lf 954865381221548043) (lf 286725) (lf 286725)) (node (lf 12819112095) (lf 7822284277342989189172) (lf 12819112095) (lf 12819112095)) (node (lf 864796144299262110) (lf 7969660049559096819724) (lf 864796144299262110) (lf 864796144299262110)) (lf 123710025113761)) (node (node (lf 112711552868493) (lf 1144037459110920203) (lf 112711552868493) (lf 112711552868493)) (node (lf 125905692565667) (lf 9371972912422530613306) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829040083011) (lf 7969714098252183502870) (lf 58829040083011) (lf 58829040083011)) (lf 16175161551)) (node (node (lf 14161240211) (lf 9150539907251877609496) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 136354475212896) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353681) (lf 8191291221909447508030) (lf 132506252353681) (lf 132506252353681)) (lf 136905708208312)) (node (node (lf 101715094446217) (lf 9371954881531346681884) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557179428) (lf 9371954915616207143002) (lf 3557179428) (lf 3557179428)) (lf 14564368537) (lf 3350935))) (node (node (node (lf 1335443) (lf 13690830859) (lf 1335443) (lf 1335443)) (node (lf 53330676293649) (lf 8633995059783214399540) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115624272048) (lf 7453232280287582666764) (lf 106115624272048) (lf 106115624272048)) (lf 15772475619)) (node (node (lf 385055) (lf 7527046284777389129752) (lf 385055) (lf 385055)) (node (lf 15503515811) (lf 9150503900445091135552) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 7969759136447480545306) (lf 1679437) (lf 1679437)) (lf 1144046262452601006)) (node (node (lf 99516339626131) (lf 9150666008041444212760) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450159) (lf 139654620758136) (lf 1450159) (lf 1450159)) (lf 1728659) (lf 3260675)) (node (node (lf 50031738707987) (lf 8264952087519248678956) (lf 50031738707987) (lf 50031738707987)) (node (lf 7986470951) (lf 9371999954911015813216) (lf 7986470951) (lf 7986470951)) (lf 14967070875) (lf 3342681))) (node (node (node (lf 10000375941) (lf 16107233392) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454609) (lf 8486511179185817124916) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235342531) (lf 7969669061156398088212) (lf 15235342531) (lf 15235342531)) (lf 125909249589412)) (node (node (lf 1140957193) (lf 9150422813661565763608) (lf 1140957193) (lf 1140957193)) (node (lf 101166211170440) (lf 9150620994035402981440) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724033677) (lf 7969759139746015428640) (lf 114912724033677) (lf 114912724033677)) (lf 679987)) (node (node (lf 7822230220957885309060) (lf 102265050841116) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702701) (lf 9150611993433217990732) (lf 11879702701) (lf 11879702701)) (lf 14295802005) (lf 3195157)) (node (node (lf 18143888236565) (lf 126455380754476) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622809) (lf 9372063014101892137072) (lf 16711622809) (lf 16711622809)) (lf 1679517) (lf 954846692946640920))) (node (node (node (lf 9739988966106397196292) (lf 1080980466318344203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12013854883) (lf 8412580091001303466042) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 972878684514615316) (lf 954875284410613892) (lf 954875284410613892)) (lf 66527500755045)) (node (node (lf 14027071633) (lf 126454038577176) (lf 14027071633) (lf 14027071633)) (node (lf 837765199746654370) (lf 126458065109076) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972619) (lf 101166210678822) (lf 14966972619) (lf 14966972619)) (lf 17114800375)) (node (node (lf 48930482233365) (lf 131951865233436) (lf 48930482233365) (lf 48930482233365)) (node (lf 8855301943827497320592) (lf 8486529211176512684116) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 16577716375) (lf 3309861)) (node (node (lf 10805813389) (lf 9371927868729675431980) (lf 10805813389) (lf 10805813389)) (node (lf 102816283967642) (lf 7674701293364533772296) (lf 102816283967642) (lf 102816283967642)) (lf 14967070879) (lf 11543830572)))) (node (node (node (node (lf 548875) (lf 1144016568389681163) (lf 548875) (lf 548875)) (node (lf 14966579355) (lf 116560312827956) (lf 14966579355) (lf 14966579355)) (node (lf 1144019871287591070) (lf 5903633720499123699724) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1013431976446263456)) (node (node (lf 774704907479523460) (lf 1144039658134208523) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15369347237) (lf 116561118134336) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 101165136936982) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175128751)) (node (node (lf 46731190509587) (lf 8855419023669752184856) (lf 46731190509587) (lf 46731190509587)) (node (lf 95119165653132) (lf 131956697071716) (lf 95119165653132) (lf 95119165653132)) (node (lf 1080987069898670224) (lf 909834883848290372) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8523792446)) (node (node (lf 119307817394313) (lf 9371972895929856196636) (lf 119307817394313) (lf 119307817394313)) (node (lf 101716973740197) (lf 8855491117547673960538) (lf 101716973740197) (lf 101716973740197)) (lf 136904298930389) (lf 3211591))) (node (node (node (lf 1089541) (lf 14630838362) (lf 1089541) (lf 1089541)) (node (lf 88521357631641) (lf 8265096207105371308084) (lf 88521357631641) (lf 88521357631641)) (node (lf 1597507) (lf 7453277316283856453644) (lf 1597507) (lf 1597507)) (lf 15772442787)) (node (node (lf 1187975) (lf 9150359763266782461976) (lf 1187975) (lf 1187975)) (node (lf 12416508069) (lf 8265123235300205346880) (lf 12416508069) (lf 12416508069)) (node (lf 44535388872717) (lf 972878684917268506) (lf 44535388872717) (lf 44535388872717)) (lf 62129454063665)) (node (node (lf 117108525703317) (lf 8412490002516081475612) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 8634031101774372962380) (lf 12819226791) (lf 12819226791)) (lf 48933972369429) (lf 3178761)) (node (node (lf 102815008792731) (lf 102266124582956) (lf 102815008792731) (lf 102815008792731)) (node (lf 64875347197974) (lf 8634112179761805312100) (lf 64875347197974) (lf 64875347197974)) (lf 122610245001371) (lf 3342687))) (node (node (node (lf 13221666949) (lf 16643981323) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624773776) (lf 9371954894725486215220) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1613893) (lf 6125039689778361270292) (lf 1613893) (lf 1613893)) (lf 65427989127207)) (node (node (lf 5435957257) (lf 7822284261949826400280) (lf 5435957257) (lf 5435957257)) (node (lf 58827831877675) (lf 116561923440716) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 101165808025632) (lf 1695823) (lf 1695823)) (lf 2023603)) (node (node (lf 10268893331) (lf 8412580074508629049372) (lf 10268893331) (lf 10268893331)) (node (lf 16174686383) (lf 9150639015030982262860) (lf 16174686383) (lf 16174686383)) (lf 14564352151) (lf 3326231)) (node (node (lf 144131132739452940) (lf 139649520484396) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 32439015923739) (lf 5903624711100845686792) (lf 32439015923739) (lf 32439015923739)) (lf 69825498701915) (lf 1053925882802143243))) (node (node (node (lf 9731907717) (lf 1008926169741606919) (lf 9731907717) (lf 9731907717)) (node (lf 8338730055520019054755) (lf 119859250413626) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 891794097059708948) (lf 1630279) (lf 1630279)) (lf 1621361844068098148)) (node (node (lf 1543675923) (lf 139648178307096) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 139652204838996) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1827023) (lf 8191210146121038413866) (lf 1827023) (lf 1827023)) (lf 2089207)) (node (node (lf 88520954929301) (lf 8633995046589074866204) (lf 88520954929301) (lf 88520954929301)) (node (lf 483379) (lf 8634112170965712289876) (lf 483379) (lf 483379)) (lf 1108007568621060246) (lf 3260711)) (node (node (lf 2214846491) (lf 9371954890327439704108) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 5682263784414951669772) (lf 69823350956091) (lf 69823350956091)) (lf 1843297) (lf 1144008871808172043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868683179196480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362584112) (lf 7010456379322219577356) (lf 4362584112) (lf 4362584112)) (lf 7181492323)) (node (node (lf 918828892453707908) (lf 1144050653250650123) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517413499013) (lf 126456722931776) (lf 99517413499013) (lf 99517413499013)) (node (lf 129206375243971) (lf 7305631313796454940698) (lf 129206375243971) (lf 129206375243971)) (lf 15772475599)) (node (node (lf 46732801155093) (lf 8634085116382599184408) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 131956831289446) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 999906876395864132) (lf 6107586627) (lf 6107586627)) (lf 17114783935)) (node (node (lf 7969714099905612644488) (lf 9150638988642703196188) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101167217918116) (lf 9372063002007264231514) (lf 101167217918116) (lf 101167217918116)) (lf 1794139) (lf 3342663))) (node (node (node (lf 4630585349) (lf 15033171979) (lf 4630585349) (lf 4630585349)) (node (lf 88521223381137) (lf 8855392017465150701620) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033746499) (lf 999900281742016524) (lf 5033746499) (lf 5033746499)) (lf 57181383442500)) (node (node (lf 1302663) (lf 8043591147639215128600) (lf 1302663) (lf 1302663)) (node (lf 12416508041) (lf 8412724209487914467392) (lf 12416508041) (lf 12416508041)) (node (lf 43985633050636) (lf 7453376403172240179226) (lf 43985633050636) (lf 43985633050636)) (lf 62129386946608)) (node (node (lf 99516339626117) (lf 98966515908636) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737416622125) (lf 9150566957436944203852) (lf 35737416622125) (lf 35737416622125)) (lf 48384216547348) (lf 3293449)) (node (node (lf 120409073901723) (lf 7822284272944942678060) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288703129) (lf 9372026978707803340900) (lf 106115288703129) (lf 106115288703129)) (lf 1794261) (lf 3252619))) (node (node (node (lf 319495) (lf 1008918473160097803) (lf 319495) (lf 319495)) (node (lf 2617548835) (lf 9371972909123995729972) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128261) (lf 7305631310497920057364) (lf 46734412128261) (lf 46734412128261)) (lf 15504007367)) (node (node (lf 9731940489) (lf 8633941001194523066392) (lf 9731940489) (lf 9731940489)) (node (lf 90068884478223274941366282) (lf 126457528238156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 7969849211738563002400) (lf 5302214727) (lf 5302214727)) (lf 135255098540210)) (node (node (lf 1253401) (lf 9371810766343270563868) (lf 1253401) (lf 1253401)) (node (lf 16174686381) (lf 8634058127770183745620) (lf 16174686381) (lf 16174686381)) (lf 16577667271) (lf 3277083)) (node (node (lf 17594132365324) (lf 9150503889449974857772) (lf 17594132365324) (lf 17594132365324)) (node (lf 32438948806682) (lf 5903633718300100444168) (lf 32438948806682) (lf 32438948806682)) (lf 105785658228184424664121374) (lf 810733698323546123))) (node (node (node (lf 221195) (lf 1080983764853276683) (lf 221195) (lf 221195)) (node (lf 29140078338053) (lf 128655343566906) (lf 29140078338053) (lf 29140078338053)) (node (lf 1468229558850871302) (lf 7969930269934786052116) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 7181254698)) (node (node (lf 10134659219) (lf 8412634115505134338072) (lf 10134659219) (lf 10134659219)) (node (lf 26941055082509) (lf 128657491050586) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 909834889216999492) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 66528373178456)) (node (node (lf 88520954929289) (lf 8634031075386093895708) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550840499) (lf 9150639019429028773972) (lf 12550840499) (lf 12550840499)) (lf 1777753) (lf 3195179)) (node (node (lf 2080595991) (lf 9150638997438796218412) (lf 2080595991) (lf 2080595991)) (node (lf 8523341883) (lf 6272559594774731063308) (lf 8523341883) (lf 8523341883)) (lf 53332287299617) (lf 918833289090400308)))) (node (node (node (node (lf 1597573) (lf 1026926274868150283) (lf 1597573) (lf 1597573)) (node (lf 35736342732825) (lf 139650057355316) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691389105) (lf 7010483400919983849484) (lf 106115691389105) (lf 106115691389105)) (lf 15504023779)) (node (node (lf 647185) (lf 8633778871607937433624) (lf 647185) (lf 647185)) (node (lf 8412526040113556504708) (lf 139650862661696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053955576194228418) (lf 6494019610548032061466) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 17114652847)) (node (node (lf 46732801122309) (lf 9150611964845915668504) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228243495) (lf 136355146301546) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 8191291228506517274698) (lf 14295916739) (lf 14295916739)) (lf 3187075)) (node (node (lf 7969822190145161560200) (lf 9372062967922403770396) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101167217803412) (lf 9371972933313251541088) (lf 101167217803412) (lf 101167217803412)) (lf 51683154083866) (lf 3211601))) (node (node (node (lf 9463472261) (lf 15436144742) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454621) (lf 8412697181293080428596) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161584323) (lf 7969903243938975268876) (lf 14161584323) (lf 14161584323)) (lf 125909316706469)) (node (node (lf 1695903) (lf 9150395792063801491480) (lf 1695903) (lf 1695903)) (node (lf 12416589961) (lf 9371954901322555981888) (lf 12416589961) (lf 12416589961)) (node (lf 13758980293) (lf 909811794104107034) (lf 13758980293) (lf 13758980293)) (lf 974931)) (node (node (lf 7822122132367603810436) (lf 8633886960198017777692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11215908654132681342992) (lf 9150593979034708475980) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 117112149942421) (lf 3244303)) (node (node (lf 981886983952629915) (lf 116559775957036) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136901614280857) (lf 9372063008604333998182) (lf 136901614280857) (lf 136901614280857)) (lf 1843405) (lf 810731504870522904))) (node (node (node (lf 1368199) (lf 1008922873824018516) (lf 1368199) (lf 1368199)) (node (lf 11476967587) (lf 9371999930721760002100) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 7010528441314304147476) (lf 125908377247941) (lf 125908377247941)) (lf 16577781927)) (node (node (lf 10805715081) (lf 116558433779736) (lf 10805715081) (lf 10805715081)) (node (lf 129204227498147) (lf 139651667968076) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 972865487422292000) (lf 14027448519) (lf 14027448519)) (lf 991351)) (node (node (lf 18143619768329) (lf 123155772080156) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953460881) (lf 8634085149367948017748) (lf 12953460881) (lf 12953460881)) (lf 14967005335) (lf 3277089)) (node (node (lf 86322065875085) (lf 9150539918246993887276) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 7969714090555602108424) (lf 102816351084699) (lf 102816351084699)) (lf 17114603743) (lf 1116978478555529244))) (node (node (node (lf 42334217805837) (lf 1026943867054456843) (lf 42334217805837) (lf 42334217805837)) (node (lf 10773348927598900822020) (lf 9150539925943575281722) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503843527) (lf 6272586621870053474326) (lf 15503843527) (lf 15503843527)) (lf 15772246187)) (node (node (lf 10403111059) (lf 8412670144302153367576) (lf 10403111059) (lf 10403111059)) (node (lf 26391299260428) (lf 125359358771296) (lf 26391299260428) (lf 26391299260428)) (node (lf 132506252353743) (lf 118759604682840) (lf 132506252353743) (lf 132506252353743)) (lf 136905775325369)) (node (node (lf 119307280507017) (lf 8412724189696705167388) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824083) (lf 9372062998708729348180) (lf 12550824083) (lf 12550824083)) (lf 66526963769369) (lf 3244337)) (node (node (lf 6375596055) (lf 102266661453876) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117039) (lf 7231790286609372577804) (lf 140200686117039) (lf 140200686117039)) (lf 53332220182560) (lf 1026919677798285323))))) (node (node (node (node (node (lf 548869) (lf 981886979388424203) (lf 548869) (lf 548869)) (node (lf 14966595743) (lf 8043645206227906461748) (lf 14966595743) (lf 14966595743)) (node (lf 1144019871287689390) (lf 8191020978444014092300) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 15101272273)) (node (node (lf 95118293049477) (lf 1053967664244621323) (lf 95118293049477) (lf 95118293049477)) (node (lf 125906229436579) (lf 9150666026733141884986) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 7010528442413815775254) (lf 58829979623499) (lf 58829979623499)) (lf 16175161519)) (node (node (lf 7748434236364146507923) (lf 9371900836136794882072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 792728653582860428) (lf 139653010145376) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670284) (lf 8191327250706466537534) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16711876792)) (node (node (lf 119307280490633) (lf 8486529180390187106332) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557179412) (lf 8634103167064992415834) (lf 3557179412) (lf 3557179412)) (lf 16711950553) (lf 3178821))) (node (node (node (lf 1597587) (lf 14227767303) (lf 1597587) (lf 1597587)) (node (lf 87045020344130017658339344) (lf 9150503893848021368884) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115624272032) (lf 828755799320117260) (lf 106115624272032) (lf 106115624272032)) (lf 15504007363)) (node (node (lf 647199) (lf 7822194189957278826520) (lf 647199) (lf 647199)) (node (lf 15503581351) (lf 8634031095177303195712) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 8191120065332397817882) (lf 44535388921925) (lf 44535388921925)) (lf 1144046262184165550)) (node (node (lf 117110136283283) (lf 9372062965723380514840) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 8043735291414593568844) (lf 11745452199) (lf 11745452199)) (lf 14698569923) (lf 3293443)) (node (node (lf 85231410240267290920763402) (lf 8633886968994110799916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7986470935) (lf 9150666047623862812768) (lf 7986470935) (lf 7986470935)) (lf 14698569931) (lf 3162463))) (node (node (node (lf 11074117765) (lf 16107044875) (lf 11074117765) (lf 11074117765)) (node (lf 7084274890716363292816) (lf 8634085131775761973300) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14161633475) (lf 7010456383720266088468) (lf 14161633475) (lf 14161633475)) (lf 15369535652)) (node (node (lf 3288473613) (lf 9371783742546483036184) (lf 3288473613) (lf 3288473613)) (node (lf 101166882275464) (lf 9150639008433912496192) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027432077) (lf 855785095008075808) (lf 14027432077) (lf 14027432077)) (lf 64877763379250)) (node (node (lf 1237015) (lf 9150422815860589019164) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 8855473095452583051340) (lf 106114751783085) (lf 106114751783085)) (lf 972894631594852500) (lf 3162391)) (node (node (lf 18143888236557) (lf 128654404042796) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116998273120764056) (lf 5460866824533992112136) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1008926177527169180) (lf 954846689523597323))) (node (node (node (lf 1188959098322862084) (lf 1117009264881107028) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15235080355) (lf 9150449853951027707962) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 7305766418486741418004) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 66528037642343)) (node (node (lf 14027202705) (lf 128653061865496) (lf 14027202705) (lf 14027202705)) (node (lf 1053937981860438178) (lf 128657088397396) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1695947) (lf 8191246172719034187814) (lf 1695947) (lf 1695947)) (lf 16712130791)) (node (node (lf 48929945329673) (lf 136349911810076) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466419) (lf 8634103163766457532500) (lf 1466419) (lf 1466419)) (lf 16577519767) (lf 3162407)) (node (node (lf 10537312397) (lf 8412724198492798189612) (lf 10537312397) (lf 10537312397)) (node (lf 855786745484361882) (lf 8191210127429340741640) (lf 855786745484361882) (lf 855786745484361882)) (lf 17114587343) (lf 954857684640038923)))) (node (node (node (node (lf 286739) (lf 12885426183) (lf 286739) (lf 286739)) (node (lf 12819095703) (lf 119858847760436) (lf 12819095703) (lf 12819095703)) (node (lf 1144019321196232862) (lf 7453160222693544607756) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1859683)) (node (node (lf 918820095555379332) (lf 1117021358502264843) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12148056197) (lf 119859653066816) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 972859989864153110) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17114734799)) (node (node (lf 46732801122323) (lf 9150566928849641881624) (lf 46732801122323) (lf 46732801122323)) (node (lf 96768634421388) (lf 136354743648356) (lf 96768634421388) (lf 96768634421388)) (node (lf 1080987069898653840) (lf 7969930296323065118788) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 69826907979838)) (node (node (lf 119309428072601) (lf 8634112140179386712092) (lf 119309428072601) (lf 119309428072601)) (node (lf 101716973740181) (lf 9150639022727563657306) (lf 101716973740181) (lf 101716973740181)) (lf 136903762026649) (lf 3227975))) (node (node (node (lf 872488965) (lf 14630469643) (lf 872488965) (lf 872488965)) (node (lf 106113677910173) (lf 8412670159695316156468) (lf 106113677910173) (lf 106113677910173)) (node (lf 4765294659) (lf 882806691430170636) (lf 4765294659) (lf 4765294659)) (lf 8634112179769926238370)) (node (node (lf 1302673) (lf 98966247473176) (lf 1302673) (lf 1302673)) (node (lf 11208532105) (lf 8412697187890150195264) (lf 11208532105) (lf 11208532105)) (node (lf 43985633099844) (lf 7305766421785276301338) (lf 43985633099844) (lf 43985633099844)) (lf 7584153680)) (node (node (lf 99516071190661) (lf 8633850931400998748188) (lf 99516071190661) (lf 99516071190661)) (node (lf 1433767) (lf 9150539935839179931724) (lf 1433767) (lf 1433767)) (lf 46734814781461) (lf 3211529)) (node (node (lf 102814874558611) (lf 9150422824656682041388) (lf 102814874558611) (lf 102814874558611)) (node (lf 64874541793302) (lf 9150621013826612281444) (lf 64874541793302) (lf 64874541793302)) (lf 120410684874907) (lf 3309929))) (node (node (node (lf 13221798021) (lf 17046757502) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624741008) (lf 8486529193584326639668) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 46734412128323) (lf 828750302298767380) (lf 46734412128323) (lf 46734412128323)) (lf 57731273252903)) (node (node (lf 3288604689) (lf 8265006119719660945432) (lf 3288604689) (lf 3288604689)) (node (lf 58827831894059) (lf 119860458373196) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 7305766425083811184672) (lf 5436465227) (lf 5436465227)) (lf 1859795)) (node (node (lf 10671562903) (lf 8486367050803601473564) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607919) (lf 9150666036628746534988) (lf 132504104607919) (lf 132504104607919)) (lf 14967054535) (lf 3162395)) (node (node (lf 17594132414484) (lf 7822338316140471222316) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820293674) (lf 828743704423596040) (lf 34088820293674) (lf 34088820293674)) (lf 53332690034719) (lf 1116976279532273688))) (node (node (node (lf 10268844169) (lf 1008926169741606923) (lf 10268844169) (lf 10268844169)) (node (lf 1351717) (lf 123157785346106) (lf 1351717) (lf 1351717)) (node (lf 1468216364241534982) (lf 7674755343157132083220) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 1925227)) (node (node (lf 1812111379) (lf 7822338305145354944536) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 123159932829786) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 891817192172601406) (lf 1712209) (lf 1712209)) (lf 2023655)) (node (node (lf 84122774184073) (lf 9371864809538799108124) (lf 84122774184073) (lf 84122774184073)) (node (lf 417827) (lf 8855473099850629562452) (lf 417827) (lf 417827)) (lf 1108004269683425430) (lf 3309863)) (node (node (lf 2214846487) (lf 9150611975841031946284) (lf 2214846487) (lf 2214846487)) (node (lf 4362592303) (lf 5903624713299868942348) (lf 4362592303) (lf 4362592303)) (lf 53332690018385) (lf 864790088797028363)))) (node (node (node (node (lf 1106053) (lf 954868679756480523) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 128654940913716) (lf 1318945) (lf 1318945)) (node (lf 4362584096) (lf 7305604284502109274124) (lf 4362584096) (lf 4362584096)) (lf 6913024035)) (node (node (lf 139275) (lf 85772107743256) (lf 139275) (lf 139275)) (node (lf 125906229502117) (lf 128655746220096) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314784459) (lf 7453205266386399789082) (lf 129207314784459) (lf 129207314784459)) (lf 17114685647)) (node (node (lf 29139004465157) (lf 8855446045267516456984) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 7674755370644922777670) (lf 6107586579) (lf 6107586579)) (lf 17114587327)) (node (node (lf 7969822190145161576596) (lf 9371999917527620468764) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101167217918100) (lf 8486529217773582450784) (lf 101167217918100) (lf 101167217918100)) (lf 52232909840411) (lf 3195211))) (node (node (node (lf 1409392645) (lf 15301640199) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893785) (lf 9150539922645040398388) (lf 106113677893785) (lf 106113677893785)) (node (lf 5570650179) (lf 7453340366678639755276) (lf 5570650179) (lf 5570650179)) (lf 57181383442468)) (node (node (lf 1433735) (lf 8412526029114077249560) (lf 1433735) (lf 1433735)) (node (lf 12416589989) (lf 8486511185782886891584) (lf 12416589989) (lf 12416589989)) (node (lf 114912724082885) (lf 8191246166121964421146) (lf 114912724082885) (lf 114912724082885)) (lf 16174948529)) (node (node (lf 117110136348821) (lf 7527082315773431414812) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416605713) (lf 8412724216084984234060) (lf 35737416605713) (lf 35737416605713)) (lf 46734747664404) (lf 3326217)) (node (node (lf 120409073868947) (lf 9150449846254446313516) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184565) (lf 9372063007504822370404) (lf 136902151184565) (lf 136902151184565)) (lf 1794253) (lf 3187075))) (node (node (node (lf 581639) (lf 1053954470104891403) (lf 581639) (lf 581639)) (node (lf 2885984291) (lf 8634112153373526245428) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512599404548) (lf 7674566191972782178324) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15504007335)) (node (node (lf 10805715085) (lf 9150449835259330035736) (lf 10805715085) (lf 10805715085)) (node (lf 90068884532267569981440010) (lf 128656551526476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 8191210140623480274976) (lf 6375989323) (lf 6375989323)) (lf 2023543)) (node (node (lf 18143619768341) (lf 112160655638556) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766673) (lf 9150566961834990714964) (lf 106114751766673) (lf 106114751766673)) (lf 14564253847) (lf 3326235)) (node (node (lf 88521223397525) (lf 8043735273822407524396) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 828744803935240200) (lf 105015911276715) (lf 105015911276715)) (lf 12913288357932668928030) (lf 10470088732))) (node (node (node (lf 352267) (lf 1117012562409111563) (lf 352267) (lf 352267)) (node (lf 55528894341157) (lf 131953878499386) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 936830093333495828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 58830449360938)) (node (node (lf 10403094675) (lf 8855355973274968883224) (lf 10403094675) (lf 10403094675)) (node (lf 26391299309604) (lf 131956025983066) (lf 26391299309604) (lf 26391299309604)) (node (lf 12396716473473078771728) (lf 936856486981271620) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8121139304)) (node (node (lf 101715631349911) (lf 9150539909450900865052) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170915) (lf 9371999948313946046548) (lf 12148170915) (lf 12148170915)) (lf 66526963769429) (lf 3309867)) (node (node (lf 4228112411) (lf 9371999926323713490988) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405487) (lf 6493920523659648335884) (lf 106115691405487) (lf 106115691405487)) (lf 53332622901328) (lf 954862086109429812)))) (node (node (node (node (lf 1204359) (lf 1116998268757737483) (lf 1204359) (lf 1204359)) (node (lf 53328528777241) (lf 8043699249423435006004) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691389089) (lf 7305631306099873546252) (lf 106115691389089) (lf 106115691389089)) (lf 15772459235)) (node (node (lf 385035) (lf 9150287705672744402968) (lf 385035) (lf 385035)) (node (lf 1368103) (lf 7822338327135587500096) (lf 1368103) (lf 1368103)) (node (lf 1053962173398221003) (lf 7231889373497756303386) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1144046262452797646)) (node (node (lf 83418980732527781374738436) (lf 9371972893730832941080) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 139653681234026) (lf 11879702699) (lf 11879702699)) (lf 14295916691) (lf 3195139)) (node (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (node (lf 4228276263) (lf 9150621011627589025888) (lf 4228276263) (lf 4228276263)) (lf 51683154018330) (lf 3244369))) (node (node (node (lf 10000343173) (lf 15435874315) (lf 10000343173) (lf 10000343173)) (node (lf 106113677861009) (lf 8634058110177997701172) (lf 106113677861009) (lf 106113677861009)) (node (lf 15235326147) (lf 8191264172823892541452) (lf 15235326147) (lf 15235326147)) (lf 15369781444)) (node (node (lf 1695919) (lf 9371756720948718764056) (lf 1695919) (lf 1695919)) (node (lf 828759099600830600) (lf 8634103152771341254720) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713566560397) (lf 7969732118148251156512) (lf 112713566560397) (lf 112713566560397)) (lf 974899)) (node (node (lf 7822230220957885309074) (lf 9150395794262824747036) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11216124826914795126800) (lf 9371954907919625748556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14564368581) (lf 3260687)) (node (node (lf 981886983818403986) (lf 119858310889516) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526425) (lf 9150666053121420951658) (lf 12953526425) (lf 12953526425)) (lf 1843357) (lf 10201653272))) (node (node (node (lf 1630343) (lf 1026937269984591883) (lf 1630343) (lf 1630343)) (node (lf 12013838499) (lf 9372026952319524274228) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 828759098391920660) (lf 125907840311429) (lf 125907840311429)) (lf 15503777959)) (node (node (lf 11879456905) (lf 119856968712216) (lf 11879456905) (lf 11879456905)) (node (lf 129205167038635) (lf 119860995244116) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966989007) (lf 8191246171619522560036) (lf 14966989007) (lf 14966989007)) (lf 8523800679)) (node (node (lf 48930482233367) (lf 125354795368476) (lf 48930482233367) (lf 48930482233367)) (node (lf 16174817457) (lf 8855446078252865290324) (lf 16174817457) (lf 16174817457)) (lf 14161600663) (lf 3178789)) (node (node (lf 10537361557) (lf 9371900847131911159852) (lf 10537361557) (lf 10537361557)) (node (lf 104466155454634) (lf 855785093397463048) (lf 104466155454634) (lf 104466155454634)) (lf 15101321375) (lf 1116978477548142603))) (node (node (node (lf 95117487743109) (lf 1053965465221333003) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611185315) (lf 9150566947541339553850) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 7453178242589612261398) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 129207784521898)) (node (node (lf 12013723795) (lf 8486457120597125791768) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292645) (lf 126458870415456) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 7453376422963449479230) (lf 132506252353741) (lf 132506252353741)) (lf 16712122584)) (node (node (lf 119309428007063) (lf 8486511165991677591580) (lf 119309428007063) (lf 119309428007063)) (node (lf 837768498751226002) (lf 8412724223781565628506) (lf 837768498751226002) (lf 837768498751226002)) (lf 1549304248956297240) (lf 3260721)) (node (node (lf 6375858207) (lf 9150422829054728552500) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117023) (lf 7305577262904345001996) (lf 140200686117023) (lf 140200686117023)) (lf 15101321425) (lf 1116991672695062580))))))
set_option maxRecDepth 524288 in
private def p29827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee62698dfe8f6f0c5c70047b580be38d23d9c1ef1c1511c626884708f630c646e3406780a2019a034c05100d101960288064834f01d40d342d580ee0b520d4c075035106ae03a81aa88e7015c239448f80f2123a237c05708dd11de02b847688eb015c23a414b80a6052a246c07909191ebe27884ae85af01dc16b449180f212423d6c1771c851c863da87208ec71ed43b147858f6e26e238dc7b70e3514663c285188f571e143d847a98f0a1eb23d2c7850f491e863c287a08f471eac3d747658f561d923b0c7b30f511d763d9875c8e571ee43b045198f46146200ac72b00291c9639280148e431c8400a471b8e360052727c3290d060fec17642678dd2099a695c05d1a550aa602e82a888ff017c23f415380b6054a726c6e70dfd392e0218d509a3f017468f4e498662377a6d7c6e30d8d05b6101805b02da36ba035c5f500d5391e315802a82eb016c101817502a5391618b80cf08260cf2038c03d00b2035403847478f6e1d1c7054603840e180c12447998a4216c23b7c7850f311d3e3db874e8e4f0054393876e9c87017410181529c83080c06047758eea0b5a69ec0431a7938fe37086c69c7b0cac35442a380aa0a8a71dc0dd1c7301640384e378dbe1c2a39fc0591c6d02ae39f80aa9c6f16240384e3581ce38ce26e80c09c63039c26f80c092870fcc4a14e2f89d60302716c34b018138ae1a680c09c53037c0604e278c0615ba712c4351b71388e3c5872c9c43039c70e4e1f8f1a1e5e3dc87969c3b0c7c060473980a202ac39c87b70e5a019c0028da886b70d6c0604e1b8092023a6ecc4ff0d7101ae0358dd90455386602380949c2f032c26a83a69b8b133c0288dc488e301442384e158196136432783a69c27140c0604e1181b60c3a707c32b05d91d0e3a180aa9c1b02ac39c87b70e5a019a705c05102ba052a704c5f31a991c8e398879e874f014439143a1874e0e843634e07879a1b1a4dcc739015526ae4d583f5137136a66d482a280c701440314e058e621df2701c05100d5018e01980629c03104c1a04dff8be613da6dac7490ea51c7e00a80ab1b6a1c7a3bbc7ab0eed37f619286a88f131ed43c44dfb81ea376a3cac7850f291cee39d80aa9a9b02ac27b8d4d0e710b4e03b82d29bf31d243ad4dd181b20c146e84df784c60c9c17648bb92ea22ec5198113127925d66fb8111022a25d26fbc90102362272393c7ab0e4d05e62b981790ad137d62898df38af614d23a0c741015537c61b583869bdf036c35c4ded86d60f526f5c3f3082937a612e82ea9bcf082c2074de586da0fd41e84de386d60f426f0c5130d8d377e27080c09bbb13b42f5472981aa1ca26cfc0af1b3d376e02d820f02a51dd60558db50ee91dce3db87728ed71ed43b54dd98eb61cc63da8730844f05741134dd786d60e12305c0e50c16093a6eac0bd081d060601f81809b47368c19f4dd381b63746023808c9b8f01dc02a82591b8e0b543b48dcf8f721dd26e6c23d0855370602a8dc68f1f036c262876780920242394c03d01191c763b3876f0e3a1ca439687931b811cf639e80aa8e4702ac39c873d0e3a1c8c396878f1b8337040334dcb8f6a1e3a6e4c76f0f561e4a6e3c2590545371621a84769b87136c06047498f6a1d223c0c7290f01370600384709b7f1edc3a34db380a636ca6dec053006603240ae8da180c602ac6d0872c8eab1ecc3aa4dbb8f6e1d9a3a8c7b90ea11e2e3db878a9b7302ac39e87230f1e11ba6dbc0ab0ea236d63dc873a9b6703cc6d8c0ab0e7a1c8c3a4814a9b5f03d40a9474b8e961ecc3b647598e8e1edc39647458eb21ee43a24dad8e521dba6d5c6130ce136a63b780ab0e521d026d3c0fd0381369619e8da381561de46d0c7b70e71367e022808c9b3b1b643864d9b8dbe1c326ccc291168d102636c86f6880f102405d840684cf160c381426584ca099c36a4d97847e36561ae842a9b27087c2fc4d918342073a6c7c6d90e1d363612f802a9b17144c2ce4d898dc21c3a6c2c12b1b09361e11184169b0b0dd41de83969b07088420b4d81877235fe1ba8133072d35f608281030da935ee1f083e306f60b9a6bccd750da935de214834f86c60d3c0604d75804a009c3174d7384d635c619582e69adf0ca4172450f864e0b9a283c5070166143a6b6c019004e11926b5c3e107ca09746b4c32905cd359e1fd83e08ae311042b84b4989c611042514b4787660e525a1cb43168e198c3348b48968f2d3c3328b4696872d145a186671681359605780b30bd61bb42b74d63816602f41244d6180be1bbc23f418180b203740c080709abf1ecc3a54d5d86ea0e52130c0b90055097e12f82610da9356e27284a29ab31ba437f4d5789da03026aac6c90d9e15b26a9c6e70e09354606e8059031a01c23d3c1830b2509463db87a6849b02b405a824c84970944057824a9a9f1b943814d4d8f6e1e6a6a5c3250d4d15c6271849a8ad715c4365856a9a930a443234d478ada15ac3778d4589ba350e02f843908fd3506103860509be17aa69fc05909ba11fa69ec05901c201c269dc5230a4a1b4c1ca8d3985360a1c0154d378dba34d62be86f89a67121c2cd42e986560ba2698c26305c934be24386749a5b121c2d04d2b8cbe347a694c1050375349e36e86f88a3f147428f802a9a4b1be4691c6bf070934861b683eb079d347e13183270551) (ReplayFast.packedGroup 6 0x394c3cf502184c211fa80fc4eb08fd407605980b10e2e1aa280dc4bf203310ec24d45ab8b56070280bc59703551d0602981fd0e81405629184490da9404e3ed86d492e3087420b47db89ce19e4224849c8f7b1ef43ed8899022a25c23edc111023623f23dec8b71272044c51747bb8f761f1408d87bc8fa7404c3e981150fb5404e08981110fed40460d0859ca01f01f40ea500d8dca1bfa805c6db0de940263348408a00f184c31a50058c6e400e35d86f6a00308147ac4fff9fde3ff636086709ff71b6437a4ff98d8214bc31c4ff787821c027fac61d0c7d3fce30886349e5b190431f804f1e593fc61bc812707353fbe2e6859a9fdb18543384feb81160c2a7f4c3f3082d3f9e02480949fcb0a241ce4fe38dc618543634fe186da0fd47cb4fdf9ec615ca7eec6e90e013f6e3718fd98c221b1a7ebc6e70e013f5627885f68b0f161c3834fd38dda15b27e8c24308553f3e22986349f9b114c2994fcb86be1ae27e4c5c90b613f1e08a83869f8b046c1c34fc382123eda7e0c6dd0ded3efe1b48fbd82220e1a7ddc369070d3ee630986369f6f15dc77d4fb5890e19c27d9c5791ee13ec628985791f5f045429a4fad8b9216727d5c58b1f4f0f1438343d5859a0f52761c4d51d853e661668672983b0db47d34c15983a3052628c5130b9a34ca60ecf9918a2072460e4c15982a324a7d4c2b908553e9e0d083d09f4b17342ce4fa387d6105a7d0c5771a4d3e7e33486f49f3b15dc7b84f9b8dd2311e2c58702982b311c0e58c149f3307140e38bfa8b33166430786c69f2f0b341e74f9584d209ac36a4f938daa09ac1f24f9180ee0c4c3a04f8f893a16dc2514f8d80f2135c3c24f8b863a07fc39e4f89825e0e727c3c5ef0bad3e1606c830101213e0e10583db03713e060718f529eff038c10380c09efb0c7c17f825d05c93dee3348b149ef31b6c37b4f778cce19945864f758cd218ea7b3c05b1ecd3dce30986389ee3144c29a4f6f8952129c5fe4f6d867210527b5c6e91eb53ae675c846e9ed330140b08bea9ecf017c2b54f6581ca035c60143b189a2388c23a43a987521afc1d84f63888a195423f4f5d8dd23d727b0c0ef02b239527afc65f05513d762c385dd0ad93d6e2c386fe9eb30ca40604f5781da03cc5f64f55820607027a9c205018136c60298db09cab07d472a8753034d3d4605980b10e2e1a927a7c357010a0c2a16ac31304ae0bc416a446b89c611aa7a6c20b07b60ca42024f4b80fa12d27a4c67307d20b2c1ef4f478d761c2a7a2c58108c93d0e06c80909e83078c2134f3f894e17da79ec5910e0d3cee30886369e730f043834f3782560e5a79ac2890729051609983b5072d04fe0a28019027d3cce1f484269e630ca4206446b888211fa231c463003a11aa797c4bb0a0d3cb621d84649e571bfc36486409e530da41c24f278da21912792c45309653c8e1f683d29e4301cc03b8eec9e3f0a5c1cd4f1d876a0e7278dc51b0a8d3c662bb86f89e2f0a441ce4f158af61be221ec6cf0c8218fc027843d08c93c4e16f83e49e2319a437b4f0f847a109a786c5771dfd3c2e1b383869e13188c0154f0780ea01e4782c5cd0b3d3c0e03a80791d953c0636283d49dff1b6437c4efd86be10aa77dc5351df31af437c4ef7844617f277ac6bb0c69382e3118e0a86b70d241ad4ef38d220302778c5750df13bbe09b839a9ddb0ce417c4eeb86621a8a774c11b03a53b9e14883949dcb187c3204ee385be0f7a770c25d05cd3b7e03c80731dad3b761d98d5c9db701e403b8ecc9db30d442124ed789e212c276ac07500e63b4e11081d09da3137c767c50501813b3630986769d97144c2d04de786520f6c6f34ec980aa1e4c6e58dad0e7a002c1514ec781ae0302762c5bd093d3b0e21a8ec188ee388e71180669d7f00d475ec0cb00cd3aee01a84771d73388c0324eb7807a023a0bac0fd02e93ad62d58d289c8f08240b881529a3b054c2a9819c8e4f1c9c1514d198c5a391a68bcd1909a6136468b4d199a3a134468c4eb38caa196c36a4eb1888a110c36a477580ee0c6c1e587749d5f39442324ead89ba11fa740c0451d013aae36487009d53016c10780c09d4f18141274ea58dda177438c4ea3809603d41c9817102753a8610881529d3f187c31f4e4180b6390274ec6110c713a6e05f85089d33038c30485089d2f16540d54e9587f203026abc2131aad3a4e09e814501f20e52748c42f08dd3a3e34280c09c93083c02d8e489d1b0a8c00984769cf313b473c4d578662355a745c61f0cfd39e638b8e789d1302c405784049d0f357c3924e8589ba1422741c36b079d3a0606d81e7098e023a73fc43908c939f61b683d09cf7001c2374df98be208a46fc814a9cf30cc43534e77824a0a040154e758cfe187c316829c9ce71cb47014d4389d6350a738cdad0e6a380a737c0cb1c0539b6102841f049e39ae2df82469cd3010471c4e018c9e38046e04e6781ea054a732c1f501e6052a731cd5f029539860fa814a9cbf1c5c198840c9cbb0fa420b4e5b879210442024e59887211a272bc72d1b7e1eca72ac7490295394e39880669ca310fc21e86d49c87376c07f83e51c6b0cc42024e178e5a36fc0a54e1581ca1422705c621005538066e4847680d701440354da980aa36a26ffc03f1c71371e03c8e169b7b0c5470a471d80ae1c724dcc1ef1b79)) (q (ReplayFast.packedGroup 6 0x8847d1517f8cd228628becd37117d45ee2e68d8e91a323444a6517995fa15f44715177817a103244ec221113945d63348b1ca25b44b450b51738aea349c4255171817a054a8b7c14f0ad529662e28a58a2db1aec33b516b804a07028afc02322bd45a6291802aa2cf04546fa516586aa0c3a8b1c6e122c30fcc386422d845a03028afc0b9094545768918a42a2b71bbc2b451598596120433a4a598b6e29645c351578dd215a288fc11b1be12e1e273832b170d43368668676972311245c84ba184d609743204b8785da00a42514a5985b2447c2db8a5917422e1a8a5c367229545562bb8b00a29b199c805512b8aee2c0a894d119132943c636786c90ad140261f4870c9ff7082407e81ba9f3f15d429a4ba18dda2e825e0c9811f4226525d0c4e71d82128c30e844722512e4621d863e971b0fec8784a59a256447c2db8481229a0b2c2de8a58970f139c3524a5994b219d45c38b7316ee2dd48048b66970f2e845c68b87132e26547cf8988970f046c5e085771ee22e447fd8b8697832f0c8918b8e971b2e345e04a598cea297452d8a5114b2291c5198f9f8db23e7a8a9d05b0ded45460cf90f2a29f139c80a84a2a29b43c427387150946111c2249128a22f144c88b514b833e0f828a4c11b131d451e30886630c692e368918b8ca257139c89551458a2614da8a1c35121ed45062898611227f0da46d7513d9a3e0b02895c5b72256447c86e513b857a0c3a89cc6e90da944de1f98a00a26b046c08a88a0a267111c01386e902a615ca895c4e70946111c224912aa26300ac1be912f8a4a1b52896cecd142544ae37291298daa0f5c38c51278b9a40c2892c2210bf1448e2898feea24315d42b4511f86aa44727d2c5131f49447625c86b8a2370d44187511982363eea88bc11b0a69445622f82990c893fee3348ffaa2271b0c1c34ba1974a2e645d190091741444608d838aa21f0a34322510d84420fb420b510ba1f214d2884c6db0df1441e1468646a20b259c881c66912c944062bb8966a1ff15dc58750fd8aee2c727cfc5771f3d43ee1468640a1f31b0433b50f7851a0c3a468c21f11a143d608d8538a1e708840e750f18e321bac76050ef8dca1c62876c221159143ae1aa86b8a1d30a2c18750e786a60c3a872ca2f1d9a28ca871c53521c31b141c350df9dfe265a86ec32b0d49436e2bb8a1aa1b308842fe4e53819a394a68ec2111a3939de1478e769bf307cc6fc477583ee1dd2035c0cd00d5435e2739094a1ab19947bc5027819a409a7c5c0551f153e1e2698f86876303341d850d381c237fa80bc1f9202d3dee3328f7a9f030c8c7c04e5581e639523dcc0d10f711ede06787b6a11f08348475081841a4202825c5bb20953cee3318f3a9ebf0cbc7af4e5f8426397a723c0fd1c8d43461d98f16a19f0dd41ef45ab841a16aa81dc58320753ad61e18f9a9ae7083475a4d318cf635ca193c3271a61433636085a0a19701d403b8deca19313b4863c32b0181431630a8676a1871b341ef50c1842e0ccc21550bf8cd21bea85ec3c1205942ee3738ff688cf170423350b981961c7285bc37507c142d62178472a1670bc47224ec189ce0cac33e86a28e3b3b0438e50b189da084c38b85eaa15f1bb429085e30ad142b62298f72a157039c071860ca15323ac33388e4a14f0f9417f8d6aa14b284c571811b12bd428e3318669162d42865878f77161116ae08285aa9d6f035475b509f93ce114c4ec509d8daa394484dc629005542662bb86f4a12f0f9420750958cfa3e3a287c2630a1d16be08285af0381424e3768568a12300ec3198456a11f13942d685eaa11b03f46ed508b841e1032350c25b05511a7e34f80bf0d41422616f830898bf08dc2134c5b98be2f3c15c8c5a9b6b36d40d54d4d862e034c3568d4ca10f0da436350818b5a06ea7c8c1ef21011dde16987771f21421605b80ad077e0d92825c05b00be15ac05c80b52095420e2df8508a103033c6d8507f83fa052a83ec339083541ee15b8640a0f3193c18a80cf1d9211dc0068013204941de02f805d0dde198283ac74320e71ea42e85071859a3482837c05f00b61b3c3648572a0db0fcc6cd506b8da641a63668572a0cf032c18a90658f0a36c4396800300c9418e12c8da8a0c309dc1c54dc186323702827c05d209d417e395877aa0bb1704284505b8d7e0e1a72bce5700c5412e82585b50bd5416630e8640a0af1b3c364856ea09f01641614c958dde40e260fc0b5015a413a0e5c00d08ed07260e58c950392307a0e5c1cb038a305a82ac6d90e15414e12a9024a0a3170c2c941898312150c2c9504f831e093a246c435091936ce0fa8db2a09b144c299504b8dda40e2823d0411ab215d48238155106640bc2fc4ec180260014760504986d23f8a823cd590b161efa822c359085540ce02d80592065410e396878b08dd41063748ff6a07f045429c503d80c61cb415087849d7710bc75d503b8dd240e602f805b0a3615ba81bcbe102be2f5a819cc4f20662f3c02d8059206b055c5eb503380b6313c02c8bda989f313c0ae81631885313e6278159190540c61f98d88a05f20cc3df822310211f4e1fd84288f771f4c3dd485d8f8a21741118814a05b1b94380502b852e3c9e7938394a053187433050278e661e44237800700c9409618a8da88e3b1c7415150238d9e1b4c1364e5389e6) (ReplayFast.packedGroup 6 0x43bc34784010806127c76280c0925b269c2de85a708921a24496896f14a2295c5dc9141171d295e2d38449125a269c344896f16921a3c25184470b8a1bb42b485751df6046c5e04a518d122ec45cc91a9175925be5288a5714b524b649685a7237524b622486890902269c2e2896f12593b161b0911c9697111c891496f9b5644644b749a78892169c347849e932f114c826497ba0922d2a224c5a71d8a169c22489a70902265c899897a932f265c899c5c52379448e899858b0ad128f62298ad692f72604891897a889328f42d391bd09722d2435c8dfd09ce1aa425186e708921c041588660947b28f42de91c0947b169c8dd8a3ca2bb15dc5834a3d934e169c24091d3147a45748e151cd8b8a2cd28aecb49090225b436c83c9239a144c8b391231d963fb472a8b970dde0da436383af0c1e0a7c3304a3da3a612046d5848122ba28f28e9c481237a36ac2e2898ca38736ac8e151d19ff21b1a8e7c53107063dca8e6cf0d16fd44b61b383de934f169c8dd91cd225a169c88c89a69d8b139c76249a7890228fc52e89a7224616f452351cd8b4e13048de51cb833e0f8a8e4c02505cd471e17383dea38b3dc45c45113a22619c28e1cb9b22462e22896d119225947062d391bca37f044c45f4c3580fa30d2896c96d0b4e46f4240912ca37b139c24f510b8376442a896d12d23772e4427384a2a25b28f452a91230b7a290a885c40d07c543961fd90c28b4f16dc2d34f0b8aea4032784c6470c82117c784492f89de24ba74ec35f084938ae110841a9bfb0c9435c4b419bfa1ae2527c57712b926563688d6a931f09bc32049898aea1bfa4c3c115112d25b62408daa927b0d84060492f88360ccc35c492987160e1c36286bf0a6e18cc37b463b86c238aa2d3c5a721ca18ec497892913b646e45b34937a3722772497d0e50c7612045198dab145d18ee2d3863b0b721a2449b893d130e25b4497898f1312114c13b8e9c930f12042dc86891b5625be7f68986927b16e4240893d1b5624e249bc5a70c76446424089a7125b12043448dab1fda293a31dc63b15ce439431d8929890236ac571463b8b72466c2d38f0b125224b44b6892f0c7643944c4463b84ee114c31d89950c721b043088533131e15d4726463b8c76199431c898f0d82442c299492da1ca169c2dc8f0b1252466c240893712521204496912d12de468c4c58fed2176261a4b7c96b12de2d0430982771ff238fe1b48e3ea25b120489691a3131a458c4a6512d890236ac4b5492d890224b249bc5b9225a24da8dcc2771e5144b68dc91a31fda44b48858986a37325ac13b9061225a46de2988f72926f16e4496cdab125924a649490e5090224dc49e51b58d9a3fda49bc9371272468e2298ecd09660bcc8564f0b8b4e3c2c88c848121ca269a890c26f20b13c2e8da91a3023616a478583e4968312047f69061168a44845a051b5a36a43965c890e4a36b468c24085a907c60fa46d58a5523671b8438651b1866625d28d2c5110a69468e2d384e7093a00a46b84a2580fa0bea4d3c9a714a22894229918d80fa12ca6f7c047011d169e2db85b90b4e46942d483e3231a468c347849d00460d6c0608def0615468e8d291a30819463605780bd093a0074047918ca35f08847f451ad84de46ae1998308a35315dc88451a784de3ca2805c6652015469605880bf06921274185801d011d468e1ac9158a33f0d548cb519984420f941ef819f07d23b4c20c807b06660c2a8adc45323414566184830b0d720a2c8a4c0db011d44b637c86bd0db21bec69285330c662632890ce4d0aea438a2d3c5b70b4e139c24e84491e594396273849ca0270fa420a4b7782363eda5b2c26f07091ef675b830e8b4f169c1ac912121ca12042db9013225a169c89087bd06b245245bb8b75165a1b645b283690dee18cc1c251498596120476650e5a1764392809d12d0b4e1ef41ac82cb0b6e16e42408ecd202644644b6512d8f7a16e48ac8b6722322622885c575221544861fd87190b52359e3668d668f7b169c16585b709021ef2885c52122b5439635c84db1c791ef61ac90e50f7a3b34512901388a62d96257897589de1ae23dec67514a1169e16585b7233616e424087bd0b4e1a244ba8b651d9a404c5ba90d516d9404e76691290d12404c7668efb21aa4522809c575215d2d96344897516ca2d9c29086ed2242467a5b2d013218a2d92809d0c52232261a4bad19912ea3b3452bd0d514ad169e37290ef07ae169c809497594a2431452747bd859612043de89751d9a2b9a4bac67516cd1ef6290912d05b20b2c2db919b0b7212043de910b12e9468608d90dfa1c214da4bacecd21be1ba42b4858b12ea2b5c2298538a1bf3b348d084530a72046c86f8994a3432d348ce896c8f7b148489682d9059616dc8cd85b909021ef4885c5750ad215ac366908b0b520f823ded19f0dd215a42c587bd22162c2a8cfd19f176246744c4519f8cee1b048528534a33b046c77d512d85961204896519b8882138c24e519994a63b3452d5197851a0c2252cc43b221d130652c84c12319430e8618718a32b17346c7c3f31b1d464e1f2919187be082c0dd518f881a0f7a8c6c3550615462e03d8ed2a31302241854ee9a1962012439c07500e63ba2430c8731d9621828c3c86b1e0621e28c2c16d0ad5460e37686d4a303088410e89109f47))) (q (q (ReplayFast.packedGroup 6 0x2882478c8a920820f0c4788261143d23c64549041078623c45149127140523c68208260915341041e184a50cee09861ba88410b8648640d681af04c222a447b802111e123de2328d390c8522a629188a891e300ac8f780b7081a433a38dd2170e3522a637482610da9210609a829b07351f061dd87008cef28445078a17090e19dc50e471b9f4a2c7a1e1c3811a0e41042dc8d070e3617141e185c3205a40343e088411151232e2e483e921dd22a62ba8a8f11e2474c2fe85f70446172487783e9082a0f1448683391151210642085c5205a40344ca819f1aee232c2ba8acd0a26362c29a85c9022a43bc1f48415078a229419c88f6932b48044ca9218908340342ba8ae70a2614d408a858b11cd1f064208d070e36170c3e0900d0aea40b41e28adf164e14e408a88de964f11348d3864691e32c9c1b48387022a0f1447847c1967e067c6bb87c091972a7c2c583691f8e232a3e0d00d0aea40b42e283c5159a144c8268535089a0454904863f0f82481a420c71b1a0e0f0c59f81ad152e40b4420900d0aea0f1489084ef0bfa088c47351218d7237f4347893c8e3716e438d4ffd878a1c0238dcd070b86171438d897b8dce3fd482c8701009e18742328439055a198238dc5c522420f0c2e18b3f033e1c6c57d8aed0a26485c4bd471ba36a3ff436891630e35484e3668700a36b19dc7d285cd090e40c454f51218786170c59f819f163e2d547d28af496ab2d548938aa69e630f9479883e096530ce435844b38c3a3ff21e1c3c31a0e40342ba902d0b8a170c2dc8b3f033e46d45948369070e0e141378647089a12cc08a904d078a2422259c9d916a6484c24382f385e612ca594cb2922422cc28dacb5d17024486794904d04de448287cd1b524193ff64c78f2887870f0c59fd201241a2656320836716c90f0e68385c3033e06c44ca85c524363ff40cf8b3f21f20da437083c30e1a0fa42138237243d3cce799870c87870f0c90fc387022a242287cc6e91d6a262487c521b96ba0da475a8fc7122926560d8819f0b8617145808ffd132a2cfe59f9217170926564ca9163155926562898d2d132943e62898d2d0a6a04544794ffd96a62ca46bbcd2d090e3ff2683c5b90239317e272849c95630b2c3394835906a362a496cecb033e24b4226904c8e37472c55844578e361e1c22b4c518b3a1c962e487188c373ca401c8369210e186c39248ef91de2136111841a8e4b34cc3638d2d03f218640778724823b047450d811d0b86436c69348358b9220c637691e08b9f166c68385a0823b171408e41a7835a069a227c3bf18bd069e0ed8d76823b0f240e18c5121f220c47d08af90386144c56d811d21fa1bb41b48d3313963f8c2e485f1162e47843448a9b20fa2c8208ec513079214d4826810f023a113c426884913962c746998d2d0b9e069c3a9872104e23ca2418cb051a4e45545688aef138220c441a848706d21b742898ecb070e0e1469986c701de047413881f90c321c9287cc5c315c22bac5668adf1a4e26f45738369070a09bc87c9121889a191a87cc487095e12cc2f782f321f2166a628c5c3243644847d08af9243e2c946288b1ca43f2d4490ec6e10b9a1c2a890c5c3243644845824725834e1d5439251219a4e45545688aef090e0da47f6838522422bfa90dcae12417482c57651ff967a47fc5c18d2d174548669008d6b16ce006c01484650c85485e2898d2ca42b010c161521396522d4c5ae9211890e4332907c6f90d7a14ca906d2011ad61902905cacd15be476c57352098526191a903c6230c42340a837d06f11d548162bd88e0a407144c7f1506f8af22c1214fc29f06d21b741d54261835e06b40d886230c4209848378d02a4031b443118b66a3ff2e0c2898b60a1b7284486d8a0ca3fb016402e82c6a3f7479c1ef51efa3de340a8fcc1af1ad547de148839a9a0f067c68351f58c2a19ca8f9c6dd0de947c6370870aa0df17ac83751ef816e0b9a8f6c427056e10a28f5c583201947a68f383e09a0f17246b34d058a36460a681d1e7005606bc5b34cd399a634142fa8cd699a717c42f78cd299ab335468185f31a0d479e1bd837d005545c65a4849f22e215ca6b3cd6723c147961fd8426a3c72efc19c89f49af70fec3a2cd7b06560f8a114c3df1a621b5208fc11f0e8a08a28f0c3fb0e31477e22e91dd887612728edc4870ced47661bd86230da9475e2438ffea3ab0ab438051d389e22bda8e5c6151e92366a896c2cb2395408611d84289fdf121c7f64aa18c4618748104995a2c62a82496c63f132a191a360d12d070919de2e68f051fde067c36086bd0cee1c3c165892ca387162c6a951c187c20f94194908aa37746e44f44e2b867238aa8afc4f100fa12c28abc3390d65450630e8642a26713c486c512388761282762c51b1d89439658d866916152e365c690e4a23b15d4528509d83ae06ea82dc5cd0e1d27de8dc89f6a0931bbc84e4ec58b06455a6b4cab307e62e52046c04501b202325e0c2230bf12d9e1f28d6907c111265b391bd0b8211225d6c6d107bd2d9e2da844894af188c141864094a3416c37c42858c460a1432049a780fa3b4a4b6c6ef0da9169e36b86f889833bfc692827713d911262d391bb238211244b68a3316ce13044b7d1b913b525b62d391bb12da1124571492d87d20f8a224c5a7237611242d3915f125a) (ReplayFast.packedGroup 6 0x485c0cf83c314860da4794838705e245b430d43358a260cd45218369070e04547d58910866b10541f483f3216e2e740cf8fad21dd086633b821913d20cd4436d1b9148d0cd61db82190cee361448a8ab9119e2e942e28b390b722e0419a85c316b90cd62898453209a14dc0b28fe8843308642e285b90cee04748f186e9066a27844e9909f13b2262482644839e16413219ac335090642b48e982771475120e8dc8a20866b276c51642198b8a16e433b8d850b860edc46789c104322b848e98ad084332ab4437886d16622e144fb890916a6468c370870f09063fa420a80cf04320cd483a4a1fa37228ea4fbc3f31709276e8dc89d88cef410433b48f58a2638fa452c2771e750ede37483b70e0119de452811d0b72171433b88f515e2449c58848f5957e2b0c55191db155d19de2e285b921f219dc47a89f7147e476c37489db143e2d5251fc5cd0dd21bfc2ba858b0bf2088c46d49f7914a43e451f89f714b928fe45289cd0cee22942e28add090e468c8f18aec91eb22942e28677147e2a7c8ed88f50b862a9a54fd1e311ea2a7a51fd1e311ea2aaa4e8c3e9229519de2dc89bf0b7243e451f85b9114a171487c89d10cee478e3748a1f8b061bfa33bcadf215a09dc33b49d193a246e450f51d3890e468a896c2231fd143e637487c0a1c713c42fe4f9f8af2265a7a3c5cd1e8e3e7a7e1c579022a438a51fd1b9147d3e7e2e687111f4a19cc1f4912c9f2704541c54e2f8596280a6f9d1b9147135de7c98b66914b17144524d078782099a245c48909161c7a501c6130ce5273e27690ee9343017c71748a58dca04744528d7b23c2067c0d885c91d6a26842e189cf15ce362c57a49cf939e2b4c6bb8af0939f280c50689cf1aee46e44eb4b3b84ee0e12501ca031676485c46f89bf022a418259dcd8b159d280e5059217141d26861fd8375076e433c42e825d072922964d088a5023a2b8c549900d0aea163c59d88e29343233c50188cf114a26842e185b915bd273e8dc89ce9677088c596c5f90b92397487749a1934228a62438daa940f170c54648a5919e3eac45249db93b6280e4e391b9142d276e28989a108a6121c699904d095f17bc25749a1937646e450548f5952e23d454548a5823a16e44528af1142624b67d888e2914b2294507890d91be22c608a8fba914b144c4528453121a22c4299490d88a6121c8d1904d0af2228a452c8a51f66045450548f5890e468c4d948b18af2239a452c8f5116246e445248cf877640b23fac453200d0f0e1ba8d6b07763572143c1091f3d069e2b6856f09d217aa08ec5b90b8a04741e18287119e341c37287f521f20fec8f084ed0fe2069a3fac11d119e341c80685750786170c3fa8a47147628844868a2c8feb233c1e18a17119e341c08e82870786170c3fa8a0c916b02f428447f5a01a15d43fa8a070b1622d477b8223125d1fd6806892d0aea1fd4826844d0c7e4824903492da01a15d4486c4871259233e1ba920d03be47da42ec3fb1ae2433a143c11d07860a1c6838a112082286442e8a0313420ce481683c50836088c458485d89e228048ab899e850f0dd46cc885d050e0dd42e188cf16ba23c636e91d2919f21742e18ae110ba0a1c46782911aba0ee448488ef8af6349a467c85d050e0dd428988cf052235741cd83b9021237cc47948cf850e21744778375052235741cd83b90212233c4788df51155233e6fa88ce91e30ce447848ef86ea2cec90b819f1ad60e6c084812b1bea245a42ec3751b320a1c2e1885d11de24344ed8b2d23c62a9a477c5c31f422dca42ec2870b8621744868ade90bb3f0c14385c3145221744e78a9f06720a446ae83b911dd21761ba88410b86121c1488d5d077247bc42e8d37114d47be69b88cc90bb170c19c87af089a106c321885d240d3f0e14383751082170c08e8a2910c6481c8c185250a4634e41cd812b1a6e240a514c287121b0dd41488fc307350a1e08e85c3050e24346bd9201033e47fa486c28706ea170c4868ba713d62aec19c91ef23fd0a1e1ba8d99050e28a459a89e317262acc8f1c4f122ad0a1e1ba82871b320dd42e18a29177e2dd44fa8b4d158e13c48f1921b124604ac1cd826f082a486417b521b8af23bda143c3751b320a1a900c3b720590a1e1ba85c324020a1c48689dc850f480414383750b86486c5148aa9120a2cbc19c812b090e0e6c6b5819f219a0b2c80990cea437480414383750b8624345548339109948661f482cb219d48069008a2906ea4484475520186ea0a44448c39b02123eca143c3750b860474143890d16f10a1e1ba8841240204ac6c2839b11220a1c9038d032417148c8c1520186ea21045148891124a481c2bc88f7209947be0cf9013216d474e37c857b224224528dac37522430ee479b48f1882a0fa4478921697830dd46cc4b3f876a3cda593c579178128a61ba890c932b139424f490d87763b9a47bc44d0522190a38dc71b1f4923c60cf90b6823b171408e471b833e09861f490b6823b098408e83751082170c38d88f716ba2d8c8e5921916b606bc47848f78e362bbc58085c304c204741ba871b15a248640cf92168e37170c905871b15f6098438d8f0d15f11c6e2e18261023a0dd490c819f1f4a1c6a478c61d0dde41dc36a852311ed1c6e38d8adc84c3171413048a98b9a067c6c54261915241041e188f104c2)) (q (ReplayFast.packedGroup 6 0x15f42bb89a311660bd411b8676844b043c24483c304360dd43a282371dfe0e2411247458786086c1ba810f1dfe45f238dc99522e1145e1a7842a8913170c2dc83c3021e1c6c3a285170912173477f85771b1e26d2244c48913bd145e28b89e48e8b1c6c10d836716751c6e10d85b906ea043c1e1871b1a4e15dc51c919514091c6e7d08a2a8c3708dc1c4421b8b86086a1c0c6ef0daa09d6313909a843709d410d83812375130613b861a8703086c13a810f043216e4260871b0db2184c3a283810a261b1c8e7892887030e0450f89e08e8b086c4ed82748e372d8c3bb89ec8983043c10c82750436130213ac5c304e906c60d883e084eb086c50891210786086c13a920515c109d613a8eff078509d62e1859d0786086c0878b63149a15ec890891a84370f0c13a821b0b9a415233bc3891469167669383c284eb0f0c10d82750b72170c28bd1b91e1a275a13ac3c304ea16e47d085c31455086e2e1821a8787170c10c42758b86086410d8f0d04e90e86140828f005509d610c8275167e0e8469b8900874309d410c83a1168e09bc7dc43a18cca19a45a383b31ad60a04147839703ae3bf44318b6f0b3a340a13ac5b90432086c77f857d119a0fcc36c905b11f5086e10c810f0435089685f8a5e84373e844ef8df31a6e44844834219823a086410d8b6917622e6c0878bb70b723d1c5c4421b84320f0c11282190436043c13a89f9135227d430985b911ea278a13ac21b044a043c13a836704320e8459d821914b6184c37085b91bc229021d0c367167629821c4c3bf1df909d610d82250432043c2dc83a1071209d45c743898c2608641d0851704ee0da437091d10711145e10c8a4104eb22a42e6827507c10e868dc8a60844b0dd410c83a10a2e089476e8d6b033e17148ff451784320e840878bab22c62aea1d0c21b0742089408782190a2e19dc5c785cd0e36362233bc219021e086c1d082250a2e0dd433b8edd115235aa33bc21904360e841128edd04de42b48e6459d8a46189c4b64517972a0dd428b83b3072d08961ba822487430864087821b0b720e8485b819f164a458c7d28ab28a2f04240958fb3124d0e862dc837507d20e846b5819f164a3e9457c43a186ea0e6c084812b07421b8428b84170e1e088c2e6890e8a2f235c7d98ab28743249c6c38aca843708644ee8a2104322d840878b7d04362d5c5ba83a1033e171459784871e09122e370905a8743173485b827587d2362210dc375043608960d88d6b168d086e10c810f16fa2d8410d8937146d086e554821b224e2d5a10dc375036242dc1f483a0821f086c087811d15f9043e087811d04363e84571410f8436086408e8b69021e35ec0cf81b1106a2e22087c11d0432145c5298b9b13de2ec42dc8b890a261674560888b11120da47948fe3070e09d41388baf021e1a245d983391eda106c1f783f1044a1d140cf848b1d95167656083e91eda0da45d98fe30d122eba28bc11d04322e6c1ba85171af60fec59f81b1219e24745c4885d04ba224228bc11d04322ec45cd8ac10b722e2428b90b7033e485c2e28b448a2f0dd41f484170446448448e421b8b3a145c2dc821b0cee21b44f489a511e3278430985130dba421a436c21b0cee167428b886d0eee435436e8a450dee1a243348a488eef09dc83091b71a4919de28b821b0cee16e44f083750b3a17144e989970af6448445546778b3a145c10d83750b7223c41ba85c51a4e15ec33b91d3224223ca33bd1211211167610d8ae08a2f086c10c83c396c216e410c85c5078512262bb8d25209a18cc37d42f58cd2122210dc21b1f4208644e5821904360bd41b7d1b914350bd61ba836f1f420bd21d4c6f90d7618da17ac2f5219e0b2c85b819f043216e43768a03171e144c62842f586ea16e410c82f513ea278c2e289d508a63e7c456812b073609bc7b942f584320fa41ba82f5075112267dc86b105e2280a1d4cac7082e088c890892285eb0fa42dc82f514060dd416583e5033e105420b82f1044642b48e685130b3a17c429a8109072e17141dc88f885eb2acc2e291d31549086e10c82f5043626f469391b921b5086e1ba821b06df0fec33b421b85ea086c36e89f721aa2db437b86890cd22dca10dc37504361b748908d35114d0cde189877684370dd410d8d270afa4484480421b8b720dd41f488fb0dda0f2436e8d371db61be410d85110d8a145c4668d77075a0eac20a8417033e0c542f88f910912167a10dc6130dba1b1c1b78edb1a6e070c37c90d5119a105420b8337043617c42ce859b1caa122481283a8919b448446648fb9a4e15f489088fa85eb08644ee82f5144346e451b42f58b722d5c5ba86ed05ea0fec4fbce2f219d0bd61ba82f50a220e844c4c3e904510e8655484170446448448242f593ba2aa41ba8b750c2627dc6ae839b131204ac1f48905216e088c1d08e4703ba075c20d8c0d05ea32024fbcb7506ea35ac0cf8d2d0b8a2cba4c4c375073604ac20b887b8446241233bd0cf10ba09745a3461b9ee614c41c543c397462e0c4f591d316790ede2298ad8866b114c5684219843219dc08e8335076e341c5ac43b78b72086433b811d066a2e645bf8513076e290c1b48fe321762e5a1dbc3b7066b086433b811d066a170c5ac4335843219dc08e85c5166e279c55a8b9910fa21ec0e183c90b722dfc24383350a26) (ReplayFast.packedGroup 6 0x16400f80170f8a08dc0a187cf03311f1678c87c48f9f1b5c78c83bf0f8906c641981410dae34d20a0c0b90dda02d47218f670bd61ba43668833015a016c02c886702821f743e781150af229844048c651cda06c412447dd8dd20da402d8059032a08dc7e287dc8283016c02c801f002e050c0a082371c8f0efc0cd4e438dd2390c42548099be22022721c6d71de138fe1b683eb0755388e199842494bb172452e4b878cfa2e1a70ec055207937ce1078e429bcf388c2374d8f8eda1ccc03280050545345e0ae90271abe1ecc00880031d7101060208d8c9a070d5414482c8868f0d5c1a380c0995b01346b6813c990b0cc48774c81851a4162634c289061d0ff675283ff07fa138406080e70855316637285910e0531460268464989f0de41cb4c0d81ca377a10cc32b04320f8c08181ba97c309145aa4bdd867210625ecc68f1de52e662898b97822614d25b9c42516db0c947bf4b5587fe0ff40604aafa2aa2b9a0accc6517c205646454aa1809201340f44189816202cc3524023804635241488a210c820ee436786d10d9218842df8841073606240928aa110b9008e2e2802294b3375c59c47118d961b3408340d588be4822011c023051a0d543238641061e1b4436480490b863aba048c0d501211c3e310845b0c7d0a0e32386410c4211920b8c4612411008e2e1817116aa008c7fa82830b7e2dca1f6c7510e5d0a0e011864706be09bc0b88b551fea16fc52c85b917ba1c4436e83ec845b197436a40238b7e008a0c7cf29143504a626d8508804705c42dc8d6d087a008c5b689e116e602b482c829305060dfc824402382e208b42dc8d6d087a04a423280290c422e441bf86410e1e3abc13786d714b230346b6846500520dfc0119049031d1c46606818f9dfe0fb2094c3610ece0d340b8822d0b72006c00e829300860b9482c8aaf05522e6416283c7203e1aa405e8129031e2e5a116c35f13c202c4057823b081e10a20b8c5c30b7e043c30f8641052618fc796867f02e21e3c7c286b882e316fc087861f1e5a19fc19586850c7e19041498681087a16fc087867f17b2119421c80231ada05c45d185931a3e0f1c11689e10d720384163422d8792070c1b082b91c3a06b40f482070406291c6458c6517c23d8465641718b7e043c33f8bd908ca008c11681711a3e1c444f0806f058d1c462dc8361057238743888575188b053c0cd47118e222f766938b2482e316e42df8bd908ca10e413782b713c202bc3bb85eb17ba07a41f0817120d12f761ee8eaf0dae2f7449b8c0d8df22c925eec71114b33ca486d47119dfe29643884bd99ada0d7c4f0823b23da0e246f38ba303d126d623089b4974b08040e04ba3809a05025ccc4ed0d5129265248aca972f05dc2b54b958aaa3ac25c7c02b035e47a251ac52308950a6e14d8a34971720a42bb88329713313c5ed9035179d296e178841494971bbc897470f948a3b921f6ca9b14f2296c52583ed0e1d2e168b582e49703084c1f04b5596aa3b925b6cb6d1dc922d605788b496e727944f048f5809e18fa094c019025223d25b7cb7d209a2e525b6caab14892d8e1ba839696bb082407e815296ab187c7968a4496a7082c0e04b45859a37b259dc43b00552ce6537857714d529865308c5917a205746224b318be631a255fc14b00121e12557c61f0cfe2aae3428aa79722126a54fc359061d29865308bd902c63212530c15702b22f7252ec4d71a2d1c3e4e585cd14f21c3c35f86df1f2e2ee2516ca2d1351292e5258dd71505111e223849a94b729046eb8a7e94b30fcc54d47458da61b443a24a5386621aa2526c4e908fd28ae51589f894930fac5444a478aea15aa522c61f0cfe097450f4a3f8a4a041a51dc14d032927864f086b8946b34e44f68a34934b0fcc4d24a35824a0e5a519c43913d928b64ff82cd14b528ae5e182cd1511288632086d10729287e33f868705c9281632086d10c42188c1cd89f7824a00aa4fac9c10aee26f24f6c37706f200aa4dac45b136927a605e847e8a9b15642a686d493cb02c405986a893c3138428449df89be14224edc9db11ba15f457049db8af615dc47049d780aa419a4e9c32f055126d609b896e934b0fd453349a3a0de2baa4b7cff107360ddc0154937964a457457647118e22366c5c585cd173d24a6095839c921f2a6c54685771521231e1f588c692130fb41e749019566173455d48fb81f203ec36a4235816602f4127422d846a08b247ac1c103d123ce30f90fa91e303fc2b7477584b21dd2466c081061522ce38a86d4915316e42e282df0c3e19fc2738a5909350fde1fb8e9491230f042c34889937a15ec451486d95ce15ec4734863887221762b78ea10ad120d62df810e8eef02c4057840c8e8b112c8f3467789fa3b3a2cec2c71cd20b02280c3b31df913e61d083948913148c80a844a8787114c56d42f587f63a92112c403035a0f8210dc453159d0866200832b07bd047628084f90181043e10c811d15fa170c08783c30432047410d8eff0aee2b8a10dcfa116d50866112821b06ea08648dd8a468433170c17a8219044a16e48dc88f113b10bd610c8613044a086c1ba8367145a1b742dc8de1147508962e1822504360dd410c82f50aee25bc51942f59a4e0862112c5c3044a16e41e1810f0b3a15dc8dc89df243a275a112c5c309120f0c10d8375044a)))) (q (q (q (ReplayFast.packedGroup 6 0x353606680668317062c5fc446f81ba0164268805708de003421a8c012466139c91c864f17e60cbc06081eb040e08146038bfb0bde353491b523989a211d2237c4d108de48ce06e805909a21e4c6e58dad0f3e48e491a8bf7246613da91ccdcb0f3e13442768c070bde13dc91bcbf7246b0af45fc44f781a61ab427b52338bde301c10380c106220cac1978bf517e6096432782a2a463139c33e85a9093d48be178833ea0c701dc831522d97ea3d345f6522b8aa62faa0c8c19117f148a65fe84db896e136a3d8c2f10f61489e02c80e11aad489615d8bf8a4472fac8edc563180d473e1d18beaa37f372c23a5135855a2fe2767c3310e2e411c5294e27a39e2fea6f1c17b17f109e612b82f104f2378c1694cf39c4e15ca4d1c9db13452d6628d8cf2958715ec2be8b58950b0d548ed4a6595860fac54249b187e60fd453249ab8aaa152c36a48d993560fcc1f589b08ac3156c2b08264918f231c46c4c838d420b225edcccb17b605846414e3780360aa2524c9a5149131060b0816702d23102113c0c9044d229e4538ece920f17944834d418ace1b52637cd4118de12ac6014d41895a129c60049df89a217d427b4973809a050a27ac4a709e91c8e06684f70e4601924a0c1b5216d24f61f2820b07bd24ee118860c8c13182470a489b913625cc08a893a8dff08342d281bc8bcb44d48df89408a9314fc34185ff0dd21bfc2a4857509de172449e45a381b6131c4ef45498d0614fc37486ff0a9217fc37484df0d0e1adc6a085e50b4a16dc70a8429081e411c2d18e36a08f1b4433d90969c6f1b541eb867e9a83350485884289b27040c0dc493d8bee2c1c8188a908a7f35647b5853f1d3e15d434085c90d06162c2c1893d1c6e1a0c8f88b0711da17146c989689c6f411c5728e3715d9411e823922315ba114c5885223a44638dc584522388a638dc56a493d8bca24f229fc44d0aea1a042e486830a7e160c823d0470e162bb4910d04d15f5411e37086e3163114fe35c853f0b6e118c3748ee5056e1c0249ec6b90d0a37f4823893ca43f3cb423150479ed61a0c37490470b9220cc02f805b109e17342b985211059485e1108d90a427146c4b6520da0b20aa4161520796ca4162663c3eb1f2d29460888a50991315f477f47ab86aa0a72336c2cd14050316017866d018a1eac39b41c9998e057464441c78392071a8eac61d0dce19848ea9058a40b0bc45fb520197e218cc5fe51ff8dd21c128f7c029004e0dfa8f6c02705be0df474583e509ce06dc24d51e985be42248eec30d01b2023a8edc2890611474606e8e68a39f107c72f51cd8af622ba28cc519002946ee570811b12b913162628e1aa36f0aa415f51a384ba338a8cac4a91ca545f61218388a2e3046c4b34195829e06528b6cafd21fe2b8a8b5c57b11d219a4471515d95c619a45744b5b96b615f447f514b8aee15ec489512f92ee045449f49178aee15ec48b512784de375a890c68d181933ce80f857299cb1b841fa870c991b339464683a319e5359e1d98e9c96e7081c1008d66939f0fec4e78b7321dd08a61ee8d73045143e61e08ed896e72dcc8f250b987d6348420a90ad859646aa84fc081061d426e3099086a0eb0fac20a506f91f600aa834c3fb0849419e13b8dd6a0c30a5c82c4b6d89da2db282ac6ed0bd21c625c0c20d170125fe2908446867b032c356897e823f0cf403140ed81da07bc08f50498b6602462df81ba807b00f4048503d85be0f8c1ef86d10206420433f4fad89da3eb2677c32b18193386677864f19c137266e490b4a06f193c4c250358cfa0b9a062c0c500cd409e34f86a309da1c6262acb550e3131263349006838f2ffc62a81c718913eb619886a49f2340dc0b4815d19153e1647d813a9eff3e541724e059f2a35ba19ece050679142e05780bd0a15136e26d91dc9e8f013c015845b1e8d304e03b807518253dce5fd8beb1d930e8c5f94e518052009c1bf8e509b4b055c5fc4cd580ee0c4c1788da492ff0c4c1a0494f92fe226c111894e99a725a44ae85cd12b52af66698cd4930b3b2423b800d1237004c6d448a191422af446c821f12a922864508985043a246a450c223044222821d7c05300aa0eba76dc071057d3a1e1d78edb00a63a1a7b0c3bf1d390ff612185dd07fa183227ac4cf09e93d1e027829c9de70eec148921307290e661dc83989de327b40158121072d3b761489058887f189c23d8660875319a41d443998522295c6a48641073210fc026812100553b6e1d583af03f6052a4ecc4e5093522ae36986cd0ad9229e4ec88ab0aee229a767c9dd13d615e445649d98afa15ec4ec4e239c461c3275cc575217d388e1f48e229d2b14942b74e5587c610a41008c0c9c8742ec1e0913c9c1b034c2698da49a6b0d642144ce3809e2cea433d00d0aea2cb240ac05b23d203f40154809862a42e20d4c0511c1903be01880ef038a03240d483ed00c91ffe25390908fef13543eec43508dd1f3e070860113bd1c9667183a319e105061f4872481731ba40a08575017220cc42585770f9e412c40a47cf828215d43768f670b92169e818884e8283169c0a047c587d6378a05cc0b902831ba442540b982821bb405c80b50b6a17ac7b381b18aea349a0a0c6e90dae20cc0a087ff1e321fda0a0ce43106605040d886d700b601643ee87cf03361f123eec6d700b6) (ReplayFast.packedGroup 6 0x2bc079850d0b7a142a079c00f178e062c5f780cf01962fcc18a8c0900aa07ac05786ab244a2fc412a80f31a7a38e49008647003a20ec47187490efa1de43b5878505461f3c3248d3f17fd1d265f780cf01962fcc18a87b706822fec10e820b03d2257a079c0cb17e6003c5e3922517e2095419982c103162fbc067831500aa07ac05e80af02aa05ec5f587490efa1edc5fd820b04262fb460380750e7a03cc3e784d705462ffc600864908d51d260658bf30e920e8c5fd820b1cc137266af87b2801f30240658bf3001e03245f78203040a0c5a3acc6b70a19003e00780cb17e607ac6e48bff0c9e261418e8bfb1cde392c3ac8e029b93032c5f98dc91c7639bc5fd83a30aae2faa737c205041e2fbc0ae8bea9b9337246008079001e032c5f98437180e380c39687311b7e3e2c7258bfa9cc32fb47ab8e609b9311040658bf3017a11ac3248dc917fa00d4033872d1b76370484a8bf49c8b3e541764dc988d612dc45a919b0b76189490f400f813a10dc60384d917fe003c39684d71802110470180671c7600b401a8bfd096e3d1445a4437819610dc5f947cf81962fcc26c874f980e10de1088213062f1cbc5f5400f9b761d3c6df80a901962fcc18b86491b820a8c5fa8253001e10dc5f583a317f608143d98bee886f07ac05e80bb041208445f68c0709ae3004220867d05da128c1e48e96862f36fc0658bf3086e2fec18b8c070422473a21bc205041e082c5f78beb1eae1eca18bc4d708d63002065c1eb086e2fbc0c58201040e08145e38bed180e2fec03a8bf905620ab45fb8bf101960c5c01981a909b2135c5ff8c010cbe11aa21bcdc9086e07ac0ae8e3b01922fac5fc820f0412084415682b117f62fb46038bf117ee0c5c03a80330aae2ffc26c81a8886f354421b875f819e032c326cbef03162f1a21bc75f03d602ec5fc82b5055a2f1c5f880510c9a10dc39a8c070f0239bc5fd83171f1a30043e78beb04062fbc8598e4517ea0bbc13190348f9f2fe415a8e6f086e301c3af8dbf0f9e2fbc1008f5720fd39be3af8dbf1c9707ac107820b17d63d5c0a5475f8e5a3724326ce6f1aa1192e3a6879508e910de10982070f9e2fba13ecc051c762f1c0f580bd0176062c5f7815f17d62fe410482b5057a0aec5f68bf318122fdc5f8807500aa0c7412a8413019e49146d48cd50e761d7c3bc86490c9a192c1cf8bf50f2e1edc35586ad0cc60e1c3518ec10d8e09f43378c01086e00ec25a848e9c7730147b4816904062fba6f3c2050e5d372606e8bc69aa31cac5fb47cf8e5602ec5fb811f978e2fec2098317019244d45f88033023e0bbc1788bf504c634ac68f82e717fe192433e8ec318011cae1588bf888df03340d4442f8152026c1888435085e19243508bf10066379a217c09b1d8600cc13c418d89e208ac1f784148317034c06ec2b517f1034e60480dd17e6062c602818d1c96034c5ff92591aa239a45fa801d005a2fc490082590e55034e0c58c050f9e301c7258bfd17e6302406e80590c9e10bc26c84770f26372c6d6879f1b822fd4195846f17d6080c7208c0d09ce300c600923517ee034c35684f488df2fcc604864f031630147258bfd085e1f3c60384d908ee1e4c6d68dc117ea0e8c5fc8bfb05760af41028bf124822fda0c5cbf301ba01642378c0309c2062c8008bf483172fcc604818b17fe193c71d8bfd1b923702237ce3b17e6302406e805908de2ffc275925917ea417c0608e41040a3dca82fcbf318120c945fb80d30d5a489412c831917fa2fc4900803b05e248bc82f827a83172fcc92c8bf504b2302471d80dd031639a471c8bf124020074016872ba03e19246e087690e562fe413d82bd240938ee0c580431c75496627580dd00b24006800832b17f639048e752418656037402c8cef180649040605257879606aa92ac07704b24092915c3210646277e5f9872f87462fea1d8d23b04550b5603b865f17fe015c60480c3016602bc05882d5178e038406e8e2918062fbc5fb84d10d5a0c4c1788da3067e07cc3c18c070f4248ac4ef8c0485ab095c137865f17fe302432480c3016600cc0338ec30e5a1cbc39a8c010ee60ec4395878117ee0c4c17882d504f60cfc33792010d5a10ec60184b709390ec60738c030066192432f83b117fd494e26884d317fe15846035251883a397a91dc15502ba396e0a98bea85a70c4c178811f1cb60b4a0bac1fd03f207cc5f58bed17de05d491d8bc6a49f1e2c6958d1f17fe192423a524d81961cb43cd8e0302d22fbc7b284d30bde13da704c4d31c113d660b48e0284f32fe41568bf081e701643b4876d1b9e1cac6af814b0746000c0798f5717f22fec15d820b1eb22fc40608bf5064609e45fb524ba44a2fc2008c0110026052c3a582a2a4931e443c98d5f1b5a052c923c00f05452afe3cf879b0e922afa714c0591c5149160f883170f0938860bb8bf89c030c5418c8bf71c422fd23e7c05901ba063472582070c062ff42a787cf17fe300c21784d1181213b4060831106560cbc5fa8e0117e51f3e2e287cea45707bc91552438aa63012920c255062a134406984ed09ce301c600807924822fbc0f9923d2049490603c84d100ae1fdc6e5873d03fa07e45f5817517d948fe23b923d8c9e302291dcbf701a600cc033872d0f16139c3fb8c00a47303747b28bc700663532919c42317f1)) (q (ReplayFast.packedGroup 6 0x2fcc02a8075020203fc0518027015611c4603844309a2158c5ff4443804e03fc08080fd17da07dc03a80a3045a2fcc02a84310156007c00784cd018211c4603877f0eda0fa40128c031eca38c45f78bf708260d04355844317fe1354600848f0c9237045fa867d0565123e35186a70cf21c4c36a447189b22ffc221ceb3203d10c600f800f0186033406084e118050c5e33782b317e90c4648d847685670f84176422d820203fc0a5c0250459028e012831101460aa40a58beb01fe0404101414b8622007c0078317004a028c154869501823024340864908622ffc05480a501d6110c1598bc70296057423a8bf917de1e54156873724722fc2159c18b056a0acc070806f17de2fdc6018da50d5a23a2221c311004a028c154864908622ffc054864a886f300c7b280e117de2f1c0ae8e028863028c0128f5e87db007c0708e328633405c600431781460c4401282a9062e13ac5ff84e7180210d42768c07014602a407580270032007c32484770f1a1d4418c83c923ce405c101810517d90c6618b869b0622009400782ed17ea0c6c2078bfa862f028c188801f004a003c060831705da2fd41898bf706320b5413c431986c21a8a18bc311003e028c0138019004a479c292822d8552080e32b822c8147026c18880eb004e006400f8025001e2fcc18e831506322fec5fb8bf50542300c0518f81018238a45f78bc704060f248f383db17da0c5c17390a706b62fc47a886a50d4600cc60387150be610c4080852917d6128c0ae8c0100c60fb480b44318c9202a404d86d51d662ffc7618e53180212943ed431797e60c645fa831d17f6080c1ed8027003e00648f380250cf60c5c603852522621594083431797e60c645fa867d18020c745fd820307b62fb41e4831517ee028c00f8f8117de0a8460180a9014a03ac2f98597202e41cc3ab420397e60c545fb800f0622028c18e8bfb003e030418c8bf5004a35bc1ab840481472fcc18e8bfb0622003c051840f09ce30042758bff086a13b4603831917ea0c745fd80a901d60f241ed8bed202e1d4c6e5923e8147139c60084eb17fe10d42768c07003e0a84601831917ea0c545fb831d17f602a405280a3013e0c4407580250e121a5c17382ed05fe0f241ed8bf117da09542cb90170ea61d5c39087a9006617545e385f304050a8600784e11c0109f638a867b0da907ae18884d3001e42346ed8bed01d603fc29285570ab22ffc36a81eb1802165c3fb878d0f221d443b090170bb20f24384840e83d7376c013819789ce064633c8f8e82fb192432f847117fd03ce18a818b17de033c27581ef00aa034c324847f08d6153c21684391802301c5fe8f8d1ede1e1c8488c0881a70c5406781ef04aa0a8c3b68dad0ec2153c60384d30e8217cc831807917ea300433e8b490b2a1742068c3251bbd032e5fa807705e2368a021cc0900861104600843917fa10b40658c03099631bc26788db0322300c066818b17de30142fa84f30f3e1e248488bf105722fdc35686b915b1032e021801d01c238e40658de317d5032e02184390a9e038400e8e39088a062c5f78147032e0aec15e83bf2402190c5fb8a930826489c5fd4043949a010c036c65f17e5010e2b18beb0ab6293402c800f1d660e8c5fd8d570e2e0cc4207806d23cd003e0658bf3001e300c02184d30e9d010e0078c03019a07ac0be80d117de034c5e380f317f6083c105821317d63d5c60385f304fa010c602814b0e9a1e943d4857f1b3a3e1a021c0d3178e06440698bc7001e300c0688bef01e62fec1098c070be603340be831701962fcc0f580af1cd238e45f8804304aa2ff46d48c0908620a8213ec317001e300c06680cb17e607ac05781551b4a39a415e8bf120a62fda079c00f180603340698bc7062e03445f780f317fe032c5f9805503d60c74055875d0e922fac1088c070be610dc115855704f910de2099236862f032c18b8bf281a7032c5f980d3062f01d45f6820904160c5a069c0d117de003c60180cd02fa032c5f981eb086e1ce4603831d062a17cc5fd8e6f1c061ccc3ae8415045503460078c03019a05f40658bf303d6034c1008205178e2fb45fd8075063a1ce2066c0cd01a21932101c18b17dd05f6324817d04062f1a218c0f317fe11040658bf30632435c5fa42a1801e300c0658bf300aa07ac05d8c0118de10c4279879f0f3a1e6c3c487970f0a1ffc2478319062a2fc43378bf517ee097417f82e6840703cc5ff800f1806032c5f980bd015e11fc235801d0872110c60084cb1c723dbc0a78beb07462fec105821317da16c46038597159d05f632480f317fe07ac05e820308fe11ac21c8c0117fa01e40be420381960a845f9417d806a06a2079c0cb17e603cc5f5820f17f60c740078c0304062fbc068817d178e13443bc871c82fb032c5f98055001e300c0798beb04062fbc06884d104122fb403a81eb041e2fec18e873d1b9602bc285817d1c72010c7488bfc8a17003c60180f317d6080c5f78211180e17cc306850b029e2382285c0f317d6083c5fd800f1806134413e40f3801e300c0798bef01a213440658bf300aa07ac3a48bfb04162fb403a87790a161f3e8df873c8a17032c5f9831517ee003c60180f317de13440688d170a151de6065923d17e51d260658ec881e7032c6f38bf2801f03cc5fb800f0a1748d45e340f3817a) (ReplayFast.packedGroup 6 0x8b45fd871703f2007c00780ab033e009c00c840f23ce28fa159c0ab17d601d40218bff0146007c007832508620acc0608e2901c6039c5e38bef180605742688db2856702ac5f581f500ea010c5ff805301461334273874318021e543ee425981562fac0fa807500862ffc02980a317ee1d7c18b87430f2a096427387dd180109665fb875f01562fac0fa80a300ea014c18b87430f521cec6e7806d17e62fe41d18bfb03f2067c38880270032007c0078321180e0c645fa82b300da2fcc12c80ab17d607d40518027001e1c242ec85d70b2a165c60084a3093619bc16b83c9080a107c5f785f30972300a18cc0ab17d6003c0cf871117ee07e40368bf307462fec1908c07003e03043af81f5014601d402983170e861ea439d875101d6009c18c87090bb216542cb8c010cfa128a18cc00f13ca103c33e83c906310c8600f80270032009438b8ecf2262103a18bc0ab17d601b45f983a317f607e40cf804317fe009c00c801f001e133426c84d50182301c6008717203a19f4159c40f23ce425a116c06d17e602ac8e741f980da06ae5f980ab17d60cc4397419186420aa2036c06d004a274a036c191180601b4196843101562fac0fa80eb003e003c2708c0d01822fbc21b80e10e5a1d1c5e3419180da0cb4218864901562fac0fa807500862ffc02980a309a21f3a036c04317fe02ac5f5801f001e0cbc03684cd09a203046018f6501ce03845f78bf7178e047e0ae811e80db0cbc218864901562fac0fa807500862ffc0518bf9056a0e9c5e34043832201b40d58bc7032219240558beb0746010c5fd8bf9013207bc0fa814917de2fb420f8f4d17ea39c46e04043804e007c00c80ab17d60e8c5fd80a303221924021822d001e2fe40fc8bf7083a10148f387b5180603348318bf51e9a28fa0fcc0ab17d62fe41d18bfb03562f1c0c88649014603ac3af81f9083e2fbc0ae8e631b1d07e60c886550cb6028c021864901562fac1d18bfb045a009c00c801f004a003c0fc422d86460ca45fb8bf50ebe418a0d5c0ab17d60acc06e800f0322010c0558beb03162fbc0f781ab07da300c066864917f20af415d8bf717e2414c03a8bed0cb619546be41ab8c920c8c153832917ee2fcc5fa875f24a9010e0d58bc701562fac116804305672fec1d180dd81ba2fca021c1ab178e133400f800f00860cc4060404381c2010c60184d3180d08b60d58bc703162fbc0c8864901562fac00c815502be369471c8c05057a0ad415d80e117ee2fcc5f880d3180506ae0c880ab17d6009c00c801f004a003c0d5815d17f22fbc7af865b0caa2fcc1d18bfb0662107c0fcd131080906ae0d5809d1c0506ae05380ab17d603ac70b4191804e064423f41978146347c5fa8077035106460558beb014603ac00c8025017e02cc26684e909c613741548c071802300c5f981fd00f203341d18bfb17f236c40aa8e391cda2f1c0ae8bee8203062c021815f17dd03f63958bf28157028c075802701fa03fc0808bed00ea02ac0c8832506620cac1978bf717f62fd45f9875f079601540d58bff0ac6301c0cb8c01202e135c6db41ab81560cbc5f9832b17ea096405181ab247a0a8a0d5c0ab065e2fcc02a80fd17da0cc45fd832b17ea0f2c12c832517ee1d7c0c880bf00ea028c07580270ed21dac6e787510e7a0b5c0d584d50cde16542518c00832302ac05880fd17da007c0fc81f7180e355c5fd40ab801e0acc5fd80fd020203fc055822d0322411c36a419181560c5c0c886a70d56003c07e80ff02020acc5fd822d074a300400f80c101862fb405180eb081e10341e48411069e2fdc1a0877b0ea2405c2b28c068323003c07e80ff02020acc5fd822d074a30043248eb303222ffa1d2c6790cfa0e9436a422d81560c5c1598bfb020203fc0138a530c923acc5ff81911f1e30020c8c01f001e0c5c06080c3045a2fcc07e8bed014613544c281ed17de062c38e8bc68157007c00783170182030c1598bfb045a2fcc02a80fd17da01d408080ff0146009c38487150e2e1b5460381f90322300426b859701561d842ec43a58e2a425a18bc317073f13ac5ff4317845a2fcc21884cd00aa03f45f68075014613b42738c07180207e471242b3845a2fcc02a80fd17da01d407f80a301d600941f481f70862110c3aa82b3099a13ac27684e70e862ffc6038c010ede165c80b843507960c5c24842b388861d5421880fd17da0fa41168bf3020203fc012839f0c923acc5ff83a505662fd21d2c1f7014603ac01382590796418c6e081ab09aa1da42ca8c011b9e128c33782d685670acc33d896c873f007c00780c108861d5421880fd17da07dc1f4822d17e6040407f80eb004e009423884f3073e300426782b31ab62fd42ca9256873f009c279843101fa2fb40fb822d17e603fc080801f001e030423884430eaa0fa40758025091e0acc3548bf50e260f2c36a81ab074a0e7c2cc448f80aa19bc2b286d50cf6123a279c43101fa2fb403a80a303ee08b45f98055004e03fc080801f001e030423887430ede110c3aa83e901d6009460384f31802165c80b83cb17ea0acc33d866f0daa124421a856717fd13ce5f68f8f099f0154337867d091f1dd45fa447188e2301c26c84d717fe30040cbc1971a8111c62b18bff09a2300c23884d5180111c624785030fb6159436a4443886203f45f681f7045a))) (q (q (ReplayFast.packedGroup 6 0x3c0aa81491cb503760208bc700221d7c02b8bf3062a0372003c10100b603cc26a8007180103ce008805717e60c543af81f8800f03cc601800f1b86004402b8bf300822f1c604832b0c9e2fd46e087711b761e543968473000e3af2080c0f3180611b4008805717e60c540208bc70ebe2fac5fc81010c921c7426c8c0700a618141d18bfb1aae107c60f905720ed04065f580f31806004402b8bf3062a01045e3800f18121384327883f1012371c6de8c01180e014c302810117ea37046dd872d1d7e2ff425b8508820320f467740f38022015c5f9831500822f1c3af84d101bb48f438e40d38b4a06ea02bc32f00ae300c02e800f1bbd015e02e8011001e030406984eb17fe015c15440d39812034c23e8bfe81a719242668041178e0044356875f001e13b42738695180e30046e287931b961e543c0879f0e6e13dc3dc8e030bda2fbc0aa824f08220cf41a18bf505de143a008cbf700223022066d23b17dd01b612a80331a9a09ec3b28734802303f4008800f0c9e2ffc19289a0802301045e3806d00b6017402f801117e62ffc5fc82b717e2095401980670e5a1e2c6dd82a3015211d2036c041178e003c03683251806030406684cd09d6139c2768bff1802301c6e280790f26372c3ca8dad0e6e3b0c0198bf105562fcc7c58dc101a62fec5fa86971efa0f6c1eb90a681a701045e38043001e3e2c7018bfb247610342108bee814310e42208bfd09ea3002020d23700b2010460180e1001e028426e80c10666010c197833117e62fec91282c107462fac0bd81528143010460180e103162fbc02c800f17fe028427080c1065e0cac1988bf317ea2fec6e0876b0efa42cc92540a181c2302402c800f0c9e2fcc1978dde8083037460486ad03162fbc0208beb023e02845ff80d30f061e843dc91da81a7062c5f780430f6e2fec5fc817b1bb5028618a84d10c9e13dc3cf8dcb0ed63a32020c3150ebe30240c58bef03de01045ff84d1206d01060a58041180a2fe415d80f317e10106020818b17de07bc18a805518121ab43af8e090202301a020c18b17de07bc18a80550ebe30240508041180a057c55f84f6808301e460084e30882062c5f78059008611ac6b0854b0c9201040698bf08297062c5f781ef181217cc2fa8c07180a052c050854f20f22ffa0a5c18b17de07bc912818b17de17d460285f3180e1d7c6048bf104aa052c2a78bfe829713443279024823f062c5f785f30bea490c60340578666139c60084ed180e10d403c8057019a133412d826317e22fd418981751b710276395854f180a13a402e800f065e030408f85750086003c5fb8bf9013a03ae1568bf10e6a1e0439687730086052c5fd819717d61eb407581f117dd065e396877302962fec1568bf10e6a1e040fd80eb818602c407582a91a3e494c5fa8f6521662fba0a5c0b1055a2fc4061800f0552347c12982d317e9047e13c8033023b030c03340d18ebe010c00787311c0602760aa81531ed1026e27b8c088133187c322406982fe054a030cf8317d9004608f8beb0ebe2fdc0668c03001e018408e87b517fe027404c809b00d2301c718805d17e6193c008924908ed01a608f8beb0ebe2fdc0668c03001e018408e87b517fe027403480d108ea01743278bf280d31e443ca8d5f0e6e41fc0018068823f03245f7875f17ee0334601800f02aa3da4919860a823b2f1c0648bef023a3884021800f02a504765f5875f24562fda068c00f01860334601875f01a22fda075c0511a3e1a845fa8bf100ee0c6c0198da0815707cc7c640a38be2104c115406d81ce0342029cbef178e014c007806d064a38c2029c0a302ba02740538043001e017402f8bf317fe0e8c26a8bfb1802380c72f87170e661044029840f0eba3d5c5f683c9076217b4055406d97de2f1c5fb806d17e603ac5e380a3023d03ae5f78bc700da2fcc051871701d604748478c0109aa2ffc32f856105510476007871701463d5c5f680ab0792103a075c147099a003c300811d1da239e432f865d17fe1354600897f0add01b6051815d013a029c0548043001e0e8c5fd87171cbe103c20883c900da3d5c5f680ab0bda3b441d88e790eba19246c740ab814e42c42ca8db50f6501b638b800f00860f640298c0109aa2ffc03685a5216101b676885bf1cf235cc7594053a11e16fc8404043801e007c01380ab17d6010c5ff805317da040c082806d099a136426a84d1180e300460185ad0946126c33c86d50e26423c08e80a3865e0cc44ef406d832e01b460380eb02962fcc0218bff01562fac05181a917de07bc0fc41a980862ffc0a58bf3003e01b46038b6d17ee062c5e3923d1011065e0d5814b865e014c5f681050206052a075c01f001e030c06680c109be300a036c06d17e602ac5f581fd00862ffc051872b17ee2fe43af82b5055a2f1c5f8803300ce1cdc0cb81a90f2a19240e5406d845a2fdc0558beb03fa014c5f680a301d6003c192843100da36c412c815507462fbc5fd842101c610140d7824680db014c5f68027004a01dc03c8bf500da300212cc22d17ee0c9421880ab17d607f405180eb1b6205746d282bd178d08b63af80ab17d607f40218bff014607e691e898480db139c33e82ed036e128a029c04317fe02ac5f58053014601d40fa806d17e60acc5fb82590ebe19240fc8c0709b21d0c3ca831083f3) (ReplayFast.packedGroup 6 0x38c5fb8003062a2fcc91c8278800b000c1898bf5062a34ac5f940038022001c00280031eca134c0168c0717e6473c7138bf8800700140208051000e03a40068c0117de004c5ff801117d62f1c0078bf300061cb46df8dbb08d6192492387b2801b00445f5804109ae0032001cbef001e2fcc0088beb00822f1c0ae8051000e03a4002801317fe030c032806700062ff46a286491b92363a007c27900222fac0208bc702ba01445fb8007018602c400780630e5a1cd43b9878100a62fd4859803517f5014e00280131a562ffa028c00500222fac00380e71806134c0168c0717e62fe4928872e805b004c5ff8041178e134c603865f0139004e0088beb000e010426884d918063d94006c053180d00160028bf3001a00445f58007018601045e38051002605745fc8bef055a3d940718bf117ee00b460492390d5a1cb492780ca80870dd41cd402d80822f1c0088beb17f205745f7841f01a1004e0088beb005a0404003802d019a1cb43b9801117d607d45f6800d000a2fcc009806b17ee030c0588041178e010c007805717ea00d413c40579f0608ec7a6403584ae0b4a016c00d000a2fcc009806b17ee001c0618041178e01446d0802d006a00cc04d8bfc8027010c007807700f201d45fa8c0117da0f6c2d481c0800b00340088beb000e030c0588041178e010c007800517e20954009872d0e661dcc3ae8bf900ae029c5fb82d317ea0284208841f17de07bc11389b9038601d403040a180822f1c007800517e2095400380c301620034009872d1b76015c3b980a717ee0b4c5fa82a300222fac0518f4d1c3a07d45f6405780222fac009872d17f2003400380c300822f1c028815d01e62fbc3c2841f0145004e0028bf100822f1c0198012800b00445f58007015a01045e38043015605745f78f6501ba1cb408f8bfd000a1dc46d6879500ae01dc03c8bf52346300202bc041178e001c0088beb02ba2fbc7b28f6901861d04603854f17fe39ec6a64005800e00445f58041178e02ac0ae8bef1eca037439680050f36038c5fb80c305461924079805718122ffc35680a1203d00160208bc7000a353206ec00d00822f1c0088beb01562fe40ae8bef083e001c0618051014603cc3c240ab801a00445f58007018601045e3805101561044066872d0e6603743ae8bef03de089c3c2807503a5037620f8bf8815700340088beb014602ac068c1fd1cbe301a066c007018601047018bc68157029c5fb801117d601044eb8bc6814f00345fc841d00d6028e03b8075245901ae0088beb000e038c5f781ef018601045e3805120c900360088beb17f63b246a8801117d62fec764801117d62fec0fd8041178e014400380c3001a1e14396806717fa01ac016803301372fc412d8007016202b40208bc700860aa4324802b167610e46008dc717fd01ae0088beb17f607ec0208bc700a2001c061800d0f0a1cb4035406780822f1c01a8066801b2fec0088beb001a2fc41d1913517e5019e00380c300822f1c021800f023e01947b280cc801b00445f58bfb1d92001c04d8bef1eca01045e3807717ea00040088beb0186347c324800d02c2302435680670e6a1e8c693866a801b01045e3800d000e030c031872d0f1605f204dc041178e00240088beb000e030c0ae8e5680d701045e38013823a001a008c00700822f1c021800f0022038c5f7923b002203f4007804302a6004c12880070022038c5f780e7180602c40208bc701362ffc2ab8563180a067460381f31f0e1c241df840d00d60fcc5fd409b80261e2c003801101ce300c268923d08e9004e00880fd0e5a001c00880e317de039c60180c300822f1c7ac8c050aae154c5ff8c0709a207cc701805702aa0c740f58bfa8023001c0208bc717ee004c5ff85570ac630146038011249a3022008c01317fe158c6038557180a01045e38bf701a21d6c3cf80111806134c2f7809a802309440098bff0ac6301c2ab8c0517ee00445f9831500822f1c00380c300a203945f7816903e617c4055822b180210442098bfb0eee1c242e9859508d61a4c5a4401397ee00445f9831501461cb43c58dbb247a0a8c0098472814701045e380070186010c007815302aa380a02bc007018607e2008c043001e054c0088bff0abe159c1328f5e8023055400380c300822f1c739815517ee001c0618041178e010c3c58bf90f5a0ab407487f717e2300403180eb0c9242d45fe84db05aa19f45fa4007814e2fec02b800717fe017c0088beb03fa355c603401181ba300c051800717fe00440208bc70aae158c6028c070bde03443cf809a814f015c00380a717fd015e02b8bf5000e2ffc02f800f218e001c1cf405781ba300c051800717fe004402b8bf3062a01045e3875f00a201dc831873d0c921cc408f8d4317f9047e01a8d4c81bb028c0038bff00be004402b8bf3062a01045e3875f00a2003c26e80c106562fd403b80dd0e7a418c39886491d7e35145fe40dd800e2ffc02f84dd001e030419880dc820307bc5f740dd97f6029e0fd81ff2445028e0538c0700ae2fcc05191cf17f6001c5ff805f1aad029e02b8bf30146473c5fd800717fe017c00784d309ae300c60083311b85028e021800f02a6029c0038bff00822f1c008875f02aa155c2b18c05180e134c6018e4901a22fec3ad8bf902ee028c5f7400781ba029c00340f38086)) (q (ReplayFast.packedGroup 6 0x103636e8845081a3c4441c440d816e0ee43f891a7016e1b7437b884500ba016433382c3107a320484243d7a34e413a126c08b061d091e14882c484731c9464541998da60e5a05bc05b00b20f5c05b819b00ae1efa05bc0b7109602d4056805b00b206643df824700ca042411c8137081908e63df86dd1e2a20a20ccc0b71096016c02c819902121954414824d04722e2c77d424d902209347b385c90bba169a32ac109026610367dd87f087af45cc05bc0b7016a40b42068811205a017c02e884f07e60f5c38086e719c220f21ebc05d00b632321c4c58501c506765aa8196828b0efc6cb40e382660ed4071805900b60662071c133028a1b4c2a383b51afe19541da8f1d0da61b341bc804f031a0e2467186d11fca1a5436886cd0d4a0f5c15c82ab033a1984071902687af1b34369842507ae15a2359cb0b1f2e270a352c0bf064a164234ac67f06563dfa1c4c3891d3a08fc6ab85688cd70fa40cb465586ee0512326c4fb1c2515fe2bf86ae8c974764898433d91f614f419e46178b1224ea302cdf7061118068728bb122ea2efa2b0c561139517d682c84688bdf01cc03c8c188bcb01dc03980791855176609885468baf1b54293c5290a4e00aa2eacac907d62a1a071c0e308420d922e9c4f10d65174627380408b4b297c5bb8b7a8b472a644b282211605166616f830a8b2b06dc29481068a1b082c1ec8d92897f02bc05e850c894712fc25189488b231094215823f002115fe25386708acb1994803456387f60f7a267c4cf1aa915862bb89c08abf016401f906e8ab714842b64559800e33f22a5c40723ce3cc22a2c1e90b720822073c0e70a19107e20f8e1f0fed14fe2739018895f34cc24384ae8a1f15e45cc450b8a2606846c585350be2364227bc1151ee10c8685f8575064113d61f98a7a89e71bb40fe871889c7252c08888c88283088c6c381410bf1137e72e871889b7139c24d44d98342379226ac28d06aa191c1d8c6b907620c3a0afc15f1795102e198840a860f3adc18344d38bca241c4bc81111471050e013801d0285133e5269056898b15c4223856e897f128c4a1427f84fe0a2c01544a387d60fd44aa44979ada25ca248c491225e044c0888a368923241444f811b1179123e1f58e7c891b45fc50d4477822243845cb447586d63f1a239cd931af206e2238cba70af22de2237ca4312720884504446d817240e2191c3231572260410e891488af2e9c87689988887225c4a5822312b910fe4d88a64886f1b343698e44886b39f41e78e650e963702218c6cd0da60bf67ca8e0e8263048c098802a83db039417e40ef83da03ba217c2071d4d107e26a848c8547039c151441d878a470a1f6c1871bfd0f762ff85a287af1c5c7d643cb8dde10fa1dbc073182508261048da68763036c2624219880208621d3c44116950e968468df2873f19bc224434399060b1a1a0c0d71c350cf60258d8c830b0614869432d8b86118a069c20d01ee077c069432982be37e2191c323043e088c4a84323913a2352190c6f70d761afc31a8387089a04242a343198aee0c6218dc66516250c66289904d1e7e166a18bc6110c2e115a18ac3dd2312479a132c26501450c4e3739059055a40a2188c3c518b10bf6270801085af16447d342d588ba3fd2169c351232d0afe1298d1f07bd0ace29f8b40839307245ef42a389c21d62150c6ef0add0a5603e82fc84f30a241ce8e81061d09962708e9d1dfa039400842638cfe0cac353425b96da1ae212cc56f01ea217212bc2e304d9095615f8253865a0aa2128c20b081908b610e8d9084570e543668702844f18447e74197832e1c62100c3fb032e47820fec3e91cf907ee27886b483f317c420b41f59f56230a0f8cd190cfd07be32e820304ca0dfa0f5cae30af6238a0e9c6691649072e1db8ae88357134468b40ef82c603ba0d4cb5520aa2f620cbc42716da10920c6c05f1465062e00d8025027905f65098a0b08a628320bdc135024a09d20bbc89b02ee044c08d88b882ef23fc0888a3082eb035c049416b8dd61c620b4ce350e31059e1f583f51539058618e846e82bb3534268904282b30b348fa40fb81f645a20a5c2df23da22a48c941499c7a294c1ef411f87763cd208ec0f703750406022914881fb011404740f38362160c59240eb822205aa029c05301390376450824b1995034633f830d09ce406a066c3b91251032e705864281870b7c18640ab89e21aba054cee5009e3a7a053c28b22c9029609a804281470d6435c40a18d0e3a3a04ec64301371b441cd406b89de1832033d14b16b501960ac80651886059c5eb406582c2056c5e7406386b21092030c6630d5d015e7c88bda80a7116c230854512dd01461b48b651dc9010616f867e806b125c33f402d852a04e41cd401384022e145b180f7213900461988f52801f12fc891400d918e0fcc1fa88c0800f42847bd90a3164100160248b3a8007003c5f9872b001e2fcc0088beb00822f1c0068bef02ba000c054800701862fdc0748313000a2fd45ff8d1f085e19246008ebb0cfa48a2007cbf900060c745fd8007015a0a84601831517ee00445f58041178e00345f7815d01520294061800f17e200cc03187330e6e1d743d09251180e17cc3dc818d1ca5003e0018315056e2fda006c003000e038c5fb831317ea0c545f980a9001a493c396400d800e) (q (ReplayFast.packedGroup 6 0x2be410d868315ea401c33281a38d122bca063c0c70042068c0d281fd0d120a1c16782d194522c72167c59b06350a1e22987f51fe62c4a0fecaeb21aa1a2457241a58d0600820d1c0c700422b8c58785130d062c2c2438d2d0d122c2436d86151c0e4312063c02114e229b43418a2914e900860fe8021159e2b34289900d205a3eac2ba88db07763ebc505402183fa00840638adf0436403481685751f560eec29c88df022a283a063c0211452008414381fd15ce28f42414021850e0c645718b0b15e2121c2898b0d107620dc6968d330342068c0d285c91fda257c58480210b7e19c416882cf15fa18643d785cb1dae174c22a80c70e3d0c6653a8a71145229b20fec28706322b3c56d8a6915ae2b34569851321aa2b540fe86dd075107f66c585c903fa05aa1d4c6130d8e0f345014319850e0c6456f8ae714522b8a18cc28706320ea42368af716362c842cdc613090e144c2298533200e34b476686f31c0d11b614383190752114c2368af918922bd2236c28706320ea42368a290c0111b6229900708da2c72223c4471fc90ea658583a9161d111e1648423830210aa1d4cb0d15e2121c2898d2d033e06844af85bf15fa15dc7ce90e31dae042410b807b03d10c6653a8a7114ee29e433487f4850f0c641438acd0d261cba143c319050e1a4c21184470b362a345718ae515d21b940cf83c1002e3cec13783a90cd60f422cdc287084613e60cf848e888f1a4c22384530e3a111c22984830631111e361831888471a4c2238a6886331a4c18c8adb15a6435456a4319800e0c6421143a986ce0dac1ca8a0c86330a1c00384f906320ea2236d0031f9d0ea6229846c86330824229819f06321b2c2d5810516a61c6218cd14715e6144c2998d8b0aea17247e942878d26166c18c851107520a1c56643a98632111c34b83a90c061954546460395ca2b8c3958ae887530c6430183a90c060c6438a8af68753114c38a83a88c071b0c18c444794e21afc53543198d26001c30180070846166c003846309f2114c18c8697088d166e349859b0e422b34397cacf0a260a1e5698ad50c222b6479d826f045644fc505422b87760e74143822a8e43166c3908ae915c62b94535872b151a1a5c32a472b8cc62b7c395872d81562b82395c5bf12b21c960d0848e8e43166c39084530e4a120c57b47258e42114c1d4859b0e2a1c8235fc4530d7e29da390c59b0d871b0c5784655802e1b941e08197033a0d742158be10476171a2cdc693000e180c0038423000e118c39284810ae2166c2298cb30caa1c761d48af68cab1954229871d0342451c390459b95e22c3c5868b090a2645342cd85750b92424a392c00708c613e4229831999660c6457b865594ee2c8458a81a10db6259484c85bf16050c6622983190753451c579431988a632cc68683a90b2e19540d083188e4325842df850715fe13c4689431988a6451c58b89610b7e0c6457f471d88a61afa38ac45309051c461dd8d4e8e133ad447146c38a26233c8068fab142615d47d788e28d7f451c539465594f229cc36d90990bba29ba301cadb1ef22b5227cc007161e3de4584446d9fe62c52211caeb1ef22b921dec453228d0ea668a8d0d0b2e32ca123c2df175a010211ec0951fce011c04c419b864a03641b2415f877235720adc26f0212010a09dcaeb01c70f0c58740b98442238205bc0171a3102d68b88aea815b0484032c01709f1017e3448a7280bb178c877405b877a162c6a740598bc615b2010c16b07d20f3c3618672803f005c09a89f6802f02dc00b83c11fba005e00b85c31096005c38480b70042016c02c86bf003e164c02f805700ca10847a0401f80421efc00b884b0d7e02dc11e805b00b206c402b4017909600843df80b700ba0ecc02d8059002e015c2ba83a8802f008400f801700ba02dc1d980b9027a02d405685bb049102e6056805b00b20e5c03290330c06066a02ec84b00ba017e01087be80bb1fc402e85bb08da15d452887d680bb1c2405b8017003e008409d805b00b21eec88e806500ba108c0ad405d816e016c02c806508462982010c84b016e195401083b501c6057c41987110751008602f8709016e017402c801700420d441df829d0589017e32a8709048e02dc02f805d00b601641af83bf1c8e057c21080b92052211441e86671919091e05b805d00b20ed41234713852e28821d4c709016e017402c835f058a21141378291075220e235ac3b50486109a32ac5890caa20cc36e86b48e2315dc41447098e1216ec41991fd109602dc1df8d370f7d1c2642591fd0d7f02dc41483bf07661efc3f891671f7e20b42dc87d68d6b3c6441446558b0a412a0cdc05f00b641aa0afc0b700b60164121819a82b731040af815a8ac70dd42b143d780f201d463f40b78caa02dc1eb83bb22e50f5e05b83d7078e1fc481d882907ae22c43df46a585123bba330c2911dc9195632a86610caa0f5c42587bf107a349c2bd8c9510511986726883c82b7016c02c8c4117aa056c5e646558caa356442546558db61be41eb87bf0caa15ec2dd88288cab0f5c05a80ad00be0174419902f049e15f46608cdb0c9e33722d3c3eb14b63482206c11521bd0f5e05b83d7078a212a1ebc0b70b4e0f5c05b840d0caa017c02d82b70c82349c2ba90568cab20e402e80591e5209bc13b82c306aa1f922d3c3b90fe1) (ReplayFast.packedGroup 6 0x69418b85b321de0fa40e28a8b101e2a4422985d31faa438c29985390f5e033c0f986c51ff2135c66a83ce838b005418b85b3002a00ec0d281c515a243bc1f485b91b06255a0e2d0ef07d2114c29985390a221b141e8819f0b6212042dc84170f5e07144ae4317834a005454985b315fa219c7d5822311c5069600a85b7034a0c5c5748acd15d619a40fa872c862f005c18b8463034a00540fa850708662b6c590813b160a13c42238d0f13461bb42f190af1a2213ac2f88c55047e3362223c0170b261bb42f18061162e1a6c0a28c54886707d40d283d5217e15dc19a8c49228e45543498afe862f069418b83cd15d10c5e0d281f502320c5c59083d5839644ac9074317807600541678adb02762c143d784810a42178c27c85b082332a2c54d837102322a420fac5b3002906965878ae3002a16cc0d1c6031a4d00ee01d8a6b002a16cc53788cf13fa3f0c0fa403b94e200ec53c868921aa29ca08cc4531dea4262063c4f11a1d00ee53c84831f8100862bd86fa802b00ec3728ff70076005401085c512b2233c5068fbb0222017e7d588dc8043008401d8651088e031c08c868900be2a3c236895a80bf144c02f8a0112960dac0d083d11196404202fc51308aa1c9449a805f12c104664a2911913f9031e467803a80bf0dac7ed403b804200ec02f8a6b15c626f4341866d15cd017e00b803b018e0054010805f0ca216f44d1856100c61a3c0d1857722022be40d081a9047e1a0c08c8b1c8347005c2de868f13462bbc4ae81a9034208fc3418b0102330f54280836b21b5043630d89a280c72ce453c405f80c60054010803b00be1944223810d1396259c0d0836d0d06166a086c6b312be2bf436e836d107620dc28984a50a1641343638119021a10cc18b81a480c7349c57c405f9a4e29e201dc0c700420054341866b00be29ac5718aeb1df200ea02fc0150042031c33585c500be018c57881a315f119ae00b85bd13461a3c0a281a880c719ac4b38063222e286a031c0630b7a23ac2878b048cd71acc33585bd0c051ace28986830075018e1da80628077402c344803b162519ae587895f0b7a2bf428788e300c60ed48ce8a1280c7005c031904507fe08fc5ec40c78042031c32ac1fd15c519462e280148c0743fc57e40c7888e017c010801508a21a0c0638af915de15dc0d1d00b0345031e063890f0b8a180c39289668c07144c01d9154818f144c2e286031536259c58281a121b24134277844d0b42031c76946038c061a2430cd00b1529180e28985c5209a1134805861909de180c86c86338d122bfa30cc5c50c0606842d084810d12132c8c58afe8c071a244b04451961e3e8457e405f804229c453c805f088f16f400a422b8af62e5a02fcb392016017a010c021217a008400a822b15be29ac54688cf141a111c2e28958888f06843e2422b80420054115900d205a15d4228844689e73eac4744451919e40b42798451141e0f1448644518b8a144c8068575209a18cc6eb8451126913ce2e28454888f29b428983bb078a27f47d788c28457008400a8447045617142798a0f223e256a279c22b0b8a144c228893511623eac44b4455a14a3eec509422b8456115457b8a8f137e0fac7b6445588aa2a641f584f288ab144c22885c512562ca44a5422b8b7a08ac547845508db3e8c577422b8a2608aa228c1a12022232c73e444794da29dc531844713fa3eec08a81f4888f144c1158b29135908ae144822a804310d4010801508a2111c57c846d14f1166e1ea8b1c888f001c24184470b7a19a4298d12b1a4d13ce2e28c1d12c9111e2238a1306d6349c7e290ff12be16fc57e4447802e1bac1d9819706da0fa422386930d65111e1d983510512111a241ca710cd229da228c01508a23f0457c846d8b8a259c0d08d8b0b9213ca22ac5c512b5114653c86dd213216f45374021804210d65748ae3079b0b3c575402180422bc457b8af9059f19a47e040c780f612042654021818e008400a82cf086a18041b8845106da0fac1e68f9704de272c7948289143511460038649075110d600a8021018e0b3c7e08a9b163a3ee413783cd86da0fac690848f1f2e0b2c0d089cb12ce022c18643ad875a3bd437b43ada2a614c485f42cf961e2a4c1678f7707530db41f586dd1c7e349c1d6857b08690b3e7e08b0e818f00845388a7714f229d43348a631f7209bc5018b290d620b2c8d589ac8043031c0108af715f20b3c3498af2859f1b6c788402180420b3a1b8ca990cd22a6a167c0c706e20b3a1b9c90f217d0dc61b88fc10d262c5a1b8c5130c220db46d742cf94f243543498a72818f2c3c36e86f700431a4c0034015802a42f401080c7159e29a4566868315ae144c3448ad506da3f8a063c021018e2b7c57186830799031e00a8021059e1a0c063871506e2144457a8613151e0fac1b985e90bba005c3478af50dca1a443398e45059a26fc5ec835b119a171a1b9ca8f0dca43bc0b4820f0ada3d742c58aef1b0e237a1b8c4531e1614ca063c71514d9005601080c7159a2b3c2898ad314d22b6c00a869315ae00ee3098454802b2b6c2898ad3104a208c56a86110cca1b6c3418ad71f72401c7ec83a9007611441b98371002a168432887950fed11561b686dd0d8d0f365148ae6863328a458942cf95e20a1e3418b0b1fde06963448b08818f00840638af115be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c0f840cb802e032a07dc01701f509d600b82748703005c1c0417b802e05ea029c01700a5028600b80a08353005c0d44531802e370a002c017000914a600b8ce28023005c008451f802e382a28bc0172261142e00b8e2c89f3005c62a44df802e3d1a26bc017224112be00b91fa868f005c1a3449d802e2f821fec01707f911ce00b8c0c8733005c1cc446d802e3bc222ac01717b1114600b8e54888f005c5c74433802e1d1220cc01714090ffe00b8b3a8537005c14d43f7802e0fda1eac01713d90f4600b89b4879f005c4b743cd802e145a1d0c01707410eb600b91e686e7005c784435b802e0d6a1a7c0171d8d0cd600b8d56862f005c1a74311802e34e213cc0171a75030600b80c08057005c015422b802e147a0e7c1c50276073c8d08966839f2c1456d85b915f2144c25786831639072e0308d271436072c2e28372839704ec29c904d016a06e62dc8af880c3016c01d8061037200544d181c5160a17144b3860306ea072c34183b91aba2d8c6b5810922a1072e00a83750d06466471790fc838b180c2bb90d50c6506e6030805b0b8a1bb46938b0512ce08842fc85c909bd018602d803b002a118c0e289a30c0601840e7856103962c1456d89670372088403e852d03a9072e2b089a30aee2574568833500fa0ee46ae828f012a30ba030c0611345071602d803b002a07140e581cf1a4e272c5828adb0276259c8c689a71f9a41348928481033e14447e48af8839f0dd437685c70bc6148438c91830fb616c41ed8a8483972c3c57e868923522c220e2c05b002a00ec0e28683021d071600b803b002a0dd4112868f06b61a44060808118d1016e02d817d8dca3d6a02dc05b02fa00ea0dcc015038a04240dc41c5827614da02dc03b0b7a016c2df81c511d61a2486a88e4838b016c0e2813b12ce044c29b85130b662be20e2c57b241e1be422986bd0456255a02dc0170076005458788ef00b6238a0bec015023f005c02dc68f0bba3a942c48691080619dc06082410c1900ee01d8a8d00b6071421a406b8446219a030d1b50029016e01d8ae915c62a3400a85bf079a016c18888dc80b7256402d8a0d12b2044410e8971070e27440e7405b95d20dd410e907d023e26f201dc03b00c201ac4a5805b2232280202dc05b1192233c4588a0080d7018413c8a9300763eac54885c51516114c4648579119e40fc500406180d6018413c803b03963eac125813f04c205f488c88ae82fb0874089817d062e3f0c7d985b7141d0c5e7dd8a1082fb118c62983351f8605f2130c93512ba3f0c44b41cb80d61154030c06b04f200ec0308b0d12ca2c0c0e5805b11d1072e0898579039615e45cb85130b6e2bda0e5c1cb0a71018601d805b04f200ec00a831700c209844708e2b1145098610e811320fa073c4e0819f04c2360a18bc06b04f200ec00a844300c241f449542799ed600ea0f9c11b022622ba035c279007616fc2e2806b0b7204667d5811915a2282c7e188da8233046418b8fc303e50c5e38a8a0e84f300ec00a85bf06ea018408781f5002e0eec6ae8e7716c507d6315920a83e71c5446f41198e2a2bba035c0150b8a2c3457e8ad300d6284c7e18fab11c501ae2788d852436238a030c375023d00ee01d806b062e01ac03081f30076005408c8b2112ce2c140fa89a304f2436c1b9c0b51f7509e6590822120fa06944e541f592ce06c450d80b51ee216dc57c41b184420dd483e89cb23320b7c1658a031639046601d8531059e01ae587803b0345018601d81f300c204640f9803b00c200540358b2115b604ec4b38b0509e243647a589a3139606948d090da834b0dd41dc8f3480d70b3c1ea40618c06069201dc5bd002e00547528403080217740d885b300762a4c54c8a9b06e22a2c54786dd14521bd454b857b0d261a5c4648a9501820184120806a807706c42d981f303ea2c84587813b00761a4c8a38b1683eb16cc75283e90bba07d41678ad915ee435458a869314522c6a0facb0d12be105c20a81f51eda085c19989c32232183450983b904f106c60f9857503622a4c54d837123e506c62c48ea507d206c44b3897111d507d64af897111c507ce2dc85c50b7e11440f98b2115b604ec5828af9228e1ebc58b84870d262c720f9c5c50b7e114400a81f50b8a16fc22885b903e50c5e54c8373153507d62bb912b066a19a40fa83ad21b507d64d1812b008609bc7ba41f3a17e072c8268af683730ee45b141a5961a2a4c57e895f22662b4a067d1b91395031e5908adb0276031c582403b95f20b4456d4015862e033c00a803b0dca1a3c2db85210bc61a0c8778689034a16c48cd849d215e15cc013858b1bb5069610581b90a5211ca01dc0150b6e033c32a8017019e005401d8317034a07d429086ed0bc61a3c38c8c550d120ffc1b184730b623e3c8cd8027215e15cc2c980690b2100ee067803b002a0c5c0fa83cf034a148437685e30e321a4472281f306aa0c241858e891bdd07ce34481f307a219b458e43d18d120ea44878618875343541d443cf95262bf44af860304421bb42f1871907d210648d890d8862f16e400a41f3939626ec4e389c508a615920d2c683019f033c2db8014819f069481681a50782069400a80cf0b662a6458185b90b46219a067c0150bc6069400a85b3019e2a340e2cae110ce3eac11188dc819f069478580150076) (ReplayFast.packedGroup 6 0x16d457c405b859e02aa009c05f067a016c009416b81560cf400a8967220a16ec2c686fa815702ac587805f1f82001c1df86eb0d36042e0a2819c81570cf44af8b0f0156284c02f88e3022229448a98df10ac60bd424140ab80be0054055838911c502ae00a8d3700c316ec57e405f80c20cf402f80ab1a9e252c0858a01078a3efc464410b80c21c44055c65500bf018402f8fa702fa02ac50c833d12ca2c845868843108e017c0aa80151f82001c7bb86dd06d21a4c58d83872136042c08b85bb1e5216d42d1827315ee105c28a83ef0e4e3a1a055c17d02d606c422783c9002a02ac0038669091a21248dc8f2904e61a4c2da860115f216ec58282211b06106c1f8833b0d5a17ec50185cb066d02ae2dd83210cd62c14190866b0b8202ac56d43219f82286a0b5cb0f036200547e080070b762bf41108d8308360fa435685fb0b9205aa0d8c33d12ce19344af417d80be113c6c0801480bf0184806805f0c720cf40308015089e017c221817d09c606c41908477160a123431b88ea8643146c19088eb14362c1431bc1111b0e0e1c4e890f286430c8431ac8af0afa2842271c44f06ea0cf400a805f02fa018422181b10a36460c271800708ee2c14110907d139600b41448ff10701138e30786350c6e113413785c11e363fc409c80b71f822b6c2bf8b1c888705f412591050886163466e417d961a158c0be444f80c2138c7d3844f0cab2a64549801506e2017c32a8a908cd7146c19046558b8202ac54544e3889e298c19e86551402138c6f8465580c21c4422788c915322a4c00a8a9b0b762a442be90be8c97049c319c51b0701113e030900d067a017c319864b00c20cf4227805f002a193432a8a770e4a16d457b46558a3619a419086f70d7618d42268f1b0b6a04240998a1113fa485c507464da20a3f02325c33d002a29c44af848f034218ee2da8af0889f017c227863996422c0c69b88e8889f017c19e844f0ac618cc23b8fc08b1b259c44b857d12b9158e8bc8b0e889f017c19e817d217e18ca0bec95f089e193457e4061802a0184549858315323ae454d4061802a18e42b180610b1a0cf42c785750c7605f432588e1043a105c1f4907d21de270481e8b0114060b2c8678fbf142118ee00a80610b1a0cf42c7863a80c300542c280610ac618e42ba805f0362349c59041b1a17e23ac58281b10ca33efc50d40618aea01822b1c56300be2bf419e895f161a15d4227864d84424364356841a82fb168c0be8b028c970884596463b8aea25742218b2c80c30cf4030895e8c7300542c1833d0aea017c693863395362c144b386198bf2360a301c34506a603022fcca7907d62a6a2ecc1ad068d175e2f380c08ac7160c00a44ad89c2132a20fc597083d12ae25584ad0952129c61744ad99ea12b461844ab986633e42558cf68ac32d4c82a81c0826f04dc5b1450b86ea1a9223bc66911d215f4581444f8df62c3a21ac2a520450e7e34982e8867b170c00a403b8076286a18bc9e91ccd0986107857284530b1416080df1c71086e2418a7880bf16ec00a403b84ee272a00ac0150076017c1e08560839f07cc4c341c584362bc202fc01500760fec1308f6100be005401d8261039e0714114426180be10d2114c95911ba004c7df8a0c80bf005401d83fb00be1a3c418905503520c5c21480e504b507f60c5839a839f0d7c1fd902103531a3c0d4405f802a00ec0e2805f039e268a02fc0150076073c02f41cb8dda065a02fc1cb038a005401d83fb0b261714376883120aa179c2f18219018207f402f88eb12ce11dc50d405f802a00ec0e2859303961714376883107f641542f185e7043203040fe820100be440c33481f31f6e2c0a02fc1c5002a00ec0e585c50dda164c41883fb20aa178c2f38219018207f4100813f00be07cc63d420195fa42947db41fd87f60dd42b190b71ff606ec6b982291aca009401386d5207a3acc31741cf8dda0efc10041cb8396071400a803b1062178c2e3401387f60ecc009906923ca25041ae82488397005401d83fb089e071400a803b07f6164c41890550bce0fec0e784292042072c060869d000d073e1ae850a83970fec11d85d701820f8c1978b5d19d234241d18c8e838b005417a803a82b70914060406192ce017e85f896480b716cc009c3fb216e158c1ba83b320d2479479a834b002500ee02f8575201a016c57181fd0075017e02d8a8d02b62b8403086e50282017a0bec5f91196360a0adc17d00c1046606c809280c3016c6938aea80b7016c030811914023eac45888c88233233c02dc06100b62a6c4878d2680c30184785811902b6018402d85b70b8a07147d58867044209820e2ca1115de46ec7b8411980b6056c030803b002a07140e586830232178c29090ef089216c428691830d1e1b947d58b5d1fbd072e852895f15fa005434185c71616178c290839f22a216c20e2c5b9023216e457e8a1315e23eac496415b919e018205ac53902b618e2030c05b0076005403081cb21b6071458281cf0b8a259c05a90f31f8a27446c14017802e0cf22ebc0172191174e00b864c833b005c0ce459b802e175a293c0170a4d164600b85d88acb005c325427f802e09fa098c0170261152e00b854a8ac3005c4e741ed802e07b20cbc017032d080600b820084b7005c12d4315802e0c52132c01704c914de00b863a83e3)) (q (ReplayFast.packedGroup 6 0x1a2401182ab0b7a11946b6843d0796050c0f742ab8de2243c8b18936833b040482c829102021a2482c819d04de1af20cec1011dba040482c826f1fea013c3788689004606742608575055616f42328d6d087a050e7fa843920b21bbc1e5885d055a050a155c6f10752444486d414394ae41647fa804f0c3a1bbc2c48517004e148c0a18439079615a42b782ab055e177c68e84d70d7113060808ff5089a483a0cec10120b209bc7fa804f1a4e06742de84651ada10f48f78380893b3ca4506419d8de20672218c10120b23fd40278fcb0d16130c30484651dfa0ab41e5419d94b2436a0cbc197033a12746ca41eb86120c2c2df8dee8203004c26081eb1a4e1bc40b3810d0862268c2de85bf05120d54021830f02021ae2218c6f102ce0a240d283b9150a10c41ca41eb8e5a07ac5768a1d116223b20f5c72d1dfe07ac43686f11346168c2de83690e6a2b342d98a2915bd1cd62bd8fc50b7e225a396c6f10e5a2bb450e8d27126e0da47e285bf12d11cb62608eff22c61bc40b381cb151a280448783691f8a16fc4a544c18e5a130457688ef11d9130639684c11dfe1bc44d1810d07de1cd446e8a8d07e625c42df89588e6b15ec399d16311911cc61d08042854f103c05882a70b391cb626086f1021a09d61dc83751aba2d8c140828f024209d424744c18e5a2bb450e8d2716222c7c26089cc8e5b1cb41f491b2828b051434583f68e5b1cb477f85a3111246e40f5472fa37226f488c892a8e5b1bc477f81671ec20cf4396916314011cb68b18a8d1366130454b43b5876a0fe41fb823f07991cae33389c88e4f42a447447258f7a0b0a390c5370ba51c7e19282c68e3b3a2c34b849a8e2b23ec09e45d38ba61ae2388ceff14bd1bd650c866714291b0e14886c28d97245c5af857d12051b1652b829300551b0e321809d0c42188c23b46bf8d0a406235eceff1a4a28e235dc94f043a088448946b395fe25845728b771429102e105840a8d5b37bc185431f85ce0c7c05889e08d4b1c3c31f86cf0c46164234ec6470c82118428f46778056147c336c4590c7d0dce323845906e519ae31084ce8cab35d447d4651a3a616cc579464d9df23f3231cc355211118de488857711f9180629385b083db07b421545fb8a3615ca2e5c0db13c111de09c847688cf119c2a345a3a39a283228ad0ab09c7141435c448d809e485223bc1270055113e8718b4285a3360c54941d39dfe29520b3c2d103a606c4190800707de12343348167237227220b3c2d103a606c41908167000e0fbc24683690cd20d4423b84e312ca3ef422788e889c719a427184f58b862ba2271c66922563bfa23bc32105a20d440e981b1000e0fbc24683690cd211dc2dd8ae888ef12343348fc512ca37341df88e9022a37d42dc8af687df0ecc5b18375168e0a0414783ef01f6123c1c0817b0c4a049c0908476891f03ec4b6448b8a460e02241c2451b2911de1ba8b4707660fc61478d6b16c60e2607b813c83a70b44586816706420fc44e1847712be3bfc2ba81d30b762bf42b183891426146c7dd81090b82151c569844d09e23d2a0e9c6d903a645b4121c3bf04863cca23bc1671dfe170c2df916c87e30d4477f83f10b76158c227c3bf23660fa421243f183a645b41df8fd087df0dd41d98f3486e308747f443218642059c204916306e103b60ab80ec867718949094321867a059a167cb1d1fc2272a10dc3f5091506c60868013059d043610d833b06420fbc77f810d07e206c422785b509b22bbc2be88df0712283c8dc83bf04ca26fa227c3f515fa45ec31d41b194de15f446185b514da06c48bd43f18b760fba086c21b021a0cec19083ef1dfe257c2dd858d071224d41df8265237224aa1f7c32104360cec0868d2707de0fc41fa8d9c888716cc56f43f194d6018c2bd88c30486446428089fc87df33944a243218dba086c19d810d002629ec58883210b762c1c37c857d11da0e241df8a1d04ca0cde8dc89cc8643004c36e833700262bb41b6896916220fbc2bd88ed06420fa435a8fc514390fbe4b48aed07de0fa46b38a1d21ea114c2de8adc87df25a4190c3211cf90cee0868013002a46cc0098a7b12d22a7419d8d83160d0cee54e833b12d10ea65278958867b458c549433b891e0c860d085b315f504362e185bf04360c8408685bf1dfe1b740098337926e1be2190c5c3002600546ce801314f62c4457683a915390c662dd8b0485eb416c582421b80260b3c10d8ce502cd0b46204816782ce3f0210dc21b1f810b3e5928ce514f1074e8b5915c82cf004c58881d31645005600a816714c500561f584f4802700548f18012853f3d8447542878b6a26fa139c0ab1429072e1df826483630fa47b0405f91c6158c528401380b62c3c00980150b6a170457c8adb0d060b4202dc05f00b502ae8dc89c480bf005400985b50b8243543448af315aa1a0c18c405b802600542da85c115e20a1c569403b889a042478d4013802a017c68380ab00be0054009838900762c8450c836923720e144e483bf04de3b641a882c107d20a7a01dc01500be004c1c480ab067a016c4b38a1b06d20e1401d83bf1db20fa41fd81b114f105ae2758568802702ac0098b21002a1b7437c86f70b7611da009c0ab02d6004c167865111d5004e0b5805b002629e402f801503620fa41d981cb00bd06c673e81a102fb) (ReplayFast.packedGroup 6 0x17e36e86f1000e0a44323837308ba19040808d271e2a017a029c02d00760b5436e86f1000e00e458a8b13138a014c56a80b503461c9c78a824283471bc40038291077235740a2836d20e23e5c54a83e90d6902d657f84f11e9611346a44053807600b401c86f1000e0a44323845d0b7a068a01dc0390076014c05a82910c8235242dd86210da231441cd4053805a00e405a86f10522295c32086d10c420e640f786db0df2268c23b805283df2bfc69b88e4839722d4239403b8b7a00e405a85c1005a1bc40d186db05221904368803a8347068c57f40b5805a00e407886f1002604340fc81cb016a07bc58489c515aa1944121c5bb15c902d6378810d002602d40f7c6650c2a2c446cd92190ce502d65848aff15aa184c69b88e51b022b9422985770169072e01c86f1021a0dd401681f9002616f40e5866523962c420e5caff1a6e23946c081a39f422b9208bc4190c821b4442040f1950a0a241aa8d1f061e0b0c16083b900e1018e03e824280770e64155403980c6170c01c802d05aa00b401c86f500c61bc40b3803b051a43ec34e83690de2059c7de8d2700bf1c9c2ba811e8077018c2e180630b76068c016803905aa1bd41b486dd00c614ac01d86670e562c6c421884715b218543638d27070e03c42ba8109022e3c6c794844d04e100ee58a89c515fe2b5437c84f1070e15d401d8f4a807300e40d18a0b142e00b450a861500c616d47da8a0e8073018c2e1803909aa00e401686f1055a07bc332895f00be072c16841ef86d225840f78fbd039623920fcc02d06362c2a0f7c01316322bfc54a817183f23bfa01cc0630b760da403182730e1e00b401c89631f7a05c452b8d2711ce00ac2ba814d1e5219ac4c7403983460da403182730e1e07bc36d852b005a349c1c38fe30aea04240788511075e3ca42da854704de00e4250844d1fce190434e8623063e179415082711256044408f88a284e309c41e782f321890a864ab8111023e236a139c1ef0cca018c58585c115a63fbc31d41ef80c600b458989c512c20da40f781a315aa349c2ba8387022216d44728af30d4a121c226918c83471704031c02d00c61bd4080802d22320b542df86dd05421be208fc14d0cd5018e031802d023e16fc0d18ae50cca09cc57141a384e600b437886dd070619940d143839e322bfa08fc063005a047c572866509aa2b8a08fc063023e1354156c02d00260d546ec86b913ca13f471e82018d5a0c2208fc063005a1acc3328355023e0802126c24d061e021c14142738b8a0d54146909f13c1047e883828d0761018e0318835023d07be1398b08823f0e0c031802d0de20ab437a8a0d21b647348be8a01023e07ba156c3a907061bcc01685bd055a2b944de895915ce2b3424e866504de2b8c323844d231a121c22142ad855a1cbc88c895e87530e0c2ba802d0de227d44d18aaf07521acc8dc83690c2a45b47f183871f8a03c408b882710563ca413782710c8219ac0a68373159a19c41e7c487090a14621c1c02d0706442450a438380c620d4016910915ca050e88c896080c700b40318d270286285c50a899f13fa16f41668a0b218a121c2d98a0e85ab2584333896482871bcc378810d0b7e0ab44de8a6b12b22b9c0a18b44855b3ca413786470c82113430790df0a5a0e0c363414594ee199c53941438342110a031c02d0de2349c4fa90db00c6268c5578143028a243c30d8101054344ac2bb866715fd05161b48cc682870b348fa86b282032b943338ae8805b05140a181010de241840868375005a0a247f88632828b050c6408144850f18244f041458202050c00986f102ce05142dd85a304de3ca450081efa2c628720a2c6dd0026050c3788167020216ec05185c10d1638542598d3504de0fa438684d68287050c0f786f1028a059c08083cf0c3a1bbc28d92130c7e47641be846108b600aa0f7c2ad02021bc40a2816705aa0a8414389bb133e271c4e089c9090e3ca40f787ae85430404378814502ce0b54150826f1e52285c5088a19141624d48af85b5090e283a150c6f120b2059a0a2c14520b20a440a28689020241641378ff508c21c3c30e8f29142e267c50e8fe10dde146c2b289fc828b0ab4378810d002604040878d270aea0514168863506ea3604377851b1aee2d742b682a10b6a083423e85ea85a3004c5888a9307e60b4231ac0130c6a1b0c0fc89cd237228720fcd03107e607e2361c9c12372284231ac9b30b1b46e450042d192be0b4457e41459a4e1bc4086810f028a158c2c683ef0c6a46e47df88a2828b1bc408681451ec10f3e30e82910d86118422d83cf07aa11dc15282e904d90f4614883d10d85033614880cc8e5b1b0c8688d990d7b116c1bb84768c13036c18545cb80e20b0a2d1c355061e17042e586b889af3ca450e44c181b637ba259c68b01462a7c06d905c8863121c166807d18550ab62dd81008287170c080c1011902040476e81428557268c37c4143828628348d382aa8287050c08082910557416408042438226000a0cecb1b231a483c243912b0b662bda0a1c101028606743788d270966436c4cf8a0114323db41f483f31d4a28720f7c26f03dd0676080819d098215d437884b321b647341df83fc83df11348a0419d89821bcc08086f10966436c8e682431439050e0809059052206742ba810120b210c47fa804f0de2))) (q (q (ReplayFast.packedGroup 6 0xc5c2c4812107fa391c0a785bd20920a9c84b4317876600e407385bb0522012c1c8826f0b0e04f407b83170b7a0f94153c2cb054d0c5e01c83b301ce0a44085418380720ecc148804b0b0e1ad42dd813d01ee42dc0d840e780720ecc073816d872a1b34369839d08561a740b6817982f233ca073c03907660d2c0738421030616241fe8e47029e1b6a0c1c3b3007216ec1ce83950da21b3425c864500720ecc6ae810b8b0e06c2073c34b07660e741ca803909061b34369842702da08cc67980c108fa0b1201cc3b31fba0ecc073803906be039e073810b07660ed4396410b82160ecc23d8183073a0e5c1bc83a08307042c07383b302f30b24025839105020c5c32c82c681cf042c0c183b301ce05e41ce83971ba20de411f84cb08820e820bcc1830e4e042c1f7846b06960d44046872b05220a3c72c84cb097e1ed2085c1830e4e1cd42db83b30a02359c102831b16c60e5c36986cd06f218d40bc810b0e6d0c6e858831a8e6f19ac2f5473587de0ecc39a83951b3209bc0b38b21162e3cec587473586ea18cc395c3b3072a0ddc34d834b05891c9e2e0818387663f740c146f38b263a4c00e8a4d08fe1bcc2b643f18e5615ca0c1c3ef07e20d2c0c1850707660b14148800702ce1acc67d42c5872a0b141bb82a88c670a440d843ef87de3b740d843f187660fc439383b30e5a0e441488281058e0afc0d843f187e2060c1f786330e5a012c1c88291050203ec1c081210e5f164c4d186c28e5b0ecc164472b82e615a21f8c3b307e21c9e5b18633a1a206c21f8c3f107660e4416443f1824e04e41d983950c660ed6140869a83070d7c0c1417986360e5c36986cd02f10c6e0b687a70ad508fe1f8818c83070ecc2158727047e1094102818303520cc42074183885610941da8b63025e060c0b6872b08f20c6a395c4ed0ad51c9e1d9842b1ac6385435c415d805e0572392c16d189e054a129c25311be23b42e688e08e371c6c01384a080c7018c4b341ab8c8241640d547138c42407a031cadb15d623ac03189ca8deb189418b46c388c61b0a18bca4b091600aa0d5c6cf0da21b2431081ab07360c5c12c46f3817a399a0c0d1d103011b6e6ae840e8323064416446c7821e0b8c86746c382ce031e28380c68d672c8456d84f11609032e47488db09e2238204ec09d0272032a28ec6d30a3a11dc1cd42a782ce272c56d8a2512cd094e45188db186a225a0cbc5010466359c1408253032e0a9c1ba820304a519c61ea8670833306642a346ad892a0c6a352c16711d51a864618ce511d90cae19582e4830306041ce44b9809a1c52234c04d08d104a625c81288d3b0e541bb82548b37009c00e813c863f04241c7831e88b3116479344dd86ea166a073c4dd01cd00c6018802f00051a6e16382530849095612a84248d1739a471c8139073914ee1ba8b630a761b4431386290ce311dc1cb466d924e2eac10f899c8cd702fc6ea453b8a761b5232ad02b052e14ae295839c8ca31b9c3e045cb8b960c3a325c26f2009016629086ed00b1057e148815e825b04b41bd813087330e6414886d10c810dee1bd82db06e70f9449e811c8623159418883728c773acc2b9463788f618d62c9885c8c2f116c1ea460999020a3489e83088c0b35d48c146018caa04f22ebc5e90bad073e0f981cf126917be0098aec8833210420c45e584de0c241878d1f1db5168e22e86468a5b14b48c088d11569165e2758f62815b0dd405641ab8c3a19aa0b3c6f102cd0436378810c819303240d5442f8bbe185a072c0e5085d16560098b108acb1884336416180ea17ba019c03302c1086605d821887fb16241fe43a793ea272a14dc6e9074d051614d81448a5b253444c822312f914ae0268e928a332a342bd88c8810b021487344d78b263552259c1390c65127649e918e891f0c3c186834505d912166fb82b1061111ce1478f88854f3a741af82a68217179c085446d86ea192c5b144438c4e482a21ac02d08110fc6147804d07390f3e23b83a107390f3623d819c8763388c35843af8806100406043a987e2357218dc3b907aa0c6a1c1c02d1f810cbe01686fa84db0a94136431fa34a1b5218dc46d004a0192085c6ed02150c161b4920285e70c147a141978dd61a6c0cb40ad877202b45b1426d85b609b2168c2d104550a5619c829485ab3bac75242d185b610d20bdc17b091d0ab610787188557290c2bb8a2e81df165c07740a7810e029a150c355150a347c1448724836b06d430041b38c0a0b0a0a8c37d0a4a05440d9810684e71a3c0d480af04760f32138d05508a90946201905484872104148841880cf019c33281ee84272dac2bd891e83fb16d448541f986fa16520f7cac30c6d07b61af81a385920b1c19786a082030514147828102010676369837910b905161ca839d026a0f52080c01f07aa0e5a05ac213041e15aa02fc2cd1985014e1ba8d5d00a609446b5405386ea357477083de80770ddc0fe4039884a07b435c402d8de200b401c803b000e014c142871321f635241dc86d10c4211343938f1f021211dc080857b0a71014e016803b00721bc40038053019a1c9c1e888ef0201014e01d802d05aa014c333872b007600b401c805f15b201f458d86f1000e0a4405a8a9920e205146ae804307720424393821d03a902d601c802d0de200ec0038d990e5a1b4408088f70339) (ReplayFast.packedGroup 6 0xe404e80dd027a166c07b8f3107c22e0410280650c1906464b3818d12e22a6a04ec17906ea2d8c6ae828f05223cd401f80390aea027409e859b08d203dc2d98f31017a367c2de849b0c0e12ac6938ada831b0c8454d83f3164901964558d550ad601945258eac82f300fc2c381790c660e720bcc1790b0e00fa0bcc0dd03620a44749852b241103762dd803e813b160401fc039007e0e0c04e8f350d9a0dd40bc818d0e0a03720c6c09d051205e41538d03007e164c0c4c6510d3d05e604e8f3505120a9c1bb8fe5027211dc0bc837703221b341e64179831a027601f809d02f20dd41d44179813a00fc0bc803907061c1c06ec9a3080e33c44d280dc82f3039c04ec039007e0e0c125809d02f20dd46ae8b631ad6014c08481bf033e02c434581890e0e015c44f891921e6235a0c4c03906ea014c6ae80b10d160d341408189057e0b1a0bcc22902f20e741cb8199051e1b4c366837910c60f520bcc12704521c1c01f8039049605e486985c1045a22d40a9805682f308a43838633045200fc1ca8179009602bc09381530d9a1b4c2da81a6845b0e0c462836d04f105e609381090072101c1c1824b072a0d9c36687010b8209e40bc80571d4216d455e8a8317062aec1168982845300e401f822905020a3c3388541072e0d9c366870104f200e41488263049609545c442798706003445688c51f2e248a12ac5530aae0952131c04b055e0f2c4f242298a820e7204ec03f007202741ba8b6300a6049c05d827283131bbc29d409d813a0a440c491ff0361062604e82910451027601c803f04960e741ca8ff10da61b341bb83cf013a09e413181890095098e131805684f31c0c0068383115a227c492891911ae08845ee42639cce096405d80af08f609e20bcc8d9134a05e205cc0b9119102761ce85431fe20274114c583036100fe01c824b007e3cd41448fe50da61b341ba82a71a0608a47498655003a039c13180570d410b1652688aa84c7399c12c80bd08fe354c0d84229807e3cd436983771fca04e433886cd0da208a413142a7809601c406fc0df061d098e12c844104a711e423d8262845300fc0c6c5411fc9039e7ee8592816b0054678403f9fba00fc148828f031a164c0738281007208a41ea802b072e1bd407b80b507c206c205ac54b13d202d2114c0270c5604f41cb8b630d9a287c220819c818f0c8406340e7807e0a440c6828f0502268c2c9855901ce0f5437a40e79346164c29180e70ab1063601f818d0452012c15c80e10d7108a601f828f050219c411582290b8216d45b18039004e0dd40e48d9f170218ac0df824b054e26ac02b8252854f009c0e48b81037e18ac2b5854308960a9c105867d07c90a9e1ef923107c1099e592859521aa2c62114c2670c6600fa0c6c039007e0a041478671004e0a440c683750452012c0578272845300e401f828105220a3c0c6837508da19c415f8027058e08a4139c5b5039108a605d80af06c907260dd8f30837f2d746fd83e0831b19c4013824b03920e5c2e08095031a16d40df8b89009602c405780b3045106fe0068407049606fc60a8896831b19c41cb802704563a8412a818d0aae151a12acec503610726338862b04560e4436a86e9036103e635d88d2807f0e741ca80f90da61b3412a803f0e0218d434086f2807f09541ce8e93007e00e46ae839501f2092c13980af02a61a842038015039109e61b291b684e709e415380bf04e50a9e0608325059109e605d827386ca0b2212ac395073a095435e809884ab357413381b0845317ac36685fb08f61a9a0c8c191045109162f185270f32126433c83d5230508fe79d8b9a84772d44512899c846f125433f422f845e2e9a0a2c145169908be5b08b3d17360ef45cf41e39e7624720cbc17913f1064e4908b710af22e7a0c1c471124906065a78bb31776089c5bc4179933a19b48078b5082db26645bc8b93124a143c5d3414596ea2ee41de8bb0809739a471c803f073900e61d9804b0072051411b8fa912510516080801d007206046ca8e388097012c01c8d990522434413c86cd0da20ddc2af8145030e05bc2b7823f0c85051601f871508b61912025cfdd00962d8c0d8404b8072012c15c84228257059c58b8d9b1649042e758856e809700e41ce8395007e1b34368804b1d6a099c38a404b9aba06c201cc0390b7e012c5e0804b1de600e41d9804b028a00a413c85c3021608dc073812b05220952095c0390766012c2e182370b2608bc392823b0696366406086cd115613a40ce410b876610ac01c83b30096051400e802704f20c44085812b1252064c1798544821700e41d985c301ce0d2c14882c481cf009c3778636809700e41d980e7009609cc212842b0476042c33580108217078c5b140e786be012e073804b00720ecc1cb8135024a2cfc080848b1fba268c2c9855880970dd436683b30095039e2e1803880971c040d84039876600e40738fd108560914025816d05020a3c0bc839701f6042a0bcc3b30072039c0b6842b048a012c7e886d30217065c2ce40e786be012e073828901ce00e41d9810b1fa210ac119872500960e5c36986cd06f20ddc67983b3074211ec34d404b8072042c073804b07663f4421582330e4a0a0407d869b0dde05e2085c183076600e4073829116c6042a0c1c0e7030610841a5803907660a441c8826f0b0e)) (q (ReplayFast.packedGroup 6 0x48441a4203818e0dd401183b904c60a241aa830f008601c402282c30cba080c32b82d10e29098e01c8375018e1a3424e812100460ee477082e71a62484c01d413781760b9c49e41218d02031e01183bb00720a541c180c71592458c5e240c78072008c1dd8295070604dc0908291054a031c1318039026e008c1dd82950706292415282ce818f0e0c52482cf018d04de14a838300460eec09b8b2482f30b2c8fa41378072008c1dd8295055e04dc13a906d02f10a9e58e8adb090e2be213ac1210522010c09283d1014a0dd41539140826f0abc01183b907760a541c18137124e267410e8bc3054a2ef430a907d13f22ac413a4137855e0484148804306ea00e414a802307720eec15282c1009a0c1c22d8ff10a7a04dc8ec86d722c10c4616d8274860f0e241f083e9059f366c0bc426d924227cc13689908583352409042af80720a541c1802307762b1c1528ac50c2a2b2c37083751e921c32153c48b0be90a9676e8120852b19840904279a17229f213ac28906ea00e424e8345061109b610e907c84c72a2485c8aca84ab27bc5948ac084a72d748e0423b857a0c1a11cc62904d908b62968bb71fd22b02114cee1093907c622b8416839308744984187830e007a0cec19d16f9061e3128186838b2dbc0dac539033b25dc5548371120904ae2dd8462824304ac2df812083232b041f98bb680af02fc02b91c6830f0a9412b412b8072008c1dd83b9030e04aa0c4c98b12e22b020c3c02300720eec190412b83221a92090c03900460eec090812a80cb019444f412f84422462090c023077606c409783750242142c19d810e8243008c1dd80390772048209bc4770e6104be01183bb00720ee44d185930d861714090c6a502ce259c54d8b25013a3fa2080c58f0e0d039e2cd8468818f0e0c4fc838317862a248388aca807f118430b4023807e16fc0114057817e45da029c5232271012e554916316f9008e01f8023026e014c011803f06ea3cd40878039026e35741488b631e6e06fc2c989a3018e1a1411d80e70eee0044025805711d63bfc47640e7804635741408375057e00fc79b81371346164c5b181bf0471031e2e280c680a71c1c380805301cd038e8038bb880a71b3479b4023807e040401f805301c613ac01484451ebe048409780230e0e1c0436686e7072e279435483ed0e3d008e01181b0825f287c144835505810486029803f0242062422280e304a50486029812108f61a7a090c053087206c4148809881c711040804053807e171402940cd8a723fe429940539fba014a05ac0b101661a9a029c03f016a033479b8053065a1b44369844b020102d601c803f01c6170c4d180b481c7414401f4053807e014c79b86cd01c61c0c029858b01c700fc02980cd0361014e3ed803f0202014c1ca8291036210ec11640538d9a014c0ce40b5880e02d2029c03f0b86039a01fc0e30b7a00e401f8121015a014c1ba8eb10cb600a47af812f0dae057c6bf8fa7030d05be58c8b250cca1652097c3751729014e090803f015a009c1ba803900a616242d9812f0391014e01c803f024202b4071802706ea014c0da812f970245ba029c053024200fc056803908e6038c09786c9146a11343748b63005203ec0138375070215d42a8816f036b16dc0e4416f8072048401f80ad0052014c5b1810902be35fc23981b502de14e4572900b15c505be29c816e831b1c2c8b1890082df2d841148b570b9a2df2029c0e3024200fc0568027034a0dd423980390d5a124c02980bb039104be5b1802901f60dd41f880d39702034c79840e3825e00fc09081a508e602b4013815f06ea00e40b784411d6209d46bf87070dae2d8c0848d5d04de0dd437785b3039202ec02981f105960954133819f038a038c0c641c58dee199419e419f95aa27145128960831b04f4386819f228a35a20b7c03f0242057c6bf8463015a2d8c1ba803904ea06340b7802720ae15ac51a8b8121023cc20c6c121007e02b40148375034a06340978263057e09d40e284fd058e3a64622853684c700e411d41c5824200fc056802706ea00e413181c484eb00fc2c4812e84c72e0449d418d807e04840af812f1aba09bc0d280391e7a06320e2d0491e61063619089cb12ce2b6c54d8295164104be7ee8039007e04840af8d7f015a00a41ba8275057e04bc75886d70aaa061e2b382670e1a0fa411c83f3121d04be090803f015a00a41ba8275057e057c6bf846300722d8c0d2812f030e05bc1338255031a458c487418d96c604240e282390662014a097c121007e02b40148375031a09d415f815f1afe00e40d282c7069a04bc02941c58c5614d429c8f710a22112c24c81c4825f18ac231812f146909565728aeb21aa2b8a11dc6810d1a014a0c6c03f1f360632116c6e909110636090803f045a057c01c812b831a04aa116c03f04ea0482114caa920622df20d3cb6116f213c4597419f827a0fcc55440c788c6031a090c1211e6a1b4487d803f02423cd43668c47036106668ee8308824304848ff81210b1600fa0bcc383177a458c56241218c660482097c4990b8d04861ca83770da21b34369803f073a04bc0908199036205e459282cf14f106661c181b102f302641ff8694827b08ec4fc40dd8b62139c7c7409d843e087455d40659232088446b403f807e161c0bc837516c606fc6ae828f007e) (ReplayFast.packedGroup 6 0x15e097805700f60ccc1874091807a0a240258ee50025015e0ce81c9013a106a01ec04b0dda0ee41dd803d06ea02442f185210b66015c6bb8b5d014e156a02bc03d06ea02441dc804b0b660eec2f186ed012606fc02b85930ab5024e1ba804b0a42460c31681f5008604641478b5d0489024601e837500960ee40488093106a03a60bd8d0501cb062c08e409380961a0c01c805b07760ee4025803d06ea02441c9805701ca07d47728093044a04d4092801f016e1b1c171825708020f9415882b503ba075c34b8189018203a427781270306455c4534127845e3bdc0fc40938072016c1dd83b9009602441c98057012503962df868301273b940038180812300f41ba804b00860a041488093026e35ac072809101cd024e049803d00860a3c148828106ea012c37683b9077600e434181f50a2e1cbc36786ed1d4a177433d83a50459024e01e804305220a041ba804b0b76039c341809281cf04dc0878d6b01ca06ea049c04b0b7600e401e83750a36460c02182b705760a3c1dc85c3016e024c125815101ce141c07440e78432026e34b80c0807b094c2dc8191013608ec1dc83bb00b600e401e80639582235c5528aa915663e7c55d403d8096039c341803d0772026c0c8810904760eec02d89a30456018c8e240e784a60eec02d803d024a04d40c8809b047600e402586ed077206240c68127045e039c11180b70369049e0c18193114e3db4093822304262cf41de8b6081cf08bc18f887a807b094c2dc809b032208ec02586ed07720eec0738683027a00f41c680e50742148c085c593021503962928604807b0ee402580e70d06026c09e82530776016c0c880390dda0e6c369837706f2274c2b080e5007a0b0c199834d06c2175c138856d07d215d420a8ac1154a2aa44cb8ab281cb07a40e280e504b5039e1dd805b0322026c11d8039077206240c681e304de039c0da822313d6169c54141e383c6088c5cf823f174d039e1dd823b0322012c1dc80e70735063620b818d0ba906260c48ac883c724940f1892081cf1bb436986d106f2039c34a409b84a60a4404d838f083106462e1825282db06440b642538096004c1dc82910c8e094c65682910137026c32042538522190436886cf0c8e012c37683b91a8647dc2a182588487154c0b4423b8096004c0258ea5007238d410785dd0dda0a4432086cf045b165c2b941e786aa079a115cb7513ba41c453e4229950a1a0c3488436830b383c11d89d305860d148138185080907e649288f9124224141de891c8233010c0fc83a08127386408c87290126025416180b11c6d069e8a386af1b56069c2538b271679089e109822683cf079c18740e3828a184c07180630afe2cba113d1c516d1084e5b485791735038e8a380e28407399c05d8185817a1a8a09ec6ed030a04f41bc8604827b3a8409e41c99232227c0938d82838b05a41028718836b231445688d720e2248a0cfc2d51d4a02f471a412f833a0754069812e833b42e44a3412192a6299c55981211b21065e4a988d715662aa42878aba8323064407841818302065c5608ac5154a089c554419784da09545948ff313aa114c4ee40f19eda03c420b4191831a034c093418983122b020c6c41720fa0fac4d74189958a2a941de8aa8830b14942ae813d9bb61c6209cc1bd0416083438c412787d62312078c1c91159039e2b8863480b7016c14880cd9dca0e0a063c45b08ed017e308865280b3178c3768059055a05a202bc51b071e049c02b405b80b6012a02bc139016e460a025c04b00ae031c76e80f0809700e401183bb0096015c1488ee50706292432086d10c1e295c323840705d6090c02f85bd1fce03348b189f9133a28ac5a8807d185103361c189b7158e3e64533405f80460eec01c805714ae012c1488ee505d60e0c52484070772033402f841701a7088c10e898280bf092c4db8ac714ce048402f40cd8706231449388d71232443444f40a78b6a164a046c09d0242088c4c1405780460eec0d8804b8096031c05380f080970dd402b824300ae170c02b85bf00460ee41dd89a30095018e7b8853908a62cd2025cd2700460eec02b85c50072029c0258063078614e4084804304de0332031cbaf176e06446cd4057814e008c1dc803900ae1984031405786ea052405f80bd00ae08a401282730075018e053802307720eec03185bb011a349c2b186dd04ce1bdc33288e519122bfa046c0c700c616ec01c83750d0e127433d82e30596008c1dc83bb011a034c137828f04561b5436b85b5031a04f2069c3750086147408486d5032e1b5c2da818c811b1704031c023077600e41ba80c70d0e127416580a7077202342de80d3008609bc70c80630dba349c28c80e721aa067a073d1610425034e04685b30b7a008c1dd80a700720ee41ba82530212166c069901f148e039c01183b900720dd412980d3014e166c80f8a471a4d039e073819d07860712073c1891239023601c837500460ee412983bb0496268c2c9808d00860aec5308185124e458c46b408d80460eec1dc89a300720dd40638687093a19f40538d1f02120e4c073808d030a012c1168197078606d20c2c9a31a4d02360c282c30546023426541858e5206142654189832206220bdc37304d604765b381370239048646b809d12a5029e1ba80c70406048414480a7062205ec02141218406)))) (q (q (q (ReplayFast.packedGroup 6 0xb4037863102ce0d6405184fb0a061a1c08683f705be1142037c06f0c62004a037c067022e17047e0802d0cca19a43788631023e01bc08e868102dd047e3788eff21b646e41d3411d8b4a2ea208bc63102ce019c27f8fca82270fec0734067803e019a085c0270375019e03391a70041019e0338665005a45fc3408a1480df264c340899a80cf192c010c01f00de03340338a2300420334033806f154625ac0858b3701562ddc59590310b9a16d4599410b803e044a03ec481059619fa037c01f070601bc089811d0216033403e811701ca019c0668021024210fc6c1811f173901f60858067019a045c090807d13ce46bc4f8407d80fa458c5ce836904423ef448f858503aa0424092907d1769049678d844d125e12d2090c97d02e2263208fc0e500ce033454085b509b22dfa08ec1130216019c01080cd08de3fa452a81178d06059a089c5bb00df0e0c06680670216257c037911915c501be0b3868300de2952085c0cd00ce00845494045808a123a033c067022d02ae0098adc80cf019c7e0406f87e63672033c3830d0219941c180cd021a18e403386650155019e00f8a14804300840668012804303340378595019a059c77f86d9021603340378021003e019c089811d0afa1c2c2e681fc823b24447df897c822722dc2be8a4280df042c6938fc10cca00b4066816700ce1a04472857d15fd008608b810b0042019e1df835f00de2782010c10b019a019c01081130cd207bc69341138d96349a010c1130216019c00f80cd0042047433482ab03a50476365871080cf042c0668067023a044e00f84090225047608580cd0042019e016868100ce349a010c01f0812008208cc27700fa308a085c10b022f03340b3411389a6454a010c8bf004228e2037c06f06ba0b22085c0cd1f82029e1af86b909fa141437880a707ee06c2053c35f005a1ae427e8687014e10a2069c63101a504061e2810081fb0a5c08b40fb8c5608da07bc0af03d503c620886ba81d3187408f40e785be40f486140e585be47a400c801d0b6a039436891911e25039602085d10935038e16f824707c6139c2ec40d388a617ba068d1ef2029016e2f38602808b011402d40c78a3616142c840ad8c3e1afc33f40a78466056a052c5e31061027651d802a81370b7c06840918a4a0242049d1e90092030a048c6ed11e2460a044c6ef0a2d018e11882410141016e0cc80fd01620bb202ccaed0af623b202bcee50059012e16e80d0808f161478d40439a523fec2b6403d8d32026a01dc04705e5008e74f802c803f012c467804b00760dd4011844300ae00f402c82890472007c0214059804600ec1ba804b0886015c01e80590086061c41a405980760dd401183a10d2647e202bc02300760dd402584430bc6015c1f290d70f31015e025805900760dd429091830bc6008c3758b5d036e016c03184b309ad00f6011804b007a015c01d83750046016434980e8807b00ec01e804a80c71bac2ee863a807b00f4021405b8076010c14782810046137431381188077008c32881b1052200ea02bcc81002500ee82c80238096233c02b8023009600ec128868f009b1a44390403b8046171402586ed00c6015c1ba802300760a240d28085008606fc02d80910c020224026830f061a0d14813840301823b04256409180b61bb428d85b523060dec1b9862f05b23ac42eb85fa80b716dc16f83728077012c02b8375004600ec1dc80ad072e07d490585b702f500ee02d80630072012c02b8023014a00ec2de85b70126065a01dc375004616f401d82810b6e039a01dc375008600ec2cd809101c9024e02b8375009607d404e83a10a4a1bb402d802300ae16f401c83751312024a04ec05b0046015c2de8039008602742db90b701ee41540dd409d87d2024e07881f080c7015c011829102be17042de85930355015e01185c500ae012a02cc3990025015e011805700260a4477384590da20f5422f864480af008c2db803900b2008c2de82890772016c052805700c607240ce811304f1015e02b812080b300f402c40918a4218bc8c14059804616dc01c80230b7a02941dc805b032e00e402d80230772029404e85bd00b2164c04981c901a6268c1258091197e0bc466240938d060ba2048c093012101664538058813b02941dc802300b600e405385b70139029e2de8022814b1704011409d934605b4048c95311ae2aa45cc8ab280c7254c46b81131551016649889dd115a2e644f1403d8522004a011c03d0046004c376803d05223c5c6a48641009a295c36880c71d5d00f61dd83b900961bb401e828900b20dd402181bf04a6029428585bf00c6007c07d810a80c70b6c1f281dd0619016603185b900c6024401e804b07720eec01c85b500b20a840cf859280c70eec1dc803d013a012c2df80630b8608a414481170e5d018e01c83b9013a0eec02d804b007a02442df8289022e0e6c777813503ce018c0848203014e049409380e3023a460c16580fb090a408a093c8f912420ef44824125969e2de40c189971725038e053814501c615d40c98d550cc617240d3411d814e280c0a240e3845e038c111844e814f089c48e409d80b60eec048803d0512012c1dc8039054202741cd8109033e029c19980930241029e01e828901221ef40d9409d812200f4150828900961bb401c83770309024e0e480d30835) (ReplayFast.packedGroup 6 0x165419e8039142617042e1895f1f7e3ca4471826f0202008458741458982036c0d78530821b1a1c08640a7a2c61652030c151014e01842da80a680c3051403040a7814e2a4c01c8a1315c6059c5878eb51162238a0a8c151014e2a4c01c8a1312be059c5878fbf0e1105460a88afd014e2a4c0b38b0f02ba0fa41e08f0e82bb36242ca4151814e2a4c0b38b0f012617140a885f702ba170c571415d8af21c22053c0a715fa165400f815d12be40c42dc814482bb284c2ca81c320623eec0a285b52149029e0b38f6b161d028e26a828d0b860572020c61f008222a4294818523d900de640828500da028c27080b1116a38540c48d351c9e029c2074031806e00c20cac35105a60a34721407d944a01f48c64059869201620bac6ed16b204ce8f781f4824711fc6a18174820f16d42e1851b004e03a4091814d020e1b341628e94820f009c08386d50dfe06f42b580bd1ac100fe1bf8133007e151a0c4c359050e028a0aec4d506aa093209fc01f115d02b679488ae814316e426a40639a7a39a4323402f8b663dac2de802f01420a9c017801f00c616fc05085bb14362c742489112814300bc1c140638b1202b409f8063003a028209fc8f50c8102b62de85bb050609bc017801f1f4e0e0c0c740a18c3a407c878406380c617fc35c40638bb6177c29b404f8c421912017c5bd0c3e007c05685bf00c60ccc050868100821a1435b823d1dca18fc137804f0a6e41ec2dd85df085e00bc09f8f451a8610b4042800318b6318c0ae8c60814316cc55540638d0a018c2d98aa680c71a0405685bf003e3dac30f867f05c2138c05085bb0d723b9431f843d009e125c0df8343031208cc03183c6831306240ca41bf8bbe1cfc69e814f1a8d06561a183c70b1206520c4c3f9085102b630f863f0c3e19042d9861f015a43ec0c4417384ba35c207cc17301f106de01186fa831725fc0c541b3a01243e2047ce850b7e023a0d5c67d05d104ae261812b0a11062e2b88568817302e444b41779f76286a07cc0f5035503c60bd824e810b073c46e895902222832036c28d0c8e062c22f90fb0da2168c77282850b8a320417786310b7a021426184c9061a123c0d98e39003e0afc0db813f049605dc03680f101f106de16591f5027e092c45d832300db312c62b8c4d00da2f320d9c28d0c8e132418682cb1dca43ec36485a30b8a320400f80cd1ffa2c5c8fa8a1722522dd20c5c35109920c3a0bac6210c7d03ee16583e90d8102d66eb826f082a42b474140a787f60d6405184e107ee294c06d859880b30b6418540379dc60b7c123903d01f61b341f18f4f09ce13e46a5831480630b7c123903d171a139c05a8d4b040100be01781750c1a16f42df80370042062c0d985b30bda37f428a86b900b2029c0db80c109d6461401841b78b7e16ec49d813f056e3192053c4e70fb6126c31f8029003a1eaa02cc5151bfa16cc2de860d00b215c427381b7093d01660df86b9005e16fc2de8037004213ac05380591fea1c4c31f40598a2a37f42de86f10b6616ec00980c1127610d402c40a79d3e1a0480f801d06aa029a0dfc5151bfa18340db8383006d00be0ba860d0b7a16fc01b8021031606cc2d985bb0d5617b424b804f0a7e119400184391bfa145401881b7005a31b46398c7717a600bc26884a90e4615ec56641b78d0a39045234031800631e463a8bd118e22974018919482eb16ec2df80370c1a06fc3378382806f00dc0db8174837f06fc49a8a0d142e018c0f941bf837e2564573811100c623720dfc11b039e018c4b141b78d7206d615b870683670ae435c41759436469c01b4119a26e287201bc0370c8e190482c8d4321e100de7b585bf0b7a183435c835502ea16ec231864714362c3c56d8967139604ec08c402f805e00dc5e941af817a420a0d5c5431745069e00f8a1a834b1bc42e190da8137179479d40938136024c5908167005a3b9400f91a71431026e04d8b230026024c00f8a19164206868d380cc8137024c2048b208133348c37b4093834213ca01ac61f11520b7c04c809b006a024a0d0c01f14323efc45884f512c9067e2a78312833b15e40a041998222087c6c8419787f60d7c35c8a570d221a0c173845083270f0413241918dc20eaa093c3c5024d063616f910a81672e440c684a1093602cc05e80a0831b16a40c68b910d9e187c62f80dc831b16d4796418b81ae37ba078c155129e03c410f8ab683071b942a9818321dd0166592805902e1062612e82e50d0e37a2071c3fb01c6039a0c3cf130da201020c2c5b70c3e0b7c88a80fb095e0eb41988f13127a043469488b28307083c121418187b23d520bdc205040e43ba0b8caed244205be009859501a62b720b6d015093502c60588e9a82bf087c10e8a9082b7097c097415189e22b4a06aca5701aa19da0a2c5950b9a2bc205bc62b035e02dc13f8087018504f60d08a40826f273413b8a1c826b18ac267412f9f2a0662093c58f1aa5049616689fa824319fc2738010817702ec05e86a8823f1714033404b8c5a012a053c29d04ba39d2037c11f1f8218c4053806e823f019c037861b0b86276c69340e381c6166208ec5c300cd045e2df806780ce01be318816680cf18c400983830d0201bc7e081170cca019c58c83f30b6e2bcc8bd8deb15fe0ccc6ec41178cca2a52086c2df093901be00f80671f82)) (q (ReplayFast.packedGroup 6 0xcc47548c911f7603b463e411380ea01dc0898f13030e0b7c3688f2f19460f8c0908335192217cc653411380f23b7c4298fff10ad041e03a80791102224c782887481eb19d443f40e9910a039e40d807500ee037e7918a6e81af3b7c42c40c780ea01dc063881910f23c8c40340c780ea01e403b8f050b423c04406409d841215c4374906b0ae605b405e85ae80ff0a6c250402b8056224403f40998b7621a203fc02b00ea01e42d985bb013a21da033c5b9219a21da015c07900ea01fc04c806710ee00ac04ececb10d100ae03f809900ce01d403985c30fbe074404c807f00ce21dc04e87d1018e22542e1807500f201dc2d0859f0a2217242f885850dda00ac41887190272381465240c780fe02640338f0710ed027603f809900ce21dc7818869003e026403f80671002170c7df87de80cf007c4178f0300ce01e403a859f1e0a172479c85830dd221ac8f08ee8813301fc441886f1e72160c046cf0315c101fe820804a80cf3ce42c187f880cb37b43fc404b809616e43ef404b8096016e00f8800809721cc2da8868808737b4405403f823a00fc1c1863121aa059c3408afe807f00fc2bb864d007e047c3188f0d015500fe1c1863102ce43543408ae4805343040fd401d9daa1f5200dca9b20622c92003c5c3003a1a4c00e8043008a1bb428d85b5000e019c01f804b0261001e00e801b00561a0c8f585bb005a1824003401b80860074015868323d616ec376801f0a36019403f85b50096006c02d8d0500520dfa02dc61f000f001c02d40299a0a350c07f802920d5006e28d86ed003a0194021807f0b6a012c00d80450b0a00fc07a808c8097097c025408d808a007c1bf812f026a460a01fc5850036007402180450dda146c2e0846702b600fa03fc6930039019600e86930b7600748f58043008a00ac34180651a0a006c376801f0a3616d4033802d04963e142e0815b03120dfc17f80ff01be0612033c5bb003a47ac021804500561a0c0328d0500361bb400f851b0b0a1704023815b01ea0dfa032c61f0c4a18b400380c700b700b41258ccd00ca019c296401b803a146c021801f003600641bf91830c3e004a015c01d027e0d5c015807f21d100ae00e8043008a16d42e0802b0e3a004a022c01f026500ae022801d0b8216d40a6804300561a4c2dd801f0a3642c413e80ff02e9011600e869720aa1a641a38429069e0652021c01d0086170c08940438b82170c00e85b5008601140a58012808b007428680e68087007402185850b6a011416f86ed030e0f8c2b88e5f0bf5011616f8ffb1e260f8c1be840302a5010e2da801d0dda1a5c07384031cbe010c0c58186807f041c01f401da3d60e0c2e1808d008a16d400e83530b0a1bb428d805b029e08642eb816b0181016e2c286ed0a3615b4014c5e900b5007600e90f7002500760468585008a00a400e86ed0026026401380e90a2d0266014801d0056147c22d910e803b007402480c680531614376851b003600a48ec84670b6a04b2022c08d0dda146c022801b0b82056a022c19903221bb428d85c10132011c06b8044813316142e080990dda007c7288049068204c404e41998dda146c17e4191861a035e1468012807f161428d802b007e147c905408d832216ec1a8808d0fa62dcc12480d7032b450c009410b895e042c1f1408d8b76007c2da808c827b04f44ff41918a3616d42dd86ed0b820194125802d0e360a9c664414d805218b416e8188825f05340154045808a006c097418989b619fa06fc07101be38e20c2cb890019023657c800d143629e4582819912cd01960468064827f1a5c37684f90d32175a07ac0f5099e23ea066c6630125032e0bd860a8173007c500409b889216e44ca40998b823ada016c01f078d003600f802d11ce00340108ee504de02b2006c185001a232404c806f11d5026600688c90132064c049400d803e22bc79484110c62004c4768099012600b4473826f003e22bc13b88a30c7200348d94099827e0264475809b004219a4009840911d9026e8d38099019a23aa04cc099078242ec47280b9114606541a8809b004102e604c90bb11ca00e4457802d11ce229402880208133232404c88ed017241b447240b99192007c457809911da02e401091b9114637ac199802d11ce032c8d3908881971924464801f115e026447683f31bd60da401688c31e5224243d88190817300b402888e68133007c457802d11ce0144009402d805a19bc0c48099119206bc47680cb012600bc34480a311c2239445186151f32230c41a80b910cd032e00f88af234e06240df80cb1146320414289d2837f06fc45180cb803e22bc0168189035e23b480685750196171432385a3112e113487a88dc819700b404c88c91ed61aac0659156837f06fc04c88c90d5600b40d788ed0dca06243378c810b960d148099026837f00b40d788ed205a0264464833306720b0c4518071227506be04c8732831300b4009802111da06240d783c12176064c47280930dbe198c1d841af80261ccc47641898042061600f88af2372228a04cd041005b04fc33788eb005a061404c826f019906163378013086a23b209ac62502690606105818082a33ca4137815082bb2a6c19c89ca82a3015c37b40a794ae383c8cf4061a24e3b92010c06100422b8c0538a930072284c1b483871162429430d88e28043) (ReplayFast.packedGroup 6 0x2005c0930d0200261c18000800700244098001001601bc37b801f02a2000c3fe400b8dba0002001c00100ae09bc14680030fc10026000881300de0082002c02f006d000e039807705f50006002800b000600240008ed50f950006001801f0002004400e8a108023002410e807500e604440e640039ed6000a005cfab0005002600087d8800b00ac4094003809600043ef802b103e21dc76a8003110500062df8000800701d403c8ecb01310006000805b0002220c00187eb000201d403c8077000a019c44740058002432c4058369115216e444588771e0e2254349883f0dc63f6428985c310d1000e000807500ee010c177810f00023ca48dc826f1dca222a000c02b1ed600142dc800300121b94000886f0b86216c0ce83c50f91000600080050b8a170c03c807300ee3c0c3f3885105f23bb4258833312ea2192004c0030b720014004800b1e06170c570400b800a16e4001800900ea01e42e18f0701ad00264378879078a44b43e440038e0e160c00483e9000500262dc800b0b160022005c5b90016361c002400b811a21ba004c07500f21f2476587c680070004001810f00e601dc004800b03c219f4613400b8002000c087867d07c500262c5807500f232ac5ae800903ba07640388184801301e40398c30800b00142dc8818800b170c781881680070014001807500f201cc2038009002220341f98cb103c230da004c07510063794410400580ea002c0028de51005001600285c92062002a002c07700120014001802500ca101c676402580ee00240028003004a200c20383f319d9009603b80050012000c20383f519d90046008807500ee0f4a008c011001500160058011000a00940ee800903b2000c03b8407198631740228b5d190e055c006404580ee162c67585f101d10096004800b000601cc03b8011080e30a2008c3f307ea200a005c003101a01d403b806507a5002600081aa800b00040d5807500ee329c27383b7000601d403b81e5192203a42f98ca30976036c2844003800201d403b801f0dca000c2738005001243bc0d58ca71d1203440088c911f1e0edc03a80770d063cbc0cd8ca3193a17cc40d87e906722202004c717000a000400181ab076e139c372801f00ba41540058009229d002e01e80450106126a004d1ef1ab5001600184e70dca00142d6820d1eaa17140b64005a1de321410584048007000400181e100f201d403b8ca1000200146b7826b04d200941938c9b0006070c04b80090e2e0e7c65d81e5192e32ac0058cb906520f5c1e28dda801720fc03a8079135632d43278cbc800b0004001801f00ea01e403b8005194232c4174832b0d0609740f2819b1932325c65484130fc61fbc13b8ba11039001600081e100071b9403c807300ee30ac0b082e9000643bc2d58d310d29000e039807900ee30ac7a68160800301e40398077000216e4002800b00fe30ac0b0800321de32145a98181004a041413e82ec8007171404385b9000a000403f81610412002c03c8073187e102c61b86e9000615cc29281c1174a22d46108c3b0be603a2001c07900e605841048c0f187e01dc615808b1c7a19ec0ef81db08fe000c610802700a6055c0e088ab116a162c61d85f30f95022e03c80730cbe0e8c61240878b720014000807f00e601e403b8c2b017e058405e81c1004a0bb40828f550cf644e203fc00b000a16e4000807f0b8a02741db407f800a16e45c3406590420fac406400b8b72000403a80730dd2002c05780bd041a081c10881610b8a07a46088c0b0ae2305c26283ed02522f240648c1a801716e400280010b8a002c272899513b201142f5400b8dd201e40398077185605840e08f550b56009436a867b1c1d00162e28fab0b72000400591bd0b320b7c1db84e70009002e00080730016000c2dc807500f201dc615816107b60b7c0438065046a30842e1808b187e01fc3e48d8b0f8d022e03a807900e601dc2708c3b0be621bc866887e80cb0004039807902c201dc61583db186e06b416f85b90bd6019461f85c306b6461c0ed8c2d1842104c40c85cd1035021e0b0807900e601dc87781db184201fc3e487c31a5e1f3203fc07900e6055c0b28c0f0aa630f2005c0010016077c0b0406580e601e403b90dd1855002e2dc8001001602f4272807f05be174405b83b68017127c2cc82df076e00160d68602800316e4000801f0b8601d403b80051e06201c6f687fa800b01d403b80651009000600281e10102022c17780970016000404f807500f201dc04d85b9237a32841818301010e326482c8ca90c6220fc13d87630efa0cfc8fa88571dbe21fa043c1e1000a16e4040809b00ea01e403b808710e2433444340878102026c2e1808681370b7c1f184030079021e03a807900ee3b34430400583c2022c03a8079000a170c2dc80c7230e021c04d88551e0a214a04dc0e701bd021e2e18087011601d403c8077115203f404d8ca106060a0a073c07500f2039c4378ecb15c1039e03c80731e0e3c9442d40df80ea21f44388fa510bd035e765886a818f16e406b80c71109035e2dc80c701cd0016045807500ee16e408380d7000a031c06f881a81af035c442400583c216e40838081011601e403b811301ea022c42a80810386025c000807500ee3c4c0c3814d11520b7c368837d06ea001443e83e3193e17440908a1108a6))) (q (q (ReplayFast.packedGroup 6 0xd540018013164a00643708021004e2be42dd8aeb0a26426c58e82df021a16f42df837d01ee1a1c0c64005800600844e5801f06dd000e00c8005000600640138af9005e2c140cb921d1649000e00c8005004e2be4003801f0d121a0c0018a1b162e2c741828aea800f00bc582802715f22c942e6801a800b00141428007006a010474f401994f200644e581b100561a0c0034019803e286c53c82ef004e06c401586890d06000c58b8b1d00322baa015c02f160a009c0158af8805b419c010402b84362c92013c1a7004b16e40128966802f29e401c8a1b12ce0dac7e28016804b446400bc5b515d5002601580208003007c01780a30012000c85e8001201a3eac2ba868f0bc600ec0078017007a009450884f7155900960168a00802f0024347802f1f5642f40518003007600cc546400f9f560032004c025001e005c00085e10b6e0022012c001002e152405d4017800239340cf8fd6801f00040178ddc801300041598549005e27942844001804a028c017801f14ae0d7c1b0834d004e15d42c585830dd2010c7ee82b720f6416477286470d9e1b443108d71089a407c2b980f916ba0374025908b07ce0134000800903d2171c25e84a50986005a004c001005e00941af8361069a009c2c586e90b063f7483d86cf056e4164310901f0ae6012c845804d0da2028c52b8ee51ae22d741f380dd003e191c07c844d008615d43c78009001e129400bc017001a005466b8be702c631aa00bc015001a005c02785f3008a2f92027ccd1083e324a022c16316610006017802506be0d841a680270b161ba47ee907b0d9e0adc82c8621203e15cc025908b009a1b440518a571dca35c45ae83e701ba007c32380f90562010c022878f001e2d042668001002a333c6578c6717c603bc67f400199ce2fa468d8cdf196e34040fb8000809b08d47204045804a009c2c58fdd20f61b440518a57056e3b946b886e90d9e4164310901f0ae62d741af834d06c2012c84583e701ba007c32380f9038e07a402284a31a01012e3478ea921dd01160178cd280870ae415e8eab0c81009e0da8f2a804b1ae401280e11f56018a012c0251ab21ae452b8f5f0586009c2b2901f0c3a26ac1b38689005e0b1c1e0868d0aae0a4c137857509de035404485d30206101c10a8217070a007c2fe8a10804f0a4c35c84e1004e3fd409140278b0639fa012c0250166009435c84b7004d00968ea8025004f1ae46ac91d503460f041e28e9f008a18fc31086d10c1e1b3c051864702e609bc017801f0dfa15d427786ab0b0615cc5ae80dd0096140c0218835001a009c0268ef7142211d4537404d952e26cc3398f930249010e5ae86f10c62374c75183e50306392400a8043182a334a025c63f0c423a7c36791d503460f146ac86fd0ae62d7406e8147005e160c35c83c10146007c2ba84ef09c202c445a86a902d2043c006802700962a44026802d126501360af80eb1401012e017803c804f2a3477b8ae0804b356435c8a57014600bc0d180250c3e3b940548a450dfa145c013856500a622d4034906a808b182c06580ba804b356435c8a5709c2028c017804501620aa490686a90686123431e86e521de000c757802520d5011626186b8808730e45f380c51a15001e0538045000e010c64084ed0291011636890fa8087001c14280051902441c1aa90fb051a1b3c364862106120c3c80f82d9009215cc8458814800f028487d86d10d92188434780070e32100c1d7835b0d72036c87b40078d220a140178b8121620d6c35c85d3000e0f742e3830f0532111a014c02921c500fe1aa90eb1c22278201ec033003e00f4508806b115d00f680685751e5209bc323844d0a720454006403392f61a4452b82a90dca1a3c21e8123006614dc22a86b901c20b0c137801f15c201ac056403b8dca1a2406a81230a4a0134019c5e904c24152016cfb1151d00661b486151fc63e642898a7e802f2b8481f8a1080071bb43448003002e295c348801906c21ae4070920c802f116c0274003800617043768689005e1a4438791e30d8a00641b086b9039603841a1802d0b0a005c51d40198d1e09c42eb80c1041e2d6200bc70f0262188c31f80170c81002601d80d90ece191a001c6ed001211742e18461012a1a0c017801f0a361a3c00c91e323be0ba42da86910d1206a46a183630d72038452b920d09be09bc31e80910daa15d41b3832f070a000a004c5b51fea170c341802f003200cc0d483630b8200f432386b901c2002201ecf1b0b0615d400f864704de06dc0c740099fee00240f640338d9218fa00cc8311af60fec052810f043217a40dd91c900310006000803280630004706401d87f600743498030806f2bec01e8013006e068457c403d803e283a01bd1eb0dca2b7c01b8ffd11be06747b58aee806f1b947fb8a8e8057045c01f402582fe376c07f854c803306f40dd8019021500761fd80e305be430c04083e3041a00f2008d059162d002e7f68c81162d0026146839304de04241c1838b142e289c49f8a41145a04f49084003942e289c49f8a4113fe10c44d440018012000400586dd0dee199c41f869300060074008800911e61fb2001d16300050076005800100061b7437b8667107e19a4004869322c62232008c0031e42002e00191630002002c41f90d50022004c44640118022007c3f940118342) (ReplayFast.packedGroup 5 0x3ca400a826f0c823b9436891cb152d004600891eb000500460058011001f003c00f80030dca3eac006900d0aea005c45881411f762b842df8084802f000c0098fab001a0004049801f133e0ce483e884d043a28442df8934801f007c0018a01151a22c400740118006003c00f800b0006004c00086e50c920554806857511e60a34883806d14ae0a0c22689d3091a0ccc1a28353204e0fa40088017010a105429c8a8c802f01245508f4d061900460bd8e6b01e1002e85e80028013000c7158fbf160e0b5c00640078c62004c57680d308190016820800380060e0c0028009000500160028003003e1b7437b86f90046001c22e85bd0342436a003c6dd0dee015c1378023089a1be430f80070342282c03e8934800f16fc0d081a4800b000c00f861f21f606844cf4003834e001c54d80030026458c5924003800e2a6c001800514f217e405a4005800a259c001801711522c7401282a70015000e4e580070006024c0ae801904de3b9458e801b002229e200dc0070006024c4e5815d003209bc7728005106a259a00cc0030126001c54d8dd71eda0bdc07d8a78802f00142e28966800b00141e480071536005c30c8b04800b29e4001800701262a6c00289cb1c562c1400bc369003500161b480071f8a2bac54d800500262c941f98d83063100161b48fc515d60c640038a9b04420e14137841b006a0ccc58e8c81000a0c22003c039143600644b3800722322baa003c0030126001c4e58039143600644b38017004217042dd8adb160a457c0288026802f00e450d80cf000f001c582801d002d009e2da82a6803b006401c8a1b2232259a00dcfc5002f16ec57540078072286c0018007163a005c5928013003a018453c40178032259c01c8a1b002e2bac08d803902ed005e0038b1d0032259c01c8a1b002e29e47dd810902223ca4475826f008e030c26480e4802f00641e4821b002e2be2003c01b164a001c009401b8032259c01c8a1b23e244642e6817d15d500662df8b050032004c59291f10b9a06e200cc039143600640288b1c803317142dc85bf160a2b6c337801914f22be415391d7164a170c2e7851315d5006601c8a1b0032272c00d8027163a00466eb826f02b20042013c03914360064028801b805a272a00cc0391436000c2df8dd7003209bc58e85c522362b6c359807b1dca12d42e1813a80330f240d8800799020b4c002c179162d000e0d380070006004c59286e1004e2be41b480051bc22baa003c0030042184c3088b1d0d022c5a002c0050006004c59286e1004e2be42e185bb12ce2c1482d83e91f7e0a7a002c00300262c9454d83f30dc2009c57c82f5000a)) (q (ReplayFast.packedGroup 4 0x14008864906aa43ac2708d9b1c7a1aa400a8059098e456200cc009000a0044324869f06aa43ac2df84e113ca38f47f58508802f0044371801700122c7c30a801f143a421c2e18aed0a2616e401b4017802225a4001801f143a3efc88c800d02022bb2004c0090022007c50e836900322a7437180170042001400e80931e76451c7ec8fbb04de14bc85c8aed14f6170c2e080e4803b007c50e8f2904de18e485c8a7a8033002400880031e7215d400b8019003a25a42dc85c302e1007600b8021001200440028019015600e450e80031e7215d48ad8aed03260f042dd8093019a00a45834019807228742e285c112d24464576401791e60012004c009002e033404986df000a0bbc02f805522c6006200bc00511e60082004c0170006000436f80050022064c875835505161a14343800905be166424e84c701b6023c0a2812b0865005e00186df000a00440c98639001300543864005800a41b400480170022007c0288a1c8013000c00b80010126001400e83390022007c8368a1d001225a441a907514f50076002801122c6273200bc0210022005c19b91630009005e002801f0022287420881191b35001600280168037341c00140198dbe1c34357870b03fe017c358831d0061005e4d980170042007c2c640178172004454e86df0e1a) (q (ReplayFast.packedGroup 3 0x248b18005143a002c4b485c522c6002450e8005160e002c4b4800f00421aac00180ab0a0e13c42e1816f000e118c67b83c50019003e1b492070009002e1b480031f8a3eec5768111024e0032002c00500162a5400491631631002e00d800515ca00e450a8143000a2b9401c8a1500062bfc2dc8af31d6a3ec40064009800a000c372800b001e2a5457f8009001a40340ce858315c9003e00180130016393430e858321f6003a004cfab000500160028009002e1b7c0d980028013005c00880191b360fa400a801d059647d400b800920da2a5a00ec00501260f7c36890fb0042033479d91ad0d61006600c80170012) (ReplayFast.packedGroup 2 0x23dac00140018006001485d8005000610740008007129600347df80b8800f00045038001003e28040028003116210740064001803e00248b18005000628741b48e4d000225a47e280f315d90006001800701260004010800922c628741b485c5070a09bc01f8136800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29827 : (runProg 6 (evenMask 217) (s29827,get4 s29827 0) p29827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h54 h58 h61 h64 h69 h84 h91 h94 h100 h107 h110 h116 h119
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29827 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4307,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),(R (R Z5340 u36 36) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1594,Z6895,Z1594,Z1594⟩,Z2485⟩,⟨⟨Z287,Z4663,Z287,Z287⟩,⟨(R u84 Z892 84),Z5566,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,Z7188,Z1871,Z1871⟩,(R u119 Z2852 119)⟩,⟨⟨(R u65 Z428 65),Z4864,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1105,(R (R Z5689 u36 36) u100 100),Z1105,Z1105⟩,⟨Z2071,Z7779,Z2071,Z2071⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z583,Z5038,Z583,Z583⟩,⟨Z1288,Z5819,Z1288,Z1288⟩,(R u107 Z2269 107),Z3550⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4467,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z774,Z5366,Z774,Z774⟩,⟨Z1640,Z6940,Z1640,Z1640⟩,(R u121 Z2541 121)⟩,⟨⟨(R u7 Z310 7),Z4750,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u27 Z935 27),Z5601,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1922 u69 69),Z7337,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u119 Z2873 119)⟩,⟨⟨Z469,Z4896,Z469,Z469⟩,⟨(R u71 Z1161 71),(R (R Z5705 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 (R u107 Z2121 107) 121),Z3321⟩,⟨⟨Z609,Z5197,Z609,Z609⟩,⟨(R u27 Z1353 27),Z5847,(R u27 Z1353 27),(R u27 Z1353 27)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4498 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z802,Z5395,Z802,Z802⟩,⟨(R u65 Z1698 65),Z7038,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4813,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5641,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u110 Z1959 110),Z7419,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u57 Z2945 57)⟩,⟨⟨Z490,Z4951,Z490,Z490⟩,⟨(R Z1207 u20 20),Z5738,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u110 Z2175 110),Z3388⟩,⟨⟨(R Z651 u69 69),(R (R Z5251 u36 36) u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1438 84),Z5870,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u126 (R u110 Z2391 110) 126),Z4006⟩⟩,⟨⟨⟨Z141,Z4575,Z141,Z141⟩,⟨(R u65 Z847 65),Z5417,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R Z7130 u28 28),Z1758,Z1758⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z367 71),(R (R Z4842 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1064,(R (R Z5665 u36 36) u100 100),Z1064,Z1064⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z7588 u28 28),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u57 (R u27 Z3031 27) 57)⟩,⟨⟨Z555,(R (R Z4997 u36 36) u100 100),Z555,Z555⟩,⟨(R u84 Z1227 84),Z5772,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u107 Z2232 107),Z3489⟩,⟨⟨(R u110 Z687 110),Z5285,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6844 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u107 Z2438 107),Z4191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4414,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),Z5346,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1602 u91 91),(R Z6899 u116 116),(R Z1602 u91 91),(R Z1602 u91 91)⟩,(R u110 Z2495 110)⟩,⟨⟨Z292,Z4685,Z292,Z292⟩,⟨(R u84 Z901 84),Z5586,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1885,(R Z7248 u28 28),Z1885,Z1885⟩,(R u119 Z2856 119)⟩,⟨⟨Z440,Z4876,Z440,Z440⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5693 u36 36) u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2078 u100 100),(R Z7792 u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3211⟩,⟨⟨Z588,Z5043,Z588,Z588⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5826,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u107 Z2275 107),Z3635⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4474 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z780,Z5372,Z780,Z780⟩,⟨(R (R Z1656 u94 94) u128 128),Z6973,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 Z316 7),Z4776,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z969 u91 91),Z5615,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,Z7347,Z1928,Z1928⟩,(R u119 Z2877 119)⟩,⟨⟨Z477,Z4921,Z477,Z477⟩,⟨(R u71 Z1169 71),Z5710,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2128 121),Z3326⟩,⟨⟨Z621,Z5206,Z621,Z621⟩,⟨(R (R (R u27 Z1362 27) u28 28) u155 155),Z5851,(R (R (R u27 Z1362 27) u28 28) u155 155),(R (R (R u27 Z1362 27) u28 28) u155 155)⟩,(R u110 Z2330 110),Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4505 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z806,Z5400,Z806,Z806⟩,⟨(R u65 Z1704 65),Z7061,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613⟩,⟨⟨(R u7 Z339 7),(R (R Z4826 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5650,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u110 Z1968 110),(R Z7447 u28 28),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u27 Z499 27),Z4978,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨Z1212,Z5745,Z1212,Z1212⟩,(R u107 Z2216 107),Z3425⟩,⟨⟨Z657,(R (R Z5255 u36 36) u100 100),Z657,Z657⟩,⟨Z1447,Z6715,Z1447,Z1447⟩,Z2401,Z4019⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4583,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u65 Z854 65),(R (R Z5521 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),Z7140,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2677⟩,⟨⟨Z386,(R (R Z4846 u36 36) u100 100),Z386,Z386⟩,⟨(R Z1073 u69 69),(R (R Z5669 u36 36) u100 100),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2021 71),(R Z7628 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z564,(R (R Z5001 u36 36) u100 100),Z564,Z564⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5777,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R u107 Z2236 107),Z3500⟩,⟨⟨(R Z699 u94 94),Z5294,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1553,Z6866,Z1553,Z1553⟩,(R u107 Z2446 107),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4422 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),(R (R Z5356 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,Z6917,Z1606,Z1606⟩,(R u57 Z2509 57)⟩,⟨⟨(R Z296 u69 69),Z4722,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z905 84),(R (R Z5591 u36 36) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,Z7295,Z1897,Z1897⟩,(R u119 Z2860 119)⟩,⟨⟨Z452,Z4883,Z452,Z452⟩,⟨Z1129,(R (R Z5697 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2083,Z7809,Z2083,Z2083⟩,(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191)⟩,⟨⟨Z592,Z5049,Z592,Z592⟩,⟨Z1322,Z5834,Z1322,Z1322⟩,Z2287,Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4485 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z791,Z5377,Z791,Z791⟩,⟨(R u1 Z1666 1),(R Z6995 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2560⟩,⟨⟨(R u71 Z321 71),Z4788,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1001 84),Z5627,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7364,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184)⟩,⟨⟨Z481,Z4935,Z481,Z481⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5725,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,Z2151,Z3353⟩,⟨⟨Z635,Z5234,Z635,Z635⟩,⟨(R (R (R u27 Z1366 27) u28 28) u155 155),Z5858,(R (R (R u27 Z1366 27) u28 28) u155 155),(R (R (R u27 Z1366 27) u28 28) u155 155)⟩,(R Z2347 u125 125),Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4515,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z810,Z5404,Z810,Z810⟩,⟨Z1720,Z7073,Z1720,Z1720⟩,(R (R Z2634 u55 55) u179 179)⟩,⟨⟨(R u7 Z343 7),Z4832,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1041,(R (R Z5656 u36 36) u100 100),Z1041,Z1041⟩,⟨(R u7 Z1984 7),Z7455,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u107 Z532 107),Z4987,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1219 84),Z5752,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u107 Z2221 107),Z3443⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5260,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6744,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R Z2423 u43 43),Z4043⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4627,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z869,(R (R Z5526 u36 36) u100 100),Z869,Z869⟩,⟨(R Z1788 u36 36),Z7159,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181)⟩,⟨⟨(R u1 Z396 1),Z4851,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1077,(R (R Z5681 u36 36) u100 100),Z1077,Z1077⟩,⟨Z2044,(R Z7737 u28 28),Z2044,Z2044⟩,Z3071⟩,⟨⟨Z575,Z5015,Z575,Z575⟩,⟨(R u57 Z1253 57),Z5781,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u107 Z2240 107),Z3506⟩,⟨⟨(R u7 Z713 7),Z5302,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u27 Z1559 27),Z6887,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2461,(R (R Z4266 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z764,(R (R Z5360 u36 36) u100 100),Z764,Z764⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6926,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u57 Z2524 57)⟩,⟨⟨(R u7 Z304 7),Z4745,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z909,(R (R Z5595 u36 36) u100 100),Z909,Z909⟩,⟨Z1914,Z7314,Z1914,Z1914⟩,(R u119 Z2866 119)⟩,⟨⟨Z458,Z4887,Z458,Z458⟩,⟨(R u7 Z1141 7),(R (R Z5701 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2105 u43 43),Z7820,(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z596,Z5054,Z596,Z596⟩,⟨(R Z1338 u122 122),Z5839,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2313,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4490 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z797,Z5381,Z797,Z797⟩,⟨(R u65 Z1689 65),Z7006,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z329 71),Z4794,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1008 84),Z5634,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u110 Z1952 110),Z7384,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z486,Z4946,Z486,Z486⟩,⟨Z1197,Z5734,Z1197,Z1197⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3382⟩,⟨⟨(R Z646 u69 69),Z5246,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 Z1434 84),Z5864,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u126 (R u110 Z2384 110) 126),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4551,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z823 1),Z5412,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z7078,Z1744,Z1744⟩,Z2655⟩,⟨⟨(R u71 Z363 71),Z4837,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1051,(R (R Z5660 u36 36) u100 100),Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z7463,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z548,(R (R Z4992 u36 36) u100 100),Z548,Z548⟩,⟨Z1223,Z5768,Z1223,Z1223⟩,(R u107 Z2225 107),Z3470⟩,⟨⟨Z680,Z5270,Z680,Z680⟩,⟨Z1485,Z6760,Z1485,Z1485⟩,(R Z2427 u43 43),(R (R Z4075 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4647,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z885 u20 20),(R (R Z5530 u36 36) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u107 Z1802 107),Z7167,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u119 Z2757 119)⟩,⟨⟨(R u65 Z421 65),Z4857,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5685 u36 36) u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2058,(R Z7754 u28 28),Z2058,Z2058⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z579,Z5020,Z579,Z579⟩,⟨(R u121 Z1271 121),Z5786,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2255,Z3545⟩,⟨⟨(R u7 Z720 7),Z5312,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1582,(R Z6891 u28 28),Z1582,Z1582⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4371,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),Z5341,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1595,Z6896,Z1595,Z1595⟩,Z2487⟩,⟨⟨Z288,Z4667,Z288,Z288⟩,⟨(R u84 Z894 84),Z5570,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1874,(R Z7192 u28 28),Z1874,Z1874⟩,(R u119 Z2853 119)⟩,⟨⟨(R u65 Z430 65),Z4865,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1108,(R (R Z5690 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2072,Z7787,Z2072,Z2072⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z585,Z5040,Z585,Z585⟩,⟨Z1296,Z5821,Z1296,Z1296⟩,(R u107 Z2271 107),Z3551⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4469 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z777,Z5367,Z777,Z777⟩,⟨Z1649,Z6951,Z1649,Z1649⟩,(R u121 Z2542 121)⟩,⟨⟨(R u7 Z312 7),(R (R Z4772 u36 36) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z940 u20 20),Z5602,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1923 u69 69),Z7338,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u119 Z2874 119)⟩,⟨⟨Z470,Z4899,Z470,Z470⟩,⟨(R u71 Z1163 71),(R (R Z5706 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 (R u107 Z2123 107) 121),Z3322⟩,⟨⟨Z615,Z5198,Z615,Z615⟩,⟨(R u27 Z1358 27),Z5848,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u110 Z2323 110),Z3706⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4501 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z803,Z5397,Z803,Z803⟩,⟨(R u65 Z1700 65),(R Z7043 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2610 u116 116) u122 122)⟩,⟨⟨Z334,(R (R Z4814 u36 36) u100 100),Z334,Z334⟩,⟨(R (R u84 Z1019 84) u116 116),Z5642,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u110 Z1961 110),Z7425,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z2946 57)⟩,⟨⟨Z491,Z4966,Z491,Z491⟩,⟨(R Z1208 u20 20),Z5740,(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2177,Z3390⟩,⟨⟨Z652,(R (R Z5252 u36 36) u100 100),Z652,Z652⟩,⟨Z1439,Z5871,Z1439,Z1439⟩,(R u126 (R u110 Z2393 110) 126),Z4007⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4578,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z849 65),(R (R Z5509 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),(R Z7132 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2667⟩,⟨⟨(R u71 Z368 71),(R (R Z4843 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1067,(R (R Z5666 u36 36) u100 100),Z1067,Z1067⟩,⟨(R u71 Z2016 71),(R Z7593 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 (R u27 Z3033 27) 57)⟩,⟨⟨Z557,(R (R Z4998 u36 36) u100 100),Z557,Z557⟩,⟨Z1228,Z5773,Z1228,Z1228⟩,(R u107 Z2233 107),Z3491⟩,⟨⟨(R u110 Z691 110),Z5290,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6849,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u107 Z2439 107),Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4415,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),(R (R Z5352 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1603,Z6901,Z1603,Z1603⟩,Z2498⟩,⟨⟨Z293,Z4687,Z293,Z293⟩,⟨(R u84 Z902 84),(R (R Z5587 u36 36) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1888,(R Z7253 u28 28),Z1888,Z1888⟩,(R u119 Z2857 119)⟩,⟨⟨Z446,Z4877,Z446,Z446⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5694 u36 36) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2079 u100 100),(R Z7794 u116 116),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191)⟩,⟨⟨Z589,Z5045,Z589,Z589⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5830,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2278 107),Z3642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4475 u36 36) u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z783,Z5374,Z783,Z783⟩,⟨(R (R Z1658 u94 94) u128 128),Z6976,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u7 Z317 7),Z4777,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z997 84),Z5616,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,(R Z7356 u28 28),Z1931,Z1931⟩,Z2878⟩,⟨⟨Z478,(R (R Z4925 u36 36) u100 100),Z478,Z478⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5711,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,Z2136,Z3327⟩,⟨⟨Z625,Z5222,Z625,Z625⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),Z5852,(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,Z2334,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4506 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z807,Z5401,Z807,Z807⟩,⟨Z1706,Z7068,Z1706,Z1706⟩,Z2617⟩,⟨⟨(R u7 Z340 7),Z4827,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1023,Z5652,Z1023,Z1023⟩,⟨(R Z1973 u118 118),(R Z7449 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z515 u43 43),(R (R Z4979 u36 36) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1213 84),Z5746,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u107 Z2217 107),Z3427⟩,⟨⟨Z663,(R (R Z5256 u36 36) u100 100),Z663,Z663⟩,⟨Z1461,Z6731,Z1461,Z1461⟩,Z2403,Z4023⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4587,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z856 65),(R (R Z5522 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u100 100),Z7142,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨Z387,(R (R Z4847 u36 36) u100 100),Z387,Z387⟩,⟨(R Z1074 u69 69),(R (R Z5670 u36 36) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z7656,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u121 Z3055 121)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5006,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u57 Z1242 57),Z5778,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u107 Z2237 107),Z3501⟩,⟨⟨Z705,Z5296,Z705,Z705⟩,⟨(R u27 Z1554 27),Z6884,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2451,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4423 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),(R (R Z5357 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,Z6920,Z1614,Z1614⟩,(R u57 Z2512 57)⟩,⟨⟨(R Z297 u69 69),Z4727,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z906 84),(R (R Z5592 u36 36) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1902,Z7298,Z1902,Z1902⟩,(R u119 Z2862 119)⟩,⟨⟨Z453,Z4884,Z453,Z453⟩,⟨(R u7 Z1132 7),(R (R Z5698 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z7810 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u119 Z3254 119)⟩,⟨⟨Z593,Z5050,Z593,Z593⟩,⟨Z1328,Z5835,Z1328,Z1328⟩,(R Z2294 u100 100),Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4486 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z794,Z5378,Z794,Z794⟩,⟨(R u1 Z1669 1),(R Z6996 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2576⟩,⟨⟨(R u71 Z322 71),Z4789,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1002 84),Z5630,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7375 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184)⟩,⟨⟨Z482,Z4939,Z482,Z482⟩,⟨Z1182,Z5726,Z1182,Z1182⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3355⟩,⟨⟨Z637,(R (R Z5235 u36 36) u100 100),Z637,Z637⟩,⟨(R u84 Z1431 84),Z5860,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u126 (R u110 Z2377 110) 126),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4523,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,Z5406,Z811,Z811⟩,⟨Z1729,Z7074,Z1729,Z1729⟩,(R (R Z2635 u55 55) u179 179)⟩,⟨⟨(R u7 Z344 7),Z4833,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1044,(R (R Z5657 u36 36) u100 100),Z1044,Z1044⟩,⟨(R u7 Z1986 7),Z7456,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z540 u91 91),Z4989,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u84 Z1220 84),Z5761,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u107 Z2222 107),Z3445⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5261,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6746 u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R Z2424 u43 43),Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4635,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z873,(R (R Z5527 u36 36) u100 100),Z873,Z873⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z7161 u116 116),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181)⟩,⟨⟨(R u1 Z398 1),Z4852,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1082,(R (R Z5682 u36 36) u100 100),Z1082,Z1082⟩,⟨(R Z2052 u36 36),(R (R Z7739 u28 28) u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3079⟩,⟨⟨Z576,Z5016,Z576,Z576⟩,⟨(R u57 Z1254 57),Z5783,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u107 Z2241 107),Z3517⟩,⟨⟨(R u7 Z714 7),Z5305,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u27 Z1560 27),Z6888,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2463,(R (R Z4267 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z768,(R (R Z5361 u36 36) u100 100),Z768,Z768⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6927,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2525 57)⟩,⟨⟨(R u7 Z305 7),Z4746,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z910,(R (R Z5596 u36 36) u100 100),Z910,Z910⟩,⟨(R Z1919 u69 69),Z7326,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u119 Z2868 119)⟩,⟨⟨Z459,Z4888,Z459,Z459⟩,⟨(R u7 Z1143 7),(R (R Z5702 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7824,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3317⟩,⟨⟨Z597,Z5055,Z597,Z597⟩,⟨(R (R Z1339 u94 94) u122 122),Z5841,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4491 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z798,Z5390,Z798,Z798⟩,⟨(R u65 Z1692 65),Z7022,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z330 71),Z4795,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1010 84),Z5636,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1954,Z7385,Z1954,Z1954⟩,(R u57 Z2939 57)⟩,⟨⟨Z487,Z4947,Z487,Z487⟩,⟨Z1202,Z5735,Z1202,Z1202⟩,Z2166,Z3384⟩,⟨⟨(R Z647 u69 69),(R (R Z5247 u36 36) u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u84 Z1435 84),Z5866,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 (R u110 Z2386 110) 126),Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4559,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z840 65),Z5413,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,(R Z7085 u28 28),Z1746,Z1746⟩,(R u119 Z2656 119)⟩,⟨⟨(R u71 Z364 71),(R (R Z4838 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1054,(R (R Z5661 u36 36) u100 100),Z1054,Z1054⟩,⟨(R u71 Z2007 71),Z7470,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z550,(R (R Z4994 u36 36) u100 100),Z550,Z550⟩,⟨Z1224,Z5769,Z1224,Z1224⟩,(R u107 Z2226 107),Z3471⟩,⟨⟨(R u110 Z682 110),Z5273,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1487,(R Z6783 u28 28),Z1487,Z1487⟩,(R u107 Z2432 107),Z4082⟩⟩,⟨⟨⟨Z247,Z4649,Z247,Z247⟩,⟨(R Z887 u20 20),(R (R Z5531 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1805 107),(R Z7168 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u119 Z2758 119)⟩,⟨⟨(R u65 Z422 65),Z4860,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5686 u36 36) u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2059,(R (R Z7761 u28 28) u116 116),Z2059,Z2059⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z580,Z5032,Z580,Z580⟩,⟨(R u121 Z1279 121),Z5787,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2258,Z3546⟩,⟨⟨(R u7 Z722 7),Z5327,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1583,Z6892,Z1583,Z1583⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4383,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),Z5342,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u91 91),Z6897,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2489⟩,⟨⟨Z289,Z4671,Z289,Z289⟩,⟨Z897,Z5576,Z897,Z897⟩,⟨Z1877,Z7198,Z1877,Z1877⟩,(R u119 Z2854 119)⟩,⟨⟨(R u65 Z431 65),Z4866,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1114,(R (R Z5691 u36 36) u100 100),Z1114,Z1114⟩,⟨Z2076,Z7788,Z2076,Z2076⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨Z586,Z5041,Z586,Z586⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5822,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2272 107),Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4471 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z778,Z5369,Z778,Z778⟩,⟨(R (R Z1654 u94 94) u128 128),Z6965,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u121 Z2544 121)⟩,⟨⟨(R u7 Z314 7),Z4773,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z947 84),Z5606,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,Z7339,Z1924,Z1924⟩,(R u119 Z2875 119)⟩,⟨⟨Z472,Z4901,Z472,Z472⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5707 u36 36) u100 100),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,(R u121 (R u107 Z2125 107) 121),Z3323⟩,⟨⟨Z618,Z5201,Z618,Z618⟩,⟨(R u27 Z1359 27),Z5849,(R u27 Z1359 27),(R u27 Z1359 27)⟩,(R u110 Z2325 110),Z3732⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4502 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z804,Z5398,Z804,Z804⟩,⟨(R u65 Z1701 65),Z7049,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨(R u7 Z335 7),Z4824,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5645,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1963,Z7430,Z1963,Z1963⟩,(R u57 Z2947 57)⟩,⟨⟨Z492,(R (R Z4967 u36 36) u100 100),Z492,Z492⟩,⟨(R u84 Z1209 84),Z5741,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u110 Z2180 110),Z3413⟩,⟨⟨Z653,(R (R Z5253 u36 36) u100 100),Z653,Z653⟩,⟨(R u84 Z1440 84),Z5872,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u126 (R u110 Z2394 110) 126),Z4010⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4579,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z851 65),Z5515,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),(R Z7133 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2668⟩,⟨⟨(R u71 Z369 71),(R (R Z4844 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1070 u69 69),(R (R Z5667 u36 36) u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2018 71),(R (R Z7595 u28 28) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3045 121)⟩,⟨⟨Z559,(R (R Z4999 u36 36) u100 100),Z559,Z559⟩,⟨Z1232,Z5774,Z1232,Z1232⟩,(R u107 Z2234 107),Z3495⟩,⟨⟨(R u110 Z693 110),Z5291,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6851,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u107 Z2440 107),(R (R Z4206 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4419,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),(R (R Z5353 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u91 91),Z6902,(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R Z2505 u128 128)⟩,⟨⟨(R Z294 u69 69),Z4691,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z903 84),(R (R Z5588 u36 36) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,(R (R Z7255 u28 28) u116 116),Z1893,Z1893⟩,(R u119 Z2858 119)⟩,⟨⟨Z447,Z4880,Z447,Z447⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5695 u36 36) u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2081 u100 100),(R Z7806 u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191)⟩,⟨⟨Z590,Z5046,Z590,Z590⟩,⟨Z1316,Z5832,Z1316,Z1316⟩,Z2280,Z3644⟩⟩,⟨⟨⟨Z35,(R (R Z4482 u36 36) u100 100),Z35,Z35⟩,⟨Z785,Z5375,Z785,Z785⟩,⟨Z1659,Z6986,Z1659,Z1659⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 Z319 71),Z4782,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z998 84),Z5625,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1937,(R Z7358 u28 28),Z1937,Z1937⟩,Z2897⟩,⟨⟨Z479,Z4931,Z479,Z479⟩,⟨(R u71 Z1172 71),Z5713,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2140,Z3351⟩,⟨⟨Z628,(R (R Z5223 u36 36) u100 100),Z628,Z628⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),Z5853,(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,Z2336,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4507 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z808,Z5402,Z808,Z808⟩,⟨Z1712,Z7069,Z1712,Z1712⟩,Z2622⟩,⟨⟨(R u7 Z341 7),Z4828,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1032,(R (R Z5653 u36 36) u100 100),Z1032,Z1032⟩,⟨Z1977,(R (R Z7451 u28 28) u116 116),Z1977,Z1977⟩,(R u121 Z2957 121)⟩,⟨⟨(R u107 Z523 107),Z4985,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1215 84),Z5748,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u107 Z2219 107),Z3430⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R (R Z5257 u36 36) u100 100),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1464,Z6733,Z1464,Z1464⟩,Z2404,Z4035⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4621,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z859,(R (R Z5524 u36 36) u100 100),Z859,Z859⟩,⟨Z1765,(R Z7156 u116 116),Z1765,Z1765⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨(R u1 Z389 1),(R (R Z4848 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1075 u69 69),(R (R Z5671 u36 36) u100 100),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z7657,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z573,Z5008,Z573,Z573⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5779,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R u107 Z2238 107),Z3503⟩,⟨⟨(R u7 Z707 7),Z5297,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,Z6885,Z1557,Z1557⟩,Z2454,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4430,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z754,(R (R Z5358 u36 36) u100 100),Z754,Z754⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6923,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2518 57)⟩,⟨⟨(R Z298 u69 69),Z4731,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z907,(R (R Z5593 u36 36) u100 100),Z907,Z907⟩,⟨Z1903,Z7300,Z1903,Z1903⟩,(R u119 Z2863 119)⟩,⟨⟨Z456,Z4885,Z456,Z456⟩,⟨(R u7 Z1135 7),(R (R Z5699 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),(R Z7815 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u119 Z3255 119)⟩,⟨⟨Z594,Z5052,Z594,Z594⟩,⟨(R (R Z1336 u94 94) u122 122),Z5837,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2295,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4487 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z795,Z5379,Z795,Z795⟩,⟨(R u1 Z1672 1),(R Z6998 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z327 71),Z4791,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1004 84),Z5632,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7377,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z483,(R (R Z4940 u36 36) u100 100),Z483,Z483⟩,⟨Z1184,Z5730,Z1184,Z1184⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3357⟩,⟨⟨Z641,Z5237,Z641,Z641⟩,⟨Z1432,Z5861,Z1432,Z1432⟩,(R u126 (R u110 Z2380 110) 126),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4527,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),Z5407,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1730,Z7075,Z1730,Z1730⟩,(R u119 Z2651 119)⟩,⟨⟨(R u71 Z361 71),Z4834,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1046,(R (R Z5658 u36 36) u100 100),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z7457,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z546,Z4990,Z546,Z546⟩,⟨(R u84 Z1221 84),Z5764,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u107 Z2223 107),Z3446⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5266,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6749,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2425,Z4059⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4639,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z881,(R (R Z5528 u36 36) u100 100),Z881,Z881⟩,⟨(R (R Z1790 u36 36) u43 43),Z7163,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181)⟩,⟨⟨(R u65 Z415 65),Z4853,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1088,(R (R Z5683 u36 36) u100 100),Z1088,Z1088⟩,⟨(R Z2053 u36 36),(R Z7742 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z577,Z5017,Z577,Z577⟩,⟨(R u121 Z1268 121),Z5784,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2242,Z3519⟩,⟨⟨(R u7 Z716 7),Z5308,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u27 Z1566 27),Z6889,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2472,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4447,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z770,(R (R Z5362 u36 36) u100 100),Z770,Z770⟩,⟨Z1637,Z6937,Z1637,Z1637⟩,(R u121 Z2535 121)⟩,⟨⟨(R u7 Z306 7),Z4747,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z915,(R (R Z5597 u36 36) u100 100),Z915,Z915⟩,⟨(R Z1920 u69 69),Z7332,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u119 Z2869 119)⟩,⟨⟨Z460,Z4892,Z460,Z460⟩,⟨(R u7 Z1146 7),(R (R Z5703 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z7834,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318⟩,⟨⟨Z598,Z5056,Z598,Z598⟩,⟨(R (R Z1340 u94 94) u122 122),Z5842,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4494 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z800,Z5391,Z800,Z800⟩,⟨(R u65 Z1694 65),Z7023,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2596⟩,⟨⟨(R u71 Z331 71),Z4797,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1013 84),Z5637,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u110 Z1955 110),(R Z7386 u116 116),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u57 Z2940 57)⟩,⟨⟨Z488,Z4948,Z488,Z488⟩,⟨(R Z1203 u20 20),Z5736,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2171,Z3385⟩,⟨⟨(R Z649 u69 69),(R (R Z5248 u36 36) u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1436,Z5868,Z1436,Z1436⟩,(R u126 (R u110 Z2388 110) 126),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4562,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z843 65),Z5414,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z7109,Z1755,Z1755⟩,(R u119 Z2657 119)⟩,⟨⟨(R u71 Z365 71),(R (R Z4839 u36 36) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1056,(R (R Z5662 u36 36) u100 100),Z1056,Z1056⟩,⟨(R u71 Z2010 71),(R Z7484 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 (R u27 Z3022 27) 57)⟩,⟨⟨Z551,(R (R Z4995 u36 36) u100 100),Z551,Z551⟩,⟨(R u84 Z1225 84),Z5770,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u107 Z2228 107),Z3472⟩,⟨⟨Z683,Z5275,Z683,Z683⟩,⟨Z1490,Z6789,Z1490,Z1490⟩,(R u107 Z2433 107),Z4114⟩⟩,⟨⟨⟨Z267,Z4651,Z267,Z267⟩,⟨(R Z888 u20 20),Z5549,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u107 Z1808 107),Z7176,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u119 Z2761 119)⟩,⟨⟨(R u65 Z424 65),Z4862,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5687 u36 36) u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2064,(R (R Z7764 u28 28) u116 116),Z2064,Z2064⟩,Z3107⟩,⟨⟨Z581,Z5036,Z581,Z581⟩,⟨(R u121 Z1280 121),Z5788,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2261,Z3547⟩,⟨⟨(R u7 Z723 7),(R (R Z5328 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1588,Z6893,Z1588,Z1588⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4391,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),Z5344,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1601 u91 91),Z6898,(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R u110 Z2491 110)⟩,⟨⟨Z290,Z4679,Z290,Z290⟩,⟨Z899,Z5584,Z899,Z899⟩,⟨Z1879,Z7229,Z1879,Z1879⟩,(R u119 Z2855 119)⟩,⟨⟨Z436,Z4867,Z436,Z436⟩,⟨(R Z1123 u94 94),(R (R Z5692 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2077 u100 100),Z7791,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨Z587,Z5042,Z587,Z587⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5824,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2274 107),Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4473 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z779,Z5371,Z779,Z779⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6972 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 Z315 7),Z4774,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z950 84),Z5613,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1925,Z7340,Z1925,Z1925⟩,(R u119 Z2876 119)⟩,⟨⟨Z476,Z4903,Z476,Z476⟩,⟨(R u71 Z1167 71),Z5709,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2126 121),Z3325⟩,⟨⟨Z620,Z5204,Z620,Z620⟩,⟨(R u27 Z1360 27),Z5850,(R u27 Z1360 27),(R u27 Z1360 27)⟩,(R u110 Z2326 110),Z3750⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4503 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z805,Z5399,Z805,Z805⟩,⟨(R u65 Z1703 65),Z7059,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨⟨(R u7 Z337 7),Z4825,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5648,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u110 Z1965 110),(R Z7444 u28 28),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z493,Z4977,Z493,Z493⟩,⟨Z1210,Z5744,Z1210,Z1210⟩,(R Z2186 u122 122),Z3422⟩,⟨⟨Z654,(R (R Z5254 u36 36) u100 100),Z654,Z654⟩,⟨(R Z1443 u91 91),Z6713,(R Z1443 u91 91),(R Z1443 u91 91)⟩,(R u110 Z2396 110),Z4011⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4582,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u65 Z853 65),Z5519,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),Z7138,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2671⟩,⟨⟨(R u71 Z370 71),(R (R Z4845 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1072 u69 69),(R (R Z5668 u36 36) u100 100),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7615,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u121 Z3046 121)⟩,⟨⟨Z561,(R (R Z5000 u36 36) u100 100),Z561,Z561⟩,⟨Z1235,Z5775,Z1235,Z1235⟩,(R u107 Z2235 107),Z3498⟩,⟨⟨(R u110 Z696 110),Z5292,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R Z1499 u125 125),Z6853,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u107 Z2444 107),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4421 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),(R (R Z5355 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u91 91),Z6911,(R Z1605 u91 91),(R Z1605 u91 91)⟩,Z2507⟩,⟨⟨(R Z295 u69 69),Z4715,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z904 84),(R (R Z5590 u36 36) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1894,(R Z7288 u116 116),Z1894,Z1894⟩,(R u119 Z2859 119)⟩,⟨⟨Z450,Z4881,Z450,Z450⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5696 u36 36) u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2082 u100 100),Z7808,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z591,Z5047,Z591,Z591⟩,⟨Z1317,Z5833,Z1317,Z1317⟩,Z2284,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4483 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z787,Z5376,Z787,Z787⟩,⟨(R u1 Z1663 1),(R Z6993 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2556⟩,⟨⟨(R u71 Z320 71),(R (R Z4787 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z999 84),Z5626,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7363,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184)⟩,⟨⟨Z480,Z4933,Z480,Z480⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5715,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,Z2145,Z3352⟩,⟨⟨Z631,Z5233,Z631,Z631⟩,⟨(R (R (R u27 Z1365 27) u28 28) u155 155),Z5855,(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R (R u27 Z1365 27) u28 28) u155 155)⟩,Z2339,Z3799⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4510 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z809,Z5403,Z809,Z809⟩,⟨Z1717,(R Z7072 u28 28),Z1717,Z1717⟩,Z2623⟩,⟨⟨(R u7 Z342 7),Z4831,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1038,(R (R Z5655 u36 36) u100 100),Z1038,Z1038⟩,⟨(R u7 Z1981 7),Z7454,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u107 Z526 107),Z4986,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1217,Z5750,Z1217,Z1217⟩,(R u107 Z2220 107),Z3441⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5258,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6738 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2405,Z4042⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4623,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z864,(R (R Z5525 u36 36) u100 100),Z864,Z864⟩,⟨(R (R Z1787 u36 36) u43 43),Z7158,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,Z2719⟩,⟨⟨(R u1 Z392 1),Z4849,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,(R (R Z5680 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2030,(R Z7734 u28 28),Z2030,Z2030⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z574,Z5011,Z574,Z574⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5780,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,(R u107 Z2239 107),Z3505⟩,⟨⟨(R u7 Z710 7),Z5301,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u27 Z1558 27),Z6886,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2459,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4431,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R (R Z5359 u36 36) u100 100),Z758,Z758⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6925,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2522 57)⟩,⟨⟨(R u7 Z302 7),(R (R Z4739 u36 36) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z908,(R (R Z5594 u36 36) u100 100),Z908,Z908⟩,⟨Z1905,Z7301,Z1905,Z1905⟩,(R u119 Z2865 119)⟩,⟨⟨Z457,Z4886,Z457,Z457⟩,⟨(R u7 Z1137 7),(R (R Z5700 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),Z7818,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u119 Z3257 119)⟩,⟨⟨Z595,Z5053,Z595,Z595⟩,⟨(R (R Z1337 u94 94) u122 122),Z5838,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2310,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4489 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z796,Z5380,Z796,Z796⟩,⟨(R u1 Z1677 1),Z7003,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z328 71),Z4793,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1007 84),Z5633,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1951,Z7380,Z1951,Z1951⟩,(R u119 Z2914 119)⟩,⟨⟨Z485,Z4941,Z485,Z485⟩,⟨Z1196,Z5732,Z1196,Z1196⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3359⟩,⟨⟨Z644,Z5245,Z644,Z644⟩,⟨Z1433,Z5862,Z1433,Z1433⟩,(R u126 (R u110 Z2382 110) 126),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4539,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),Z5408,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u36 36),Z7077,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u119 Z2652 119)⟩,⟨⟨(R u71 Z362 71),Z4836,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1049,(R (R Z5659 u36 36) u100 100),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z7458,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018⟩,⟨⟨Z547,(R (R Z4991 u36 36) u100 100),Z547,Z547⟩,⟨Z1222,Z5766,Z1222,Z1222⟩,(R u107 Z2224 107),Z3449⟩,⟨⟨Z679,Z5269,Z679,Z679⟩,⟨Z1484,(R Z6754 u28 28),Z1484,Z1484⟩,(R Z2426 u43 43),(R (R Z4074 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4643,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z882,(R (R Z5529 u36 36) u100 100),Z882,Z882⟩,⟨(R Z1791 u43 43),(R Z7165 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u65 Z418 65),Z4856,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5684 u36 36) u100 100),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z2055 u36 36),(R Z7743 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z578,Z5019,Z578,Z578⟩,⟨(R u121 Z1270 121),Z5785,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2254,Z3524⟩,⟨⟨(R u7 Z719 7),Z5309,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1581,Z6890,Z1581,Z1581⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4463,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z771,Z5365,Z771,Z771⟩,⟨Z1638,Z6939,Z1638,Z1638⟩,(R u121 Z2538 121)⟩,⟨⟨(R u7 Z309 7),Z4749,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z917,Z5598,Z917,Z917⟩,⟨(R Z1921 u69 69),Z7335,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u119 Z2872 119)⟩,⟨⟨Z462,Z4893,Z462,Z462⟩,⟨(R u71 Z1158 71),(R (R Z5704 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2119 121),Z3319⟩,⟨⟨Z599,(R (R Z5196 u36 36) u100 100),Z599,Z599⟩,⟨(R u27 Z1352 27),Z5845,(R u27 Z1352 27),(R u27 Z1352 27)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4495 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z801,Z5393,Z801,Z801⟩,⟨(R u65 Z1695 65),Z7024,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z332 71),Z4798,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1017 84),Z5639,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1957,Z7407,Z1957,Z1957⟩,(R u57 Z2941 57)⟩,⟨⟨Z489,Z4950,Z489,Z489⟩,⟨(R Z1205 u20 20),Z5737,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u110 Z2173 110),Z3386⟩,⟨⟨(R Z650 u69 69),(R (R Z5250 u36 36) u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u84 Z1437 84),Z5869,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u126 (R u110 Z2390 110) 126),(R (R Z4002 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4567,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z845 65),Z5416,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z7118 u28 28),Z1757,Z1757⟩,(R u119 Z2658 119)⟩,⟨⟨(R u71 Z366 71),(R (R Z4841 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1058,(R (R Z5664 u36 36) u100 100),Z1058,Z1058⟩,⟨(R u71 Z2012 71),Z7549,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z553,(R (R Z4996 u36 36) u100 100),Z553,Z553⟩,⟨(R u84 Z1226 84),Z5771,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u107 Z2230 107),Z3488⟩,⟨⟨(R u110 Z685 110),Z5276,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6839 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u107 Z2434 107),Z4115⟩⟩,⟨⟨⟨Z285,Z4659,Z285,Z285⟩,⟨(R u84 Z891 84),Z5564,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1814 u100 100),Z7182,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u65 Z427 65),Z4863,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1103,(R (R Z5688 u36 36) u100 100),Z1103,Z1103⟩,⟨Z2070,Z7776,Z2070,Z2070⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨Z582,Z5037,Z582,Z582⟩,⟨(R Z1282 u91 91),Z5817,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R Z2267 u36 36) u43 43),Z3548⟩,⟨⟨(R u7 Z725 7),Z5338,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1589,Z6894,Z1589,Z1589⟩,(R u110 Z2482 110),Z4306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29827 ok29827)
