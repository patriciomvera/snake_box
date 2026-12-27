import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s33596 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5100470283) (lf 999889283538468900) (lf 90117)) (node (lf 15235080355) (lf 11544002636) (lf 15235080355) (lf 15235080355)) (node (lf 62127843418129) (lf 1117024661869101168) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507191877809) (lf 6125057697579801018376) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9195012228) (lf 11543543815) (lf 1044943977012838448) (lf 9195012228)) (node (lf 3288719403) (lf 119858310889512) (lf 3288719403) (lf 3288719403)) (node (lf 1794139) (lf 9150593986731289870426) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640414) (lf 7305577262904345001996) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11879587985) (lf 1080987064931844192) (lf 11879587985) (lf 11879587985)) (node (lf 136902151184567) (lf 100067101671478) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890961617) (lf 1103503964429336596) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162411) (lf 7231871355800711905300) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397525) (lf 12885590040) (lf 88521223397525) (lf 88521223397525)) (node (lf 5973352519) (lf 100061195894838) (lf 5973352519) (lf 5973352519)) (node (lf 1630363545428901930) (lf 1103500669115629636) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375461) (lf 828753601236353050) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204359) (lf 128649974185995) (lf 1044957170347261988) (lf 1204359)) (node (lf 56628540153895) (lf 12886179916) (lf 56628540153895) (lf 56628540153895)) (node (lf 5704933395) (lf 1053965465221333068) (lf 5704933395) (lf 5704933395)) (node (lf 1666396739890462770) (lf 7231916385199915925512) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 86321394720901) (lf 1144014369366392843) (lf 127556637884486) (lf 86321394720901)) (node (lf 1071953480082866342) (lf 12885721128) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 999920078253867162) (lf 9150621011627589025888) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3514795) (lf 7305649320498383061004) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 1117019160754192486) (lf 14161240211) (lf 14161240211)) (node (lf 1432213954964602910) (lf 119858310889548) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15772475619) (lf 1103473178908606496) (lf 15772475619) (lf 15772475619)) (node (lf 3162431) (lf 972858889278570516) (lf 3162431) (lf 3162431))) (node (node (lf 2214846491) (lf 136347495530520) (lf 2214846491) (lf 2214846491)) (node (lf 120410416439491) (lf 1144014369366769718) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177963) (lf 134705745428568) (lf 16175177963) (lf 16175177963)) (node (lf 3260783) (lf 7305658338692754096160) (lf 3260783) (lf 3260783)))) (node (node (node (lf 2483134469) (lf 10469801991) (lf 127555698212902) (lf 2483134469)) (node (lf 1333091880732508196) (lf 136349911810124) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14564352199) (lf 1117024657037197388) (lf 14564352199) (lf 14564352199)) (node (lf 8121147447) (lf 972852292208803848) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 6711509003) (lf 7674737355146901635140) (lf 1187975)) (node (lf 1080969475564880044) (lf 6711574568) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101321435) (lf 1144050653250650212) (lf 15101321435) (lf 15101321435)) (node (lf 3244303) (lf 7969876222341210996748) (lf 3244303) (lf 3244303))) (node (node (lf 10256524826167014998022) (lf 10469802008) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14161584323) (lf 119858310971482) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643271) (lf 1103489671985922086) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490121) (lf 828750302432985110) (lf 3490121) (lf 3490121))) (node (node (lf 1318945) (lf 123152013983768) (lf 1318945) (lf 1318945)) (node (lf 1495237412451287052) (lf 119859653066836) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361578709332299202606) (lf 828743704423596040) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3408249) (lf 7674728328156437577760) (lf 3408249) (lf 3408249)))) (node (node (node (lf 188423) (lf 123154631229480) (lf 7674728333653995716650) (lf 188423)) (node (lf 97318390292645) (lf 1144037461124431968) (lf 97318390292645) (lf 97318390292645)) (node (lf 1108004269683425430) (lf 128649974808660) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 25233924214) (lf 7969930263337716285448) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214731789) (lf 128649974677515) (lf 8781587036667273412678) (lf 2214731789)) (node (lf 30239992635415) (lf 1144037459110920232) (lf 30239992635415) (lf 30239992635415)) (node (lf 9371954918371161129118) (lf 1103490769484300296) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277083) (lf 7231844334202947633172) (lf 3277083) (lf 3277083))) (node (node (lf 48929945329673) (lf 139646432772120) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042021381) (lf 139649520484452) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076843046387410583718) (lf 1103512762401538096) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359067) (lf 936849887629803542) (lf 3359067) (lf 3359067))) (node (node (lf 1008911880453079196) (lf 1144046255204073496) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16040730831) (lf 1035951072483262560) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452463) (lf 7231799291609604079624) (lf 140203773452463) (lf 140203773452463)) (node (lf 100064618266635) (lf 1044926384021225508) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 155659) (lf 119855827861528) (lf 7969876235535350530084) (lf 155659)) (node (lf 1351717) (lf 126455381196902) (lf 1351717) (lf 1351717)) (node (lf 101553901350691461298487312) (lf 6711574604) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132506789224625) (lf 7674584199774221926408) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 106507) (lf 128654404042759) (lf 114361557975102) (lf 106507)) (node (lf 3154468903) (lf 128654404042792) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224209946) (lf 1080983764853358682) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140204243271902) (lf 8191020978444014092300) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1204243) (lf 126450683117579) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 1144014372453990454) (lf 16644513974) (lf 16644513974)) (node (lf 1013431976714764496) (lf 1103478675795738646) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326251) (lf 1044926382947483668) (lf 3326251) (lf 3326251))) (node (node (lf 121506572230805) (lf 126456722931736) (lf 121506572230805) (lf 121506572230805)) (node (lf 5436383241) (lf 1144014369366573110) (lf 5436383241) (lf 5436383241)) (node (lf 131407546245291) (lf 1103496271203270726) (lf 131407546245291) (lf 131407546245291)) (node (lf 3506533) (lf 891813891624452122) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335435) (lf 136347495104523) (lf 828759099599880230) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 12886179940) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569923) (lf 126450683117644) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 1044931879700398088) (lf 2007219) (lf 2007219))) (node (node (lf 6346382602072256233604) (lf 119859653066763) (lf 999913478834339920) (lf 6346382602072256233604)) (node (lf 1369121227842846736) (lf 136352327729192) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101305051) (lf 9150666047623862812768) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 828753600296828940) (lf 3211529) (lf 3211529))) (node (node (lf 5704425491) (lf 1144042956669141003) (lf 5704425491) (lf 5704425491)) (node (lf 12953518256) (lf 128654404042828) (lf 12953518256) (lf 12953518256)) (node (lf 15772442787) (lf 1103490771094913056) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 7969876226739257507860) (lf 3309887) (lf 3309887))) (node (node (lf 2080595991) (lf 6711574552) (lf 2080595991) (lf 2080595991)) (node (lf 981897982089117834) (lf 9371999931821271629878) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 134706148212846) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 7231916398394055458848) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000343173) (lf 136349911810059) (lf 7969876236634862157862) (lf 10000343173)) (node (lf 1400875) (lf 10469802068) (lf 1400875) (lf 1400875)) (node (lf 14967054487) (lf 1035947767908483156) (lf 14967054487) (lf 14967054487)) (node (lf 17114800375) (lf 7674728314962298044424) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302667) (lf 139646433067019) (lf 7674755369545411149892) (lf 1302667)) (node (lf 1466419) (lf 136347495596072) (lf 1466419) (lf 1466419)) (node (lf 15101321423) (lf 9372063008604333998182) (lf 15101321423) (lf 15101321423)) (node (lf 3195157) (lf 8781559983183671934988) (lf 3195157) (lf 3195157))) (node (node (lf 100615985488019) (lf 136349911810072) (lf 100615985488019) (lf 100615985488019)) (node (lf 15235342531) (lf 1117012565899018330) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 1103503965637296166) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375437) (lf 828752501456273430) (lf 3375437) (lf 3375437))) (node (node (lf 1297089471455674384) (lf 1117015860944044056) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 5436465223) (lf 128655746220116) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090831) (lf 7453151213295266594824) (lf 132507192090831) (lf 132507192090831)) (node (lf 3506553) (lf 7674737335355692335136) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1237127) (lf 131948911853575) (lf 882806693846089776) (lf 1237127)) (node (lf 130303739125925) (lf 136349911810148) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510288981) (lf 1053968763756265556) (lf 6510288981) (lf 6510288981)) (node (lf 136905775325369) (lf 1044953869933281288) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473609) (lf 1008926169741606923) (lf 1071984268622544976) (lf 3288473609)) (node (lf 101717107957927) (lf 139646433263656) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332689952801) (lf 1103503963624030216) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 6125057704176870785044) (lf 3277089) (lf 3277089))) (node (node (lf 1269787) (lf 119858310889496) (lf 1269787) (lf 1269787)) (node (lf 13222035588) (lf 1117021361992040554) (lf 13222035588) (lf 13222035588)) (node (lf 136355549880550) (lf 134704134553680) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490139) (lf 972859988790198294) (lf 3490139) (lf 3490139))) (node (node (lf 2617548835) (lf 12886179880) (lf 2617548835) (lf 2617548835)) (node (lf 14966972615) (lf 1144037463540351072) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762365821102) (lf 1044917586049024008) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 10470088728) (lf 7305703376888051138596) (lf 10470088728) (lf 10470088728))))) (node (node (node (node (lf 548883) (lf 123154631229464) (lf 7969885242734605287460) (lf 548883)) (node (lf 6778298373) (lf 105565331357750) (lf 6778298373) (lf 6778298373)) (node (lf 123159329751184) (lf 136347495596108) (lf 123159329751184) (lf 123159329751184)) (node (lf 1085498367650955440) (lf 828753600028393480) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1155211) (lf 136350985551883) (lf 972885284000301124) (lf 1155211)) (node (lf 7449468967) (lf 105565330522152) (lf 7449468967) (lf 7449468967)) (node (lf 122610379350171) (lf 9150639022727563657306) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162371) (lf 6272586616372495335436) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 136348770959460) (lf 10134659219) (lf 10134659219)) (node (lf 1458346) (lf 123158188621920) (lf 1458346) (lf 1458346)) (node (lf 1013430876934635680) (lf 1103490770423824406) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309873) (lf 7969786154746709934100) (lf 3309873) (lf 3309873))) (node (node (lf 121506840682637) (lf 139650862661656) (lf 121506840682637) (lf 121506840682637)) (node (lf 1477224662940811272) (lf 1144014369366638646) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 131407411962027) (lf 1103512763877933126) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424615) (lf 738678303980027936) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597603) (lf 11544002571) (lf 1044931881713664038) (lf 1597603)) (node (lf 1035923583015338118) (lf 136352328024184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734814781461) (lf 139646433263692) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 909828288926007304) (lf 1859795) (lf 1859795))) (node (node (lf 774704907278172292) (lf 128655746220043) (lf 972885277557686334) (lf 774704907278172292)) (node (lf 106114751783085) (lf 123151745384488) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 1080990361923141732) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 1044931879968833548) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 10469310488) (lf 85771907383428) (lf 85771907383428)) (node (lf 1597507) (lf 123156845822036) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 134702523777060) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 7969885233938512265236) (lf 3211591) (lf 3211591))) (node (node (lf 6375596055) (lf 136347495596056) (lf 6375596055) (lf 6375596055)) (node (lf 8634058124478159274122) (lf 119859653066828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929839) (lf 7305541231908302716936) (lf 62129856929839) (lf 62129856929839)) (node (lf 3482023) (lf 1044931881311010848) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 100064618266664) (lf 7969885243834116915238) (lf 11074117765)) (node (lf 11745468587) (lf 136349911810132) (lf 11745468587) (lf 11745468587)) (node (lf 14967005383) (lf 1144034160575987796) (lf 14967005383) (lf 14967005383)) (node (lf 17114783975) (lf 8781532959386884407304) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433735) (lf 123154362794068) (lf 1044949475913236548) (lf 1433735)) (node (lf 12282388627) (lf 1053962166686400552) (lf 12282388627) (lf 12282388627)) (node (lf 140202833862815) (lf 1103463281693196296) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 6493929535256949604372) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768341) (lf 5100601368) (lf 18143619768341) (lf 18143619768341)) (node (lf 6778560579) (lf 1053965469650600032) (lf 6778560579) (lf 6778560579)) (node (lf 131407143526567) (lf 1103512761998884906) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 7305658333195195957270) (lf 3490125) (lf 3490125))) (node (node (lf 123705863954589) (lf 131948912345112) (lf 123705863954589) (lf 123705863954589)) (node (lf 6375989323) (lf 1008926176184107098) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735759) (lf 1044916486537379848) (lf 140203907735759) (lf 140203907735759)) (node (lf 3416479) (lf 828753601907441700) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2751537157) (lf 139646432772107) (lf 127555698294832) (lf 2751537157)) (node (lf 130304007577741) (lf 1117021360918298730) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973385241) (lf 1080992560946430036) (lf 5973385241) (lf 5973385241)) (node (lf 1121531563521802424) (lf 5903624713299868942348) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5436219409) (lf 1053962166686400523) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669463) (lf 1144042956669141032) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457250336) (lf 1103492968776024076) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 7231862348601457147924) (lf 3227943) (lf 3227943))) (node (node (lf 120407194837147) (lf 131952938975256) (lf 120407194837147) (lf 120407194837147)) (node (lf 12027736546106338197510) (lf 1144050656337707128) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355549880550) (lf 134706147819630) (lf 136355549880550) (lf 136355549880550)) (node (lf 3318163) (lf 1044942875756363798) (lf 3318163) (lf 3318163))) (node (node (lf 6644097059) (lf 123155772080168) (lf 6644097059) (lf 6644097059)) (node (lf 53331750412365) (lf 136352327729252) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 6051252706886319079432) (lf 62129856716849) (lf 62129856716849)) (node (lf 2684551179) (lf 882806693040783396) (lf 2684551179) (lf 2684551179))))) (node (node (node (node (lf 1138821) (lf 9328951320) (lf 8781559996377811468324) (lf 1138821)) (node (lf 11074289796) (lf 100066027929654) (lf 11074289796) (lf 11074289796)) (node (lf 131956429430928) (lf 1053962166686400588) (lf 131956429430928) (lf 131956429430928)) (node (lf 974899) (lf 7969741112153366380552) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 105565330522123) (lf 909835988728627270) (lf 1155085)) (node (lf 16040468655) (lf 12885524520) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066907) (lf 1080987063388242016) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 7453205258689818394636) (lf 3293443) (lf 3293443))) (node (node (lf 10403111059) (lf 1053968763756265483) (lf 10403111059) (lf 10403111059)) (node (lf 11946770586) (lf 131954281644144) (lf 11946770586) (lf 11946770586)) (node (lf 6778806339) (lf 134705744887830) (lf 6778806339) (lf 6778806339)) (node (lf 3506485) (lf 936849887495585812) (lf 3506485) (lf 3506485))) (node (node (lf 990879889489084556) (lf 6711509016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 58829040083011) (lf 9371954895824997842998) (lf 58829040083011) (lf 58829040083011)) (node (lf 1071986469458690218) (lf 1103500669920936016) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3441003) (lf 1044925284241145888) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409359877) (lf 10469670923) (lf 909828290939273254) (lf 1409359877)) (node (lf 26940786663461) (lf 10469802060) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544182333624451366932) (lf 1144040757645852748) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2040053) (lf 127555697967112) (lf 2040053) (lf 2040053))) (node (node (lf 647199) (lf 9060384844) (lf 972886377069330494) (lf 647199)) (node (lf 132504104607917) (lf 136347495530536) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825364451359) (lf 1117021358502264932) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293453) (lf 127555697999884) (lf 3293453) (lf 3293453))) (node (node (lf 85771907383428) (lf 10469605400) (lf 85771907383428) (lf 85771907383428)) (node (lf 5570617411) (lf 131952938975316) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 1103503965503078436) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 7969930269934786052116) (lf 3342663) (lf 3342663))) (node (node (lf 14966595743) (lf 1053962166686400536) (lf 14966595743) (lf 14966595743)) (node (lf 44535388872717) (lf 128655746220108) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 5903624711100845686792) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473779) (lf 972878685319921696) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221798021) (lf 5100601355) (lf 8781587019075087368230) (lf 13221798021)) (node (lf 15772000427) (lf 1117012564825276506) (lf 15772000427) (lf 15772000427)) (node (lf 14966907031) (lf 1080987063388209236) (lf 14966907031) (lf 14966907031)) (node (lf 16577781943) (lf 8191246156226359771144) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695919) (lf 6711574539) (lf 8781623064364780814404) (lf 1695919)) (node (lf 417813) (lf 123152013983784) (lf 417813) (lf 417813)) (node (lf 140202699612367) (lf 1103473177297993736) (lf 140202699612367) (lf 140202699612367)) (node (lf 3424537) (lf 7969669061156398088212) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233367) (lf 6711214104) (lf 48930482233367) (lf 48930482233367)) (node (lf 6778691653) (lf 126455380754532) (lf 6778691653) (lf 6778691653)) (node (lf 135805189808295) (lf 1103496269726875696) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424597) (lf 7969786155846221561878) (lf 3424597) (lf 3424597))) (node (node (lf 123708011454621) (lf 1117019159478976536) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449862223) (lf 1080983770222166106) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 6124994647185017716744) (lf 131407411994799) (lf 131407411994799)) (node (lf 3441023) (lf 7453232293481722200100) (lf 3441023) (lf 3441023)))) (node (node (node (lf 79790579942186610048679940) (lf 11543412747) (lf 7969876242132420296752) (lf 79790579942186610048679940)) (node (lf 1062946280693907596) (lf 100067101294632) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769369) (lf 1144046255204073556) (lf 66526963769369) (lf 66526963769369)) (node (lf 1941725) (lf 6493920523659648335884) (lf 1941725) (lf 1941725))) (node (node (lf 14026940557) (lf 123152013983755) (lf 14026940557) (lf 14026940557)) (node (lf 1107986675685277862) (lf 100067101474870) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123710025212065) (lf 134702523645972) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375401) (lf 1044925283435839508) (lf 3375401) (lf 3375401))) (node (node (lf 10671579283) (lf 100061195714584) (lf 10671579283) (lf 10671579283)) (node (lf 1035941177349128326) (lf 1053947878135644214) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 16443572286) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440993) (lf 1044943975268007958) (lf 3440993) (lf 3440993))) (node (node (lf 12013838499) (lf 136349911810088) (lf 12013838499) (lf 12013838499)) (node (lf 6510223437) (lf 1117019164310962278) (lf 6510223437) (lf 6510223437)) (node (lf 132507192107241) (lf 7674566185375712411656) (lf 132507192107241) (lf 132507192107241)) (node (lf 12885098503) (lf 999900283352629284) (lf 12885098503) (lf 12885098503)))))) (node (node (node (node (node (lf 155653) (lf 9328754712) (lf 1071946878650138660) (lf 155653)) (node (lf 12013887651) (lf 11544002644) (lf 12013887651) (lf 12013887651)) (node (lf 7584096337) (lf 1144050657679884408) (lf 7584096337) (lf 7584096337)) (node (lf 132507057856721) (lf 828752500516749320) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9664798854) (lf 11543543819) (lf 1044949474571059248) (lf 9664798854)) (node (lf 3288719399) (lf 123156845821992) (lf 3288719399) (lf 3288719399)) (node (lf 52232909840411) (lf 9371954915616207143002) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884563640382) (lf 7453151215494289850380) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14027071633) (lf 1117015861950873696) (lf 14027071633) (lf 14027071633)) (node (lf 12886417590) (lf 1035927981396901942) (lf 12886417590) (lf 12886417590)) (node (lf 123709890961569) (lf 134705744871444) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195179) (lf 7305658332095684329492) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397517) (lf 119859653066776) (lf 88521223397517) (lf 88521223397517)) (node (lf 5436399625) (lf 1008906378532192310) (lf 5436399625) (lf 5436399625)) (node (lf 1630361895557480490) (lf 1103503967650562116) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391845) (lf 7453250302382673575962) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335431) (lf 131950455947288) (lf 8781650068370359042084) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 12886179924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1794259) (lf 1080987063388209228) (lf 1794259) (lf 1794259)) (node (lf 2023669) (lf 7305703361494888349704) (lf 2023669) (lf 2023669))) (node (node (lf 95117487743109) (lf 12885524491) (lf 1071965575314260038) (lf 95117487743109)) (node (lf 1450033) (lf 126456722931752) (lf 1450033) (lf 1450033)) (node (lf 999920078253801626) (lf 9371981940512506298464) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 7674584201973245181964) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 1144040757645852683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732696719070564040734) (lf 123156845822028) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504007363) (lf 1103478676466827296) (lf 15504007363) (lf 15504007363)) (node (lf 3211583) (lf 127553281441812) (lf 3211583) (lf 3211583))) (node (node (lf 2214846487) (lf 139646433067032) (lf 2214846487) (lf 2214846487)) (node (lf 129206509461699) (lf 9150620988537844842550) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726061) (lf 1103512765085892696) (lf 15906726061) (lf 15906726061)) (node (lf 3285391) (lf 7969741125347505913888) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 10469801995) (lf 1071957877524906022) (lf 4630618117)) (node (lf 1333088032240467976) (lf 139648446742604) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14564352151) (lf 1144046255204073548) (lf 14564352151) (lf 14564352151)) (node (lf 8523800679) (lf 127552476135432) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302673) (lf 126450682920971) (lf 7969885260326791331908) (lf 1302673)) (node (lf 1080961229026328720) (lf 126450682986536) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123710025195727) (lf 9150639029324633423974) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 7674755338759085572108) (lf 3260687) (lf 3260687))) (node (node (lf 10256632912558071889926) (lf 126454307012632) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 15235326147) (lf 1035947772606201946) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 1103490771497566246) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162443) (lf 7305631311597431685142) (lf 3162443) (lf 3162443))) (node (node (lf 53328528744465) (lf 1035951066443415576) (lf 53328528744465) (lf 53328528744465)) (node (lf 1495239061920055308) (lf 123158187999316) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110621361574202983892762670) (lf 666607515802435592) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3424633) (lf 7969876233336327274528) (lf 3424633) (lf 3424633)))) (node (node (node (lf 319495) (lf 6711214087) (lf 7969876238833885413418) (lf 319495)) (node (lf 97318390292621) (lf 126454307012708) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568620961942) (lf 131948912345172) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 206716307161176) (lf 8191291192222633558024) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288473613) (lf 136347495596043) (lf 1044953874094030918) (lf 3288473613)) (node (lf 34638307581975) (lf 128649974808616) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 1103492968507588616) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 7305631310497920057364) (lf 3178785) (lf 3178785))) (node (node (lf 48930482233353) (lf 12886310936) (lf 48930482233353) (lf 48930482233353)) (node (lf 1614018) (lf 1053968768185483366) (lf 1614018) (lf 1614018)) (node (lf 9076870068535266164902) (lf 16443179070) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391835) (lf 972878684648833046) (lf 3391835) (lf 3391835))) (node (node (lf 1008911880453079184) (lf 1144050653250650136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893198023) (lf 1053965470992777312) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762366017742) (lf 7305586267904576503816) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 9060319243) (lf 8781397866791225835556) (lf 9060319243) (lf 9060319243))))) (node (node (node (node (lf 286731) (lf 119852807421963) (lf 1044942876695887908) (lf 286731)) (node (lf 2751766563) (lf 128654404452458) (lf 2751766563) (lf 2751766563)) (node (lf 132506252353743) (lf 126450682986572) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587536) (lf 7969732104954111623176) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 221195) (lf 128654404042763) (lf 891820490707484740) (lf 221195)) (node (lf 4228243499) (lf 131952938975272) (lf 4228243499) (lf 4228243499)) (node (lf 1558295504352788506) (lf 1117012562409193562) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17114775790) (lf 1044916486805815308) (lf 17114775790) (lf 17114775790))) (node (node (lf 1543675923) (lf 128649974808587) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 12886310988) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976714764448) (lf 134702523662358) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178801) (lf 7231916391796985692180) (lf 3178801) (lf 3178801))) (node (node (lf 121506572230797) (lf 128655746220056) (lf 121506572230797) (lf 121506572230797)) (node (lf 5973254153) (lf 981884780365381686) (lf 5973254153) (lf 5973254153)) (node (lf 130307900334251) (lf 1103500669249847366) (lf 130307900334251) (lf 130307900334251)) (node (lf 3539301) (lf 7305793443383040573466) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597579) (lf 136348770959384) (lf 7231916401692590342182) (lf 1597579)) (node (lf 127005875298467) (lf 126456723374182) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569875) (lf 128649974808652) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 101164197068808) (lf 2023651) (lf 2023651))) (node (node (lf 702640716170477700) (lf 123158187999243) (lf 127557845844056) (lf 702640716170477700)) (node (lf 11216124826914795094032) (lf 139650862661672) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832853149) (lf 9372026976508780085344) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 7453232280287582666764) (lf 3227913) (lf 3227913))) (node (node (lf 5704458261) (lf 1117024657037197323) (lf 5704458261) (lf 5704458261)) (node (lf 12953518240) (lf 136350985551948) (lf 12953518240) (lf 12953518240)) (node (lf 1053968771877191842) (lf 1103500666699710496) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3326271) (lf 8191237155624174780436) (lf 3326271) (lf 3326271))) (node (node (lf 4228112411) (lf 126450682986520) (lf 4228112411) (lf 4228112411)) (node (lf 1053955576127045770) (lf 9150666024534118629430) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856929895) (lf 5460866824533992112136) (lf 62129856929895) (lf 62129856929895)) (node (lf 3408241) (lf 7305703374689027883040) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074084997) (lf 136349911965816) (lf 8191237165519779430438) (lf 11074084997)) (node (lf 1342097980609806346) (lf 126454307012692) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16577667271) (lf 1053962166686400596) (lf 16577667271) (lf 16577667271)) (node (lf 16712130791) (lf 7969876220142187741192) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 119852807913483) (lf 7969903274725300846660) (lf 1433739)) (node (lf 450611) (lf 139646433132584) (lf 450611) (lf 450611)) (node (lf 17114603743) (lf 9150666053121420951658) (lf 17114603743) (lf 17114603743)) (node (lf 3227925) (lf 5903633724897170210836) (lf 3227925) (lf 3227925))) (node (node (lf 12282159251) (lf 139648446742552) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 1144034163663290458) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 134705745018918) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391821) (lf 7969732112650693017622) (lf 3391821) (lf 3391821))) (node (node (lf 10625756950164884619280) (lf 1144037459110920216) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6376005711) (lf 131954281152596) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090799) (lf 7674512142180183867400) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539321) (lf 7969885240535582031904) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1368199) (lf 131950724382760) (lf 891813893100847152) (lf 1368199)) (node (lf 130303739125901) (lf 139648446742628) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769429) (lf 1080990361923141716) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904835801273) (lf 1044957168468213768) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5435957257) (lf 119853479051275) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 1117019159478976552) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287299617) (lf 134705744773128) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359011) (lf 6493992585651732906004) (lf 3359011) (lf 3359011))) (node (node (lf 1270031589404983306) (lf 123156845821976) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 13222035588) (lf 1144042959756312682) (lf 13222035588) (lf 13222035588)) (node (lf 136355549880550) (lf 134704671424600) (lf 136355549880550) (lf 136355549880550)) (node (lf 3162463) (lf 7305793441184017317910) (lf 3162463) (lf 3162463))) (node (node (lf 2885984291) (lf 10469605416) (lf 2885984291) (lf 2885984291)) (node (lf 16040714439) (lf 126456722931812) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762097385646) (lf 828747002958528520) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 10469179403) (lf 7969786163542802956324) (lf 10469179403) (lf 10469179403))))) (node (node (node (node (lf 548899) (lf 6711083015) (lf 8191246171619522560036) (lf 548899)) (node (lf 94569074278532) (lf 100066027733046) (lf 94569074278532) (lf 94569074278532)) (node (lf 131955422773392) (lf 139646433132620) (lf 131955422773392) (lf 131955422773392)) (node (lf 1085497268139327664) (lf 7231871349203642138632) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1269899) (lf 136350985707640) (lf 999906881764573252) (lf 1269899)) (node (lf 7449600047) (lf 100061195714600) (lf 7449600047) (lf 7449600047)) (node (lf 121510733439179) (lf 9150666044325327929434) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 7453178237092054122508) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 139646433263623) (lf 10403094675) (lf 10403094675)) (node (lf 1458330) (lf 12886311012) (lf 1458330) (lf 1458330)) (node (lf 1859683) (lf 1103496267982045206) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 1044931880505704468) (lf 3375413) (lf 3375413))) (node (node (lf 121506572181645) (lf 5637767192) (lf 121506572181645) (lf 121506572181645)) (node (lf 1477229061658427400) (lf 8265123229802647207990) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 131407411765419) (lf 1103500669518282826) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457383) (lf 7305649331493499338784) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7158066364012550996100) (lf 12886179851) (lf 101166210334758) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 139650862907518) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933972254741) (lf 1053968763756265548) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 936849886690279432) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 131954281152523) (lf 999906875724562494) (lf 253969)) (node (lf 132503030849709) (lf 6711509032) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701915) (lf 1117019159478976612) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 882806691430170636) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 11544002584) (lf 85771907383428) (lf 85771907383428)) (node (lf 4765294659) (lf 11543543892) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 134701180764196) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 8191246162823429537812) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 139646433132568) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921925) (lf 123158187999308) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 7674476113383164837896) (lf 69826572574823) (lf 69826572574823)) (node (lf 3359091) (lf 882806692772347936) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221601413) (lf 100059182333963) (lf 1044943976341749798) (lf 13221601413)) (node (lf 129204361732267) (lf 139648446742612) (lf 129204361732267) (lf 129204361732267)) (node (lf 14967005335) (lf 123152013983828) (lf 14967005335) (lf 14967005335)) (node (lf 2089207) (lf 7453376393276635529224) (lf 2089207) (lf 2089207))) (node (node (lf 1695879) (lf 123151745449995) (lf 8781587035567761784900) (lf 1695879)) (node (lf 1466531) (lf 1080983764853276712) (lf 1466531) (lf 1466531)) (node (lf 14967070927) (lf 1103464381204840456) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 828744804740546580) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 5637472280) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412128323) (lf 1080987067414872160) (lf 46734412128323) (lf 46734412128323)) (node (lf 127008828350631) (lf 134702523875376) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 7969741119849947774998) (lf 3342673) (lf 3342673))) (node (node (lf 123708011454623) (lf 136347495727128) (lf 123708011454623) (lf 123708011454623)) (node (lf 7449731147) (lf 119859653148762) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735727) (lf 8781316786604770230280) (lf 140203907735727) (lf 140203907735727)) (node (lf 3359103) (lf 747687702258040868) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1677860873) (lf 12886310923) (lf 1071957878195994672) (lf 1677860873)) (node (lf 130303739076749) (lf 1144042958682570858) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426865689) (lf 1117021358502264916) (lf 66526426865689) (lf 66526426865689)) (node (lf 1121530463204868280) (lf 6051198665889813790732) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 9731940489) (lf 1117012562409111563) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 1117024657037197352) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401054597152) (lf 134705744805900) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260711) (lf 7453223277486374420500) (lf 3260711) (lf 3260711))) (node (node (lf 10537361555) (lf 136350985551896) (lf 10537361555) (lf 10537361555)) (node (lf 13893165251) (lf 105565330767926) (lf 13893165251) (lf 13893165251)) (node (lf 16644964585) (lf 134703328297022) (lf 16644964585) (lf 16644964585)) (node (lf 3342687) (lf 7674737329858134196246) (lf 3342687) (lf 3342687))) (node (node (lf 87650737709102135901454371) (lf 10469802024) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 62127843434573) (lf 139650862661732) (lf 62127843434573) (lf 62127843434573)) (node (lf 202317723713616) (lf 828750301493461000) (lf 202317723713616) (lf 202317723713616)) (node (lf 9328459800) (lf 891813892295540772) (lf 9328459800) (lf 9328459800))))) (node (node (node (node (lf 1204357) (lf 126452897726488) (lf 7969930278730879074340) (lf 1204357)) (node (lf 94569074278532) (lf 1080963976596946998) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 1117012562409111628) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 1044926382142177288) (lf 811091) (lf 811091))) (node (node (lf 1206973497100812292) (lf 981884780365135883) (lf 936857586492899398) (lf 1206973497100812292)) (node (lf 11745452199) (lf 12885590056) (lf 11745452199) (lf 11745452199)) (node (lf 122610245001371) (lf 1117015860944076896) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 6125057699778824273932) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 1080990361923141643) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672815) (lf 136352328155256) (lf 69823216672815) (lf 69823216672815)) (node (lf 6778806307) (lf 1103512760656707606) (lf 6778806307) (lf 6778806307)) (node (lf 3522869) (lf 999900282278887444) (lf 3522869) (lf 3522869))) (node (node (lf 990878240020267148) (lf 126450682920984) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979623499) (lf 1053942375477182518) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458493610) (lf 1103503968455868496) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3457387) (lf 8781388857392947822624) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483101701) (lf 10470121556) (lf 936849888703545382) (lf 2483101701)) (node (lf 22542605918217) (lf 126454307012684) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531270608053633044) (lf 1080992560946430028) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023543) (lf 1071957875511640072) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 5637767179) (lf 127556636950590) (lf 647215)) (node (lf 132503030833297) (lf 139646433067048) (lf 132503030833297) (lf 132503030833297)) (node (lf 12913153249393756454942) (lf 1144042956669141092) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326221) (lf 909804095509348364) (lf 3326221) (lf 3326221))) (node (node (lf 10470203524) (lf 10469670936) (lf 10470203524) (lf 10470203524)) (node (lf 6644359235) (lf 136350985551956) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219110) (lf 134705745002532) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408201) (lf 1044949472692011028) (lf 3408201) (lf 3408201))) (node (node (lf 10671579287) (lf 1080983764853276696) (lf 10671579287) (lf 10671579287)) (node (lf 1495239061920104516) (lf 131954281152588) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826438291535) (lf 6051198663690790535176) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506547) (lf 1071957877122252832) (lf 3506547) (lf 3506547)))) (node (node (node (lf 7231862348606289805445) (lf 9060384808) (lf 1044957170481479718) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 123155772112992) (lf 15772016811) (lf 15772016811)) (node (lf 1108007568621060294) (lf 1117015860944044116) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2023607) (lf 1044943974328483848) (lf 2023607) (lf 2023607))) (node (node (lf 7600842271574581133446) (lf 9328951380) (lf 7674755370644922777670) (lf 7600842271574581133446)) (node (lf 303125) (lf 1053965465221333032) (lf 303125) (lf 303125)) (node (lf 140202699612319) (lf 1103478674856214536) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522841) (lf 1044917586854330388) (lf 3522841) (lf 3522841))) (node (node (lf 48929945346057) (lf 128649974317080) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042086981) (lf 128654404042852) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 1103500667773452336) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473749) (lf 1044931880639922198) (lf 3473749) (lf 3473749))) (node (node (lf 123708011454609) (lf 1144040757645852696) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027448523) (lf 1117012567241195610) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485263) (lf 6493929528659879837704) (lf 140203773485263) (lf 140203773485263)) (node (lf 3473791) (lf 7674593222366639472676) (lf 3473791) (lf 3473791)))) (node (node (node (lf 79174032212100) (lf 119858311258202) (lf 1044942877501194288) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 12886310952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120901657) (lf 1144050653250650196) (lf 8120901657) (lf 8120901657)) (node (lf 16376496348) (lf 828743704692031500) (lf 16376496348) (lf 16376496348))) (node (node (lf 10805715081) (lf 1035951068658057312) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685277846) (lf 100067101540406) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123710025179345) (lf 134700107022356) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408169) (lf 8781388850795878055956) (lf 3408169) (lf 3408169))) (node (node (lf 14698143899) (lf 100062269456408) (lf 14698143899) (lf 14698143899)) (node (lf 5436399685) (lf 1080969475899916342) (lf 5436399685) (lf 5436399685)) (node (lf 58830516477995) (lf 1103490773510832196) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473761) (lf 7674755344256643710998) (lf 3473761) (lf 3473761))) (node (node (lf 15235063971) (lf 139648446742568) (lf 15235063971) (lf 15235063971)) (node (lf 7583965261) (lf 1144040762075234406) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107185) (lf 7969714090555602108424) (lf 132507192107185) (lf 132507192107185)) (node (lf 12885098507) (lf 127555698196516) (lf 12885098507) (lf 12885098507)))))) (node (node (node (node (node (lf 286725) (lf 9060384792) (lf 7305793448880598712356) (lf 286725)) (node (lf 15235113123) (lf 119858311430234) (lf 15235113123) (lf 15235113123)) (node (lf 6510223377) (lf 119852807913548) (lf 6510223377) (lf 6510223377)) (node (lf 132507057856689) (lf 7231862342004387381256) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9664798852) (lf 126455380754443) (lf 107764488110142) (lf 9664798852)) (node (lf 4228259887) (lf 11543543848) (lf 4228259887) (lf 4228259887)) (node (lf 1558297154224275530) (lf 1035947767908565082) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1720444884563509310) (lf 7674512144379207122956) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14027202705) (lf 1117015860944044043) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 1053942379906416694) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890896033) (lf 1103512760522489876) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244331) (lf 7674593213570546450452) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682651) (lf 123158187999256) (lf 121506840682651) (lf 121506840682651)) (node (lf 5973270537) (lf 1080963973643862070) (lf 5973270537) (lf 5973270537)) (node (lf 13355938164155175485482) (lf 134705745264708) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424613) (lf 7674611231267590848538) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597575) (lf 136347495104519) (lf 1071984265669754916) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 119859653607514) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 1117015860944044108) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 7674638242969750470664) (lf 2007267) (lf 2007267))) (node (node (lf 95118293082253) (lf 12885590023) (lf 936859785516154954) (lf 95118293082253)) (node (lf 62125695688745) (lf 128655746220072) (lf 62125695688745) (lf 62125695688745)) (node (lf 990912328639266970) (lf 8855491120846208843872) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3383707) (lf 1044925282898968588) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 1080992560946429963) (lf 1220629) (lf 1220629)) (node (lf 11732696719070564040734) (lf 11543543884) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504007331) (lf 134702523744288) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 7305793440084505690132) (lf 3244351) (lf 3244351))) (node (node (lf 4228128799) (lf 119852807913496) (lf 4228128799) (lf 4228128799)) (node (lf 129207314800843) (lf 9371981917422762115126) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177901) (lf 134705745477726) (lf 16175177901) (lf 16175177901)) (node (lf 3309935) (lf 1044926383752790048) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630683653) (lf 126454307012619) (lf 7305793449980110340134) (lf 4630683653)) (node (lf 1333091880732508168) (lf 119857237147732) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14967054535) (lf 1144050653250650188) (lf 14967054535) (lf 14967054535)) (node (lf 8523800631) (lf 7305793433487435923464) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433745) (lf 128649974611979) (lf 1044943978355015748) (lf 1433745)) (node (lf 1080969475564880016) (lf 128649974677544) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 140202833862875) (lf 9371999958209550696550) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293455) (lf 7969903243938975268876) (lf 3293455) (lf 3293455))) (node (node (lf 10256632915856673923078) (lf 128653330300952) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 13624729795) (lf 1053962171115716698) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 1103496269055787046) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195211) (lf 7969714098252183502870) (lf 3195211) (lf 3195211))) (node (node (lf 1297054836638023696) (lf 1053965465221333016) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1695823) (lf 12885721172) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 7231790284410349322248) (lf 132507192090855) (lf 132507192090855)) (node (lf 3449251) (lf 8191237162221244547104) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 126453166161960) (lf 7674737340853250474026) (lf 581639)) (node (lf 130304007577771) (lf 128653330301028) (lf 130304007577771) (lf 130304007577771)) (node (lf 1108007568218308758) (lf 136347495727188) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 25233924184) (lf 1044949471886704648) (lf 25233924184) (lf 25233924184))) (node (node (lf 5435957261) (lf 139646433132555) (lf 1044953874765119568) (lf 5435957261)) (node (lf 65424633159703) (lf 131948912345128) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690018385) (lf 1103496267042521096) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211553) (lf 7969714097152671875092) (lf 3211553) (lf 3211553))) (node (node (lf 10330573015638421454868) (lf 11543347224) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 13222035588) (lf 1117019162968784998) (lf 13222035588) (lf 13222035588)) (node (lf 9076870067985174806694) (lf 134703329247300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 999900282413105174) (lf 3440987) (lf 3440987))) (node (node (lf 1008911880453062800) (lf 11544002600) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14966972619) (lf 1080987068757049440) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762366017710) (lf 7674521149379438624776) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 123154362793995) (lf 828759099465662500) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548875) (lf 123154362794008) (lf 7453376408669798318116) (lf 548875)) (node (lf 6778298403) (lf 136350985846904) (lf 6778298403) (lf 6778298403)) (node (lf 132506252353681) (lf 128649974677580) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 1044925282630533128) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 352267) (lf 128654404313194) (lf 909834889216999492) (lf 352267)) (node (lf 7449468971) (lf 136350985551912) (lf 7449468971) (lf 7449468971)) (node (lf 12765570287405265141786) (lf 1144034160576069722) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17114775774) (lf 8781316788803793485836) (lf 17114775774) (lf 17114775774))) (node (node (lf 1812111379) (lf 131948912345099) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 12886310996) (lf 16644571321) (lf 16644571321)) (node (lf 1013431976714698912) (lf 134700241240086) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211569) (lf 7305703368091958116372) (lf 3211569) (lf 3211569))) (node (node (lf 88521223348365) (lf 131954281152536) (lf 88521223348365) (lf 88521223348365)) (node (lf 5973352457) (lf 1008906378532257846) (lf 5973352457) (lf 5973352457)) (node (lf 130307900137643) (lf 1103503967784779846) (lf 130307900137643) (lf 130307900137643)) (node (lf 3359079) (lf 7674728324857902694426) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335443) (lf 139647037456408) (lf 7305703377987562766374) (lf 1335443)) (node (lf 127005875364007) (lf 128655746629738) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972369477) (lf 131948912345164) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 882806691161735176) (lf 2023635) (lf 2023635))) (node (node (lf 774698310208405636) (lf 12885721095) (lf 891820483057057854) (lf 774698310208405636)) (node (lf 1369155862660497424) (lf 5637767208) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 15101304989) (lf 9372063005305799114848) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 1044926382410612748) (lf 3260681) (lf 3260681))) (node (node (lf 5704425477) (lf 1144050653250650123) (lf 5704425477) (lf 5704425477)) (node (lf 12953452704) (lf 139649520484428) (lf 12953452704) (lf 12953452704)) (node (lf 195719848542276) (lf 1103503965234642976) (lf 195719848542276) (lf 195719848542276)) (node (lf 3350935) (lf 1044942875622146068) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 128649974677528) (lf 6375596059) (lf 6375596059)) (node (lf 1053962173398212746) (lf 9372062982216054931510) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826572574827) (lf 828739306377019400) (lf 69826572574827) (lf 69826572574827)) (node (lf 3441009) (lf 7674638256163890004000) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221568645) (lf 11543052295) (lf 1044942876830105638) (lf 13221568645)) (node (lf 10994736874783047434250) (lf 128653330301012) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14564253847) (lf 1080983764853276756) (lf 14564253847) (lf 14564253847)) (node (lf 2040055) (lf 8191237149027105013768) (lf 2040055) (lf 2040055))) (node (node (lf 1695883) (lf 119856096297044) (lf 7969930296323065118788) (lf 1695883)) (node (lf 1499315) (lf 1008926169741606952) (lf 1499315) (lf 1499315)) (node (lf 15101321375) (lf 9372063010803357253738) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 6051207677487115059220) (lf 3162391) (lf 3162391))) (node (node (lf 12282224791) (lf 11543052312) (lf 12282224791) (lf 12282224791)) (node (lf 15235375299) (lf 123156845854816) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288167) (lf 1103512761730449446) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440973) (lf 8191093041535610290198) (lf 3440973) (lf 3440973))) (node (node (lf 1297089471455625232) (lf 126450683117592) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7449747535) (lf 136352327729236) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735783) (lf 7969660047360073564168) (lf 140203907735783) (lf 140203907735783)) (node (lf 3187075) (lf 1044943975939096608) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 136348502523944) (lf 936849889374634032) (lf 1630343)) (node (lf 97318390243469) (lf 1053968767111741542) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332377) (lf 1117019159478976596) (lf 53332287332377) (lf 53332287332377)) (node (lf 1121531563521933528) (lf 5534689831825006821388) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3288604689) (lf 119856096378970) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 1080992560946429992) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457315920) (lf 1103512759717183496) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162407) (lf 828752501322055700) (lf 3162407) (lf 3162407))) (node (node (lf 10404368998033136959498) (lf 11543543832) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613956) (lf 1117024660526923888) (lf 1613956) (lf 1613956)) (node (lf 16108036326) (lf 134705074077790) (lf 16108036326) (lf 16108036326)) (node (lf 3211615) (lf 7674728322658879438870) (lf 3211615) (lf 3211615))) (node (node (lf 2886000675) (lf 10469670952) (lf 2886000675) (lf 2886000675)) (node (lf 16040845519) (lf 128655746220132) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 7305604282303086018568) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 10470121496) (lf 1044931881579446308) (lf 10470121496) (lf 10470121496))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060515864) (lf 1044943976207532068) (lf 77978150488493595035746308)) (node (lf 11544076450) (lf 100066027798582) (lf 11544076450) (lf 11544076450)) (node (lf 1080987069898670224) (lf 1008926169741606988) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974947) (lf 7305658325498614562824) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 139649520484363) (lf 127556503666756) (lf 1400971)) (node (lf 11879702699) (lf 1080963973643681832) (lf 11879702699) (lf 11879702699)) (node (lf 121510733439131) (lf 1035951066443448416) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227907) (lf 7231844329804901122060) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 139646433263627) (lf 12013707411) (lf 12013707411)) (node (lf 1392794) (lf 126456723505254) (lf 1392794) (lf 1392794)) (node (lf 6913040483) (lf 1103500666028621846) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 882806691967041556) (lf 3391797) (lf 3391797))) (node (node (lf 720662262378037388) (lf 119852807847960) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1477229061658411016) (lf 981884781036519478) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 129207851638955) (lf 134705745313866) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359083) (lf 7969732118148251156512) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1089541) (lf 10469605387) (lf 882806693175001126) (lf 1089541)) (node (lf 1035927981531652230) (lf 10469670988) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1531272257522516036) (lf 1080990361923141708) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1728691) (lf 972878683709308936) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 136352327729163) (lf 127556502716478) (lf 385041)) (node (lf 132504104607919) (lf 128649974612008) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825498701903) (lf 1144040757645852772) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244301) (lf 909828289194442764) (lf 3244301) (lf 3244301))) (node (node (lf 10470203538) (lf 100066027552792) (lf 10470203538) (lf 10470203538)) (node (lf 5033730115) (lf 126455380754516) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 1103489671851704356) (lf 195719848296484) (lf 195719848296484)) (node (lf 3260743) (lf 1044943975133790228) (lf 3260743) (lf 3260743))) (node (node (lf 10805829787) (lf 1008926169741606936) (lf 10805829787) (lf 10805829787)) (node (lf 44535388921869) (lf 12885721164) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897103) (lf 1044912088490803208) (lf 62129856897103) (lf 62129856897103)) (node (lf 3391859) (lf 891813892027105312) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074183301) (lf 5100601351) (lf 7969930279830390702118) (lf 11074183301)) (node (lf 11611234467) (lf 119857237229658) (lf 11611234467) (lf 11611234467)) (node (lf 14161600663) (lf 1035951066443415636) (lf 14161600663) (lf 14161600663)) (node (lf 17114783927) (lf 7674737322161552801800) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433759) (lf 123154631229524) (lf 8191327254005001420868) (lf 1433759)) (node (lf 1466515) (lf 1117012562409111592) (lf 1466515) (lf 1466515)) (node (lf 17114587355) (lf 1103469878763061256) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 675621312126959636) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346069) (lf 119852807553048) (lf 48929945346069) (lf 48929945346069)) (node (lf 5704884293) (lf 1117015864433901664) (lf 5704884293) (lf 5704884293)) (node (lf 135805726941351) (lf 1103489672657010736) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375445) (lf 7231916392896497319958) (lf 3375445) (lf 3375445))) (node (node (lf 106113677893777) (lf 139646433263640) (lf 106113677893777) (lf 106113677893777)) (node (lf 6375989319) (lf 1035947773948379226) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 5903633718300100444168) (lf 140203773485287) (lf 140203773485287)) (node (lf 3383707) (lf 7231871364596804927524) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2751602697) (lf 11543347211) (lf 7305793455477668479024) (lf 2751602697)) (node (lf 792728653582860428) (lf 1117024659453182064) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8120967257) (lf 1144042956669141076) (lf 8120967257) (lf 8120967257)) (node (lf 2007277) (lf 6124985642184786214924) (lf 2007277) (lf 2007277))) (node (node (lf 10805715085) (lf 1144034160575987723) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 1144046255204073512) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025212121) (lf 1103469879568367636) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309863) (lf 7674584206371291693076) (lf 3309863) (lf 3309863))) (node (node (lf 120407060603027) (lf 139649520484376) (lf 120407060603027) (lf 120407060603027)) (node (lf 15503777987) (lf 981890284097585206) (lf 15503777987) (lf 15503777987)) (node (lf 1925227) (lf 134704133701694) (lf 1925227) (lf 1925227)) (node (lf 3375457) (lf 7969885235038023893014) (lf 3375457) (lf 3375457))) (node (node (lf 11208532131) (lf 128653330300968) (lf 11208532131) (lf 11208532131)) (node (lf 6510223439) (lf 1053968769527660646) (lf 6510223439) (lf 6510223439)) (node (lf 202317723713584) (lf 7231844327605877866504) (lf 202317723713584) (lf 202317723713584)) (node (lf 11542921227) (lf 936849888569327652) (lf 11542921227) (lf 11542921227))))) (node (node (node (node (lf 1335429) (lf 126450682494987) (lf 1044949473765752868) (lf 1335429)) (node (lf 11544076420) (lf 1116992773615976502) (lf 11544076420) (lf 11544076420)) (node (lf 6107603027) (lf 123152013983820) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 7231889363602151653384) (lf 811059) (lf 811059))) (node (node (lf 9887797105876965343236) (lf 100062269456395) (lf 972886383511928902) (lf 9887797105876965343236)) (node (lf 16040452267) (lf 119859653066792) (lf 16040452267) (lf 16040452267)) (node (lf 120410684874907) (lf 1144037459110953056) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 738667308863750156) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 1117019160485757030) (lf 14161207443) (lf 14161207443)) (node (lf 69823216672799) (lf 139650863038590) (lf 69823216672799) (lf 69823216672799)) (node (lf 7181492323) (lf 1103492969715548186) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 127555698065428) (lf 3359031) (lf 3359031))) (node (node (lf 990879889489035404) (lf 128649974611992) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99739700883462732043010058) (lf 1080963973644058678) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1062978719843958954) (lf 134705745363024) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3506539) (lf 828753601639006240) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630585349) (lf 119857237147659) (lf 972878685722574886) (lf 4630585349)) (node (lf 26940786663433) (lf 128653330301004) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522401300) (lf 1117021358502264908) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523817079) (lf 882780298319216648) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 119852807847947) (lf 1071971067906097214) (lf 81605370723245044590002182)) (node (lf 132504104607889) (lf 119852807913512) (lf 132504104607889) (lf 132504104607889)) (node (lf 12913288357932668928030) (lf 1117024657037197412) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162383) (lf 7305793435686459179020) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 119857237147672) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 139649520484436) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238163494748198) (lf 1103478676869480486) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424585) (lf 8191327227616722354196) (lf 3424585) (lf 3424585))) (node (node (lf 14966579355) (lf 1117012562409111576) (lf 14966579355) (lf 14966579355)) (node (lf 12248998395249496195084) (lf 136352327729228) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 110620845065368920025317422) (lf 6124985639985762959368) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3252619) (lf 891800691847708704) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 9328820264) (lf 127555698245674) (lf 1105927)) (node (lf 15771984035) (lf 1035951070067343456) (lf 15771984035) (lf 15771984035)) (node (lf 999917878626533526) (lf 1144037459110920276) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2039929) (lf 7674755336560062316552) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 126450682986507) (lf 7969930297422576746566) (lf 1187857)) (node (lf 169328146415636) (lf 1080987063388209192) (lf 169328146415636) (lf 169328146415636)) (node (lf 17114587343) (lf 134702523547656) (lf 17114587343) (lf 17114587343)) (node (lf 3195163) (lf 6051252713483388846100) (lf 3195163) (lf 3195163))) (node (node (lf 18143619751945) (lf 131948911853592) (lf 18143619751945) (lf 18143619751945)) (node (lf 46734412128261) (lf 131952938975332) (lf 46734412128261) (lf 46734412128261)) (node (lf 9076870068535266394278) (lf 1103503966308384816) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490133) (lf 882806692101259286) (lf 3490133) (lf 3490133))) (node (node (lf 864779649745649808) (lf 1117021358502264856) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14027448519) (lf 1144034165005467738) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485231) (lf 828744803935240200) (lf 140203773485231) (lf 140203773485231)) (node (lf 3506559) (lf 7969741127546529169444) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79174032212100) (lf 119858310889483) (lf 7674737344151785357360) (lf 79174032212100)) (node (lf 1062946280693858444) (lf 11543347240) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711950553) (lf 1008926170010091610) (lf 16711950553) (lf 16711950553)) (node (lf 2089087) (lf 666609714825691148) (lf 2089087) (lf 2089087))) (node (node (lf 11879456905) (lf 1035951066443415563) (lf 11879456905) (lf 11879456905)) (node (lf 1107986675685179542) (lf 981884785868357686) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123710025179297) (lf 1103489670777962516) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457321) (lf 6494001592850987663380) (lf 3457321) (lf 3457321))) (node (node (lf 14698111123) (lf 1116992771199516696) (lf 14698111123) (lf 14698111123)) (node (lf 5973270597) (lf 1116998272918945846) (lf 5973270597) (lf 5973270597)) (node (lf 1630363545429098570) (lf 1103492972534120516) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3490145) (lf 7969930271034297679894) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 100067102130230) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192781) (lf 1117021363334217834) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 8191075019440519381000) (lf 132507192074449) (lf 132507192074449)) (node (lf 12886040600) (lf 909817289648881700) (lf 12886040600) (lf 12886040600)))))) (node (node (node (node (node (lf 155655) (lf 9328820248) (lf 7674728330355460833316) (lf 155655)) (node (lf 8338730055520019054755) (lf 11544002660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62128917192721) (lf 123151745450060) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 7305649318299359805448) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1138699) (lf 126455381057638) (lf 108863999754302) (lf 1138699)) (node (lf 7449485359) (lf 126455380754472) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224275482) (lf 1053962166686482522) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204310388959) (lf 7969660049559096819724) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7674638256168252833928) (lf 1144037459110920203) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136352328261814) (lf 1116992774689718326) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622460577) (lf 1103469879702585366) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309867) (lf 7969741118750436147220) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 12885721112) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973352517) (lf 1116992771199696950) (lf 5973352517) (lf 5973352517)) (node (lf 131407546245347) (lf 1103512763743715396) (lf 131407546245347) (lf 131407546245347)) (node (lf 3457381) (lf 882806692369694746) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204363) (lf 136348502523928) (lf 828755801064947750) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 123158188490848) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1728659) (lf 1144037459110920268) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 7969786148149640167432) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 12885590027) (lf 972891881070067792) (lf 95118293049477)) (node (lf 62125695639569) (lf 131954281152552) (lf 62125695639569) (lf 62125695639569)) (node (lf 999919527894007962) (lf 9371999954911015813216) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 8781388846397831544844) (lf 3178761) (lf 3178761))) (node (node (lf 1677893651) (lf 1117021358502264843) (lf 1677893651) (lf 1677893651)) (node (lf 106115288670369) (lf 126455380754508) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442819) (lf 1103489671583268896) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 7674728321559367811092) (lf 3277119) (lf 3277119))) (node (node (lf 6375612447) (lf 123151745450008) (lf 6375612447) (lf 6375612447)) (node (lf 129207314768067) (lf 9150639002936354357302) (lf 129207314768067) (lf 129207314768067)) (node (lf 131957302050988) (lf 1103512765488545886) (lf 131957302050988) (lf 131957302050988)) (node (lf 3342703) (lf 7305676353091263610912) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9463472261) (lf 128653330300939) (lf 7674728331454972461094) (lf 9463472261)) (node (lf 1333091880732491784) (lf 123155772080212) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16577716441) (lf 119853479051348) (lf 16577716441) (lf 16577716441)) (node (lf 7986798647) (lf 7453367386077380771848) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 136347495530507) (lf 8781541999571487998020) (lf 1695889)) (node (lf 1080969475564863632) (lf 131948912214056) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123710025195679) (lf 9150666050922397696102) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326223) (lf 8191264172823892541452) (lf 3326223) (lf 3326223))) (node (node (lf 10256632915856606773254) (lf 131951865233432) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161600707) (lf 1080983768879988826) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 1103500667102363686) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244363) (lf 1044923084546768918) (lf 3244363) (lf 3244363))) (node (node (lf 10625756950164884619280) (lf 1080987063388209176) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5436465227) (lf 126456722931796) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735787) (lf 7305577260705321746440) (lf 140203907735787) (lf 140203907735787)) (node (lf 3473785) (lf 1044942876427452448) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122439) (lf 128652189450280) (lf 1044943976610185258) (lf 1122439)) (node (lf 95119232770189) (lf 131951865233508) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 139646433263700) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 8781587002582412951560) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214731785) (lf 139647305891924) (lf 8781650092559614853200) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 136347495727144) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690018337) (lf 1103500665089097736) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 1044923084412551188) (lf 3244321) (lf 3244321))) (node (node (lf 10330573015638421438472) (lf 11543412760) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13222035588) (lf 1144040760733057126) (lf 13222035588) (lf 13222035588)) (node (lf 136905372803303) (lf 134703463465030) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473755) (lf 1071957876451164182) (lf 3473755) (lf 3473755))) (node (node (lf 1335331) (lf 100066027552808) (lf 1335331) (lf 1335331)) (node (lf 16040714443) (lf 1117015865776078944) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 7969669054559328321544) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 10469179399) (lf 7231916400593078714404) (lf 10469179399) (lf 10469179399))))) (node (node (node (node (lf 286739) (lf 123151744958475) (lf 7674737337554715590692) (lf 286739)) (node (lf 6778331173) (lf 139649520730238) (lf 6778331173) (lf 6778331173)) (node (lf 131956429430990) (lf 131948912214092) (lf 131956429430990) (lf 131956429430990)) (node (lf 1085498367919390896) (lf 6494001586253917896712) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 614411) (lf 131952938975243) (lf 936856486981271620) (lf 614411)) (node (lf 4228243495) (lf 139649520484392) (lf 4228243495) (lf 4228243495)) (node (lf 122610379350219) (lf 9150621008329054142554) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114710238) (lf 7453160222693544607756) (lf 17114710238) (lf 17114710238))) (node (node (lf 1812127763) (lf 136347495727115) (lf 1812127763) (lf 1812127763)) (node (lf 12013887643) (lf 119859653738586) (lf 12013887643) (lf 12013887643)) (node (lf 1013431976446263456) (lf 1103489670912180246) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244337) (lf 7674638249566820237332) (lf 3244337) (lf 3244337))) (node (node (lf 121506840682645) (lf 136352327729176) (lf 121506840682645) (lf 121506840682645)) (node (lf 1477229061658427460) (lf 1080963973643927606) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 131407411962059) (lf 134705745281094) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408231) (lf 6125057710773940551712) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597587) (lf 10469310471) (lf 7969786164642314584102) (lf 1597587)) (node (lf 819750800901554310) (lf 131954281513072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933972369429) (lf 136347495727180) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 891813890416492552) (lf 2023603) (lf 2023603))) (node (node (lf 774704907479523466) (lf 12885721099) (lf 936856480001851454) (lf 774704907479523466)) (node (lf 11216124826914795094032) (lf 119852807847976) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123160135155868) (lf 1053968763756265572) (lf 123160135155868) (lf 123160135155868)) (node (lf 3293449) (lf 7453250294686092181516) (lf 3293449) (lf 3293449))) (node (node (lf 10182981044251920580612) (lf 1144050654123114616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115221553312) (lf 119858310889556) (lf 106115221553312) (lf 106115221553312)) (node (lf 195719848542244) (lf 134705744969760) (lf 195719848542244) (lf 195719848542244)) (node (lf 3547567) (lf 7674737328758622568468) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 131948912214040) (lf 4228112407) (lf 4228112407)) (node (lf 1053962173196812426) (lf 12885590092) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856929871) (lf 7231754255613330292744) (lf 62129856929871) (lf 62129856929871)) (node (lf 3457393) (lf 7969786161343779700768) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000375941) (lf 11543863336) (lf 7674737338654227218470) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 131951865233492) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577667223) (lf 1117012562409111636) (lf 16577667223) (lf 16577667223)) (node (lf 16712130743) (lf 1044942874816839688) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 123151745449991) (lf 8191291225207982391364) (lf 1302663)) (node (lf 12282388643) (lf 119853479051304) (lf 12282388643) (lf 12282388643)) (node (lf 140202833862863) (lf 9372063014101892137072) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 6124994653782087483412) (lf 3211543) (lf 3211543))) (node (node (lf 819742003734659206) (lf 12885229592) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5704818755) (lf 1035951071141085280) (lf 5704818755) (lf 5704818755)) (node (lf 128108608413863) (lf 1103478677137915946) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457357) (lf 828753600967917590) (lf 3457357) (lf 3457357))) (node (node (lf 106113677910173) (lf 128649974808600) (lf 106113677910173) (lf 106113677910173)) (node (lf 5302214727) (lf 139650862661716) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 8191020976244990836744) (lf 132507192058031) (lf 132507192058031)) (node (lf 3219847) (lf 7969930276531855818784) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 136347495235595) (lf 972878686393663536) (lf 1122313)) (node (lf 130304007577765) (lf 1117019161895043174) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120901717) (lf 1144040757645852756) (lf 8120901717) (lf 8120901717)) (node (lf 1121531563521933496) (lf 5682263784414951669772) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5436088337) (lf 1035947767908483083) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 1117021358502264872) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457315872) (lf 1103463281961631756) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211559) (lf 738671706910261268) (lf 3211559) (lf 3211559))) (node (node (lf 10671595675) (lf 128654404042776) (lf 10671595675) (lf 10671595675)) (node (lf 1630279) (lf 1144046258291196016) (lf 1630279) (lf 1630279)) (node (lf 16644907238) (lf 16443572408) (lf 16644907238) (lf 16644907238)) (node (lf 3277151) (lf 7969876227838769135638) (lf 3277151) (lf 3277151))) (node (node (lf 3422871587) (lf 119857237147688) (lf 3422871587) (lf 3422871587)) (node (lf 1712209) (lf 131954281152612) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 7674539163777948139528) (lf 1974385) (lf 1974385)) (node (lf 9060024344) (lf 101166076117028) (lf 9060024344) (lf 9060024344))))) (node (node (node (node (lf 1106053) (lf 6711083019) (lf 8191264186018032074788) (lf 1106053)) (node (lf 94569074278532) (lf 1008906382558887990) (lf 94569074278532) (lf 94569074278532)) (node (lf 1080987069898670224) (lf 119853479051340) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974931) (lf 7674593206973476683784) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 139649520590974) (lf 1071964475802632260) (lf 1663115)) (node (lf 11879702695) (lf 1144014369366392872) (lf 11879702695) (lf 11879702695)) (node (lf 121510733373595) (lf 1053965465221365856) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 7305631306099873546252) (lf 3260675) (lf 3260675))) (node (node (lf 14161191059) (lf 139647305891940) (lf 14161191059) (lf 14161191059)) (node (lf 11946770586) (lf 128655746760810) (lf 11946770586) (lf 11946770586)) (node (lf 7181475939) (lf 1103503964563554326) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 891813891221798932) (lf 3473717) (lf 3473717))) (node (node (lf 990879889489084564) (lf 123151745384472) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663051) (lf 8855446061760190873654) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690250) (lf 1103512764146368586) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3391851) (lf 8191093047033168429088) (lf 3391851) (lf 3391851)))) (node (node (node (lf 872488965) (lf 10470088788) (lf 891813892429758502) (lf 872488965)) (node (lf 8486322024707295297670) (lf 123155772080204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1531272257522515988) (lf 1117019159478976588) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1108019663920054450) (lf 999900281473581064) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 647185) (lf 139650862661643) (lf 936857579513495614) (lf 647185)) (node (lf 106114751766673) (lf 131948912148520) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701855) (lf 1080992560946430052) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260685) (lf 936849886958714892) (lf 3260685) (lf 3260685))) (node (node (lf 10000416900) (lf 12886179864) (lf 10000416900) (lf 10000416900)) (node (lf 5033746499) (lf 128654404042836) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1103490771363348516) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 7674755343157132083220) (lf 3293511) (lf 3293511))) (node (node (lf 10805829783) (lf 119853479051288) (lf 10805829783) (lf 10805829783)) (node (lf 42336231399437) (lf 126456722931788) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 5534689829625983565832) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424627) (lf 936849888300892192) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221666949) (lf 9060319272) (lf 1044949473899970598) (lf 13221666949)) (node (lf 129204227498147) (lf 1053962170041974874) (lf 129204227498147) (lf 129204227498147)) (node (lf 16577716423) (lf 1053965465221333076) (lf 16577716423) (lf 16577716423)) (node (lf 2023655) (lf 7969885227341442498568) (lf 2023655) (lf 2023655))) (node (node (lf 1695903) (lf 9060515924) (lf 1044953873959813188) (lf 1695903)) (node (lf 417829) (lf 1144034160575987752) (lf 417829) (lf 417829)) (node (lf 14967070879) (lf 1103472077786349576) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 7231799298206673846292) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768329) (lf 123151745089560) (lf 18143619768329) (lf 18143619768329)) (node (lf 6778626117) (lf 1144037462198173792) (lf 6778626117) (lf 6778626117)) (node (lf 131407143297191) (lf 1103490772168654896) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 7674638250666331865110) (lf 3391829) (lf 3391829))) (node (node (lf 123705863938193) (lf 1053968763756265496) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449731143) (lf 1053962172457893978) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994831) (lf 6051207670890045292552) (lf 131407411994831) (lf 131407411994831)) (node (lf 3408255) (lf 7305658340891777351716) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2751668233) (lf 11543830612) (lf 7674728336952530599984) (lf 2751668233)) (node (lf 1062946280693907620) (lf 1144050655263965304) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510288921) (lf 1117024657037197396) (lf 6510288921) (lf 6510288921)) (node (lf 2007261) (lf 6272559594774731063308) (lf 2007261) (lf 2007261))) (node (node (lf 11879456909) (lf 123152013983751) (lf 11879456909) (lf 11879456909)) (node (lf 828762948696850582) (lf 105565331488822) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123710025212113) (lf 1103472078591655956) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326247) (lf 7969732111551181389844) (lf 3326247) (lf 3326247))) (node (node (lf 14698127515) (lf 100060658843672) (lf 14698127515) (lf 14698127515)) (node (lf 15503843527) (lf 105565330898998) (lf 15503843527) (lf 15503843527)) (node (lf 61030076801099) (lf 134704670638142) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408225) (lf 8191246163922941165590) (lf 3408225) (lf 3408225))) (node (node (lf 11476967587) (lf 131951865233448) (lf 11476967587) (lf 11476967587)) (node (lf 7583965263) (lf 1080990367291932774) (lf 7583965263) (lf 7583965263)) (node (lf 202317723467824) (lf 7305631303900850290696) (lf 202317723467824) (lf 202317723467824)) (node (lf 100064618266648) (lf 972878685588357156) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 1597573) (lf 128651921014808) (lf 8781587017975575740452) (lf 1597573)) (node (lf 1368103) (lf 1144014371380248630) (lf 1368103) (lf 1368103)) (node (lf 5704933443) (lf 1035951066443415628) (lf 5704933443) (lf 5704933443)) (node (lf 679987) (lf 828759097586614280) (lf 679987) (lf 679987))) (node (node (lf 1207006482650996746) (lf 1053942375476805643) (lf 999907981276201030) (lf 1207006482650996746)) (node (lf 16040452263) (lf 123158187999272) (lf 16040452263) (lf 16040452263)) (node (lf 999920078253867210) (lf 8855473106447699329120) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3482023) (lf 7231862344203410636812) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 1117019159478976523) (lf 12013756563) (lf 12013756563)) (node (lf 1432179319744348190) (lf 11543412812) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 7181459491) (lf 1103472079396962336) (lf 7181459491) (lf 7181459491)) (node (lf 3522871) (lf 1071957876316946452) (lf 3522871) (lf 3522871))) (node (node (lf 1302559) (lf 131948912148504) (lf 1302559) (lf 1302559)) (node (lf 99740291179273090748661770) (lf 1116992771199893558) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071985919098699946) (lf 1103503968992739416) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3162479) (lf 7231871362397781671968) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1409392645) (lf 123155772080139) (lf 999900283486847014) (lf 1409392645)) (node (lf 26940786647049) (lf 131951865233484) (lf 26940786647049) (lf 26940786647049)) (node (lf 14967054547) (lf 1144042956669141068) (lf 14967054547) (lf 14967054547)) (node (lf 8121147495) (lf 891787497708175368) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 9060515916) (lf 7453376426261984362564) (lf 1187979)) (node (lf 864788446912544912) (lf 123151745450024) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12913288357382577569822) (lf 1144046255204073572) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211535) (lf 7674728317161321299980) (lf 3211535) (lf 3211535))) (node (node (lf 84022336846697872777953286) (lf 123155772080152) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624713411) (lf 1008926174841929818) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777123) (lf 134702523793446) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457353) (lf 1044953870738587668) (lf 3457353) (lf 3457353))) (node (node (lf 14966579351) (lf 1144034160575987736) (lf 14966579351) (lf 14966579351)) (node (lf 1495239061920104460) (lf 139650862661708) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110621361578709332567638062) (lf 6493920521460625080328) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3375481) (lf 7305793446681575456800) (lf 3375481) (lf 3375481)))) (node (node (node (lf 73735) (lf 123154362794024) (lf 7305793452179133595690) (lf 73735)) (node (lf 8633859947400709554314) (lf 1117015863360159840) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1108007568621060246) (lf 126450683117652) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 206716307161176) (lf 1044946173351772168) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1140957193) (lf 128649974677511) (lf 1044949476047454278) (lf 1140957193)) (node (lf 1499191) (lf 1117015860944044072) (lf 1499191) (lf 1499191)) (node (lf 17114587295) (lf 1103489669972656136) (lf 17114587295) (lf 17114587295)) (node (lf 3244315) (lf 828750302298767380) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233365) (lf 136347495235608) (lf 48930482233365) (lf 48930482233365)) (node (lf 55530505150469) (lf 136350985551972) (lf 55530505150469) (lf 55530505150469)) (node (lf 8781695141208057757862) (lf 134705745100848) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539285) (lf 891813891356016662) (lf 3539285) (lf 3539285))) (node (node (lf 1008894837821505680) (lf 1117024657037197336) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14966989007) (lf 123158188032096) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452495) (lf 675614715057192968) (lf 140203773452495) (lf 140203773452495)) (node (lf 9059893259) (lf 8191102056431446442020) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 79174032212100) (lf 123156845821963) (lf 7969885249331675054128) (lf 79174032212100)) (node (lf 1433647) (lf 11543412776) (lf 1433647) (lf 1433647)) (node (lf 16644833497) (lf 8634085152666482901082) (lf 16644833497) (lf 16644833497)) (node (lf 69826438225983) (lf 7231790286609372577804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14026940553) (lf 1053965465221333003) (lf 14026940553) (lf 14026940553)) (node (lf 1107986125593821334) (lf 1008906383632629814) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025113761) (lf 1103490770289606676) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522857) (lf 828753600833699860) (lf 3522857) (lf 3522857))) (node (node (lf 8043492070650799079562) (lf 12885524504) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294601) (lf 1144019870683217974) (lf 4765294601) (lf 4765294601)) (node (lf 1630363545429098538) (lf 1103496271069052996) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3514795) (lf 8781587010278994346006) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 12886311068) (lf 12013854883) (lf 12013854883)) (node (lf 53331750395921) (lf 1144042961098489962) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074417) (lf 1044923083607244808) (lf 132507192074417) (lf 132507192074417)) (node (lf 9060319256) (lf 936838887815757860) (lf 9060319256) (lf 9060319256)))))))
set_option maxRecDepth 524288 in
private def p33596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5aa92cc5270065473607491cca4af1684309525581ea02ae04880aa8e1b01a40db814e8e030a1407682a8849b1c0412647038e1a1c0a929c021005e0de2928c5fd249f141c20b524d837213f40ef524b89c2492621184a4a48f168c13c52458b8e1a3a921c10308251ca63b88728a48302240718041013548fe04981bd245148f610790fca47701ac0db82ed029d48e6018836aa46f07d410c5235853a17b2919c3e90ac91b0e025807c817b1b0c05e407f808e019c03f523180961daa917c327060548b602591188107030c0678082a45704141ee80daa4530414913c3df01b5489607e807b8046007403d522381fa48860338082810b0134042521f89fa118290ec08d23a5486e19381e2a34b469405e51898512462290cc105242d1d163e78744a42f025414a80da875b025c1d652158576036a909c67f097d469e05e91a702810ec604b83b0a42301ac14b80daa41f06ac045920e8deb0b8c37a520f821e0b8c8e9520d818e0b12905c5fd0ac11b1e36380bca413017c0ab8140a3df055c8f746bd8d7a02f210ec21d04490c1e33583068f6b1f443da8620a40f1824162520580be08ec01d80788e1f1aac387520382ae039c11e82830de946560cf92008deb017c8d987710dea088c0078005232946ce02f86af0daa46ca8d2d1a5044d480633f83228e4f1e8c39351ff8c120b0a8fec6d10dbd467e00a80bd233e1a4a383c7710e0d47ee0fb82788e731cb439c513f831a44fa8ded1bd017947e6028826723ef07dc10946bf8d7e02f28fac65d061147ce35586b48f5f01ac3d751f1883a10d2125c08d0495090612086fd0f8d47be02f80e70346071409f86d10dcd445e0338049222d1d4e335830c8d771d4c39686baa3db1c1c3b886b88d3b1a743a94945928a04ac52651eb852e08ba37ec7b10df945f620e847322f91a86350875c8f5f0a5c3d74419883213ba8f4c47d061144e631e86608ec71f443b147c38f8a1f0a362c6c501791d5e3e887568e031c0489c82a8a3cf076419640a981ea02a23e9c7d50fa61a128f2c3e101b5478e1f684e0a3c3018c36186f3017a16ec11451df849a02f48cf8702a3bb1f3438051db8096450a8ecc06701fe020a378c7bd0de1475e37386ab8f7a1aaa8e6c063047a4732040c067009202028eac1570389474e03080bd234e051a8e8c1030a0e078a8e7c0490ed5473601c80788d671f3c35951cba1ea1e028e4c52f231f18848c78780a36f023403181ed236e09348e3c6ef238b1f3c38151a5a34a1bc28e1c1d9065d470603191b6a37f02f404e91bd8d7a1f3435851bb8e721a7605e869d0d8d1b0636080bc8e671ef439951b98dea1dc439b51b783da08928dac33706e146ce03c8003027d46c602591148e1b1f3c38651af809201ea8d6c09707b6036a8d5d1a701791c4638880bc8da31ef436851a992ba16b44b051a78da246963de86c08e231b0c897813e8d371a6c38840a98122063405446cd8f9a1b328c8c0610076039c0ab918580f202f48c286a68dc31e8c370513ba2760aa2376d1910dd9468e0d4813ea3431f3437646dd8f9e1b728cfc7cf0d7d467637181c6a33703b40e280bd230a1b8a8ccc0c3057d465e088814e8da71b4c3d186f2a32b04fc03c91938d9a46463e686a68d931f3c364518f8faa1eca8c6c69b0de9462e3eb87978fa21e5a10ec6f5017a1a6c3624215842a007410e518983da088a8c3c2a9017a1c2c8c2c7cd0d7902a602780a88f5f07d4117469f8d3e1eba8c1c04d00f901fe079807ea1ef18f487b51818b9a1a2a38fc4750806452a351c6a30e3d45fe0ff82010c6d45f621b917b8eba198c350c6a10f911a9635287d28d0b18f434251798f821c563e887148d4b1a943df8662a2ef193c31c83010ce1458631c9160a2eb18f43315173a24e00ca8b8c759086d1c763ea871ca2df13b48b6c7570fa21dda8b5c41d086d1ede3db86208eb31f143ac51698c921a2a8b3c055042d45963aa87618faa1d828b1c7610faa1efa8b0c5670cd9457e0ec8510a2bb121c8adc6210eca1f143db515986260c54169825ea2af454431b5155865a454e15e82b501b54546016802f0a55453e102829d04bd453614d825e8f531a042f987d30faa1ea28a5c65f229313b420cc7c30f8a1de2207c40f018e10628a3c01b005e0d928a2c1f903ee0c5a8a1c0670101443e1a2910ea283025c1f18345076144fe0888130a27b150431b513b8dda44e63e6870a8e430a1415683210e161f343905137818e035c0ef51358702396a899c06d0cae0de2898c735225f1e8c369512d86f244ae2a0854b0c6d44a606680d30065449e0fc81fb0c6d117632b845d00da0f8c1bc51258c9a19b2891c66b08fd4486305861305320fb406d511f8c5618c422f476b81f644520f2c7cd0ed507860f280c303c119ce31c8672a23b18e43248670a23713fc1ef8416a233019c88bc0fd00fd4456033807ea227040419382c4a2230a642f5510f812e0f8c1d4446388c618b422e510d8a0a19ea885c4f70cf544260dc81df09f219ea880c097067e4402883c3dd220b01b419e8378a207019c1ee837880fb019c07f807ca2030f6c1d450ff8736160287ec6610a5e43ee3e087838fa21e0a87cc39b091543de33086830f7e43d63ea87d2a1e704840bf50f188ea1992877c6410cc543b60fe829b046d43ae1fd84031849) (ReplayFast.packedGroup 6 0x1d9c3cd92ff1246023c046935d12364d149829334a6bb4d2c48f863925ea19ea99ad34b24ca247a990d33526ba4c84422535d811e02243b3874f11860fe41aa83bca6b71d3c1e05355896613ba9a5d3550f824d2a9acc7570f064d5e296861b08694d56484874b011e022446188dd06b60f029a9c17703354d4632d8464a69f196c17d534da67e4d129a5d2ff124618f4331846f11b94d2612c8316a68f119c28453458b5a16029a1c6290cf54d060ec832aa67f1e543a4533d8eee13b299dc4b309114ce6045808f25e24cde20e9171a2e21d9298fc7c10cc54c66255930b82ee1282983c6170cc54bfe98f87670f364bfc983931926162462983d31f0ece1e6c98352ffa5fe4cd647e84ad10894cce047808d0b0148561599214a663188c33d532f8ba6036a995c1d703a2036a986d30d0cf54c7e98f932b11dd4cb6316868ca6471e743a89322a6574bfc47e9329898a4c9e329868ca64b023c044932387f60efa98fc08b011e4c7a990c08b011e12ac477931fa5e2237298ec2b906594c6e12c8598a5ff4bfc3ce8751011e022498988c2a5ff4bfc48c8653011e02342c093158b521a2a97fd31525fe4c6633d8629110a4c5e12c8310a62b022c0478089108a12ac46e88ef11864bc43b3874f26270fe41df53118e9e1d9a987c2b90c1d4bfe97f891b261b169444252ffa5fe4c1a985d30312114c26047808925f94c1e4849303260b24642d18884a607023c04692f2a5ff023c044879d0ea24bfa980c7c30f314bfe46192fd87fa0efa97dc76525f31f0c33152f787be103406d52f5811e02342d0890912324bce28b8582a5e3107424552ef80c61cdc399918d0d82002c11252ed811e0f4c35e52eb812203d406d52798036084a0e2c1c524f2026a974c0550431489e3598730a26306e408192268f7701843dd9131028d4b9e142831ea5cb14842cb52e3850a4b8636292df8e520c7a96ec0e3076e010c89652db895a067296cd2d920fe0e2c83a52d986fe0e1483c52d7895205fc96ac01b01554b4e02380aaa5a30a6430083e10bcd4b3e26992cd8846127a965c49921e54b2624884f709c24b1e329868aa58b026c93c81c6a58703f404252c18376053a95fc1af05c604fa95ec4230952130424f526f81ca010c93752bb8a0619ea95cc5010cf549662949258a56f14ac31b52b58122066a178c2eb05e24ace1a483470c6d4ac60c880aaa55f141c20752ad8ede12f2955c3dd06f14aa613880aca54f1e443b28484a54b1744344529d883a1212903c0f725391bb60f492050dda088a80bc105240d403680b83e920194a8e1e586bca543194c94fc4cb0d194a76136805101594a6e0df814ea53317bc2de519d8d9a467294bc5a1252b171c2cd5293853217fc16152918c0e19ea947c0d908214a3608084110826181c886528b8a0e448a944c2cd062d4a1e2d2827aa50b17ac2f492838a421672940c5c901b549fe2d1827aa4fb01641b2527b838e027493cc6b30dc949de1a08368a4eb1b2c35a52738b421672938c6d10281478601b80df23c149be1dc809ca4db0d9c935c031043149a61ee8410a4cf180c33d52658c7219ea931c6bd23394986219812ea4ab0504915d1fd02d909360748281011a0932909c2730cf5483e3298688a4131d84242520381f202b28f6c33d06d1478604d91ed049d44d604681eb22690d0e0c8867a86830d0c1a08636a37f194c2658688a36f012488a51b58efa13b28d7c1030821469620e835508694646027818d24a90bf632d82f885ef0bdc31782fca26b0a04126512d811246fa10ec0630439449603191a48fab0a448f047d180da44b23e7c1a32321117622e845e8f9b0a1415747c587b2484a3dec28f241d1eee1e891b48f7318e489247b780da48aa3d9c1a324111ec60d192028f4f0a248db47a5871a44d203cc05f00f105ae045816a8447018c111416d811605b204dc08901350e7e047839e86e301941b8422980c608a2112c0630449089e0318226828f01840a3414180c205020a1c061028505160308144827f018409f439d811e0e7204ec0890139027e044809e8f470ff41dd424f811a093a3cfc069235d1e463e287b68f0b1f143c8473d8f8a1cf236cc7c50db11dfe3e287848e971f443a546958f7a1a52365c7bd0d951af63e686bc8d231f3434847438f9a1e7a397c7cd0e851c6e397871a8dff1cbc37f46db8e5e1b6a3bec77f0ef91da63bf87688ebb1dfc3ae47518efe1d423a0c77f0e811e6e3d8879a8f271ec43c9474f8f621d3a39fc7b10e7d1e1e3d887868d331f5434c41f38faa07ca3cac7d50f291e363ea878c8e5b1cb43d347738e5a1dca3b8c7710f491dbe3d1876e8dd31e8c37446938f9e1a4a310c7bb0c411bae3dc86208d331ecc31041f38dd607ca00ac69900291a5e34b80148d2b1a5400a46938d260052348c691002946260319188a347043c03091a2a4b7068492d51eb80d647aa8a7c095229d453604a914ca237040c88d43a9812e0ea2058c091016102b604880ac845f01ac11743ab812e0eaa1d7c097075d08de0358236846701ac119423180d608c211ac06b0469097e04a825e8cdb18e4336437980da0de20a7c069029d02be04880ae8cdf18e433746718c7219c2879c09321e505fe049817ea2c3192c8b0525f809a1daa876c06b21d949760db919780d2465a92dc08b021a)) (q (ReplayFast.packedGroup 6 0x1b403580170046078ca3a838328ce41443f7823b202151d603680671047009400b8e5706f60da472547f7904645843fb546780da01a41c18f7502ae3f2a411c80d0806208a808c21920213f5e036806b00ce38547eb823f2059514611c823b1c4d3e567a58e0b02ae3e529efc23d02c23baa6edcddb02aa36fa42dc85b11a32344406846910092346238847711a1216ea33885b00ce5144730806901a6033c060806d0c9a1184336842309c24f7c8b4545190b601a4010801728aa3df409b8f3902a65142a33c85b26d11fde3f794670fed51ce71a81591bb93b7e7698edf1b8201a4033947182a2377276fc0691da6019c6f94ed39dbe055c0ae8ed29dbf3b7c0a98f40a8df08a43698146a8db008400b81369ecb054c7b04f1b9c6e3d940a98f1aa8d7193433754698c9e19ba8dac681236a1f72a2fc2391c5151762558177032d216ea2e866b28be51543f78021002e216c09b812b1e753c8e18088510fde19ac010801702a60b8c09b8f22a8bf517433580170046515410c945ea8cf088440d4837906e1fa2a32c4ab0cf5518e035806928c30b3417f545f80d6019c732905704764072a2ec06d00ce009400b836928aa516e84d94599c66515e1bf908ea8ab034ca29c0c108213f9611e823b1fc95146406881528922012a27c23b1cc941ae11e906aa89b1ed499e544b802e008c10c5449a7f64cf2a23c0d301824f7aa22c4970751510e88a801d045d4b9e0d292e6a8830a0c10e543f859a0c4aa1ec4ab033950ee0f48291044950e60269142a86f44a41bc543587d60de2a19c54f27393ec67d8823d1f4950c606b80c703c550be32a868aa85b45fc117542b83660a4c90054298352043c0a3542780c206c43625425884a0d3431b5423851208a2a10c1af028d49560d4810f02a24952a0fc0650a72023c2bc81ed0f4e093c38491c50e5a1afc15385bca78f4f1c2de458f87ce163c1a683aaa83b1e6c3b3541b928204ac5244837825620daa0cc06b046200a406d54178f821e0c29654158b9a504e3288688a823196c31b540f8ada19b2a06c359087a1d6c3af87870e3614cca05c61d05b950261ac94078a2e14b2a02c4ad0a19500e32a868ca8030d5c2965179a8021e1c29786150c3a19848bc82dca8031c5c3e382dd0c32198248cc4b31232186c30b93ff8afa462c3404919896624649f853fd841e0b7438b87190f0e1d74297861b086d4fee23493f986b24d62218c61b086214ca9fbc6790332065c02780aca7eb145429683bb27e71d443c453218a2e4c842be53f1896612129f7c5170f021e542be53ed8b5614742be5283812e025494153eb86524fa615185f4a147425c71d837f21454f9e708903506fe40da9f2c56d0cdd1eb63bf87aca30319448c053e387f617ca9f0c64b0cdd4f7e2fe8416a7bb00a411753db88fa19c294ac5a125294f6631093d78eba10d29eac091004e006404993d3826e066a9e8c75d0c414ece0488019012a00a49d953cf8f0e1c5a9e6c091012a0ae49d853cb8cf209e29e0c09101264f029e4c5c1278f1dc436253c58952077a9e1c5170a5d4f0625681d903314efe1cd8484907711b48b547ed8fda04ac41d53bd8736160a9ddc71b0ebd4ee604880270032024c09b8194a76f19e40cc53b5806e01e229fc53f0c6d4ece10c827aa763169413c53af8f0e14b29d6c01900520862351c6a30cc14a5604b809525291f2e13782c28d471a8c3e553ab8966121a9d4c09701264922338c64d0ce14e9e2e3860ea74b0a6c0fe8230a747464c09f53a1852e4e72102cac106ae2ab2101c203040a18da9cfc08d05021b129cec1f504614e6e03181e90d214e660808327057d4e5e1e98337272b14e41b85393821e469a9c8c08f07a21af29c5c04f27154e3e0ad8144a71b139425e538b81ee098c05646838c861a0a9c4c101270f06e406d5385a1220e2485353838b42165a9c0c60926ff0f742095063a0c60a5483c47d38fa61efa9bec41d090d4dee29a9379a1f619829b4c06926d14c2e211930aa6ef145c299527780b249da45fc35506b222fa9bac3b5076639fa9b9c5f526e31a7c3e3536f9d0e056c736536d8752167a9b5c3030ce14da60368462a6cf040c07a8e84a6cb015409b53638352043c0b551f3a3e6026a930c04524c14d86085810f1cdd4d7605685a50829469e03091a6a697016410c530d80b200ca97fc5230cb218da381c28105521c0c12551c9850207ac12751ab81b2031c03d823092470f8c9ae491f834646ac0a2491b84920c4248cc7690fba1d9c3cd85ad0afa0b1e30a868085830b1c06282c091df0b3418848dd8a2a14ba461c53b0f1a1e02442c515239121163be87dc8277108c25041358276006c09a436d86da211240ec5ad0d050db61b6888511de2374233933902562072442d34b123e12ac31c867b261a246c97f8923011e023444285a31232230c9a293258f3a1d44992530d89564d2c48f863926194d7e2d0867aa6bb0d141bc53358b4a15b2990c52d25eb1dfc3cc49098b4619ea47ec05706cd0db647e836386c6007c1b648fd91ba23f41ac890891fb237497a88fd110a11a4990934b123e18e4044808d1d82418c135867aa60b01641b652f591ba4c849a5891f0c7219ec46e9321011e022c98292f111de0224461835507821d243ca92f509824af4284850b07b6490a982c8dd2642) (ReplayFast.packedGroup 6 0x1ac822802303da07a482f90051d7b09a48b340a980da01ac822828300ba1bc48c686c1273e022482f8ebd04d602a285fc06d00d6411406880230c0a16842d285f9290e41d412f90c7217e417c0f6824d8af2093221cc06d21820f2c0348f6b02ae10e27bac06d21820f2c07580691ed63dd447d84e902ae20327bac06d00d641140348f6b019e03040ef81811ee95326a2a88d11dae01b40348f6b2976141c7df815707de422c23390c5071e19ac39f882729071f1c33244398362119c271847d104e201433287c10eae10e4210841d1dc3050425d87730dad3b5ea64838306fe2344a5d81f128da0f5406980c100d601a402e94831e4e3b5c7809455082606c428385010c1251047708f0b1cfe055c04494b6a9930dfc468946d1e591a7634e8408a98f1b1c3b984baa98b07a411154c3830602aaa60c06d00d218c43158464a97f18bc23254bd870a0df471646a18d4210d2a5dc1f1297312c49b454b781d208f414186bd234e1a9c0018078a96b0c9c80b509da13a0e141c190a6a13b42741c6909aa96743141c590e2a963362c1c58d7aa95f0dfc1c290d6a95b36241c48d7aa9570e141c190e4a953182420954a783da0872a52c38506fe0e0ca50c025002e0d9c86651c185124702376c23b0dd9527e151823d1fad52664688e48a90b1f4c89c546380da019ca30ce5b06fa393aa20c0172406507e2d2867aa43708e4a2050b78c9219b2799c5d50d15235e1e4806711ae387414485730bf2521c3028e511c8e507c71048d781a2008c46b825f1e5716842b948d78b4a15ca45fc177287d22e645f88b906ae235a786c65528c5373e06980c11207180c20941f1a8da07c247dcfbf07063f023fbd0cf0a0e3f122b1c65b28c10cee17190b68673437c1c690e283e307c40368339293e3cba19cc06d03e233fc79980d301820ce42b184f70675158e2b181f10672019c0368dc700d63c0c06980c1082e182447d8f0c867301b479a41f183e2158c19c94550fed23ee11e885e8fef0e0ca4c806b1e0a08ec42f433983e20dfc1c283830671111e06980c10677499c2094339804a005c19c83651e550ce6012801706720d947934339804a005c27d83651e5107c603381f10fee11f419c8dcc83e3019c6e7856300ce07c419cc37d11a237120f8c0671b9a10fc22381f109f652820f8c0671b82240ca2a8dcb290a0f2419c833b03e21f9629b856e83e31f940f888fa8677033c060806701de03c46dc921b1b7d0ce603480671b6e06bc6e141f180ce07c40358dbd00d236dc668805d294a0b946e982c90a7d07c6033806b1b7a0a3c6e141ef83e207bc34c42e58d821ccc1b8801106760ce48e982e52945529629c82910d821ccc1b8801106760ce48e982e505c2528e32f86990f7d52866e5949f91a242e2a4ec7350e6644bc36080090281158e2718562a9371c5c37e8242a8bf18c43158460a8af517c70d45638ac65154a2b54918e821f22a2bc4050fee019ca2b94911cc1525e33d907f8c0a15ca2b1c7f708fe101483f83852292158a436c28f0de9158e83f8385292e10143fb80d3018201ac0118563082e4154974901b047621b22b1d07f070a158ca4b84050fee01ac01192e910da523ea47823b047e4154304902ea91f3f7480d823d0c123faa83fc7f72922158c20287f701a60304036806b21ba414420b8609291e41fa2b1c4050ac601b4a2a90de8ac70e143fb847f01a60304202841121c9157e2b1862b0abd525e20280d3018201b4a4b84111e5d523e11e948ea92f10141c29455292e5266a258ef4a92f01ac782823b0fee523aa4ac0cf0182078aa47c86d229345243325483804a005c1b48cfca8ef39c40d18e6ca8cf3d740ab8fb2a8af1fdc23f50a1a12a0dfc8504f8ba8ae426a798d035047a41a2202d48f07120e34a4183f5080a1fdca3b8f311f1611fca334f8b819e0304036806b00d2009400b81df03020d9c7b590451eeb42b43de8f8a9e6351dca47838d29061fdc03680691e62054c23f8f749e63520ca47838d0fee01b423f8f309dc701b40348f4302a63b8aa49c63d0d01523e3fb948f292311d423b8826a91f019ca41806d0fee11fc72b51bba3760dc2a46c5370ae1106620c8664a9071fdc4689482a91719eca43c0d3004a216aa41c06706f60e0c1c0847f1c954e4e0d49392a8ff1f240e0877d09dd49d604e9275025d216e2d083aa90a30a441418e3b0bfe387a3fbc85b0fee2144335806d00ce009400b947f1c5e0da4808547f80ce009400b838306f60da4716485190a2216ca41947ea90b019c6e85483819e03040f180670042005c09b94852906521c0a88dd0a91345b421e548780d2019c6f4548580da01a41c18f7902ae3f32a41c0671bfd5206324866e90a32144a3fc80d28ee216aa3ec5150a5951ee15c832ea8f30e247b5547787f21ffaa3ac0671c5942e603690b907060e2479250b980da019c6e3837b1b893b7e03480671dbd214642890b90fee216c3358025002e0da403680671c5a0dec71750b990b621443fb866b004a005c1b4806d20230e0c1c4908a9e47193c180866e90a31fdc42d946b10a20e0c033837b1c9e2346012801706d1214603680671cb601b4035806900ee414c7918f78904704ac21e47f780ce234442d806d2022208c8bb806d00d601a41c18f7520a21fdc85c807705c62142808c0cf0182))) (q (q (ReplayFast.packedGroup 6 0x1b40338417288e17bc30490a320d20a1c11e82aa8047034c060806d07ea04bc011821711a240441a7909a842f0fd40368023025e4274a2a802589fe4da2011c8d1025e0fd40368023296610e43a94023825e0fd4036833b0fc2448c1fa806d025e0cec3f094ad0a0619ec1fa806d015204bc19d87e10cd61fa40a98827004a005c0118805254220b43f7913912021f043c182170b462054a04881e8fd301b403494791ee50cee06980c112060cea3f1c1d9106d0ceea2a850500da0cec33d434f8a0e104219dd28b29610096068806d064e0d3c01288d10676405ca56434f81a201b482f834f087223443a9d0c50712437a1a7c06d11a252ca012c06d01a600941a7928d06710d3e193834e804b0c9c06890170ea601b4012801706ce1f863f0838d071643023f0d0c3071243721a7d2bb29290cee0368d8e825f0fd4054806d00d60cec7d0812f1f560d3c3f0827104da3e4c11d80c1002e02ac0368d2901a619ec42b84ad0822217c1fc8fc88fc3030400b80ac8d9319ec30282c2869f01b401c8e9701be0d3c35a809a869f01b40348f43021601ac7d081251dc61b4495f8fbc825f02a419d83f500da01a47a1810b024a3b8c0358fa1239a1a9c35486c90d6603a401c805d025e23447df8355069e02743f08e971f4e47e47c987e327351b7e08587e8867702a41fa833b071236c469b810b0dbd36c6036806b004a005c1b290449a6f01b40348025002e0d947b546df80da47bc17188d121590cee36f83f5015201b40358069209e3dcc085833b23dd1fa68e686a70d9a1eca36fc6df034601a403681a71eee34441fa80a902ba0494a2a84f71e6a06743f446df81a6030436f84109203527c0368fd704763fa236fc3f501521b7c37389010d560574036806b00d234dc7a88d43821649c269bc15d01ce034c06092051a6e1fa42568f249a6f01b400b8023043234da480c3f50152057409292db0fd11b7e27183f501520574202c0e7038d0fd60368067015201a46708e2f1bc6042c36f8e5707ea37dc0a881a302821b443738405120239542808d4301c23dd26a1c4e300ce01b40348de3034605440e3490189c6019c03680691bc6068c085815102821b4437380ef038d1016033806d00d2378c0548e2f07ea37dc0d1810b02a2050436886e728aa395407781c709d210123f0c08d03da1a4a1fbc0e101390fd603680670dbe395c0348de30216034c0608d4307ea104472a43f5a92a019c03680691bc638fc0d7806b1c2a0c9c711828305c6051c36a8729064619f43f080f107ea474c3de80891bda060c6d843f580ce01b467080d3019e0f2c1fa83c707ee3964729890109c2123ca454d4380da019c36f8e570a0e01a46f18d4302161f840ec830c8fc301ac03680671c2a01a46f180cf018249340ee81df1cb20c9c28381b11c4638fc72a828301e20b8c1e591d30ac61f82712c65b05fd1b7e033806d004a005c36f843306ca391236fc06700da01a46f1815510091b2e36586de9a8719ac4688dce826700fc0709274815304cca2a80a911a201b40338d431c5e38b41bd8e329a8723440548d431b9d37d603680671bea37e41bd8df69b9f01b40338e5b1b67393c1bd8e649a8752ec099912291af0dec70b421b9b660dec6d741f19c420dec712413381522344a5d81f101a201b4034806700ba086c6a18f8b1b9e04cc46b8e451bee378c6e385070cf606c472a9191079636c472d804301ca0ee482f8e23050644b246bc1331b9e01a40338ebd1bc237d40d885070cf6392423e88d71c9d3af60338ebd0a0e37fc0998dcf088d3af6199837b07aa04cc6e784e301a60344033805d1d7a3b5c6fc8e65036219ec8c88db320be389480787390ee60dc425e85370a7219f473385f90bd5417e3029112a01f022414180e30d8d3e2e6a180a911a252ec03680671c5e38b46f9837b0a0e38ca7bcc06700da38bc1ea80d301a21ce43b98371097a14dc29c867d19b238ea223c4b1088e14327bacdb11e6b034c0608f25a882104a6a1c1f109620704a5d88d1015204cc792806728da350c6e841338042005c28084ad02663af2792c0a91b9e19ea76bc06900ce37841bd8de49d7b019c85c8dca9b9f019c0108017026e33426a1c6791b9e143267fd3710be533662fe85ea8c0f01a40338cd31bc20dec6f28de90a02111a10dc0a911a252ec036806b00ce3854709837b1c2e386c280806700d6336422340a9a97601b40358ed701520e2410d90371e06413c6a190530cd6181c223421b9dae52ec10d8ebd1e4a1404036946d19fe19ea792c0d328a63af605483891dae01b4a368f2e8f970b8c3d846078042005c09984ad08fd093632b8464843702a41c48ed700da008c30387cb049a07b40f4821b1b9e419475e900e843701b400b802320ce4054134821a8f9701b47978dcf1e69181e054838911a2034c060806d1f16240c850424d81520e2476b94bb00da01a41268f7921be10e47e6815701a2030403687ef047a08ec84090150c0e1f2a126d4bb01520e2476b806d0cd641fc6e7907d047a09342b944398a0e5152126c0d100da008c30185a10b4a17e4a43825f21b64384126906481533b5c46894bb03e201b4034908b1e4a35ec7b581b12992430407583cb218a19ac7ba84391f7e140c33d905f00da01ac822907f20ea08f414180a9217e5234112505f80da) (ReplayFast.packedGroup 6 0x34dc047808d26064d1448a4d37a64a21d231dc63b0c9219844484cd98f861982262c875011e022404684c52646160a2c0c1d928091316045808f011a186c28e851706da1944345868d0b5216043ce87510ed24c2424584c511f124760fa822e90eb21d446044c5898a23aa43ac8750b46231498185170f321dfc480885892070b3417c4901841e14ba46bd3030f3a1d441ab83c091a3145ca0048c38ca21a2a45cc5a9285d217e14b823490af00b400d821890a30ba4119483783ea08ca40ac1a302ae21b2406c32705c920261f3829d0b26179a402c1ed28451ffe1ad93768f4b0e0c3a94339867239943d28e68867352ac19c44fd806e13f23fbc1e9051e088a3f4c0f325a51f8e5008a0706b6280a3efcb4d06b62cc236fc26123ed1a9629280328c0f18f435245e58a8e50d22f1c593075515a60fe914c89fb037c8f9807889eb03ec910444787ca126c270443993ca083c50343f5857e16941624307830a4f140bf42e5820207740f182bf058a0b86256941e83e307d411b41ef8bc603642f2412f84b209da054c51511ba16cc461405d8c561894318917f004b0a5c11840238c7e1454a0b8660802f009400b802300d201741c2837f11a23dba02ec06900ce379c1be88d11bc1009600b805d00465154012405d802e008c02e80a906fe04bc280806901a6030433d88d112063dc2097c06911a2343a054c01700462344303405d8046005c012c8d100d23b5c1bf83831ed9005e011806d004a234400b837f0706017417080a911f613f43fb81b103e102a61708025025e008c00b837f0706234402e90d10cd607bc03590470152054c0d186df03e241dc867907f09ea19ea170c025025e008c00b837f0706234402e912321a10176012843900b9086e28382178c7211fa02ec0d301821044054801702a61f7c011837f11a20094097806b09c613ec02e81a301ce07c43f4904a83e3138c054801702a6008c1bf802508ce042c1ea82170dae11f44028773104e0fd425d405d80d601747e28f9f1f8e06c41ea87ff296e3ea200bc8d1004a02a4097802300ce1f8c0a8885f002e0fbc28384fb0a0237f466a8446802f02a4011812f004a23443f1815110be01b40348df509fa005c068c6270c46119200bc0670046234401280a9025e1f8c0a8885f1bea13f400b8e4d06f6398a00bc0a9004604bc01288d10fc6054442f8df50a06373c33d80170cb620dc0ec8306802f008c1ea81b101521f8c0a888d11bea20346e7812f004a217c271880901a2019c02e905f03e20a0c00b821b0112038c8078773097a19f41708f2b0ad10b8601188d1101a06c4054810b07aa04bc01287e302a2217c8e982e11bea13f4a6080671012119c036806b00ba20542b2853905ca24722b4c0d301a217e42f440179b9e03040338017015a09ac2d28273117215a47248e1d1c0a14dc078808d10a1111e223885690bf11fc404c0670cd636cc1f788568fc72344012812f00461f8c23f80670cd651546d947e3804a1f8c23e88268fc7234401284670152042c01188050cca1f043ab87e306f60f248f884e300ce20242608e4d03623b823f1c02508ce19943e3873f072a1f8c402485780ce399421c8dfe8d4b1a94340485183d2486a416c66b0ae5207e24d817e8fc3068c3f0481b84961c1c9cf41c581c2071240ace6706f63942406c06b00ce235c70947ff8cd618242b947e98346042c8ce8217257e42ca350c089011e3aaa1fac665083a1a820f7c8d11afd009601183f507060e141bf94a10fd202a41fa815300460dfc01c8385021601ac02e80250fbe52e43ff84cb098220144168809083a10d43aa8761090a121c1e783370352050436786d70dba1a4c39c83710c8607bc92d8fa28fff008c1c2837f11a24352012c0250fd3034c06084110fd11fbe0e084f28fd30fd4a52802287eb008c1fa837d0702019ca4c80a907ea008c0aa88d100d201b4231837d01a60344035806728c6384c402846908de203441384cb0fd2206c29c8cd91ca11fa606980c10ace104a1fac06707ea23444028e4b0fc70d543ff47e181da469a1fac067004602a406780c102a237ec4688e4b06f639841fa802503c50fd63f19454825f02a4033812f07ea1f840a981551c691f861fa802300d2019c6ee83851ec50fd60548125025e3b7c033802300d20fd46ee838308723d921fac0a9025e054c4688067015204940978edf004651d41bd84391c6504be033812f07ea38cc011837b11a238b21fac06700d204bc6ee806b1c22008c46894bd1c7238b471a833307ea1b5c89787390fc237cc3ef81a30fd2138c27d8f791c6d1fa603380691bba068c0118e3900d6384406980c100da017420b944710a218248518e1f07ae03b405e47e18046019c7168333297a38d471c806b1c2201b4283944721460f5c9ca43f580ce04bc01188d1297a38d406980c1069e019c09780a900d237740858df303460502097c12f00ea1fba097c023070601ac09783f520764814a258ff487eb02a4097802306fe0e1406980d1018201b403588d1214242446b29035240a47347f8906923fe182413792b9082d04be036812f11a24282097c8d1025d0cee0d182ab8216050210bc1b1028104be35386cd00460e0c1bf8385015201a4848908f1eba042c09785070f663eca097c02306fe01ac81a8383211e1abc34d80d30182)) (q (ReplayFast.packedGroup 6 0x9e41d5805124d54e1631a849d062d4e0630f843aa6af34145168d05146234142358a291466288428b933d86b64cde29690fb22e93e863ae843c9ef312a433d4a6d87b63e8236cc42b02fa1282249c20f11b90596682849302ca29341248d05072e145c9798799146a1dfca004493a66e0ae498586d924ca124c24b943f14d93b5e1fc8ed694db0cb4189864d26791b660b293371ee60ae4124930b1a0a0e5c36c8a3d06b629c4539863d004629b49ae8f438cc61f043ab843d05b610c633187c10f061d5c21884348db34bcc3cc879d0efe1d449ab87c31482290c31e866308e624e20b2cd0514ca341452493371ee60ae412a825104924c2c68283971e8649942548493092e50fc7bc8a6b14b6298c2c287990db21934232941b128204f4196846d038205927bcd30b1ef13d0e7b98249261634141cb8a3914d229ac31e938114c64d747a153818c7a16143cc87c308de198a7b9cf730d1a125c84ec62f06253de62b3864b1ef242729b4c3db07554d76233842324094d5e1ad87ff0782082404c827c9ef3184c1f3858f045e3de299ec2d50e1a11927a1c3551e854cde6828a23049234141cb8a2d264b28a451092f30f321dfc3ff820f13d141fe2b3907ea647195c2ad52ff859a4bfa985c34507c60eaa980c6350625419e8338a289a0b12ac0bb8d049b9f373c34652d7a97e0c5a8add15b20c94b4e3298636a593195c2b252c588ea11ec4e052c18ec64cf295fc46708b54aee16582dca4eb107493a52b1825645f2954c30d1a614a36017928b803e04da93ac6630f821d5c3b1843725e204940b4819aa49b185432f521b82060662905c7690fba1a02902c65708b547fe23e864d08b547de3ae87888917507424551f3a5f641928f7d0ad1a0334043ec51cd8c6218ac22d5167837604640bf51638c3e10da8a7c103082d45361f385e899b333643cc50e18f86199286dc7c10cc9433e0b48312a18f4cdc83250bf8f2e42e63d585f2a16719ac6f950ad8c8616cc340509d9e464272851c5171201428646e85f5047214ea634cc6918e14276117855ea0ff192c2ad4c698b6631a283ec5ad0b7231aa83ac12b129541a61a5802f0c7219342329425059a053a833c5170b061e646808a30a0cb10749f84fab883a4fc431e8faaa0bf00cc16a904f884e18da825c6492549403e20e92f122ca10d27f4c42702964d427ebd3590f813f1609589369f7f4e1471a47758ec21dd27dec01f04313eae8b186609f4f1d849784fa3836a0cb27d0c3e70c1d3e7e235843c9f170adc13e4f8581aa078a7c1c5ab18dd1f4e3e986628b0b14742dc85849ef3482c91a4d058942189c33d4d018f8644e267dcd0119f619fc6824f778b661a0a7bac1b501b53dce998868c923f018448f4f6f825624fa7b5c35926f53d9631e90fc9ea30d649bb4f43a63e1d5c3cb84350c36160a308c29d0c213cf6980934490131a3c346865110113cd6184832a9e5719243464f259dca3ce42748f3c9dc70a742f44ee181c24b122f1c3e70bc53b7e076809a9daf0d5c9fa4ebd87964e32755c1bd25911eee0d887ba864b0a2c1924e978c660c4a3d2c3ef0f490c1e0da8306825f168c0974e5980820272729c297288538fea5794b2923316b448c4e23820a4e026fec4ad25ad37de08291fe9beb00fc04d4ded8516092a3e6c0ed0f991f160d987c4906312ac418485183fe214236fc0590dbd111e0de8446903f06f440f43f7807e0fda6d9c4ab261536c608c92c091ff03e495448d781ea4ac202ec54300b922560de92ca911f16448a740b18b1a09ac26240af8b4a168426280b1018e02bc0568817003e0eba058c5a50b4213141d683ab102e007c05844c58c7621fc05643bf877e13142d085a3111d21fe00e801f10f3097c06c83aa90eb022c047808d0ec21e54981858311d6186c245483182ee128a40bc6790feb05dc2508635062d18ee06280c704be00c41d544c5877e1312278c3ed053a036a262c4c510ea023c04484f111ae220a278c875011e02242d288d71219131649285a511150efe43a86790116023c04684c50c7612c440b87f510f2122447883bf0e9e1dec418888b02ee130443f83fd09e207040cc826b014a029c7c18f8507ca4d7243ec3fd09d90efe262808f102e21d433c8089077d21e626288750cf2023c04487670e9e0efe98483bf10fe0fbc44a851103b220c23fac63b0b46205c25884c50116023c4188db30e921d3c3b0877b091221f40bb8879098a23fc43a8db11bda21fc1fe84ed08da1fd26f6c67903b214440cc80f927ed36ce26288ff0b4621d4047808907820d6c43c463b8c76205a44ac4c510ea36cc4704817902e168c4394817898a22c231dc4c510ea205c43f93090e9a1d243e187611bda37d46fb88950c761a326fbc679261537d633c808b011e168c47092f1261623c244ac08b011e225499d887c9bdb13144184dcf8c5e0c4269bc2a3065920c642385a31061205e2628679102e1424285810303b234dc09a88470b4602bc6e7812b0fd5373e0478089011a39dc2c68e82902f131443a8d371b62205a6d9c467011e02241fd8355077e1d343ac843d0256208240bc467011e02241fd8355077e1d343ac843d0256205a47fc8ff110536c62338875011e02241ad83c10e9a1dfc3ac93569a6f23842d1887891ff168c485487f91fe168c43f44c5898a) (q (ReplayFast.packedGroup 6 0xd6c58544c582ca147c2d28431098a2d7c5a0863d0d334ac44b644c5875a0f6c5ee44318a3e16940b283ad075e0d341f39141072e10c483f84c516b62ca45a88ed716c513160b2851f075e0d341d683e7228210c483f85a501b200c412f833f07b60e5c34c84c50a2e2814a118b27168610748338b03169e0b2c322915a96872cfc76b8b42940b2c3c8338b148d3316941d7834d075a0f9c8a0907f072e2d9c5b0443182ca147c2d2839716b20e5c0b2851f0b4a02bc1d683af0062036412f8679140a2d2c477944b0c7a2ff420e93850a2e2c8c57f835b05961a64218875508752ff659f846b0c7a2c8457e835b0596198c21887c10eae3e7a5f4c22f0ac92d2ea128b5e940b0e5c1d680d9075e00c412f88ef16962d5c5b88a0f08d62c2432092748a3f059428f8875a2820eb41d780d720d1147e28f887502ca2fa45024a0b825610da502ca05240a16045054be982ca147c43a8a0517d241940b28a0523e629c42c08bfca3e7059431e92b1140a0eb41f3930f1315419652b858117ad2fa6539858117fd21d628f816510ea0e5c5accb6b168a2d447d58b6890eb059428f83ad07b60f9c987839717ae2f8c5ff8fab17f9147e28f8165228221d45ac83af069647fa5acd141072e0eb41d780d907b60f9c9ab8031069a0cfc83f942304be08c45ac851716ce2c9c1ad852d0f021e243ca8751272a0eec1fc8b4e964f2c848338b2696cf2d5c5b38ed716592d6683284c5898a2fa45ac9067883a147432193950f324cdc3c85065993a30c45748cb517420d541fc8221208d21d628f863902ca0e5c33d83ad075e035c1ed83e7005e4c3c43a84ad093a09249924875a2820e5c1d683af07b60f9c1a6833f261e41fc43a90670a2e41941ad852d0f021e243ca8751272a0eec1fc8be0a0cb2ec48f99065176547ce9c68764a0cf13145f48bdf20ca1d9c3cd939517d52fa663e933d1909131660b8c1d185212cc32184c50fae510a43acbbf17d22fcc76b8bfa8a3f05948f98a0510ea147a502c3db0759147e1cb83ad075e036406380d714da00c4017833104be2f7428f8b1b0b02283228fca050a3e160424e451f8a3e119c28484ad0939281615f858114092f76507940503b22c7243ad1f302ca2f741cb83ad075e035c1ed83e7005e0cc4987887517b610745f88bbd14624bfc256934690eb4cb428f84670a1212b424e824920cd147e20e863d22ea4be43e087bf0eca1d5c43a848525e210dc25c812d02520b640b587b50dc2147c28b88ad0d2d4cb699684670a1212b451254559c5e404484d4bdd82ca0eb41ed83e7261e300c5ee841d177e2fcc23792fe8b0b1f0489c44c58a3a10743b187970f6a4bc42628584a88716e43218680a67b16e41aa83f921a547ce0b2839723e64cf4a218b5f28972d2420e8e530a2e1d9c3b4879b25e609244778b07059619143105443872e18f4a129443270a512aa29c2cb2945512e28b9447a47a2a0aa21cb3f08d618f433187c10f065022a20c35b26b150965a08fab16994e1620e85170c7a41943b287670f221e6c164891b25e54cf65a58b71083a2d845ab8b2d08d64bfe1ad92bfa57e1d6c21a51f382ca47cc15c8a6d075947ce0b291f325fd4cde1648310a3e70e5c8f98be717e22f6c83287650efe2ef499b87fea3e718f48f98bd1256226128f9c63d08d647cc996cbd30a2e4cf45d852ff82ca0e5c6018be917e611ac5ee8bbf083a0d6c21a875b0f0e1d3c3cd87ff07824bcc1048099049209ea902d3570759131612484c4a31f007c88a4fa1805a097a729cb4920ca2d52504c64d0c6d13160b482c9062d12760bf831482cb05942d284c5093a169450149fd81fa394a24ec165093a19e499694870b4a025c3478dcf07ce174c31d80da90ff0924979449d82ca1694262849d1415205e238940c893b05942d284c5102e21fc5048a0f06b605942d2849d141a4584233843912661ffc09586d99f421e2224ec1650b4a19d4a4386790db212744fe864505960d6c28b930b0862463c3c087890d321d7420d843d08ce48128c7c1650b4a4e12218c35b0a2e0b6c21887ff085e463a504c1650b4a1314500487f82ca16942628a06902f16941cb887f25fe282440b8a0ea8470b34477864f060215a417c5417841e2a3a97fc5a5140121fe2d28a06902f4e543cc877f2709127632c8097287e23bc24e887f04064bfc01944c58cf2131440b53f78c9e0c0417c532d82f64cb425053f58f1a1efa9e9c5150c7e43f29e2c20f14fd1b6e24e863682cf1d7c36d8166a7370a74188538d8efe50227b9c6490d1105967b98164a57f1e1ca0347f58c7e19820b2d38d0fea059495f8a02a6bb0fbc2d4860ea57f4e343fa8165141605949c687f526164d7495f8a0ca6bb1fd45008a07141e1f8c31e802314124e6c3e0935d0cc54e6e3c193848feb12ac3fa535781b2031c9ab53958a3a16e42be48798efe14b2262c87910fe13149ca538d82ca4e346828a02a72b05dc9e9538d82ca09241cb8d051416341450392f30f321dfc500938588721ffa9abc2bf14d921e6016802f10f149ae02880aa82cb059493592bfa4ca125c18a526ba57e34140b2926b14454cde1078aa8a57f05946e792bf1a0a05949358a2ca57f4d5c682816524d64e149858a33146228845138f790c4628a428b835b257e4cda9abc16526ae49ae15c8a6d04ee) (ReplayFast.packedGroup 6 0x5a4124952321b53b5e58b8b0f15ee145c59cc41d28a52a3638f877516d2145ca4f8b490ca64c94346816909624df43b2877f12022a3257dc787290521de97d937c8e3f194ca578b0d264a1a34049816f0d1612c426e888f15f621dc3208b290e3e2ce2447c6530d1a1374345932502de05cc04988ef1e1a0b3476b94eb111e2ca4229825f01b64b4c00e81d50cee04dc9eb819ca1f743ec33255238ec61e5c243951b297f12c4a5f481b8502206aa83c77516a9514e3209452a9ff09242d4857ea95f1dd459d54898cbe43ee87d93c2a847192c2b3866ea41353fc9bb4b298ba6454c584d1ff01b525c6124858292df47dc9bb47dfa4121e023bac775169a1dd45a887750a2e25c44b7942316122d5c59f8b230fbe2cc44b58aff083a04ac32282cb27a210ea584c9710a2e1dd4992816922d216a459f8b2316620e6ca8548178256205a4b8cdb302ee0c4c16a84d3293e12ac26b94cf249525be3ba8b109077083c54047758eea52bc41d8b61168212cca448b32907752bca8394230eea2c244b7821512e212cc41d8b3729b62ca241dd523107652cc4b2483b8a2e04aca93883b0eb61e1c9e1552386c62c7c53f839b041e0d5c2628567201525c65a289692a522cba4b7d4232a4612cc4b88b3716522a244b7820f08da53f2a91cafd12d22a0459782cb025654924b8d5232a5225c4a24c469289154a628b812b08da5034a93c12b041e0b5c5408a79083a20ec32293d0aa4729fc59c8afb041e548a584c7752a0e508c584897505962dac28b952702562cf2a93d417151e0b749e78900aa4b11b49fe55238c8a16b434091cb27850b1e163857eaa430d646095507aa42541c5865521a95e2c3aa8fc617090d54760a98f58aa37145c2bf54af82ee12ac6d9842309a6129418983ab05aa52baa8cc46906b247c2a8bc7ad0bed51262019448aa2b03ec0ce5513a7f642e295fc359083a4afaa88c51d0c8e16aca87c2210a7554368b483ed1e55542e97894d7a83a15f2a68c43b23ee501a3bac649264a1a340b4817709621dd459b8b2929b62d123bad4d1291226a46048c4708ee1dd2a44c469164a536ca4454d1a9ae2c7c1fc8357165e0e6ca6887490775535e234835929ae522459054d7a9ae4df2a84c39b0775541e58b94b3161554163c487410729540e1cd835b23e2403c3ad81690f3621fc18b550188d22c0aa7fc7610f0153463b0879529a153f61ad91f129f747dc29a54f988be11841f484e0a9ef0fec1dd535ba6b61d9aa7ac197033253ce0278136a9e30a7ca1654ef81ae10427b9c5a909623dcaa76c7650ece1f0c3cd86610c2a15faa75c29d258d53a620180771cc1539e06b8414a5834b0424254e587ca0eb2a71c4250c6d53862d6915aa9bf0e5c97854dd803a00b409b5489965e25a41aa83f90256522427654db86aa0fe423494d9a2de47c2a6bc7650eb247c2a6ac403181d534e0bb9300a9a30e6c87c84890c3612c42be85a91ee5533e1d594af803e04dca5754cd8b5a532e3228680a9930f941d554c1896236ca3c9c7c70f2614eaa5fc5a90d111c16095883a8d2b07ac34a8705049552f60fb932ca97712c499354b982de06148aa54b3883a0e6c234835507f210d41dd94b18e9e1d6a8bdc4b10d19071625b81c48d2f11bc1aa917b23e105ae0b586e10d2d52be0cb819b01ea02b2a56c41d21f152ae1fe94a58b5a17ca91cc01d2471528e1cd8faaa75710749d554a186aa309aa4fc4d51b6552662389486a92b317423c89b2a91b0b4c188548b88ea2f0aa43c9c908d226c28a0c0c9228151e69a38310a8eb024c1894ba58c7a190431f8ba4a8db0f9496b477587360fe43ba5463875a512e1f283e71ee5510e28e85ab0afd1dd62768775091150962d686450f514f5e188832d272b0a5407b82c2a71b0c4c18a8095268d4e16049809506294d5e0b98312a68f0b4c16a8032a56b024c95a5325862a0c4c04a862f26494cf606c80c70585427684e868ca66f065c0cd80f503c54cb614a825ea64b456418a930f853a1a2a76bc2cd0caa3b5c17f52ff87da1a2a97cc311111e18da96bc33f075549d62d69492a40b0e6c48c4cff99fe45d28ffc1d5065947ce0b490f8a2b74dcc89c514181aa4562834c40319fe44e2833c249062920264048dce975318f43208ba8a0cb083c54145258cb2149431b4f9f841e2a3276bc56906212ff6318862d17f933661fc84ec97fb08ac2b24be98c660c425eed0fb0cbd0d365848641247a2a3a0b2c765219e4cea057c0af069a2cdc0b280af069a0eb41f383db0b4a4c3c5e444c5967a2cd49ca87990efe13121a6c165075a0d3406b8b59875e45048344b438c720b343278636898b2ccc8518a7e869b2d0c26280af02ca45041d683af01b20f6c1f38031069a2d9c12f8b5916ce2cea5acc3db07ce23bc06c839717ba2d9c59e8b5916692f7632b8be896cf16949874b43898a02bc5a18bcf179a18f428b923d15352d8e1078d3096b318f466c9394969f0b541884b4ba6f2501a5a1c0af17892c9e9ca918b28852c0e1ac92be940b4f5c3c4451f841e29ea057c0af098b05941d68653254910c61ad900e815f05948a083af069610c48ff81650a3e19e42d280af08620eb41ed850908ce03641d7803104be007c1a5802f01ae45041cb84c5140a1604477817f029e4b5a502c49d026e066c0b48b0f201e))))) (q (q (q (ReplayFast.packedGroup 6 0x10aa091c42702454386a1a860e885710ac0ba90e109564afc25083ab02ea44a20b8c17109413c86a4586129c833904790530f8cb252bc31b4fe5a61e380c7f28fd0a95f0b3ca57550380a6480aa75c2eb0c6d533e06b8378a977113ca5bc4430c6d4f665a2941ca61f4f6498754af85a200caa4cc3df0821525614f8230a91710441f0860ca913018ca5b547f8c2e10d2a29c3f909e5511e0a78462a83b5264a43847718b5320e613839b19054f6611f82391c214f5e1fc8394a0e338e48389373847a41027b4cf6908de52529abc46f29153da663d8469195939067b481531c814c3e8148fe51c3d4c1e02b8136822f12b49324115822a045c31b52fb8b464992969c30d05f14afe255849ea413044c0cc518b8cd6423a7d5c3f91f55457625994daa28302940cc50b988561282833c29905893eae1aa84692199340668094929daf05bc18a4ec18b462ea6256867a96d7029415b827896d311c44df4b5b8b5a1ea25a8d23d158d2d16237847b12cd2ce632b855c966f118494d845a964f05dc2524b07a41243e235dc5170af9131635d8b27098a0b345834b278d7621dc262c4c50d7619741b0816a960b2c1433d4877859a21da583d35702d6076425688ef065a0ad415e825f003a04dc056819c90ef4d5c0b581d911de0cb414a825f27ae007409b92da8d772c3443b82cd098a1aec76b4aff9236546a43bcf0d161a21dc58b496f8b5a4dcc8ba44c582d612b426282c90c5218bc16a82cd12de2bfc33d8b1b03b22c1459d8b2716d2145c5a4841d06b24f645b88645160d2c9e0ec84ad164305dca7a4b05865a17ec3454aff898a18a40b584ad25f525be166816b095a49942d3847d27b625bc0ec830292df18bc314866d24ce144235dc2d50c6a05ac25681772632129426194ce898b13145b4816b098a17e435d8b492a062caa35dc4c5167517e62608db2898b05ac25684e30c72499423e864d0b4e19b42f786050bf2499c1b185110a12076426484c106260eb40c08183098a2f241ac90d920f23b0479490cd21960f4c078803f076a0274204c6bb081113160b584ad08fa49942d386390c9a19b493385110626060c28484c109920eb41b184c5257e0d6476090cd21960ed459044c582d612b423e92650b4e18e4326866d24ce14442fc91bf03b21424260916117822c7c1cd84c4911704aca0648898f0642e243dc96f23e121de95f8b0e890f45c4243477582de450238fc16f06251a167ae866b1ee115ee2e9868a8aef133c347436183b23cd21a6d30f06210b1ea0e90f882d705ac5a6816b16b60d84164887b02d61c7c5b0834d041a2d0459984b3083a0b1a1a6c87b02d608340b5887b0e3e0d841a68b60858f18f43318fab0f821efc3cb87b521ea15ec2bb82c686c33c3438f887b02d62d841068b41096618f443b8b32841b11ac599416b82d62d44106887b02d6462a106c87b02d62c9c166820d0a2e2cc457f8b39167d083643d816b164e0b3431a8177095612941cb8aff0c8252220b5c20d10f605ac2358b3682d72c9c166887b041a1c7c5d48775168a2dac4458889166e2c1420e84b328a6198c28c851b0f821efc3ab876321ea47c421b93ab0d0a0d84094816a8eeb2c9c106887b0e3e18d498c84b102ee12ac1668ba905aa198c3e4877d09de0704a7a416b835605aa1a6c63502ee12ac98c84b105aa53d4a3f9174841b2c9c166862f0eea21eca23906708ea08341a685170c7a198c3e0878325a645721a6c51706990836992868d0d16024c0b4816f096213741068f35038213bc3bb87790ec61f0c9838486a0cf2c9c6d984b110f611d40bb84ab0c6a12941cb82d529ea070427790670eed522633187c120cf1e5c83392f2a88f21ec59382cd15ee145c320923d14f51a962be941d0911148e29186a4964f2c9c5a8851710f62c9ca44863d288d522638f8b2716ad462e598847312d52c9e43d8b2708d611e44b350cf9a0249d2593d18b10f6522459384b30c7a198c867861b247a2a22a44d18b10f6145c593863d247a18f433187c302ca0e6c53e52d389664b4aa41c41d219f1f043b190cf090d4bee2d3867aa5a71f243be84ef03823cd243bc31302d221da3e9c63d0fa5462e43d8f0d231611e44b4518b9e1a2d14786887b0a2e20ec57dcafb0a5d4576a008b209ca70a140789186964f21ec38f8b2716d611aca0b90fa964f1c7c59e487b90f61dd45aa8775295e1c7c5b88b690a2e457431a862f0c660b345838b27169210743c887651ca60e6c5954b278eea2da44498b7102ee12ac98c84a509620e5c5938b6522b20c5414e8569261615928aec77516e23c345a4831302d24eac3b287590e0a25ca3c8c2cb0c8a1e42870c4d307561292786c17706252bf62d694cd231615fa546c41b26311c7e38f8b4d151a1c7c992816902ee3c3457e8b010c8252ec8704afd911e2bf2870c46b10ee2d02786c71f16652bf638f8b12951b1c7c43dc77516bd1c7e329949f0e3e21ec5468afd264a1a340b484b1111e2d4459f8aff0a2e107432082cb22b92bf638f8b10951b1c7c598487baa0e1c7ea4f86530e3e2a342358f0d264a1a3444792c7012605a40b784b109ba08349be8703a1c21d92106c5a9168a21ec57e8517165219045a3923d0cc61f043e394890f2e1a7c106951b0be617d407887029e1b11ac3298b17161e3b5c20e943f11de) (ReplayFast.packedGroup 6 0x1fc66a41d1aa6a18e44d88949085e10cc3f68467024a521c31c89d312be083c41386772b1a277c20581d12c19563631c89d3136214d4ac487890f56263c3a8961d2a76587c04c83c31341102e33b867508165634af1915323cd56366b293051a6154d6b11846f2a6a26bc4b3898112765634b13c475134d2c26aab8b08ab1b189495081d91366563cac689ad0b524c6aa9ad5352c4b0d5c4c9553592a6083ca9a93d3135554d63128475134e4a844d9863d1696259c4d682592a69588e23789a8ac4303e41ed8412ac3f19d42d486250c72209c95089e30b5a27742cc867707de142428884c904b64caab0ec6390cee17cc1f7851103b2263ab0dc1d90a1558666c2805923d9585e1c5838d1afd585614882831ac1584e14182248027004c11256118d660fdab07c4e308290dae015836aac1b1334285440b8cee13242058508ac1718a4a3a560989ba4a92b03c0d70cea0f7c89056058c46189c0dc81b708bd580e62a84791355580631c8a50abff11ac23989c2abfb04ac52847ed824a19dc3f6436b80320daa95ac12b13b11fb695a87ecabf7145431f923ca1ff196417f448b8d4a0e6c87f861b09151a961cd86a4abf3168cafbc5210b3157d6a019549285d543e323950eabe756bc42f860ca13b06e40da909cabe30c3c44a92f8abdf14842ea8598abdb029413e555f8546557aaf5d0d12317462c86655e984aa0c5aaf3c1852a8957962ea942eaa930fb4aa45517aa2e14d2a2bc65309be1a32818c1bd06253fb6211834a9fc33f84a2b8e0c9fc33f8411e823b1fd93f867f0823f2061578e932830c9bc7017c03080651bc5578602f80e9050202f2aefc44328590aa6a39823f0551524e2599492abbb12a4256817eaa7f011ca9f55db80a2480a3efc41d0a2e0d6c296839b0fbd2f76a04846f17b957662d6857e8db71b6c18b481f8b46096418a83110c66047c40f859cabaf1484a9a55d58b8a4b92aa7c095053a553aae9c1ef0bce0fb4346551f896643d43b0951f0d014dc69b885f6ab8b083c58053dda7ba036a756c23d1d5951ce01d95c49ec751cc0b181571ec53d2eae981631e95574e70581591bad574611e800485df08d411882ef22fd405670683852029043e0878140ab9f1b9436e925a9e7f0e1479f55cd83fa152411855cb890205faae4c05702610aa638782a8ab8f19742b951d7a3ae01e2ae2c23f00f1570e06180d708254b5e1ed92d6ab83485c4778308ab7f02340458e90a26b39e473991351ced56f62d18116ab77285c4f8822114b9560e0fe829b045d0476ac18235023a03540a74049809204da0f1c0fb03c556e60068013043956de14c920d222156d61ec83cd09d956ce030806305cd56c62d282768b6f16dc25a8680ab5f0a7c11a55ad854617daad5c4ab24c9059e0b3843cab530f941d455a78c6a18bc22f55a5897605b436e876cab4716b444493c2ab4316cc46e878327d71eac9f5559f87f60d5cacec5f30f5a14b2acdc7db22b55666290855cab2f06cc1e592e0ab2b29b42e485969ca70f2c0d98e52ab27109c23051cb862a0cb40da954e9eef3ddc8e588dcab2303c41e59186aabf145c3c3879b2abe14baac7c5ad2b1b0cb4151915aa17f42fc2be558b80b23b92034c069271a046401955898f061d5c29a958785b610eaac2c25b04a205aaac1d17f0465560604a809104ea213aabfc54f220955f60d882aaaaf7025414d80daaaf304340d0816caaef06c40a3557581fe55ce27d94989dc7164c77155718b8e1832ab7c5c70b31544e20195129e97055c7a5556d8a424c6aab5c3970b2d0c863938320aad30dfc86855678966520a9b8d3710cc155960a981511bfd558e70885391c5d55861669316aabf546c104824904ed55762d282b90c19428631982fe8fb70a8c19447858a2a1f5c3ec87db0f061e1434f90a0aab74c6c12c8be8a637168c98d4edf8aae5252054c643015100fe01f8ede9d570f7c755432583560c9219dc151067555563269554aa6b1684a9a4b2789562c9a72cc0e31cb137d60708df482eb12ac0ba527182aa49c28cac29323291c460308710a5c70694971549d80c252729efc23b27bd46e629c93972372089a002c6f30d5a01e40028224a727022c9c95559975205aaaabc2b70562036aaaac47d0cd9554e3c18534aaa319442f0868aa5a34b44347554f82064792aa6c2510629552e345829d069a0c5408f817ea65f1744997554985324e22aa3c1db06595516477826106593e2e0528f8aaa87035406b85e8aa8338fc734553f81e602b295fc4ab257d4ea625593a8aa7b155431b553b83b24b6a967c41d08754afe95f84a5259e06f406d55398cb215827c2c0c51f0954de0ce819902264d929d4d3a9085600ca715d033047638aaa71c03302e64e32a38c65b29c53b4e7698df328e23702a9ac5c50b31413e32b904ea17342e48584ee5812e3b92a99c4470625435605f80cb057d42e686a867f21b105d60ba90b8a823108ca085531a496128aa96c0d92a5954be14a82990b3153be06194eea33303548cc552d818e0afa93cc02d24f154ae3b0933a9dcb0cfc0194ed987520f942314de79bce3b946e681571db154a655f822118a9549e2df872d0e553d1615c827c9bcf54946f3815d1e8954960a881531bf5548e2bc824e86970d2c1d455079c6a41bc11e903ca9170fa41bc442b8956)) (q (ReplayFast.packedGroup 6 0x1b5c39c837100ea00340088711296b0a4c73e46f381aa1bcc11847bd9cfa07f40ff87bd1ce206d418c47bd9b5607d493f8e730076039c03c86af0d361c0638087bca4ff39cc11f87bd9d1649fc73c4325810636aa009c01300e73a1c9b78163036e39c2009c01300e639c2009ce8b01aa33bc0ab8e6d1cf6004c73a82ed046a08bc2a6844322fd004eb4881571cda113474080e7033e017c73e8293037639bc04586c10de21ccc192837100ee004a192c539064901ceb488e8b01aa06dc0da8e6d1cde39f40398e7b1cea1ef407480eb1cf252d4742569187b25a3c74481bf26dd5a3e1eb83d91d0217062228e88864b1134740407382ae39c473d813d26de01840398e7d052606e4744867f07b206d4737808b033e035405e86c70e4e1cb4b4785c10a6e08d49d282df064a39dab47c0d7018603542f791131cf217c49278e848f9f0b7cac18e77051a023406a822f03ea39cc00e8235018644546d587cf1d160f5c2a78e80a93b3a2c6d580d5293a0b7c1178235003a00c42a78e8106fe0d9473f549d9d1636ac0738e7d01aa33bcb458e73047e39e493f8e8d05265274740854f04624e9473b8fb9011a3a241ec891ea4ff035c06180d50bfe152494985e7274a49faa4ec19f05260f5ca4e891f011a5a360068e7706e214dc9d2568b9d1636ac06a81f528663a041bf934b1cfd5a2639492e6ad0f51cc7395685ab06023473b5683850a0a4c73c8e8d020a0f849085681878e0cd41cf53c7a3b23a1275ece8d0be20f34078853704fe036475e8e6d00c206bcb3f8e75053639dc9cf87710b7a17042bc867f1d063a249e3910eacff06bc03082e328de1b048e986f1001e08a2a37c009001651ba75ec3751d794f1e1ba824926da3a3429b808d04fe031422c84c1093639b47378061035259fc73c949929923a142ba85f101e24f1ab3fc27f052e39d473e81ed05c650a611486d328514db674680d9018a0f341eb83d907a63a147408e891d060dd498585212bae4db42608416acfb44546d5567b871a36aab3cc6c50e520b7c9735677834a39f2b3ac3831d09593667783c907963a047dc8e88a363055c881c14f1cd9092e140824a8de71524745414181fe050474086f3236214dcb2691028de71bcc89781452ce70b8c73e51b1a87646c47394141852214e41eb814126c60dc473f83310e6f01341b241418e6a1cdc897918d028208960078224acc303fc88a804b1ce608e4b3056718a9e46ac1bc406780ce03f406d566f87060e1474284fb1d0d59b6046828b0d81486614182891cf2486473b530d847639ec1768e7486830d04986566b80d633bca3980791ce600d40fa803d00660d0473f56699cf60bb4736566788923a1a9bad43926e9573613f828105060a1c73b8e752b9a3a32b32c37b287239fa92fd25f26cd598e0fe81ff062159869118e78acbf0c9c73d525f87060dec6d5925f1cfd59761768e7aacb7247473954a7811a529a361c239047a39cc6d5965b0d863a12b2dc38323b636aab2cce8b2caf17f420941ab836606ac744849b1cdd1bd6736936f0de95956677867aaca708fc739565180fa36aab27d64f1ce21c3408c8e6f035639f2b27c1a11b6239bab26c01f00f93af614983cd06f2116422685371d123a1c33f81b30b823af43b787a0a6c714e419983d706e1487e1369502a3fb487c2324545a85247f49b1453f8a8a14fab13d6271c960e0c866562786f60dfc730541da83a11bc23d9626927f24ec49f846b1291592e239847918a5592622584410c6d3ee6228845722fd3d067dc8df302b63d02b23d0ef17413b2e0ad816102c63b2a8eac0e723a95916499812b140505c62558170ac87055c0a2563d8ade182ab16d63d2c59590600f8378ac7b18e415c830d2c8258f46b44139831a04e2b20c6091add58fe00b923eac7b0e241b18d64ac770f6435e4139809e04e2954c639255158e60db91d0ac6f0e24687562d857258b431c830d19b958d6283847eac5b0aec91055998c961714acc51719ff6410411d8e389d63217cac195d69d5b250c0958a4a9b6b3ac47568db49f633ec46ff47538b421934336866f0ea61834b1a9171089210fcb1647538b421d4c31c910b2c6d45c63a985a10c72442c8b8860d2c6f0414a4c51718b4218e488583df0c0246bc1964485883a45c4242553189c254c406d56358cda19bc2e585c5087e18e41774f139e26374411e8f08ac5f03fc8db562d860642845a1475386c658bc3a9962d2c624344b19c37f1cc958c61c1837b1c9d58be22284570cd91d4eb168e5b06c61d4ab16c5a12446184ab15c5a5276558a604b809524e5588e1fe84f2a50f024404a9286a9af0e6ca6b8484aa6303340648097012654c2941c5a32505587e31786330ab54a16942859aac3b4ae43095619812a4a260499288ac0312cc71b549ba9360b72af1c5a524c9563612c812f01ef09ec07b80aaa3af0c3c31b41cda3ae0732a9ac35b280d419667590651b394fce1c1838927e5521e31c8572a7e758646c750658706363a76fc1f51dbd348607580e91ab12d8e535820f13f5209e11e8d208fdb41945a6442f841e27e2205c3c327e614d20ebcc53041e2afa0e8c1d108f605840af8639085e507409286390816075c18684331a4a33745648c6524622d8a217c12b2c01075e31c840b061a35946928cdd03ae0212205c1d92a76) (q (ReplayFast.packedGroup 6 0x49440d881090f9b59cc8e947bba5de56e41b84123804e0084a4e8169005e006c9a381228a97019c740949d1cda042401080270022037406780db1d0a0f7c1ed8e890f763a0a1a7c3dd1d09019e74580670a961504017801b0042009c0168cef20bd0c968a18daa8287527473680270022050a033c02f00ce0de20a1c1051cfa48441718e7480cf019c16f949d1cda00b406c82372ce639d2033d49d1cda49440848067078a0fa41f183dd1d123a0c74281b1011e033c8e9406780365934742965100ce39e4b268e85005e109c1bc949d1cda04240a184451d1206c40a3912f064a055c7389367069d0c960a48537293a39b49288cef2ba239d42ac8557023e3a3473783d92725050e0338e79029200bc1bc8537084e44cca4e925108be4dbc0a1912f2ba20c92033d64d1d0a00bc1bc8021004e004403381050f6e1f3490b936cac9b5274736964d1d121114743967b002713d400981591ce1599e74484452cc30e34743564d819e00bc1bc8537084e52747369251021233bc0d883cb23a6022ca378e6f1cea047c2ac560faafe3a2a0a1d49d1cda0424222936f0285019ea4e8e6d021200bc0338297052a39d473e8e7706f214dca1086d38da62012033d49d1cda4944084802f0042009c0088cef01b6019c06e81011b5639c40ab81a30e22022c737811f0242583ab1dd251021200b48e982df0465583e3e88e8a8edf0e14b3344bf817a1dbc25f55dfa4be39c2ae1d6751b5554f601080270022037406780db07c23a12a4ec11902360c4a2acc5530ab218da9d1ccef0cae18dc9c7c5431d15494692894b51d194c361c196651b554946013827f00424794017801b005a33bc9a38427046248662a8953ca3cb39d41478e7ca3470a44746801107c248628cac44d1bd946260d98e7c840333bc0ff82012c923a1c018801d06f2031c1c6967c9bef0f341eb83d31d0a3a0474180970f6d0c8e33e8e7103460b7c06e80bf1cf20a7c008806f02ae041c73e968306463a2c39285490d564e74b434ded87063a02436ccef07060e347408e8b1d0e0174b2447f7879a0a4c36047d59cfa06bc736964f05d60c421a0c29506811f3e24084ba8f9b0a648f246af9cee079c03ec28d2a45004e009801f00fa0cf473f8e85088a0e1c7434013a916004c192ce7505e7153c745401388b239b4a45853700263a1417980cf1d16151c3e68e8c85e7004c74283cd05e5004e22c801305e71abc7464141a31a2012009c4f51ce239b40d196610281004619280131d0a033c1798e81002239d406b838d07123a1c73f8e8b220a111429b8547089a3a247468e6d00e61f3614887bdacfe39f2357c5e51d1515562228e86819f03ac07780ce85e7004c7428383064901ce1ea80731d01004e19280131cf9067e89787b280e70f641e88e8d0aaa3a0a009ce8b002239d40cf80d701860a3c0398e6d037606fc0db8e6f1d1239c404580e700260bcc73c86090d5e1b8c380d60f03951abe0088e7500c6067c9c886bd1d060f641ea8e8d1d0215561a285e485e7004c0398e6d036e39c407381bb1cde022c0df8e891d16004473a819f01ae030c11e82f30396138c20b80111cea0a3c031819f0bde17f43e68e8d2c761c2a179c01300e639b40db8e7101ce06ec737808b037e3a240088e75051e018c0cf86e30dd21af400283d50a6e0bcc74040139d16004c74685fd2b8501ce74580d701861554009807302ae3a349288e708aab004473a82e3033e05140088e7505c60a3c745819f01ae035436a912f0e5246342aa823b047a39cc73c8e7b1bee182488982611ce239dc19180e7011a07b4402867d0faa14dc8888e8c8aab004473a82e31d16067c06a886d0fee46240748e731cee39e41a0c2611bed0c662268e6c85e70f444918e82829303b407480cf9ce213d46d5408381d251ca03dce7f220e3a02008c083002236acb2e807a8023020c06a8cef0022004c0398e8d1cf60bb411a85552bbd00460678083036e39c40738e7d0022035403c86a723ba37b4b2e8082819f020c06a80cf019233bc01d803d1ce639fc0fa8231045e196417981490681020e0088e6d06323a340418dab0d5e004c3e787008de7153c11846af86323a347368011033e03546d580130e02039c3578e87271e44bc3568079070a00ec7458e81286639ca18cc6f30186007488a83191b5639b40ab87bc8e0339c473e81b91d1206d473780d5063208bc37982df1d1a468c36a872923290c6673881b503fe07f418c46af9b5600440738157261a3a3437981f51ce600ec03c86af0d361c0473e530d9b565a3c986803b2d1639ca986c15700221f3c073819f261a01e400493a2a61b004c02f8011033e039ca5a918480f7035411780c300f500460418dab00ee004293fc3d71d1900460cf80d51b563a2c008939d04624e9411a8e7324fe39dc16f823f261a3a34046828d1cf239b4b489017293a3a14738964d01d606d49b0871080233a2c6d5805f033e03542a4854f0a9a3a3474083d7002239b40dd81b71cfa39bc73882930116039c1bf86bf1cfe4714b498ded845e560c0f38ded1ced5a4e06780c919de08ac98682f302920d0473940119d161524746854f1d020f5c6d580111d1636ac06180d5045e07d4739823f1cf239ecb4882c50ace0c12b48cdab1cf608fc73c8327293a39c2008ce811d1a14dc0cf82df028a) (ReplayFast.packedGroup 6 0x17c14c8e8d1cfa1f543fb43218a82151c2cf8e8d0af2219a18cc0b71d0a39e40098dab05eb1b7c069c3891cfd02de73c8e8b1c46019e745806729520bd474040679d023a2c0098dab01b2019c05b90172ce902de05b8e7501a60bd69868e8481a7004c6d5965f1ce2039c1e280d901a6033402f8011028248a41ed91a31d1a3a2474181a7011e1b043999396816f02dc15c8679261a3a1417a95830f5e09ea17ac00d0022103caee943e816f036474582c3002636ac304967480cf03647458cef016e1b2406c8e8b002636acb2a860504ca09bc73b8e73047639d473d91131ce239f403382e5acc647aa05bce81002636acb3a82bf078a036406980cd1d1600440a0860924520f6c74682c31d123a0c30480b71cea0b9473983411cee15e43d340b7866e0dc43988735238a1c9c05b91eb2b061aba05bd189296a02da172d43b03d21bbc8e2857300fa49941328e76857f0bd473a8e8b06420d3c74685391d02113c7458321069e3a3417a8e750a723a0429b89231d060f4c047806d0522004c6d5805f001a004467780cf06320a5490b83f5057e0fa41308e891ce619ec11d81e900760e34743849b0d824614378822305ca0b7c2a5d1b11ce1126e0d38e710a0650c218cc0cf1d160c841a78e8d05ea39d429c8e810a6e248c74183d3011e0a440098dab1cee07b41c48e7f067a522c744807d071a1c1c743942706310d3e2ff906686430bd473a85371d160d3c2ff8609056a3a3474282910a723a0406780111bee004c6d5805f064a248c1f48e831d12023c73e867f03660c8405e444f9c463a121a7c5370ada3a2a192c06d01b600ac1bc42f58a6e3a2c17a8e850c1215b217ac53700220a5ca0c82f506474c3474042f5852e01cc1a7428ba2fe08c2009c0131d1508de88a91ab2c81080614386c08027004c74682011d02179400f914284034764b328e848027004c8ec82371d09004e8ec8e85079a488c73c95cd019e0a2c7368e7b040239d4009808f1d06248c29b87bc80270a2c73682f51d12004c2aa42f5a3b23a1406783cd051639b403092231cf2573427a8e7103461b1c3b985f109d21a7417a8e830f9e443a17ad1d926ea3a12100d1d91d0a33bc2a7967110a208041a4947104650a2e9e3800d002233bcb328e811cf648840a79143018e1154175801f0fa108deb328e8080e73a2c10086f280cf39ec0398e790516023415480e705be0bb411b8e6d1d0a247c082829700220f146fb921100ce3a32039c28b04920234b3b80e700d6017c00682a305ea08fc7458e732cf207d41e280731cfe0164772957f1d060f3c740407386fe0e2c0398e810b823a1a17ace791cfa4a24154967705be052400682cd25ce1c9439486ab236659ac17a8e6c8553055cb34424d9cf608de174886c82fb39b40d786f480f70e141c5807a828f053c221844f29d5050674585fd1cf605044168e8682833a2c0a380ff0281051e1f096588287040c2fe83e1249d05066d583e107160e1473f8e810a8e4412091c0172a9d02ee19e85e4816f0b7c9008e7c8167168c13e4021802e019c0088021053248a2033c00d0052006401580971d063a2c1e78e810a8e50da010ce711b5639e401383c50022036c0108e7501660c8c03384fb25ee17ac2ab85491e7e3a02033c2df1ce236ac01380b9078a0044270806709024d84737922b2c8502ce6d5802702ae02dc05d891d055239ca033ccef088e3a0c1e78e810aae3ee41184027853e39d4010c7cb1cf9003601780671d02048c737800d078a0f541e781471d1100360918e6f293a39b492881090042009c008800d1d1202cc0a08e8d02fa0fb406d81431d0a4d9c91f80ff1ce239e46d581570fc1051e1268e828287019c740801b07060c920a0c00d1d1202cc0918e6f00ce3a0400d8021028239e491f8e85070644646d5414180ce3a0424d8e750a72003474480b3046e527473692510042009c36187bb034639c427a91312b8502ce24d8e7500ce3a04a4e8e6d24a202cc369854b1d1902ce06c849b1cea019c740949d1cda042405980cf02923a1473c814305320a540a38e8d1cee1b5429c81408da7126c73a949d1cda4944084829d1cfa39dc0d782e32439152e29c87bc8937126c0918e6f0242047c9d1449b89360a5c73c8149293a39b473e81af053639dc046963a8937048c7378121005e006c0108027005a33bc1178231271e4c3a1d8c3e5049b126c1d442378042009c00880dd019e036c1ef8e84801b0ec473a802d049a00340a48e79052e152c29b8230801b39f436980671d020424a4e8e6d049a55dc36b87390da20ec473a81b1024639bc08f806124a200b48e9966d001a39dc1b8829b0a6e4d3c11b46d380ce3a04084949d1cda0934abb86d70e721b441d88e750362018492886d323a659b4b4646d3824639bc0908cef029239e414b82ef0a6e152a126c3b11cea0b7ca4e80670962048c7378121005a093411943b1a93a39b4b3983b11cf2019c74087cd1d1a14e4369949d1cda06c492881090a9651bc8e946d3a93a39b408482951cee39f417186d32aed1f361d88e79293a39b40d8925102120a64a9e87cd02fb048c737802f02f90ec600d83b106494bbe29c86c30f750ec60a4949d1cda06c40338e81024639bc928802f047a1eec29c8e8d25de05f6046808f1cee3a0c1f3859302fa0ec2977d49d1cda)))) (q (q (ReplayFast.packedGroup 6 0x6bc00086c10de21b440068e7505c6033c0079420801b00240098dab001a00ec73981f5004e0314117400d801200147368e7d035e004c6d5805f004e037400086bd0d4e002c73f800d002246148d8807b1ce1002e0098dab007a01ca000c0091cfa00147368027018a0304006808d011e00040058e771d0601ac73981f72b1639fc05b80730d4e4684067891d1ce9033e1718222816f009c06280131b5608f41178e7480e7009c06e80131b560034008838900f24d9c2a5406b801200147368e7d002636ac11f806b1cea0b8c429406bad0a00260028e6d1cfa06bc01380dd0182004c6d5800d05be01ac73a80b7011a023c0048e771d0607f40678e7f2b1639cc0398e8526ce04147388e7902ae034a03dc027018e01ea069c13f232651ca067c027002636ac0678e79020a0e2474240cf816e002416f80051cda06bc01380131b56033c9b38e7102ae04fcb4486d4819f004c1c48daa816f0b7c0098dab016e01cc06940b7804e03740098dab00be3a149b381051ce24b8c73c40738026009c06383ef00e6041c03dd25f2c1e3a02039c013049a36aa036c06d0d821c44378800f071208a473f83830a6e4414740406d804e041474280131b56023417a8e7680d7001410f856280cf13a425e4005804e00140828e85002636ac1c691951d0d00160358e81089a3a1c73c80671cea0a0c0098dab047a009c06e838d1d0a4d9c0368e7100f61ba40b18537000901b60358e8108b23a242268e87002636ac01380dd020639c40b181a709ce072a035c0131b5639e40338e7500d61dbc744406b8506004c6d5823d004e0f5403581a72bbd01ae01380dd002636ac3dd829b2ce9019e00680112cba053a013c027016e3a140398e81002636ac0338e6d0362599a033c0b71d0a01cc74080131b561134b304027816e3a140098dab01a601cc740833d004e39dc04a80b71d0a01cc740806d00ce0044035837901b639f414e8ebc80d7004c6d5805f00ce05240358e75050601cc74083e31d0608f41f48e8927221c2c05b8e8507d63a342f882ae804f02dc742802700e63a04033806b1cea0a0c0098dab047a052402f81ed294e4e7c29b8707071239fc19e8923286a3a0ca918e8c816f05040398e8107ba02dc7458cef082649a430180cf1d12069c8868e70819f116427f9476816f033c741808f016e05f473e40b780ce01ac73a82830292033c741808f002636ac02f80271d1a4bb438580731d0208f429b910700f639fc743803d089a46147368157016e39c20bec02700ce01ac73a8283002636ac11e8149001a004489282df0681033e0398e81124614dc7458e7d00e63a040138067029201ac73a82832cfe39b422a834507ba33bc3e8800d0022053c1758e7a804f019c0358e75050605240098dab047a033c013817d1cf9009e0678e6d078a01cc740806d00ce004c6d580112d1e3a340d58e8907960f447428e83235a248c01385cf249e39c20d5c073088a3a02067c0731d02116474483cb07b2087474240738356033c11380731cf9089e9868e85002636ac033806b1cea0a0c11e829b02823a341bf8e7f044e1bdc39691b91d060f6c96b84130aea4a6214dc539043906ae1ea81ab1d1108760a08e8c83574c3474283df002636acb378410819f019c0358e75050605240678e8d07ae4bba067d30d02823a12039c1af1cda0b7cb27406b802636ac0398e851bda01cc742806b01b2004c6d58e8b2afe034a039ce8b00d60a6c73b829f1d1a019c67780731d02153c955892306923a0c2cf8579019e20dca3888511cf5033e15180131b5639cc13a823f151101ce035829b1cee023473e829f1d1a09fc0338149002636ac02f83d700e6033c74192d7067e44042ba8367035601643628e730e0e4722067c06b053639dc14f8e8d0af201cc0338149054608740679134843b004c6d5823f1ce6033e0fa934a80e7004c6d5837f1cfd01ae03580670292004c6d5805f002201cc74291ad1d06023c10e8e81019e0f3c19b823f028239cc73d8e8d273a247417682870a6e39f473681af237508760398e8500d600441ee80db00563a2c2a792aa819f01cc742806b00220e5c0678e8907be55ec06d8e7702823a342bc821d07be004c6d5966f082d08760a08e8b0c06166c43340cf80e63a1403380131b560e140a08e871d1a46241438337079e023c0a480131b56017c360873306e20a1c0a480131b56017c976870b0d4e00340088537273a39cca3980b71ce20aa48d840b7850e141c15785ef081d01ce74580730645019e73c8e8b00ce02dc74280cf1cea0a5c039c54f00e5033e05b8e851cf2019c03680110632033c1e683c71d1a3a0c14c809701b5033e73c82bf043a39dc14480b71d0a033c0098dab00be0c8404686c10de2201416f800d002239f41a0c2e322050c8610e87d51cf50c6610e8e7703da0a240098dab016e3a140678e7900ce017c1e283e907c60fac7448e831d1a462404686c50e0e01f210ec0131b56087411d8e73016e3a1417a8e78843b02dc74280cf1cf2019c03682bf00220c8490b8319078a0fa41f183eb1ce63a247418e8d03d2023c148918904390c8673d80b71d0a033c73c806700da0afc74580131b56017c0088e77011a0a248e086f1231a0d0419080db078a0fa436291891d110c8673b809710ca0c8474143419cee023406780131b56) (ReplayFast.packedGroup 6 0x3f228acc4a926bd3766a8e8f109baf376411c8dd69da305840ad8ed0a28312041d451358a2a4eba3c9c5150f2544c611f8e18a24b07548a0511f84ba0c5a886c5a326864d22881d38506311e963d290e39cca55a486f50dd8c6618bc31a856129e2587a3d2c7a52c62396a86dd3a512050d3e1a792c6a18319d43054f7581263dd2833c6770a11416e2d192e4a04303ec1974fed87c63fb280bd0d721c60dec8724e938112023c7494fd7996e322463194ad185910c61cd84309f770e6c2424fb988d62b1a7d2c47d0a113e6647794ff0d153d9e00583e726353d8e02882189e8f4c6c75e800a9e8b0d5ca7b4f43881a183a127c1ed0512093a7a0c259248d08deb38854f006208dc062823089e302542784f3f8186539a298c515041e14c2744ce89223d3c8e211845e81a7034c4a34ee7836e0cac8cc4ee58d16552434640398072039c0ae80788deb053c0db8fb68ddf1bd43774ee386b61b640a04ed587fa17da1e3c0e5078d3af61f383a89b8f0e2c1be8dc69d1b08f41024dc39b86056c76a4e8b82b236da744d48b28bd3a1e887834b08c13a1606f93b4878f0ed41e3912c9d0757f44a44e819dce55947a34e7fa70a45620d4c1a1035106ae16881aa9cfb068c8ea4e7b811a578273cc5a12b2910ae016842a9cef0eccb404e7584c64e52739c5672b3139c615c95b09cdf0f9c7714e6d8b4255ba735c5a51e89089e0c082269caf194cb044e558b425752722c0892b7d37de08592709bdb108c95f442b803610aa292c1552a490b3e16785249b570f743574cef81ea530a59cc3e3124611042ac87d11671333602a9172835303840e3410f8352043a1b3c33f06cd332e0d9867f2791017602e9627070a0e041be8e4880bb0174665838b070e3952665d0c1071a391202ec05d21852db61ad846b1e85247623a8cd90eee1de43c187c3249a5002444c54b04f921b67eb866490cf18d4316868d09320c4a432c3f90fa9214e2e6942e905b169415c854b1e891fde9fc90da8fab50041ab95048f9f1cfc3bd47cd853e24723e5c66b1cc91ef632e856e8f6716cc3c290ac8f63459c18947af895a457a3b7c3ed0bd11cd6256961a8e6356b4197472588de4692385c5152a1d1c1e2388f288def0d8c794405d80ba437237ac6f5198e16e466546f58b5a16cc66146ef9992333c2d58ccc8ddb3eec7b381571c751b7e11c80e322751b5e32b84608dab4afc1d280db02e3135c0b846d38c7219347f686368d9b16b444494068d9316742cb829d0bd51b0e04691de8d5f141c8d745cf88c2044459b45cb8c5e1706ac18310840f0974103457d8baa45a2013c301059a009a2b4cf9d1e9e055c70842c787360b1c2be431986321a322b1c4d50d19155637d82428a97085410c85a523f514be92c927289770d6421d449b86b20d5c607444f8346071a1fad28d07510f260af9260869f515c99743418ca2133c191c5df0d110c6619583292a921a2a102c319040a2aca190c057251a0da2102c35504090c661ac820485eb16b4a8d42f38b8e50ba15fc6510d190aa61e884e709750a6e0cc804f032d093602f823d05064612125c35b29a108a6089817e844f044c0da817e844b171c963422382ee51749c58198843b168c12c827a84030ff42f941ff8f061c54a05852e83fb07f47cc902109d240720fec1fd03fe08ec7d284e920b507fe6ff84e91cd507f6a2790568397171c34541aba87e23bc08c93a505fd067e2e2956c82fb169415c86128293172c940414186b614b209fc56921fd04c6017801f0261034e0958a4e819f2db45aa83fd165503062a78922817357fcb0140b7812e0f949c3407b9ec23c640a98e3280e7264c4cb846b134101b6316863505f501ae15c832880bb589c1c48e56804f18e43278f2322ee4fdc17d832900ba52da010c5a50825004e28a959c80233d8c7a0400fab062ce2006c5a32bf209dc2d493e88017168c12c859c801303b4100400581de4a8a001c1ef0bd60f9c2ce4001800247940008027017e004c6d580111cfa0a14b418e791d0a09340064001804e0004002800300e64d9a002c07b1cf2004c6d5823d001e39d2001c001002601ec013810700163a0c738806b1d0200147368dab001239d400186a70d9a46844918537044a1eca005c0051cda004c1e983d10041000e73880091cea001473680131b56055c03d8027020e39e4036800100d63a0406e80790016000c73f91070a6e067cae8400980da009c062965b000a39b40098dab02ae01ec73c802701ba51cc35391dd016e002473b40b780da00040358e8105e643b2007c07b1cf200040098dab001e594a03dc001004e04140398e8480db00040358e8105be01ec73a806d000a39b401380131b563a149b381051ce21ec473c407b85be02e40028e6d004e03740098dab001e39cc0398e8526ce04147388e7902ae51cc35386cd028901ce0358e8100db004c6d583cb2ccd01ae0028e6d004e004c1e483d707aa3a149b380219d1a0084744400f83ea009c06282311d1650cc2a4927f1d0100260f5824a80030014736802701ba031c0098dab00be39f40d780011cf204140808e851ce2055c0048e7505c61bb40368e728013000473c8009001b004c6d58027020a3a148f581ff10d9000600480131b56000411f823d016e39cc0fa8e748003009c06e80131b56017c0028e6d1cfa)) (q (ReplayFast.packedGroup 6 0x5144705823d1fd53f7681791311fb93d4ea47823b071240226eccf53047a37627a9cf0702a63d4aa5cc36300b952de1b19010855f0a0c157505186fe414a816ce1920920e2482a470fa0a23862157c0e9047a01e6157870f00f140ae815837f205926e64d689cf137253f44ce54618b5a2752828d04906fe4142a2cc26129794fbe9f793c29c8f387472885791c8d38fe71f9460a5b3119c1c5838525b208fc802545587be142a808d45520225162a04c07704091b661ac86d9281152d61fc8c40a02340441bd8e2ca95f0a642f35449aa2652fca2450b39bfe42cc6fd53f5a7ea1982a54c23f2309529e30d843a82830504ac4519b87fa0804b11887d0bee56d414381a72335527604a809104f551e603f8e10a66f2ebc8f88bb0a1774a1c8e995ed01b51a5698186bb25e60a3434a4b798b5a4f8a5bbd0bb16ee2de45bb898b16ee2fb45bb8aa50c82197c3e087570f06240430d8a0b17912dde99b8b771522145c1078afa964310ac5905477a44201fc0409514a8e700748a1546f9f8a288a1bac3750add4cdea37933717894f5e03b93d6a8df190432f87c10f06190428b923d11a22a62729ce530be5513e8b58c86a86f2ebc1cd8bc0a66f190432f87c10eae261c514812b22d62f4c6d984ab084605c42fc8177164e53249469336a867100c60e44dd89be13722a9c62b0aa528162358a048f67190c3d940678796019a9a9c4ab26a549460639250885700bc2154e9381163a4aa13c18f02692ce61a28b388dbf0a0c36f518580be46128e5d3852395088e2558222849b03a412641cd81ce0732a10c0d52a9506b60d695a4a3bf4e148ef46d588461b52154c1a7055100160d3800480cf069c033540b8b465632034d38500d149460669250a47f4e1491f435186a214642964bdd836a4722581cbdd0c2e2c0a85dc46f08f6260221bc437142942d61ab8c0c9c8742ec721837f21694fde86690790be243629f5c3592c494fa6237847b13652e66017837517314f762d693eaa79340c415f520983b212b4904953a8647195c191834d1611496e8b5935524b64eaa9e3c47912b10b9e0aa82e6a77f02641e14925924a4c0c48653bba5a20cb29dac0f926cd4ebe2d68cb4894702bc25150dd8c5243729d4c41d277d328e633847313a931be637846b19454e8e0178b99884a2cda5c8cb9908d62e429cfc1cf0659332e1ec8ccaa72f11cc5235395a9620f02930c2b924c14d9e9b38276a72703d413c538f8612440a9c6c0f924d53eee0958fbaa71307640b55387a452551a9bac05100aa06729b7c5d3285d4b3626a92cca2c7198c3e087570e2a458c16e4fb99f722b72308c0d501860b0a116c22d0bd10bf618682fc84bf097c14a8610a6db53240575367a4d609e29b0d3a1065149ce32a9272a6970f7c3055347803602b29a1c06d051505c62118170a65f030c06384e0827f0b340b5813ea6570b3409fd43f11de459c09f532185463d8a98fc6750c254c3e7b081571c653d8e13b8f6304f14c3616682fa8aa718c42a98464a5ef19e428852ef8c7a12cc8a552ed872e2c9a975d40307da50ba3d8c7b105fd457e2598db3191117861f68b088bbf17842ef80da9daf0764256863d0a220fbc8af91e68baf17cc14280f12b2d1176ab685d70bb23b5c06d413b895604ec211883108fe36c4231845d06ea248a8d9c5ad23654b9e2eb85d901b54b8e13c91271ec54b5e1669030a5674acc3e852bf8caa500ca1795f111dd4a8e07a832ca53f171c30545638ca6158a94cd5d30d154a5e3c087952a354a263289102a50319e413e41dd818e035c0ee527f82de48a27ccc6551f31137626e80daa14b09c4135832d03060c527a5c1d5039e5434aa880da9be33d2c6f84eb5a14a0ece75a83b507663aca75ad08d07723ad2852ceb7214a0edc847527389a21a32191c65309ba0c8a938c07f25b515de26885772a8e48723bad3851652073c98e87748aef0af42bb5261a70a47fc1a74577a2a648742bb44f182d627fa00bc01709e13dd600b8f74a207005c8814ccd802e3332772c0171dc91b5600b86d48633005c18c452f802e14ba05bc017016d148e00b8522a2ab005c8aa4149802e05221a7c017069d46b600b91ac9613005c584525f802e4c3a92cc0172a61417e00b905ea4a3005cb03524f802e5702926c0172be948fe00b9478a457005c9ee5229802e555a90ec017265d472e00b91caa42f005c9d45215802e538a6f6c0171bd9484600b94ae9653005c5945201802e4d1a8f2c0172719477e00b94b8a3bb005c90b51d5802e4e228e9c0172429472600b92eaa38b005c99551c1802e48a28a9c01722a5448600b912081b7005c06d4033802e00ca344c5c704b21a228cac7970f1d1a268ca8688a37712b4170935f09892db6324929e8f6b468c98d41418c36050216bc2d70f6928161ad8b6d0c2a185c502852ca373510498f51b38d3e557c2fa5195a52e465473651b18ade464a8d7c39b26413dce2d085c70b2e18ac0e547df86b60e6c3ef8f7326413cce3288f3297d309645f4800aa357163418a51a5a9a62c9a8d1c01724b14686254850aa3331754ab651958a4e56a28c9c5a12ae11f663c887d8a31b4eec95d51898d3e56442f9517f90fa52fc10051739be638dc2748e329dfb33dc33d4eeb82ae05446684dbf9dfa36fc11d8eeaa2bf0a8c9b84fc986fe) (q (ReplayFast.packedGroup 6 0x4ac44e0400d90b2181c00a800d10b2181c89c87c70d3e005432e89f31472299c547820c801b44e43e3869f0f821e0ca7f820f27864f4c29a8a0f06b628fc51e800d1475283e5268a4f1496003612c800c90b3181c00a865d1ce239ac035830904a250fc98e913717b9215689c87bf21ea1f1c34f863d156e2ad442c8855103a538486785ad1ca5181e50791390f8e1a7c3e08783002a19743038ae113d6083c9e181ff01a62a3c4a24ae1802a283c30391390f8e1a7c3e087830cba050452789ed151e428c5264a8f825e0964ab0940b043a0c2400e804723d600342b5917082831e0c0a04607a83644e43e0875712822924239860708792a1e52689f506b629b61079552941f00547388e6b0572169432e825100d60c24a1f931d19de06d40ed91c9003637f4536817f283e130c313849e92eb546c47748818ee204ba3f1cca518762814638477184b22fa418a955b07ce49fa34cd49326ba4bba25ac2b923cd0d761aa93d6841b296c53394ab14c9005600a820d165a505c59e835b0a6a1e243ae835308e625d21a9c35b28fe46e2106c01522721f045438a0e802b2d8400a8b33140e18f445f86991681082e3e083572aa504ee5658ae1140a2aea00aca8f0fc600545b08b57165a281459e40158fc6083400a9139150e1f0200ad2c5140e44e43e4877d0f821d5c38a85370cba2d345998b0111062c94440896d096a1c14095882314162d0495d835d06a6108409d816b0416005425885750ee221f4a428d01063616f23f1c7e3151f2a3c507d1390f822a143c18a7d14fe05061ad81408fc7283c25687e30cba2d841078309238634c4a4b8ffa941f283c3f1d1390f822a1c3f14ba586b614d2543c783041e539c29a47e38fc644e43e0875716662c94237835523e217e45a047e3a2721f043c18a0708721f8c29a4a5d88ea3362106d571174a29749bc820d150e1fb4107846b14fd2a1e29a88dd18de44e43e081ff08662cd252ed57114ba2e9432f87c10f8e1a7c71a8a8f02d654445458a870b66544aa88c5a129d65442abbc309065153ae0bb94650c520c4a71ace3510be0d8c32e83092af542ae18490aa9c6b55c452e865d065a0754910830908fe38d252ed4eb041a279450195fb14b953ae5d2865f0f821e0cabb8a0714060d6c21c88dd147544c689894eaaae30d8c32e83092ae2470c42f91c30cba55ee2b79095040a488c8b855718cba0c24abd55118eae0814ab89510aaff00b40bf557b826a15bcb228f1caaef197c3e09577140d55c63c19570841b08345a655778f0610e429a5571a8fa4d6459a5455a8aa1442ab7d3e329ee55ae2d4956aa73750bc9cd9298a1b7195486d88ee94bb11ac52e5569a5d61954a1f816f249e440aab2c6552531557e286843f0a21555e26a94028633195418c554f87362af2837c3092b353fde07e827c9c6b3fdc71a823f20dd552e0ed8148a04340849105549865a44dc84e91c8aa8f0fec613554189a2036aa9ec1bd01b5511e06b9446aa4b4e941885419a74a3f92996d32d06213fbe23791f09c5738ac7f7521b814a486a064c0c9017e032c0669419222a549271fce3f0bfa0172a98cf4301b5517e2a0945ea0fb195483e82feaa4b3f84ac0501786c615bc80b51c78caa0bfc224868c849f471c1275523937a0e6c4d0551d87c20f7c347551b84ca479aa8acc2f19160e6c65c551394fa2a2c1008a82aa232b048f88ace9cdb4a5c9e1468984b239b434452b7a24e4adaa87c5dd0bb6036a8bfc7770f5645fa85dc5a52175543662b83fd18194e9e5508a99153e281454d53978b424e9a49fc93f08f24e5aa7fc9f313e227b450289eaa7db0e6c8ca473183821cc28cad3ed232a5442a61cc5b06b63092a19c3fb28652c1e1ad8b069cdb18ac73651a398ca11b464d517da5361a3283ec4530d193f261d185db0b2d1a1e34395a90b2d181e1aa8359147112d6ada84b50c0d23ee47d83891f913fae4ea8c8d22fa319a7e7c9a3136628144e54fc393ba277c2d689e29d033a04a618dd09bf73f0c7e783891bf5161e29491a30b0e02547f54f8382ee12ac21483a7094928262128a0898d33e0c83e8c68a253031406385ea8b0f07bc8d185910b0e032c89450c5a3c6118a7c1cc791f0631d280bd01729fe43441c090c4a9ff0e1c1be90de81ef03dc13b54bda97a31941aa8359185d52f61ab835918211bb633f86eca253149c7f591290bd54ebe2d593ae9bdb05c4a5e8deca9e32e9433050ab8ae642aaa75cc5306aa3072a73c35706b22c7a898c35706b2301a855c47f283a42aa844cf6121120b8c81d502da26240b2a71c5110a16041494883df082544f626684c922a5415611d90548caf1504b2445cf8cae44f42e74edb847a41ea740ce8102ba055c76d4339867247b47344e3f9c7e55024a1c2211285534e6dd82391b7939a673494d307160e1c73254d39c9e0e348684b45968a2cec2388972a1cb43941fc8403156d439656e90d787f62ac223dc47b12be11d44ab4f719f8e393c0ab8f7088f711ec23b8ade9cd3435c87283891cd153460c8832ca98755946f4400f8b8a003caeb548fa91e271c1fd8996a97b0e8406d502fa05e3842a47c3f90806267aa28d03d02b63d3a70ace1506fa384a898d1311c2e0e2c8235131871a0e1c709502fa06e0e0c81d4003800616627f5c5990b36025c8d14fdd9fba) (ReplayFast.packedGroup 6 0x82c25f8209063619049e98a3b0a4e16ba18dc20b142501161058a21041616c42c1820b0aee284c32082cb097e082435195b30a4243f433085190a361f043e38835140228fc0ff95530d3e4c6c8cc8045146a16a4521812921ee34048ad85f30d2606cc18d83cb01e21afa2c1c583041616c650986410b5f12fc10490fd0a2e28f22c1c4bf0b4215dcaeb8e550b8a085415c8b6704a63d0c8d681d3263915de10584bf04124f4c51d45278b8a55b410a420b841612fc10485770b06149c2d745838c82198487e87c10a2e2a1a2bbc4bf0412160c25f82090aee16be50a8a05142d160e29385778c824f4c2bb86610f8205047998a4a8aef294c1ad937a8a4f4a8450f420b897e08241059138840f0b4c10344d1803e3d1a25fc00d14520034510800d097e289c5028a22897f00344ff84bf2ac24a845168a330c7a2d2c1ad8a2288770d6c21d44cf8a42497a25fc00d144200345bb89ff0b4604bc12c82a314460d6c0118a2b2bde57e40cf8a330b52456c517447993320d544d444018c722822103c529040d0fce2938fc886bf02fc9c342238526332a106d2bf287d01ce1bf8d80801b0034106835f044601cc1f982b70cba55a21f9d42f0baa223a039c00d041a50bc1af829925d601cc11194af07e6168c200924d039e472404a827a88030adca17829928064ee426e43f3801a08341af8073285e197414c82c3020a500c32a82cd2a4a471c17f8459202d0d7e006820d0446500ca17832d23fe073c00bc01711dd032600c80c880e70034111807325d650bc179877480e71974039813b857255da039c073044605ac112800c80e7003411193c100e650bc9759273165101ce006822327821974039813b278217342bb81d9277616021a9d1930b8e168415a860b0d164914317963f0625088e006822306a608341af83afa5d6500ca1786552ac2586447782cd287e4b5c128889524525524ae9827d0cea4864aab87b086bf00341069403285e4bac11192732c3223bc9c3801686bb096440f8dce86a700341118e711cd6094498e909d23921744a8e8b6684470034503820d0446500ca1786550cba23bca1f82492be210e409a85a91cda34ec67b856b0baa2512111c85305e6500ca1786552c3223bca1f92d703564874af8863b02fe19dc966420d801a1974093413b8d1e133c26891532aed049e329938e80e7171c94a92451186133c2689153236100560bd8314801b08340938073001a005409d820f0446309c6098c3f08d643ea111c20f0446145c9e18afb21fa1e043208795172222fc47782490b063f3c23c8c828447329c5028c74802b0034093820d00e600545748c311226245465d8c9d18ce11ac33287c10f8e1f243ab869f0efa088c65f82011daa21f4b11919b0b6216bc15381a70e0a12fa111c9170b4a39c47358f8b04aa094405389d50e0a32346f69216841b049c039800d13f629ac1078a6114e6145c57d84791295049e1068073001a049c55d8acb15e254d43c4875d08de0d4a093c127041a01cc006820f0446304c8bc812b1345088e0ec84ad044631d428b93c322f243f43c081250c2e1d84a2e819723e63142111c35b028221b429a87c108ce1e2c33087af0e3618641f782dd0816049404c953a824f08340068126841b003400a807314d6076465d91e7041a23bc3038ba104e21904a9d93b7024a05dc7f5420d9862319c8f381d90cba0d84111943f191a05a46518703295901ce00a8881001a01cc1068a4314a62814530420d802a01cc006820d024f2d8c529907522f101ce0068015110229aa006c073002a003444083af22721f043c183f310aa44e43e3869f0f821e0c31e814106ba100489c87c10f0605041ae87bf21ea1f1c34f863d158a26b43f188e111be5434107923d08f23b542db8201229614d40ff85190a360a1c15384b706be049c8cf44018a2e52ac5a843f3910244e43df90f50f821d5c31e92c507e630b44cc8c2b181249d49588a0b09622a3460b43f3a58a44e43e4877d0f7e43d43e3869f0f821e5c3ab863d151e2164507881d0b5a5384a559275266617cc14288f7138206cc1f984012562531a507d2c51932283ca5184ef15c2322242cccb7192e273cb11885915c30704567c4ab16412a3e6298c6329563182507c4b122be3262440c12f043a02443b843af80e6003489c87c10f0600541068881075e215642a820f278607fc4ce812b18190ebe32e800d23ce0a8c00a84ad03b20834590888100e644e43e3869f0f820504507826504e223bca9d920906120494946930703fe0ebc10783b30bee2b1a507c20d0c0e098ca9d812503fe083c56291b3158d22060398015001a08340ec84ad0cba2c848f3888111de0d82440c1d922721f043b187570cba0d84131943f2a7605a40928fd71dae563c233944f18c1181e25684b58cf618a4188420da7822202039c20d002a39c4124800d0b4a12d415c91390f7e43d43e087830c7a1974a75812f0c0e283c547869908f201ca547cc1921462aba507d1390f7e43d43e087970c7a0504507851725e648f4aa74a0f989626b423c86988c0f1e0c1ae8141132e4ac460a435d98ae428c55f420d801a00542d284b5057244e43df90f529d604bc962820d0d32305c89c87bf21ea1a645678c470f8e1cfc1ae860690b3321c3828c608c0f26dc4e794a31351083631e8c5318fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc0b543a5986e31048568c4481df558410a800d028e0e94477825b287e16840778593059a0bcc2c083f52ac208542f780271c82133c1f181351d063bea267cd330cf6125c8b3834b221e4d421f1c57505be133c1f14581a8ea40c422391532a61133e14983d9285619fca9343e3852615d416f8d390cf6125c8b38f4d035e0c7c395872d07c60f5c887901287c70a4c16685bd0a6e549471243a587ea03bca1f80d707c60f941d28dc287eb23bc07785930b2a55840a382150b4217bc12d82cd28ea50fc013857505be05bc14783c51cf20f8c1f283db001a160472083f50b1a133c811901f0b163e6a2c6cf9120023ffc2c5c4e916a9133e14984cf0f421c9c18f942b034a3e5a267c2930b7e16f433f85372026549429c8fde87eb4e640c28d310cf50a3e8aa822783aa036a077c147059a51d4a1f8a0902de03bc2e4814922a647fa077c2cd028e3954a928a090b4250fcab08215004e15d416f85970c4a18ac33d82ff001a062c0c491df030a39041e2832d01de3f8c80c90031d4e3e6c031828f011e089a077c3c507ea03bc7e98e9d1f223ff4031829101c2133c80081a727221ac46fa40ef8bde0a4c077831f285606947cb84cf9d5658f2077c293078a1c8c39587290d661cb42df85bd0cfe03bc7ec8e9b1fbe3e3c1fb8eab076a3f6a077c293078a018c29c900d011e03bc7cb84591f2503be0d286c501de03847518ea51c463a821faceef1de63ba40008edd0526023c0318227834a03849704147828e55842c14147844e558401381470ad60b0e10a8e411a75051e47782cd044e54941149561287e009c32d81ab05fe0534161916707ea162c31b814708a61cd472943f5899e19ea161c8ef059a133ca08858b0cf508a632d8902844f55842c1943f2ac237f41138e350a42196416680270586459c11490f305fe18dc33a8e8325ca152468142c3a87e55842908659099e23bc12d82cd004e05cc1fa91e703b239d4161810525b64c1caaf94bd0ae6361431b43f5804e38d4ab08e52844f38d4af284cf11de096cab0943f004e163473783f5058619ec1968227016e08540068cfb23ce394e9ec8e4116be2cec59594fd169139067cf8b5e87eb38d426780c7018623bca1f83f502fe00bc1d443f5818e47fc0ea8e7507ea067267dc2151d0633dc67d941716bd38d645f8a09aac22822267d561099e22fc504c0270ed7085425f8a0c899f133cab086790cee2ea40138215001a2822267d43f2ac237f433b8679059a51d4106817f21e6006c01784cf035618ac3b5933d07521b223b5d43f2ac237f40bf8677059a51d4879801b005e133ca929279004e0cb43b5856b1c633f844f24dfd8c223e8a4b8d1390f821e5c3b1839b27e24cec30d816912e20c5260ac47d18290c6618083189bdb08240064deb859a284a6f3c5a104b20ae47388f411ec6215c31d805103f645142978f672889377e31d8f469bab1874480400f8a42003a6e1d16721e64d426dcc3030c9e0c326c5d0811cb608f48294cef81ea49aa66cc29f05de48642a482e921b9333614182392989332e9e495428dbf07a436f82392c25044e0ce81990226012228fc51f1625329e230846308464cba652d2212286030c00d814e801f159c0074ca38b5e2dda641ce311c6e120c6f54c71a86a4aac3054c6f8b421832615c6a306b921e628b90f910f21d923d6c35727c61eb429a4c2786b61b3229ec5150a79305626091a088af115c228912684e7576c139910a86371f043df876321ea0c6a5eec11526c92e460dc8f2a96af05849ef815b1d9d0b1606a82c48a4b379c7658b570a4a057c6ea4b579d963a2c6dc4b5196a23d5c1c38f5496a305647d683871f510b1606182c484df09bc1604b4bab063f82596c0d924192ca606580bf21aa4a1c1624943928624d215dc5a500fe488415d827c964339046e1816102aa377a57dc07f1fee4882570c0c5251d2a3ead79168951b017c0328e2e8bd70f842f542d185a2455a543c3ed246529ce81b83d5207d29869c99366949712cc8b7916a94874d548b6916a8a3b1474a6b4a3f80b200ca422c4ed108a42b242ac5b3197507d60fa8854947b0d8c8054a3b8b4205243054527a302436a18bc4ab02ee0c5c2939248946f16b473647318f561cc42794a1f88ee11a44c042f78c9e18e49a182f6942f083c4a64a138b72246c7364a0f91ba16cc7bb80a90f021e0c14790f50f5642b42f985f5096e5642500d41d08fe2802504d41d08fe52f41b1887f081e4332036c14d037201b49a84a01a97a1bda4fdc4711045252e1b187a4922f0feca8b4913859a55849cd48df988a0d6c63d488f86ae548243fd0eb296a32a242cc25529192156a4a93a10c1d1f8e049809501224edc13d47b186b20d5c5d7479581c249ea3bac173062d1dc623f941d1ad51c7e31485e18e3e0d3434685e10d151c0e31d8ccc8d471dc47a046958cba3cd2039c0731b151a4e1848d6e8c7700c47de45af8c7616bc32e90aa8c771974022800d0b06076425683092a6e09b48e14619aa1e556a303d2ed0d2915de2bb92148b8f36c40a782d5062516c690995368b5f197409d8583842a00322bbc25d247d149e1cb887e8a3717cc28cc5a92ad90c6ea49956b27e1082e1ac8fee83a7074caa54045808a082c25f820906364f4c51d8a01147e28dc2d8956d233216a48348a428637) (ReplayFast.packedGroup 6 0x40ec0638d3f000a40f41c683870702384481a9037208203f407980fb067a02ec8148ea91f3a410c2f884eb050e0d9c81f81e5034e1f44033845500c23d3a1b3c1092076001481e838d1c2203f48148381206e41041c390350176410c14383cd01f63e7427580f31d52022406e84591e9e01840ac81a324c50796084903b000a40f41c39035071a38440268381206e0cf43f04005800a4102033c10920760f2c04480dd0d3a531c1da8481221e40e2002c747021240ec06383670176151c81a844d088a18644918f4f207e03f407980fb20720ecc350806120523aa47ce839f0d621cbc0f280051cee019c14085750cfa48d481343678e8e042481d80dd018e34fc82187a1207e0ee481a9105067a14dc32b844d1e9e01840d88367081240a40808f9d0ad213a43fa8eff00ae1f823fad19d06751f8605f9200881302fc2048ea900a64802204c1092076410c2f8903f00c20374044822320650d9e084903b079a037407e80f320523aa41438089237a0d9a1dcc7a1207e042481d83cd01ba0e2470880fd01e603ec8148ea91f3a17c41dc839f09d210223d0c4450e8f0424395d03b205e1aa681b837b0ccf50e481a4367809a0e7c1da836720710e7e72c91db1fa1042607f810906630d8c9f341098212410c082902901fe384407c8ea90e561aa474293730bfa1e4ca8381031f3a199c0418fd1018e031469f87a10176151c2f2903f206a113422589230bce0cc41a48f4f207215d41db83d117ba0e7c77f8d430e8d1aa6084904301fe040c7ce80f91d52031c06286a70e5e1aa477f87e1207e1fd44049035208217f42a385e51246179c19890390aea0edc1e8839e90130cf447e47f586424f9a3f0ce110f2640f427d90410bfa103a3d0c793088a40f23c9c38b070a40d482080bb206d199e0d381a30cce40fc7a7903d070a116481b46a98d521acc6fa472b81fe38440818f9d08af058c81e856902ba3bfc1d8c44d02224c1c9f3410981fe0ec49f38457207a0424339c445207d04260829029050e03fc708805f01f23aa404481031f3a03741ec81a70d7e1acc0848df51dfd04260818f9d034e03e4754808901fe38441ec80dd020a40a41438457207a0ec481a805f27ce1cac33980bf1a7e01542268f4f0882112c3f09127021200cc1a292dd20711cae07f8103089a15a222bc3b1206a03fc1c58e10876303fc70883b1206e115c1c2903c8e470c8477f46738112384402f86bf0d6640a49208fd088af040c7ce84570ccf069c0d1903f08923d3a22bc3b1206e0f5c0829029050e03fc708805f01f23aa404480dd0d7e1acc07f8e1101f23aa401b80dd01350ec60829029050e03fc70880f91d5200dc04481031f3a037406380bf1a7e0cf489983b1088a1134220903f1e9e15a41ec81a7230a1f847f28109224e28fa1d8c33d020a40a414380ff1c2203e475480370112040c7ce8d3f207a058c33384591e9e115c1e9903922020ec42408f8124aa23f477f445783460cf406e80bf230a1f847f2810908ae28fa333c0ff1c22040c7ce903d02c60414814828700be03e4754808901ba40fc27383d9034e498a30cce11207640bc1c4910520691726681867a8b7f05dc886426d9df2374411d8f0882732fe45b2826d027204ea2dec25104f109b61368a6e8b2b168c12c955b17d2207c40483e722521056888936684db331c5b2813904da031406c825105620c548f38177186e10546508c8f07fa16540c0818313b236c4923827519860eb41cd8f7b24623cdc0a98e5c8b2b2d9413682b1065909b66638b650b2a035c0b7831304da0c543178ca11e7e096420185e70d162d940b7831504b204e4876826d19420c4c31a8ba319921bbc82c90bd05c63dfc0df931921ce12cc647459596ca16f42ca8cc30b464c5c12c8633000516562de85950b7e33246638b651242328448c8c8f09563c340bb8635224a4c6426980da8b7f04e41b045bd96ca248458480c70c32194c94c459596ca0e5c5f491a51986323c1cd8c36860f14cc3ae94a68273196c09c41ab830a507a09ccaeb0b7a0c1c07788ef13b206aca1f8139198e09240b48cc305ba187430f8a6f0b2a22fc3ce8c8f0ed243e461b430795d603bc66187170f0e428c65941ab825631b209cc5ef02724c745b2413996ca23bc66393a504520c9ca1f865b03562bac2de85a518da4ad409c9365246215bc789413984fa03d409c83071df916f61078cb28b2b57642bf9315199116360ec84ad1cd64dd4416426da3ce09b415c8b6484db2d948f381d9095a0664136827115d632cc2b5820f1a762ea22c5c0e724c5116e4bd89d1139e50944ea43658b620852178c2f10a1e0d94aaa866706710bc6287906705e255521b2c50f20ce193c2c5866c8673116c23184270e19084e32386431759074e1b1850f0a1219e4256858d097e48c419c8e691c7e1794018801f0426151c1f585ff0cba4a840e983291445084e7348e3f0a8e0fac25f865d08de4a847df81d38bfe084c530923503a60c3219cc01900560ce41b285e51c7d163628484ad0b1a52f41b18a310a1212b428781db026a3a0c9108f271e520e346e2458d8a1219e4287858d0c2619b4339864f245d1636833850f0b170bc41b1858a85e31794338864d005e109422f81b705e2053a2c5c4f500b9160635b8df4899f18fc3c987f487eb2eac2d78b9c87c7)) (q (ReplayFast.packedGroup 6 0x3bfc0a1800506c640d4042903f07a20e2c1c49041207a40ec22683dd0a0e3d3c20b810b0362037c30491a701d240a2042c363206a0e7c7088053088a03ca029c72b23b20cc2026cb4f02fd011e27f9498800f0214003804d1d52011c81a805323d90216003872a808f001c0268ea9021240ea003c08506c640d400380392072013c77f80471d520edc1fb86b50d661b4404e80ad206d011e1b1804700fe4f9a023c085008e00e481c800707a2069c047844d015a3d3c8978061012602f2010c0212405027602380392072001c1e881a7011e019404e86be8127039ca3c4085807240e41b19035000e013c77f8005207a0e2c70880851f02024c09981bb06fa40dc1ee80db15c240f41b19035007240e40278eff000e02147c0838b1c2204cc05a848122ce070493840b5a07a00e481c800706c640d41e8838b1c220cd40028d3f05521db41be8745073a40dc1db83dd24d2104c0d08ea8810b043424183c90d9655e2023c363008e3d3c05a8367010a3842079c38b207902d60c382852065011e0278eff067602d47088047076502d636886e7016a0d8c00381a70286001403793e720820f7438080df8c1217f40874007807240e406f8007079e0f4c81b80f3208504ce0278eff207a10cc01c903902863d3c085813281e740f400287931c2241048c785e4800f037c81e800720861e4c708816d000e410c06f903d0f2638440ef80072086037c81e87931c2240fc1be903700fe3aa422c80471e9d001e0278eff031a3aa407090330526069406f903d207e00e481c808f000e384402f83850d8240dc6fb80f2800f001c333418d800e40d406f903d28f2014c1f6400781be40f401c9039009e3bfc0a18433071638440c6800702670ecc1db8132831b00e481c808f01be40f481981a505260e2c708804f1dfe01fc75480e1076e584435f416d809a0eca06fd03f088a1cac81f80052ae5027607080e728f23aa201cc0df00720634339403982da3aa404e8f9d009a00e406f418d813a3e740d3816d1d52013c77f804d07b6038406f8143000a11347a7818d0fe905b60b6903b06c60ee481a41a18fd20b84a9f416d813a3e7406f80051a7e0f6c01c8345221e58840b69268813b037c04e903b06c640d41c48e1107660e7c1b193e7009a36ac06f4187a44640a206fc39f01bd05b642d8f7881bf38441b18085a07a0e2c81a404da076013481e8085070e40d2042c04d207a40ec002838d0109013681d80df0d52111481f80ad0d9e1acc9379035009a47b206fd03b1c220e241b19034815b013c77f8143089a55f47a7409d87b61aba023c04f1dfe0cec8978580807340dc1ed80051a7e037c01c8e112aea104c208903f013a3aa402380ad05c21fa201cc0e700721ab437483db000a10440a184e309f6071c0d3903e8073013c77f806f07b6001401c93e708260cfc820927d0c123f9206fd0370382013c77f8f81021a06840c381a90dca1b740b680df27cd06a60e09037030e38440738f8103420f6c0a18005038e06362718410830f3e041ed804f000a55d4208903f0a02061c7548047032e02aa06fc481220102761ed84e3000a06347ce85071eea09fc04e81b32065027681e8089013a037c708837d206a0cfc39b409d87aa019404e94c6831b02241ea8065009e3bfc0a18005034e038493181c704fe1b9c8d686d103760aac7a74187809e3bfc2718143030e40f42838f9d2b9e06a20c3c04f1dfe04341ea81ad013b1204880837d2069013e09a809d1d52013c0c39035031a40ec1c483b51c2106360c381b7095a001469f962f20824f9c933937e830f0274754818d1f3a061c7c081a1009e06dc1d891ed04ce460c7084267a06e138c0a18d3f01ce071c37386e90d56099c7e88083070a40a481e88ff2571099ea818d3f243e099c1399029204e29cc73d43b1800a0214037809d1d5206341d881b6813b0274190903487db47b41c29036876312b42889405088a40ba0efd1832069043e82182872051027604e80df01c2077c708409d836e001404e903d021e3d3c8db804309c6050c70883892076141c7ce81a31dc1043e04e903d000a1e7c1d8409d800a02747a7838b0f3e384204ec043021e1adc1be926f013a40dc81d83b720724c2c88783dd036e001469f91590825043e0db84e3028644bc374810f089e3e040c08f9c855b0fb406d41e58c764aaa0dbc005236e38441909035036e0e2481d41b7864258bc002926927cd042603f8108810b0214708414383ca3e740a1839f1c22514481e81611dfe08a492e414383ca3e74225903b0a0e103c0db8ea9073e384401b80df089640ec0f28f9d0bde41040a18609208640a4143809b0d721a6c15641dfa39e3e720dbc1df03ca3e740db8191089640ec69f840f24ce41020efc1e51f3a06dc0c68eff089640ec283903d02c251e20dbc44b207607947ce800500fe38440db81df0a0e40f4a28816109d63bfa0dbc07f1c2207947ce81b71e9e054c8c88efe89d7013c89f444b877240d400280851c22112c1c6903c88af4eb4381444b800a0ee481a808507de112c7a7844d205d112e00283b9206a021470881530e4510260889306877300141c492211c210ed6002911483cb07941cf8e10876701fc754439f800a48821b3c44d27cd079603781c108ad04261c48e1081e711647a740678896110495940058212) (ReplayFast.packedGroup 6 0x3ba2339cb571bb5198e0668523150d18ae0c081348c4308845c1453d86de14f22c2cb511f5e3d640a88f10899737ec6fc838b1f810bc633584cb237e17f417844f7a056383a272c5a5018a3cac15985d30c1e13dca4c43ab9cc2020420b434d8a9e20da18bd44b0755043e2c28797021e15d46518783069a145c29682cd09ca18841ad8317132918861a685850f2e15d40878ca3059a0c5c4d244e58aea043c65182cd22721f0cab381650736264a1a6c10f0b0a1e0c9e18209097d043e2ba84e3021e05ac499810f821e16942ba89991282261c4b889b728ca12ac21581771a0a189ca7a954d224a02dc593410fa2721f1c34f86212956266431091390f8e1a7c3df90f50b5a49d42f984e5069a043a310c63d13a2145c91e841e821f261c3fc810e8a070d5c48b41d38a06074a303cde71211175e23b8471013916f609589ec89d7506c23dc35706b228d2008c0111fca107a210c22502d5107e4ac894f1262253420f842112be11ec099895b1606254a210c95712a213ac4ad84210b4a4984ad5895312c245744aa442188422562275c9590c7225443f985a325f62204a328de70c7625544a981471e8e457423493fb0c5645fc4b0441f926212b44a68959083e56f4af1895112b610860a385172b3e16a48b491a8883f25644af895304230d64237886c828f27dc553814710d608449468577151601544404211828e084420f886b090e05ac32485e115ca18d4576868d156e2b1c94687df29922c9c569441f842221ac20f8a95059a195454585e1154d107e57982df0bae2a9a108caf504222bcc5728147024a44e43e081ff1bda2a9a108c21109d62a52108cac715ea051c0928487154e2a2c32282cb15ca2adc56e886906b62574236843d0eb61d7c3ae879b0e364aec104821111022bb428b86210b7a106c20f84210c0e2b4a275c027154d051e55384eb15e6121c56389f71f72198c54a86650f821d8c45f943f028e2b4c0b48aed295a2ada331c48709d62bcc7dc89f70ce62bd424386410cc61f243be8add156e439452e92ef096236cc5694673890e190433187c90efa2b743298ab722f62972275cac7090e2b74234895d025613ac0e089f70ce62bd4a2e8ad321ca292a275c4eb13ee19ce563848715ba4c9ca4f84b1156e536c56944eb92ba2b1c095848715ba11a431c8af514862b4c27589f6808f040c02346678b424a7a32fc21f1ea500ee01d94a8864751d419146578c561a1a30cd64b2345161e290858686bf030c1af45ed81de4caa243caa7090e2b1a2ebc5af15c9121e2eb8af308fa45dc4ae84871529175e4fb92a10bf22bd4569863d25622572243c9f705be076425684872a76065c03f8db11da647a42924487824a2b1c2438af30bae11cc3ae916b0bf22b4a243c125095a076423e8511182a1cd41ef8ad3096249940c3c41d030e11c40b484868baf1f24579847321dd16fe104888082e305c46d984d302ee553458445bd883a4f4496745b7a44647fc910458190ae05fa2b4c2b91cd639c403f94188a7718e40ec84ad23ce11f4a7142bba3b60aea289c5a30d3e1d3c3c3940106ae144cab7450585d22ce2280c649122513e616692f9259650fa275d465234a05dc9a980b10629133e15985bc827f194434582bf0baa135409f44b7912a475a227cb2d058a04148ee88ee8897083c29a93cf05b9105e78c866b1e71101e911902087ef387c3358e2887db04ac8c688228793083c3c188dc8773217c19443b58b66456a1d9cceb0763363c1bf8d84873f3a0c022941a873b3f347e3837f1bfd0d9e1078ad483d7274c107895e821f18f432f87bf21ea16dc3e087970f064f0c08782f524ea25bc20381eb096e206a1a6c665067f1f043c18ded27850cee3249403059a112417f433596860cc6166907c8637085425f42e786c64342154c20f29f90a6e17f830884e708f43f8948884cf548c4ee4213819603342f641d38a0a13e40e9860e83bf54b473c41d7ab8a29e20e3d41716c106b650b896c835339047fd41a18132102a0c6d2e72ad9061e0cc829b004303e4010411380fe044a0b6c41d0635050e28b8f98826703bc2d7410f8b5a33fa086c63f27ea14ea06fc0a704f102d671d823d20e502b6ab18e3a813b2f0c042c0b5157e2cc45c68bc301be54a4629820f010a0ae42d280ad04ee09f4ac1807f1c0201dc4d34085957e2e3406f8c5518a6145404e8bc3010a042648086490f021e3498a870a81e7476c57d40df81be316455f8c07081e0fec62983632262083c80389a723b601dc72440df9662169404e8bc30ace0ae430685c518ae269c30983ef22c2119c55f807718a6145c3ea8c06815b0cb405680b5804e0272056cc55157e2e3441b86472a52269c9188005059601dc121949b1c361be4891871d05ce386204ecc5318b602742d78bc2813b2f0c62d8b312ac22cc462b809d148e075c62992610a2e3d9462e409d98ae0b7c46788d318b2027462e913929c216b43e38d0121ee1a7c2eb409d96622354a1792eb0caa291c166834d2532332c5844093895616fa042cc5518ba233c4698c590b66021462d93d321ee47bc89c915b099e06cc3e3828304724622042cabf041e3154ad080a9060254a45c640538a3e08542b9830d1ff5013e25684be807308d4328942c800f18fc1094005873e384402980071f3a00e481c808f009e))) (q (q (ReplayFast.packedGroup 6 0x3ab48bb80d500fe01a42be89350c8e0884071832c82630f24a0d40e38c9a19b406a8ead2c8a03d42b685a5067214f4a0d40d58c9a19b4b228e6b0ad901a633891770d8100be33891770d820084098802f22ee19c4326813501aa4e8c33680e3064e15b430481bf005a006c0349592837f0eac4a18525037e143cadd85d71e490eae0a783aa864b0ae42b640e3a2ee193409a80d50cda18e434380e3078a0ce41e3832508c50f1e09a917710ae4a6c1d543398c9a45dc31c910906710f1699a8214875714944a143258c9a45dc19284270e1a0cb2192c857166d038e09a86870186038c42b814e81c71a1c230863524ee250c34d85e7047a37141e38dcc81ab488ca1c92212286476c8ec80c301f6006c0a789430b0a08e476e8ef702b23b32017c021026a0eac32680e322ee19b406a83c5005e0c942b643c5a2ee1c3498e856c81ab10941e28db11246115c0a7870d01aa035c1bc8349065a39fc38592932705115e016802f00d1109606180c724a6053a1e2c01b003e533c0a7433d8e1a03d496a40e380420cf409880630c9a19b433884250a4a0c9c59086870d360a1411e8db7035e33bc4918dc91b8a00040718043076e0f121e3c3871b950f1689683c7078a0f4c6e58dd30206595a212c021026245dc4a1433d8c9a45dc88280d707d2451c0a7845f2b4e3c8c879831282631934010863902621094883833d08ae1b74ae44457a87236f4783838d1e091096a1c81351b7a3c1c1c28f028263008409886b7010247642f2413182620eae9109143018e5902098d02d255604c47808dbd07163c1a183cf051e0e0e1c780418f87de292a08ac20f06b60b7438b87190f0e0c1a010c0210163193433691610a5e1b92010c6cb022a0084058801b005e00b49dc864d0c7219b4ac9854120bd02c601081150162193433684c922ee16dc29d83ab084a16dc29d818e884b45dc326866d099202c408a80210b6e0cb429d8425081e4ee41b1821500ba0ddc93f442586c60eac212936509cd109620785930bae3e521d5c40f06c6083ca19805d0996151c2a79169205a0eac11d84b11bca39840ac845a80430454326866d06c616dc196853b0042103c2a7805c804345dc6d88021022a193433680b1099218e4911853b084a053c94d917d2a86159422a83ab031e115c273d20703290eae2078363041e50cc81684cb04760b6c7318e490756139c898418f881e0d8c0c78593a91e1be20c7c5d700ee382a010c1150c9a19b41b191770c7218c43198541239a173c0108195081e01fc02e41158c9a19b41b191770c7207642db840f022a19cc2a0805c822b1934336945f270a3d2c0ec81cf0162193408a94f908c24c2c5934115a70a3d2c0ec81cf0c9a19b421181150a8e431208ac6350622073c0ec9177270a560c0ea864d0aca0ddcac280da816319348bb86390a4214ec08a81cf03aa4e1497392c70ce602c448485a32bf212ac2cb95830b2653e2058c63922ee19c42908673270a07540e792e7258e16dc193864d0cda14ec1b182150e0602c4946818f0302499436985cf0daa167cac185d71fb91b562118fed1db11b4e32686352b4e53e426991ab249519ce38684258236413a058d2e70c9a19b431c842501624c04a7c457d8ce63f72058c4ab28ca108c92486d503361184058854f054110960c1805b26a653e42128576822b1934336853b06c6045438786d30e3a01fc9109477287a19e4374857d194d1c7610a85250e051b4e326866d0a421c3c8bb86391b621b4c0cb86370cf212ac08d86e9166d1c3e290864d0cda45dc31c89090b4612ac37493a31e8d1ba62908547221e165a2c9c5211fda164c2b24115a2ee193433686390a420454a799365010214ec207836309920874381870b232e1ba2385c61106591c0e207948f035a1be670490070716406a374c081024a1ba4a1980770df11ba610780771be1132637487350f5e1324209810523fd1ba620783630e061ba44cf8fab135d1ba620784770e16318c60783f90dd11c2e23b83631f561c046164703938e326404285d70e03083c44546f98bae0eaa374c357081e0d8c86640a1a8ee19e40794021899212b43d792652a76104c05080208da7109c8bb814f0c224e7a2f2cf051e060dec78045c79b62465c0a79347032914be33c802b0c9a19b48bb86390a5e556436985e506f2248c06b85970b8e3a22369c6390cf214bcaac84ad084200ac369801b02e64792369c4ad095619e4326866d22ee2cdc31886d30b2e17fc9cf814f21891b4e3268b370c6a18c43699533288d14be9c284ad095600ac326866d22ee18e415c92611bce0c949cf852f029e118c65391e329322d9a297c02d0036454482f43258bca4aac5b3402b8c9a19b48bb8639005600bc00f93a306e618ec1a486e50cf20c94aac82b929a239aa192c9230a5e165c12d85ff065a47fc0e783248dcb18e49af95e324ce1ebc0b546dd82223a2408a46cf8c9a19b431c84ad24ce1eba365c64d281d1b06876885106211afe42b93648d733bc477b83871de91ade3878e1507160e1482241b7836e3fe411d8e368d6718e4a0f85a528f61ab615c81d28d571d443d146a986b653ec21d45318f0e14c2350d21300191a7690e868a8d371a6c6ed8e268d373b446ec45e7a3b2040c29245918b22179a339c68716ae19cc0aa8dd68d0f36fca69823f047a) (ReplayFast.packedGroup 6 0x22bc00088990c822ddc045808f008a19843e08763012622a497888a6822f4f0c97a930280a350fc24894028003000402888328003014445a8051022e0002042c12b01390006439833d02da000404281bf28c502160b6833d0002021443a81bf843a556c2c78dde810b022c044808d29ca111c12c8e90800305b4044808500020cf4047808d1d5e096475d8399074650c474c88b707563b1c0df87fa8757023c044867f1d920f8476184e911550e8e0b68089011e3a4c0b7833d09c23b1c45b88a9096622aa1ccce930c72022c0478089011a3cac8b484b10b520efc33d81851d3206fc4058801091620820dfc08f011205440af8e8f08923b12042c1bf02da3a4c0c48084837f0cf40b681bf01ae0f945ac821d074601540fd41bf875a08740df92e8867b05b4049935302ee3a4c94694c91b65062e97888d882db18e40c5816d07320cf44574399a8ca09ac18a433d86a2228c45488a70fbe22c20b6c16d0b4a56ac45b88a3115e022c0478089067a23a404e92f106b64d6a19ec8a90116023c044933b0ece1d3c1e0835b114d05b60b688b3067a022c047890711ea232498487491f4e239219ec18b02da22cc455833d06a3096418a433d811e0cf445e8919118905b645588b30126228c458816d116d0cf6045808f01124bf40b687492a5623c2147c5870015062e0c580858c720efc33d405180a2021408b8051010a20e401084670c720efc7bc87eb02564ce441e4117877e045a042c84900a207640468085125a224498e892b10de243c1078087146e249a043cec10c524c5a042c051095a021c1df889126621c7c5d4405180a20214147882900a2021414788f311c604ac2369338851f0a3c19e808f01160d44244933b0962193434688e486a3023c04487670e9e4c4c45d433d811e022c97887650eb20084233900f0e0a0d54400428f8042119c40588cb025622f4047808906790216028890511d200842338085101e04ac99c405180a20a3c31c83bf28ca1faa147c02108ce18e414783bf28ca20fc0478089106a04ac19ec3f906aa10f4a5883bc851f18e41df9465107108462de841e80a301444938849095624142b1808b011e05ac0bb954d224a0844495941f094618a468e903107ca4962108c92d02da231a028c849010e3e0c0bb889104b222049a48e4500a248020b6c08f011202349a692fc80831524a4a40238046084404e4023804611ac3fb402380462e0423a90ef0f8201041e48aac808311d45c090ef0f8e1a7c58f8ca31816067c60784030a35008e23a891d06ae0fe433280230f821f1c3e487830e961cfc3be83510a6a0eec1e1838f28a60f4407080410136489c1b840cd8b46024c5d884b302da18cca4140cb8be652fc2764097a73e0a3a04ac095012e032c0669284843306fc10c41f396b616b430a90be803300640f94339a5c609da19bc337079e0dc2192cc9f04422e5a183c65322050ab62d28e5723a609f2130d1fb04f9095e518824b808a28a20dfc031037d07ce01481f2837f168c29481be83f7168c10c81fb037f095c0df403380664804af4422f857215ca0ffc65b02960bfa0f9c679043252720f2d1d5033106fe2cc8ebd0b39061e11d900682e321640b541298b5e4b12071ccf90cf502c60dc82ac80d3560c42f8276805709541884021804200ac4f6841f025604d41b182050e0d00be1aa89fa8057008401580b10c7201a401784ad03b24f0439a9455099a2ea42d3922923cd00be20f802f15062ac40348adb10c204ac0b88acd083a092c56c4069883e00bc095863900d22ac4541890909562b3420e888104121aa456c4069883e04ac31c84ad03b21cd43d795bd17523054a2a84b1030e2a02017d177013a2a4c39a87af25421b3c24384b107de2b2c3228b5b158a56f453f402b804200bc20f847709c61934336917706c6081455683f92316103c2fe8ae122c200ac86c823515864aac8248539218500be010802f083e04ac23b8ab30db2222c55a85bf14f900be1b184e31f5602c42074021804245dc017941b00d2488ca1c92210102450c8ed91d9018a007435c822f060e08e47888f0b070e3c3a034d41b026a250403b8dcd08e22922017d177005e192c5cc9161004204a409a81bf2c8a07940f980e300d20d6449d85251b620cb4130831480d3008401781bf01c604a410795530df601a2071c64b22ee2e648b0812901c607cc93e8857041e079438684eb2aa638f46f086fb05c6090a0f9c20f03ca382cb22820f03e607fc123c3631c0907fe1c3837d1c124dfc70341f3826a07cc1b484eb1c0907ce051836300b5079691184f5065906fe0108135041e06fca1c91db23b21ae20dfc021005e04a48bb864b22c204d45cc820f1b7649f46e28dcd03fe1bec1c38dc71b960ddc9218068825345840948077128d04a6038807500ee017c107917712661fac49d893506b20b2c29a844b0f021e24094875112720fec28187ad1e8a102c11e85a9013655b435889450a2e0e642bc81f30d2104c61078b2481ab083c4cc40699a6e091a02cc4ff229d00be01091770c9a19b4017806901aa476c09880591d5a038c110902d03ca1ada02cc059042a20b42b6413181aa014493680d523b601a48bb8ead01c608849c6902c81c724d40958a1481ab19343369645064a038c06a9177067a0cb2071cead01c604c43c740e3824a)) (q (ReplayFast.packedGroup 6 0x2f3c89c87c1033e1e0c9e18bc8848726042138bc9178a2a6c03b820f27861e2c37f8243043e1092213c5211caa575c2e2863922c2508c739907f0a0a560a212ce73179245842338639178a10948dd8a22884b145c04e8865175d104695083e48213145408443e5975e027450f898107f22a6c5e2835707590f262e8934b25490c8e82690511c3502e633280b926ae4a8489c80b90cca0c8c2398990864744e45e780b98792198431f8665227219747b480b928ae4f6449f82cd06450f2689c92a127d21992026c653264e4c942b1816b2842137c0bf8fa100990006000858a8077000401d43c78002466a1e0c00124c5088e0008222849b00041264009800200221dfc0010e210cc6000891e85ef000436340bd800202f2178c0010d790ab600086c4845b00048c341f58cb254e4116855a82db0d6c10781150c3a187c29991f7087501a641b8068820f57dc09c40bfa75a1f8a033c0bf00ce2c3a05fc6492206019c33e82f680cf19f40b680bf020e019c1789554820f02fc33e816d07821aca05fc67d02da02fcaf184e5095e19f40b6962b1cae041c061834e820f19f40b682bb0b4a58ac8c086490d3a474c85d80a5272e07d431d810704c214ac0ea8335077d02fe1e4867d02da53bc1e380bf230203e41568103020a2b843248639065a3d041df939d059a18ec19892b6879319f40b685a50c72442c79543c78822526482540678cfa05b4324948100ce17f434540678cfa05b41b18e57077e520488e86390576404416680668783008433e816d0cd605f4795804726390bde17b835910760854010866b14790bde01081ab02da26944668abd069e01dc06283c10602500c429844905ed0f0655e81ab02da18e45c581cd189250542e68567088a10fc01c855e877f2f040b683bf17aa0c0ca1143bf93060d640d58649077e119c41191350eb50efe010936a82db0efc1e083c7079205b401084671076222c4b443c9877e2c3a1e3ca9d157a107c01084671076222a1e0cb47077f0efc6268bd90042119c0a3820f111626ea1dfc3bf157a06ac3249449159a4a840d543bf82da083c1df820f0042119c0d586492892222ca0689b5127a04942569265214a54ea1dfc81713050ef62078e64875b01dc1ca8a6d0e750eae3c384928747427419642b38ba60acc30643998256458a1b6c581287d0cf6abb82678caa0b342f0408f811e46642ca420da5420f8c10641eb82e248520d5cc8d15ae26fc0d5820f111631420e6c2210792083c2aa41bf87ee389a0d5cb6918a1062e175811b0e19060e5e28bcf0f662f1a0b6cc47041e23340b68c4f27a62f045978c49148a16bc0778659059a312c2f085171eca31420b6c5ef02da02742018c47178200842338c0506c6103c1ab95ea82db18e4623820f17822cbc52281d9095a30141b185b1134a044c1ab80771c0905861ef953c8277058420f411782de0cb40cb819927160c52054c0a9098a2d7a054c46716364f0439a913d23cd022653a8a710b5a29da024c94900920e5c04491a504cd01260248249136202244ee841f13a64bcc10787990efe3d42024c1eb12e602244ee89d3131e107c4a488ef12fa0c2402489df232a4fbc09c92891f8501262d28e71057251ec7b182790306451201ac117024a274c4c781d9095a268404489dd13620d6c01a8099033205a402489bd259e4594a564049931e07642568035013205dc0cc4035822e4a3447e89d3134226c41ad8125131e076405484e3011204ec21594f3009204dc74a8daf1d3e00d410781cc8277268404489bd04ce4e54967411793a6263c25681d9032e05a4a9d8099134202244ee945d137a099c4d8835b26b652b2054c94901521e043b089a1022e04944c7808913ba12b40ec819728ba05a44de94ad1361045e10a8209131e02a43c5871b12920764aa292bb12f902a64e9808913ba08249bb8357134102264e9808913c6263c41589731292023e615808d84b2373caad80a5062a06f4a8740898112168c4b94089800202244ef898f105620944b9894904b203bc4408b6b12fa08240458139015208840438a0f1391022e12c845c811325cc4c780ef0275000600080890cc2000431f836d0c7a190430b818b0116023c04681171136228415f84b1258e12342d485d529da227a08bc0010c7a02240b6866501de06ac08b89148357000432e92a12839045e4388929041e045a0c5c08902da00040c591392aae21c40d5820f022e04cc494418b800205b42d78089113a19040c541ab8002022489c95571229062e3308000811305b43e08797037e0cf4044879703164c0c00085af117e04cc423418b90860efca7540898f821d8c000808b011e0e6404485af031623aa044c08f011203bc477943f23f2516410a88570c760cb49b681b519e206ac0bf4399801a000219ec001121a04cc49240af891e02ba0dfc16d037e1f0419e8399000216bc3a5808f0112242c421808711f24bf44604399800216bc3cb808f011a4d14a21933306da16a44618914867b00042d78882837f1f043cb816d037e4c0c3b1808b011e0cf407788bf11e24bc4470433d82da1f040df8797260603bc42341bf8f821e5c077890b037e4ccc45c891482db05b443941bf8002023c0468f3d227105b60df87c10f2e05b4ab088b1260622ba0dfc0010cca44e445b92a1115611ac453416d90e6) (q (ReplayFast.packedGroup 6 0x16ac65f8ca301721f043c18493028d03f605980fd194602e43e08141187616cc61f40fd90aa32da012c6252c5a0d4c0129629046202cc109888d112e221c2dc8da8804b0d4c15a80fd0cee19d4012825f06ba477425a435d81b249441ae80d084bf0ad407e802506a658b48ec91191476007400d825f11de053a14dce4119ed009631c856f1ade58b41d180250c4618a431c829a874718e40a683091dcd0da61cf80e2856b0ad419e435d8f6e0fac860433dac5a085428f92a8856b18e4b168215056a0094311862906320cf40248e4119ae34c49cc8d1f05fe057467b8409297a34d21a9c6390add0cf6b168582863318e410a830919ba34c40028e41047616bc5424231ac5a18e44494025804a0a5c118801d006218e433a83690ade36146758c7106fe363a012d22500490b4e28b839b27fd0a663cc81fb883a1e4209fc2b9004218e409f41db88fa00820d4c5ad0f322bfa0a1c205211504a609480b316da319209fc6b30cd65872094cac10166319404e8129027e050c631840313520c0c03b8021149219ac59980a10779050e5e280b318ca236c1a782bd00b20cb209fc65322062f12094cbc50166319446d83188167024409480b301721f043cb8017027d04a604880170cba04a412b413f945a050c5144129aac227fa05fc2d3223d024605f80170252024432e8052812302cc2ba80170cba168c0498259233202347a0827b274215ac182863b20ba3ae4002828903da478471c804b03f50236048808c825302fc05980cf002e4a840118b12819f024c34440bf819e0bcc05f40cf817e005c32e80cbaac2014a05fd2a1002e4d5c05f80170cba0c3429340bfa54202e400b87c90efa1f1c34f8653017e02740658bca817f005c95080b90f8222fc05f40cb8806032a05fc7570f0602fc20e916b14160b6c4c393c3137102fe5e893fb17a502ce00b8b7681630064196404d82d6283200cd38500324ca40ec81db0ca61a3434594210161006602c8017003204d47418a00803300649c286531dca013419e80598c921a3402384f500421924881866b0d1a11144a540199e6602fc02c80b3002e0ca46b780c90ca6242400c8ee4819308540d440b3817e15ba02cc0bf0ade02fc02c942f061101662ed8353017e0c24a018059017e0c24a0181b9064e0f9406480b303b6543a059c5dd0bb602fc1849403037247241a98327002e02cc72080cf203902fe01086491722009c9c29103151e1a2c0e58ee52a1e19ac04780fb03aa08547184017827e005c0e7835c802f160c14c80170b5e158c05f835d038204a4329868d0962106463e8c1d1382325c7dd809c86bf194c1a0435d802e1a521a0d2ff0d1902fe09f85630b460d0405f832d2452176c1f9868b0cae1a3a1a0c0170cba0c24194835f00190a6632e813f06c2005e950813f28060a640e7942f03aa005a14cc341027e50bc97593b90532515c584434187c604fe2b1813f0b060d041ae84110c5e0c4c18884bf28b20e8c2c04411a8424a621f2d2310c7650d493e87a486db0f84921435fa75a194c772429985320cb21a0c58307ca05f415c955d0b4a0acc8e5832d0746048a09fc563027e17b41b6413f827e0d04aa882bf270a0d7caa0413f827e0db6328865d271d04fe2b18853280604fc96b836d075d0f963de91812b8d0c5e30993b504f105860b081bd22410a1605c94f0849f11d42348c4e821b093c402410984862f2c5d78109055a2f3405c87c70d3e1f043cb8b0d021a2f1c5e28a23050a027410085a92ada2f2447788bf049250dc979428584862f2c08482ad179a02e43e3869f05be22949508bcf062e456c2f990f71a020a14162c0f1079606cc1624317961a04345e38243179616a42d68424855b2a6c586824317960ab44c08077062e027451185d70806028420787cb29d10c5e5118bc508222f3c1218b0d179656f42238bc8855b4f6c1f2410d821a2f120c1c0f107960ab2086c10905be090c5e5851503062f3405c863f27a648f43e3869f062e04342fa85f301e23334141913a862f090c5e58109161a16acab08bc88307060c5e78109048614dc2808b0c8307090c5e585370cfa10ac18b8183153510ae1218bcb0c8616cc341878515350c5e1218bcb0b660c5c21585f2862f090c5e585b3062e17d4215c7ab0f06124c54d4317879606cc08482df114a0a1407882c5a5be0ab2084c24317960b145e38bc50a2a04245e785b3085504261628bc7178a0c5c5e6810916e50c5e5e282c5178e2dcc32386610f821e0c3d8947c858b2c341218bcb178a0b145e68b730c822ebc33087c70a262dda162ca9b161a2f14162809d062e2f3c22b8bc90c72168c22d94651445116e5e282c5013a0c5c5e7845717922dcc32282431796100c5e084b30a321ea222bc2431796100c3d886cc862f090c5e582c5013a100c5e28b7314460b2c1078baf081e0d8c3d887ad0816401c22585a9161a026431d81252ada0c5c9a98bc9286e4322162cb0d058a2f3c54d9329178a46645e482431796428c3c48751175e1ec4a1b94f6858b2f14325863908ae2f2458685a32b7a3de42d18243262e096431a82d506720b1424e445784862f2c223c5170b5a10aeacf8bae884b55b45e4410982122a6a121c3e5153610945e68bc5048657ec5e34425961a169431c8ba91445090e1218bcd178a2a6c1078b0d2302) (ReplayFast.packedGroup 6 0x138c04180e307b20f446c38d7d1246171498540e38436349c271808301c6361c2fe8d8481c71134687815709c6069c0018d5501d2017c14380d185e21b8c10940838436349c0d380031aaa03a402f83b11af617f41ea8d87050e0bdc3b98d27034e12f433f8d7280f3002411780e100f2345c0688d9f089a020a068c0d1001101e603c8d9f01a30e2c12240799b4a000c6ae863900f208f42b78d490a9e020e12f8d8c80f3086c6968157000635746d285fd1b4e0a1c2f783631b0600f403c4025804a002404183631aca0dfc2268d668107020c33b86390a161dc2041c22f00120094068963901050346001832f0c721dc4283808386c603446b5407981d201e2012c6230c4e117c117800901c235b400186391a16354c6b781b10bfa35c414383d9004a58d4072402580be000c6a980e905e21a9c05e912f0cee19d404182ab04e634c407180250009097e1bf824586c6360a068c38b1ac9002631186270012117c2338009045e0fbc31c80d106de0d8c66f8cdd297a0c2405c949107250026674822f0c7208c4673844d08fe33841ea80650006336c07086390a0e0d8c66a8cdf034e33ac19985fd19da002439987e506e108c600186390cea0744668811129e64d9413e8b44845f09141188cd3045e339c2268ce119ca0d8c1bd8cde848b08c411780e1000619d4307931f048a09e41c4836304bd09e6001931f1b3211346c48d9b07aa35a40018d591a4219dc31c837f08fe35fc2869147247635146ba823d050606cc3f287ba84bf36042268240848b344c06880bb2c6d09066bd8d7f0706337a118c13d01c2000c33a860f263e18e406885470add08be33b84670a12087e31c941c8427069c20241c993c204ac63c40e18c72038410981c9043e15cc6ce421f8c7215cc9f940e181c2084e0018639039215cc6af8d3b047e0d8c1028d848393521c675414d829a33841be836319bd05361c5838506c635ea0a2c00319b60e2c6aa40578cee19d406b91ed00ae07442e440e1a60a038207ec153083d0386a4383b3290e000c33a83dd19d6357c02f80d701d2368410a863b06f211142268da51a3206c407085571a9608f407e83d11b2a58842f1827881fb0a0c11640e18362000c6af80e900be19dc31286230cea36a42ae828707b2009405e85c9225e054c15540d787163612012c055246d000e00186250c72038407e821f0392087c07080030c4a18e40a2821f0426009406b862901c2188c17c832701fa053400186770c720ddc22c822f0ae6142c10a9153283a213c1b5865f1a8d087e01280d70c52038431182f9064e03f400186770c4a18e42b0844d08b2142ca0e8da08427009406b862901c2188c17c832701fa000c33b86250c72084c2b09223089a11641184213804a035c31480e10c460be419380fd0cee18e4109821f08b2488c118c50b283a339a10fc0e10006189431c81448427038407e80030c4a18e40e4c44d028b4b242ff857281fb038406b80030c5243fa070c0d7004a000c314862701c215242a78145043e1b5c10992231bc608c407e8d0702a633d431c85730642182447d40fd8c72039c0ab8d111a3634341eb8293034a0bc437180fd039108c600186270dae488c06880250cee18e46698cd51dd604d49ea8573227a11fa072c0e51a15087e07080d7004a18e4176821f1a6208bc10a421f804a038431c822f0b0639020a2c0d7043e0a8c31c81450092107c12080b884270c9c9a7414581c2009431c822f035903f6271847e81c3035c10f82df004a0a8c31c8d6f064e0bb46bc8d2f1a3206940708049083e051405c86d10f8e1b9c37e8e7d0489038633b867502ae054467591170b91035e070821501ae4cf430880250c720c2407e8d31035a08c418c8cdd052e48ac10981011a4908c633b9476842719dc33a815d02ae038c8cb8d0a81fb19dc31c8675026a0da2070c0250c7208bc34940d78c720c2400180d70c1217fc012960b2c5a085431286230c7234c46b88d691c8216bc599846f1ad603842b28d6713fa0e0c66e40e1804a58b410a8d31057a0d3c0e384451ada19fc6b140d79ade18e41844025867a18e42b98212800718e4012856b0005027e33b96052c19000e1188d6f064e34bc6bc81a50c72027c09c80250c4a19d412f82b1050a035ca2b80fd2222000c3648da9274a39d46a58cf300c614e40708d8f068a0ad42da85bb199d0ad614980d705ee1dcc1d4848109ae1f146d242858462027c12f80252c16188c314922906824c5c07e425f8c720b0a118c63904270c346b740fd8c7207bc3778da881cb33740ab8d24813f0094109823101660a143e0809f04be31aa04fc02501fa084c05982850f8e1a7c3e086250cea54bc00182311cea33cc9d28d4b0aea0a8c2fa85f7056a03941e682910282027c35a86b10de21d0c2e1863d1ed6083ca1d42b584b22cd212fc141186908c6012821301660a8c65882850f8e1a7c1188c951daa30a2118c21314c602cc65a863d18be273495885f91909084e31280b3004a03f433a952f0006084c7378da9274a352c29c89231b1d084e05980250c4a19d407e952f0d92165c2f583eb1b1e36741bd90652586361207ec025016607bc6d48c69054603f41098caf198a44e43e081411865084e0598213275e32c2109c0b318d2328c05c87c10f0654d461c94e1186903f605980fd0b72))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc5e28257162611bc049805700761f043ab872517690186049803a80af45d4b23402f8b0600bc25f82090cba005c2d78061258a29ac8ba87c10e2a28641cf92ba805f01842d78057002e327487887c10eae00ba02bc0610b5e19740068309258a476c8ba87bf21ea19741b1847f21223efc8988057081d00be61889d5005e319a001c87d2c46000c0d3822c80c3000403084ad03b2197404191390f821c54a0f809f024a02bcac7809107e902be00081251d8216bc0488b9a813f000425681d90d424b6a048cded2575020e03085af002e019c65f8c31002e16bc5d0864107f64dc415191f52385019e00082e080c316bc00b8a6b00c216bc89c87c10f8e1a7c0008a490eae299451c8b790e4a299c01d92bd015e507a030c0010b5e005c2d18f79007629ac31e8a490d2e28e202bc0010572169434c94650077019c01d8bd300ae2f641fd8bb080af00ec54e803b130601dc0308b7500ae0c0c0e6942317a9019e01d8bd30076260c54e80770076015c156835908e20e5439d875728824cda01dc0910106015c010846700760fe4033840f01820d5c04f40c1810603041aa8c468183020c0488067081e00ec1fc80570042119c04fc3632bd5019e041803b07f2015c010806708ce018404f8c47172a0d541f6882304121d6c5a08e6b0e9e4efa04fc0570042020c1b18357013e085441d8ff10cd6402a04fc0570042020c15c93cd0076119c039809f01821e243be945303820cb2060c8d10105027e041835700760fe403380570042119c1d68ad08077024402b802100ce020c233806100762e4c04e82cb02560d5421e875b0ebe1e1c38d8b3f05ba08244408c7f2a6a31f2033c9a5083e020c1aa809100ae008423389b5136e0fe403393f902da083c20581ab0eee04b4a2981c509d902460ed80568107301402b8c170042119c4ca8701155d018602b802700ae2a744c182ad08e21c045e940578076015c03080910355018604f800100ae01840608b77010600ec01184ad26bd030604f80c100ae02e43e0878300c2032ca9a8bb0819701845e040c18182018458740c18002015c05c808300c200ec1708bd317ae04245e88a05019902ee18f87290305020e02b806101062ddc05c87c10f062f4c5eb88d11761020e041809f0176000402b85a300762ea401140bb80c2014a04fc06117a5020e06580618106015c030809f02662b42041c05700c2005c0d5863d0106027c107937b06ae306204fc5af067e02e2041c0570266018203cc001175101860008057002e06ac01d8061095a076403c8ec1190e563ca0f8c8880f3160c02b4061968231f402b8017035618f403c8c890cc21f1c34f8061190e52ac60b406180ae005c0d588ed0076168c12c8b6b011632140309321076901e663e88ed00ae005c0d5863d001a311c104846b00e6321c8b1812b021d01ce000860680c300c400e85770075015e645836717b6306c64583571692015c64983fb0a061eb420582a301323d0464885ad016206aa02bc00119162d2401d82e11902313c127888b009100f62d485b3020d00ee512803b14b200842338a5513de083c49e888b148900ee52a8a25002e04cc0d58a570c7a145c91e89ee804b0b7c125400381e2070c27940018076009400080030cee18e433a91db00fe044c13e8e83026a0a6a01dc4f50001009600084f5000219dc8ed8113097d00267b7809c800300240008459004900060a68000804b0004012838b007a038403083631a1e002427f8d270346051402b85fd1b0e0a1c0ad80e907d2119c31184c11d0e35f41e98273066200ec6a082df069a34d2030c0030cea4c7c30780bb2c2d009600080250462334a012c00319b60384012800108ce04f467585fd19da0a1c030800907be188c01e84e309fe130466a8e8701da05640d18ce307a60f0201ec21f0001009600080e1000619d498f860f19ca0e041c38ce10176337a000c00119ce002431c807319c20d8c66f837b004a3392000c03d000201cc1b18d8080e711140044001807a00240018001088a356a000c03d0712000400484451b3100061c48009007a0fa402f84b101c2188c02384451b4234ac2fe84591b4634541438157034601cc27184c11d0e364c1e9800080e718e403c94bc807b0024258863906c601cc01e838906fe52f46c484fb00f34524898403d86c601cc00486390482009627d847e8013002401e802506c601ce039838b070a35ea012c083007a01e40128009045e038406884e306c603041c586770a16188c31486390c4e117c04f81d119fa044409a91972476076496940c186c603042fe80e900be368c14383d91aee06cc33f92ad0179034604180e1045e002401e8363018217f403c83dd01a218e41ba40d18bde18e41bc8537283a03a402f8da3044635da060c0d71b41020e01e80031ab60d8c0a2403d86c608bc10d8079001203840418217007a34bc0018d2306fe34a431c856f040a153c413403d86fe000c33a80e5007a18346c78205047a08fc6a58edf1a7500f61bf80e50bfa50240d384e306fe017c01e8d91050e0f64000403d807a03441ec83d11b2e03047468d4c81a3069c12680d1050e0a046a680e31aa103460d380e709c6017c06840e5834e138c02f80031abe355c2fe844d1ac234241ec81570002000c6b09615051a34f46a780e38a9e4e92041c63908fe) (ReplayFast.packedGroup 6 0x30f463980a9025605b457740518caa500c96b9181059a0c4c06b889500a2080c0bf4097aa9a036a02bc1750075014e1668090805f169402293cd065a025c46b84ce8047560ca468232801b003401780ef0cba0b34011952505f9008e011805300ad002e94185210c763d1c12c800b1ece168c00a8f63017e125c0224015802a48a2059c5a30a42094ca9785d90541014e1668052812702447b3800b0696002c12c811280a7003429080e101c63d1c006852101c21964048800d0a4219742c180531caa077c1a5404f906200ea012c41b083a005e049803a801b005c006831a802f005c059800d004629aa00bc00d002e008c5324017801a008c0278a6722721efc87a87c70d3e18f400680170cba49d4a7094a50b5a207415382a5079606cc05c831f05be41bc01240b980461c9c42080bc809f02e4006802301ae013c0178a2901ae091caa240b9801a008c52d800d0046292425f846b0412008c31e83991281003600b8023001a033405c863d22721f043e387bf0ec61a7c87a802f05be04cca1f88bf02d200ec0b281f311ee326493a94e1294a207425c82a5017507cea8f93ab0b5a318a0b2d1390f821d8c0118c9727563182099c03510ed02e605980230266015c011803b197602e43e08763287e05a463394ad186104ce45f802e819b02cc0118bf30c7a00345bb80b90f7e43d43e3869f05be008c00b8bed115a2fbca7094a5103a49d415282c4801b003425680d70046160c589400d82d600345bb82b916ee1974abb400d816605ac06680b9059a00340b28133117e00ea0b2c02317e500362d28045001a579ca1f41338f86008c2598165290631841cd8c08819b02cc0118c9d22721f043ab816b0b4a307402284ab013a1c9401d40178266008c0668ae9002e2a82066c1f3019a008c8ba87c90efa090c01d84ab02ee530427781c115420c540cc91f90019090e0f991750f921df43df90f50f821d8c3ab80231566218c06684b325de524c9aa87d307e20ffc0d28293017a1b8492d8ac083e7033401193c6819b0334099c02313e503360118aa1019a00d42c140cd95b2008e01180cd2ac207ca066c0cd0172099c099825f0f860b345dc8bbb0352090a066c0b90f821e0c06682090266099c5d280b90f821e0c9e181f32ac22ee2133c133021103360f984bf00ce12fc09982430c7a02e408493a704be48f428b80cc848702cc084825f177d03360f98243176603345dc425f817205043e04133801a082409980b90f82554c1ac8783278642d4aa94257a9d600ea10cc49f007507ce2c1865d13fe0864256825703e6328a12bc9ff01662c7431e8b0d01721f043c18257098a2c5c28b9407278610b416b4257843227fc256865d03e508665868b11140a2c2a05bc445008e4042032c0b707ee386c1418d8b0f4a393c27d840f07be526435780f90ea603747d88db5008601947f0863b26d2397c1e783b7225a068c2248de8816f362c7f0837f260a3b6c19140b197562e9c9028b86806b479c01a827100f100d60ed84ad03b2082c00683630b1a0664a3b80350ae652f47b882571b6102a605b8a6917e202a40588c9b009200ec5f88cc118ca186409590c7043254520f9c14d00a502c65f88b5f0ac602c4488808f197232f401d8a6904ce30bc00c8b9f065a0adc1588ae727da04e426e82be81632d7c15c80b0816f29a45f88b5f0152326c122809310ce07ca049c4ab02ee4c6459380932a9a449405b8ace843329a44888b5f1102024c10c80a70d4502a61b08bf104ae12b40228bf104be02a465e425f8bde03bc2d34257895a25d4022424fa8ba00ea054c4ad029a035c054417382e60964147800b0b36037c29095b683e732f461783fd198212ac0bb8093197236cc92484b1072e07ca126d1810d1a1a2c09c84b10b521472123c5a50d5909162d294ea8483023410e422f8a86153404841a1841e0d5c29a87890e82090410783570a6a1e1c3e381a123b2091a0d0d1d9041e0d5c1b1900b07de093411785730c0618240d0827c84830fbc1b7824507220d8c8058e230a9e09047f3424d849a083c1ab85350f0e1f1c10a822f04ae15cc30483631c0a4b6412742579c1a4054127c077049d08be117840f0ace28f2117c47d045d093610783570a6a1e1c3e387890e8208541228247848e01dc126856f202a093e3328048849b28f412683631fe10936335822f86c608ba125cae103a109161f7836f2556441c1c883491fe2402c2b7856d0c1210047f38851048308f47ea422f845e381211fc88f06aa30c2118d093211a120c7c3422fa00a0e1480442019da6107a001c87d04023b541ec828700050836236812b14950006000820c845b0004339421f80020ce210dc001096d085e00084f88073000401c421380023362105c00106c9080e00082d083a3000414541cd800224220e2c0012255070e00094ba8363000458241ab800246ea0c1c00123ad0536000935e828b00042ac413d800214fa08ec0011019044e00086da821f0004177410780020472073c00106850396000955881c70004a3840e18002504206bc001283d034600082ce81970004a1640c18002080a057c0012521027e00091268123000431b4083a78a2cca022c0010cf500be02b8023804600bc2fc8044805f015c017803b01660424237820b0eba1f248ba90ef16fd015e017865d0166)) (q (ReplayFast.packedGroup 6 0xd44003c00704e205a4003833901520a3416b809d0a6a0be43c080b90ec2537c5f44007833e05a400980a90126001c05c8517017212cc05886450596059490294cd0fae1d8c9be82a082cb0a3c1cd92a7083a02ea003c093002612cc0b781690b4609645f4955b072e16a499d87690fba1a040038645027209cc5b5811e812702a404981650ece1e6c0b98013033e0a941fe8365021105ce47780ef05e10596049819f02d2004c99d8165072e02e42d180ef02e5024e0cf8169002602a416684b305424df43b387690f361f741778659036602e4290809283670a3c48d82f4833f05a405f8293017e004c05482ab033e02e428b81650eca1d9c3cd93bd04920c4416682a703f609ca0cfc4b3033e2fa4aad956102720e5c2d4800724164cea0b2c39b267652b404e401386ce07cc0b281b1002655348928175831a072c01d416583660d74054817501720594170841d2a121d343bf87592b0e1ffa0bac3510027004c0b7817702ea096429085a3023e3d9c2ce80a5228218ec10e417582ee05a40d980a902ea02e20e9c1b302ca0b84191417582ca3da42184013836604e4054836703be0d740ba82c305c2004a0bac0a9036604e428a8175055a077c1ae80df0f561e0c170852c81bf09640e985a30be63b542d482a301be1ed21b3c0bf03e50cfe19f85ad03e507c635282928397072c0f8925886cb0834024436186aa4a74988950885a3103c16885370ae243a21aec1df07fa05d21a9c39b054a0a9c94e876705561d3c3d1434f854609242d685f50f561e5c17a80a8869b069402242f185e202e21a5c47106aa10f21a2d3eb08f1065e6e0837f1e2d02be05781db058902be0578197006a1cd423e81bd82fe0d820cbc12503b202bc0cb953b037a112403f80491da600d40bf8308837b11f40cbc1d9065a54ec3d781d9095a065c0de945501f24d04010924e815f02bc8f393c1227902be25681d90a1a02bc8f34343851e16b40d941519ec205447db4341a402024219fc2a5006a09e219ec74f2a110ce610780a886630f6c8a040538cb6014a191c41d10f10c7e24084e08077128401d431b894a00ea18cc4a7007505ee0bd803a861b0e9c01d42f3874200ea159c49500750a76261803a849b131c01d424589b600ea112c4d90075085e248803a83e3134c01d41cb89ae00ea0bbc177007506fe214803a836312ac01d41a5895200ea0c6c423007505fe0778876827f04fc05f40c9a54203220b0c0192531023e00c808e822f073c08b4129853a164208fd283031903feaf180be81bb04a463340cf8c9a4f92064c019075d0196a3a85e080a317bc2ca4039a8aa455200ac5a304b204bc7b38881002a134407b401980720144129803900a20064153865305260914067803b01721074126405180324a8405f84208073006401c92610072169400c94eb00764604950810900a21ec4344806517661f7c5f14065883a5464a80875b17ea14c45524051803200e408485a529d600ec9508bdf176a52cc3448bec807300649508420803301444ff8051007208949928019065a17fc30280450d161a3c248862f037a55fc996405181ae4a842b184ae809b3ed43358fca80730134b1580390b4a182c2e8861328ae474a026c051254200e43248667009901460288065019219e400c81b081930c0c33780c880cb4a8401c866709e200e4309857b0cce4c9434682bd270a0582028d2a10072199c0b58655280650bc96b82168073460495080650072014432a936f059a0bcca01831302d64b5c08f849903a10146032918100a215ec11a40518b96019201cc0650b4a0acc028862d0caa00e2028c0dd0b4a0acc032918103961a2c028860121da07c413b40dd8b4a0acc03291810ca60f24a2b939d2175019603292a129dd01969508ae125424e14186831902fe169406b831b1e42183406e810301f203fc2d493b1250209241048065017239b405440658c9219b4795844508ce19f42f78363073a390c0328449034a13dc0df88151eb506960d28720863746048e092d08633464c7b9810523590c3600c832d2a3a454a0bfd2a109e1047e0bf90f3023e454404842fd89aa00ea17cc41d160d074e16a87748323169444440bf817e038e15c85a5263a074c02240bf8152012423f941d0576038c16281351b9a01dc05f83590ded038ea0e847f0576012405482b9048a0d8c01d82cf1c9601dc13880bf01c6205ca598209025e02e2091c045273e064409193ca85e3145c12493bc801b003421740b1801a02c2054c00d01510936006824c807b003401e40c9801a0322026c00d009902260068088809300340244139801a04e2177c00d07490b8600688de85af0034a6142d1801a21fa167c00d29790b160068e828587003437742bf801a28c215ac00d10950ab6006892e855700345f342a7801a2f32152c00d18010a860068c10853700345c34297801a2caa149c00d17790a3e0068c40851b0034612428b801a27e2142c00d14810a060068a5e84f3003453a4273801a2df2138c00d15bd099e0068b3a84bf00345aa4253801a2c6a123c00d16e1090e00688928407003465441f3801a300a0efc00d199d06ce0068c4482eb00346564165801a31ea099c00d1755044e0068a7681c7003455c40e1801a2aa2066c00d143902fe0068ac8817b003452840bb801a31da05cc00d0092) (q (ReplayFast.packedGroup 6 0xf620190d6807337549fe403393b612cc4e14015987208845c4401383020782003cc8306fe0052000c00100720b12000c001006602340038039019a02a414082b5002617bc044811304b2168c01e80bd056e0144ab692e7012a0c5413d816902f60824a8f8713257502f604680130152022401c82590bde025492340a9819200cc0578039017a033414582cb050a045405440c98066001c04640138066046c019801304f100ce01982be817f0d6c05cc39b2a124cfc35d40ab867a1d6a000c0ab04a6000409340ab82b2001c09340a386aa024e23491f0811f168c9d9808e8093380c7a481531dd9006e11883891905005684f8f8909064262006c1971e29001e1668027002650fc47780ef002a19640068269000e0114346868b2792085c10d95cb0aa207fa006c027002623bca1f80bf2c3203240068049026a006cae580e10376024c132857301e63a02049d43f004e004c0649619001a006c070832c8037009c00980150cb20324b0c800d026a23bc128943f059a006c08c812102f20bfc17d822f028a024c19691fd226e0c7c7f440938092047488c8e80802b009c4778013287e0b3400a93a50cb607fc17f81bb2b95005601380bf11de09440779565058607bc09c9619001a09a41a682d0800f05644778209000e092405f80a9002a02e2044c0b9000e044c04480a9059a0592044c007050202e400380bd019a044c0548517011212cc20e87d92999022605c800702260ad400682090152100cad1400d82b200340bd8315017e09641248007051602e40548339002b0224736400d82b20034158825111de55da006c159001a069409b400d82b202fc00381730c66005404982c30019024e003815902e60b340498633002a058405f815b240218bc31a80cb015603dc33c928104ee028c18780db150e0c6207bc00702b202fc0b9862f0c66005416681610c6a032c055815b033e03dc06d415b815202e405f82a304f216b42fa87ab02b629b4145400d815207bc00640f7815208643b78a87033102ae054914d261615940cc409382e618cc0ac80ab24523d9c04940ab803e05cc31a8159000e03dc0cf80db01560bcc0bf8274833f04bc0ac80b90152067c9518274833f18d40ac80bf000e0924187831b072e4bcc3ce827905020a140ad86aa81ef4a0495180aa8127007c0ac80bf02e60b340b080b905aa18bc31a800724520bcc049867901ee0d3c13c4093815208643b7809303330b0c006c56b001a40920bfc30f063505ce0ac80bf000e09e40b093170172001c05481658516428c3bf81a882c3001c089409584b2556c5f483e7062a168c04a816102ca05ec055801f2281059612c955b17d20f9c2d1811f0829058612c831105aa0c545f480c30146572c186920082b702f41ad828482b3001c15f4137811a02bc06b8007026a0d8c16785731e5904ce1cd8360823702fc046411786ae4342070c1b52b9502ee78c807b1c66070c0ae811b0de902c67b090a702b6056471991cf1f6d025e0dc831e812703640658662811b00e43b5406988a210fc02e4039800e094c009c013000e06f400984ad022e07640038243029a02a426284670071004e003825f00260fe414b4013800e0a5c0038013048e01a4133825f27b212cc1aa94d880d3001c0b58257036205dc0c691ab063501960e782268027001c12986532206004c1844033800e094a009c007003205fc1294007800e01a4a1f817702d2195416680650152004c28b8033280501a600381270152004c003801900d2023413280790162025c25880bb012605da05dc00700d202341328079270a094413180b1012e12c400c80a90026024c0d8822503c902c63298006812f1a34003408d8026001c054808d003246fc90784b105fa024e149810906b60d4a046c069049202a400985170b5215fc3ce8769012605a40bb808d0525024e054801300d216a412893850aea001c18986350c5e1a340b084b1012606c418d8245008a51b498585df04d609a49db921b01f61e941858549012d024e28b82490afe1e743b4829327520422046d4ad021101a6188862f062a05dc0b480a90026145c003868d00671a2c25885a903e1004e00380190172168c8cc82412ac2096404680690ad64eb47a0808f060a001482e8eb9051207b48f0922d1c71001e0038013010e02e2009c013000e05dc0338093017610740194093800e00d40548517002605dc0b481d30b5a024c1cd950b054d024e0038035052500ce0548517002605dc0b48007006a019c19f82c70525004e00380670152004c18a83130492096416a80b90a2e024c3cc8759016212b409b8033033502c62568035014e066c09282a7083a10ec14940979fca0382049c57f277a0d0a019c26b0089004e0039385095a004c0cc84ad062a0c4c1288635238a0a7401d4013800e4e1425680a7014a004c14e824d012d004e02b803b037e00ca003c013000e06c40bb8045062a0c4c135863505aa066c18d803b25165322009c061000f001c1a88007002602a405c8093017e02c41cd829281630c54124943f0a2e4bcc13982990211024e05c8093000e004c10180b1287e04ca058c4b30152145c322816505920c4a049c013000e02a404980b90b5a02c4146839b0d761e643bf875905ae02743ff82db259d02c605c80a90a2e12cc902831504922bf4a1f829a8127) (ReplayFast.packedGroup 6 0x2b04010866b02fa55742d283ef0b5227b412b82050171002653f8003028e2174039400380020024001806b013a17bc00580210cd600d44c98c09041e100c20780a923b6407201ac001006a000c035809d07fa17bc010800b0cd6103c1b18116806b0004001806b013a0ff400485ef0016008433589a9081e2ccc52480a10151002603580b6800700d400080030256107c057802108ce002449c87e728360d6c53687770f560f1a01ac037000602bc09589c113320ff401a8125002e022c20e8059139d022e00088190042119c2d18259011e2dac4ea808b096621144e64017802e095a02cc00107fa0084005866908ce0e6c90292c122f6275200bc67902ee005c0cd863504d60c4201bc00302564fac00080030256107c10780350042119c29a87890eba009421a40358002002c001812b015e17bc010866b042a06b44b5896507fa103c80e4003800200dc0018035011a008423380bb1416016405bc0010bde002c010866b081e0d8c01e820521a1016600080350eb61e1c0108467007217bc207943300b1000e000802108ce023401b80bb14161d6c3c3800b0602000c16589e700722862001c0010042119c04680370176282c3ab87770eb61a7c2f7847d081e02dc41789eb000627c205dc61b0c3e009400085ef0042119c23e840f016e27cc77189ea816f0004010846727fa01642018a5a811b0004010846700d6023404dc34508790236000841f0042119c3ad87570f0e1a7c3bb80391382266440983c680d7076c000403780020084005866b2aaa17bc01b806b1506103c59183fb00b101ae01b8001080617bc0108467081e01644268a7d06961d6c3ab869f0eee000a02cc0010016008433580a901023cea01bc0010bde0084005866b12d6100c20789651e760d54013d28d11fa4342005c001006e009c00580cf00d6280a013c001011a00dc010847d004e04ac004809b0806034ca0d83591266016498280ca8137000401b808d004e008423e80090256119c04d80b72836083caa989330eee1fbca3d40b78002002c067409b806e009c09583551271009e0008037026a002c04a8dc100ee009c1dc894300090256a1c91d92442450c78a8f19018e007c1bd83791e2d023601b808d028e01ac4f2408d806e084409a800b0bde15b478e40598ad2002e0008037026a508c0058147080e0162005c0370016025404680c913d90236005808d012a00dc09a809b06b20d8c78a409b80024f6c04e4095801600dc4f9400b8016083c04a820f000200dc9ed8a5a812b08241838037080602543bd869f140e17dc2f98b63054616b40978a64812b0004201802108ce13cc0e0832a8017002c000809527c20c1c01b81351dda085498291db001a37042a380772ada3c7ca3089ce8017000404a8027006e0084233800b0f121e2c3ae871b25760b7430f84368017000404a80370042119c85180390a6a0d5c09a8eed042a002c6064095806e02bc00480950002100c0578125004e508c01b802128360324ad18a4d0a42101c49d840f01750256183803714d60324529408d815e00dc4f84059806e251c06980771b8100de000832b00b2000419581d5039e07040108467022603dc06e80b708064d5425987770ef21dec046874b0eae1cf434f94a5006e02541068344812b000419581cf03aa044c01080f701ba02dc2598467011a07049aa877b0d3e100ca5280ef0fb63b5201bc0010806008423391f1012a0e3c0778ed507861e8c07480370136489c19b40ef963e302c08f8c0c816f000408980dd0656076401080f7004e02dc233809d023247c4077875f0eae523c1fd871b010a2e0c95d8b2304124f744408c2082330cac0ec913081df000419581d9013a044c06e802101ee075405b846723e21d6c34f94a501de20444b589c50116033a077c32b03b203bc08c40dd82260cac0ec80ef01ba0274a5089cb2a8e0466042908f06423c6206ec0010656008407b81130382119c20184f30eee1dec3a587570d3e046460988e7167a037c63a950906ae037208cc7050146268a089c001016e044c63c8027171e0cac0ec8c0f013a03bc01083f901ee12cc854844906520b9484440f783aa076407b811d2711044e000832b03b200840ea81c1016e119c08c811b023a044c61189c706aa02140b38077028d04760d881772a9a05d208dc00106560764a3580ef016e00842338cab047e072462183f9082e0c84847411983b207540e0938901ee2d4c5b7811380020084233935514861ddc09587570146267a07bc1b102ee05d412d831481e70fe4a6a40ef8656076405b840e8087018c75a804300ea0e247d9908d1eba425c84983d303460a4427483c0808737cc7168dad1bba45cc02181a30f2903861bc901081b7113480840cd8002008423382a8816f036c05b80e109ea03340358214819b0d8c06640e186c651ec1978215244603367f894091c0502de19580010032036c10480cd038e0d8ca11802103b213d405b946b0fda0384259818d04ae06c410c860312464042070c3632126502471b40db86c60d1420f80cb1fe206b4066c5a528f6039c73540cb8002508c8ed821526c238b415c8f3081930004201802108ce0d649ac87770e6102f6259818c815301dc732409589da1f3c1ca408d88062112044c0010c9a12c425984650362248c10c4051ac66437a003c0070461)))) (q (q (ReplayFast.packedGroup 6 0x2882090c003176d047e0018bba823b000c5da411b800628a208cc00317dd045e0018bde822b000c0f04113800625fa084c003130d03fe001893681ef000c4c640ef80062612074c0031315038e001899081bb000c5f140db80062a9206ac0031459034e0018988819b000c5f540cb80062fda064c567000102fe0018b7a8177000c16040b980062a8a05bc66b000102c63378000815f000c4b140a980062c62050c003161502760018be48137000c5bf408f80062fca046c00317fd022e0018bfa8107000c54c407b800627a2039c36300023cec20b8f2707160df46e58f2f046e3c140398f0f040a08e477a804b00023cec20b8f270716450c6e5407380023c9c79d84170716488c6e5407180062c4a035c003021101962bb8170809b15dc0f540138006004a01fd057047608e47329117210500ee0018a7a805f0d8c847802f068900d69468378805f000c00080351f6e00fc017807b0162509c719807727b618ac9469431009a01641909011088a11041bc8547215200eca0984b3001d0166a358000809b00049ed809d005e00fc03d8e3300ee0c84847835915b100fe00093db007e175c853403f805e11341b1945a806b00bc719816302ba4c3c8538f190812036a017c00100fe3adc27a8fb7010250e48ed922124463c648478ff5018a41b40af8151007e429c652844d08921ad416f864f213642a422187330de20ccc1ea8371199a14dc0e8800480574f6c0004025800651ba010d2010055005e0008467073a19ac02690b306fe3eca007c0031555002e0018302801328bc001c0010016003c09a8009004219ac00b8059004a05f4aae91d9057200bc01a8f13283611ec00080090016005c02c802505720084335817d23b200bcaae803506c6000c727904d20f601dc03882ae80b3000400b800b001e04d40048003004219ac02c817d2aba476415c802f06c600d4789941b025a04ac1ac904d20f60abc72740598002003c001800b001200841808467128e286c5338037841e0d641f64025801e000c52740178002002c10a800f026a008433580172c8a3be200bc439001f0004010800b0cd6555400080170016009402c821500120084335830100e6003c2d0814d04ae182c8ec80372be609b4946818906623a5c2cb40378002002c010866b004a005c03985a10c16476401b812500d60c9c7408001004a0af4005832700b20c040324073804a01640b5406b8002009402c8017001600843358c6f02d50196a7785c6802f00040058025006e016410a8019002e0024010866b060216a4032806b064e0af42fd93b904ae05ac00781491d6205bc18982c900e6022c0418125032a01fc0fe84491d01020e041800905ba1c5c59a83ab1665022e000800900160c04095870502da1d545b090f5160212cca65407380120274042816d169901ae00080650016009402c80210cd6495c0b540658002002c0128059042a0024010866b060247643008fe12b5e003c0b5405980020ae42d28021001619acaae817d02464c7201bc001004a006400b800b060200843358037013a25e440389a9136619144b380d700e655740d889ad0b5212cc16940378002009400b80090042119c01b896d098a16840668256806f0004012800b004219acb15817d2aba0ae41f0803700ca0cb201bc0010042002c3358ae102f900d6000800b06021f32017c00105720084005866b02fa47640048301169639c2012c017000600bc4e3802513a100be00080170012000c0058301005e2e3c095816d173900be00b800900060b2c017809d010a045464c402f80120b2c00b8003005e04ac08a8b5d0142103c03b835507f20d8c724402f802e000c631802580020084005866b081e0d5c1fc82e6802f0004001802108ce005c607899f004a208c24d8c2c804b0004001800b06022e144cf8c0f025600243af871b2576083c6164017800200bc0058997006a049418089770032268c32282cb1326266440180210cd6119c4b28073002e00940be899d09660fbc28b944c806b0004004800b01aa264c18089770042119c95d87190eba026a017c02f006a06c40a6816a806b000401a8009026200842338b1f025646348b540358002002c1808af8805f000400c8021001619ac0be955d01fe0ae41f783e10b5206c401b8035041239ac053802e806f000400583010042119c04e8b811826191425991b4806b000400583010042119c095916b0ebe1c6c95d8b8314962e22004c00100060084005866b08ce107c0a38019001200dc5568abb025601ac5588a7d02fa00d407f403793d60026000800b0006051c010866b0012016401b808b13ca55742d282b9062e16a4124808d252e54d2046c9f3011700040358059006e002c20f80090256000c0a38019004219ac233808b02fa557407f83ef0b5206c41cd80bf090a2b642598ae8811701ac02c816a80d7000400181470042119c07189e503562a1202cc003028e168402c8079027e279202cc003028e01ac02c89e480d700040058003028e168420f800902560064010830108ce095c8b5875f0e3601ac541808b038e4aec54b408b80020084233841f001204ac1fc8a4a80d7000c0a38059ac5601ca01bc0010012002c20f812b0006051c00c80210cd6119c5788ae313ea2a240d580d702fa2b6c01ac18f0361002653f80010016000c0a38009158a) (ReplayFast.packedGroup 6 0x5e0068175002a4aac946844d00de4abc100401582ea0034226802f0712005c7ae8015291e519c0a9817d006a3c5200ac00d02ea1134037801500f5005e0ba800d089a44140be8033083d0036037800700620dfc1c1802f083e005c0ab815d06c63d7484a800d02964d94a798ff1081e180c304827d000500ce03783211da5005e016806f02ea0d8c00b403186c6050a016c175000e01b40bd40278452001a012c1652619001e0ba8007004e05a401294ef029d0096013802502c602c4304800702ea32940e5810702d2063c224844d0032044442b91471fca003400b841f001e08440ae80852c02015a013c175000e11340038ca5296d00960038175004a1134a5b817502d2103a012cca5000d007e20183f9023d00760d880d6800f007c017802b003a001c0e58023825a0fec04e401f8056001c0e5840e803b001c015801f0396007405f401f80d6001c015801f0396007407b401f800e072c0ba8467003e051c01b8118803f001c0e5802b003b100c0164007803a0094015801f000e005600a803a803702f4044401581ae0d8c1028e2d002a509c0c9946709fa3aca00acf5d1c5a03f478a40078056009400e801f0046001400a82150c76215c2d280d724fa006c00390e12021001e83881b124fa4eb400c802b07de4aac19885fd00ca009c5f4921500aa00c40238185000d00c676989d70066266c09989aa803749f4903801b0c12016200dc175005e40444918445286a0de40be93651da6010a00ac3630056009400e801f00463f948b88609005e17fc30281bd0032404400d817f1c560dcc0be804d02ea40442228923005e001401580a71d6a016c02180150dda06da00dc175088a248c1bc8349009e165c07291d302de006a011c2350466036457080312472038200fc40f005e007c0118004803f007c01c803d0806188460f4039828e30d41108b84803f0fe41fd8325028d007606780250096476401794392286007400f82332442031406180c721760de401c81d71fe60dec7f8404b80fe012c916854a807300140ba80ad05c6067c1bd8f5e804b00940ba846700f6046c0358359087a1d6c3c38038815b42141bd9086812304ac58f4065800a02d4056853920d500f601e802d881e00ba013c03100520074032402182160b8c1df4011a8e602440b880c7006200441bc923900ba180c07c8021004e030c016801d008a064491f91e504ba05acae5816305660302048c171002215b2013c0c7006200441bc8105004d00fe238900880431034a5c4011802205cc0188029003a4804010831104ba169a008c073002208ac00e803100524844016852302e6058487f809108a600fc9938bfd006200a400e8021042a040201fc45501a100460398173007e03d407d84550a9e216405d800b042a004207dd23900ba041407c826101ea01cc07d8635005200b400e852302e6085408085c12591040606380c50a92081c2f440fb80ba05cc950840e81eb00c400e8029005a148c0b0834080e705840b3403f8062031c01f8379020605d40a2867900e606040cc407382e200c4063803f01ea040408180fb06f205cc2a792390a6e01cc08781f903ee0c42087c0f50202095413a4073842a043c039418188a20344005414582e2031c018803f06f203d4080810301f6153c91c82610a6e085401d810f9fba043c1c3838d1c0a36bc71086df1c25043e009806b0866061a039c147040a00f475f9077208e1b7c803403f820603ec013d23900b9004e0398321021e00bc05b80730102438c017800b021e02dc01380730882113402886bf203a00fc009405185d20512009c41f040a01cc017800b05be01440408e491eda055c7e080130a8a3e32087c073064204d4039802f01020704013805102ce0c8402e854f0d7e0602013c051005e07040398081004e059c087805d0d7e00d4a6e80d90de604d40c0c1d3068a061a09ac1bf083d043e1908072804f00bc0398027030211041bc80d9021e11340e0800b214204d4017418186920d1c09ac0530015009e01780b70102009a028c1690269009e0288026826b01cc09a81730302107c19081bf80d6081423890cc826b0204190805d026a4a34256948b0a1106060b081670a6e00bc04086bf064201740ee85470a9e19e497b81bf0a1207440348e671c2e002c09a81c50522076c16f818105d637bca1481d883bb01e409a41bf9c92411c0c3823d037e41da0edc1e703d24ba470441d99bca0e2c7be41d1871641540e841d583aa01aa0c3ce49030e411a0eac35906aa04720e9c0770bae39820e8c02f203a02dc80d40038006147a000c4270001073e0018f848397508c00041c98006113a0e3c3350001070e19d80008383000c6dc41bf800609ba0dec0031651033e0678000837751a400041b980062bda0d9c00309e106a60018b14834b000c54f41a3800607720cfc685000106667d28000832f000c7e24195a31600020c7c0032c71063600181e283135554000417f800654b20bec003286105ee00191d082f342dc00041758ce200020b9d161000105c63dc800082d311f400041678cda00020b2c64f0001058e326800082c3192c000415f80062efa0adc003152105660018a1082a3000c513414d80062f820a4c00317d904fe0018a2a8273000c519413780062a82098c0030ff904b60018bb2824f000c5dc41238006)) (q (ReplayFast.packedGroup 6 0x17cc2d4905b02da04943ae8005008a001c6139509036204e2003c06b01aa093c03c809301b9000e0098001801601ac00380010022005c065811f0006003c002816d00120494256851128aa067420980a50151004603580070022119c238817301a5004600581ab002203240c44011800e04fa000c363001601ac1ac8007002200541f7801908d20fe40908001024e048c0d9806b003a020c107887a803301ac1ac8007029a04b4064800101ba06cc2d281510c1600742d491ae802b002c0358359000e00540a6812d02e6000423380dd0366054400e80ab23e10056005800d002a000400c8015000201ac0af81230226083400e81b2803306cc0358359002a000400c801d08d2035407f802100f50066035846901461d6c3a795090046023200ac06b000e022c09f80d3041a00740d4401180d6005c04e80150021002e035800b011e4a8400c8117002e04642348403081e07541b181948017002c0844011881e11a40ca400b800e0334035812b0016005c001800f08e201dc01281d506c60204725400b823a01c400380cd0002052403584710256046c2d2806b003a0e6c8638079022d001e005801b00d6009c00380110212023c08e801f02320074033811707f20832009c5ef0025009e005811a804b07541b18f2d00063ca200dc071001701ac006800b004e04ac071400b804e04ac057801b0016009c012820f059a190c09582d914262214074841d00c1006e0cb80268017002c0ac800d004e0094005851500360b640dc8493013600743c38643083a1baa013c025041e124c3c4878b0eba1c6c16e861f0975009620f8471025614547718082801f000c0b9800e804712cca6c402186b201dca829406803f17bc00dc537002715b400b400f8076001c008800f083e051c00d820900d6020c095834b07f61d6c009869f039204bca5280da8037002c01d801b001e00440ad401b8036051c00b8003034a100c20783630269006e00b807b010e006c002841f095a000c105806b06c6081401f401b800e02e409b8deb01b5005e00b801f0036003403580e30212044c0a087ab015e00840c480ee804304c41fe94ab01be03a200fc01701ed006e07f8017802e04ac0354017831200542078012802b007c011400d8022001a001c0b7000500160018017001a13d406480b70a6e0d8c002805d0a9e15040ea80150042006c01280bb22260a5413f80b32616009c71e8e1d1c8e043416f82e3045a3782013c063071a434c8579061219207b403e857907a61c243d3810d0e5a01d42e1831d0d850096710838d20ed0086823838d1c25006e0ea800d09ea005c1b180c9000a0a0c00d8e491ca203c42f881470472381435f8dc51c7a000c00684f506c6005c0ea8e490192001472883cd00c6005405b805d0a6e088c7268069038a062c6f081af02aa0082005c00305be002a00dc015002e0e3411e813b0025005600181d5001a02dc27a801706c601742a780c9000a392c824801b002a08f483c401b8006003406484f506c600140ea80b721b2005c02e854f20920a448668e4b01d6017c1e68537054602ec8899063016642c40f6930b219601f42bc8709021a1b0c396831d0b85005e00680c909ea0d8c0ea840f06da446c1f7801700d6000c95080c9016e006c012802708e202bc071808701ee1b3407440279c9601dc85c80e2804b4a8420f800f08e242e200dc0032542032405b8071010e009400d8ae9083e2b8c23885ad21b1006e00d8108804b051c4e8801b80ee11c47254017801a03240d19242801b000c005801b001a009408a400d808a009c001800d042a006c0e79399022a005c03f91cf031a06d40cd40278006001c174800d00e6006c08a816102d60c441898521030616242209322801b000c00d811500160034012c185287d003600180730036045400582cd002205f40e78161039a035c18985e902ee0034012844100a2000c00582cd089a0bfa012c003001600440fa855f05da154a00dc16900e5005e7f0803a802b0d8c0a3820527ed00162a3836d00090046008801502f2006416681c706be4b1c318813d025223ba008c01502f24b1c14f804100524c9c00884dc802b005c0e18015087e4c9a00bc445264d00560018213258d00360be8096800f002c00140058006017405b87a48007000c003816502ea4c9c224930c800700ac00181cb081e001c0dd802f002a000c00681cb291e439403b80051b810056001800d000e0c8480885410029003600181cb28724764040802f291e00140ea8f14800b0214207802f025603ca001c0cf02ea001c00d8363000e06ec006817502ca000c8ed83c5042a2a347178e2d202217f4304802d1c76387c00b8df307ae03b41438449088638dc10f81a7274a0bdc002873926c5000e1b1800d000600940d68e031fe63fc48ec837b005d009615d83451c59000e1b18007037600340128e2d2022380c10286030c123f949d282770005009615d91d9005e020404a808507f2024200dc44d004900360068175000e059400d844d2619006e03794b6801b103c003800d02ea05940dd86030c12005c221801b042a027c7b193a5004d006e0ba844300de001c0b2824b1fc9005e0128006802b05d42208052801b01bc0ba8007001a1134222801525564a3400b81bb083e01ec007863b0c0618247698f1b00360124073827d0fd9) (q (ReplayFast.packedGroup 2 0x83c29a87890eba001400393810895001e035812b02250016005800100d600341ac85ef002e000c007820f0a6a1e243a883fb07760e5c205809902da049453687ab000a17cc2d4905b000e19e40ce80d5184e04e2003c00300160004035800d06b217bc00b800f041e14d43c4875107f60eec1cb8a6d0f56) (ReplayFast.packedGroup 1 0x1601ac00085ef002e0d641b18003001e083c002821501420fec0d09006800b002c00085ef002e01ac1ac8003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33596 : (runProg 6 (evenMask 217) (s33596,get4 s33596 0) p33596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h52 h64 h76 h84 h90 h93 h95 h100 h102 h106 h107 h114 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33596 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4007 u76 76) u102 102),(R Z7536 u95 95),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4926 u14 14) u22 22) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2046,(R Z5650 u32 32),Z2046,Z2046⟩,⟨Z2914,Z6793,Z2914,Z2914⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4229 u22 22) u114 114),(R Z7716 u52 52),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1132 7),(R (R Z5065 u22 22) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2295,Z5821,Z2295,Z2295⟩,⟨(R (R Z3232 u61 61) u64 64),Z6894,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4662,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1427,(R (R Z5216 u22 22) u114 114),Z1427,Z1427⟩,⟨Z2491,Z6158,Z2491,Z2491⟩,⟨Z3517,Z7099,Z3517,Z3517⟩⟩,⟨⟨Z679,(R (R (R Z4828 u32 32) u76 76) u106 106),Z679,Z679⟩,⟨(R u36 Z1823 36),(R (R Z5454 u102 102) u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6614,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3775,(R Z7322 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4035 u76 76),(R Z7564 u52 52),(R u65 Z25 65)⟩,⟨Z926,(R (R (R Z4980 u14 14) u32 32) u102 102),Z926,Z926⟩,⟨(R u57 Z2093 57),(R Z5734 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6831,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z284,Z4367,(R (R Z7752 u28 28) u52 52),Z284⟩,⟨(R Z1177 u95 95),(R (R (R Z5121 u32 32) u84 84) u114 114),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2344 u125 125),Z5845,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3337,Z6952,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),Z4704,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5260 u22 22) u102 102),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u121 Z2544 121),Z6298,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3606,(R Z7141 u95 95),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4857 u76 76) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1908,(R Z5498 u114 114),Z1908,Z1908⟩,⟨(R u126 Z2800 126),(R Z6694 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3822,Z7416,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4097 u14 14) u114 114),(R (R Z7595 u28 28) u52 52),(R u1 Z41 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5010 u14 14) u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u107 Z2217 107),(R Z5750 u102 102),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z3022 57),(R Z6852 u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4531 u102 102) u114 114),Z7798,(R u71 Z319 71)⟩,⟨(R Z1230 u84 84),(R (R (R Z5151 u84 84) u106 106) u114 114),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u107 Z2428 107),(R Z5862 u114 114),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3385,Z7012,Z3385,Z3385⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4745 u14 14) u76 76) u114 114),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1694 65),(R (R Z5286 u22 22) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2642,Z6418,Z2642,Z2642⟩,⟨Z3658,(R Z7192 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z758,(R (R Z4883 u76 76) u114 114),Z758,Z758⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5609 u32 32) u106 106),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2850,(R Z6738 u28 28),Z2850,Z2850⟩,⟨Z3859,Z7463,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4164 u84 84),Z7662,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5041 u14 14),Z1103,Z1103⟩,⟨(R u107 Z2239 107),(R (R Z5775 u106 106) u114 114),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6874,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4575 u106 106),Z7826,(R u7 Z336 7)⟩,⟨Z1355,(R Z5177 u84 84),Z1355,Z1355⟩,⟨Z2451,Z6002,Z2451,Z2451⟩,⟨Z3446,Z7074,Z3446,Z3446⟩⟩,⟨⟨Z561,(R (R Z4767 u76 76) u84 84),Z561,Z561⟩,⟨Z1732,(R (R Z5302 u22 22) u114 114),Z1732,Z1732⟩,⟨Z2663,Z6530,Z2663,Z2663⟩,⟨Z3733,(R Z7252 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z807 u76 76),(R Z4902 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2013 71),(R Z5633 u32 32),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2869,Z6756,Z2869,Z2869⟩,⟨Z3915,(R Z7499 u52 52),Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4018 u76 76),Z7542,(R u1 Z12 1)⟩,⟨Z864,(R (R Z4932 u14 14) u22 22),Z864,Z864⟩,⟨Z2054,(R (R (R Z5711 u102 102) u106 106) u114 114),Z2054,Z2054⟩,⟨Z2923,Z6801,Z2923,Z2923⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4237 u22 22),(R (R Z7736 u28 28) u95 95),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5069 u22 22) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5825 u114 114),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6898,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z387,(R Z4675 u114 114),Z387,Z387⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5221 u22 22),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2501 u128 128),Z6190,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3525,(R Z7105 u52 52),Z3525,Z3525⟩⟩,⟨⟨Z685,(R (R Z4833 u32 32) u76 76),Z685,Z685⟩,⟨(R u36 Z1831 36),(R Z5463 u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2749,Z6634,Z2749,Z2749⟩,⟨Z3782,(R Z7355 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4043 u76 76),(R Z7578 u28 28),(R u65 Z29 65)⟩,⟨Z943,(R (R (R Z4985 u14 14) u32 32) u114 114),Z943,Z943⟩,⟨(R u121 Z2126 121),(R (R Z5738 u102 102) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),(R Z6837 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z294,(R Z4439 u32 32),(R Z7760 u28 28),Z294⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5125 u32 32) u84 84),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u126 Z2377 126),Z5850,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,(R Z6961 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u26 Z450 26),Z4719,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z5264 u22 22) u102 102),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2551 121),Z6322,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,Z7148,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4862 u76 76) u106 106) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1919 u102 102),Z5505,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2825,(R Z6710 u52 52),Z2825,Z2825⟩,⟨Z3826,Z7436,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4115 u14 14),Z7608,(R u65 Z63 65)⟩,⟨Z1023,(R (R (R Z5015 u14 14) u106 106) u114 114),Z1023,Z1023⟩,⟨(R u107 Z2222 107),(R Z5763 u106 106),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3045 121),Z6858,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4551 u102 102),Z7803,(R u71 Z324 71)⟩,⟨Z1235,(R (R Z5155 u84 84) u106 106),Z1235,Z1235⟩,⟨(R u107 Z2432 107),Z5868,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3413,Z7026,Z3413,Z3413⟩⟩,⟨⟨Z531,(R (R Z4749 u14 14) u76 76),Z531,Z531⟩,⟨(R u65 Z1701 65),(R Z5290 u22 22),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,Z6438,Z2646,Z2646⟩,⟨Z3671,(R Z7205 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z4887 u76 76),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u7 Z1984 7),(R (R Z5613 u32 32) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2854,Z6742,Z2854,Z2854⟩,⟨Z3863,Z7469,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4177 u84 84),(R Z7689 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,(R (R Z5045 u14 14) u114 114),Z1109,Z1109⟩,⟨(R u36 Z2253 36),(R Z5779 u106 106),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3107,(R Z6879 u52 52),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z340 7),Z4623,(R Z7848 u52 52),(R u7 Z340 7)⟩,⟨Z1369,(R (R Z5182 u84 84) u114 114),Z1369,Z1369⟩,⟨Z2463,Z6018,Z2463,Z2463⟩,⟨Z3472,Z7082,Z3472,Z3472⟩⟩,⟨⟨Z599,(R (R Z4776 u22 22) u76 76),Z599,Z599⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5308 u22 22),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z6550 u28 28),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3739,(R Z7261 u95 95),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2021 71),(R Z5637 u32 32),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2875,(R Z6762 u52 52),Z2875,Z2875⟩,⟨(R (R Z3974 u14 14) u76 76),Z7515,(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4024 u76 76),Z7548,(R u1 Z16 1)⟩,⟨(R u26 Z884 26),(R (R Z4953 u14 14) u32 32),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5715 u102 102) u106 106),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2929 u128 128),(R Z6808 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4247 u22 22),(R Z7744 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5089 u32 32) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2325,Z5833,Z2325,Z2325⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),(R Z4688 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R Z5240 u22 22) u32 32),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨(R Z2506 u128 128),Z6206,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3550,Z7124,Z3550,Z3550⟩⟩,⟨⟨Z693,(R (R Z4837 u32 32) u76 76),Z693,Z693⟩,⟨(R (R u36 Z1841 36) u52 52),(R Z5472 u106 106),(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨Z2758,Z6650,Z2758,Z2758⟩,⟨Z3787,(R Z7402 u95 95),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4055 u14 14) u22 22),(R Z7586 u52 52),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R (R Z4989 u14 14) u32 32),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2145,(R (R Z5742 u102 102) u114 114),Z2145,Z2145⟩,⟨(R u121 Z2961 121),(R Z6842 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4455 u32 32),(R Z7772 u95 95),(R Z298 u102 102)⟩,⟨Z1210,(R (R Z5141 u84 84) u102 102),Z1210,Z1210⟩,⟨Z2401,(R Z5854 u114 114),Z2401,Z2401⟩,⟨Z3372,(R Z6990 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4733 u14 14) u76 76) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1659,(R (R Z5270 u22 22) u106 106),Z1659,Z1659⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6362 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3644,Z7154,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4866 u76 76) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1923,(R (R Z5600 u32 32) u102 102),Z1923,Z1923⟩,⟨Z2829,Z6724,Z2829,Z2829⟩,⟨Z3830,(R Z7442 u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4130 u84 84),Z7614,(R u65 Z67 65)⟩,⟨(R u93 Z1051 93),(R (R Z5019 u14 14) u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u107 Z2226 107),(R Z5767 u106 106),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z3055 121),Z6862,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4562 u106 106),(R Z7810 u52 52),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R Z5168 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2437,Z5958,Z2437,Z2437⟩,⟨Z3425,Z7042,Z3425,Z3425⟩⟩,⟨⟨Z547,(R (R (R Z4757 u76 76) u84 84) u102 102),Z547,Z547⟩,⟨(R u36 Z1715 36),(R Z5294 u22 22),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2652,Z6490,Z2652,Z2652⟩,⟨Z3677,Z7220,Z3677,Z3677⟩⟩,⟨⟨Z788,(R (R Z4891 u76 76) u114 114),Z788,Z788⟩,⟨(R u7 Z1992 7),(R Z5625 u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2859,(R Z6746 u52 52),Z2859,Z2859⟩,⟨Z3875,(R Z7491 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4187 u84 84),(R (R Z7695 u28 28) u52 52),(R u36 Z157 36)⟩,⟨Z1118,(R Z5052 u14 14),Z1118,Z1118⟩,⟨(R u36 Z2257 36),(R Z5783 u106 106),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R Z3120 u128 128),Z6886,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4635,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1377,(R Z5189 u84 84),Z1377,Z1377⟩,⟨(R (R Z2478 u46 46) u64 64),Z6078,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3501,Z7087,Z3501,Z3501⟩⟩,⟨⟨Z629,(R (R Z4781 u22 22) u76 76),Z629,Z629⟩,⟨(R Z1791 u43 43),(R Z5312 u22 22),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6566 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3756,(R Z7270 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4914 u14 14) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2032,(R (R Z5641 u32 32) u114 114),Z2032,Z2032⟩,⟨Z2888,Z6779,Z2888,Z2888⟩,⟨(R (R Z3979 u76 76) u84 84),(R Z7523 u28 28),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4028 u76 76) u114 114),Z7556,(R u65 Z20 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4960 u14 14) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5728 u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z2941 57),Z6814,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,(R Z4319 u32 32),(R Z7748 u28 28),Z247⟩,⟨(R u71 Z1165 71),(R (R (R Z5116 u32 32) u84 84) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2334,(R Z5840 u114 114),Z2334,Z2334⟩,⟨Z3325,Z6940,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z424 65),Z4695,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z5244 u22 22) u32 32),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R u57 Z2515 57),(R Z6226 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3569,(R Z7132 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4853 u76 76) u102 102) u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1877,Z5493,Z1877,Z1877⟩,⟨(R Z2767 u125 125),Z6674,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3805,(R Z7409 u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4083 u14 14) u106 106),(R Z7591 u28 28),(R u1 Z37 1)⟩,⟨Z971,(R (R (R Z5006 u14 14) u102 102) u114 114),Z971,Z971⟩,⟨(R Z2160 u58 58),(R Z5746 u102 102),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6846 u28 28) u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4514 u102 102) u106 106),(R Z7778 u95 95),(R u7 Z315 7)⟩,⟨Z1223,(R (R Z5146 u84 84) u102 102),Z1223,Z1223⟩,⟨Z2417,(R Z5858 u114 114),Z2417,Z2417⟩,⟨Z3378,(R (R Z6999 u28 28) u52 52),Z3378,Z3378⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4740 u14 14) u76 76) u102 102),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u1 Z1674 1),(R (R Z5274 u22 22) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,Z6390,Z2632,Z2632⟩,⟨Z3651,Z7163,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z740 71),(R Z4879 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1937,(R (R Z5604 u32 32) u102 102),Z1937,Z1937⟩,⟨Z2836,Z6733,Z2836,Z2836⟩,⟨Z3839,(R Z7449 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4147 u84 84) u102 102),Z7626,(R u65 Z71 65)⟩,⟨(R u93 Z1058 93),(R Z5034 u14 14),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u107 Z2233 107),(R Z5771 u106 106),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z3059 121),Z6866,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4567 u106 106) u114 114),Z7814,(R u71 Z332 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R Z5172 u84 84) u114 114),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2441,Z5978,Z2441,Z2441⟩,⟨Z3434,Z7049,Z3434,Z3434⟩⟩,⟨⟨Z553,(R (R (R Z4762 u76 76) u84 84) u114 114),Z553,Z553⟩,⟨(R u36 Z1726 36),(R (R Z5298 u22 22) u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2659,Z6514,Z2659,Z2659⟩,⟨Z3710,Z7244,Z3710,Z3710⟩⟩,⟨⟨Z800,(R Z4896 u76 76),Z800,Z800⟩,⟨(R u7 Z1997 7),(R Z5629 u32 32),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,Z6751,Z2864,Z2864⟩,⟨Z3883,Z7495,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4215 u22 22) u106 106),Z7708,Z162⟩,⟨(R Z1126 u94 94),(R (R Z5058 u22 22) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2261,(R Z5787 u106 106),Z2261,Z2261⟩,⟨(R u126 Z3207 126),Z6890,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4651 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1389 u95 95),(R (R Z5211 u22 22) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2484,(R Z6130 u28 28),Z2484,Z2484⟩,⟨Z3508,(R Z7093 u52 52),Z3508,Z3508⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4803 u76 76) u106 106),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1814 u100 100),(R Z5439 u32 32),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2735,(R (R Z6594 u52 52) u95 95),Z2735,Z2735⟩,⟨Z3760,(R Z7276 u52 52),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4919 u14 14) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z2041 36),(R Z5645 u32 32),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2905,Z6788,Z2905,Z2905⟩,⟨(R (R Z3997 u32 32) u76 76),(R Z7528 u28 28),(R (R Z3997 u32 32) u76 76),(R (R Z3997 u32 32) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4008 u76 76) u102 102),(R Z7538 u95 95),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4927 u14 14) u22 22) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z2047 36),(R Z5652 u32 32),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2916,(R Z6796 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4231 u22 22) u114 114),(R Z7725 u52 52),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1135 7),(R (R Z5066 u22 22) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2310,Z5822,Z2310,Z2310⟩,⟨(R (R Z3233 u61 61) u64 64),Z6895,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4666,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5217 u22 22),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2493,(R Z6162 u52 52),Z2493,Z2493⟩,⟨Z3519,Z7100,Z3519,Z3519⟩⟩,⟨⟨Z680,(R (R Z4830 u32 32) u76 76),Z680,Z680⟩,⟨(R u36 Z1825 36),(R Z5457 u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6618,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3776,Z7337,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4038 u76 76),Z7565,(R u65 Z26 65)⟩,⟨Z938,(R (R (R Z4981 u14 14) u32 32) u106 106),Z938,Z938⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5735 u102 102),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2949 121),Z6832,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z285,(R (R Z4427 u32 32) u102 102),(R Z7753 u28 28),Z285⟩,⟨Z1182,(R (R Z5122 u32 32) u84 84),Z1182,Z1182⟩,⟨(R Z2345 u125 125),Z5846,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3339,Z6954,Z3339,Z3339⟩⟩,⟨⟨Z436,Z4707,Z436,Z436⟩,⟨(R Z1578 u32 32),(R (R Z5261 u22 22) u102 102),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2547 121),Z6306,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3608,(R (R Z7143 u52 52) u95 95),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4858 u76 76) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1909,Z5501,Z1909,Z1909⟩,⟨(R u126 Z2807 126),Z6698,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3823,Z7419,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4099 u14 14) u114 114),(R Z7596 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5011 u14 14) u102 102),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u107 Z2219 107),(R Z5751 u102 102),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z3029 57),(R (R Z6854 u52 52) u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4535 u102 102),Z7799,(R u71 Z320 71)⟩,⟨(R Z1231 u84 84),(R (R Z5152 u84 84) u106 106),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2429,Z5864,Z2429,Z2429⟩,⟨Z3386,Z7022,Z3386,Z3386⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4746 u14 14) u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1695 65),(R Z5287 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,Z6422,Z2643,Z2643⟩,⟨Z3661,Z7195,Z3661,Z3661⟩⟩,⟨⟨Z776,(R Z4884 u76 76),Z776,Z776⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5610 u32 32) u106 106),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2851,(R Z6739 u95 95),Z2851,Z2851⟩,⟨Z3860,Z7464,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4165 u84 84) u114 114),Z7663,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R Z5042 u14 14) u114 114),Z1105,Z1105⟩,⟨(R u107 Z2240 107),(R (R Z5776 u106 106) u114 114),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6875,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4583 u106 106),(R Z7828 u52 52),(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5179 u84 84) u114 114),Z1358,Z1358⟩,⟨Z2454,Z6006,Z2454,Z2454⟩,⟨Z3469,Z7075,Z3469,Z3469⟩⟩,⟨⟨Z564,(R (R (R Z4771 u22 22) u32 32) u76 76),Z564,Z564⟩,⟨(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R Z5303 u22 22),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114)⟩,⟨Z2664,(R (R Z6534 u28 28) u95 95),Z2664,Z2664⟩,⟨Z3735,(R Z7253 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R Z809 u76 76),(R Z4903 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2016 71),(R Z5634 u32 32),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2872,Z6757,Z2872,Z2872⟩,⟨(R Z3931 u102 102),Z7500,(R Z3931 u102 102),(R Z3931 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4019 u76 76),(R Z7544 u52 52),(R u1 Z13 1)⟩,⟨(R u26 Z866 26),(R (R Z4933 u14 14) u22 22),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z2064,(R (R Z5712 u102 102) u106 106),Z2064,Z2064⟩,⟨(R Z2925 u128 128),Z6802,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4239 u22 22),(R Z7741 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5070 u22 22) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5826 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z6899 u52 52),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4679 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5236 u22 22) u32 32) u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2503 u128 128),(R Z6194 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3545,Z7120,Z3545,Z3545⟩⟩,⟨⟨Z687,(R (R Z4834 u32 32) u76 76),Z687,Z687⟩,⟨(R u36 Z1833 36),(R Z5465 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2752,Z6638,Z2752,Z2752⟩,⟨Z3783,Z7370,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4044 u76 76),Z7580,(R u65 Z30 65)⟩,⟨Z958,(R (R Z4986 u14 14) u32 32),Z958,Z958⟩,⟨(R u121 Z2128 121),(R (R Z5739 u102 102) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),(R (R Z6839 u28 28) u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4443 u32 32),(R (R Z7764 u28 28) u52 52),(R Z295 u102 102)⟩,⟨(R Z1205 u22 22),(R (R Z5126 u32 32) u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u126 Z2384 126),Z5851,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3353,Z6965,Z3353,Z3353⟩⟩,⟨⟨(R u26 Z456 26),Z4723,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z5266 u22 22) u102 102),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R Z2556 u114 114),Z6334,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3612,Z7149,Z3612,Z3612⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4863 u76 76) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1920 u102 102),Z5506,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2826,Z6713,Z2826,Z2826⟩,⟨Z3827,Z7437,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4116 u14 14),Z7609,(R u65 Z64 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5016 u14 14) u106 106),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u107 Z2223 107),(R Z5764 u106 106),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3046 121),Z6859,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4559 u106 106),Z7804,(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5156 u84 84) u106 106),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2433 107),Z5869,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3415,Z7038,Z3415,Z3415⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4750 u14 14) u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1703 65),(R Z5291 u22 22),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,(R Z6442 u52 52),Z2647,Z2647⟩,⟨Z3672,Z7211,Z3672,Z3672⟩⟩,⟨⟨(R Z783 u32 32),(R Z4888 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1986 7),(R (R Z5614 u32 32) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2855,Z6743,Z2855,Z2855⟩,⟨Z3864,Z7470,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4180 u84 84),(R Z7690 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R (R Z5046 u14 14) u114 114),Z1112,Z1112⟩,⟨Z2254,(R Z5780 u106 106),Z2254,Z2254⟩,⟨Z3117,(R Z6881 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z341 7),(R Z4627 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,(R Z5185 u84 84),Z1370,Z1370⟩,⟨Z2472,(R Z6022 u52 52),Z2472,Z2472⟩,⟨Z3477,Z7084,Z3477,Z3477⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4777 u22 22) u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z5309 u22 22),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z6554 u28 28),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3750,Z7265,Z3750,Z3750⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4910 u14 14) u84 84) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2022 71),(R (R Z5638 u32 32) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2876,(R Z6769 u28 28),Z2876,Z2876⟩,⟨(R (R Z3975 u14 14) u76 76),Z7518,(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4025 u76 76) u114 114),Z7549,(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4955 u14 14) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5716 u102 102) u106 106),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2930 u128 128),Z6810,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4248 u22 22),(R Z7745 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5092 u84 84) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2326,Z5835,Z2326,Z2326⟩,⟨Z3319,Z6926,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R Z4689 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R Z5241 u22 22) u32 32) u114 114),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2507,Z6214,Z2507,Z2507⟩,⟨Z3563,(R Z7126 u52 52),Z3563,Z3563⟩⟩,⟨⟨Z696,(R (R (R Z4849 u76 76) u102 102) u106 106),Z696,Z696⟩,⟨(R (R u36 Z1843 36) u52 52),Z5481,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2761,Z6658,Z2761,Z2761⟩,⟨Z3789,Z7404,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4071 u14 14) u32 32),(R (R Z7588 u28 28) u95 95),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R (R Z4990 u14 14) u32 32),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2151,(R Z5743 u102 102),Z2151,Z2151⟩,⟨(R u121 Z2962 121),(R Z6843 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4459 u32 32),(R Z7773 u95 95),(R u7 Z304 7)⟩,⟨Z1212,(R (R (R Z5142 u84 84) u102 102) u114 114),Z1212,Z1212⟩,⟨Z2404,(R Z5855 u114 114),Z2404,Z2404⟩,⟨Z3373,(R Z6993 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z4734 u14 14) u22 22) u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u1 Z1663 1),(R (R (R Z5271 u22 22) u106 106) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6366 u95 95),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,Z7155,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4867 u76 76) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1925,(R (R Z5601 u32 32) u102 102),Z1925,Z1925⟩,⟨Z2830,Z6726,Z2830,Z2830⟩,⟨Z3833,(R Z7445 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4131 u84 84),(R Z7616 u52 52),(R u65 Z68 65)⟩,⟨Z1053,(R (R Z5020 u14 14) u106 106),Z1053,Z1053⟩,⟨(R u107 Z2228 107),(R (R Z5768 u106 106) u114 114),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6863,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4563 u106 106),Z7811,(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5169 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2438 107),Z5962,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3427,(R Z7043 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z548,(R (R (R Z4758 u76 76) u84 84) u106 106),Z548,Z548⟩,⟨Z1717,(R Z5295 u22 22),Z1717,Z1717⟩,⟨Z2655,(R Z6494 u28 28),Z2655,Z2655⟩,⟨Z3696,Z7223,Z3696,Z3696⟩⟩,⟨⟨Z794,(R (R Z4892 u76 76) u114 114),Z794,Z794⟩,⟨(R u7 Z1993 7),(R (R Z5626 u32 32) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2860,Z6747,Z2860,Z2860⟩,⟨Z3880,(R Z7492 u95 95),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4203 u22 22) u32 32),(R Z7696 u28 28),(R u36 Z159 36)⟩,⟨Z1121,(R Z5053 u14 14),Z1121,Z1121⟩,⟨Z2258,(R Z5784 u106 106),Z2258,Z2258⟩,⟨(R Z3123 u128 128),Z6887,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4643,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,(R Z5190 u84 84),Z1381,Z1381⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6094 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3503,Z7089,Z3503,Z3503⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4782 u22 22) u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u107 Z1802 107),(R (R Z5433 u32 32) u106 106),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),(R Z6570 u95 95),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,⟨Z3757,Z7273,Z3757,Z3757⟩⟩,⟨⟨Z833,(R (R (R Z4915 u14 14) u84 84) u114 114),Z833,Z833⟩,⟨Z2033,(R (R Z5642 u32 32) u114 114),Z2033,Z2033⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6783 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7524 u28 28),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4030 u76 76),Z7557,(R u65 Z21 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4963 u14 14),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2083,(R Z5730 u102 102),Z2083,Z2083⟩,⟨(R u57 Z2945 57),(R Z6816 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4339,(R Z7749 u28 28),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1167 71),(R (R (R Z5117 u32 32) u84 84) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2336,(R Z5841 u114 114),Z2336,Z2336⟩,⟨Z3326,Z6946,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),Z4699,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1571,(R (R Z5245 u22 22) u32 32),Z1571,Z1571⟩,⟨(R u57 Z2516 57),Z6230,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3570,(R Z7134 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4854 u76 76) u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1879,(R Z5495 u114 114),Z1879,Z1879⟩,⟨(R Z2769 u125 125),Z6678,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3806,Z7410,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4084 u14 14) u106 106),(R Z7592 u28 28),(R u1 Z38 1)⟩,⟨Z973,(R (R Z5007 u14 14) u102 102),Z973,Z973⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5747 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3018,(R Z6847 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4515 u102 102) u106 106),(R (R Z7780 u52 52) u95 95),(R u7 Z316 7)⟩,⟨Z1224,(R (R Z5147 u84 84) u102 102),Z1224,Z1224⟩,⟨(R Z2423 u43 43),(R Z5859 u114 114),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3380,(R Z7003 u95 95),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4741 u14 14) u76 76) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1675 1),(R (R Z5275 u22 22) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2635 u52 52),(R Z6394 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3653,(R Z7165 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z742 71),(R Z4880 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5605 u32 32) u102 102),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2842,Z6734,Z2842,Z2842⟩,⟨Z3840,(R Z7452 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4150 u84 84) u106 106),(R Z7630 u52 52),Z87⟩,⟨(R u93 Z1064 93),(R (R Z5036 u14 14) u114 114),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u107 Z2236 107),(R Z5772 u106 106),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6867 u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4568 u106 106) u114 114),Z7818,(R u71 Z333 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5174 u84 84),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2443,Z5986,Z2443,Z2443⟩,⟨Z3439,(R Z7051 u52 52),Z3439,Z3439⟩⟩,⟨⟨Z555,(R (R Z4764 u76 76) u84 84),Z555,Z555⟩,⟨Z1729,(R (R Z5299 u22 22) u114 114),Z1729,Z1729⟩,⟨Z2660,Z6518,Z2660,Z2660⟩,⟨Z3712,(R Z7246 u52 52),Z3712,Z3712⟩⟩,⟨⟨Z804,(R Z4897 u76 76),Z804,Z804⟩,⟨(R u71 Z2007 71),(R Z5630 u32 32),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2865,Z6753,Z2865,Z2865⟩,⟨Z3884,Z7496,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4222 u22 22),(R Z7710 u52 52),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R (R (R Z5060 u22 22) u32 32) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2262 36),(R Z5788 u106 106),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6891 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4654,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1390 u95 95),(R (R Z5212 u22 22) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2485,(R Z6134 u95 95),Z2485,Z2485⟩,⟨Z3509,Z7094,Z3509,Z3509⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4807 u76 76) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u36 Z1819 36),(R Z5440 u32 32),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2738,Z6602,Z2738,Z2738⟩,⟨Z3761,Z7278,Z3761,Z3761⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4920 u14 14) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z2042 36),(R Z5646 u32 32),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2908,Z6789,Z2908,Z2908⟩,⟨(R (R Z3999 u32 32) u76 76),(R (R Z7529 u28 28) u52 52),(R (R Z3999 u32 32) u76 76),(R (R Z3999 u32 32) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4010 u76 76) u106 106),Z7539,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z4929 u14 14) u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z2048 36),(R (R Z5709 u102 102) u106 106),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2917,Z6798,Z2917,Z2917⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4235 u22 22),(R (R Z7733 u28 28) u95 95),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1137 7),(R (R (R Z5067 u22 22) u84 84) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5823 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6896,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4667,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5218 u22 22),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2495,Z6166,Z2495,Z2495⟩,⟨Z3521,Z7102,Z3521,Z3521⟩⟩,⟨⟨Z682,(R (R Z4831 u32 32) u76 76),Z682,Z682⟩,⟨(R u36 Z1827 36),(R Z5461 u102 102),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2745 u61 61),(R Z6622 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3778,Z7338,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4041 u76 76),(R Z7566 u52 52),(R u65 Z27 65)⟩,⟨Z940,(R (R Z4983 u14 14) u32 32),Z940,Z940⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5736 u102 102),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2951 121),Z6834,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z287,(R (R Z4429 u32 32) u106 106),(R Z7754 u28 28),Z287⟩,⟨Z1189,(R (R Z5123 u32 32) u84 84),Z1189,Z1189⟩,⟨(R Z2346 u125 125),Z5847,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3341,(R Z6957 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z440,Z4711,Z440,Z440⟩,⟨(R Z1579 u29 29),(R (R (R Z5262 u22 22) u102 102) u114 114),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2548 121),(R Z6310 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7145,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4860 u76 76) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1911,Z5502,Z1911,Z1911⟩,⟨(R u126 Z2813 126),(R Z6702 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3824,(R Z7421 u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4103 u14 14),Z7605,(R u1 Z44 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5013 u14 14) u106 106),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u107 Z2220 107),(R Z5752 u102 102),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z3031 57),Z6856,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4539 u102 102),(R Z7801 u52 52),(R u71 Z321 71)⟩,⟨(R Z1233 u84 84),(R (R Z5153 u84 84) u106 106),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2430,Z5865,Z2430,Z2430⟩,⟨Z3388,Z7023,Z3388,Z3388⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4747 u14 14) u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1698 65),(R Z5288 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,Z6430,Z2644,Z2644⟩,⟨Z3663,Z7198,Z3663,Z3663⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4885 u76 76),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1977,(R (R (R Z5611 u32 32) u106 106) u114 114),Z1977,Z1977⟩,⟨Z2852,Z6740,Z2852,Z2852⟩,⟨Z3861,Z7465,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4172 u84 84),Z7668,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,(R (R Z5043 u14 14) u114 114),Z1106,Z1106⟩,⟨(R u107 Z2241 107),(R (R Z5777 u106 106) u114 114),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6876 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4587 u106 106),(R Z7844 u52 52),(R u7 Z338 7)⟩,⟨Z1361,(R (R Z5180 u84 84) u114 114),Z1361,Z1361⟩,⟨Z2459,Z6010,Z2459,Z2459⟩,⟨Z3470,Z7078,Z3470,Z3470⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4773 u22 22) u76 76) u102 102),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5305 u22 22),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2665,(R Z6538 u28 28),Z2665,Z2665⟩,⟨Z3737,(R Z7254 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4904 u14 14) u22 22) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u71 Z2018 71),(R Z5635 u32 32),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2873,Z6759,Z2873,Z2873⟩,⟨Z3947,(R Z7512 u28 28),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4022 u76 76),Z7546,(R u1 Z14 1)⟩,⟨(R u26 Z873 26),(R (R Z4935 u14 14) u22 22),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2076,(R (R Z5713 u102 102) u106 106),Z2076,Z2076⟩,⟨(R Z2926 u128 128),(R Z6804 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4240 u22 22),(R Z7742 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5071 u22 22) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2321 u61 61),(R Z5827 u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z6900,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4683 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5237 u22 22) u32 32) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2504 u128 128),(R Z6198 u95 95),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3546,Z7121,Z3546,Z3546⟩⟩,⟨⟨Z689,(R (R Z4835 u32 32) u76 76),Z689,Z689⟩,⟨(R u36 Z1836 36),(R Z5466 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2755,Z6642,Z2755,Z2755⟩,⟨Z3784,Z7372,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4046 u76 76),Z7581,(R u65 Z31 65)⟩,⟨Z961,(R (R Z4987 u14 14) u32 32),Z961,Z961⟩,⟨Z2138,(R (R Z5740 u102 102) u114 114),Z2138,Z2138⟩,⟨(R u121 Z2956 121),(R Z6840 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4445 u32 32) u114 114),(R Z7769 u95 95),(R Z296 u102 102)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R (R Z5138 u84 84) u102 102) u106 106),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u126 Z2390 126),Z5852,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,(R Z6969 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u26 Z460 26),Z4731,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5267 u22 22) u102 102),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6338,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3613,(R Z7150 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4864 u76 76) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1921 u102 102),Z5508,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2827,(R Z6721 u28 28),Z2827,Z2827⟩,⟨Z3828,Z7439,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4121 u22 22) u84 84),(R Z7610 u52 52),(R u65 Z65 65)⟩,⟨(R Z1046 u22 22),(R (R Z5017 u14 14) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u107 Z2224 107),(R Z5765 u106 106),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6860,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4560 u106 106),Z7808,(R u71 Z326 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5165 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2434 107),Z5871,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3422,Z7039,Z3422,Z3422⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1704 65),(R (R Z5292 u22 22) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2648,Z6446,Z2648,Z2648⟩,⟨Z3674,Z7212,Z3674,Z3674⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4889 u76 76) u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u7 Z1987 7),(R (R Z5615 u32 32) u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2856,Z6744,Z2856,Z2856⟩,⟨Z3866,(R Z7472 u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4182 u84 84),(R Z7692 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z5047 u14 14),Z1114,Z1114⟩,⟨Z2255,(R Z5781 u106 106),Z2255,Z2255⟩,⟨(R Z3118 u128 128),Z6884,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4628 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,(R Z5187 u84 84),Z1375,Z1375⟩,⟨(R (R Z2475 u46 46) u64 64),Z6026,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3498,(R Z7085 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4778 u22 22) u76 76) u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R Z5310 u22 22),(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z6558 u28 28),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,⟨Z3752,Z7267,Z3752,Z3752⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4911 u14 14) u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2023 71),(R (R Z5639 u32 32) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2877,Z6772,Z2877,Z2877⟩,⟨(R (R Z3976 u14 14) u76 76),(R Z7520 u52 52),(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4026 u76 76) u114 114),(R Z7550 u52 52),(R u1 Z18 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4956 u14 14) u106 106),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z2080 u102 102),(R Z5725 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2939 57),Z6811,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4251 u22 22),(R (R Z7746 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5099 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2328,(R Z5838 u114 114),Z2328,Z2328⟩,⟨Z3321,Z6938,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R Z4691 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z5242 u22 22) u32 32),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨(R u57 Z2509 57),Z6218,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z7129 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4851 u76 76) u102 102),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5482 u114 114),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2764,(R Z6666 u52 52),Z2764,Z2764⟩,⟨Z3801,Z7407,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4079 u14 14) u102 102),(R Z7589 u28 28),Z35⟩,⟨(R Z968 u84 84),(R (R (R Z5002 u14 14) u102 102) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5744 u102 102),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),(R Z6844 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4463 u32 32),(R (R Z7774 u52 52) u95 95),(R u7 Z305 7)⟩,⟨Z1217,(R (R Z5144 u84 84) u102 102),Z1217,Z1217⟩,⟨Z2409,(R Z5856 u114 114),Z2409,Z2409⟩,⟨Z3375,(R Z6995 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4736 u14 14) u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1666 1),(R (R Z5272 u22 22) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6370,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3647,(R Z7156 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z733 71),(R Z4876 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1928,(R (R (R Z5602 u32 32) u102 102) u114 114),Z1928,Z1928⟩,⟨Z2831,(R Z6729 u52 52),Z2831,Z2831⟩,⟨Z3835,(R Z7446 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4145 u84 84) u102 102),Z7623,(R u65 Z69 65)⟩,⟨(R u93 Z1054 93),(R (R Z5030 u14 14) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u107 Z2230 107),(R Z5769 u106 106),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z3057 121),Z6864,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4564 u106 106),Z7812,(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5170 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2439 107),Z5970,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3428,(R Z7044 u95 95),Z3428,Z3428⟩⟩,⟨⟨Z550,(R (R Z4760 u76 76) u84 84),Z550,Z550⟩,⟨(R u36 Z1723 36),(R Z5296 u22 22),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2657,Z6502,Z2657,Z2657⟩,⟨Z3707,Z7240,Z3707,Z3707⟩⟩,⟨⟨Z798,(R (R Z4893 u76 76) u114 114),Z798,Z798⟩,⟨(R u7 Z1995 7),(R Z5627 u32 32),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2862,Z6749,Z2862,Z2862⟩,⟨Z3881,Z7493,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4211 u22 22) u102 102),Z7705,(R u36 Z160 36)⟩,⟨(R Z1123 u94 94),(R Z5054 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2259 36),(R Z5785 u106 106),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u126 Z3204 126),Z6888,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4647,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,(R Z5191 u84 84),Z1387,Z1387⟩,⟨Z2481,Z6110,Z2481,Z2481⟩,⟨Z3505,Z7090,Z3505,Z3505⟩⟩,⟨⟨Z632,(R (R Z4783 u22 22) u76 76),Z632,Z632⟩,⟨(R u107 Z1805 107),(R Z5435 u32 32),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2719,(R Z6582 u95 95),Z2719,Z2719⟩,⟨Z3758,Z7274,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4917 u14 14) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z2035 36),(R Z5643 u32 32),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6785,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R (R Z3983 u22 22) u76 76),(R Z7526 u28 28),(R (R Z3983 u22 22) u76 76),(R (R Z3983 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4031 u76 76),(R Z7559 u52 52),(R u65 Z22 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4964 u14 14),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2089 57),(R (R Z5732 u102 102) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),Z6821,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4347 u114 114),(R Z7750 u28 28),(R Z269 u14 14)⟩,⟨(R u71 Z1171 71),(R (R Z5119 u32 32) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2339,(R Z5842 u114 114),Z2339,Z2339⟩,⟨Z3328,(R Z6950 u95 95),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z428 65),Z4702,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1572,(R (R Z5246 u22 22) u32 32),Z1572,Z1572⟩,⟨(R u57 Z2518 57),Z6270,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R (R Z7135 u28 28) u52 52),Z3572,Z3572⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4855 u76 76) u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1893,(R Z5496 u114 114),Z1893,Z1893⟩,⟨(R Z2770 u125 125),(R Z6682 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3808,(R Z7413 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4091 u14 14),(R Z7593 u28 28),(R u1 Z39 1)⟩,⟨Z976,(R (R Z5008 u14 14) u102 102),Z976,Z976⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5748 u102 102),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),(R Z6848 u95 95),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4523 u102 102),(R Z7790 u95 95),(R u7 Z317 7)⟩,⟨Z1228,(R (R Z5149 u84 84) u106 106),Z1228,Z1228⟩,⟨(R Z2426 u43 43),(R Z5860 u114 114),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3382,Z7009,Z3382,Z3382⟩⟩,⟨⟨Z493,(R (R Z4743 u14 14) u76 76),Z493,Z493⟩,⟨(R u65 Z1689 65),(R (R Z5276 u22 22) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2637 u52 52),Z6406,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3654,Z7167,Z3654,Z3654⟩⟩,⟨⟨(R u71 Z746 71),(R Z4881 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1946 u46 46),(R (R Z5606 u32 32) u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2848,Z6735,Z2848,Z2848⟩,⟨Z3854,(R Z7454 u95 95),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4152 u84 84) u106 106),(R (R Z7650 u28 28) u52 52),Z88⟩,⟨(R u93 Z1067 93),(R Z5037 u14 14),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u107 Z2237 107),(R Z5773 u106 106),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3071,Z6869,Z3071,Z3071⟩⟩,⟨⟨Z334,(R Z4571 u106 106),Z7823,Z334⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5175 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 Z2444 107),(R Z5990 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3443,Z7068,Z3443,Z3443⟩⟩,⟨⟨Z557,(R (R Z4765 u76 76) u84 84),Z557,Z557⟩,⟨Z1730,(R (R Z5300 u22 22) u114 114),Z1730,Z1730⟩,⟨Z2661,Z6522,Z2661,Z2661⟩,⟨Z3713,(R Z7249 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z805 u76 76),(R Z4899 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2010 71),(R Z5631 u32 32),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2866,(R Z6754 u28 28),Z2866,Z2866⟩,⟨Z3885,Z7497,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4223 u22 22),Z7713,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1128 u94 94),(R (R (R Z5062 u22 22) u84 84) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2274 107),(R Z5817 u114 114),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3211,(R Z6892 u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z366 71),Z4655,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1392 u95 95),(R Z5214 u22 22),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2487,Z6138,Z2487,Z2487⟩,⟨Z3512,Z7096,Z3512,Z3512⟩⟩,⟨⟨(R u93 Z644 93),(R Z4811 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u36 Z1820 36),(R Z5441 u32 32),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6606,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3762,Z7283,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4922 u14 14) u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2044,(R Z5648 u32 32),Z2044,Z2044⟩,⟨Z2910,Z6790,Z2910,Z2910⟩,⟨(R (R Z4000 u32 32) u76 76),(R Z7533 u95 95),(R (R Z4000 u32 32) u76 76),(R (R Z4000 u32 32) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4012 u76 76) u106 106),Z7541,(R u1 Z9 1)⟩,⟨Z859,(R (R (R Z4931 u14 14) u22 22) u114 114),Z859,Z859⟩,⟨Z2050,(R (R Z5710 u102 102) u106 106),Z2050,Z2050⟩,⟨Z2920,Z6799,Z2920,Z2920⟩⟩,⟨⟨Z194,(R Z4236 u22 22),(R (R Z7734 u28 28) u95 95),Z194⟩,⟨(R u7 Z1139 7),(R (R Z5068 u22 22) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5824 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3254,Z6897,Z3254,Z3254⟩⟩,⟨⟨Z386,Z4671,Z386,Z386⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5220 u22 22),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2498,Z6174,Z2498,Z2498⟩,⟨Z3524,Z7103,Z3524,Z3524⟩⟩,⟨⟨Z683,(R (R (R Z4832 u32 32) u76 76) u114 114),Z683,Z683⟩,⟨(R u36 Z1829 36),(R Z5462 u102 102),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2746,Z6626,Z2746,Z2746⟩,⟨Z3780,(R Z7354 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4042 u76 76),(R Z7568 u28 28),(R u65 Z28 65)⟩,⟨Z942,(R (R Z4984 u14 14) u32 32),Z942,Z942⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5737 u102 102),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2952 121),Z6835,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,(R (R Z4431 u32 32) u106 106),(R Z7759 u28 28),Z290⟩,⟨Z1201,(R (R Z5124 u32 32) u84 84),Z1201,Z1201⟩,⟨(R Z2347 u125 125),Z5849,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,Z6958,Z3351,Z3351⟩⟩,⟨⟨(R u26 Z443 26),Z4715,(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1649,(R (R Z5263 u22 22) u102 102),Z1649,Z1649⟩,⟨(R u121 Z2550 121),Z6318,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,Z7147,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4861 u76 76) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1914,Z5504,Z1914,Z1914⟩,⟨(R (R Z2821 u102 102) u114 114),Z6706,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,⟨Z3825,Z7427,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4107 u14 14),Z7607,(R u65 Z62 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5014 u14 14) u106 106),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u107 Z2221 107),(R (R Z5762 u106 106) u114 114),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z3033 57),Z6857,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4547 u102 102),Z7802,(R u71 Z322 71)⟩,⟨(R Z1234 u84 84),(R (R Z5154 u84 84) u106 106),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2431,Z5866,Z2431,Z2431⟩,⟨Z3390,Z7024,Z3390,Z3390⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4748 u14 14) u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1700 65),(R Z5289 u22 22),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z6434,Z2645,Z2645⟩,⟨Z3665,(R Z7200 u52 52),Z3665,Z3665⟩⟩,⟨⟨(R Z780 u14 14),(R Z4886 u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u7 Z1981 7),(R (R Z5612 u32 32) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2853,Z6741,Z2853,Z2853⟩,⟨Z3862,(R Z7466 u52 52),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4176 u84 84),(R Z7671 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R Z5044 u14 14) u114 114),Z1108,Z1108⟩,⟨Z2242,(R (R Z5778 u106 106) u114 114),Z2242,Z2242⟩,⟨Z3106,Z6877,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z339 7),(R Z4588 u106 106),Z7847,(R u7 Z339 7)⟩,⟨(R Z1365 u28 28),(R (R Z5181 u84 84) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2461,Z6014,Z2461,Z2461⟩,⟨Z3471,(R Z7080 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4774 u22 22) u76 76) u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5306 u22 22),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2697,(R Z6542 u28 28),Z2697,Z2697⟩,⟨Z3738,(R Z7256 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z811,(R (R Z4906 u14 14) u84 84),Z811,Z811⟩,⟨(R u71 Z2019 71),(R Z5636 u32 32),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2874,Z6760,Z2874,Z2874⟩,⟨(R (R Z3973 u14 14) u76 76),Z7514,(R (R Z3973 u14 14) u76 76),(R (R Z3973 u14 14) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4023 u76 76),Z7547,(R u1 Z15 1)⟩,⟨(R u26 Z879 26),(R (R Z4936 u14 14) u22 22),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5714 u102 102) u106 106),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2928 u128 128),Z6807,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4243 u22 22),(R Z7743 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5072 u22 22) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2323,Z5830,Z2323,Z2323⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z6911,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4687 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1490 93),(R (R Z5239 u22 22) u32 32),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2505 u128 128),Z6202,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3547,Z7123,Z3547,Z3547⟩⟩,⟨⟨Z691,(R (R Z4836 u32 32) u76 76),Z691,Z691⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5470 u106 106),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2757,(R Z6646 u52 52),Z2757,Z2757⟩,⟨Z3786,Z7398,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4049 u14 14) u84 84),Z7584,(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R (R Z4988 u14 14) u32 32),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2140,(R (R Z5741 u102 102) u114 114),Z2140,Z2140⟩,⟨(R u121 Z2957 121),(R Z6841 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4447 u32 32) u114 114),(R Z7771 u95 95),(R Z297 u102 102)⟩,⟨(R Z1207 u32 32),(R (R Z5140 u84 84) u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5853 u114 114),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3357,Z6976,Z3357,Z3357⟩⟩,⟨⟨(R Z462 u14 14),Z4732,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5269 u22 22) u106 106),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6342 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3620,Z7153,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4865 u76 76) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1922 u102 102),(R (R (R Z5598 u32 32) u102 102) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2828,Z6723,Z2828,Z2828⟩,⟨Z3829,Z7440,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4124 u22 22) u84 84),Z7613,(R u65 Z66 65)⟩,⟨(R Z1049 u29 29),(R (R Z5018 u14 14) u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u107 Z2225 107),(R Z5766 u106 106),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z3048 121),(R Z6861 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4561 u106 106),Z7809,(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R (R Z5166 u84 84) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2435,Z5872,Z2435,Z2435⟩,⟨Z3424,Z7040,Z3424,Z3424⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4755 u32 32) u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u36 Z1714 36),(R Z5293 u22 22),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2649,Z6450,Z2649,Z2649⟩,⟨Z3675,(R Z7217 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z787,(R (R Z4890 u76 76) u114 114),Z787,Z787⟩,⟨(R u7 Z1990 7),(R (R Z5616 u32 32) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,Z6745,Z2858,Z2858⟩,⟨Z3868,Z7479,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z141,(R Z4183 u84 84),(R Z7693 u28 28),Z141⟩,⟨Z1115,(R Z5049 u14 14),Z1115,Z1115⟩,⟨(R u36 Z2256 36),(R Z5782 u106 106),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R Z3119 u128 128),Z6885,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4631,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1376,(R Z5188 u84 84),Z1376,Z1376⟩,⟨(R (R Z2477 u46 46) u64 64),Z6030,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3500,(R Z7086 u95 95),Z3500,Z3500⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4780 u22 22) u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1765,(R Z5311 u22 22),Z1765,Z1765⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R Z6562 u28 28) u52 52),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,⟨Z3754,Z7268,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4913 u14 14) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2030,(R (R Z5640 u32 32) u114 114),Z2030,Z2030⟩,⟨Z2878,Z6774,Z2878,Z2878⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z7522 u28 28) u95 95),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4027 u76 76) u114 114),Z7554,(R u65 Z19 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4959 u14 14),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z2081 u100 100),(R (R Z5726 u102 102) u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2940 57),Z6813,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4252 u22 22),(R Z7747 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5101 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2330,(R Z5839 u114 114),Z2330,Z2330⟩,⟨Z3323,Z6939,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z422 65),(R Z4692 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5243 u22 22) u32 32),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z6222,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R Z7130 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4852 u76 76) u102 102),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1871,Z5491,Z1871,Z1871⟩,⟨(R Z2766 u125 125),Z6670,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3803,Z7408,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4082 u14 14) u106 106),(R Z7590 u28 28),(R u1 Z36 1)⟩,⟨Z969,(R (R Z5005 u14 14) u102 102),Z969,Z969⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5745 u102 102),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6845 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4467 u32 32),(R Z7777 u95 95),(R u7 Z306 7)⟩,⟨Z1222,(R (R Z5145 u84 84) u102 102),Z1222,Z1222⟩,⟨Z2411,(R Z5857 u114 114),Z2411,Z2411⟩,⟨Z3376,(R Z6996 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z4738 u14 14) u32 32) u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1672 1),(R (R Z5273 u22 22) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6374,Z2613,Z2613⟩,⟨Z3649,Z7158,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4877 u76 76) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1931,(R (R Z5603 u32 32) u102 102),Z1931,Z1931⟩,⟨Z2833,Z6731,Z2833,Z2833⟩,⟨Z3837,(R Z7448 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4146 u84 84) u102 102),(R Z7625 u52 52),(R u65 Z70 65)⟩,⟨Z1056,(R Z5032 u14 14),Z1056,Z1056⟩,⟨(R u107 Z2232 107),(R Z5770 u106 106),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6865,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4566 u106 106) u114 114),(R Z7813 u52 52),(R u71 Z331 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5171 u84 84),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u107 Z2440 107),Z5974,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3430,Z7045,Z3430,Z3430⟩⟩,⟨⟨Z551,(R (R Z4761 u76 76) u84 84),Z551,Z551⟩,⟨(R u36 Z1724 36),(R Z5297 u22 22),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2658,Z6506,Z2658,Z2658⟩,⟨Z3708,Z7243,Z3708,Z3708⟩⟩,⟨⟨Z799,(R Z4894 u76 76),Z799,Z799⟩,⟨(R u7 Z1996 7),(R Z5628 u32 32),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2863,Z6750,Z2863,Z2863⟩,⟨Z3882,Z7494,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4214 u22 22) u106 106),Z7707,(R u36 Z161 36)⟩,⟨(R Z1124 u94 94),(R Z5056 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2260 36),(R Z5786 u106 106),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u126 Z3205 126),Z6889,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4649 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1388 u95 95),(R (R Z5209 u22 22) u32 32),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2482,Z6114,Z2482,Z2482⟩,⟨Z3506,Z7091,Z3506,Z3506⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4802 u76 76) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u107 Z1808 107),(R (R Z5437 u32 32) u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2731,(R Z6586 u95 95),Z2731,Z2731⟩,⟨Z3759,Z7275,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4918 u14 14) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z2036 36),(R Z5644 u32 32),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6786,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z3990 u76 76),(R Z7527 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4034 u76 76),Z7560,(R u65 Z23 65)⟩,⟨Z917,(R Z4965 u14 14),Z917,Z917⟩,⟨(R u57 Z2091 57),(R Z5733 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2947 57),(R Z6829 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4355,(R Z7751 u28 28),(R (R Z271 u14 14) u22 22)⟩,⟨(R u71 Z1174 71),(R (R Z5120 u32 32) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2342 u125 125),Z5844,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3335,Z6951,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),Z4703,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R (R Z5258 u22 22) u102 102) u106 106),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u57 Z2525 57),Z6294,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3579,(R Z7136 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z705,(R (R Z4856 u76 76) u102 102),Z705,Z705⟩,⟨Z1894,(R Z5497 u114 114),Z1894,Z1894⟩,⟨(R Z2771 u125 125),Z6690,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3818,Z7415,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4095 u14 14),(R Z7594 u28 28),(R u1 Z40 1)⟩,⟨Z982,(R (R Z5009 u14 14) u102 102),Z982,Z982⟩,⟨(R u107 Z2216 107),(R Z5749 u102 102),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3020 57),(R Z6849 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4530 u102 102) u114 114),Z7797,(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R (R Z5150 u84 84) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2427 u43 43),(R Z5861 u114 114),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3384,Z7011,Z3384,Z3384⟩⟩,⟨⟨Z514,(R (R Z4744 u14 14) u76 76),Z514,Z514⟩,⟨(R u65 Z1692 65),(R Z5285 u22 22),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2640,(R Z6410 u28 28),Z2640,Z2640⟩,⟨Z3656,(R Z7168 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z749 71),(R Z4882 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5607 u32 32) u102 102),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2849,Z6737,Z2849,Z2849⟩,⟨Z3858,Z7461,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4162 u84 84),Z7660,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,(R Z5040 u14 14),Z1072,Z1072⟩,⟨(R u107 Z2238 107),(R (R Z5774 u106 106) u114 114),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6872 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4573 u106 106),(R Z7825 u52 52),(R u7 Z335 7)⟩,⟨Z1341,(R Z5176 u84 84),Z1341,Z1341⟩,⟨(R u107 Z2446 107),Z5998,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3445,(R Z7072 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z559,(R (R Z4766 u76 76) u84 84),Z559,Z559⟩,⟨Z1731,(R (R Z5301 u22 22) u114 114),Z1731,Z1731⟩,⟨Z2662,(R Z6526 u52 52),Z2662,Z2662⟩,⟨Z3715,(R Z7250 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R Z806 u76 76),(R Z4901 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2012 71),(R (R Z5632 u32 32) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2868,(R Z6755 u95 95),Z2868,Z2868⟩,⟨(R Z3895 u76 76),Z7498,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4227 u22 22),Z7714,(R (R Z190 u84 84) u100 100)⟩,⟨Z1129,(R (R (R Z5063 u22 22) u84 84) u106 106),Z1129,Z1129⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5819,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3231,Z6893,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z367 71),Z4659,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1393 u95 95),(R Z5215 u22 22),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2489,Z6142,Z2489,Z2489⟩,⟨Z3515,(R Z7097 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z647,(R (R (R Z4827 u32 32) u76 76) u102 102),Z647,Z647⟩,⟨(R u36 Z1822 36),(R Z5442 u32 32),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6610,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3763,Z7286,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2045,(R Z5649 u32 32),Z2045,Z2045⟩,⟨Z2911,(R Z6791 u52 52),Z2911,Z2911⟩,⟨(R (R Z4006 u76 76) u102 102),(R Z7534 u95 95),(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33596 ok33596)
