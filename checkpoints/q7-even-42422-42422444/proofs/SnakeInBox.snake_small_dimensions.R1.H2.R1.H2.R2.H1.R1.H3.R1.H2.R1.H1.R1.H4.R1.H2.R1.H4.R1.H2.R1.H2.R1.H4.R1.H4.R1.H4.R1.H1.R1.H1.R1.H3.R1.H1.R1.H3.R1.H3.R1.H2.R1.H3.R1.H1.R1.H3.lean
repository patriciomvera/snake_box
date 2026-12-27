import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s34641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342687) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 1026915279752134700) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 1103472078725873686) (lf 1597507) (lf 1597507)) (node (lf 6510215200) (lf 8191264186018032074788) (lf 6510215200) (lf 6510215200))) (node (node (lf 1155211) (lf 1053947874981527616) (lf 1155211) (lf 1155211)) (node (lf 129205167055019) (lf 7527172402059630149686) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535120437257) (lf 6051162634893771505672) (lf 44535120437257) (lf 44535120437257)) (node (lf 60480320978986) (lf 7674728344649111994430) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 14027202705) (lf 136354743804004) (lf 14027202705) (lf 14027202705)) (node (lf 12953460909) (lf 8855337980866691924032) (lf 12953460909) (lf 12953460909)) (node (lf 8707800064226900869260) (lf 7453160222693544607756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175177937)) (node (node (lf 10805813403) (lf 7822230220953321111580) (lf 10805813403) (lf 10805813403)) (node (lf 16711688377) (lf 8412697198885266473044) (lf 16711688377) (lf 16711688377)) (node (lf 14295916691) (lf 6272613645666841002010) (lf 14295916691) (lf 14295916691)) (lf 3260687))) (node (node (node (lf 1204359) (lf 16643194891) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 7379562419573154644020) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336097181763) (lf 1103503965234642976) (lf 42336097181763) (lf 42336097181763)) (node (lf 8634112179769926238370) (lf 7453367402570055188518) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293049477) (lf 1035937874518523976) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 1026920777310273590) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712329) (lf 6125039683181291503624) (lf 1712329) (lf 1712329)) (lf 1071985919098699946)) (node (node (lf 12147990661) (lf 954857684640038936) (lf 12147990661) (lf 12147990661)) (node (lf 3691405347) (lf 1117019164310814784) (lf 3691405347) (lf 3691405347)) (node (lf 14027448519) (lf 909828289194442764) (lf 14027448519) (lf 14027448519)) (lf 134155586912434)) (node (node (lf 10805829787) (lf 7822320292945868685340) (lf 10805829787) (lf 10805829787)) (node (lf 102816283967642) (lf 8486529214475047567450) (lf 102816283967642) (lf 102816283967642)) (node (lf 1728711) (lf 7453367395972985421850) (lf 1728711) (lf 1728711)) (lf 3244321))) (node (node (node (lf 4630814725) (lf 98965106982964) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 8633995059783214399540) (lf 11879637157) (lf 11879637157)) (node (lf 125908377182403) (lf 1103489671985922086) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 7674737340853250474026) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433745) (lf 1053954470104891403) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 8043681238323460374586) (lf 7449485359) (lf 7449485359)) (node (lf 120410282221763) (lf 6494019600652427411464) (lf 120410282221763) (lf 120410282221763)) (lf 62129856897103)) (node (node (lf 12282159251) (lf 136351656099864) (lf 12282159251) (lf 12282159251)) (node (lf 434212) (lf 981894676372734024) (lf 434212) (lf 434212)) (node (lf 62128917192783) (lf 7453205264187376533526) (lf 62128917192783) (lf 62128917192783)) (lf 16040845503)) (node (node (lf 53328528777241) (lf 1117024659453116444) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691372719) (lf 1117021365750022244) (lf 106115691372719) (lf 106115691372719)) (node (lf 52232909840411) (lf 891813892027105312) (lf 52232909840411) (lf 52232909840411)) (lf 3211569))) (node (node (node (lf 1122439) (lf 100064618610742) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 1053941275965521972) (lf 1400875) (lf 1400875)) (node (lf 56630151028807) (lf 134703329247300) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974503) (lf 891817192172601406) (lf 1974503) (lf 1974503))) (node (node (lf 5435957261) (lf 119856096346202) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1035930175722487866) (lf 1450033) (lf 1450033)) (node (lf 43985633099844) (lf 7453340364479616499720) (lf 43985633099844) (lf 43985633099844)) (lf 16040943791)) (node (node (lf 102814874558611) (lf 1080976068271767576) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841239) (lf 1117021363870974024) (lf 105015642841239) (lf 105015642841239)) (node (lf 114912724066449) (lf 882806692101259286) (lf 114912724066449) (lf 114912724066449)) (lf 3318163)) (node (node (lf 105563922071696) (lf 7822320301741961707564) (lf 105563922071696) (lf 105563922071696)) (node (lf 35738289045536) (lf 1103492968507588616) (lf 35738289045536) (lf 35738289045536)) (node (lf 53332690034767) (lf 828755800930730020) (lf 53332690034767) (lf 53332690034767)) (lf 3293511)))) (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 1117019162968637484) (lf 11611185315) (lf 11611185315)) (node (lf 5570617411) (lf 1103489670912180246) (lf 5570617411) (lf 5570617411)) (node (lf 6778806339) (lf 7453250308979743342630) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155085) (lf 918844284206678088) (lf 1155085) (lf 1155085)) (node (lf 8633913991695816810634) (lf 8412616117599299239990) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13490512069) (lf 7453115184498247565320) (lf 13490512069) (lf 13490512069)) (node (lf 131407546245323) (lf 8191264200311683235902) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5570256915) (lf 136354877718539) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607917) (lf 8412670166292385923136) (lf 132504104607917) (lf 132504104607917)) (node (lf 1695823) (lf 7453205258689818394636) (lf 1695823) (lf 1695823)) (lf 141303419117745)) (node (node (lf 87971467575436) (lf 8486313007608072929308) (lf 87971467575436) (lf 87971467575436)) (node (lf 32439015923739) (lf 1026937269984690260) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698569923) (lf 828752501724708890) (lf 14698569923) (lf 14698569923)) (lf 3211543))) (node (node (node (lf 1335435) (lf 1053928083772227612) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 8412580087702768582708) (lf 56628540203047) (lf 56628540203047)) (node (lf 55530505183301) (lf 1103478676735262756) (lf 55530505183301) (lf 55530505183301)) (node (lf 55531914428452) (lf 7674755353052736733222) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 6346382602072256233604) (lf 1080973871060746312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 8634103147273783115830) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 7305631303900850290696) (lf 1663051) (lf 1663051)) (lf 15906726061)) (node (node (lf 98966516678788) (lf 136350984929304) (lf 98966516678788) (lf 98966516678788)) (node (lf 12148170915) (lf 8043699260418551283784) (lf 12148170915) (lf 12148170915)) (node (lf 14966972619) (lf 7674728317161321299980) (lf 14966972619) (lf 14966972619)) (lf 2007221)) (node (node (lf 10671579287) (lf 8855337961075482624028) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244527) (lf 8855491117547673960538) (lf 35738356244527) (lf 35738356244527)) (node (lf 1630359) (lf 8781559990880253329434) (lf 1630359) (lf 1630359)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 1035926877187244043) (lf 13221568645) (lf 13221568645)) (node (lf 1368201) (lf 954862083492184116) (lf 1368201) (lf 1368201)) (node (lf 125908377215173) (lf 1103503965637296166) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007367) (lf 882806693846089776) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695883) (lf 136353133191244) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 8633977048683239768122) (lf 7449468967) (lf 7449468967)) (node (lf 129206509461699) (lf 7231916385199915925512) (lf 129206509461699) (lf 129206509461699)) (lf 13503521126143666798638)) (node (node (lf 2147688470) (lf 136351924568088) (lf 2147688470) (lf 2147688470)) (node (lf 1098979476296319140) (lf 8855419050058031251528) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 62127843418129) (lf 6493992586751244533782) (lf 62127843418129) (lf 62127843418129)) (lf 140753462083774)) (node (node (lf 53330676293649) (lf 1116991675177533484) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575583) (lf 1117024664687607914) (lf 12953575583) (lf 12953575583)) (node (lf 51683154018330) (lf 7453340377673756033056) (lf 51683154018330) (lf 51683154018330)) (lf 3326257))) (node (node (node (lf 1122313) (lf 918836583665713163) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 8634103146174271488052) (lf 58827831894059) (lf 58827831894059)) (node (lf 12027736546106338197510) (lf 134705074077790) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175112393) (lf 909834889216999492) (lf 16175112393) (lf 16175112393))) (node (node (lf 3288604689) (lf 136354072715354) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 8855464078357723643962) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082885) (lf 8191237149027105013768) (lf 114912724082885) (lf 114912724082885)) (lf 1974385)) (node (node (lf 120409073901723) (lf 136353669611544) (lf 120409073901723) (lf 120409073901723)) (node (lf 828762948696850582) (lf 8855392030659290234956) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 941365585509941392) (lf 1071957876451164182) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260681)) (node (node (lf 2886000675) (lf 8486403088396713525292) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744825) (lf 1103464381473275916) (lf 141300197744825) (lf 141300197744825)) (node (lf 1576312102422429726) (lf 7453277329477995986980) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3244363)))) (node (node (node (node (lf 548883) (lf 16644104203) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 8633895980591412068404) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235326147) (lf 1103512760656707606) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 882806693175001126) (lf 15772459235) (lf 15772459235))) (node (node (lf 80999653353768227677749252) (lf 954873081494143048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 1117004869988352054) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 828744803935240200) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411962059) (lf 8191264204709729747014) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1728659) (lf 136355549077616) (lf 1728659) (lf 1728659)) (node (lf 16174686353) (lf 8486484164185122619456) (lf 16174686353) (lf 16174686353)) (node (lf 7449747535) (lf 7674584201973245181964) (lf 7449747535) (lf 7449747535)) (lf 679987)) (node (node (lf 4228128799) (lf 1116992773615435804) (lf 4228128799) (lf 4228128799)) (node (lf 32438948806682) (lf 8855464092651374805076) (lf 32438948806682) (lf 32438948806682)) (node (lf 696402) (lf 7453250302382673575962) (lf 696402) (lf 696402)) (lf 3162395))) (node (node (node (lf 1597603) (lf 94564442800139) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 7822320306140008218676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530505150469) (lf 1103490771363348516) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789605) (lf 909828291207708714) (lf 15369789605) (lf 15369789605))) (node (node (lf 385041) (lf 136352864755784) (lf 385041) (lf 385041)) (node (lf 1062946280693907620) (lf 1117021362663014454) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 58829979639883) (lf 6493992579054663139336) (lf 58829979639883) (lf 58829979639883)) (lf 15906676941)) (node (node (lf 954862087519223940) (lf 954862082686615576) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12282388627) (lf 1117004871196311624) (lf 12282388627) (lf 12282388627)) (node (lf 16040845519) (lf 8191264172823892541452) (lf 16040845519) (lf 16040845519)) (lf 2039993)) (node (node (lf 14966579351) (lf 8412697168098940895260) (lf 14966579351) (lf 14966579351)) (node (lf 96111964126363120197550110) (lf 1053967664244621408) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122059885166742) (lf 828753601639006240) (lf 122059885166742) (lf 122059885166742)) (lf 3309863))) (node (node (node (lf 1351813) (lf 1080962874132037643) (lf 1351813) (lf 1351813)) (node (lf 12416491657) (lf 1117009267900710964) (lf 12416491657) (lf 12416491657)) (node (lf 125908377182341) (lf 1103492970789290026) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 1071957878195994672) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433759) (lf 1026937272601968724) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 8043735281518988918842) (lf 16040468655) (lf 16040468655)) (node (lf 8634058124478226456714) (lf 855785093397463048) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132507192090831)) (node (node (lf 50031738740763) (lf 954873077803057176) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 1080973869248675912) (lf 34638307581975) (lf 34638307581975)) (node (lf 101553310987325458780586000) (lf 7231871356900223533078) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105537)) (node (node (lf 87046201075363972919787536) (lf 1116994973712465964) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819325087) (lf 1103472077786349576) (lf 12819325087) (lf 12819325087)) (node (lf 122610245001371) (lf 7453376406470775062560) (lf 122610245001371) (lf 122610245001371)) (lf 3309887))) (node (node (node (lf 9740205138888510980100) (lf 136351925198906) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267570048622602) (lf 1117019163505508404) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893165251) (lf 1103490773510832196) (lf 13893165251) (lf 13893165251)) (node (lf 16712081609) (lf 936857586492899398) (lf 16712081609) (lf 16712081609))) (node (node (lf 10805715085) (lf 128649974775819) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 1117024661466382394) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 112713566560397) (lf 8191264170624869285896) (lf 112713566560397) (lf 112713566560397)) (lf 62129789599792)) (node (node (lf 8043618172539944263818) (lf 16643784728) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416639157) (lf 1117012568046256204) (lf 12416639157) (lf 12416639157)) (node (lf 1080978823225868432) (lf 7674728322658879438870) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3195149)) (node (node (lf 11476983971) (lf 8043735273822407524396) (lf 11476983971) (lf 11476983971)) (node (lf 141300197695665) (lf 1103478675124649996) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967070927) (lf 936849888569327652) (lf 14967070927) (lf 14967070927)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 9060483096) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 837768493180338228) (lf 12148056197) (lf 12148056197)) (node (lf 14161633475) (lf 1103478676466827296) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 999900283486847014) (lf 15504007363) (lf 15504007363))) (node (node (lf 112709673787525) (lf 1026930672914726919) (lf 112709673787525) (lf 112709673787525)) (node (lf 26391299309604) (lf 8486484158687564480566) (lf 26391299309604) (lf 26391299309604)) (node (lf 114912455598217) (lf 7674521149379438624776) (lf 114912455598217) (lf 114912455598217)) (lf 1071986469458690250)) (node (node (lf 14161240211) (lf 900805692213133336) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 136352327532608) (lf 3691421747) (lf 3691421747)) (node (lf 6375989319) (lf 7453250294686092181516) (lf 6375989319) (lf 6375989319)) (lf 2007219)) (node (node (lf 6375596059) (lf 1116994972638724124) (lf 6375596059) (lf 6375596059)) (node (lf 102816351084699) (lf 1117024663211212884) (lf 102816351084699) (lf 102816351084699)) (node (lf 1745107) (lf 936849887898239002) (lf 1745107) (lf 1745107)) (lf 3293467))) (node (node (node (lf 2483101701) (lf 136350985674796) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 8486403092794760036404) (lf 15503646887) (lf 15503646887)) (node (lf 112713432342723) (lf 1103512761596231716) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369543845) (lf 7453367404769078444074) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723245044590002182) (lf 112159514951756) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8633941019886220738618) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385788735498) (lf 7231871349203642138632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1957999)) (node (node (lf 30238650343447) (lf 1035926877187244056) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 8486457146985404858440) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 6125039690877872898070) (lf 53331750412365) (lf 53331750412365)) (lf 17181868268)) (node (node (lf 35736342749213) (lf 8855464061865049227292) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691405495) (lf 1080992560946430048) (lf 106115691405495) (lf 106115691405495)) (node (lf 16711852233) (lf 7453250305681208459296) (lf 16711852233) (lf 16711852233)) (lf 3244331))) (node (node (node (lf 73735) (lf 136351522578484) (lf 73735) (lf 73735)) (node (lf 1515697) (lf 8634058110177997701172) (lf 1515697) (lf 1515697)) (node (lf 8412670170696942895236) (lf 1103492971191943216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175128805) (lf 7453376415266868084784) (lf 16175128805) (lf 16175128805))) (node (node (lf 1187857) (lf 136353669611527) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 1117009268303364154) (lf 12819226791) (lf 12819226791)) (node (lf 44535388921925) (lf 936849886690279432) (lf 44535388921925) (lf 44535388921925)) (lf 16175194287)) (node (node (lf 85232590957989897477251082) (lf 136352864206872) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 101717107957927) (lf 1117018065336041544) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912858317001) (lf 828755799991205910) (lf 114912858317001) (lf 114912858317001)) (lf 3187075)) (node (node (lf 88521290514576) (lf 8412580083304722071596) (lf 88521290514576) (lf 88521290514576)) (node (lf 1581121) (lf 134702523547656) (lf 1581121) (lf 1581121)) (node (lf 122060489179290) (lf 8781559994178788212768) (lf 122060489179290) (lf 122060489179290)) (lf 3162439))) (node (node (node (lf 106507) (lf 918839882200645643) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 7084387493895012302902) (lf 102815948431523) (lf 102815948431523)) (node (lf 1646665) (lf 1103496271203270726) (lf 1646665) (lf 1646665)) (node (lf 1117024664420122824) (lf 1071967774337515594) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 11879456905) (lf 1053967664244621323) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 900825485033406528) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323533) (lf 6051207673089068548108) (lf 130306155323533) (lf 130306155323533)) (lf 17248952559)) (node (node (lf 2147721242) (lf 136355146186776) (lf 2147721242) (lf 2147721242)) (node (lf 16711622839) (lf 1117019165116121164) (lf 16711622839) (lf 16711622839)) (node (lf 6107586579) (lf 7674755344256643710998) (lf 6107586579) (lf 6107586579)) (lf 3326221)) (node (node (lf 15235113123) (lf 981879283209945132) (lf 15235113123) (lf 15235113123)) (node (lf 1153027620231119024) (lf 1103492968776024076) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510329936) (lf 7674728330355460833316) (lf 6510329936) (lf 6510329936)) (lf 3162463))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 55528357404677) (lf 1053936877919010860) (lf 55528357404677) (lf 55528357404677)) (node (lf 4765294659) (lf 1103473178237517846) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 8781559996377811468324) (lf 1859683) (lf 1859683))) (node (node (lf 1269899) (lf 136352327852096) (lf 1269899) (lf 1269899)) (node (lf 129205167022243) (lf 7822320307239519846454) (lf 129205167022243) (lf 129205167022243)) (node (lf 43985364631620) (lf 6272523563778688778248) (lf 43985364631620) (lf 43985364631620)) (node (lf 60480320782378) (lf 7453376422963449479230) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 7674638256168252833928) (lf 1053968763756265483) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 1117002671636152384) (lf 11879686289) (lf 11879686289)) (node (lf 1062963875027697804) (lf 6272586616372495335436) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 132507057660081)) (node (node (lf 88521223397517) (lf 8043591149838238384156) (lf 88521223397517) (lf 88521223397517)) (node (lf 1116998273120780468) (lf 8486484175180238897236) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1794259) (lf 7453205266386399789082) (lf 1794259) (lf 1794259)) (lf 3293455))) (node (node (node (lf 1335431) (lf 16644136984) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 7822284277342989189172) (lf 125906229436549) (lf 125906229436549)) (node (lf 55530505150531) (lf 1103512761327796256) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876069) (lf 7674728331454972461094) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 1080973869248479239) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577771) (lf 1053942375477149750) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027399305) (lf 6493974564656153624584) (lf 14027399305) (lf 14027399305)) (lf 16175177963)) (node (node (lf 14295474309) (lf 1026915279751708696) (lf 14295474309) (lf 14295474309)) (node (lf 3691405331) (lf 1117021363334103104) (lf 3691405331) (lf 3691405331)) (node (lf 14966989007) (lf 936849886958714892) (lf 14966989007) (lf 14966989007)) (lf 2040053)) (node (node (lf 10805829783) (lf 900805693824106524) (lf 10805829783) (lf 10805829783)) (node (lf 855786745484361882) (lf 8855464095949909688410) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728663) (lf 7453376403172240179226) (lf 1728663) (lf 1728663)) (lf 3277089))) (node (node (node (lf 9463472261) (lf 98962489376779) (lf 9463472261) (lf 9463472261)) (node (lf 1368229) (lf 8855355988668131672116) (lf 1368229) (lf 1368229)) (node (lf 117111747322053) (lf 1103490771497566246) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 7674755355251759988778) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 1080976069815566412) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 900822186498523194) (lf 3154468903) (lf 3154468903)) (node (lf 129206375243971) (lf 7453250292487068925960) (lf 129206375243971) (lf 129206375243971)) (lf 62129856897071)) (node (node (lf 12282224791) (lf 102261024309272) (lf 12282224791) (lf 12282224791)) (node (lf 12416622771) (lf 8412697192288196706376) (lf 12416622771) (lf 12416622771)) (node (lf 53331750395977) (lf 8191075027137100775446) (lf 53331750395977) (lf 53331750395977)) (lf 17181819102)) (node (node (lf 53330676293661) (lf 7379508371979579588652) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691372703) (lf 1117024664284954724) (lf 106115691372703) (lf 106115691372703)) (node (lf 50033349713947) (lf 909828290536620064) (lf 50033349713947) (lf 50033349713947)) (lf 3244337))) (node (node (node (lf 1237127) (lf 136351656763446) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 1080962874132398132) (lf 32438747504683) (lf 32438747504683)) (node (lf 12027628456416746422278) (lf 134703463465030) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040039) (lf 909831590682116158) (lf 2040039) (lf 2040039))) (node (node (lf 2214731785) (lf 1035947767908483083) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 1053944574500405306) (lf 35737416622125) (lf 35737416622125)) (node (lf 43985633099788) (lf 7674701293364533772296) (lf 43985633099788) (lf 43985633099788)) (lf 16040911055)) (node (node (lf 120407060603027) (lf 136353132675096) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 1117024662405906504) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178579089) (lf 891813891356016662) (lf 132505178579089) (lf 132505178579089)) (lf 3178761)) (node (node (lf 1335331) (lf 8043681230626878980140) (lf 1335331) (lf 1335331)) (node (lf 4362469408) (lf 1103496267042521096) (lf 4362469408) (lf 4362469408)) (node (lf 12913153249393756454942) (lf 7453250307880231714852) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342663)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 1117021361991925804) (lf 12148056227) (lf 12148056227)) (node (lf 13356277955) (lf 1103492969447112726) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 828759099599880230) (lf 7181492323) (lf 7181492323))) (node (node (lf 42334217707533) (lf 954873077803057159) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633913990596238000266) (lf 8486403093894271664182) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 110514274869385) (lf 7674476113383164837896) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407546245291) (lf 7674737355146901635140) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1237139) (lf 136354878021734) (lf 1237139) (lf 1237139)) (node (lf 132503030833297) (lf 8855392024062220468288) (lf 132503030833297) (lf 132503030833297)) (node (lf 5436465227) (lf 7674566187574735667212) (lf 5436465227) (lf 5436465227)) (lf 9445818464107209818288)) (node (node (lf 1302559) (lf 8633886960198017777692) (lf 1302559) (lf 1302559)) (node (lf 34088820293674) (lf 1035944469373648980) (lf 34088820293674) (lf 34088820293674)) (node (lf 14698569875) (lf 7453223280784909303834) (lf 14698569875) (lf 14698569875)) (lf 3227927))) (node (node (node (lf 1597579) (lf 136349911056395) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 8633941016587685855284) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042054213) (lf 134702523777060) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778552356) (lf 8191264187117543702566) (lf 6778552356) (lf 6778552356))) (node (node (lf 7526974222789667537028) (lf 136352864206855) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 1117018064128081974) (lf 130304007577741) (lf 130304007577741)) (node (lf 50033081294923) (lf 7453205256490795139080) (lf 50033081294923) (lf 50033081294923)) (lf 16175177957)) (node (node (lf 116558702723204) (lf 864790088797028376) (lf 116558702723204) (lf 116558702723204)) (node (lf 12148170899) (lf 8412634141893413404744) (lf 12148170899) (lf 12148170899)) (node (lf 16040714443) (lf 7453376395475658784780) (lf 16040714443) (lf 16040714443)) (lf 7986798647)) (node (node (lf 12819095707) (lf 1117002669220233244) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244511) (lf 1117021365078933594) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967005383) (lf 828752502127362080) (lf 14967005383) (lf 14967005383)) (lf 3211559))) (node (node (node (lf 1155205) (lf 1053941277911760948) (lf 1155205) (lf 1155205)) (node (lf 12416589989) (lf 8412670159695316156468) (lf 12416589989) (lf 12416589989)) (node (lf 125908377247941) (lf 1103512761730449446) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 891813893100847152) (lf 15504007335) (lf 15504007335))) (node (node (lf 1302663) (lf 116557293027412) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 8855337977568157040698) (lf 7449600047) (lf 7449600047)) (node (lf 129207314768067) (lf 7305703361494888349704) (lf 129207314768067) (lf 129207314768067)) (lf 13503521126143398363182)) (node (node (lf 2147688456) (lf 900825483422728216) (lf 2147688456) (lf 2147688456)) (node (lf 1499191) (lf 1117012567777820744) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 828752501456273430) (lf 62128917192777) (lf 62128917192777)) (lf 15973728446)) (node (node (lf 87045020344130017658339344) (lf 8043600165833586163756) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015911309471) (lf 1103458883646619656) (lf 105015911309471) (lf 105015911309471)) (node (lf 50033282596890) (lf 7305793446681575456800) (lf 50033282596890) (lf 50033282596890)) (lf 3211583))) (node (node (node (lf 40133852274697) (lf 1026922976333217803) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827831861283) (lf 8855464075059188760628) (lf 58827831861283) (lf 58827831861283)) (node (lf 13490512067) (lf 134706147819630) (lf 13490512067) (lf 13490512067)) (node (lf 1974501) (lf 936856486981271620) (lf 1974501) (lf 1974501))) (node (node (lf 5436088337) (lf 125353386082400) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446929) (lf 1117018064396517434) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323595) (lf 8781532959386884407304) (lf 130306155323595) (lf 130306155323595)) (lf 62129856716849)) (node (node (lf 120409073868947) (lf 1026940568519524376) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552431766) (lf 1117009269511323724) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8855378520966094717072) (lf 7453340372176197894166) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3293449)) (node (node (lf 11476967587) (lf 8855337969871575646252) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 1103469879031496716) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070927) (lf 7674638258362913259556) (lf 14967070927) (lf 14967070927)) (lf 3342667)))) (node (node (node (node (lf 548899) (lf 102263909990424) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 1116992775226048564) (lf 12148121765) (lf 12148121765)) (node (lf 13624729795) (lf 1103472079396962336) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 891813892429758502) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000833945388945089052676) (lf 981894679258415176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 1117009268034928694) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646791) (lf 7231799291609604079624) (lf 1646791) (lf 1646791)) (node (lf 131407411962027) (lf 8781560015069509140550) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403111059) (lf 136355548889099) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607889) (lf 1117012567240949824) (lf 132504104607889) (lf 132504104607889)) (node (lf 5302214727) (lf 828753600296828940) (lf 5302214727) (lf 5302214727)) (lf 64877763379250)) (node (node (lf 6375612447) (lf 837755299040804892) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276715) (lf 1117018066141347924) (lf 105015911276715) (lf 105015911276715)) (node (lf 5704925252) (lf 7453277323980437848090) (lf 5704925252) (lf 5704925252)) (lf 3195163))) (node (node (node (lf 7158066364012550996100) (lf 1026915279751708683) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 8043681235024925491252) (lf 12282290339) (lf 12282290339)) (node (lf 55531042021381) (lf 1103492970386636836) (lf 55531042021381) (lf 55531042021381)) (node (lf 125909316706469) (lf 936849888971980842) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385055) (lf 954875280248963148) (lf 385055) (lf 385055)) (node (lf 1062946280693907596) (lf 1117024661197946934) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 99739700883462732043010058) (lf 828752500516749320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906676909)) (node (node (lf 116560313417860) (lf 981883680853491736) (lf 116560313417860) (lf 116560313417860)) (node (lf 12550824099) (lf 8043735289215570313288) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297862) (lf 8781559983183671934988) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2105589)) (node (node (lf 14966841503) (lf 1117012564825030684) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893935505438) (lf 1080989262411497568) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1745097) (lf 7305658338692754096160) (lf 1745097) (lf 1745097)) (lf 3326247))) (node (node (node (lf 1613957) (lf 136351521865735) (lf 1613957) (lf 1613957)) (node (lf 1515685) (lf 981883681256456244) (lf 1515685) (lf 1515685)) (node (lf 8412670172896167502018) (lf 134702523875376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526599) (lf 7453340386469849055280) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695903) (lf 1035944469373550603) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 8412670162993851039802) (lf 11745452199) (lf 11745452199)) (node (lf 8634058123378647646346) (lf 882806691161735176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132507192090799)) (node (node (lf 50031738707987) (lf 109957605818392) (lf 50031738707987) (lf 50031738707987)) (node (lf 65425170161687) (lf 136352864403528) (lf 65425170161687) (lf 65425170161687)) (node (lf 101553901283135817486237712) (lf 7453232285785140805654) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17249018097)) (node (node (lf 106113677910173) (lf 7379562415175108132908) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819292335) (lf 1103473177297993736) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 7674737335355692335136) (lf 120410684874907) (lf 120410684874907)) (lf 3350935))) (node (node (node (lf 9740205143287027277830) (lf 136351924568075) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 8855491096656953032756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127007486173379) (lf 1103496271069052996) (lf 127007486173379) (lf 127007486173379)) (node (lf 2040049) (lf 1071965575314260038) (lf 2040049) (lf 2040049))) (node (node (lf 11879456909) (lf 16644104288) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333661712) (lf 7527172407557188288576) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 130305886871693) (lf 8781559980984648679432) (lf 130305886871693) (lf 130305886871693)) (lf 7583957040)) (node (node (lf 8043618172539877081226) (lf 1080989262411497496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136901614297269) (lf 1026932871938179148) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728595) (lf 8781532967083465801750) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 12013854883) (lf 954857685445673004) (lf 12013854883) (lf 12013854883)) (node (lf 141300197695649) (lf 134702523580428) (lf 141300197695649) (lf 141300197695649)) (node (lf 1827023) (lf 7453340379872779288612) (lf 1827023) (lf 1827023)) (lf 3260753)))) (node (node (node (node (lf 1204357) (lf 126452897726488) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 8412553066105004310580) (lf 15369412773) (lf 15369412773)) (node (lf 15235375299) (lf 134702523744288) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 1071957877524906022) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293082253) (lf 1026930675263766600) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299309580) (lf 8634058111277509328950) (lf 26391299309580) (lf 26391299309580)) (node (lf 1646789) (lf 5903651732698609958920) (lf 1646789) (lf 1646789)) (lf 1071986469458690218)) (node (node (lf 12147990675) (lf 136349911056408) (lf 12147990675) (lf 12147990675)) (node (lf 3959857203) (lf 8486529200181396406336) (lf 3959857203) (lf 3959857203)) (node (lf 7449731143) (lf 828759097855049740) (lf 7449731143) (lf 7449731143)) (lf 1859795)) (node (node (lf 4228112407) (lf 7379562406379015110684) (lf 4228112407) (lf 4228112407)) (node (lf 104466155454634) (lf 1026940568519573594) (lf 104466155454634) (lf 104466155454634)) (node (lf 14295916741) (lf 7453340374375221149722) (lf 14295916741) (lf 14295916741)) (lf 3326235))) (node (node (node (lf 4630585349) (lf 136350984929291) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 8633977045384704884788) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907571876035) (lf 1103478676869480486) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 7674728333653995716650) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187979) (lf 1026932874287022156) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 1116998273186922554) (lf 3288719403) (lf 3288719403)) (node (lf 113813212455107) (lf 7305658325498614562824) (lf 113813212455107) (lf 113813212455107)) (lf 62129856929895)) (node (node (lf 84022336846697872777953286) (lf 1053941275965161496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557179428) (lf 8634031099575349706824) (lf 3557179428) (lf 3557179428)) (node (lf 62127843434573) (lf 6493974572352735019030) (lf 62127843434573) (lf 62127843434573)) (lf 17248936159)) (node (node (lf 53328528793625) (lf 1117018062383251484) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691405487) (lf 136355146186848) (lf 106115691405487) (lf 106115691405487)) (node (lf 16644735176) (lf 7453277327278972731424) (lf 16644735176) (lf 16644735176)) (lf 3260715))) (node (node (node (lf 188423) (lf 900819990092513334) (lf 188423) (lf 188423)) (node (lf 1450121) (lf 8855419039062914973748) (lf 1450121) (lf 1450121)) (node (lf 8412670172895966150788) (lf 1103496269726875696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023753) (lf 7674737344151785357360) (lf 15504023753) (lf 15504023753))) (node (node (lf 1140957193) (lf 136353670029396) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 8634058113476532584506) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921869) (lf 1071957875511640072) (lf 44535388921869) (lf 44535388921869)) (lf 16040943847)) (node (node (lf 85232590957989897410068490) (lf 954875276826345496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107957911) (lf 8634112164368642523208) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595533) (lf 7453250300183650320406) (lf 132505178595533) (lf 132505178595533)) (lf 3195139)) (node (node (lf 105563922088092) (lf 8633941012189639344172) (lf 105563922088092) (lf 105563922088092)) (node (lf 35738356162593) (lf 1103486371437723656) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410617757850) (lf 8191291205416773091360) (lf 120410617757850) (lf 120410617757850)) (lf 3211591))) (node (node (node (lf 221195) (lf 1026926277217255488) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 1116994974383554614) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535120453701) (lf 1103496271471706186) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 999913478834339920) (lf 1925227) (lf 1925227))) (node (node (lf 14026940553) (lf 1080989263955099748) (lf 14026940553) (lf 14026940553)) (node (lf 12953460911) (lf 8412616123096857378880) (lf 12953460911) (lf 12953460911)) (node (lf 130305886822541) (lf 6272568601973985820684) (lf 130305886822541) (lf 130305886822541)) (lf 16175194321)) (node (node (lf 17594132414476) (lf 136355548889112) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953526453) (lf 1117021364139409484) (lf 12953526453) (lf 12953526453)) (node (lf 1745107) (lf 8191264178321450680342) (lf 1745107) (lf 1745107)) (lf 3162383)) (node (node (lf 8338730055520019054755) (lf 8412697176895033917484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027620231119008) (lf 1103496267310956556) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332622835744) (lf 7453376408669798318116) (lf 53332622835744) (lf 53332622835744)) (lf 3244383))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 136350985355308) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033730115) (lf 1103478675795738646) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 828755801064947750) (lf 6913040483) (lf 6913040483))) (node (node (lf 1400971) (lf 136352327270411) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 8043681236124437119030) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455614661) (lf 6493884492663606050824) (lf 114912455614661) (lf 114912455614661)) (node (lf 58830449360938) (lf 7674737351848366751806) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1204243) (lf 1080990361923141643) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 1117004870659440704) (lf 16174686381) (lf 16174686381)) (node (lf 1062962225558880396) (lf 828747003226963980) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17248952529)) (node (node (lf 10537361549) (lf 810733701276532764) (lf 10537361549) (lf 10537361549)) (node (lf 1531963) (lf 8855419056655101018196) (lf 1531963) (lf 1531963)) (node (lf 1728707) (lf 7674566195271317061658) (lf 1728707) (lf 1728707)) (lf 3326223))) (node (node (node (lf 1597575) (lf 1026906486007955484) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 8043645206227906461748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042021443) (lf 1103473179177041956) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778798148) (lf 7453376409769309945894) (lf 6778798148) (lf 6778798148))) (node (node (lf 112711552835717) (lf 1080973870792310856) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 136351656443958) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 828750301493461000) (lf 14027399305) (lf 14027399305)) (lf 15906726117)) (node (node (lf 14295670941) (lf 1053936877918584856) (lf 14295670941) (lf 14295670941)) (node (lf 12282405043) (lf 1117024661869035584) (lf 12282405043) (lf 12282405043)) (node (lf 16040730831) (lf 7453340366678639755276) (lf 16040730831) (lf 16040730831)) (lf 2007269)) (node (node (lf 12819112095) (lf 8412616103305648078876) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 1117018066544001114) (lf 1564735) (lf 1564735)) (node (lf 1827015) (lf 7674755346455666966554) (lf 1827015) (lf 1827015)) (lf 3195173))) (node (node (node (lf 1122437) (lf 1026919677798285323) (lf 1122437) (lf 1122437)) (node (lf 1450151) (lf 1117004869854134324) (lf 1450151) (lf 1450151)) (node (lf 125907840344261) (lf 1103492970520854566) (lf 125907840344261) (lf 125907840344261)) (node (lf 65427854647335) (lf 8191264189316566958122) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302667) (lf 1080976068271767563) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 8412616119798322495546) (lf 4228243499) (lf 4228243499)) (node (lf 129207314784459) (lf 7674611221371986198536) (lf 129207314784459) (lf 129207314784459)) (lf 61030076833839)) (node (node (lf 819742003734659206) (lf 1053944574500093976) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148170917) (lf 8486484168583169130568) (lf 12148170917) (lf 12148170917)) (node (lf 62127843418185) (lf 8781370837496880168982) (lf 62127843418185) (lf 62127843418185)) (lf 17181819070)) (node (node (lf 35736342700049) (lf 8412526040109193527340) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953575607) (lf 1117021365884239974) (lf 12953575607) (lf 12953575607)) (node (lf 51683154083914) (lf 936849888300892192) (lf 51683154083914) (lf 51683154083914)) (lf 3260721))) (node (node (node (lf 1368199) (lf 136351656099851) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 136351522226228) (lf 32438613270563) (lf 32438613270563)) (node (lf 98531217785703672605851654) (lf 134703731900490) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892553) (lf 936853188446388286) (lf 1892553) (lf 1892553))) (node (node (lf 3288473609) (lf 136354072682586) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 136351924879418) (lf 62126769446959) (lf 62126769446959)) (node (lf 42336164282380) (lf 7453367386077380771848) (lf 42336164282380) (lf 42336164282380)) (lf 16040911023)) (node (node (lf 120409073885339) (lf 981901273039798296) (lf 120409073885339) (lf 120409073885339)) (node (lf 855785096552530086) (lf 8043735291414593568844) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 132505178546321) (lf 909828289865531414) (lf 132505178546321) (lf 132505178546321)) (lf 3211529)) (node (node (lf 2617548835) (lf 900814489917128748) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 1103503963624030216) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 7674611236765148987428) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162443)))) (node (node (node (node (lf 548875) (lf 109960223064075) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 1117024660526858284) (lf 15369281699) (lf 15369281699)) (node (lf 13624713411) (lf 1103496267982045206) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 7453277330577507614758) (lf 7181459523) (lf 7181459523))) (node (node (lf 42334217674757) (lf 954873081225707592) (lf 42334217674757) (lf 42334217674757)) (node (lf 8633913991695749628042) (lf 8855337975369133785142) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027399367) (lf 5682272789415183171592) (lf 14027399367) (lf 14027399367)) (node (lf 130307900334251) (lf 7674755369545411149892) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1269907) (lf 1080992560946429963) (lf 1269907) (lf 1269907)) (node (lf 12953460881) (lf 1117009268706017344) (lf 12953460881) (lf 12953460881)) (node (lf 5436465223) (lf 828752500785184780) (lf 5436465223) (lf 5436465223)) (lf 811091)) (node (node (lf 2214846491) (lf 8855247889082935050268) (lf 2214846491) (lf 2214846491)) (node (lf 34088820293658) (lf 136353669709908) (lf 34088820293658) (lf 34088820293658)) (node (lf 1744981) (lf 828753601236353050) (lf 1744981) (lf 1744981)) (lf 3277079))) (node (node (node (lf 1335443) (lf 136349911965724) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 1116998272784269364) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042086981) (lf 1103486373316771876) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676963) (lf 828759099868315690) (lf 15906676963) (lf 15906676963))) (node (node (lf 7527046280383705464964) (lf 136352864723016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 1117019163639726134) (lf 130303739076749) (lf 130303739076749)) (node (lf 50032947060803) (lf 7674566185375712411656) (lf 50032947060803) (lf 50032947060803)) (lf 16175177933)) (node (node (lf 116560313417874) (lf 900818886352863256) (lf 116560313417874) (lf 116560313417874)) (node (lf 12550856883) (lf 8633995070778330677320) (lf 12550856883) (lf 12550856883)) (node (lf 14966972615) (lf 7674737324360576057356) (lf 14966972615) (lf 14966972615)) (lf 2105593)) (node (node (lf 14966579355) (lf 1117004868243521564) (lf 14966579355) (lf 14966579355)) (node (lf 35738356211759) (lf 1117024663613866074) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967005335) (lf 7231862355198526914592) (lf 14967005335) (lf 14967005335)) (lf 3227943))) (node (node (node (lf 11074117765) (lf 1053941275965161483) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 8634031088580233429044) (lf 11879620745) (lf 11879620745)) (node (lf 117111747289221) (lf 1103478677137915946) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 909828291610361904) (lf 16040911047) (lf 16040911047))) (node (node (lf 1433735) (lf 116557561462868) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 1117002671233499194) (lf 11879702699) (lf 11879702699)) (node (lf 8043708269824413548682) (lf 7453277314084833198088) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13503516619794991923246)) (node (node (lf 1269787) (lf 136352327270424) (lf 1269787) (lf 1269787)) (node (lf 34638307680279) (lf 1026930672914923592) (lf 34638307680279) (lf 34638307680279)) (node (lf 53331750363153) (lf 7453223278585886048278) (lf 53331750363153) (lf 53331750363153)) (lf 2105593)) (node (node (lf 87046200935750735069642768) (lf 1116992774689177644) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819325111) (lf 1103466580228128776) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066955) (lf 7453367399271520305184) (lf 122610245066955) (lf 122610245066955)) (lf 3244351))) (node (node (node (lf 9739988966106397196292) (lf 1035930175722176523) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 1117018063993864244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893181639) (lf 1103492972131467326) (lf 13893181639) (lf 13893181639)) (node (lf 2040037) (lf 1071964475802632260) (lf 2040037) (lf 2040037))) (node (node (lf 5436219409) (lf 125351037239307) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 1117019163908161594) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082829) (lf 7453376393276635529224) (lf 114912724082829) (lf 114912724082829)) (lf 7584202832)) (node (node (lf 6862900449933387776138) (lf 136354072313880) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855784546461073558) (lf 981896875395989580) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1080978823360118928) (lf 7305793441184017317910) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326217)) (node (node (lf 12013838499) (lf 1117002670293975084) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744801) (lf 1103472078054785036) (lf 141300197744801) (lf 141300197744801)) (node (lf 1827035) (lf 855785095276511268) (lf 1827035) (lf 1827035)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960223064088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 7379535397975390371892) (lf 11611185285) (lf 11611185285)) (node (lf 14161600707) (lf 1103473178908606496) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 909828290939273254) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000834017446539126980612) (lf 109960223260744) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 981884780768084022) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512009) (lf 7305586267904576503816) (lf 13490512009) (lf 13490512009)) (node (lf 131407411765419) (lf 8191291228506517274698) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013723795) (lf 136355549110384) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497320592) (lf 1026926274868412480) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6375989323) (lf 7453232280287582666764) (lf 6375989323) (lf 6375989323)) (lf 2007267)) (node (node (lf 2080595991) (lf 8412553052910864777244) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276699) (lf 1117019165652992084) (lf 105015911276699) (lf 105015911276699)) (node (lf 696388) (lf 7674638252865355120666) (lf 696388) (lf 696388)) (lf 3244315))) (node (node (node (lf 1089541) (lf 1053936877918584843) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 900818887963639860) (lf 15503515811) (lf 15503515811)) (node (lf 97926090784102505085681668) (lf 1103496268921569316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 7453340383171314171946) (lf 15906676933) (lf 15906676933))) (node (node (lf 647199) (lf 954875280517398604) (lf 647199) (lf 647199)) (node (lf 1062944631225090188) (lf 7379562422871689527354) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99740291179273090748661770) (lf 7453223270889304653832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906480301)) (node (node (lf 1237015) (lf 98962489376792) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 954873078608461896) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 7453178242589612261398) (lf 1712209) (lf 1712209)) (lf 2105581)) (node (node (lf 8191210140627843104918) (lf 136349911613468) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11732417495893667069982) (lf 136354743484512) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 2040021) (lf 7453232291282698944544) (lf 2040021) (lf 2040021)) (lf 3162411))) (node (node (node (lf 13221798021) (lf 136351522545716) (lf 13221798021) (lf 13221798021)) (node (lf 1351817) (lf 8412697181293080428596) (lf 1351817) (lf 1351817)) (node (lf 7822338331541218279556) (lf 1103489672657010736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 7305793455477668479024) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695919) (lf 1035944471856726100) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 8634031091878768312378) (lf 12819226795) (lf 12819226795)) (node (lf 8634058124478159274122) (lf 891813890416492552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194343)) (node (node (lf 85231410240267290920763402) (lf 1026930672914726936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 531458844581576726) (lf 8634103157169387765832) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 101553901350691461298487312) (lf 7674593214670058078230) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17249018049)) (node (node (lf 106113677893777) (lf 7822284272944942678060) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819292319) (lf 1103475376321282056) (lf 12819292319) (lf 12819292319)) (node (lf 122060489244874) (lf 7674755349754201849888) (lf 122060489244874) (lf 122060489244874)) (lf 3195205))) (node (node (node (lf 900799099506311300) (lf 136351925231674) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082665643) (lf 1117021362528796724) (lf 102816082665643) (lf 102816082665643)) (node (lf 15503777987) (lf 1103503967650562116) (lf 15503777987) (lf 15503777987)) (node (lf 1974473) (lf 936859785516154954) (lf 1974473) (lf 1974473))) (node (node (lf 14026940557) (lf 16644137056) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 7822320312737077985344) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323589) (lf 8781587002582412951560) (lf 130306155323589) (lf 130306155323589)) (lf 16175194349)) (node (node (lf 1286173) (lf 136354743484440) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 136353132838988) (lf 12953526455) (lf 12953526455)) (node (lf 6107603027) (lf 7453376400973216923670) (lf 6107603027) (lf 6107603027)) (lf 3260685)) (node (node (lf 15235080355) (lf 8855392013067104190508) (lf 15235080355) (lf 15235080355)) (node (lf 141300197630113) (lf 1103486371706159116) (lf 141300197630113) (lf 141300197630113)) (node (lf 1826975) (lf 7305793448880598712356) (lf 1826975) (lf 1826975)) (lf 3293521)))) (node (node (node (node (lf 1335429) (lf 131950455947288) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 8633913994989921583156) (lf 15369281669) (lf 15369281669)) (node (lf 8338874188302428700867) (lf 1103492970118201376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 7453340380972290916390) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479126669) (lf 1026930672914726923) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741830492172) (lf 8855419040162426601526) (lf 24741830492172) (lf 24741830492172)) (node (lf 13490495625) (lf 7231817306008113594376) (lf 13490495625) (lf 13490495625)) (lf 1071986469458493610)) (node (node (lf 14295474323) (lf 810742494416699416) (lf 14295474323) (lf 14295474323)) (node (lf 3557187603) (lf 8855464081656258527296) (lf 3557187603) (lf 3557187603)) (node (lf 7449862223) (lf 7453277316283856453644) (lf 7449862223) (lf 7449862223)) (lf 1859763)) (node (node (lf 6375596055) (lf 1116998271173656604) (lf 6375596055) (lf 6375596055)) (node (lf 104466155454618) (lf 1080983764853325914) (lf 104466155454618) (lf 104466155454618)) (node (lf 1745093) (lf 7674701303260138422298) (lf 1745093) (lf 1745093)) (lf 3178785))) (node (node (node (lf 2483134469) (lf 136350985707564) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 8855337974269622157364) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289283) (lf 134702523793446) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 8781532978078582079530) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187975) (lf 1026932871938015243) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 7527172404258653405242) (lf 3288719399) (lf 3288719399)) (node (lf 120410416455883) (lf 7453232278088559411208) (lf 120410416455883) (lf 120410416455883)) (lf 62129856929871)) (node (node (lf 10256524826167014998022) (lf 1080962874132037656) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 434226) (lf 8855392028460266979400) (lf 434226) (lf 434226)) (node (lf 53331750412361) (lf 7010483406417541988374) (lf 53331750412361) (lf 53331750412361)) (lf 17248936127)) (node (node (lf 53330676293663) (lf 1117019161894895644) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691405471) (lf 136355548889184) (lf 106115691405471) (lf 106115691405471)) (node (lf 1794139) (lf 855785095008075808) (lf 1794139) (lf 1794139)) (lf 3309867))) (node (node (node (lf 319495) (lf 954863185889493046) (lf 319495) (lf 319495)) (node (lf 1515657) (lf 1117012566435643444) (lf 1515657) (lf 1515657)) (node (lf 8412670172896167501956) (lf 1103512762401538096) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892581) (lf 8191264192615101841456) (lf 1892581) (lf 1892581))) (node (node (lf 2214731789) (lf 136353669611531) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 1117012566838296634) (lf 16040583343) (lf 16040583343)) (node (lf 42336231399437) (lf 7231979435594699227144) (lf 42336231399437) (lf 42336231399437)) (lf 131407411994831)) (node (node (lf 102815008792731) (lf 112156629106712) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091735) (lf 1117019164847685704) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178595529) (lf 7453277321781414592534) (lf 132505178595529) (lf 132505178595529)) (lf 3227907)) (node (node (lf 864779649745649808) (lf 1116998272247398444) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4362584112) (lf 1103489669972656136) (lf 4362584112) (lf 4362584112)) (node (lf 999919527894007962) (lf 828753601907441700) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227975))) (node (node (node (lf 352267) (lf 1026926274868150283) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 8043645207327418089526) (lf 129205167038635) (lf 129205167038635)) (node (lf 40136939708425) (lf 1103503968053215306) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 7305793463174249873470) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879587985) (lf 1080989262411497483) (lf 11879587985) (lf 11879587985)) (node (lf 16174686383) (lf 8486403099391829803072) (lf 16174686383) (lf 16174686383)) (node (lf 1062963875027697860) (lf 6493929530858903093260) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 141303419363505)) (node (node (lf 1946370060) (lf 7379472334386467536924) (lf 1946370060) (lf 1946370060)) (node (lf 136902151184565) (lf 1117024662674341964) (lf 136902151184565) (lf 136902151184565)) (node (lf 14698586323) (lf 8781559988681230073878) (lf 14698586323) (lf 14698586323)) (lf 3211535)) (node (node (lf 1351717) (lf 8855419034664868462636) (lf 1351717) (lf 1351717)) (node (lf 1153027620231053472) (lf 1103512759985618956) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6510329888) (lf 7674737337554715590692) (lf 6510329888) (lf 6510329888)) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 1117018063456993324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 134702523662358) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 7231889380094826070054) (lf 7181475939) (lf 7181475939))) (node (node (lf 1663115) (lf 136352327884864) (lf 1663115) (lf 1663115)) (node (lf 8633859947400709554314) (lf 900819987475267638) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512069) (lf 7231754255613330292744) (lf 13490512069) (lf 13490512069)) (node (lf 131407546245347) (lf 7674755366246876266558) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1812127763) (lf 136354877988966) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 8043735284817523802176) (lf 106114751766673) (lf 106114751766673)) (node (lf 1062963875027648652) (lf 7453178237092054122508) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16174948529)) (node (node (lf 10805813389) (lf 8412526031313100505116) (lf 10805813389) (lf 10805813389)) (node (lf 34638576050203) (lf 1117012568583127124) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728659) (lf 8191075029336124031002) (lf 1728659) (lf 1728659)) (lf 3162391))) (node (node (node (lf 1204363) (lf 1035913683047514123) (lf 1204363) (lf 1204363)) (node (lf 56628540137507) (lf 864790090944610356) (lf 56628540137507) (lf 56628540137507)) (node (lf 46734412161093) (lf 1103475378200330276) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778798116) (lf 7674737338654227218470) (lf 6778798116) (lf 6778798116))) (node (node (lf 112711552966797) (lf 1080973869248479243) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125901) (lf 8486529194683838267446) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646729) (lf 7231844327605877866504) (lf 1646729) (lf 1646729)) (lf 15906726093)) (node (node (lf 14295670917) (lf 1080958476085461016) (lf 14295670917) (lf 14295670917)) (node (lf 12550840499) (lf 7822338331533634011208) (lf 12550840499) (lf 12550840499)) (node (lf 13893198023) (lf 7453367388276404027404) (lf 13893198023) (lf 13893198023)) (lf 2007253)) (node (node (lf 14966595743) (lf 8486403079600620503068) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244535) (lf 1117019166055645274) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826967) (lf 8191264180520473935898) (lf 1826967) (lf 1826967)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 1035926879402246196) (lf 11074084997) (lf 11074084997)) (node (lf 1515687) (lf 8043735278220454035508) (lf 1515687) (lf 1515687)) (node (lf 112713432342661) (lf 1103496269055787046) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911075) (lf 8781559999676346351658) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433739) (lf 136353133158476) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 8486403096093294919738) (lf 4228243495) (lf 4228243495)) (node (lf 120410416439491) (lf 828759097586614280) (lf 120410416439491) (lf 120410416439491)) (lf 110620845065368920025317422)) (node (node (lf 18143619768329) (lf 1080966172666970136) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622757) (lf 8634058121173113978952) (lf 12416622757) (lf 12416622757)) (node (lf 62128917192781) (lf 6272631657866327261206) (lf 62128917192781) (lf 62128917192781)) (lf 17181687998)) (node (node (lf 53330676293657) (lf 8633886968994110799916) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 1117024664419172454) (lf 12953575599) (lf 12953575599)) (node (lf 51683154083866) (lf 1071957877122252832) (lf 51683154083866) (lf 51683154083866)) (lf 3309873))) (node (node (node (lf 1630343) (lf 136351656796214) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 8486529193584326639668) (lf 58827831877675) (lf 58827831877675)) (node (lf 12027736546106405347334) (lf 134704134553680) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16712081637) (lf 891820490707484740) (lf 16712081637) (lf 16712081637))) (node (node (lf 5435957257) (lf 136354072313867) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 8486529196882861523002) (lf 35737416605713) (lf 35737416605713)) (node (lf 43985633050636) (lf 7674728314962298044424) (lf 43985633050636) (lf 43985633050636)) (lf 8855513644349823500462)) (node (node (lf 120407194820755) (lf 1026937269984591896) (lf 120407194820755) (lf 120407194820755)) (node (lf 855785096552530070) (lf 954875277631717452) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1080978823360118984) (lf 936849887629803542) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3227913)) (node (node (lf 2885984291) (lf 8412616112101741101100) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389089) (lf 1103512759717183496) (lf 106115691389089) (lf 106115691389089)) (node (lf 1576312652513787934) (lf 828759099465662500) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 16644136967) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 8043600170231632674868) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 1103503964563554326) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 855785095410728998) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 954873077803057163) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 1117002670965063734) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 5903633718300100444168) (lf 14027399367) (lf 14027399367)) (node (lf 130307900137643) (lf 7674755370644922777670) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1466515) (lf 136355146457194) (lf 1466515) (lf 1466515)) (node (lf 16174817457) (lf 8412697187890150195264) (lf 16174817457) (lf 16174817457)) (node (lf 6376005711) (lf 7453223273088327909388) (lf 6376005711) (lf 6376005711)) (lf 811059)) (node (node (lf 2214846487) (lf 1116991674103791644) (lf 2214846487) (lf 2214846487)) (node (lf 34088820228122) (lf 8634103163766457532500) (lf 34088820228122) (lf 34088820228122)) (node (lf 5704925252) (lf 7453232287984164061210) (lf 5704925252) (lf 5704925252)) (lf 3293463))) (node (node (node (lf 1597587) (lf 918828887084204043) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 7527172400960118521908) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 46734412128261) (lf 1103489671851704356) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369789637) (lf 7453277332776530870314) (lf 15369789637) (lf 15369789637))) (node (node (lf 7527046286980775231620) (lf 136352864206859) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 8855491097756464660534) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 58829979623499) (lf 6272631650169745866760) (lf 58829979623499) (lf 58829979623499)) (lf 16175177901)) (node (node (lf 116560313335940) (lf 918833285130780696) (lf 116560313335940) (lf 116560313335940)) (node (lf 12282388643) (lf 8855355999663247949896) (lf 12282388643) (lf 12282388643)) (node (lf 16040714439) (lf 7674755338759085572108) (lf 16040714439) (lf 16040714439)) (lf 17249018041)) (node (node (lf 12819095703) (lf 1117009266290098204) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211743) (lf 1035953265466703968) (lf 35738356211743) (lf 35738356211743)) (node (lf 14966907031) (lf 7453223284083444187168) (lf 14966907031) (lf 14966907031)) (lf 3260711))) (node (node (node (lf 13221601413) (lf 1080962875676033076) (lf 13221601413) (lf 13221601413)) (node (lf 1450149) (lf 8855392017465150701620) (lf 1450149) (lf 1450149)) (node (lf 125907840311429) (lf 134702523826218) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 936849889374634032) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695879) (lf 1026937272333533268) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 1117004870256787514) (lf 12819243183) (lf 12819243183)) (node (lf 8634004080183119200394) (lf 7674638242969750470664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175194347)) (node (node (lf 50031738724379) (lf 918844280247222296) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 1053952271081799752) (lf 30239992635415) (lf 30239992635415)) (node (lf 62128917192721) (lf 828753600967917590) (lf 62128917192721) (lf 62128917192721)) (lf 2105585)) (node (node (lf 87046201075363972919820304) (lf 7379535393577343860780) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819325103) (lf 1103469878763061256) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 7674728328156437577760) (lf 122610245066907) (lf 122610245066907)) (lf 3277119))) (node (node (node (lf 79791760533807327459983364) (lf 1053944576715079738) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 8634112153373526245428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503794375) (lf 1103512763341062206) (lf 15503794375) (lf 15503794375)) (node (lf 1876169) (lf 909835988728627270) (lf 1876169) (lf 1876169))) (node (node (lf 9731940489) (lf 126450683084811) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 1117021362931449914) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130305886871749) (lf 7674755336560062316552) (lf 130305886871749) (lf 130305886871749)) (lf 7584202800)) (node (node (lf 8043492070650799079562) (lf 131948912312344) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288719541) (lf 8412697194487219961932) (lf 106115288719541) (lf 106115288719541)) (node (lf 1080978823360086160) (lf 7453367393773962166294) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3178765)) (node (node (lf 15235063971) (lf 1117004869317263404) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 1103473177566429196) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070879) (lf 909828290805055524) (lf 14967070879) (lf 14967070879)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 116557292929048) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 7822257255745224917044) (lf 15369347237) (lf 15369347237)) (node (lf 15235342531) (lf 1103475377931894816) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 936849888703545382) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017453136398098442) (lf 109960491696200) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 8412697182392592056374) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 7453160220494521352200) (lf 14027399365) (lf 14027399365)) (node (lf 129207851638955) (lf 8781650089261079969866) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013756563) (lf 810733698323546136) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1053947873035288640) (lf 1466419) (lf 1466419)) (node (lf 7449731147) (lf 828755799320117260) (lf 7449731147) (lf 7449731147)) (lf 2007251)) (node (node (lf 4228112411) (lf 8633913981795782049820) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 1117021364676280404) (lf 105015911211163) (lf 105015911211163)) (node (lf 14295916741) (lf 909828290133966874) (lf 14295916741) (lf 14295916741)) (lf 3277083))) (node (node (node (lf 872488965) (lf 1080958476085461003) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 8412616116499787612212) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115943860034904068) (lf 1103503965503078436) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906676901) (lf 7305793452179133595690) (lf 15906676901) (lf 15906676901))) (node (node (lf 647215) (lf 981896878281670732) (lf 647215) (lf 647215)) (node (lf 1062946280693858444) (lf 8412580091001303466042) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 99740291233317385855918090) (lf 828753600028393480) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 8855504637150434525356)) (node (node (lf 30238247673875) (lf 1026919677798285336) (lf 30238247673875) (lf 30238247673875)) (node (lf 6863008549520194945170) (lf 8412670170690432434248) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523156041) (lf 6051252714582900473878) (lf 44535523156041) (lf 44535523156041)) (lf 2007277)) (node (node (lf 1318945) (lf 8486529180390187106332) (lf 1318945) (lf 1318945)) (node (lf 11732412989545260630046) (lf 136354877718624) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 2040009) (lf 7674593220167616217120) (lf 2040009) (lf 2040009)) (lf 3195179))) (node (node (node (lf 1105927) (lf 136351521865739) (lf 1105927) (lf 1105927)) (node (lf 12416589961) (lf 8486484157588052852788) (lf 12416589961) (lf 12416589961)) (node (lf 8412634141899923931268) (lf 1103490772168654896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071983720075411622) (lf 7674728336952530599984) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7600842271574581133446) (lf 1080980467862077524) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 8855392020763685584954) (lf 16040452267) (lf 16040452267)) (node (lf 1679437) (lf 909828288926007304) (lf 1679437) (lf 1679437)) (lf 16175194319)) (node (node (lf 85232590831888008332066826) (lf 1080973869248479256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091763) (lf 8855464086054305038408) (lf 105015777091763) (lf 105015777091763)) (node (lf 101553901350691461298454544) (lf 6494019608349008805910) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17248952513)) (node (node (lf 864779649745649808) (lf 8043645201829859950636) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7084410014100092207262) (lf 1103478674856214536) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122060489244826) (lf 8191264183819008819232) (lf 122060489244826) (lf 122060489244826)) (lf 3342661))) (node (node (node (lf 1138699) (lf 900825487650652224) (lf 1138699) (lf 1138699)) (node (lf 129204361732267) (lf 1117024661063729204) (lf 129204361732267) (lf 129204361732267)) (node (lf 8486430125394151096454) (lf 1103512763743715396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040009) (lf 999910180299456586) (lf 2040009) (lf 2040009))) (node (node (lf 10805715081) (lf 1035953265466703883) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 8043681241621995257920) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 5903633720499123699724) (lf 114912724033677) (lf 114912724033677)) (lf 132507192107185)) (node (node (lf 18143888236557) (lf 136354877718552) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184567) (lf 1117018065604477004) (lf 136902151184567) (lf 136902151184567)) (node (lf 6107586627) (lf 7674737329858134196246) (lf 6107586627) (lf 6107586627)) (lf 3293453)) (node (node (lf 12013887651) (lf 1117009267363840044) (lf 12013887651) (lf 12013887651)) (node (lf 869299194036617376) (lf 1103490769752735756) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332689952801) (lf 7453367401470543560740) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 16644104216) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 1116994974249336884) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1103496268653133856) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 7305793449980110340134) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552868493) (lf 1026930675532202056) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299260428) (lf 1117012566569861174) (lf 26391299260428) (lf 26391299260428)) (node (lf 13490495625) (lf 7453178234893030866952) (lf 13490495625) (lf 13490495625)) (lf 1062978719843958954)) (node (node (lf 14295670931) (lf 900814488306286616) (lf 14295670931) (lf 14295670931)) (node (lf 3959873587) (lf 1117018064799170624) (lf 3959873587) (lf 3959873587)) (node (lf 14027448523) (lf 882806691430170636) (lf 14027448523) (lf 14027448523)) (lf 1728691)) (node (node (lf 6375858207) (lf 7527172387765978988572) (lf 6375858207) (lf 6375858207)) (node (lf 104466155389082) (lf 136354072363098) (lf 104466155389082) (lf 104466155389082)) (node (lf 1827027) (lf 7305793443383040573466) (lf 1827027) (lf 1827027)) (lf 3211553))) (node (node (node (lf 4630618117) (lf 918833285130780683) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1117002670830846004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311491) (lf 1103486373450989606) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 7453376411968333201450) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 1035940071326973963) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 7822320309438543102010) (lf 4228259887) (lf 4228259887)) (node (lf 129206509478091) (lf 7674593206973476683784) (lf 129206509478091) (lf 129206509478091)) (lf 62129856929839)) (node (node (lf 10256632915856606773254) (lf 136351521865752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557179428) (lf 1117009269242888264) (lf 3557179428) (lf 3557179428)) (node (lf 62127843434569) (lf 7305631311597431685142) (lf 62127843434569) (lf 62127843434569)) (lf 17248805055)) (node (node (lf 35736342732825) (lf 1117021360918183964) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 1117019166726733924) (lf 12953575611) (lf 12953575611)) (node (lf 52232909905947) (lf 882806692772347936) (lf 52232909905947) (lf 52232909905947)) (lf 3178801))) (node (node (node (lf 581639) (lf 981884783653765174) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 1026919677798645812) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 43435608825923) (lf 134702926594110) (lf 43435608825923) (lf 43435608825923)) (node (lf 16712081639) (lf 882809992917844030) (lf 16712081639) (lf 16712081639))) (node (node (lf 3288473613) (lf 136353670062164) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 1026922976333529146) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 7305766411889671651336) (lf 44535388872717) (lf 44535388872717)) (lf 16040943823)) (node (node (lf 120407194837147) (lf 1026932871938015256) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 8855491107652069310536) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178579145) (lf 855785094336987158) (lf 132505178579145) (lf 132505178579145)) (lf 3252619)) (node (node (lf 105563922088080) (lf 7527172396562072010796) (lf 105563922088080) (lf 105563922088080)) (node (lf 4362584096) (lf 1103490769484300296) (lf 4362584096) (lf 4362584096)) (node (lf 1826911) (lf 7453232293481722200100) (lf 1826911) (lf 1826911)) (lf 3260743))) (node (node (node (lf 614411) (lf 1035933474257109003) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 1116998272918487094) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120453641) (lf 1103512765488545886) (lf 44535120453641) (lf 44535120453641)) (node (lf 60480320979018) (lf 7453367415764194721854) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14027071633) (lf 136354743771236) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607919) (lf 8633977051981774651456) (lf 132504104607919) (lf 132504104607919)) (node (lf 936861435992506508) (lf 828744804203675660) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507191877809)) (node (node (lf 2147721228) (lf 1116987276057215004) (lf 2147721228) (lf 2147721228)) (node (lf 16711622837) (lf 981901273442500692) (lf 16711622837) (lf 16711622837)) (node (lf 14295916739) (lf 8781587010278994346006) (lf 14295916739) (lf 14295916739)) (lf 3244303)) (node (node (lf 55528357404707) (lf 1117012565898772524) (lf 55528357404707) (lf 55528357404707)) (node (lf 1153027619828400288) (lf 1103469879702585366) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332622835744) (lf 7674755351953225105444) (lf 53332622835744) (lf 53332622835744)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p34641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a7417489cb20531aa415950278d9e1d3c3a45025a04a363c1a88d34a04b01ec0cb8fd1204738347048d531a2a0afc1c381070526056c1388fa99f521e5a7e8c19700f6017416383511aba325c6ad8d0101ca0e1c0f48037052609cc3dc87b70f7a201c40587ff0ece1df43e0877700da01c405c82ef05da024404a81bf08f21424374853f09ae35046bc80ff0ad51f463ff87d09f630b1c02e81971fa2408479347b19e4e056c7d887b0a0431eb440387cca03f38541a88d648fd71f4c3f5501d8abe13f280dc8090f21406603c80df052e00f40485017805e116a80ac1a301ad3e1e7c382729d5f021475742238092088a809c05d04594046076850f01711e063c080b8a01f05d40aa4fc180ba3f02806c1010a42035a805c1012013148c06b50079ea60252802c1e504550bf617e80d6a00709641fd500188fe3ffe37585529ffb0f6c0e54ffb8fb21d8a7fcc17503ad3fde05c87e70ef93fd61618f269fe71f6c3f3c80b0fcd3fc604282cd01ad134604384d09fdf0c2c06b4feb81fa07623eec0b90ef61dfc40488070ec61f747f5846289ab021c26a4fed890215427bbc19700f63dda7f5c00900e13dde08383511eed3fa6139800f02a93f9e01b80949fcb3df43dc4fe38fda154a3c2c78501713f863dc88070f171e2c75a4fdf81721dec404876300e13f762ce85ba9d6b01640a3813c86a717dc75a434d86a60d343894fdb87121c4a7ecc77b01713f5e3d887ff0f1e04fa7eac40b1fa7167422a4fc780b23f1a7e8c38707613cd679a87b89f9f3df43e14fcd828e3f2e0718fc980b201ca7e3c03900d93f160a380e3057a3cc2790c0591e413f0e1ed82f09ec317dc2ab4f3180b23d843ff87b10456003c0038f309ec301643b5878f1ec11f3e40187ce9e7702e479d81d09f83041c0ca807d070e0d440aa813b1f7f3d5c3ca4f3f802a02e479f875a9f7b1ffc3de4fbb81aa15ba7d9c19700f63eca7dcc1eb05653ede0858f8c9f6b126c22a47e38fa61f8a7d9c3b102aa1f447d8c7ff0f313d4e7a980b89f5f1df405c4f41870e02e47a081549d6b02e42ab8eb50ef53eb67bf81ca9f573df43b9413b820e04ea136c07d04d93ea640187ba9f4f1fdc3e987789f4b02447d1c7bd0ffe1dda7d0c08101e60aa47b94f9f891e15aa3c1c78301713e7618d833c9dbf14bc2d847b58f6a3b7c1764f7183d23dc47934f9b86ea0fe27ccc24106c93e5e12c83fc9f2b0d9c123836c9f2703c47a84f918a4a035a7c7c0ef0ec13c7605f80c51e393e3603181af06ba05127c5c3e701ee075a7c4c31b06753e1e05c8f3f0f6d3e1640487b49f07051c0364f5581723d547934f81900e1eb27bfc7a11efb201c3b34f7b828e072a7bbc05b1eed3de607f81de9eef02e43bf875f8ebe1e2c09f4f5b8f6e3d6c1774f75808a3b623b8c80b0ee13c8e79182ee9ee701340544f6380fa01740f48f631ee309bc7b7c7ab1edb202c3db4f559eaa1eb27b5c05d1ec53d4e3bd88090edd1ea606f829705dd1d86040804301511d663d487b10eb21d843b187e11ea53da63bf80b89ea73d4c0384f67900e1f727b2c7b10ffe1f827b1c1e904593d86036800502753d7e04882ed1ebb1dc47adc80b0f813d66043851f01ad3d5e403878a9eab201c3bf47c78ec21f1a7a9c00908c93d4604081871e393d3e40487869e73016c79c4f2180da02e479087629e9b200c3cb4f4b832a04ea7a4c8090f513d1e1ba83fe9e8b202c3c947d990121f627a1c15701723d063c98f3f90161df279ec79d03993cee790879c82e3020c0b84f39820e3cde05c877f1e6b1d7c3c5813c9e67042c0a2478d8f1a200c3d74f31827601b43c388090ec53ca60428f289d93021c7644f2f8ec21ec2796c6070cfd3cae77285b09e530b541444173810605ca793c1e9045505ce08981729e4b0bb4791c0b90f7e3c86404877a9e3f093c1ff4f1d809602a278dc59d025d3c6610d8ee29e2f020c0b941f58e9e1b543a241f383e607d43904f158a9617e2789c1c10bf93c4604e85069e1f053c0bc4f0d85c20f72785cecb00653c262ba85c69e0f071c1ef4f0583860f7a781c47508393c061ce839f06660a1a77fcefb0e410bfe18982ff01ad3bf637a87389df700b401786209df307e416b82869def075404e81889deb0b5414241c585d607141f14ef385a60a1a778c6b1089613f22b8c6a7098a13f22b3c567018615c2777c01b005e1152776c1ed03d60e82775c39d074202140f582d5050d3ba61df839c9dcf0d1408781288933104c24c4ee5810e149c20984d49dc71ca41bd83489dc31ea476fc8090f7d3b763a887389db7030c06981d89db3018407b80749daf1f7c76ac8030f193b4e23b8ed18c921c82767c32706913b3606480cf00653b2e0f681ef0e413b2629484d49d8f1cc42dd4ec581ee3b0e0d181d69d8314c406b4ebf81ee068c0ec4ebd80c2127403a47f990121fe20f0c10b0255076e0f080bf03b53aee291856e9d7303f418a4eb78aa21f6475ac8090fd912660438527099912162908067090a102c23b422380c203ec24c80748423088c10880329d671c5c39c4eb1895e1712757c2d705113ab60f882849d5712bc3414ea98d6a1ce2753c23906d13a9625785ca9d4704640b745818afe16040194ea185d21bca74fc31f074e0e2a74ec1f105a608fa74dc2e905313a662a2854b16e9) (ReplayFast.packedGroup 6 0x403a811c7cb076540461298d8aa00b03c479a817503b13fe671580729e67018c7994e7f81e207623b0c7611cfd3fa603181a3028939fe12e8e4c8ec301cc73f87610f313f861288de29d7f1ad4158479984ba38c23b0c2bf00fa07a475f87610f32341c6c182930f3f09bc3db880b0f821e7a3ccc1e9057e1e646908dc31faf037c14981771ea11e660f4879905260a441288d0e8f330afc03e838704e61edc40587c10f72201c3d3879f1a12037c7a880450f313d4603e838704e61ef43ff87771e6a0014048479f857e3f5a3ccc1751a12042c0948339068e36bc01e82048ec33d440f4807d00ba0afc0cb838704e61edc3de880b0ffe1df43cf87990ec23cd40ac810504ba0afc0318dc301d20f6c0e78145017206c42f08e768ec303bc0ba8761051e09743db880b0f820afc6e18fd781d20f6c1764fa584de1edc3de880b0ffe1f043bb82ed01220f647fc4ebf80c6068c0a2810503d20afc75f81751e6a3d4612e8d969e6b01f40cb83872056055273fce091b1e38ac6da83db01d20e1c15f8e7f1c293c9e03e87a30f3e200c40587bb0f263fa273fc07d04a2377c0f382910f6a09ca715c06303463cca3bfcfa504e101ce039877f0f5929e66f982511cc51eb612e8e628eff1dfc6c98e0d1c5e357403d8197070e041c02e82c703d20d4453c47979bc609447184791857e38246c78d531a2a01f40cb838700b6041c06f829304e21edc3de880b0ffe1df43e08799017205540ba81771b6a03dc7ba82ed07b2075c0d38e2b2022146471484911c491dfe15f822d0efe36446ad819706a238c4083805d1fae017412890051bc51dfe15f877f1a6a0d440f4807d00ba3c9c3d688070f7209bc148878b9b1609446cb477f83d201f415f838704e61ee440387ad00ba0afc793825d203d04ee0cb805d06a204ea210c05b1e6908b612e8e1480e710841168e1d1ca6366c71a8ce11ad60af403d81e901ca01cc0a38dc901e21e42039c107032a03940f4807b057a0174039878b0efe37223c5c0f11ea20a3c3cb40738096065407281e900f60af402e8175030e37243c38fc700da01cc3c58df3007611e407a809d1cfe3a1c23f8e83081618e422b4787820e06543b188090f0e3ad23c5c0e500e611e43c5826f0f6e202c3be879f0f8202e40e682ef0a1214f4374856f1d0d1e2e072806d007639fc0398081051e02b426b84f71d0e3dc423f8fe11d111dfe3bf8f6304de18fc3dc87b7100e202c3b3877d0f8201b403980b905de00ec23090228eff051c07282bd00ba020414782911be6013405480af01ea135c7438f711d121e2c403877f017214347f0c5a51d053e0e018802f044a3bc40984f71a022143c2fb877b10121e743f681d105d215523c8c1871ea20a3c13787b710161f043c882ec8f2f3cd4137422d884208b47068e09197a363c6a9807d070e065c083878f203e1e5c0aa8f711b6a3f8403e82bf04e6079c7b9c2531bbd3dc60ba82bf01e21f343db880b0f963dc23e6c07d010209cc13881e7051e3dcc6ef479781ca01641c3807d057e1e543cb880710061d9c3dd827304e2001c1478f931f0636d23c7c107032e01641c382bf08bf04fc3c787d1076d08b6210805d058e117c1a88d351aba325c6ad807b032e0e1c0f482730f721edc403880b0ece1eb43be87cb045a18fc3e68d7b204a3504817c3db076540960cb80f1034e4094816c3d9204f061c0eb5025858e0eca3e6c0e50172142480885190a3a35e46ba8d7d01ea12146b7803b00e211e43d8c6fb0add117e163805d08be327c6c98d911a6a01f40f4819b1f8a3c9c6c187ad100e1ee47c9828f04dd117e163805d00f61f340cb8e2f1ab6330c7e28db901e238c40c3845f0ebf069c0ec445f8f62076a210c42108be1d7c7068e09197a363c68a82bf00fa0e1c0728197006e0a4c13887b70f7a202c3ff87cb0eee02440ba81771ee236d27e8c2bf07653dc615f83b30f230f640ed475f86a23f4469a445f88423dc4210879100f6065c22f8e0d1c1232f46a98d15057e0e1c02c810705261d7c138445f832e01ec02e82c708be38bc6ae838703d2041c53cc2730ebf1d7c3dc445f858e017403d845f0f9b0e1c0f482730f72201c3d68f2688bf0b1c0cb8d5b19863f140728db908be1f340d38a7903bd1f360cb80e51f8a36e472282c71eee14242f085190a1e2a8c71f8e43204e03fc246856e88bf041c163805d032e0f643e644219c3a394c6cd8e3519c235ac692805d057a01ec0f480e5032a041c01b829304de3d8c3dc87b70f7a18fc403880b0ffe1d743b3877d0f821ddc00a807101720bbc04a842108be408e29f8e7f1d0612147434791a04a1e447b8cd8f1b26341c6c8805d058e01e41498f708f23409403d81972046065c03d82c70f2238bc6ae838703d2041c0ad902b9f5209ca3c8c2c700ba065c3c883d9205a041c3e6c3b50ebe1f3253cc0ff1c8616947bb850d1c7d1ec61f987468f230b1c0cb807b20561e443d88fb1205a041c7e28db903b605d40ab879310161f2c1da47b199860e1c1cf8a788f230b1c02e819700f60f6c81681070f62330c68c8db901ca00dc0d381db03be05d407f81571c861e543c98791100e202c40487670efa1dbc03880b90a6e024a3d8c2c700ba065c03d83870f6140b6163805d00f6356c68083871e4e0a4c7b78270a057176454d8a7d204e)) (q (ReplayFast.packedGroup 6 0x3d243b887bf01220bb40ba83d91d891f3671a836b1ab60d2c15e8197020e3d8c11587af8f5e3b5409f479182163a8a3c5c27103d20af41da807306961e2c683829304de1ee47c08ece8f1707a415e879104e609bc1c382931a490ed6138807306961f3413880730f16364471a81971c3a36e41a58e35057a38c41da8f6584563d8e0f28f5184a6378a1dac3db0f5e1f3c1da4e1d9c3a068c73fc1871cfd38761b581871cfe403c198836c8f1709c415e878b00ba01cc1a5807d03d238747a88ce11b3637240728807031a3b3c6b587ab1e5e3db43c1826f052237cc0258c6d0102169c74485191d06398c085806306b60d1c09785990e423b2c20b80328f9709cc7b687ca9ea307a415e834b1d9e1eac3d78f6d0f9e09cc1c38d8307b606441da4e1d869607a415e8ecf0f563db4137828f1f251e2e138807306961e2c3e6ce531b2638bc3d6c2c5070e07a43ccc2730f231ee47c0822a8f171e2c3cc478f9eca11923c5c271057a01cc1a581e91d9e1eac7b6827304de0a443d683870f1509c6039834b1b1e38747048e0d070e0b140cb878f1a2a0a4c06f82710f721eec7b68fbd1efa3d5c3e787c10eee3b9c1ec83db1b6a38543c88cbd006e201404881750f9a354c0d181d701fe38a4177854500e11f36083813e8f23345406f8e090526363c3c882511d8a377c0ba81e71ea11e3e6c78e1d032e382416283871c1a01cc1a58081045a32f43c78d5300c63ddc6da83db07621f2c7b6804b021609cc13881e3001e079c14780331f66377c0ba87cd015e03d47b183471c293dde6c7878f1aa6068c0cb8387030e03c416281d70f9a0f643dd87cf07613dc60768f7088bf067c22f4f3983323ce23bec2bb0ef93d461628f509ec7007c7c14f5f80f23d7a7b0c079200d3b4e0338ed29e9703b4800475980be1d6279ac2c51e693be60738fec9deb143c7b04ef3857e3f0a75ac2c71eed202e033900c9013063c75a4807831e3f12402c0791fcd200e1618f6280e30164038406d80b201b2037c05900dd055603d815484570174115409580f20252137c07d04dd055e03d815682b701ec0ad446580be1192048c079012112d603f84b488c7017c231446980be11a2233c05f08cd056603d815884630174118422f80ba08ba09fc05b027d04f602d813c896701fc25944b780fe12da049c0790125025e03c80969003151c270427380fa09ca25cc07f097109c603e8270802b201c00a47a7900e1e9a3ffc8091fb11f9640487e48fa71f4c40047f78fa61fda3ebc7d30fad1ff63ff88048fab200c3fe47a390061e8a3adc80b0eb51e9640587d48ebb202c3d240158eba00523adc75b00291e4e07180590f253b9e1c38197058a0ec2767c05d1fe93ab6083805b1e953a8e1a3805102513a760d28f8a9cbb021477c4e59810a3bca628c0851de91ef60288ee68f6f03fc75d44cd810e1332057c081015d02b604080ac899f021c26744d3810e134a11fc065047d0a36042828c850b02141424287810a0a1a144c08505111ed60428eac85170214145447780ce11da0a2c063028901d603080748157020405540a9810202a231ec7250c790d2639483488f3f020c751416f810605ba0b6c08302d91d863948ece8173019474e407380e61d8470e8e531c5637246cd818d1c6a01ec05c477d8f6a09ba05cc10b01d231b4031814503623a2405c828f052237cc3de8e62817307a415e805d04de1edc405877d01721dfe28c85a91d051dee39587128ecf1ac439c476180e61d843bd87671b26333462c8e0d1c5e347416381e901b6042c7268fe91b7605dc7a8828f052a1ef46f44767857e38ac3b38d8f1a0e36446c18079052607a43cf4767857e01ec3bf87671986314468c8db901ca00dc1ed81771ebe0a3c14b8de31c621ef61a380510216018c0a280c50b52168c0978ecb0b3a0894019861308391e4e7d6806c8ecf01740cb807b057e018c1c381e9021609cc0a287b90f6e1ef405f80d30362201c40587ff0ece1df43e087771cb2039405c8fd10f2639727e8c0e500ba01ec72e8037052605dc0388fe705de11e426b85370dd215ac6ea4e5d9a6214642d48d2a9cb30afc6558fd719111e4e1498f508eff01ec15f8e09197a36d468a838701ca05dc01b82930efd1dee3b080730ef6364c6668e0d1c5e01ec0cb838700b20b1c0f482730f6e202c3be87931b76038c05c810b00c605140d88e5d0a3216a472c479380c6068c0a2810520091dee3b080730f2636447048cc300f6065c02e8e2b0ef636e278dc61d00651dee085804b07b60afc0318145017e38c43bd80390076378c71c83471e353c9627b856a8ef7039404085a90b4e38fc722851901723c943bd828f101202b43b1807108fe11f472184f71c711e4e3b080731ff2018c3c9805d03d23f4464f8d83021605146cb81b11b4e034c05f810b00960f6c0c880e500fa0afc8078175204a202c3db826f0522362c1a3812f204602e43bd88090f3a1efc0e78fc30bee1ba46d285b30add40963be80b9204714642d48da2a01f02fc025808102523c7405583471d7d3f460f4805d00fa0afc0318197070e09cc3db880b0efa1f2c08581450362403c07280b91fa20f6c6eb85190b5237427e8c1971fa1403e0cb82bf205e32aa3c9c07d057e018c6c78db5032e0e1c1ed810b028a02fc811880b0f261edc13987cd001e) (ReplayFast.packedGroup 6 0x3d6c3dc8f6d1efa3ebc29f8070a05f07a402e82531fc2063407482bb00fa37fc6a6902d051e02b426b87871ee23f24700847f0b4a37ea816c2bb00fa09bc7ad87b91eda3df47d7853f1f91401e03984a5200e360a7f6c22d1b1d3cf63ff8f3c9fc71ffc7f14dcd805a08923d7c11b041600ca00ac4a5045a01cc00a80c1017e03bc07a8cef01d206340f4805d057601f471287830ffe3cbc7de87c70f3a08ac137827306960a3c1488385196a0f5c1a383d91f860bc40ba86eb039e33cc2fb8dcc8e5f1cfc39c401580e608b4252825d17c2012c074818d03d2017415d807d0e5e33bc00a87831e5e3ef4115826f06963fb200ac72f19de3edc64b810717c2012c00a8cb5068e40b414780ad09f21ce43d783e8a05b14245f081e90576200c1378f5b0c7e1ee437486c11f0233cc11582dd0dce0d2c39e90310e721a9c05640158a1207a402e82bb00fa0a44401826f1eb618fc3dc86c119e61d04678851919da12142468ce508ee010420080148e5f02040f4805d057601f465e87831f7a09bc148872e9fdb0a3c14880ad196a13e41a3902e997b1424287850d0a2233c46768cf30366019c65e4fbf8bc204f47df81569f3f06343dc87bb1eda3d5c7a687a31f5e055c0e685e119e21d04679851b027a33b42d78c969ca7144437587830d931ff43644dcd8e8233c2698c34b06ba1e3464b472f84a632d2252c22d03d201f403983a5094a03943978fed0e5e129411680731f3e030407f80e503d20aec6988e751a420a4c01b826f1eb61ee47de8f7d0eee01c42a288049a6303940f482bb00fa0e941f38fb71ca606940f4805d00fa34bc6808195020e40b41c283d706963b3c79787830a1e14446e68d30a05b09cc3dd8f4d02aa05d40ed502b80da00dc6904fd983d23d247c28fa5845609cc1a5838507ad3e7e39784a5045a01cc0d281e91b6a401c6904e1d8f021f542f34dcd8e8234ca6dac0e5057601f414980371f491cbe25280e5045a01cc8158dc30e5e03d46ea8fb71a8206547ec81e900ba0aec03e826f1eb63db4375902d1f5d1df67978db48e5f40ac039822d094a3edc6a08195020e1df406981b31bae1ebc0258c1d01ca01cc8198f9f015a37346ea84f90e721cbc1f48125094216ea6e6cc1d01ca07a402e82bb00fa143c3c18f691f7a3df413782911b5e0d1c1f487391c3a373401d848100e13e7e0f4805d057601f414780a704de3d6c7b686e91f5e14642878dd11f3e37523becfb71a82041c0ca877d0f5f0d2c3d78ece8efb3edc6a0808101ca40cc0ba877d1fb30a4481a477d820e06540f4805d057601f4401826f0efa3d6c3dd8f6d07b23d347d781551fb20e1406683d6a067012c60e80a9015640cc75f503584a636ba7d4c1551f5209ca819c3471f8640c6156902f87d21ce2816c50f1bb21d046eb502ba00201ca812cecb0449408e7be8070a01f14bc806c40b08ed40060d28e7e9fc3039415d82911f453f5e3948723070512961168073094a3f5c06f8c8904ba34827ebc1e900fa0e947eb8e5319113f5e1d282551fc112967eb8073200212943cc8cd6a00f06941f381dea00b0f5c16e8742894b03c4021807501da1292800c073074a40048028cb504a6335a802c3df1ebd4006039822d04aa069412e9001052237ba800c0f103d201f4816877c88cb100c2324ff98e7a39e2252c25d094a39d27fac6a905613fb66848e538526394a7f3c1af1e653f960ca810702793f860f483df00fa3d7c3be82931a1d3f5e7eb8caa9eb70aec7ad826e9fb3142436080d705ba37627ebc25d1b853f46205848908b13c963f685509c4b143c2888cf10e8233ca6efc6a70e7136d628c87829aa7010c68ac4a700e91e36767878d1d5932f616e80d68f9b0e141ec83d6845b1f346da80e900e608b465e8ddf1a2a0a4c0bb803701221dcc70a8f7d00da051c7db8d529bbf377c70a4e2183a215041784ddf9f6e354c0a3804b01d23c9414782911bbe1e1c0368fc9007638847128e2901ea13dc0564e2588f211fc712859d0c723f1620584589f87012c0998129015202bc01680f51de20892792c14700b203a40c682bb00fa3f0c003803b04de38843dc8f6d1efa1f047d78fc905de142423c853f0dd238a407a8f249f8703a47d9c1471f5b041c03687631e9e20221f4c3e90e9a0e0a7d1c1e7007209bc7f2806c9f1717842e24f83807a079c7b9c0911f4609ba210c42104dd3d7e03e829103ce1df23e6c0730f9a38541d28d151ebe3dca7b2cfe500e13d7e06f8293036e01f40f38e5387be1df271ac411081e1c8270ec04d055a13ec0564de383321ffa3e6ce1500e61e661f380f10f1706940ef43b580da09c63b18f4f027901ce0398271076a364c7178e5303d20b1429bc38706961e621dac3b504e201cc29b878b1c6a38c468c8db907b636440bb87971bc60d2c3e68cc3100e356c0858051068e062409447cd9a3236e41ed8d9102ee3f843cbc2bd0f23037c01e82971ebd14de03982710f1636441da8d190f9a38d41a58797198638c401b80df032e01ec15e805d1c3a1eac79787710ed61e0c038850908f23d946f187910126135c29b8e431eef03fc2b44f65806e037c797876b00e23d243df87ab0eba1dc415e81e5052e081c40282ef1ec710a4751c54509c1387615e834b1ec91e460ba87908f2f1e5c06f82bd007a079414b822b0f56))) (q (q (ReplayFast.packedGroup 6 0x20413987b91eda3d5c7d7813b0a12325c03190149027347416181e900fa017400a80611a5e34941c3819704e61ee47b68f571f5e04ec2848d010346035c1cf88129a5f0b0c0f48f8f051e09bc3dc8f5706023b1412b8e63027635924a2c197032a35aa248c1751a3a00541688de90922338464483871c120aac1cf869d1289124670682d1058607a403e805d1a5e380c6928d33070e01141398f6d1f5e146c695849100e934be16882c303d201747018dbb1a5d380e0ba8e029c1b065c0c68dc89c1305d402580a89bd300546f480d103ad380e17a8f8e9bd30bdc1f78d211f1e335a6ddc07d1a4a34cc1c381970a223e1a381c7090e061ce26dac6050c51368606d803700d9364e06a85689b230f641f78ee7069638ac80f4d8f8ea21d120aac1b307ad001e007876300da00140038f34801f0e1c162901b1f0a055400782729adf0fac16780f3009a0aa405683151abb1ab46a9c74f0e7105561c3819702a9347670a8ccd84b20052661c32d074132f635782b490070b3c0d9900a8f331ab439c479383660ab23c3c12b0266043c1a446d18806118a039c6d101ad005600a80731c991df61a58ece80e700540398e308d8338d422c453b806e05dc3c944a586c21c82156c2dd1d8108b6308869e81bb1a8c34f4073802a365c11681e9057a01cc149826f1f7a1ddc06f807d00ba0054252818d02ee36d43c18cbd012e00fc66b8e69044639d429d8f5a80e700546cb80151a4212940c680e900fa08b415e805d002a01cc06e8cd7055a051c6b281af021605142d3834b0b5239dc1dacecf0efa39ba156c18d076a0ab2247cd4d1ade1e646ba42ad81d235940d782ad018203d473a87871f9211fc2d48e6e855b06bc7f08def18ca012c07481e900fa0af402e8cc31cea0ab405480ad02ea13dc734803b0f2601b41ec87630ffe3f6428482dd1cf218ec28d856f091e39ba156cc6503d201f415e805d051e0ab41378f5b10063db47d786c11ff1330e02580e900fa40b414780ad09ae3dc42d38e76876b012c7f0818d01d237bc1da80c1017e03d473a878700da3f2401d847f1cd239bc3ccc6390b3a3f423c3c0e900fa0af402e8e02876b04d4025818d01d20ed4729828f015a13dc3c38e211cd10ed609a818d01d201f415e805d1cea40d414780ad09ae1e1c7b88fc91cee11fc2d28e6e81bb03bc6a9401580e600543cc8e0d1b2638bc68e8cc31b76063406e8d8f199a3eb401b8fb7076a35726c7cd1d1c1a0b0c6c98dbb02ee03746ad82511bd1356e14a8f82998738bc0f482c31a3a0f9c12e8ccd03b605d465e82951b4132f601b80db1ee51e6600a8073045a0af46c780e90f32364468381e9052609bc3dc8f7d1f6e34d412e8c9f006e051c0364799997a330c68c8d5b028e1e626adc03702ee0634074879300da1d8c80d8fb71ab6041c4038e9f02a9330e15e81e9198600dc6da4cc39f6e34040a38fe104a6343a65eccbd04ba330a6dcc4df012532f66dc803503d2063403d80e9036e0af402e825d19120a4c0bb8f83007e09bc65a8ce51eda3ef41a3859d1f5e1ddc0978097004e00bc26b8455092e040c65e8cee9b7307a415e8db504ba32226dac0e902ee0a4c7b94d8f845a0af400a80731b1e36446838d8303d20a4c06f81a504de1ee47de8f7d0eee36e464f803700e220147ad85451b6a03fc6d24db984a23a746c581751f05363e11682bd00ba005403984a51a3236e406f825d19861e641f381a500f606547bc8d19006e390c6c787ff0ec601c423c848108fe38e471f80530816167422a84590d62140a6c7c5110a1e391c3a08e448f333edc6ad422d9b1e08b4704401580e6097400a8d93199a1e646dd8fad1ea10ed608383b49f5b051c7d64f5181c606347a88fad9f6e35727a8c107076a00e46d0c2531bd118ee38283e98e021ce200ac25d00e600546c88cc301ca3edc6ad8195020e40046dc8f51028e09c61388fc6869f0c6c1c542ad855a1ce200ac3e901ea3fb40f482bb04ba01cc1d2900701d2005464f804b1f6e34d40a38807031e0d3c729828f015a13dc6d0803b00da1d8c7c2838d04e500561f480f5200e03a47f68073002a3edc31d814709421cc47d6829120613eb60f482bb04de200c7ad87b90c7e1ba43d386790c46094c6a68039040d18ee7db804b031a03d47f08e53051e02b427b90311fc203a431d82531bed394e07480f503d2017415d807d04de3d6c3dc8f6d0dd23df47ab8faf00da3f242848005007611e42b584f7101235ba710c03b00d90fa681780f104ba01cc81b9011205e03c481b8fed00e60fa400a4e038ec61da43b587ff1fb21e8c3e383d91c4118ee01d8fac8a7f3f643b143e9831a03640f4805d1f6e14fc7db804b01b23f8481a83e90c7602741298fe11a9a1e1c0368fc9007611e423f8df71faa37ea31dc28f0096063406c805d057601f405784d71ee218ec70087411ca6380a31dc3471f850fa67db9035051e3f8402580d918f637fc6bc8347100e3f0c1a5809d0f0e01b47e483e9007611e439c8e8d0c76089481cc03108ad40de2528d82a06b063407481e900ba0aec137902d0f7235e47ab8107101140be12e8073200e40bc808cc9f1f6e34d40a38fe1202140ce18f838ca05f401c7f68073002a012c0c680e903d201747db902f0a7f051c6bc853f2063094c6a6453f857601f4148803904de) (ReplayFast.packedGroup 6 0x2c612c8e30800f001c15680db002a02c412c8d208163001c15680e301b20054058849507d6069481340b1800e0ab40718d1d0162005424a81e91f26061c147826f0f723e04767834b1c5616bc80f8e628b5f0fbc0ed449584b2370a248ce3508a9123e1fa87388843148423b42ad802a096c12c8cd684e31b5c3a1424b8aea1712003c007199a38c205ac3250691003e24a8074800f347400a800f000e02d41258d07006e0b0c0f4806d0ec63e1465a424b816a365c07982cf05860f941258d8b1f8e09c43b1818b1fb109c616782c300fa01747d18fc7051e1d8c18a87ff1fb210840d98da6816b09c40cc818d058602d415689431a12375c01b806d0ec63d247b587411bb2190c2d78dd0855b02d412c827103160b3c16183eb092102d612c8271032a06640c582cf058602043c680b507d63f643b1806d1f9200d401d875900c6302c401848f0559302e7008c7d1add1d666f78c0b1add123e0798081059e11fc2478d27049e38042968dfa855b37fc63d8d6e816b03cc0408199031a02d40c582cf0586250c6eb80631a4e0ab4401852d1bb237546e8864308fe1d647b5478d831a062c16782c31f8e1d8c7ec83eb1b8514fe244847684e314fc3c682708a77143c3ff427184e20e941708d211b860f7429d478d8a7e09c416782c307d60694248cfd90ec640aa138c1e9058612441398385059e0f94670878d049607a4161849104de33cc03e805d19da1d8c3b487ff1fb21e8c0d98daf04e235346788e0099e700e414a8d011f663422676cfc700da00dc687478d99c20f9416782c3034a3f641eb824b0ec60d2c7e3878d1a9914fe29f82c300ba01f467687630ffe07a47c2826f051e09cc1c287690f463d24767834b04b2370c167808101e61424693804b015205d40e583d9062a0f5c0d9874f19e5349e03181af01ad33ce0258f1d015a05d43568739183a302c63e8cf1839a041c7df4ced9f8e09641278dee8a7f0b3c16183eb034a14fc7e382591bde061c7d04007800e14e400a4cb584de0a546c5824b1b2d14e612c8d96800f003c68e8015000e03cc07e85391a4a37240bb82c31ab637cc1258e62995700dc24084df00de3eac04945399c1a0b0c0f48387092209ca138cd0f02ee36ba09dc1b10289001e0078d1d002a09c400381971c1a04ec692803700da1d8c7a48ecf069638aa09dc1971c1a0b0c09d8f92800f005468e800f04e20b0c0f4807d00ba001c2488273070e349401b806d0ec61d943b48f490ffe1dc43d18ecf0a120d2c7158dc902ee024c0e684d70a723a1c383856c89230b0c03e805d0f723db47be8f811f5e01b47e48f6b0a1200ec01b847908c218fc693900d1a55001e00a8d1d001e09c40038e63000e04d42488caa928b1a9c34f4491858607a47e387631e923e141aacecf1ed609cc395838906a9001e16181e900fa01741c3800704e605d43dc8f6d1f423df47c08faf1f8e01b47e48f6b0a1200ec23c84610c7e37dc8068dfa84e30b0c0f482711ad60e1c003827302ea1ee47be8fc700da353401b849084e30b0c4a28f3106a2398c08382711957092c6f944919f42340209dc28f05523e8c6f9400f9a3a0054007813b0921325e36f8742884314742878da90dfe369209dc13b017e03e407980fd020232246558cef02ee10840c682cf058607a403e805d020e3ea41c28c9707ae0d2c7568ed51c4a1e0264bc3e519ad04ee12d813b0843325c7db8cd68277335c1618421191204ec65581771ab6092c65a413b87ca04ea210c3e5020e065416782c303d201f402e813b195610847d483851f3e09bc14783151a620f5c0d98cf11e7214742878cf30dfe33ba210c107032a0b0c0f48e09051e108209dc13b02ea06940ee4ce1835e0b3c1f2835d07ad327e3518a798d9e1a724a1c18d032a3502409c2c303d201f402e8f690f063e047de8fa4827706941f582cf058607a40ca81071f520e141eb834b0f19003e68e82c303d201f402e8015027603e407980fd0202327c6708cab19123834677838702ee3c9c7d48273001e07340028f6d0ede3ebc29c80928277005409d8491993e095c6cb413b9a3a0b0c0f4807d00ba005424888131c1a04ec4a18ce119560e1c79a8f2704e604240e687bb1eda3d347d78f8b02b1250e1618d5b049a095c6f7413b858607a40ba817719563724022838704e61ee47ab87a702763504085824d025236bc19c803d052a0812409c2c303d233b44098ce1070e3f041398c970f72250c71548138586356c53c82c303d20e1c79a8273020a1ee47c088130efa3fa2676c2c303d205d46768ce1070e09cc3dc87bb1eae1f3c09d8d911d86325a676cd2f058607a41c382730f721eec7c087cf10263644762481384ae407c76744919a3a0b0c0f4807d00ba005424888131c1a34cc6708c8919560e1c7e080811e4e09cc64b81cd0f763db40318f4d1f5e056428485e119e206c42d780d719da0b4428d8cf29a67096c00a48138922347416181e9002a204c6708c89070e3f041398c970f76068c3e781871b22075a409c4911a3a0b0c0f488131a4a0e1c79a8fc104e6041468087b91fd2250e7c0877c9027250c0c388129287061c6f44491802a347416181e90922383412d8ce119560e1c13987bb073e1f3c1d981c3128534be12b8e62892312440ba8d1d058607a403e805d102633846448387032e)) (q (ReplayFast.packedGroup 6 0x222421588ba9be710b4213889a9bd30ba41ee43b38766118a6ecc6a10d4e13326ebc66308ed374629787429b93169420b87430ca611da136c29104d9370e01b84db012536ee2e084b29b5f01440974da9859e0f5a6d3c5751d6136967d580909b47021416a80d69b371a9c34d4d978bda3c5a6c8c1171e2d362e02d8f369b0701540194d7d8c321c826bdc09f056535e615d81e7052209ba6bac6eb05e1349e2938d269adf06ac1cb82d507ad35ae1cb8c509acb0aac07980ac9ab70ee4196839a9a9b18143134d4186020ffa69ac213069134ce3aa8738826704340b6412d8266006c0964d3186e60d9a697c6a30e7134ae07a856c9a4f104c23b4d258d661ce222ec7530e71114e229801f08b934761748d0f8a961bca684c04f09e2103422a4d0786320cea680c71d0c7933ce19383a099e301e403e884899c3112c31e4cb584fa0e8263ec6110d3131b626285d4932705942eb494380f601fc29b49098eae0c3c1ff49058e4a1d9a481c7570e7123de0e3860091df1854309803291c715f42ea45af8b5e1d3448448d382ca22fe2c185d690ff0be47f7486d8db2035a424c2e90535209e10d834890270b743a345af8b5e23ba3f0c3a507bd1f3e13e869a8bd71c9439c45af8b5e1f3c47187e110fe204c43687390e2e17ac41381650bda175a3f0c5af0fc221b4409c73900f601f4394877f10911f863e788e3077e1f562f687468f9f16bc03d807f0a6e234c3ddc7270e711eb613e839a8eff0c6c1c845af8efe16bc482478b83d60a1a3bfc77d117e1a9c35889030eb223da3bec07f00f219123acc07f00fa14e2366c30107f119162a384e28bd701ec03c85bf838605ea2d7c07f00fa1aac35188f7120614e630386848a6f15d42e5400b80ba1f847b38f2f1ed2002c8094495810203c406b448f9dee035c040818888bf013c05543f19ff601c21f7c1a701fe40221f2c6170d310ed606f84dd007e02521d9cffb00dd0e1e02180aa86ab17ac156c5830ba90aa60d4811302d909ce35a85048463173c3cf422d8352051209fc10d034206040b640b18d4a08b200ac16d02e204642ea4007802a02c400a8d1d000e036415680e301b6125409f8d2102130aa4084413f846204fc683423187de0b0c0f4813f046234047db8e2b0a6e3492118c10703be076c0d281751e6a349209fc1870b5d04260c381da800f347416181e900ba01f40038015055a123c0848d83028e365c69a8fb70b4e366c6d381910462369409f85a91b4614643c18fbd0ffa09bc14782731b52190c366427381a2040437f831507e21d1a09fc5a71b4e0b0c02e807d0b52368c28c87831e5e04fa118cd97028e34d47db8d9b0322169c6d382c300ba01f428785f71c3904fe085877d0289042624782ad1a3a0b0c02e807d000e0054084813f06aa042c7db81af028a39dc6e1834b0b52064c1da413f8b4e06cc1678943092a051c6b283e510261d046be851b0f15042600a80071a3a0ab4247813f021209647314109821208c40da84951c1a0b0c0f4805d070e1d6413987bb0f9e16a422f83b31cee1464737445f88be147428c8e9288bf3a4428d8e968767034c06881010dfe1d1c1d983f1037e071c1cf83150ada264c204c0a703110e2601c807084633834161805d00fa08c4085814506963d541c4877f1d110e2616181e9070e33c2118ce0d02020b0c0f4805d1a120e1c3ac82730a123ef43bb8231028e35ec28e85191afa35d416886ff10161234040856b1a02135c01b8177012508c61c382c300ba350463e8dd6827f123c00a80071a3a04fc15641598c3e3c6a09fc5a71c1a3424118813e821304240ac81af06ab1254118c14704b235920acc109058607a402e807d02b208c40858fb7028a39dc6e18e7518ca0d842d181930a1e16a439087831ed239bc3018fbd1ece11fc233864508c609cc2048fda84630b3c4a18355028e359465a823086ab0b3c29c835482b3169c08482cf128605641c48147046235921c4c2cf06ab370c118c3e5102505660ac8d0e82130b0c0f4805d00fa38340848231026a06c41c48e871d12143c3c18f2f1f7a0d521c4c1e900ba1d642d483890a1e146474743899d2a14347484231821238340f4805d1a1206d43ac813f02b3051c670413f83d20b0c1c382730f723d5c6a0810706a204fa084ce0d058607a402e807d0212042c0a2834b0b4e1eb47438dc918da3a2428785f71cc61e0c3c0835b0b4616a47978fbd0faa1c84741823104e6178c3018645071216fc38941099c1a0b0c0f4805d1a120e1c3ac8109196a041c0a3835108be375a084c1e9058634241c382730f763d34706805d0eb2177c6798d0f037e3cd40ac81090b89343e6ea850d0b4a3742684cdc9028e35aa679c2c303d201741c3875904e61eec3e78ee706a233866bc850d0f1716946ba45399baa143c6eb448f802a14e400a80fd1a3a123c3c580151a3a123c12c8cd70346069c73182c300ba0e1c80f8e7719c23592678c2730f761f3c1db448f858607a41f5848e99db188439047cb87d6335a247c3ef0f96398a154c3ef1f26061c02582ab05521e1c393848e99c3041c22f4cd781fa077a666c0d103bd32d66bc850f1af531f6083835108bd1f2e1c387cb1b21105620b84150e41302e03e82c50eb21e1400987e308c51e3603e82c51e811d6603e82c5070e3e1a003c015000e) (q (ReplayFast.packedGroup 6 0x19cc03088d711f610ce2158cd2884b10cc2128f3e837717ec07387db0cda1cc40318025002e16dc22c900d101a225442d86630ce6228445282290a82405402b803b00e21d8c3ff81bb0bf9405e09c81371e7d40566b081470bf940360338fd988fe120473347db8e6217ec2db900d0fb6019401280171fb238423edc0e7019602f4033806500c6120401d8d4f1c26051c28684031b62118c0ec81870fb605d468987711b7140463b187d908c540360328061196d402e01280170c6a1162804c6b31db9207640c854b10393f6e1b98fda9f9f3f3c17750078d4e1b9a800c0bd019e3fe631d856e9fdf1ce400b80230d621ad411245fb8e6217ea7f6c3bf07f93fa60328063079a0cb41b645fb8cee16d42fd4d6380ce018c0308d6319aa051c6e04d018d66087c68083489fb70194031832506d117ee06780bd004a005c339866d0ade11647ed8fe1036e033c05e856f00ce01847388cd91cd611f42fd88949fc3018c0308d6719b2051c6e24fdb8bf220627ecc66d08b11ec606780bd0f611f7e3b487df08fe118c004806e80170af40054fd5865a0e727e4c2c920253f0e2a890230fe13f0602180ef00e93efe76684769f6714bc23b4fad8c2e1a82138c74f04e13ea606980c303bd3e962788fa3881a13327d0c2c101be3da22e7c5cf1e2d365e1df8d969f3f016c0ce87829f1f161420d87209f17043c00e832902513e1e2e884989f0706140994355897a0d527b9c45100a218f27b8c0a70d6a140a7adc1bf07bd3d5629586910836133a7a8c09b03113cde254867e8dab1b543a14f358af61c82798c42b0b261c343144f1b885639ce30386249c7b0f1474b4e318b06175469385b09bdf10a43124d17834a368a682c189009602b247ac4c50a09234630286249173023c27348b78d76182c33f485d8d6a029c159480f8036405a343c2e10ddd14067368cdb08fa39ca255ccb71c2211f470944439c0a385433e8e1a84c7098c03b426581020214359821f0569098e04080850602023610982ae80ef01dc34388748117177c2ff407790ba0c7c7608087010a1a1c41e85011d8623a422188c900ee38c448740778d0e3b0442e831f0a02110c4648ec311d220f44078087010201dc00c80850052020c0588901116e20b40928859044a08046c48d0d1bde37840a88153011a022c1318265095522de46480810106023c0a78d048887032405d8087010222dc48786a70a0a110c28148b7907a099c76188e90e4e39141c883a50ea2053c416873907f2049435882e110b2240444bc20105311406343883d10ba0c7c76088df112e234445c8d17121e099c72283a50ea2381c48587450d721a0430389010d62245447a80c90176140432d856e8a03021c04080850a0222dc222854b1161381e395860b0e25345e04380850d4e1a7c30186170e261cac48548b98d0e225c04380810d5a140c356855f117123861d2874491a3021c04185730aea176c47448b9907a031c043808500521bec34e890f04ce3c6c45888df019200ac00c80850cc219ac4858477120211642158e3d1c6e190c70348978d0e3b0406480bb112e22e433a856c919b0a5c68b48b99d821a1c41e889711ea22e433a89149173232446f8087005600640428547116e243c058890108b610b473548b784ce38ca44bc8c911be23d406480bb0056006479b88b08d0f16d42ee85b70e021a1c466889711c222e445ac5751127109c2c746879d8216dc34385b5005600643808455019202ec2b485dd116a224c79a8e4d116d224e7268892916b224445a88678a8617e2343c02700323cc476087550bbe219c3918e63019202ec043808100560064042808303121ce47aa8f5101621d1c3a183eb0db61a1c2db807508ee16c412f857303fa234246ac5450dd923462c888d51a9a23427abc6050e253d5637a87429ea31d543918739019202ec04380810cee19b435b856f0e02167427f4f39810e020c2ec46878e46021c0408027005216e439c8f390b32167409286f509fe0cdc39086870c5a1ada7a0c54b0dd93ce606480bb0f61219e06380290cc608fa42fc5470bf11c0604380810e02128424d84fe8e03032405d8087010200ac00c885f08b213fc28287010add217e06480bb010e020435886671cf12176433885d0bba217a42ec5b51c9a217279bc56908aa3cd62a184271cd53cc62da812a94f31a8c53c4f27885a189278dc661047d38c613384af1c613b9e35587389d830e0476044438e4e110c39c87570add3a3e040808506123a3a365c319067912b636587fd0f0512ae25584ad1e7d3b16257867e9d87021c0418e9c9d8321d4433831f06f60cf442c4ead8c0e099c25786849d3b15f42ed4e978ea21d1a74ac5df0b8d3a4e32387209d23169c3a34e8f8d5e0aca6c0c2671b013a26307872094f3021c0428a789d0f181c3134e8384260ad273cc56f0a05177604380830bb939de39487389cdf020404181889cc7009c06281449ca70b843784e4d8aea1642723c6cf0e1517762c185ed0bb93916133838a9c7f1ccc71cc1f703f21c8225cc513080e11a47f984b89c5f04042b6453f881614fa712c517080e190c2344e21917e135270ec07f0a2a1ffa706c1e5040938260d58e03872e05b2700c0fd1bff069c06b4dfb83d60a126fbc1a5059e0fac1eb4df38c0e18a245dcda301ae020c1d048899be6) (ReplayFast.packedGroup 6 0x6b408c46d58e9e1b52118c1ad046120be3498e5c8f6b1d343a2477d85a61ed22d7ce411c7611f4662429d8b5e1a8c3be86a511fa20fc3548837040201e403e829d106d1d66330867508ed16be41f877d106220bc26b8759106620fc3be85af1061230638685ca917b05942ec487d82ca21e62eb871f07411d663ac883180f201f448688310d5640bc47c486b80f601f43bf48698d721a0a428c53105ae035a2d7c07f00fa19842d788358c161a12419c6b700fe01f4342860b0cba16ba3acc6b30d5e1d6447e4831921a1abc41a477d907e20cc417877d00f201f447886a90d4a20c481788ec909b05947e44833905e20cc3ac884d0efa23b2426c6b30efa20c2419c07f00fa1a0c03f807900fa0a6c37584e2905f1cd403f807900fa20cc35286b30d561ac446088c5105e1a0c34286b90e1e1d1414d83a505d221e4722884c9067214439a807900fa22f435a86ad0d4e20cc47e88f905360ba443e807b00fe01f434186850d721c3c3a28391077e21aa428d03110d21aa435a8850a06301f403c902f84020a72434c82f0d4e21a2816c32d06c921a63ac883490a31d64460484d877e21a2422c6b9108717b43a1483f90862134428877d107e1ac43538844909b1a8c3558845909a1d64422502b877e1d12813c3c50e89408e00684629bb3376434d501f864e0e7280dc52b05ae1a5437350158bda22fa806c0510261401e2168df28b9f2e542168b7880db00dc03641198232173a800c4a31f813fbe0f282c704550e1e07783869f9315f42eb4ebd835a04ca745c61b006539663ab870a9c1b101426c84b29bf319347d94d8b83e23962036c0db1b4a01b26b9ce390e421a5c1464d518d4e18742618698995b09f41584ca98ea20fea653cf6708c532660248ebc8e270c6438948eb8c863f2246bc0cf019a1ab480348b38e4e1c8c2dd48a58aea163a40dc7ab045520662e8816e902f1c142b747a78e9e1d0a1f6c3ed0e711e4614b81e5057a1e4440b83d90ee61e9c7c08e0d04560ce41a58382902f0a5c048479785d20f8a280c0cb017a0762005c501001623ac03380610f2e3354669847b19b1201e6538cad08f632a22a6c47b19310b2623c88b2801714042a6848100160b242ef847900ce018c80a8e708f630d4440347978e620b2423c85df00ce018c806456b852e02522a6c00b11d60b240338e670a02019c745850f01ce018c6b6854d11f617dc0a388188a9b019c0328e1f00c635b406580bd03be07641f3818111ad140623c854c8017002c2b5847f08fa23ac23c80630a021e5c0a3854d1ae11e5e64880cb017a15343cb8dcf1bf2077c1f983471fdd153606780bd114a15ba280c47900ce15346309000801711fc23e82c90a3223ac23c80cf017a019c032806100ae206c0ce88170a9a38442b787b10e0e1404724864301ca002c6c548a5992218ea40bc47d0592177c648806700c616c42cc88169037033c05e80631ae2206c2b748178042005c09788170686367c2c985730e41206e03180651aa21bec6b98643114a206a2b5c2c90bbe11fc23e88eb08f2019c031856b1cd64056398900d8b76402e2cc85b08ad7324406780bd0ad53f6e0338f6b80c616c275ac7850fa6178a712c1e50455372e1338e9e9b3f019c031871b0b6123ae2ce847911d61cb42dd4d97838618026c5c0e5057a1ffc6c58763000a01b2638cc79090231c26b0c201068134a61618f6a99d72444174888299d31d743e04c9d8d5e1ce22b5c63b0ad523ae2ce88eb0b3a402a648c021002e1ca4393812e991733bc26e8c8a919f05947ea48b3911222cc21488ce91f7372c23f8dce914b033c05e88a4859304dc16488f291d7008400b8e77025d1e5e06580bd00ca373c7118259103a07640c38e5707b205d43cb8d2891871f9c3d548a58cc215ba164c2c90bf1207606580bd03bd1bd66b081471b7d1536738853d88fa39aa005c00b001a11a2164c479026e019c03082c90a7a33547ee8fd88a7b1bd424082c90a7a150c2a6854b08f204dc0338063103a22947ee8d6d028e372a452c137019602f4033806500c6009400b81d903be06041f983e7118616ec3938739114a115c6b68e1f11af39f475a8d9e91871c9439c86b10d56230a465c6350e712296356891090b7131434c481d826e207a37ac2c90a861bd409b88c700c2019c5ef8d5c8deb04dc2a5891088671ad405385068593152c164813712210b263a782c8884b101c7128ff309650b2623d847f0a7a150c2a6854b026e032c03080210866334c6748bdd102a10941648c9d02de3c5c7f48739024a1bd41c18d970e890b2603080631926019465c805700f6065475a8cdd0e8233ac1648643095910960308bdd19d215f440e85db0e72033c0128424903b16f40308bdd00ca32e42e88ce5080e12cc3f48f671c4a3bf4675481588f216ea406c40709651f6e38f85b08867009400b8479086619ac22c443388f210cc3dd45fb840218aa219c025002e1ab431a8456884b1ab435184ce83773f6466a41378bf604dc0dd422786120ffa0ddc6770ce6207440a41378042005c09b8fdb0b6a04ba09bc5b50e62018401280170fb619b40dd867708b204dc44a88cb086623aa09bc677004a005c2fd866d08b21cc4031806100ae198c46b880d10b6223444d88a10ce608a411388a50a9e15046488cd3027204dc21248d78a96))))) (q (q (q (ReplayFast.packedGroup 6 0x68c50e8daf025e0adc00e82cd05192876016802f051a035426a482581a2034c41249b9888a10ca4dbc56101ad265e1cc8720931300944c4498d8b0a00ca4c5c02f003e04ba4c4c0cf09a9261e1e6874a9303077c0c448698ea21d0a341c167034621a44c38989131a26040f88ee504c212a471f8997136e262c4e086830d7626f24dbc9b711821a0c342814f0d76180c32b8aec936f285c57849978a72265c46086830d0a1aec301865715c6053c4db4997972226e48248ae8931b26040f88ee504c212a471f898d15ba2e1c18d86850c061c34829498d8a722e8c34186850d76180c32b8ba09313059c0d18869131226044c68261132e286e1d2874a931b09844c68a17829e1dfa4c6ce4d15a9262e30786569313059c0d188691f3a2b6a4c3c7a7130314ac16b882490d3068c0b38261095221a450b8a47130229340a788c191821a12434c1670346261c71f866b03e23b9413084a914ea262c50d898d0d061a1443486bb0c06195c4c44a1ba092287a4c5c2610952296c341868510d21aec301865714ad261e13084a91496262c29c8e3b143629540a789869317287452c898b2093053c29b4e3f8e9a1d1c3a182d50a562096146803109a9068e0d181671c7e4124412505586ce41360d4811302dd41268248261095241345cc86830d7619745ca504d89520984824904d0d0a180c386870f20a70cfc828c59303fa107c31e504f81fe15ba826d04904c212a4342860b0cba29c2825c3cd208f1b2c5584e97877e3a5a412ce3f02ce09842549047104a41265cb8e4d1755411e254904594ea14e4536503f8a5640de7c784d49c7f059c71f502f829a0e72813c1c302fd3fa63988ca490530c044144fc38aea3bd6302877b86321dea720c7230e7138fe391874d0e8614ac26a8419083638fa0d1ce410345397601983351cb3161c3904e418a56156c1828e0d8e9e1c2a6b9c587028216c20d1c30502ce13542068419004a3b940438e0d054a35cc0d185630a0d38fe39083930e8d068e13a81a301ad35ce15284d5004a09d40438d730ac6095408141a3834616c2706c16709aa009415b808704ea027c6b9c0d715cf0f44508445d8e461172508c74f0e8d059e508816695c714e43418ae90d762b9a508c0870982029c4698ae30bae162c6b982b703d601445084d73859a0a3400e812e95c7234c25e84c102c6057c0538ae31ae60ada571c08715c535ce6b983031fe135ce01180cd05192b8e0f58ae29a670c1c15b4ae3842a2842569c7231a65059e0b388be90d309842548868957307ac31e4a1986020ada508c28d019a00ca4cbc34f132d21862b08447888e141a425c44f108f088431e484184b20ada2e9c3091cb1059e0a682610952059c2e98fc31082212c4128846909712a41308a1914c21a143878390908f1dfc5714841897a13040438847109621047f486cb10c1212e13c816b109600cc4cac44f0a0d211e13084a90e9a40bc5dd88258d0a1c26387833c8ba7059c25e8fc30ba6209481f88470e122206250856e909f085c31e4847904a021c25e903f1c82174c254814d04c222040f882a90a6a05341308847109e098443dcd730b21213e0a68ef51b2e1dfc3a88ab8908f38ec50e8391062e0c7c1b68a10904b174c25e84c1010e20944258847017a15bc384c7091051212e13c816b204e00cc0808221056d211e41285d309d212f404384a90abe158432d9027108e26540fe8340908f211c42588b7109d209613c816b0ba612f4260808710f620942b780bd15a520962e98535097a098404384a90ac2409c3a8882490f714d425e8261010e12a43ab8563204e20964128d9710f52b4e81b80329103292c70685390efe2b4a2e9c881097a174a6b9c70d0d0920a610b82b68ba7174c81f80871c8238fc72e4825904a14e441448818e660e642e9872104f205ac28384bd0982021c4409045089e35ca822c08708b2005c02a9031204d410e0e190418a96180281ac1c302f1220639983990ba61c8413c816b0a0e130404384471ae521ee43d853911013f0e81a903f1f85245e0e3891683e307c4169828ca07f030405f828d005a05b281ec1c316493f0e25e8fc2a07706840ee503582ce174c25e84c1010e05ac13c8fdb204e00cc81a90378202085415b50358a0e0154818c303056d059e25e84c109e2029404f8166a05f297c29c8a60a04f09d40b480d69f87021c3a38e4185aa38240d5802101ad38363bf8ad49497292c29c8a4c932b367c31e4167854a26540b3863c9ae7367c019416783f21c7439285d3010e367c019816b02ce35cc6d18e40932b02244ca8e0c9f4316447a5c71106793bd63bf8996932b053413084a91dea05f43bf89970a72265277ac14d04c2021c254827502d2035c77a817d0a72209277ac17d10513bce0d081d89c1b174c706802d004205ac0b38da31cbb0a34720c2d70e9538ee342870f0c0e0e4450d4e0d9c121d2c70487470d72098404384a91c7e00cc341884a9b73039c7e147af84321eba3c6c1970f191f7e07387de8e033b0c3804d7580f23e82656c42911a132ae0768d7498fb14447a5490d8d5232b22b5c03d0ad523f63938f3491f303846dc48f181c232aa476c0eb1de923160748ef2907f142c7064819835a2062113c757044d08b6089822c900b036c40248378ea2409a419c327073520c63528c7c8233) (ReplayFast.packedGroup 6 0xcb487384a903fa197487290e914e2297453a8a130aea381a874c5371a0e2a7a873c5850a0a13f420e809d08e215ba872cb0d167e2e645c68d1d13ed265635880a313294086358801f0146113c56a43b1a0420ec2871c71d0c2a425a860cb9f0aea2e327b5c161010643047df8f6b21a939e604080870176032473c50e1a1a60e6a86ed0dd21a942de0418029212d407607f8f10931302f44c4416782ce40724c4c0cf131215bc27e48cb8c2a083431e484d8b6a04944268451088242dc2bd90c121c21c9446550e1a1ae215486a50df8a8e152c517484d8b6a2132728c5290a56424a426c125109a354c85b8e5114ca400c53b8a45127e28b4847c54711ed422630586bb0d0139468478d5321be422472850df823a16cc2bd86b11de2141404e856f01a63cae2f98521211939463588ce10af6093c32e90b71aa6423c4828751023a0e0c86b8ee51e561cec53a89c914ee29c451686bb05d23942795c5b11e56051406883d11e014376066828691971d4446550db873a0e7c04290d2a1b3020c042839ea1af02ec06281df1cdd4356869803302c2425a869c333066a00ca801c751077e400c0c090cca007400c1fe50b78af6048c2d990c10b6a1c9419e83170e42425c0418877216d43361cf80852199068e77284d1034616c2868c3bf07f533ae67588389e5705740c281451e56141256acad50a09433e07a856ea11f0cb41e6839b219e0a1c30a908ea19f0f34196839b218e0b5c2d38986909b17b442650cd8ea20efc780839f21970b5c3a250c9883a00ca863c32d079a362c1b650c58e6a1d12861c39b105e1c826a9c7250d56354a860c7250666185439050bf849e18f285ec5470dd942ee0ea83fca17307f477583170675394e72983fca16f18543098adaa16b053413088c0a0fb41f419d50b3865a0f341ce50b184c242be19683cd073542b63378454a1571d2c854c3a507b9429e17490a58a8e1bca851c6b90ddd428617486eea1330a5c1a050938e9a1d0a844c6b113121c7430a841b212e135408680d30a3e42640b74fc3830205ba3d3c7a71f86424c3358a750cbe42227e1cfc321261e9c0b385b509a6106c8479046a11b05142d84aa39a0e2a8a83bc1c102f13f0e339816720ee059c42687a721261c9c3a78c9d0afa175c0a68b7b137e2c8c5dd8fc314151e9e33987a6867f080419f47a78f4e424c846509f93fe412c54f509d8c361c826c5cd8b0735426e2268506a133021c0918033081a0614283509787420e7416a8286a12b1c9c481c6ad1205424e0b38a578d5a295a848c71d0735423e19688fca10b150c27047a782ce1e9c83bc72720ee240a841c05308ad41de1df8d5a9f87023c2df4149838e05223d3c66b02ce21343d3857d0bae39047e19085210615f42eb814d206a41ae6b08a049f87059c58f884d137615f42eb814d206a2ed2720c14d131e28b481a8a6495731abc52b47a78d5e295c0b3c67302ce1e9c5cb46d595720a1a2e9c6af0ba5059e335867302ce1b543a78fdb0f4e29d45e08bc515623f0c5d547a78cd61d3c84786ad1c8241ac3a78fdb09521e9c35c9076a0d71d3c254906b14d9423e0b3908d84e21342844c6712111422e216842b165942265348a4114de32b451d4ab98c2a2ae2843c42d0b1d42164bf90671375420e83389dca103015422c507f847240b283ec317073541e60a6839e955300b4143416782ce1cd439b86ad1551356e39a874695531d1c1388743099e3d5420c85d7072a1c82533c32d1ab60ee41bb8d8b06c917ae1bb836482cf1d3c2f5816714ce12a483c8aa908ba41ee6b08a0a95531d3c7ed86cb155141e63d386b90e9e3f6c22e90779e5a41d63658aaa94cf0c443a786d509521d0c35c8f2d14cd3c361d28f0ca0e70c3c1fc5071829a40d2837caa520962812188c67314e90bf618882fca0db070c0df8934a0c7070c2df829307c1299e533860b20c541ae5748742a0d30134057506784023a1a825c2011a0d1396216853909ca0a548035049829a175a71dc7390e2e175a508c32d07720e7241ac04d0155059e339904b02ce38ec41a8a1114a226bc58690491719414e18c8b8ea093070c82e83e3062e0b84824833aa0971d3c3a39053209629d2832c2e10561418e33f905f8d721d0a829c167106a38ec829905f137626b482dc6071e4d414e41a81670e9e28447ed84a920be416c82990618d962a9282fc3051af541760e183a1073605341d285bf07c2022417082b2a0af0cf43888592a0a7415c58f90531609415e0e1903502fe0534044839f05660e9482b505b94da2914829c42d09ca414c6f9505981ea02aa82bc2e107c1414e0fe8089056941260fe82b0a08b106c31048358cd620d25c7c1fd06752a9e2c5816b0bad28461df8a1090f7022415b483584c212a43a78fdb08ba411441a8539208d20d636a9045106a21ec5c74835906a1b2c5534fdb879a1d1a43dc87b178138fe2098527099d38ee0b285d710f21c5c2c5841904f2240c26780c301a63b3405089809af7085c158484f881a213a5d0c1a1034a0e7a574c6b91e592b9e0d785b082cf12f40b3808715ce1d3c50883cf0e721c5c7ed887f1af6035a571c51f0add2b6e08e803295ab135428f850694b307043004a578e4e354a525c37506d528763a6874690ef002c4564683801621da0d1c0d30289059e0b38683014e)) (q (ReplayFast.packedGroup 6 0x1aec59086651605236659183df038e25e2413cd5d12c515e65898b251aba13945824577877e209a258c5df069b1ae43a541ff89e627dc5cb81ff20ce29420ffc8d3170e2e5c1a681ff079a0dc4531434d8ea20efc3a2883304071ae44ea41ff95260c9c3948b970c0e237446c89f7161a0d342b985790aee249c1d283ad075e20cc86182610e8a1a143a784b117323a6c3cb820303fe072479f492796122c321a6c9f7161a2a4c5cb8607124e2c241d28969203e071c1a6822d030a06041f18cf7052e34da493c9f7172e0c9c39481fd1dd6053475285cb16d6249c6ae8b9896130f7c0e38968904f20cc41381eb1dc52a8e5dd8b9f140a13945ba4a6792da27fc4928bac94a737a45cc4a278db20bfc491d0bb01ad16b6216842b165d13ce49184f30daa2a8c2d68b17124613cc36a85ad14ce2a845d88b9b0aea294c58485ad8e4616b449184f30daa2a84551892309e61b545138b731762234c5cd8f6b029a44543658a5e944f13cc36a89230e46289c2d68aa0944f13cc36a8923162a28045d8892117660ba44698b9b144e2a8e2da8b88944f15d45138a5394be0c647038663175d289e1ee83a5203e05343a68a039d2a1d1a491c4f31246280c5298a610402289c5338aa2962f05948664a539612289e36a8a2712424472513c92309e62c5c5018ba11771248e8908a271246234c27990cd1d2e05342ef85b70b6a294c4fc89e5224627ca529ca530b8e1c442ba833f1491294e5298b4116fe2e461008f3094c70cb46c5902c944f248c27989210b6a289c4f98f1b0b6e2792491c9231d0d289e8338a271742298a584c755064e0df487b834903023c7a557c0511b99139625784e49447151c30049fd8cee2cca4edc3a113ab098489a492789520ba414f80891d3637cc33e841f225a43d2492c2e91195248e0fe911292431ab422e44f38e461b543a685ad22421ce435684f3219a0efc74b814d02ca1ed42ef91270d7216dc2da8921124e248c5d18e4d1721248e491892513fa3c244fa4925840224944e3cb85138b10ac2ca4927924e27142a585ff036e394a4e2cb4312e7393459b49279e82248e49189e31e122782491c201124624962e387110675248e3658a8492431c8c39c86ad1242296c7848a4e92431ae47a08a331e1216d451848d78a964442279c67722421d3439187390d5a16b436a88d7138a13cc490892512461f844b949258e9a1f8449349238402341c8338aae9243248449289e72202248a492c2e9124a152c426492591962552490c5b51742271c2a588f712423c6c49249c793c239344f144f386721d34391873902ca44bc38f91170bb60e7c27983a5031206dc1ef49c591ae19dc36a88d3138a2c3c72685b5161127166b085b513b6443c4ea49c386761c3c31348d78b6a235a3f0c1c70fc217f246bc8d30cee44843a687230e721ab436a88d7144644dc4e18a6b147a448c52d49c39742271c4e18f1b13892e861748de9074a428c3da48d7a2520c9c5d0815d010644843a687230e720dfc1a4825503020614127866311ae424c2ef85f3026e035c08185350bf1235e356903f11ae1b9c3d7852521f6104427f512d8a6a13fa887c9d31e3627625d0d121222a44b419a910f222e2e840ef812f0096030c00f805309aa03fc27f511786660e4c88b5137946224c48808a4e944728845158a291e36288a89ac6070d0144ce3a687b5226314c43a3512b82ba020c4db912b117544be84b83a1003a00b471c857d025d44b68749096a257027427f49b78ab226da894c3cf0f6a0b5c4195127877e0c9c1be8833104e07ac1a44e9d82ca3a723f0c5df0fc21d1a892c4af09c1448e21588a4a2431b5488e511f838e248a88ec74d0e4619cc88dc6b70e71446621688a4a22f1ed416b8286a22b0c9c775911386fe1d82888c6ed221217e287bc32706fa43da887c189221b012c097510b81a615a2413c3bf1066441c14346d5904e1b52884c6b90bbe424a883c2d71b1d213617490f507ba1ae41d287b4904f0c9c4268827220b19bc2dd51038d7243d2880c54b11ed43fe2c2846b083943f629484d0904f0dfc41350fb8b0a1c8287cc3a5203d43de7758348a1eb0ba437850f3838e17f2878c5df074a2872877c54311ed43b62a386f0a1d71aec85050e9803a00b409745ad8e9a0cb41e690c7215e3f6c2d687b48dab19b446986d4a1cf1cd41ff50cd877e4332872c5830e41438e29484ce8dab19bc36a50d58bbe1d1a465c1c707c51b5646586d5109a291451f8a51116a297236ac6d5119643547268b4b16e243762138594a1ab213485cc6cb15251b56465884d217242cc857814d21aa1b542ef8f0916e2219c5a546d59fb6261c39a82d70da943565ba90c1173e3a945dd50b9970e2e5c5b584af216b42cc85a90ae9ed715d475246d58daa0a1c744c01d006211522d6c82f0b5a1c82460c4af1181354e3928e8891a717b446948cb8cde24143a88d53119628b453b8a3f14ca34744e448cb9ed6232c80a902121c61ac46a98e7921aa438c35890b90c79435621f90d4931310fc31e48cb8d62354c73c890502ca4084465843f13123dac86ac41f0e4a163c2b985750e4223948694f6b9aa62134482875121c9262638d871d0c2a183c7b590dd0e7e0e6a465c165204205343588d531cf224143a8884d0e4a262446590d50c26161431e8721062e) (q (ReplayFast.packedGroup 6 0x101c231517b85120a140fc8698a2f3044c40c51778c221a6a8bac5470bfd45ce367869aa2e31abc76e516f81ca01c28b6c6170f9d1e3e28d81e50f1d45ae25486989eff1a5426748f381c6072c7bf806e912b2254479516980ce018c8b3c5830bda16c244ac00b0b6e22528b2c74f0e89458e89a81fd04c20ac23e7c6a90f9d1f7e28687de99570b0465550d18ea2434280bc0a704e5212e35a884a99c31ac4670456b81be15aa47ac6a711e9204e3a688128f23036c3c84c0b80b6405a0cbc19718151e3e321878f11d50ece240803b00dd00160a387df08fe3b544048011000a0eca84cd09907c50bde18382f701ad45860298eef0255204e4098742a2bf011403a515d8dca1d128adc6b90dd9456602984549f2303fc7c851578e8a0b5c101839f022e05ba8aac2e907c121b636b886ca2a70fe48a8c2d11c01453e1e483c701ad34ce04d8d32a29b02040438504a297020c04385daa293349c21084fca28f05041b451458a2a17044065143a0e639628a0c71f06cd44fe07780aca27b06ac0c44ccd8182333289dc1a11e2d44e60c4810d1b5d44de029812ea25f00cc0b090daa25b161420e42f9856a0adc17c828c8eff099c3bf512b8896141a894c29107b938b604180850741233671688cd1bc144460439110a24f06cc1ce5123a0e64392890c1631ae1447616682d10d35445e05f910a91f300fc47c511583d60a2a889c1ab1e2d44462068032a21f0c2415b510385aa0a32863d0c7139143de20c84cc9b171c7c38e8d8a8a5b14b423b4e57864a1c82667cccf1cae11f472d415f82be175a108c11b042143be8398720a197102c84f50c7943e099c53a50b7823600ca84fc329065600ca839c32f20e541ee2d18720a0e70cc4019506f8a4615a2835c5430c01417e2a184e6a007161c19887208973170425c4f1f821e3962783c7311cd535c62c585d690f3050c2d8484f8c221aa413e869b109e059443c8741073d213e6b8884e9487290c2a18a3c9ae31aa413e80a7042e0ad2427c27d0c221aa434f869b0a56213c2664bc9804e2f226b6c4eb0e71324e6b88c9308fe35b274ac2611d293c0e0b285da9d2b12a43424e8b941208045384e5384660da26c5c41d21a534de26c8db899ef23941a449d5885a27525e4c019025d2ee67d38554976328341008a76975f090c1b44b7f86fa0fea574c3d102ba0e724eac42b16611b5621686d4924f353459046d588562ca2279c6bb13a9080e1e790cb0735052610186d5029213cc5da433f8b6211bc2dd4149a0061b5410184f302921c9c58f89750b6623dc5ac854b21de2f0c6ae8b76840713cc1018927064e29945028317067d080e574820309e641ea574c203124e0c9c2798a74944f10f478141a3a1fa068a501c75705fe0ffa101c2031406249c18b833f09e6052441c8751077e433474b8d8f010605742f986b9144e28342d98f4113d9080e5018927064e13cc4e48859077e433474b8d8f02ba17cc35c89d50405280e4938317067a249c46983270e3213cc4e48a2d127e29740e383df074a0f8c1748a771aba1d3c5228745095e2ba2493c927140613cc8354b2f8e422c5e30c8e8a924f280c279892714c92ac61ba8a678eae41ca501c14914ce1c9c2bd8a0294cf05242bd872709e6249c5588a669613177c82f4ab18af61c9c1a0820113ba24a40e38f07074a430c3a58aa38bbe17f2533c9c9145a24fc0e383df074a0f8c86182e90e8a1d3c53b4a03877e430c6c749db879a298a493c12502912396105821900651c4e0fe8ee28aef1ab428344e58b0a35f2258c4150b6105260a484f30daa2e4c36a84f311a639345d241679f4e15420a4c8d3029213cc5cf90c102ce13cc5dd860709ca2994303906f216612c485744e5a03e20cc258c14d04c2171c258868082cf052427983cd02ce07fe8378a6482cf05242798b8d11a613cc1df8b190e520e945028aa31bd235745de414983fe234c27981491c9a27fa0a4c167029207fa101c75110aa289c53b41499c9a13cc469820309ca2c4c4ed90c712da04d40a444e591a62eac47488e5219a1d4474b8d8f02ba17cc35c8a2713aa2eb20b3c4f311a607fc10183cd02ce272450589ff139a181c2ba87130e562824332912313d9059e1e684f311a607fc10189db124e0f3446983a5077e0f441e78577140613944138d5d0d5a1c6485b90671e3639cc42a8a3f083e26dc0b38f110be622ea501ca7720962aca4edd09f14b915de7268576924f29d48258ab0904f29148258a908aef37a45894203864e15dc10145798fca1dba101c8d309e615e480f8833104e05344ff82030e96177c78442038406282a413c5791066098480f814d09e6234c413892717562f242ba874f1405249e46991350d721d2c3a285df0e9e3c245d64827a03e0534469882716462eac2ba85c70f2e177c2fb91030e95209e49386e91066098480f814d11a644d435c874b0bbe3c2453345798e52234c279857913fe209c5068d5d223227ba413c57909e6282c46989ff1e3627b441c83cf07a20c9c85b91191ce627bc20f89b7104e199450486bb13b6053429b84a909fa44ac39a88d98be61d0a413c327216e0f441e789b70e52234c35c903f13b6061427f457989e60e9439488d90af239cc21683df1bd2071c413897a8af3234c3948579124f249c4eace870dde0a4489a49279e36) (ReplayFast.packedGroup 6 0x4abe936850d20214ab60258188a5570fc48be41dd817603140ee52a984ce42224c6c11113194a9e1bf8d34a54b1abc3dd52a391de087c93d52a1821a05ba82cc04b20b1342e6ea84dd1a154a7e078929d809602aa94dc729213e1c8294cc6cf22c93e9634f82b50a563e9242dc6a710b54a5e018828505160b5c6a852958c3e45fa921c6af24854a4e354827d056901ce3698072a52301448c3528f84c20e2a946c21323914a2e35a82b69f330c948c3836f1f320fe2944c5f510f14a1e017801f02514a165068a050a8e27ba6ffc0870a5237fa941c73507f145068a085b0a50306b478b51f78c2e184433c45eb8eaa47dc2f54f2380f20aec1498f22a4ff040475d527d8d761bb293dc6b30c7949e63ab8e76a4ef1ae48bb52758d5209f434f517f898a25127e1c6a70d6a05227a6c4fd0a0a1fae07a80a88f3706840868fc28eeb143c0cf87fe896704348bf400f808a003a0abc50f01c2136c2e081570f363d343f5877509660024049453b81d614ea939c081014644ba938c4bf0d4e0f922f3c5f70bcd49be293853ea48f00ec24092469dfb1be477e526d88fe491a232c50d08f61192935c0d900e149a6308863ca4cf193429f8df90dce19e420b86a50c79220607f86fb0a4a2202244c40b0911499635482b6a4c7064c70e4d6f90d235ba930c695238908ae1a8822aa4bf3d9c8be525d873a0a3232ac6550e41496e349872086a7064c1a952598a220b2c7b452578aa2135c24c92558b7a178a929c47b0da13fbe1a88feea4a3104c6fc46ff8dfe15ba927ce39051949360738fdea497142c20284b4a493105423b43538a1e0d4a177c6eb05dd06460c882bf0ffd360e71a8d82a48f039c03852458a36119a244c4891bf1490e3568d04a4830d24028812aa47f15ec8f5523d8d5e0c149034f7b8b421c826a4cc35185e137c5f64cfd81c63dea67cccf9052a0a4467e4cf999f20a4c6a4523b97ae0f6c5ed52398e9e473237ac6f519a548de39385baa46b173c5df523380aa116a918c04b026113de02787250e4e13da917c053026113de20684f69ff73fec15a4fa79f4e154a8f6c04f23d948b60b4901ea4570e840d5839aa45343dc26692170e41489e39083930d3d48960fe890ca447045c0b6522181f6457a762c60b1d89487e0e18f0e9d07021c04280dc9a331ac490f486f84ce21ba681c081010a3a0a437c08701020214041808f1a32340c257814f10dd487e225914c90531acc414521d877e436265ec081010a32f27fdc01900523fea660c3e71981486e040808520513fee18282249f5b00dc7fd91c684c732bc1314dbd810e02147d64d5f83fa0aba658cdbd028e357a642c1c307c5320e3588e79088a4532640cc83196232041488c8499630a4c14a8cb099e7031c062807707ad330e0428083198511a6203851308d13306042808306ea0e7c7604caf810a020c6794c83990632bc14b8cc0a433349c2108502a42f00c40178336a137027c35a82b5056e09e4080909b00654856909827921c1484e019816b21b5484604280870161211e3598451108d483e13e890d241b0ad4905c0f30155482630a820f19c1481e10982b0a40b25c42a38962a3ff47fc528520388fe30c2900ce8f00ed47fe2168a44a3fb17cc76fcedf0e8547ee07380e518b5248e17b8922a3f303b417651f7848a0fe28fac1e520270af480951f384a62f6227bc4f108b5117e27b845ea3e308fc12f43b381ce0eca8f7c4db1b7109c62f98270a3db1c943938fc4876324fc1008974845f0b1c1a883b1045d47ae2d885b31f6547a635486170d35479e71e9151106d47960d38e96a2a70efc8998a1d0f6a1d448a990d0a3c7185c36d869aa0cb0e9c74f83dd04c241928f0c09b056d458e1709162a3bf3c7c01951dd8ea20f1436651db877e0fe275ec5db1d7a1752470c6b911c1476633285ba9d1b19ec25784d31d19475e13c83a0a073007481c51d5809602ba8e9c6db106d474607b81d8a287450c01951518a6245428e7c6db212522f626288bca39b17d43a35127835a449a8e5c58321ed350e0ca818d0332350a647c195031a323a674c0e50576079c01c829105da33a410241cf8bee073a89fc73109363f723c0c05901ca0aec3c04803806200a4011801d21c1182684988030f69010e021913e840f1aa413e839f07361c7408b88190d3d004e14b801300121eac3b8875d0ad6081c30484230c4935c60868d70a3930dc405a51c781b601c2898d1310dcd471616b828ca3871d448a78746a383240441e820110b146fe01c806e8f8b1e8c3e251bd805a04a28ddc037012146e678f8128a36f041c0ab51b59c720a1200ac1ab072e00528d9c18f028e23ca628ce3918a13cee15f8f3aa36300dc03751af811e24a28d6c031005e0cdc71a51ab9c260d4473051a98fae1de28d3c6771f8146966c5839aa347011409751a181ee077a8cfc40d21c545de3529176a33b1cd4158519b9f82097a8ccc6af0561465e26285da9f9f03947e78070a32b08b42d851938e36175c2ed841b21c546463a185ed231f14a4266518d8d4e2b4a8c5c261069d462610d918786de02d28b1c60722c6189a8c2c30923071d5c1fe518180aa4442695c4ed1a550ab62f682ac85030a0413a81489fff03b47ff517f830a05ba7efc0591fbd1f2607682ef0aa61fdc3e442d3810a0b4c06b517d8a26)))) (q (q (ReplayFast.packedGroup 6 0x33ac6514025913616dc431881f019602f40ef912910e20b2434180cf019a018c01283af027234f46a287410e7a0f5c12c867522d2367c94f8d3b0dce33ac2669274a253226c450c021002e16cc095489b801622b439882c890e3002c3318665115920761d391291d3d1d7635d83108c4b029c94542c98c4a0b2440f46258eba008400b8625025d1d76312872905921a0c46d875d068a225487985df1b3e1c842b985908ebb20741648683019a032c0318061016a1d8443183d710e20e9c3ae46258b660b2443b460580c6018437a42c98cc619b4339874d0cee1c8c06680bd00ca018400588a111361814444825f062a189475485b5059122260fe8d4c85932224164888c91071abc73b468391061a0a9b1c6170db6195a9b0c7350d31220e33b88829ea307547a8535f8e3e162c14183a0a6bb1c841cc91b4a5970efc86c92caa6b7453c520535996aa39144f353578d321a7c16b91b4a6ab0b5497d535381aa4d0a9a8c3a514814d3e35d933da67a1bb29a6c4a50b614d2e1ea9238a5834b048a79164a69305241e69298a68f136c40253458e660ffa293c527239534361488d0ca68721a41eb45cd8b9a14a487b4f258bee3c929a0c42d09cd450e87d91429b0f1c842c5c58b0b1200ca6a1cab3164a0e9c5784135826a063c6a1819d1b0d155e28886eb0aad4cfe07e83eb06294036806922f0c79488e308932899372c044d481c316a10b0e0f482c304dd32366478c9b031e3232814c27d20513dfe2958f7e90a302144284de380f6378a7a1c07b1e853c9628580eb24c63c926f5c1ab072a488a6f2c0bf01a615ba688cde51a220a4c6f5533d89b219fa99dc3bf0735477e030804523bd4ce61008f88a66f0d8c96c53358afa162c0955333835e0512998c74522a21d1a997c0c101a2076276bced71fc94cb603e82bb1ed1432e080856e9fe720347f9917c9fdb1d447f6436f9c7a0f141b790caa65709f48bb5329842e49ea993c52b099d4c961e9915ca6473e744cc53218cda2e6a98fc54b24f94c7621588d0a637374423b4d5f8112357a7aec56b1eba1ea298cc6db07c94c5e20192aea62b06948e65313a0e600cc30f88fca6231b6c33c530d8c064c32987c60f24f54c3620f927aa617107c0fe927aa61314ac266530781020aba1c3c387055d3f4602a86391fa10826104821500651f1607482ed0f8a0742981c6490a7d3bfe9118eff02d94c069819300858f09140f882ae858b0b1c1628e04a07b2ef481e89c0a60b24644cd81c713454c0e7aa85d4a603160c2f690150e8e1c840d59222a5ff38c4154c5a7055222fa471c5830bda210c80a88e3055216c471886db1c7d4bf63678842a5f71c6438f924e9ba317cc6e852f98db63762977c86925de1d2a5b6c54b0a8a2db2977c0d301aa0324869907307ad3c0686c8f008efb185c3be529f9bbe4be2929c10b256508ae163822a99fb063c67e478180fa1e02910c1a703bd3ffe2888ffe901b144c40651dd89b2492a102c1010409471e2869252a3631ad473b519986ea47728b9c0db2361455e1849198a21f00dc8e34d2b8a3e34aa883c6a322e50b4e03282d29e171abc88744a3830e4a7a0d4c4a3244105ce0d4817288bf03d422f4e57879e455a0cbc05f032d0be635782f894eb0f1c8834a738e52395a430c09910c129be0288f0a94d304ec3a54a61852646ea51dc5d11d9128ae16b86950f1512b60cf84ac837706ec738493b8246047458b431194ea19dc51d8a61062228ac5348a730a9624ea534c66d14d219dc51d865f14de18149778624a5f33aa40a452f7829a4052584c54b0dda2c242fc52f586ea2902188c31114e94b361868a4d83aa0ffa520c75125990c4633b87550e460c4451d85b5149a1654977876714d10c461888a7314c2290453a92f525e2424a97aca4114c20c44539854725e7177c2fc52f18d7242f2773c7251dcd4bbe21585b514994bb61e283f8a5d71cc46e2423b847607ea82ad0b3065a0f3482a4dc78d6a1eea6b4c60f19c1292e11c8a4a9a4b1c94692493b8c02071c49d4cdb8d660c046bd4cb1840235323aeccb119a11bfe6e38d69028e336a18ec6b1098210fc28242058a4a1bfa009c1e500ba0a5c01e80790f56004c3ae875b040a0c7419e52e9835e0d8c79952e78be21b7c43452e58bde057a3bec6db07ca1a84354877c9a8f045419b4cfb8b3a355a67ccd4719f233ea971d21708294b8614181faa5bf014c2ce8eef025d4b766d88d4f028e32da96dc25f25b30b6411f52d786e602d296ac1bf1e1d4b4e3968738a5a3053c81952cf8c0a3c9a7ccc3c51f314b36865874687c30f8487885fca5970efc8658e96a4d31a94934528f9b1e1a6c1d2928ea3b71d448ed52c98bda160c63651a9807e10d48d48092a30745fc38d919685ff0bfc8c140dd82b203725b4cddd1bda0d446a545ad8b5a2cf42148b68a58f0c341ff52c58942159a864c1230b3a4322002c50d00091bf60c781cc8def1bf437b8738a5874a1c3108efb003a04a2960d14f247221b25bfc75516fd4afe3718742a1971d441fd83f922a21d12673c0672195339667384db19c9355e029898b08b1351e0448cf91a8e0a5c6ab52bd81120a4c46652bb803a00b409552b98242046c58b52b780a61b0295ac3471b5d40168028746a5673edc8e68144a563147c26652ab88fa4aaa6ddc5151b75) (ReplayFast.packedGroup 6 0xf249ad82f71499001e003815102062ccc36a834e82070544081815320b62cf42578f2d0d7609a63318b3882a7054400381031676422c468866316b50546003810306de2cdc5aa8b43095e15d45ab889d11321d347528eb102a2054c2ef90930d72018433f826b04d22d3430688010bc21914852842f01be3cfa1f2c5471ce90dbe5648ac520b62afa081c10316610a7e005836e8207001c14f8b33157e223c59d8b3d11162cdc25783e515ea14e479682670d72278443485df0b92053c4d0800b0ea222444348d8f0bea17cc2b382f7229e075404d83ff04ba040a1f2c4af1ce614e47968423086209ac13486b90d7a0f942a48ea50b921c442ef8a1b071915260a881531e7d0f962a482eb0de50d3e7398b46853f001c14f842d1ce62d8214fce4d1685001e2e1834f000e1df435083e50d162bd459b8b39029a020c1c0800b1a9a07f414f935107191a2e1f28b37000e0d3c3be8b39167a2ccc350874d029a22344f0868b21421c4435c884d0e890f96003834f0efa0f94216871522320f96003834f029a2d0c5ab8f09114a177c29b83e5212521361d2838c8d43001c1a7877d0d422af23bec723239e185c08c81ad1b221c821a7cb3f000e19e45a5814d0db6185c78485df0a6e032c2549360853f0c5c18d83491461001e1a78573000e0a7a345c8d1109a13644314007869e1df43a68895000e1c5c345859f21251a8656286a1157d1df61a7871b0cf21b6c44d93190efa1cd432b85ab0195226e38d90f70932173406a80d30cae1d2c11c9342912b43dc2e68c9690ef06bc802471591a22d121a7c34f095216ec391874d0cc61c545948b270aea1ce434490930bbe1712431d0a12212171238ac00b1ca2133420d874d0e46021c38a8b3d111a278439c86890f6a424c1d285df10c62bd441b914f24520df41868b3507fe151c0db85fe90c737a459e47159c9a1c545a146a1a59e2b1a1a7c34f10ee001c2e1cb29164e15d414fc591164d001e438874d111a218c438867b12e6446455f8b3d13c20a7c57a800b167222446a681fd04020e04518834906de0c5c1948a4115060e9496c872b071a001c2e18f56853f21c459c82e9109a234426f829f214207f410086b914621a841bf871d0691223639180bc90fb23445634877869e19e4438c6170db61a821a7c34f10e21c8c3a687b50d171a2c39c4871869e19e436d90c52631218e5a18b330e2b2d1436a88d087cb13648ad434f84c20e941f287150e461d3462886a91cee4c641a78b29157a285c517434f90c62d0c1a78b3290c7218c1a78abf142e28c21a7c42d11a22b1c1a78a3890c72b1450b8a368e2b0b5438a828503ee19e484e873726311c5635487150d521ce439e91f70d310f9616a83e50e6e1aa48da43e585aa0f94142917b03ee1b6c92d87230cf10f961f288398e464b4a1f2c3e50e2b1c54988869887cb09ec1d282610e721cf434c83e50c3a218c41c89a1134a267c96789a690c728fc1a78acc90730214011481f8c221c9442d86f91bbd026604c8502902309f484892748f1f447407983148dff1bfc1cb91968dff1a9c26287410d39005663688bd0e3613148bf80150bb1181659f89d516b1153e3a792fc8a030564390438b866a0c9c09443518386254a0acc00b02b109ce36d916c82bf002c67b41378016082c472861d1b0d033e30e918e819b098493b40cb8db61d0a05ec6a90e71019e3a6815f2009019613c80a700ca103c20c827280cb002c088803280c7002c43e899304f2162a030c7470e860e9435c838b0e1e1a02012c39702e1008e0058121216d005e6728c868017008c00b806700c616d409b85df0b6215cc00585911119008e2db8016804311f47114017802e126c43b40179022096440880170042207c1278025019e204418083d9019a0194031806100461d846a58ddd19660a140a38de11b560fac0c08ded16d23ec46c44021802e00940fe80cb0046033440883010ec20a140108e7f07d6019403088770942461c23c806710c6153c8d5850106a232dc70b80bd1c21153e40880250602018c6ac8cff052a20e2280ccd11cbe02f47324021804a005c0fe8ee30a9e01940308877103e11e4031860500424b743c78d628043018401080630dfd008601287411951005e00b8501004204ba280c5b310ed033e4088025061e033c438837b103e24444508501115a2254865854b1fc121c600b80210251215620184348f1f100c3c7481190ee0094408885510e20dd4365886290e30194030825f0cde19940fe88ff1a9a241a408c66f0cca23fc483802506f60194030888904bd1f7635687ba8d071d441ff46418bbe1ae4434454f80ce018c3ed43af9a5e05221d6c6ad24f10b2623e8dd284533d243b1916e8273143423140bd80764c5a02bc5bd0999009644d85b310e2226c01285b7120d009644d85b7004a1a0c40f81c71129009644a889b0b6e236c30080cb017a077c341889b0592002c033806500c6018402b8021002e16dc40f8811004a36cc69c8ca10a1a04bc073837110c604e43ee83ad07bd009644d85b7019602f40ef86830592019c0318021002e009469f812f06e2218c1a883de804b226c2db82c90042005c321864119224ad4097837110c608a4012850d113616dc40880cb017a077c89482c90016018402b82590cde19d447f89111e4e153c46387dd0c4a)) (q (ReplayFast.packedGroup 6 0x4a6a17fc00b05fd01ce0058072933f002c960499b801649ca4c9c00b1eb125f60058d8292e7002c8c049238016248a48fc00b2429244600590ee920f002c90948ef801623ba47fc00b213523d60058e5c91cb002c8f348e18016470a304c00b0c11236e00590e0918f002c8d248bd8016453a45dc00b1f2121b6005886c915b002c8a848a9801644ba453c00b1b15228e0058ada9143002c888489f8016448a108c00b04212276005909e9137002c8394899801626da44ac00b1405224600588e4911f002c869488d8016436a445c00b1a2d220e0058ff090ff002c700487d8016368a431c00b11752136005887e892b002c24a448f8016123a1f7c00b07dd1ebe00587ae8f27002c3c940d78016035a019c00b006516060058580905f014c22c47cf8e9e220a2f0c67307c1170e3a786cf04fa033c3a143e1800e0f8459e85e1167e268457a89510b8604b22f0cb35167a001c59f87230e9a4a7c2f08b2682a739cc743841f03fa054a3bec3a5062e40ba2e1c327037e1e5c95389e08b5b0c9c1e68d3087c30f8457c85ad1336252c0e085910bfa15cc2ba85df15ee41240bc45ad87c22c04135800715f21c8c3a6929f0bc22bca1f0c5c3025a170c135800707c22d5c4d48b51193616b4193874d0e4640d42fe8591029a177c2b983a121261c848d8882e87c309ac003877d07c21f3c4a98845123d1f3e0df879702f227940a690f91e091df62e1826b000e4c141f0879712f91c0619383d1224e28722e1c26b0e9a1c8c003929f0b8616b41358723000e1d3494f85c30e021f3c42688d30ef9213651789df0402412c74d90b115011f3e380826b0e46001c3a6929f0b861f3c7d08a2e8f9f001c96787cf1f42416c18847cf84fa09cc8578a8b0d9628e23bec42d0bc222945a0470184d61c8c003832707c20524345800b195e0dfc3d787608d17187487d45c38e46001c3a6929f16ae2d34595854711ee25522b8c42d129d0f8619392a684d72c0c1358b531356070c0bc8e4d029a0e3e80a8b4a871b070c193879713da1ad482e827d04c244d45b0426b800e234c135437382b21f3a173c1c31445001e00380678ce616ea003c00b0d16001c1c68067231a0e043808a41078e0f143a685830bda0d5442190150dce19348ca4067871a135c345874d0e460dcc0338571114e228c5808b51193626a475489eb0c020f842fe82e705c6177c2878a1d1fc60e940cc9063071d15c61c6868b0e9a1c8c003857115f63aa44e9866315fa13cc9648afe8ae31a2c3a680070b86001c345838d00ce1df4431884d12fa070c6cb85fd0a6a177c84988130cc627a4468841f0ae20d5437348638e9a170c4f2484d969a26944f381c305d20f82422c2e919091df61c6842f0d15019e003868b071a1d3439185830bda4b241aa884300ce204c50e86e70c9a191c9a6438d800e17b41c6868b000e1df42c190930e9a1c8c980477d8b0628741e48e3d212644841568ad3028a1a2436ace3f0b610e3636a838d167a16b62d68594871b001c2f6868b21261ae41c68b27217a2cd21c6c6d5071a2bcc38ac42d0b290e3600383730d161b5450e83a51bd20e344ef80070b060dcc345838d21261ae43a687230baa1ce425486a91e5a2cb21c6ca1d074a10b42c785730e2241241c646d58d16001c2f68b2b16ae424c35c90bd16991a2e1b9800716b21a2c2f68b3f0b064b2480a85d516c2053425486070cfe1ae43a583a5071a1a8638885908d172d8c0038b310c0a2d4c400842389520ab21b9c3730ce62b321b9cacd158a001c56584230d162af41b98a150d42273c10090670c562b2420f857111ea4b9c86746a18d6a2b4a1b9c68b157a1d3473b91b10d4e0dca345cac30bc3217c88490bc88472b2c5668abf000e2ad42118fa1142a1d348d889cf0b8721148504423958a2b3455f8abd085a198c43e436f8bda38f2003c4230ce6001a16ac28d238a0b543a242698d5a1d3c73b4007800e108c134836f157e2cdc2e18a31085e4ce44f045c3801622441be829f14822a0c1d2831f085e2784722918d16750dbe1348423000e0dbc5ab8acb085e27ac2e193391479170e0058acb085e27ac454874d06fa3e645208a8d074a0c7c8c68e4516bd0dbe1b78007084609a42f085c30d163934519933913c51a2e005889f070229041e2868a8b87001c211826906de17843a68f9900ee1a843a68e4d13c61b542e18b468dab181c13386810d76198c5a246a180160df4520874d1f321a2e544831f074a46349ac45e1958a46341b9cac9139e13cc3318ac686df001c217842284d3108c3a68723000e0dbc59e8b3706e628c475489e1040235341344373800e1d348d889e117422bd21b7c423000e17841b9842f1c9a2d0c5a48af71466278c10090a120ce1ae45a386a706dd18364e98d61144110be3a687231d510dce2178e4d16862d2457b89e306e62a141d38de886e71d3419283731cee0d2435381fd1d0e2d1a217c3390e9a0a3c726842e8bc3393456045c980160f1497a45c38d4e39da2a4c8e11c8910c63a88ea8885f278c8d88a32884709ac59f436f9d36189c13086030d350d3e35a80a705690bde8b186ee84d739345a541538866405c312810115c5054616a917b112a3142003c1510ce6001a067cc9f019e441a0a8cb31167e001c3308b59085a23445ae4007800e170a081c00b1482) (q (ReplayFast.packedGroup 6 0x28ce8bd869c8afb15f475e49e58b021c820dac14303691596393857d0e4115762ae856501ad277e13c82b0934b012c15b48af824e22ba4d1cd67028e3362491ce3d0a6220da467c89b228e04a2457c11f006522ae1e688ce8dcb14c449146e38dca1b8c06b47d38246228a3e8c3b906ea41fa3c2c2bf0ee90bae1e682eb20a90f0e1e180d68efb0c9c771820b04321834394898d0f0a269c4d28617023e1df23c2c98d0e411e0e2c289a68efb0c9c77182191dd61bde086812a8c1b0c9c1bd8d348b5b185c47e43e1a50e438a1d7c32d035a0e721c7d04d06d905f67ed85a70b5905460e1808f811e05fa081c4151da5033e3a786cf0d46033c94c4007820619cc081874f000e05441c783bf212a2cc41f089ed075e26ac0479299219a05340be438f87c227b45668b5902a2040c3a780070e4e1f746978b3116c20e3c3068a8e871f099c18f8391029a3ab41c7460d820620dc1e2874f000e1c9c37b8f9a8bd328fc7c48acc82a305444ac45e1a54a0ebe39383ae87c3040c3a792a5000d0546081800702a20f845818b530bc228fc7ad90350efa0cf22f0c1bf0e4e0c9c2bd8ab907be0e94861916487c3054458181bf02ea040c3a7800707c22b347878b4a87c31f7447143a984ce44d20a8c151000e040c1d4874f254a18341f08d61147d0f863f089e48753040c3a78afb0fc22d320a8c007024a26aa067c151019d040e00385b5020507161c08a0282072d640e28103147e1b2c1a08a8f2332277a081c3a902062b340e288b1053e2a3c1f083a506f6071445889d487c340cc0a6814f071d040e0e2810307c10ede8988744871b15ec4d341c5800e07142da8b0285d704dc53141c585d61f4c0e28103071a17842f48953037e0f7c1d287970f6a28744f286b9040e2d3c89a8261215e20cc54386cb14690e360e281030f0907161d487d305d62d8c1c288af115625645a981bf1b2e3c4c5118f05038a0f8c2a086eb033e2cc415f838d0f0628fc3e886cb076d1f4e51b8b5885d7001c2da82ea8bc3326c2f08b508bd3070c2f4478593464c142f4c5fd21e20f7a1d4c10313550bae5668b03020626ac45788ab16c625645a981bf1e0a17f46428d9707560ea417585410f0a1f4c90f85e8946317b497f48a785ea0c0c06b4689959a2c0c1d38a8e83071c9c390903f0b2e13f20a9c6db0e95040e0a98103000e1c9c3a8929f02a6040c1df90d9000e1c9c3a8873903061adc08e81230b3a16640ac83bf21b21d4474b87450e421a242d288a6942f17cc06b41838206054c0c182a786023fb20c1c153000e1c9c3a887390206060c1df90d903aa074c74b8d8f14060fac4288253055d060e1df82ab054e3fb40c1839e820728dc08149e38b823fca1f5c75107d6278a09fc13f091f123c26d84d91a3d123e73484df1a41005e00b8c8b09b2137c644413f9a4639d426e8e6a8207001c2bd848f000e054c09f81890206049408e81230e4e1d442189025149a17b442183551c7a1d1c11683c724ce16c24f0c3c519e622f209fc00702a6040c09f90150e4e04940ea848f023a1d4439c86a70b3a27842f987b709fe021c7649037142a0dd490b448f800e054c081857b0e4e1d4404e84311f2606140408125023a27842fa85f3091e22f43a282d107f927863a88e3d0e8e28cc1e48f32835f17cc95f410382a6001c39387510e72040c35b811d024a048c2bd8a17035e1d444588a4d02b2062439081d503a627843a387450be61b8406b49e1878a22f490b85f30dbe278250bc57b0246049408e87270ea21ce40408185094602b46b28159202a030406183fd07fe1c848da83c51f6e485c6ec92f90e8247aa0d7c2ad0d12210a081c007142e054c39387510e721aa4081857d1d8617b415688431c7a06bc9934103800e15ec50b815314620c040814a4da226473478b4103800e04740a987510206062451ed11307f9040e0a9919902a6074c0ea8007023a1d443938f33146617cc51e88b1020528f60a981d303aa001c08e87271d82035c53a82af03fa279c90b90fb0c06189c5ac4a338ea216c46e88dc91ef6238401483369463001c0a987270ea21ce404084a301360aac1fe83ff1f6e47f445e4153800e16d45b18b0302a625645a9892513d9054e5198b59147a42bc13e8a3102a62d8251eca3d14831b2c5474a3d800e049451f4a39a35a115a135c74d2126204c1359004946728cc51bc5b5000d28ce50b80070e4e15ec5ac8a31023a16745198a3f1ac227b2519c0a70866405c6f2851f1ef215bc86581890182189442e8f171d964b241464a3196062d8c4ac8b31211e2d4a4efc9df147d28be168874a835f048c08e8727242e10542d889a70d163ccc06880d3035e2886373874a943703e403a4a17824a001a4efc20113d909ae06986e6800f001c13583bf21b216ec1c089de933f09c44cf43e1877e0dec1f091db21a248b418681d887c30efc80f837b0f364342135c3e10ce609ac59f45e18bfa43c4782426b8bc209aa005c00b26bd21460058850942b002c9ad458b8016162a501c00b259527ae005914293d3002c98949e7801629ba4f1c00b26610826005820893c3002c97749df8016454a49dc00b127527560058a4085fb002c17e40dd801603724e9c00b2191273e00592a2936f002c6ff498d801626324d4c00b162d269e0058b2e934b002c95c49a18016) (ReplayFast.packedGroup 6 0xa7c1bd857b061a0bec131824f0cf21d841a48d3f024e1c74934889d225a068c26382a901ae17bc8054e5d9cba098c23a85bb157b368c55e88fc9cbb0a7c72e856706f61974740c453192939761bd829f0ace167432e8c949c53086c33c4e1f9c3e16ea713cedb0d05388e4ea889d06564ccc72e4e1f853e0dec7118329068a097c71392d91c3e08fa713c29f1c460dec0938263113a159c32e8475000e16740dd4e23823e049c1318f19071a19e214fc673061e0a7a673c05319cd324e900899e853f1d5c1bd83f907fe06940ec80bb053e324a5aace231c522d547134c939cd216ec2bd875706f60fe43948e8103e6324a740c37b0eae0fe42dd83ff034a15ec0ec80bb1db63ddc394866b04be001c76588af037639f61a2841496af00ec5ab41a3834600bc2694e698b3a458272ac6491ef533765d28e4d1725258666e896108fa12047424cdd9d02337423f8e7c93c306bc4f04e379cb21e0c0194df59a4e3ecc4184d11890211fc72a4ce999023444240847f1caa38dc6748df49a23320466785af19d23442732c02f08b1397659c84750e82402a72bc149050620ca6c3c505013a15ba671c5210add337e5b18b310a8e2d4a405d1171015255e3ee8456929f255c4a7854712a525be2bf88ae92c3337c23d8ce292bb25844b7854512b933166c38cb69927198496c454d992633142a64e31995e01da64ac1bb000d15362a68c949c3f4cbc1fb49618a86152c4b04e0188b237fe017812a9bdb49347ef80db1a4537863aa86630cf9361e709847f1c2d360e16b828499eb1a6c34e808702b10df61be875507fd332e0298ab4998f360c6e24cb99c96392423e8cc68043008465c4cbf805e007c0954cbb8a42432a65cccbf197211ec65d40218042120423f8e1e804300847134cc9999211ec6654cef81c60742662c48108fa35da33ed2db07f114f667a8cef0cfa3312054cf93258e02a20ddc1bb1b0e14f466c4dd983ca004c8094dc98eaa0df45bf8a1d07f203f43af4db38e3a10726d1c6190c3622ba6cfc26713ed36264dd8aeb15564b445d24b278ea22c9c6c44d8b8a862df26c4d0cb209e0ffa6c3cfd908f6334a6c1c4811b7d35ee07f856c9ac70d2402881e09ab30b443734d459d7615bc44093529a7f18e455f83489a7b3b6c8274d018b3a340210fcd01043e1832320cf410c823c5269dc54b14b134e64778d31913623f2579cd1915e526a66be89a912213486312834f059a493a0b1c2ad202a13040b1803295f3234c57c42d985b2347e16d87449a2f05948c94cff810a020415a4cf78d5e02140408ffb056533ce1708d7a997b32f442691e101ad33ae8e28ba10e890bf617e870a99cb0ccc13c8cd1874248ac95049df80620c1410486af13bd32a630788fc99473384650c12315e5327e21988a11ee10c2e35780c106164bec1584c9d88062d5a64dc74f21a9325e541812a99231d3c64e4a178bea285a645c3050d5e32221d1d25d0745245e836891699130ac415b80b9233529866708d1915190f2e6e88dc8875f0f2c1d7477d995e1df24f0c3bf13c105f63a6817c80c73ce4031455781da155a2f3c0db14c1166e28785e6839f03ac0e7400581c60012088c59b022100960d58024990f1d447cc4c6d859e4cfa628c0ff24412e861c9935493a716644e945eb9f4a1a6a1bbc3770bd523fe05d88fe96d316f47464791806e1e425afc0df1e45231e86c88c696b7034472b4b59884e42125abc47f255d2d5601d92aa96a30b8495e4b4f8b063af20c8c0e9032114ee0c9853a8bcf064c2f341578332055a483d0d9120d2d36354920e839f064c0e7422f833608ba4e7c265139d247e86c891e91b7436446d421184222b1a4c2c34f1d2a405a48bc91713092cf62a28ea08c1b014c3c340ab8c1a0c041bd82130cca0b1c3c3837b024e18341808b3d01552d2635a809f206111be23785ba968f007c5a2c0a500a62b52531c12707190b1e0258045058e097a055c30106f6084c092812714c60b1c0f880ab01e2439c9034b398e3a2ce444e4b438d6a084c69a832916861e1c0528b41856e2d0415a4b43869e18945a0c2f505192cf61098ebf03e2298e69a821304be3f0403a808d01824bea2bec57d099e034c0998a6288b7014c22d495b885610a44ad4b3b8e4238d42cd915893cb26a44f24b3988ea195a59bc5dd0b06269a448c32506e208e41b48729028213944484b338ade13fa45fc3270e524ada389c6030e3a1c4c313486387a20f3c431446f88de160c45f4b2f9b1e2cb62f988bc96570efc1db4b17846a2c5a594c5ed15912c9e29185250e852c5e13c81fa917f17b48ca88be9603148c292934295ff0af47e74afd82d22bec2ec871f224d2bee0b485da912b09c44cf80bf03aa2252436c74f239a21b48b24af9946e17b48024af787a248e2579c11d11dd2b6e0d5813295971ebc5634ac9946e160c890908c958f0d24090889c895b14742564ac580a200ca41ac83505612b0607882b2957f110455ec329115d0e36393838c899b1b7c2664ab59e3e04aa558c5ed1c611b661e986d922c9087610d91c8841b087410680328223044489b4a8d8c2618544574a8b821a0e72544c7250c22400a543c1c320d520d641a82b2950b158c2ad80d695073bec78f4a818d723cda53ac32524823bec8014a6f87722ac2531cfc90a5215f251bc58325c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc639484390cde12427f1c171035606b43a34e3192920e9c4a04d6f9c6224a2293c6db23d24c6430b86db048e195c24c85270bda054c6b785d69fc31284283441184f604840118d510986104480b4fdb89921b7c34c4fd9969a012c9494fb18bda0aa434144cd8d52351434f869b003e133259dc1550e8525761a18b3a929f25744a74f79807249b2744c441115d2afe3948abf1e6933a6029861124223a24777898d19d1103e30886a524221ca4108840d081e4d5a5a7cf8f0a0929d63948a748b1743948228b4e883b162c20e4e839ef23a0a06ec033099603727d2c3d3046e0d927cdc5b30cf13a167618e8493b71a2c4ed4f99a1ca411415641638bba058a7c8c34904c61ca486b813685d71d8465783250e520baa7bcc71b229537ce13190d71be52d5e2018b569ddb15ec3948343023e3bb27add0150bda37ac0a94f598b6628c2067c74f0d9e153c0674f378e9e1b3c067c0cf0e853c9e12386569e471ca478cc74f1a5d3bb609385008017059400587209dc71a2c0114eb1838e06fc4da4ead998e23ec0e389b492c344fc4b04e959c9a16542168b709d1b33440fc8e7da12e39f49504e8582b215924b7c11f024e25bc28048fb929a331c4ce4807900e0b2647d8481059139f60688287245539765b08b31095e2d2a1c3cb2309e6277212bc257070d2c5e30d8b169ca340f41ef4e31837e25fa711c1011c4508d665780230c2e08d214fc59d053d38a63549206846b08d49704e2793763d6c58f4c87990e246a4a8c1c312e115c64a8857112a9388e88e83149c3f08b42d38fc89bff2bac1338a0695c72b8c2824ca59bfe2b3a4a5cca5129636fa700c1650b12132c2ed4dff960a2a444f78dcb16f536ce7398bc4991719846454d9f972e367c56c4d638e3e36ca4c0cf171301322e1098675191510e610d9268882300c401784110872358c1098c9f040a18926f9cacb1bc3187494b8bae883b132c20e4dc9971a2e642a38b6a9a8b48341584d3d9a7a35145c94da3970e053c4d74d899a7a360e6a68df31789358e35389451b061a626a2c42708562dda69ec42908562daa66fce9919bd33a693486a511424d5a663c1c1037e2c621e4c0d1017e0f22643c9710386253255ac2550f0d040e2d08102946704fc44ec89d1359252e23e8dc0913b2b3c5b892d516090d461a8894a8f071ca48af8fc101f20304055471388ee3ecc69380d514651aae6638ca488db08b47f3839c87930c548f842638ea23e64131437b8e52446a131c2630d561c4c1058219043602a4394837b006622742c387210cca3bea1bdc37b04c627541e487510d56086c0fe80a90cee00bc2358585028a16c423685df061a1e0c1ff48d98dbe2362389c37b04c627541d28a030e5202a43a886770d56082c10d82190b66321c56d8ce9156a1c4c6c44ce98e5217b4421858b0bb2132c348889d0e411e0e0db86650bfa1e0c673cd4d1769321e1bd82630e522b2c1a2868a975f130c4a24b7f830e1412448c89116f52dce5c68b75176a4b3c5db4b679a9a25d2599cb951c9a2e9a596cb7d17862f1c9678b98964f10b45cc4ac787ea062255ecb991c9a2eb244ac4bb08391aae05484a70d5522465cb8bc5259e2f02355c0a906f60d248c3826306521aac12f866525b227523c1c5fd176d1aae1bd918701520d24131830d0e3e27547f3846c8d07124c2d8446d942a11b42f985b081530dec05443f78d5618f2055c2af056e1aa492740a981523dd412d86828153321c13180ab01520dec5658213060200c40928abc815702ac33680a906fb04942dd40ab86f602a40558e31112902ae1fb8e3101520dec055834902360484448814902b21e0c090872906fa1c840c08eed13192246054837b01560484092811b06920fdc71887290f061d541be83f90d82074c0ea81871a8a2b4c3d785851f1e1c8427f861d0d6d1e0e39486790f062b2a055c8910e3e0fdc71880a906f62b2c2dd875506fa0fe40ea8e2b158e339c0554ac78eaa1c7438f8a151ca2374420e4abd9bc216ea448c12501510fde12783f68bdf2e242138b7287ef0dec0548e31158e0c342f783f68efb10a42158b6687ef0dec05483491c6204942dd830d0e3e0fac5bf8fe701572cb42d840a986f602a42da80ab230e0c9426340ab815219cc054866d015216d4055829f80a63802055c37b015202ac14f8dc9078e0f241fb837d1c4e34f424a84ff1a4e387a1fbc2630eaa0c3412780d7069217cc6e88f330fb502ae33180a981520c949489187053e0dec05587570fba07845d743ad8102021c05d80c9166502ae05580a9043a19e2055c66101520a7c8c4918703fa22440408087017603242b784ff083e18ac48040a98b7602a414f83ad0af61ca4131811f051602ac73e89e6851711d455e40a9853e0eb40548e290157298433c40a9853e0dec131859d023e049c1d6857b0e520ce432e877d134e2af46d18329068a107426180ab0516358c1228007164e0f641fb92e92016177c3a880a907fe33a40db85fd14090fde1fb92831f26141a6b1c2631c45131e6b18bae853f321c263829f1cba16d4331824f04320df476d8dff08ed39761bd85a50b6a1e1c00f8df910d10a7e26385b5053e159c33684531c3f0dec64a4d3f8d6e2b4a263c5bb1c3e093c2638e1f061a098c1bd8349024e22742f7c4711429131e2dd8e5d1c3e) (ReplayFast.packedGroup 6 0x332c0d18ffb009612844e78a3312ed0cae2da8d011f350b2604786a91a064a340058d350e3a084c26680b904ee098c59d8dff05920dec33c832b06521c7c3948cbf1ff6477c12f82e10606285c3418fe7214629a21bdc74d1ced0b26005821e811f098c394808f0e9e09c406782c90bda160c3a38adb0bb238fc710841b0b6229cc43b42c9811e19d40478067011e19ac16485b3000d0b26164832511fa180c131808f0ce61ca4067866b16ee0dec5908cad16090dee6f78b75135a2b3c90f8b708593098c04786730e52033c3358b77194a04ce33a8006811f04cc3a6866d011e0dea0a8c04502a104ce04781330592360c0fe91c9011e0b2413181331c190b2633781330b75054611f83c904be40142f98d591b521d12099c5b3011e3d644378133064a23f43018a8d16ee001c6f78b7d16ea2de498f8b7a8267159c7ac808f04c6002c09982c916ed04ce437857b04c6047c09388ef157e47540d18a3302a1023e674821d156a19dc7468263064a1ca40478abd0266439255ecabd1d0a3372746c5b315693a1674a8f371b923a82674cdff19d22ad433b82631fe60544713ceb1074d2ad66ff8ce90cf21d3446c8cbf08ee002c6748453000e159c0dd8045156933a6394821b0cde33a421c4dff9bfe16d47cd4dff8c2210e49088abe9b6732946fd4b3b8e9e1b3c59d9298964f2c9c5be4d839b66360c6a692349b672f045e18bbf1b6642225bbcb7717822bac4dd8ba51b66053c4604dfb963e2f045758aab1b96281a6d9cdff1781350e46f890b11924b3c4804d1f8d3e1a643708dfa90df243c4168875107a232443788e899f3285c76f4cc79c7e2b224bbc96312ee4b3c4b448fb91f638c466383e299cf3a3479a8b67a57639f2596cb1f160a2c3488c8b12912322440e38ce7176d0e9e1ef83a71a8522465b389768267160c2f690151d7a04cc0d58f550e9512467f88abc85933294003426592c625dc4b492cf12e908fe11f92d91a3d05464a6892912c6246c0a88970811b26ec58f8ba525aa2baa005c00b06fe0b2413287cf011a061480a8343024a048408d8491165a22444e7cb7717822efc5da86bb217902361b88343059209941bf8263024a048408d825304b21f3c248800b011a0adc39a8af9165a098467c8cdc89231ca43378491139d2246448860712de48d474a934f16d50996164800b04b2094c39482651b6619ac35789a5192d36ce00582c904ca32fc12992bb068609641bf82630e5236cc64b862100961c84596808d056e098439a859f19f21d1c4ba83a51c4d36ce164903704cb1f3c08f81270e520d0c2bd872104ca0dfc7cd426584ca23ba67cc89112de44d435d923492df23446d942c986fe3abc33a837d1d5e0dc4138866b0cea001c3a7925300160dfc1a1825d04b2094c131872923aa3a142298d3d257632fc31084770e4215cc2c18e7d1d12404c164859312d10b266408cf90e9e051c31d859f12de0b22742c0070e9e494c2bd8ab103b61c847468e8920263a146408cf90e9e051c89f83cb0c760b22652cca51bde32b43038bc49d5f002c1b8837f04c63abc771866f1dda0524706cb2d070e153c1d381c71c1a3292776c37f1d5e0dc40058ee30cde0d0c1318729257632fc3108b2d0e420e1c2c18e7d1fe104ee7998fb7021604ec06880d314413b8e757837f0b753abe1b8834300160dfc1318729024a047c093857b0e4216cc33c8eaf1cc623ba757c679156223bc746902e870f2c9458f838716413a267578f290e893a164a68e3192e2246c7188f049c5317f45ba4e0d976a2eec82d8b8c93330f5c1db496fa00a06943a3454f929224a44a0894d1b9625e2005c2590e52002c90d8e2904f6153c1a18ee28a9f0964129800b24ca1aa482c854f0d9e38322a7c37104b2094c0059265253a02fc799921b1c5209ec744804b06fe19e42a7933512dd153e129800b04b20dfc1b89265121a098c04486a90a9e25444aecb131c9a2c324a8c8fb02fe3ac44a848fb933241944c8454f84b2002c90d8eec8233267455d8b1311f63c3a005c72902320d0c4ae8caf0a9e048408d81590015153e1b8834312ba11b4657811906fe3a1495d8e890a9e19e42c1896e9d1310e43378e8922c125761a1811904c61ca44ae81210236435c0ac90e492bb1ca4067811906fe257433c90038b063ec2742c11f024e3a12047c08f13b93fc68188d6e92df17b43414119848e094c3948119195e0c9c4b78121023605649708ee29e6f27bc7f88a0892df0464193837f04c61ca4668828312de32fc79b8f1903f72cb4599900303f63fca801c9ef1fe327dc9678a0692df0c9c657872912dd35be6f48d6f07bd3cde21c866f22b107ee8018ea08233091c129837106fe098c3948f3720660d0c092812102363fc43458849004605640fd872102322cb2424c26321ad04662b98261207e1ae408c8ff3074e21240db80890311046688981190e9540fe7f990a10b2227da81bc37f220940ce39483711e6e0dfc131895d20263fec8178eed1fe637a4818d031074d3fee4e08af112f63fec59250319d6238c24aec729087219bc308895c9fe73fcc58f48499092274474f89cc874f0f7c3cb89d1074e2732817c82d104621d444392d511d1023e4ce8b0511f6023a809c9dd13a224a44bf92d513fd400e9028eb10f2d3fee96a8bac9fe72c8458292cf1619)) (q (ReplayFast.packedGroup 6 0x19cc33687290cee001c7d28e35082a090c12a83690b4e424c373852503750486032837f0086098c00590d71596007c01780310ce619b439486770e9a001c0b18e771bbe09ac2fa85a51332030475d807502422602021c065026e05f4394813700ca0c9c657837f0ec2082c10c898d0e42180c09d81fd254e19cc336800b04c619dc3a68701000e093c12a88bf07963ccc10f85b12592177c0dd85350bf2189c5d980431c9a2e2209dc5b500c904de032837f0b6a04dc19284c7239204de03285b50cda1d340058729026e08646ef8c96826f01943a6800b236201941bf85b525761d34339866d04c61ca409b8151192d04de032837f0b6a4aec3a6823f197e19b433b829f04c6001c339800b0d4e1c4c09b80450792097c802927f037504de032837f0f0d048627d81ba8237333c6888cc880cb1ca40d58caf064e019494683710236276c565411b835601948e4821906e24a3419383cd21660bac089836680cb002c3948d5d03560c9c657800b0e5204dc57481fb042604845a480a70c4a0d3c69a929302360bd4453827900ca04ec50b84b11d9907ee00581370356052419387290d4e1a2c6ef8caf0242046c0118e5705061cf467a4137826e06ac1938caf00161ca40fd82130d6a2d24236821d04ca4aec65f8c970c421c842c18b4484cb08742d9857b15621c846728cd10c4209d420a8a1720150876964827d19a107ee09b82630356002c0fd821f259208744ae421f864e1ca495d8cbf04ca2d9a10ec1fb001606ac131821d064e4b2466886a7203e04340b786f7224e3c74029874b2036141210ec3a51ade394210dc09d0a0906ae10f800b03560cac10d82130c4a09645a1421b865606ac10f82630e52086c192821d239204840fe820b1f32435c4f586030c4e337210dc21f0822098c00581ab04d20cac1c38af9202a17b439a81850b76086c56443878a9e0e1c1d383d50e2210721d3c387074e071c5528bb7177643047034411843e4412195c00b035609a410f82630e524b2486b832b1be60dc420883d50242046c1a181590e4215cc4ae841d8b222b64549881d13ed0f562c583d4882319bc7ee84388657098c86b821308220d3a10fc1250355086e243848d0a0d06ae005821b0e9e46c4005821b0356087c1928fa5269609c420e832b14ea19ac10d441d8d5a1d3c3678a79150a0bf210fc21b04c63c8c20e866b0cea37ec10f8007085625ba20ec21b0657295c005421f95b22a4c5868d9f1d3d02360468974843706ac10d800b0d6a0cac109821f0f0e18340528fe10cf1087e530821e87ab249c58f421b8016086c248860507aa4b2426643d58c0a12441ea81fd08390f568e4821a836b035c50b83d5036918167cd8491843a086a20eccdd1a9a2cca10dc1fb0b76400c0fd8263083907ee7cd81378016086c09b41ab83f61f3c00587290922181496483550b0640542f68eff03560344510460584c607ec00586b504260dc408c449183f6002c10981368233046447d8951081f0b8443d41fb84a607ea132c58319d907ee00587291aba07ec20783710016098c20e92c904ca0e1a20ec4910231103e0fd826306e2002c2d9800714ae0dee132899d129a2c6469d8b2484cb389c71841fb801604de5309104811f18740a44043961e27ec1748cb88017023c0058043064e34d46578acb0e521a2c0a440438086023c005826303f64a341098d35026e1c7c19482650cee1d343c1823f04be39dc15582f5076e0f5c6fb913c84cb023c00581fb024a04dc946826306f619bc6a18acb08d62ca413241fb80861ca40fd866d0ce61d3488d437d90261b9a1a4c0bb00e907ee021808f03f6087409291c903fa360c33a837a83f7098c021834903fa086c0fd8d83026636246fd43498086023c005826306921c7c4248acb06fa103c235849b1ac62ca40d1440f9b66001a1bec66f06f70df4047404380161ca40218137019d010e047800b008634d435481211a060dec047800b15960ca438e812504c6441433c846b09361074132cb7304ca2cb466e81c70c023a546e44043811e002c39481fb081e048408d86050cee4b14229800700860c948e4868b0416095434140438016023c20786050cee001c0fd8453258a046c09087290086082c1a282550d161a0e7df81ba808718143a6808f0236098c57c8a4d001619dc090872906920ca411f86830e72010c0c44683a62a077c07e8ed904bd181604782630e52181419291c90d16082c86b80228c0b023c08d81210016103c0fd82630d060d247c881fd0c091a0e0fd800b011e1c7c34182ad2296132c56546838016023c2078263157a2cb2302cb2d0b1722441d3440f881e10e20fdc125011d04de9468c8a8087010c6b2825e811f002c0478761043207ec10d87290b16325c2f68219064e32bc3948aa7026d162e0fd800b011e1d841058327195e1ca44578f8f055907ee005808f0ec2082c6578219131a0c9c69a8e7d19a2086c13187290d161c84457868d1e321ce43a681fa899b0c9439492bb0b150b2669e8604811f002c0478d350e3e0b247d88a308593002c0478d3506520b24266874f19d648f2266c2c90016023c69a83290e3e084c94682630e520cac10f84cd0cee1d3411f8c970f06097c00c82f506060edc50b83d72126034c6ac44cd84c6023c94682c900160cac10f86791a6a1c7438f8729192e) (ReplayFast.packedGroup 6 0x119e36884671cda190c7084a4d827e2322519c32d1c5a172217fc2ff03aa035a3b3c7250ea21d9a4c4c3cd216642bc45581611402262414182790291286610b81489403113c934902093131ac44778989115127ee4b38b6284cb188c00342358d661844427827d24d209948bf823493d70704787434980320d22110c221041e00ca44fc89f028927960f68d4693bf0af471240e981d20a5c80c81bf05d9276e05a91368513052414449d98102021c28147598eb232524e9c1eb001608924c2ce731d0e107c0fe8984939f32d438e927488931124934499d8e320e8217bc6bb05ed1f4e053831d24121f4a3cfc725002a184413e884b0a4e223c65a922b0f3e1c824c0c201130126361008db49303002c50949779252099c4a4496f856e1c0c865446589be3adc23243d7818202fc1eb40df81be4cb24b6c50b09b23be21cac3951b21259e336800692bf00ec03783b301c636da4aec1a5034e28724adc01b1cc91ed67d4904e8c1303046c942cf859e1ed2102c2050c11233e94388ce92ab276488f8a0092a30c0410b862487630ec449445199c26146470c424184820aca11dc2790475249e902897a908f211c44a437d86fa424a44ac6b324d22d02239c4731129211e3598615041e18f22c0c71b108e160241acac1106923ee10482ae91ab095431e48bf883e07f493448bb8c161a02457ca850a052076122881c913b2a142bb4891887e113c44d488795c6159a43dc5a3094921de30e816102b20824050929290e30cc48a343b98286069c8a04377865a0ee41bb486f9f1e134a261c4c3202d1fae198810b1d4d013602687ea90b7337c5de8d8b16c5212619683cd0f59162e2c58032907b0144112482d8e06140a401c08501020aca1b2c279100507c688181f106c917ae293843d09860a9428241b38e9e1b3c2f592990e8606cc542481d879a40b2409c085260d204615881f104bd1f3e353843d098613f23e2c04908b1111e05184468f5f09ec1a74787898600ca3c1c11d04111b5e7d5910e80471a9c0118eb30dad008e0b280228ab3029c3538a190ab244e23bec57b19f11d8635384bf0a4a13f237fc6ff00e91b962c0850084071d441df8ae904063a5c37287448be317c495f47498ea22cbc3a1455983aa074c35a80a70602286442e827701ae12fc80b8f710ab222ec6a890808e23262c89b8ad48e03126c25084328dff03ec78846f79aa2366c14180328daf1314781468d8d4e09f494980a5013e149c040888f11b648ac4318127097e1a72341c31703fa17720a8d15702a23c2a00ac4c524ea204438d80148c4f00bc0b7460d80a2373409446058e9e17aa10ec21d168117be11c86208bd71a8c72345dd8f5a3c3448645d392be259c21389548ae3256c2b844398c4610e22c5c02913bd08ee30d823a8afb18747ed454f8e4e377a293c61d175d060e2b28182858f014416344fb823a274a266c00b204912b616584ac86a703ac1a944c789ae2da2258c3351515005637f8014892317cc4344207840e1d1a0a8c751077e09d48c291e5092a1b5c0a885d288df3dac188446d8eae178221cc429000d10763be85ee88230b741fe43d5a42e3e3a1bfd0e50b060dfa1e4c6d92696035a1d3c8d51d461ae48b5421d809608721c7d21124d2184422884411a610e1e1e6890720a90dfe1b085b086f71a642e6874a86e31d441db436988a2110469c423b865e08ea19fce3700661c7c23a85b086570f144ea43298e4a4022193c7510f750bd614188a285d7328493d42df81f20ada161c3bf25310a7e35982b685174a1c2be426b8bda3a5a134c3bf0ea23e5c868426584fa17aa131c2bf07b61f1211acb4d009e4a4a10fc4a90d7220c210ecd45253a03041464219871e0e72109cf8f202d082e04d8a1683f70f4c16f41d79d220db20d5cecf1ede0b0a0bec96d095e258a0afcd271f661a720a8c5250a461d2209dcb05164612bc58941278dc21b7c06b4121855a17b4663411f8d5e32f2047ce3905a902363a883c722b9019625480b0804713148cb85d90e361cec42d400b80160194657808d0016198c0328327195e002c39484e5023e023c0908213162e008a090c7290016019419384e5023e023c0908235029104860328caf0f5d047e80a8065064e160c2f6800b195e08b40b58a63067d023e394800b00ca0c9c2728caf011e084c58b88af23b104665c6842d16e9023e03283270e52002c2728caf19ce185c36d8f1f02be3dec79340658016198c03281190bba023a08cc00b00ca0c94394826306e2139408c90d7159504660328371064a002c11c836902e6050c9468263011e021404380bb105a20f443a8887104623a443881d7037e053c6c0890e811f002c046c3250e520dc411c836909ca05040af4065801601948ec85ed0bba002c1458e1f2015019609082630016047c0328d350e3a1984194865d042616cc0928007205e3fec04688af0516167489684a91ec6023c35a811880cb002c8ec8263001619842d9812500ca0dec003411f80161ca408f85830bba0d0c272909d115e11ba08fc00b0686476400582630e5215ec08f8127024a427481789e4826f27140034121a3b2002a047c89d12c5019632e800a80871aa4293400b84c61ca4032837f0086435c565800b064e43ec953808e801701941bf804304c6002c86b8acb02424a346f992d7064a))) (q (q (ReplayFast.packedGroup 6 0x17c06c80c3018230f426d840704aa377401e856b052e1dbc7b087e503220aec25a8e0f1c0a19ec3738ba10cba3a4c71a859680db03d407d8d13196e05cc6d080e91c3603ec07f8db101ea344c0808e0b01b2030c06087630eca3df43f2877100da11e441981cb1c3207e42448e110df619346fc8d270dce100470a867b09ba145425a41f988f232dc02c803700f212ac28c859d00a6064406f8e0f1c0a07e46ee856b2032135c0ba81771dde38246c641f9951a18e426b89d3051e02520e5ccb7006e169425580530df64b1426b856b012a377414782930c72274c702413d8e82383a036c0ff1b6220cc09e81cb1c2a01b428e41cb81fe36c40748e1b106604f4246925080db03fc6d8883301b2040470580f51a2603ec65b8173027a12343b487a30eca1dc43b18059017e498c15f82bb1c1e381403681cb02ea05dc6c6810d1c0501b60808e0b057e05cc07d8cb701ea344c171806d076a3c1470885950b3a2cd209ece130ed21e8c3b18f4f02e603a470d80fb196e016407f8db101ea344c0808e0b01b207e428985191c2a169c6a78fe5027a363408288190e8205d47fe8e0e83f31d8c3ec8f7d01be381423186d122fa10047088e1509d23dfa0b9c0fb196e016407a8d13006e01e407f8db10202382c05f80bb187a4b74380810b0b52169c70985191c32064c0b9926b0ec63df43ec819101be1b442318e0f1c0a3844200887b03f2014c019417381f603fc96e85a9021612ac2ce800b226d03a607d8cb701ea344c01b80ff01b203a42338e19104a12ac0b9806f0bcf169c96e4173904a384c28d84671c32040470582c101f632dc02c80f51a2601e407f8db101b21d8c0b987ff031a363228ec5a51c31119e07481011c160b0435c80fb196e016407a8d13006e01e407f8db101b214740c98d751ece3df40c784ab1e4203ec07f81b98b524b720c7ccb722e64b742d484671c2505ce3b287710ec603a470881011c160b0407d8cb700b203d4689803700f203fc6d880d9037206443ff8e0f031e353c08985ab09ba38542e8917902e605d42f383971c0916ae04a8093052605d47048e048373036408080fb01ea344c07f8db101d238440dc80bb187a146c28b8e131c2a104c7c385611a4e16ac3248f1f13cd06e63b587c70eca1dc47be8e0b058232dc02c8ddd0ad6406414b84dd02ea05dc1768e151b1a06e40868d751032147470c40e981fe36c4074883383260d160c78e190b4e353a074c8251c26146c0808e0b058203ec65b805901ea344c01b807901fe36c406c80bf017630f47d787ff0ee21efc79092dd0e0203a42d181411bba1674765897d068a44da412c1011c160b0407d8cb701ea344c01b807901fe36c406c85a50b52386496e851d03263c823e9ccb71c2e3314240853f1c211c0679992dc82ab1d3484981550e891a16391874d253d160e461880c898719dc51a444f8cc62e2a011c02302911116051844f0a090c765718685081204342618083014e1c942228221087e0c7480b8f8f073220946c844458cd61a14204810d0986020c2c1902111de49ec21f803304f211122c1c625059a1a14204810d09861c940b28583249d111678b80bf01a6209422246858e4a1a143088f1f0987130c308884b242208843d78032898710fc26146858cd625446418fa90d0a10bc38084d50fa620cc4dc85ba9067254433787b48e03029c3598031005e007c21f8c9f203a1c0444346859ee203fc222cf71202e11142b745cf95822c8457c8aed0b9e26f45db81c300161a14538440f83860f8c20790268d0b3c143658179074a2ab40a68fd48bd7415c45f83408b9f2be457685cf15822c8458b8bc714120ba43428bbf001629c4745889707ba09841d2907c8b9f002c5388b17178e2edc2f58b790b9e20cc5e288011652415c5ca48338bd6173c5bc8b17178e2edc57c8aed121620cc93a8877139d20ce25488008bd7002c53885eb1f422e522f5c5eb178a1a145df87838c0e26122f5caf915da3f0c485868d0bd61e0a2e7c685177e2de42e7842915951a165db8b17178e28045bc8547132a2be45768905029220cc1308bc50d0a234c5d34685895e449498686849403265457c8aed1216002c53889891591265657c8aed120a2862419caf915da24140a4800b14e220cc1a781fd215e341c55648339582265459090a91065265657c8aed120a05243598cf290672de458b8af915da24140a48bc7178a2edc419839b073e29c438e832d02ca2ab45d38d07095e4c2c4004905962e2f1c5608bb715f22bb4590884f14120ba450091770d7224148768b78920b28048bb86b915f22bb44278a09162e2f1c5608b21120a149c39e90f511b614d44ca4a0184c22be4576828315822c8458b8bc7109e282417486110e4a242c5968b790046428414c86b903fa354450088f4965b2c5c5e38af915da213c5048ac11642429c5db4b2995f22bb425484af1d3a2e9a58bcaf915da1d3c2f08b9500163e845384af980163e745384ae3842e0d3a56dc275056503760b580dc959716cc5ae4ac1801629c45608ac98d962ab2560c90b0b911c263848680957f16dc0544abd81c63cf255ac667000d2a3631c8452951717448c74a75806e036c53a4a79880a137453acdbb0af2024a539c59d226d165e2cb845894d300748de46c58d8a12d2531d2110b91295e019889b1ca5) (ReplayFast.packedGroup 6 0xa4c15d805f04de35e40f18ddd12e613a406f8199033a36340898d4e809f009403c805f00da385c287817301b2030c0c981390a763da47d787ed009e3db42a88cb709ae136c26f80f91c2a38447058049093e07e209cc02500da385c2878173027232dc07c8e0b057e0aec7078e05031e1fc43f78f670ee211948be8e1488cb01b470b80d901821a541a2856b1bba07ac3c59261051e0e5c2338096868b135c26f8f7f081a38420c7c17300da385c06c8c3d0aa2135c26d848b1c2904e60c9806d1c2e143c0b980d90186013c3f887fb0aa2135c26d84df1c2a384492a8fa2809f01a40db817300da385c05f80bb187a3d9c7be917325ba1c0408585a3238e04e470884010b3a279c4ed402580be01b470b850f02e6036470d80251c1603f46d8804f1c2a101c26d85511e4a1fc43f7818f0fce1b12027ce1b004a382c07c80fd1b62017c0b9806d1c2e013c23288ed068a1fb2232c0251c1603f46d8819300da385c287817301b2030c36184651c22063c3f887fb0aa2179426b85bd1f45063e0b98f672489013e6d8819300f201b470b850f02e6036429d8f690ec61fb47b3855109ae063c029859d081a3ed2012c07900be01b470b850f02e603640618c3d05821bac2ab83530fe21fbc3f68db11efa1dc43ff87751bc603dc0dc819d1c1e363465b83b51a9e00dc70a81130b56135c26f8e1123963b2c4b9400d8006384c70c800d1c2a03bc65b806d1c2e38640b9804f004a3842027c50f007634da012ce15080e03c46d8819301e6382c02f806d1c2e143c0b980d9004a3814653932c804b013c70a80ef00da385c01281b9095b0a94247c63913a506e665b8f791bb90096203806d1c2e143c0b99010801b03c46d8819301e6382c02f806d1c2e143c0b980d9001a1d8c3b68f7d0fb21fdc99681b90aa2155c702840109ae3dfc70d400d81e236c40c980f31c16017c0368e170a1e05cc06c8c3d004a15442ab84d71c36122c70282bb265a00347b381b889173e3c7bf400d81e6382c02f80d9018600342018faf1c223db4027849b03f106e60b9806d1c2e143c231402581e236c402f806d1c2e143c0b987f10fda3d9c01290230a7500960798e0b018630f416082bb1c36381434a80251f1e133a012c0ef196e01b42458e16800701b470b8e190a1e000c0128e15082606e468980ef01e632dc70582c10576123c70d8e050fe23dfc7be848b89e212b20dcce190006009470a806d1c2e143c24587730ef23df43fb848f1c1603f407c81b9196d122e70c8003004a385420980bb091632dc07c8e0b05820aec70d8e051efe1a5426b8ee50ad637746b881eb1589122e0128e1500da385c28785131c1603f4245451382e6123c3f884e99efa443a245c0251c2a02cc0368e170a1e05cc06c81b90ec61db43fc87f724ad119e0bb8d8c837301a40b981b8804b01b470b850f02e6119c3f887ef1efa1f9c3b880251c1603cc07e80f91a2632dc0dcc1b922e500960b9806d1c2e30f415f82c10576383c70d8e0509d2344c26d856b1bba07ac0128e1100aa443c2458cb6804b20fc47c85bd0b8205d40128d8c8917030c05d840b091600cc23b86531e3d13a60778cb71c3601b470b8489095b491c708446782e601b470b80d90aa2136c26c8d131c2203cc70582c108cd000e0368e171c32143c0b981cb1a2603bc07980f1196e382c0018557091e386c70a848912da3842001ccb71b6201b470b817301b206e4001448f82e601b470b80d90aa2135c247400380b21fc43f68f7d0a76000c037448f893205cc0368e17187a155c70d8f5521c9072e0368e171c32143c0b980d900f216a46a7805b033a072a233c4891c350ed665b803700da385c287817323dd072e3ff8eb50fda16f42a884d709b6126470a417382e611e40368e170186072c244864d0b4a1f4c6938e1901f203bc07b848f1c16344c6d880fb0ede0d163fc859a839705cc23c806d1c2e030c05d8c3d1c3614441a28e19076a384429f840b260618fc72a85a91a9e016c0ce81cb196e119c70580f301fa344c6d892dd00f217dc2ce80531e3e2ce4256922f1c1e05d41658abc895b02fc06080bb111e226c9a14467817e030405d84671a26013c447889b26861d2a233c06d1c2e386c37582c11c32067402d851101b201e47cf84ad0ffa383c363867b17422d7c70241cb80da385c28880d901f203bc7058d13058201e47a981ca876b0d1470c806d1c2e144406c8481196e03e407780f71c16344c6d886eb09be03ec2fb8bb8868b16940b9c47900da385c06c8cc51c2603e407780f700be143423d8e0b1a2636c4708807903961dbc3b880e91c360b047d7853b068903a607c8e0b00be01b470b850d01ee36c40778d1300f2072c3b781911c1e05cc07c8e0b01de344c024806d1c2e03dc6d881cb0ede3e141da87790fee143406c85f70326155437480e8876b01b470b80c309ae136c70a81f9881a3dfc26784571c0a19ec31c8d791bb9072e02480fb0307135c26d8e15081a3f4a07dc56b04aa3772074c06d1c2e143402f80e901f638520b9c7411c3103ee02480ef1a2601e407b8db101f2382c06c82551bba00f414b80fb0ede025480c84d702ea39a207dc40d00da036461e81910ffe383c15d8e051efe1a5480d84ef1742191c32e81830d8103a602480ef1a2601e407b8db101f2382c0368e170a1a)) (q (ReplayFast.packedGroup 6 0x11c65b8d130fae000a03ec047196e382c68984e909be1dcc3f487f1100a15ac7ff828f0526377470d8e0503d628ac16b82871c2a19ec92540479a2601f400f80471bba137c253825b1c1615ac3b987791ece1fdc7ff8e1b1bf2471c709407d80023452036c5110a1e386c4568e18809300040248cb7008a3452034c10d025204bc0ba81850b1a344c26f91a8809306dc03492dd0b52012202fc00b0259012603481b70bce146470992dd0216038c0058a731c2212ac01d83f10da1009653c8e14801b100c7d6846280071db48874001817602fc00180250002344c077804902ea003438083250096233a006c0011a2603bc65b805901e6382c02f8e19004a36c40c9806d1c2e17dc006850f000605cc06c80bf012a381403e828f1f96098c3b187690eda383c3d187f7072a07444768d8d05ca378a04ac0590326143c9968f7d1f9501f60008d1301de32dc02c80f31c16017c70c80251b62064c0368e170bee143c001871d0e3e03640608c3d03ee0a149ae83931b1a383c03d83db1e7501260008d1301e6382c0778cb700be38640128db1032601b470b850f02e6036402487a10f463df43c08e0500fa257c8df806f1c22377401a84ac80fb000c0008d1301de32dc0798e0b00da385c02f8e190a1e00946d8819300921e8c3c08e0503ee03e408a80bf01821c04196832500960a1404d81288093000468980f901e6382c077805f1c3200946d8819300da385c2fb800301b202fc0e781cd07b6383c1b087008003017c70c80251b6201b470b85f70a1e05cc06c807900fa15443f787ed0fe61dc43d18049039e024c000803d006e14ec6ee8cb7049a382c1718096809300946d8800d017e05d40bb804880fb01b470b84df1c2200340368e170186135c26d8fa31c290096006805f1c321e6c6c68199000600940f680bf0182030c24a8d1300f203dc65b803701fa382c0368e1700be38642878173221e37b43b282bf05820aec3b88e0f1c3638145d08393050a1a5414793471c29009605f80c101861254689807901ee32dc01b80fd1c1601b470b805f1c32143c0b980d91bba443c6f682970eca0b0415d87711c3638149a38095068a3852006c05f00061c7c2de85d7001a05d40368e1700be38642878003017e045c6f5816d1c1e0e64196819f1c0a009468980ef01e603c465b8e0b1b621e042fb83db0f461c046774025800600340ba8117017e05b41cc8e0500fa37ac70782c500be38640cf8025196e01141c5402580da385c02f8e190a1e05cc01b924c801b01b470b805f1c3205cc06c80fb1a2601e406f8db101ee03f465b8e0b00b200dc012800d1c2602cc2d48d4f022646dc6c680e90206024470787850edd044e27487948207000c0c08dea8167017c0068e131c3206742d48d4e804b037c6d880f701f6344c02f8e19020602cc0e583b51c26009470a410380da385c0b9805f1c32143c07d8d1301be36c407b8cb70bc613a43fd40df81f6344c0368e1700be3864287800302e603642fb810301be3842081c4df02ce23e207dc06d1c2e017c70c850f000602fc07980f11c1636c42fb819301f203ec70783db039e1e743fc85e281f704541b0814481f301b470b805f1c3203c46d885f701de03646a792dd0dfa1e847be80f881d3000c38e871f018230f4147829301f5017e081805f0b4a384a02fc0e91c2203bc02f8d12820703a4708806d1c2e32dc2d28b571c2503ee9ae8e0481f332dc0b98fca81d3000c06fc00b021e29ca027c5a501be384a024d2a11b19000e001804f1c26040c68981130092384402fc06d1c2e137c07c8e0b02e6017c70d8fff0fde1dc407d405f80be01b470b850d09be04f407b8db101f2382c03c81910ede03ea024c1130206344c0368e17009212740c18113093a03e470581031a2601b470b804f1c2605cc09c8ddd0ad61de43fb8fff01d2386a09cc113000605cc61e849d0b3e1c8431980068227040c689804f1c26000c65b8113027201b470b850d0bbe05cc06c910f0eda1fdc2fe85508273040c65b8d1302e613a426b80030206344c0368e1709b6385426f8e11081a2a2c6c6919f0b9a02ec06180c1009e384c0898db110fe382c286805f187a169c3908d4f0d2206546ba8e1a822732dc03680df1c2d040e0368e170006013c70980ef196e03c46d880df8b4e00146a7404f8b4a000e0618c3d0006003470984930205003605f80c1018601b470b8e190bee36c424a8d1301ee32dc01b80fd1c1605cc0068e15009e151c06f8e1b05823f3c70b84df1c22382c1478297052637747028055091d013e0068e15017e0304061806d1c2e17dc6d884951a2603dc65b80fd1c16143c027828f052e0a4c6ee8e0514561e2c70d867b05821bac63e86c90fe9013e05f80c1018601b470b85f71b62125468980f7196e05cc36b8804801b01b470b85f71b6203f470580bf0182030c24a8d1301ee32dc2878173080e00349a3925f0ee500360368e1709b605cc060828f052e0a4c6ee8e050f1619ec25a84e90fd1000e70c80031c260034689804f1b6203dc01283b51c29009607b8cb7006e00940368e170a1e05cc6dc80df81fa382c07b8cb700f2017c0368e170a1e05cc06c80c3017e02ec61e84d709be0d147aa8e111c0a10347d182bb099e19ec06f87b91eda3ef47be8faf1f3e06e40cc8d4f00aa3634089889e81bf) (q (ReplayFast.packedGroup 6 0x19dc59a8ea90839011e2ce800b1aae19b42dd40259a9632cc0a38daa80231d44815400f872e440a006c8c503221efa004c5bd09a9001628684df08f601f2001c00b0251000600084a10011000670b800908f200340018001002236c407580051c22009465b800f008a384c0058403234601a40858d8d1a9e3b5c8e34025804a000c0028e1107661da43d18db101d605d44788d13030a36340c681cd0bee013c70c40059b62001404b8d4e800b00242438e13093a001465b4025801a017a008ce170012004424d8e108023002400884a7196d00460018001004900260018001001238448af8cb700de36c40088e17004b0ecc3b187d91e9e471c70985a91a9e3f946c681811de50046008800d00de36c40048e110002457c65b803b187a011c70980490ec61f64368917d0a12146470a8569004a35b2024c0030091011e29080670add0046000915f00da00247088c3d008e004470b875307d101be000915f00da0024708800d00de02cc02384ab0022385c32f8cbf084102ce001806f016602a41a88918816701bc006812c80df00048af8cb700da0024708800302ea01bc70b80b311e2344a059c04702ea06dc000804b030a3634062807b031a27ec03a80eb0006000461e8cb700b200ec1d988f30ec61da41ec87a3039a15043ff82b905ca382c18a82ab25a501be0db806d000206a465b80e30166363406d806f0ec61f940628ebb0ace15bc6958e190a42385470984d722890316921845c80df002470881a9196e00ec0018c3d018a01ba06dc1890167002470881a9196e00ec0ba8003187a061468980b301261dcc7be9173018b18ec00840b38002135c26e91170c12264c70a406d801a16ea008c0091c22000402384ab19c6385a004c00d000232640048453000616ec3338567129e385a004c0b3001a32dc0048e1709ea16ec3968e77226d00260368e13000611fc0048db1009e38642fb89528013000c0368e130fbe3b54073847f0a1a02cc029800d001204ac3f181870eda45cc689400989ae02cc0368e1300a60034001800122fa118c70a84010012342427788a1105e01bc68986150eca00443b88d8d01263f940ba81e11a9d02ce00680c512b501b6029800d187a3f14205845509ae01b46c680b301b600b4082810f0216353c074860f1cb103a60ca840b0006349c23b852d201e37d470a80d50a1238647f285c10f123d143f3815b096e0e14146844281bf18bc78f40db801648ba059c00d00a6102c22a8fc5016600a40138c830cb23efa059c0b3001a014c7e280c58c5e30f478f40b3801a014c7e2840b042204ba036c00d00a63f14041810d11de102c22a86b100da061432e921880db014c7e2840b08aa1ac4005900c802304340c0903b01524032006c5b3001a385c03685b5002101b60068e170b3a3844023858d000600048af8cb700760ecc3b287a504ca10da023c00108f61204709800f196d00462ce8e110006137c6898fc1196e12044ac400d800200342d9856704e215a2006c00d09ae163400181a90b3a32dc708803b0022011c70984ab10aa1f5c3b68049a2e601bc68980e50212382a023c48d0a421f7482740119c2206a465b8001187a36c40718011008e01b4255400d89ae00340248db080db14847fc40498b1a00040d4859d196e38440718047002212ac29088168023038c01d800300de1d8c3b28f4f0f4a215421a8e13002216a44048d4e808f00ec0018479091a01bc70987650f4a2152006c5b30b3a0032012cc510eae1eda006c735187a003431d904e801b147c5bf8eda8007011c689806d196e000c70b80491b620004012875f016611e424684971c2614640068e10816701246d880010006385c01281d903b630f488b89031bc900960ba80491b62000c70b8c3d030236340598e110c7612840238d1300da32dc01b80db0006385c0008ebb0ade386428f80248167002c24b859d19f64b7c2dd80670d622b4c3da406d800606a470b4047809236c40c380491b6200040ec8047196e01640018e1708be38440248db1031606840d381a51b1a3864707807b0212128c70584d709da039415f8e15080a14547fb8dba808f000c8008e16800701246d8804703b6000c61e84a308623e4a023c0030092061c6d84003987a000c70880b3018a034c029859d008e102c243882f08ee168430789a11e3e29ca023c0031c2203a40248db1016606846c681a51c1e069c70c8047018a01b40698d1301c214d47098cc501be38542068e210cf6065c70286950e9503a60018e110002326206fc4db13c502ce02380491b62335c02380491b620fd40598d4f187a00040018e11193232dc3e58e0f0336016c68980e103b205d40c087391b1a041c06f8e190a1e055c3c68e151c0a1a3c16682a30511037e070807900021694709850d0f1a38141668851136e386c70a82cb1ea6370a059c0031c22025e0058095821629ca023c0031c22000464c804680fb03847d38092808f000c708825f0c72002c24d8cfa8007344c070800109be000c23c847b0902384c65b825500ea096c6ee801f1c160a5c2b58df90eee386c3e382c105dd000e68984df007e011c03e8003012a021c70a8405086a002c2c68bc8812b0b8465b805909be038403c80491b6201b492387650eda3df43b887f711f220142a98175051e1ba47f58c6d0316383c92c86ee8007) (ReplayFast.packedGroup 6 0x1aa42bd84cb05461c743938189054a1a6c0f384a50e8216c20f3c19b0e3a1aa40c7857b04f203ec1978331010e00cc20984cb0546002c0948189054a1a6c04d81e70286049a0f3c1e7031f15ec07d819b0662002c1978279010e00cc20981290d521eec26582a309921c7416282cd0d3609dc0c7835b0b620b2c150887f03110b2e35482ca831f063c165c2cb056d063e1508189158e063c66b42cd810e1aa434a8ff5056a4474165c4a3013606d213cc59d01f6066c19783310d521c7434f8085006644b423a90ff0b6a09e4911867884f3066c38e86a904f21a62162c6a905721a7c0428033250e10f480b42b9810e1e1a07dc6a90e4e014c028804b01f616cc2828507097e25ba07dc5b50b66002c0cd832d00a61c7409182c5008a007c18b827f01f6126415c40fb8d521a6435c833d01f62912162c5b31eb628c215cd18f25621f6c1ad81ba85571a6c984869e85470cc4196928110f23c5a146cfc105be01d213cc7271df907de0fb89ac83cf090c0f3419b91fa002c0cd82790b6616d418291f6850f00cc86b812884f315ec393921b0a02048c13c427f969606545668b5313d626aa0cdc7270b6602f413f873f11fa18742d686a91ae6066c0af427f82823e520cdc08511fa18746b985ad0b6611dc06185b5033647da13cc6a924364a1c4f389a5025109d67c4809684df3ab4643426d86ea1faa132c00b0b3a04b2131ce4b1cc20f6c6e042578c2644b2128c00b037617a2126d2fb056508d610b8cfe846329447c48ad884530d940a44225817e030405d83130aba181210cc751061a42ea0dcc1b911c21d243708a16842303047dd41f9805a006c77d88f483ef2dc47878ace83d70cf452241e784a60daa0f1cf9d020d0786129926883a30b4416741cf9aaa190c6bb41cd92ba46820e5cdd1249106e606180c90dbe1d220d3c2bb03ce09b20acc1610a4e377c0ac86a711b61cf434d41a1820e252433b81a7128e25243a681a082af1aa40ab41a78ce625220d0cb090329067e0058382833709c41e441998cd6001a0cbc3dd1f120b840fe918b056106564b3895881bf014c943812901be420a0c9cabf012d011e253804681c303846e141918c3211ca0c7c1a5077105ce0698172831b03fc83741838dba49c20c0c08505e905f6128825682e703545804005807e00120b6c297204d05ae8bb82611d35059e01c822913bd056e07a910b1325055e6f784290c060e9a09ec8890d1904e618e879e825729942618a650b6a01244e2866d14bd033674d80cd2141045e90b868a822b08c44cb41138a920ea2084d03d07c62c92083cae50cee2b943368ae515862b7c3318ae10b6a4c74024410388a63c1a07eca0b0d76283207dc6cf01f329dc85e8a6481e71d7453b40efa44a0cea074c12706e5036e52e80c58d962a7a059c0ef1399025e0598937127e025c06d40b38cda24fa04bc93f018a24fc33189390cee24b4656892f012e02cc49f874d0a9d02ce49f80b306221aec27980e91239031606280db0c8224d2074c3111d0e07f473986070d024cf43778261125e0b8475f40dd9abe16fa04cc9bf136612bc4d6407382fa25e2036c00b147d013e1968218809b184c31e402392c646bc48d40158e9e0054011804f002a0134039881f00a2274a026c6ad002a013c73b866b00da02640268a3b0e721c64775404d802a19ac02786ad1cee01b433a87bb0d5a013484084fc81331ab473b87a71d661752026c6ad0abe42040268504809f013c07480738d5a13147419183252a1a7406e81690da601cc542809881d303a415640ef93022aaa074c6ad009e39dc3d385d1133a1e62027c04f098a1ab40748e3b097a021400a87390e32425c1ce912704fe2a143a082fc81d3174439c87290f4d013e3568739010a1ab42de84d70e2e2bec2ea804f0a0614142ad8563150a0b4c441885105721ba4330848501d230a462e8c591876315c0f2858311d503a60748c4517de310c612880d0af215aa074c0e901de3d745fb40ef83ca03bc3d587c111d61ea45fe40ef8fce1dc4406856b17f103a661c8c331862146c212404f8e2e176c0b58f030e4e1ca491840158d5a00540278afd0e9e3b9c8d88cf7060a03a415b82b1013e09d44288a850e1503a602786ad0e9e1ce477391b119ee2bf400a80e904ea0a9445740e9860a1c6467b86ad05660e6c04f87930e16156c431404f802a1ab42e884bd009e03a4077873881d31c641829127073a0e8443e809f0ac603a2077c305009e130404386ad041203ae15b919d014a09e4019404f802a130425e85d1010e1ab4016801b066a241c89383a110fa213413a809f056e22743a7801b1dce19d40274015802a2a9c79c85d50e2e162407580a50b1503ae57e86ad0a0620b456d8a8481d31ab415982b70aee09e44b94015802a002c3d340e7842e08d2072c88f21c9038e025810d030a04a206dc6731279025e04b892a8167198c49c4097926a24c406d892f012e24b449f86710165036e49f8921016724f449a89310cee24b482080b3122d031633b892c816724b404b892f138a24dc18e891d1a3a199c49e4097884e224c5ac8867114a15cc25485df0baa24ca037c05508ae16e4919406d8062007c112406981ca35e401c8f64809f255c8404049971a113c5c6800b149201243368b888093270c4688b8d0e4608044f986230e9a))))) (q (q (q (ReplayFast.packedGroup 6 0xaec06c802105da3b846944099804e1d446e3800b0b66000c2bd87271406023c4718fe30346027c2b38099262a474405286b3000e28e48dc83cb0375026642d856707fe482c6cc8e750286026469140a5a62a3fac41a409f8d5e0c2441a8226804f000c0cf81db04de009c04f800b021a04a204fc5b3003a006c00f8ab902861ad4226819b014a141c02888ff110d009e13781db0006067c80a8027003200742d980510096056c0a182f915ee027a0adc6b5168d027e3578271109a0ada013c00b0e4e009c04f871d2371009e0158026813f1c9c2bd8721202a000c00585b302b605fc9438d5d0cf21c9c6ae86b50b6623bc225810b15aa4524805809f1d9217cc2b78ef082ff09bc0ed819f028619ac961415b8cc216cc65480070e4e139480a8003033e076c137800b02861ad40ad853519f62b547e086aa82b71c9c2728ca9202a09bc0ad8177801633ea0adcad5011218040bf89b48287159c42d8dc4823f2a0c09440fb9f720ada05dd13b147900a604b8f9d0341009e0148027050d02d6354861f04f60aaa007c033111e475a001c5b302ee000c2da82408007003c10a800f000608e407d400380061ad40ad8727071a276440187031cf1000e2bd815b0e4e35f40078ecb02ee16d422b80b513ce3b3405d85690006069486b40b582b608e42da811d04da05041b683a5016903ee1298870801f16cc00740b584de0f7c58c8b0320d62c12007c0b5001e1ad435781770af6056c3938d7d0ace420c07d88fd0e6a16d400393252512047c74981bb0e8a20dc12c83cd102602ac49d8e7f04de201a08fc04500ea0d247e089a7060602ac1e684b0816b05dc00785b5016903ee393857b02b605dc00785b51da202d6357867880c710540f986550c41003e0bb815b01f615ec39388fd00c6003c0f985ee801f018c00780b502b623f407d81770c4215ec3938ed0816b003c0ad88fd00c605dc2da861b08ee09c433c400f801e056c1b687270e5e402a031c15b11fa003c393841720161ce4031873f06d9018e393815b001e23f420b900b1f1e00c407d800b250e018c1d780b51d3a12cc85940b5848a0ada031c23719fe082c5a0400f99fe05dc0ad857b0e4e050400780531c6a115c0198e39069e0992007c143028205dc0ad80fb0af61c9c00781230b4e047c05a856500c62cdc2ea8fc9208a3e0c71c82b4823f10cc80b86250a3e1c1c86540b5801e048c14685a70b5202d412c8141001e048c2bd85a90b4e0a3405a8f8d024a33fc0bb85b502b603ec15882b701c60e7439389a903be493a05ac143028233fc0bb85b502b603ec2bd872713521eec43786790e0a1be41828533233a2044140811e801f050c67f85b501f6003c95080b5003a012c0228b41056e3f545088feb074a0d745a3826f07be063c58140b58282000a007c14102b615ec39385a7055217547c7800f0252247c1ae80b4801f1c9c0ad857b0baa3e3c7e4856502ee03ec00e804b0c420ad415b800f04b241fa0bbc15b0d6623f43098177042e33fc0f381411a72012c12c829e83cf056c10b817701f615ec3938d25048e09641b6919d07a60f3492741778cde056c47e86150d6603ec10b817700962d0440e829e82ef056c47e86130d66085c67f8d3910e20a3407d824502ed077615680731ce905de359821719fe184c30a881119420e1a0adc71d0b3a4ca42da85b302b502660bb8098831f1aac4a586091015056e0c780fb02b60c94196832f066216740f38e3f03ba0c5c163804b060a32ec09f81ea831f0c94197833102b6063c38e8727025239bc2d485a5067e090655c867883cf1ad48a6819b006604a4209901683bb0964129881306ae056c19680fb03ba0c2c43641dd8cf219342d2874a82b71674198832f065a1c7407d81dd02b60d6c1ac825904a61f6c40981e70d5e19e432b91c5055e012c019912d0bda43f20f3c57b06b20cbc196871d01f61c9c158924f238a195c0efc6d90cf107762ce818f06620cbc19683250e3a03ec2bd86b5229a066c0198129225a102426082a282b71674198832d064a1c7407d857b0e4e077c357830503ba3f044088fc119ee08248968c950c12056a0eec3050d5e07720efc32f065a1c7407d85670cf208e432b91c503be079c197832d01f61c7433c82390cae47140c78331064a15ec39381291cde062427d82a30ba214ac51b837f114e356c15941e78b3a0cc4196832501f6006400f88fb04b606ec091828b04fd077e2ce85671f8232520eec2b30db2493a0c7c18f00960cb40c780190af61c9c028812303b64cbc47280aa83371ad405280511681063e0ee8ccd033607740ef86af031e3ea407d857b0e4e079c198832f0e3a1d0c3a386e7094a0cfa0f3c32f031e07740ed819b1b8e3ea438e80fb0bda13442d284fa83bf066c3dd41dd8b92063e042818f19b6066c6e380c9031e3a3c6bd85b5005616cc22b81a5810e02041ba8a4c83371cd43938edd03ba1cd419680fb03b6066c0c381df01a2050c0d292fb04820daa0efc1df19ae0304126419b865e076c39a832d01f615ec393819a83bb1cd4197832d01f615ec39383f304a6076c0cdcb411a42128a0c7d0d703b903ee005819b0e3a0cb4197833101f60b1413c8087114200cc20984c90b6616d40c781fd03ce3dd47bb825304a1079e0c780fb03360cbc19882790016021c01984130252) (ReplayFast.packedGroup 6 0x3ec090831d12360d040fe86b3081e25c2090c06712f2005403980e681f724a403389790cba43ac2e740e7916e01fa033c1430b9e019c4b1813b01ce25d433c92cf0241039e0338963027625ec07d894901ce19bc4948b3d0329050e0a28067027625ec00580970c46258c33289c3032a055c1d8413b8cc2173c07d894900ce258c0a180e712ea32b409d414380ce19ac494800b012e258c4ba8cad131a256421681218b6625a207dc0fb024104ee33a895881f7002c04b80fb002a019c7c483b10d5207f4832894104724d8c24c93188243002c04b806712c603ec4ba8f890762173c967812081f7019c4b186110d4a03ec0fe9269083e19ac4bd83a702850486010896880cf019c08f81a081f7002c13a40cd9ac224a2033c00b012e04ec2e780cd12ea35846a6892903fa019c2ee40cd824225ec07d89691046184409c8ce1125207f4066413b8276051632e89748277002c04b8d6104e624a2090c0fb12d21c9c0058097192224a43358d6112e903ee005809701f625d46b08929067a1a0c1a040fb801617ac04b40e58cd625ea00ac015017725a40058fa1012d005608f894901ca00544bd88d3004202ec49440e592c603944b8811f129203ec4ba813b0242345c48d8a87028719bc4ac413b8016019c04b40e5823e252400580e511a604b2090c0fb12ea1c9487240e5823e252407d89750d4a1844392800b10463dcc0728e01250d047e0058f9d012d045e1d28a2310be0f6c2ef834d0de103ee005809701f63584010892881f7002c02f80290016025c45586cb128102ee1ec826f0f2d028e005807b012d01fe32e85ce80f7258c4ba897900f6416c4b4407b92ea25e44b183390c0e00841d88629085216cc4ac40798d4e12fc3b0869880cf0c5c19e406380160a7441c8063110a019c415807b00f205ec0df882080cf019c05d88e7014620ec03d807f0a6e008446e40bb80ce02ec43280fb115621ca07dc067001621ac42b40a380ce028c0338063110a33c4489828f00ce02ec432886b269221ca05dc0670d96028a05ac0fb12e5027e65a827d066a0e7c1e880e880cf1d3439180b50e71018e04f806311ce002c14e894300cd02d6005829c8147002c42b409f8016018c42b826b10d621ca033c32711b9018e391800b0ea20a7439c40318d4e13f428380a3057100b601680630cd6299c1de89090eae19cc33a8661246e16ec2f08edb23a2027c03380310eb1019e4848a67077a1d5c2f091d10cea19cc91b86610cd60c3c5378066813f1d5c3ee8a6f061e40e4033d171107a19f2031ca67077a0eec48480ff03b24874236855d00cd00b601686750ce61d5c91b8d2e805b19cc05a89090cc219ac3ab802d14ce018c9668c9280c70c3c3ab8a69025a19f488187dd013e20f2016c675246e299c335806307da1abc41e802d03de07b447e8dae80c70c3c12f835f0cea19ac31d85bb0b3a16643908063192902d648486751ee902961e083c28133078c095408fa0c204aa013c9ad160a070c5ba40218132023c01086a9064e435c3938003004e00ac005857b02460474071828713ce09ec15a4099811e0084354832721ae1c9c00180270056002c2bd8123202a047414389e70f5e02d2047c5b3004216d43938f1923ee023c00591b8811f16cc001802700421c9c78c85b50af6002c00e801b066e023a015c00b022d009e010827d04e61aa42d980030af61c9c013854f25921a342938f191d96014446d815f1cf2228c39f802b2015009e01080270b662ae42da8273109e19e2013c02104e616d42d980030af61c9c7ec80270b861ef4047d1f70e4100ae13e904d196a0e7c19a83d10289009e70f8ab0804316d400cc0030af61c9c00c80210242234c0918d211d96058a010c019157205d42d980030af6009c0cf80211f521ed4015885b034639d472e859d1cd61e6c2518f75080a3664691813f19b206ec53a85a51cf500ae35a80a70a0610cc21e84d48043008400c802b011e0262015c0190006009c0cf8ab90b6615ec015885b0346050c0ee8e750276071c5dd8b9f095e2dd204ccab90b6615ec3938de50ace102442e8625023a279c78b843d0732084a047c019157216cc170808f0ace040435a80a70b3a221a047c0191572009c2d980030af600ac42d81a3033e37140ee8e750276071c3798bbc8057167421940278042006401583010ea20ff41ff8fb70ea23fb41fe811d01763d4401388bc805700642d98ab9065200840ea81d30e921b8c33c402781aa1df2010c019157216cc393802b01923b0c45890d71cde23a44878915209e0ca421890831d3224044648429098d0066001857b004e008404c801d0016006c19b87270e421d44047801f003200740298051009622541578621060e3a4c3a440218132006c00c80270ea2371c1ec85b300060e145018e97077e4acc2f685f50be6363c10a830116b6035c0a88fed01ee159c595865d0c7e001c2d2805312c21534117864f00410266013857b0e4e026418080a51fda3a5c1df91e503b203c466085ed1b1e20a408d811f07163ba208fc16f073200bc74981f88237236c313839e814b009c04c87511b8e15ec393808f014a094c6a240a58e4e000c2d9800b004e1d446e380990af6023c66d8a3911c609fc0be8ec106020f6414786af0ace216c094810f2372047c1e5863f1d2616bc08d87490c96)) (q (ReplayFast.packedGroup 6 0x37dc3a891a700ea007400d801f05aa23ec69f406f8cda19dc00387230ea2002c0dd9039235a01bc33e408d81be198c06f87510db61d141df8dbd07d6032c04683ef0c0a177c8e981b7001606e40ea8231036e073c42181f6839f181411d81b7108645d411741b98db636f40dc413b839e35fa06fc0df07020f9c6608375036e1d4400581b92532363c3ea874703aa1ae42ef8227046204ec120c6cb152104ee830813b04771b2c559423194ee04ac8ba8a44844f06dc113822f973e041c78789b4844f06dc0fb8a2315e227047878bac82bf2f0c5d88d4c81ef4c8c4c740df8ea2236406f80f7001600b433c8d7b093616cc0af81b9031f02040438a4c82bf002c0ea812c81ef037c3a886730cee280c00392c50b6a2364229815f037603dc1a481b882bf002c0c785a508ee38f490b40f195d6080450f40df8cde19b453186110d4a1c943a88227061a03dc0ea80f101fe476c414802b0e26037c93481bb1a3e09fc0af919081bf19bc392800b01bd089e90881b8819b23340668d0d1a35089635288d4843f1a9485f4219843206e2109c7470a621d12107c2d10821082e71a8b4e82bf1c9400583d50a56133c7aa8f7f0d4a1b6c872815f13ca459a103c2e90dd21bcc337885a82db05b41a041f9829a05e20f7c1f916162c3410381ef15e9081e33b8b0c83f319cc58641ef91ae01220f6c5f515ce47320d9c595009105be220804c823f1604107823a82271ac48954015801604b40058a51051e00540a480cf9f3a2b6200ac113019e0e9494c8b99161a012417480148227033c5868a5300162944330866b0b9e32c45c940cf851e237c089899f01820c4c08f82c3036608945b580cf0cc22cfc39285cf195a2e4a08fc113051e2e5c0218ad90016294418d88df133e02fc06082710ea239143bf83a50faa0bfc6d14113851e2e6408f811300871d4474b90cd077e09ac0a48b5b0bea05bc554804282272e5c3a8800b14a22b6418d8113255201fc5c9411f80162e64528811f15b208c41008b930016294418d86110d4a19bc9478b3f0d7207b208fc00b173201245288e97077e28cc2ef8d8f15261ae4825811f1726152c3378b3e83db3d0402441af8d661c6476e4063835e206a006c063001907ae031853a83cf018c3ba41e380c649320efc06306a507760318f3e83b3018c7ef41d380c6302a0e5c0631f3d06be031875a834b018c7d741a39cd618e46f841a196f627bc1338ace8337437c521416b8a8e43d403386b903fa05aa0cad05300cd063e3a68723039505fe339813282fb19b452a4163826619b45d141338266017c2da816300922594880804e82c72714027405f8b6a017c099804f0016058c5838a251722275a0b1c00b02c6291c4f8866319622e0a0b1c04f00161904095804f1e62013c320820113f1017e02f8133809e16d44e3405f8b6a04cc02f804f160e10ac33188d11621017e2da86232332058c02f81c515a1058e027842b0b6a188c23c842f07022db42b384531cd504ce027800b144a1904095404f809e04cc5d6867713f504ce0b1813282f72e7c6428b1282e31f844b541638cd22ad45a5415b806e2bfa0a2c66b026504ee2a3811f8bfe06dc37882e11fd9046e5cf800b1366036c71e85df1e26008a027c11b169604ec08f804f018b03140fe81451f3a2b720a2c66f174a09cc2e7868d16e24b3c0a140c59f12031413e8adc809f04ec08f804f068103167c48d0715ba42bc54f404f82362eac08f80c5174a051413090890b9e013c5b8905b02a300845c3404f9756181c4c28f9d0d962b7454f83cd0472013a0a2c11b023e2d2c0628ba503fa2eac30386650b9e234435d86ef267a0b8475f8b70818b2eac32e85cf211209847ce8add215e03120a1c5b3170d005646580148277047c08d8b4b0cde2e944ff82011a9a048633285ce823f046c0058a5c823719dc4b340fb81f60a5414b8c4c81f7309c1498c28819b23345a882951bcd02ee39983fd1fad028e209841b0cad01ce95a8347155d017e5c389fd17022e1c1c08663170632c44f883011a9a07f423c8c890d6a2d9402487551f12288c10081b713e20e046a0404382e205bc00d811a8047008c2118015129a1d44051804312f2017c4bd800b0176008c39388b70b9e17c413582ad06de0f54267402392e2017c4bd80a3124e258c0218979017600544a680730ea2191445b85cf011a00640d7802309a205242d9828912ee159c721405f80be028e00a894d0ece002c00a894d01761c9c2188975019a025a03dc31b171e019e2a39269083e200410f86ec8087010c4ba86a50e4a005476e894c808700544a6800b012e188c3a8804300ce250408f8949077e081c1d88d0680cf00544a6800b012e474c2e78cb1233224a2021c015129a208c2e48015129a1d444118043259a06e2021c00b002a25343a886231046019c49486a90f76156402185cf1a9a07f469981b880cf2504005904b012d017e4b1866b12ea19d40ca8661195a173a00ac00b012e019c4bc801512ea028c03d878300ce028c00c805e81cb0d047ae9026802b005407240a3802a25ec03389790cd624a4005809720ce25d200ac00b012e03ec4ba80a3002a0332051c0fb00ce028a00ac0fb12ea0054005809700ce25e435a8029067a1b2c18b894105ee173c11c83cd009e0e74053816100421c4207dc00b012e) (q (ReplayFast.packedGroup 6 0x2f740ac8be109b21cdc27e808d018a1bac5f3806917a60af402e80e70e661c8c5ec825303162f3c7928be50e820ff491d8b0483172f440cc8be3016e2f745f084d90e6e13f406280e70e46128c15b8bcb052e27ba0acc08d000e05642498bde82b31cdc05b81990316141c0468007018a2f8c33286eb17ce406c8f980e705623e4c05b8bdd080606645f1850d0e6e062c283808d000e031433286eb17ce406c5ea91f300d205645e981e9057a017407687270e5244340718105021632340ee418b8316023400380c503322f8c33286eb17ce406c5ea91f317a20a44073806904be14ac5e987190e663f5c1a581ab0cf61b9c16e81d6831747cc5e880e700d2097c0468007018a06645f186650dd62f9c80d8bd50a5603b439983d906ea3d7c33d84d11c7e133c01792b322cd02de046849b000d023604691f308f201a407387271d8e097a046c479018a01a40cc80e70e4a1c8c393872923f60234623818b18e611f463c86790c7e319c12985a9186a30348fa8dd91e922fec3b18fc7028e02da0cbc1870259062e0cc808d08f2062c1298c6683171c9439181990cf218fc0c58c7900d2311c0628c3523ea37643d98bfb0fc613dc2348c7a83171c943938453033201a462380c50e6e102c8f6908124322fec61a863f1bb1023623c80c500d21c94393848108fe02346208c4308a647b47e8848909ae2fbc6128c4b05821bac7ae408d88fe1204046825318c21c9c7e88c62811b0314240847903321c9439187270cf2062c0e2808d185d062e31f82bd08fe120407391fb08f247d4797818b18e219342d48c770b4a302428881cb18e9062e39287270e52355a062c0e70332316c5eb91fb018a1c8c01140c5818a1d943b880e70e4a1c9c394898b025a05d40c58bf1006e23e40498c5509ae116a0c5c7270e5204b4073910d030e042c60c81471809031607387250e4e1ca49238c55018a0e248878c2917e2314c039898b025a029c22d40c581ce491c62a87250e4e11e423f8c57011b102c4174069833201a404640b7825a061c60f408d848e319a034c2470486039c0cc819b23f6023439287330e4619e423c80b7017203146298c2b189e073c1c48069057631ac3b1876b0cf60b6c7c287c70dce44c40d391f901a61f32062c0e7048602340cd819923f602dc05c8c2b18a60a4462740b78e4a1c8c33c87230b9e30ac0738c53046608dc23c87250e5202dc0c580c505d2065c58f418b81ce1ccc97640c581ce314c3758c6b0e46173c23c8c2b07121dac3e387650ee21d8c3f280390e4a1c9c06291f90316281c0ce89f703622fcc967856a833b1d040ce8c690a1e07620d8c0e718a61c64399836718be084c3a383db036207c20c5cc2b0072039c62987330e6e0adc158901b18ca142c0f1818b033a317c10983db03e3125460d419da66e1d04603819d18d103160738c530dd631ac38c87230e4e1ca438b82bf05760b9462f8c4f13ba07bc51683cd0e82406c0f885d518ca19ec06291dd114902de1c4876d0fee00e439287230e4e1ca453b8b99178608047e780b7259e154a046c19b0332194404641cf80721c8c39486eb14ee0b043928fcf04022f0a046c665048e02320e2d20318690236046800681ff03fc445419b848e2f620ccc4a11165065e1008a2c82b304dc5ee804117a104de01d8039185d045e0f58762822b1c9c394812c81cf039c3918665246d039e392872301ce19e4127825904b630ac5ec80390942126c2498c6318ce327463040e784b6096439287270e6e2f64383867518ce001c240847f18c2318c229926f23da140a046cc6708fe318a003c967000d01b60cd812a800f01b4003808d166206644fd81371606056435980e7159a065c5a9885b022d039e0cc89fb022a26ac0ac808d109e2d84073811511a626aa073ce5d01cd05664f6808d026e2c0c0cc820713f5023608a89ab1162023456680070d960d0454781fd13110236003865d0b9e05645b08f8903fa02320dccce1023a08320acc1151356001c18e89ed03324aa44fd408d826e0e140ac8689000e1ac439288b10c2249a46708891167e1c842b9808c82b304dc0cc89fb022a26ac003831d13da37a458141159f3a06644fd8175159a001c3658a8f02b227b485983cd215e21245b0811504c21c2208ac7250d721aec3a585cf0c1e04520acc137160606644fd884516a504de0548a3f026e3e745664137815228fc5198a4081d34aa403f40df8c4604da064c085010e2512063c09d203a0622055c6a7024e1a5410d4083813a1a9c15c85030ac219e2019c6a702c2020c0ac82830732082c019409f84fa1aa406382b520520c0c10a80ab139e021c04f40ab84fa1aa406382b5042a40a418180830155031e040809b0142027c055c16102ba03a203cc6a50c221c948578283216605841968ae91986002c4c4897d00f2035c04e901d227102368288f88803b023400e806f8042010a00ec01d077e06dc3a887d51d2e177c2fe80492182164200ec1c5003a198c2d28673258a0e044ae8723011a1d4406380c906021b341e387410922167c24a80ab04aa01ba064c08d0cc619cc1c080c70cda1c8c3a880770d6e03241f683b68193030406a8a14818f248c41b832b018e1b9a00ed093143a0f9c4408e3d1bee198c046867306fa14bc0378663011a19cc1be80c3019219b450e86771c7a) (ReplayFast.packedGroup 6 0x542039c073000e00345d288d1024101ce039800d174a2eb40278b71085201c47398157175501ce0fe80710d5e0c1415b8089009e2dc40068ba50852417c5cf403980722a7c0058d0714b900e60058a5d1f122b740388039001a2e94038804f16e2401c0a84071801629740278b71001a2e944ff820106761c3c3148429085a050c003403990922eaa006c00d0d66013c5b880391756184433792230cd6001c20f83a7175900e601c800d0cba173c10b86b30d7601a645d82610d0e0ac2006c00b14ba27fc0068add0cd62eb40278b71173e03a403d8baa801b013c006801d04d10036006814913fe19ac5d68b13009e2dc40b58b9e809f013c02f8bac809f01a4027802113fd013e0278ba50016358452e404f973e013c006831d0ece27fc68e8b1280d3002c52e8fa1170d017e0028d5c80bb151400340378856001a006c0370ce6003201bc03716262e7c006866b001629744d98037001a1ba45d2817b1e0a0afc02e8b870e2a039202ec00b136600dc5d2817b14ba003402e816d13fd01764d98f05074a1d3c0fa804f1b8e173c6568b70806b3d2c7ab400d80d2003401b805d162500360068035136600340398035a086013a006c00d00160262006c00d00e24c840998070801b00d4006807d00e1017602f805c80fb00dc00586cb144a070c78283a5009e058c50e854b011500360388035001a00dc0058a0f14fa2a5454e81c300fa2a6c4228f0507c6272c1d282e1011a09848448663153102361cd839f062e053406e833a80fb002c507803714fa2a740e18f05108a0e944e587ad07c60c5c17080ee80e3002c00680da806b26cc0998034801b0034034c16317590036034800d173d01a6038806880e705fc01a4071809e152c82a8d9706f226ca034c037162605fc02ec66d161d01660028ea8806f046c2da86730cda19dc003805d006e016202ecb85138a2e8a01bc0370b6a017433b80070cda0ddc0348b9b1a7626c2034c9c51f3a2b4202ec00b130604ac04b81c10cee001c820867314b501664b589c512c900de005803701b500fe3378006807732b40a240398cd62eb201bc17f001605f40bf866d0d962a5a01ac66d136100360bf9320800b22cc2538005028a1c8c3938814800b00dc129803b006e00340738199000a47ec0468007018a01a439187270e52199401c8c15006a3094038812d0eca05d43b8901917de44340858c03028e008a01cc7270e5204b415e80390dd6039c8fd80070e321ccc39187270e6e1ca401f8c13187201641fe80bb185a0db41ed810b221a04bc89b84471a922c1202ccc1300b23edc3a08c01186e045c7e6403f82ea0af402c80e70e461ca41c481670f221d8c3b4876b06961e8c3e3819f01760f647db82ed052200fc67e8c2317d6305c80d8741183a308470e80e3026900fe5ff8c1103d61d04607403981ce1c8c3938729188e307c61a812d0072059c0ba834b033e02ec1ec8fb72366303201dc037000a0234062806903321c8c39387290076311c096803f02ea061c61a879117f500fe07391fb0e4a1c9c394812d00e605d40c3828f00ba2fea01dc08d000e1994062800d0dd600dc0738199000a47ec02c808d000e01a4391825300fa01c43b18f490076312c61c82bd02ce0d2c0cf83e718de079c7f78c7f0b4e304201dc0e723f601c43b287710e4e1ca401d8c25007e40640ba812c8077039c8fd80710eca1dc43b18f4901ce1c8c3938729025a05d401d8791012203ec070901b186500ee3938729025a061c3918bed03ca059c1a5819f07ce02da01bc0e7033200148fd80690e4a1c9c394825f006e1d943b8803b022a05d46d78187155e2fcc14791ba807700dc3b1819900d20314002800d18ce1bac6358001057a016460d81eb18d21d0462f85a70f62301a01bc199011a00140038c67248e126c630400d801a00dc0739345183600ec3918b24806f0034391872914ee039c0cc800523f602340628069006e0af407683d906ea0bc455987c31efa0e2468340ed818a0664034808d000a003401b87231fae0d2c0b380ed00762c92076c253182500ee3918023038e2ef201bc0e723f6311c60a803500e21dac3b687c70fee23144768c3f18921d0462582c10a22155c65581bd03b100d639287270e5200d401d8037007231045f78c25025e04b407180730812203a05bc7270e5204b4715818717d208ac5fa403f8e4e1ca40cb8bee801b06dc0738199000a47ec0468007018a003401f807d00e23f3c3b582bf0f8e0f7c179407d893604da006c2530019017601b8da5221d00fe391872914ee1c946b08bc2801b039c002808d018a01a412f80010e4a1c9c3948051025e04b45578187051e056c5f9400582b202dc5ee80c500d22f4c15e805d03322f8c076808d0e4e1ca44c5812d02ea00fc5f2800517ce144403e84d709b2137c5f08bcb231e2a2c88681870b7a2f34082810b191e3d0a002c18b011a06645f1806917a6017406282bd016e2f740ac87270e5204b401f8be502ea2f7c28680050e822f2c5ed8187001a2f3a0c5c08d03322f8c0348bd300ba031415e80b717ba05643938729025a00fc2d28be480fb2f640ac80c500d22f4c15e819917c603b404687250e4e1f242a9828f0fe21fd40398f810f8e2f4417889df07b20d2c7eb403f82ea143c0ef8bcf030e2f2c26f803f00f905660cc8be3016e)))) (q (q (ReplayFast.packedGroup 6 0xc74115866b001e022404080a10136021c42d84e2810f285c14083cf118e11ac46d400f82ce213c18e822b0cd6021c0074167863a213c021866b16fa01a435d807e810f1acc10b8840801f04fc3378566801b002c008884f063a0594692800d0e7e0e7438f83170e3a07c48cf8b8f24f500360b2816702da0034043871b0832003a110ca171d8a1ae435d90ab164901a618e866b0d662df432e821700d2173a007c6b3001e0884029863c82cf05940b34233815e4b340564231941a358453b422f834e0cf2075c0eb0ba5017653b805d148908ae29481f6844f050c0e185fb00ba087a112ce7b0b82366210fc8b9131d06662708198843715ec795410985c20c141808108838729146b089ee829f02f44e4898f0256070c01d879714ed02f64c7803b14ee02f4516821b148a0b9c09540bd843602f4522803b14ee04ac0b892f110d102f60088a1f131e053c3a8821b148a008452880bd08dd086e08b821b028a28b40958011143e487c4c7421b822e3902003c483000d08562308006842711ec003420b88fa001a104c47f000d081e240800680d701ac00342038a96001a0fbc5bd09a107d62de84d283e716f478b400d8bae00320f8c5db001907ae260800c83d31744006416582ca00320f3c611043d078e3088224805b002c01641df8d6211120ecc57f144d032606486f682af38b410141398e360dea075c6230ae1004642c8011027201642f682ad06aa405455384c101d504f693e85ce8273003409e81d6803323dc0114011827200ec0ab81430256004400c8a450086003453b854723fe4492008c1df0d720044516803b025629140ec8a7683bf04e4021815702863cb401d8a77148a04ac09c8043095e003400e8a2d03b30b9c469898e82f3070c8ba415780fe1acc522803b14ee04e4021813d14a2085c09585472112098415a808902f100fe45a803e827b006409cc139027a1ae407cca45007603e209cc85904e6173c09c868d1112050a09ec2730b9e4cac0a1813d148a2344656815723fd00e601c81d9259200320ecca77025607640038d1d0c8228b20ecc5b303af3934528406180721a9c1934039943e010c03086b900721d4441b874514260e9418f8e448073018453b80430d7e1af414790c7143e04ac26b8853145a0ba414c829b007a37a442287970756072401c41cf945a0ba42d98d0f000d018614790c7008629dc50f8061214228b2030c12b0ea244d40a188bb0b9e018432d85df1e2a001a0e5cf41000d05e686e934102f1046e3378142804f2c145ba89ad20e23f541d2802680bf25fc0e189dc807719cc02f811b0cd6050c00586610b9e00ec0e3ca45196227ba01dc66b0286198401d85ce838b1cc46e041bb801606ea0dfc13308ed06ee076845881bb037411f41b182663eca0d5c59513ed069e18d831914f506965098a1f1392372c516419d9392066e36589cc8333291410089ee832f0f74582418d809207bc78289ae804f009c1ef8b0482d32dac7d08a4481d705a435a8209114e03aa0c5cd61028505e601f8142808705e4591819715de0634021417982f206641e6832d073a05340c589bf206a2eea0ccc00b208e0c420bccbbb15de062c4df81c31e1e05e497b800c831b002c18880190319062e00583110316234c0068149004239345cb419780163e74188418d9f422e5a0c5cf9d15dd061e32e8a63061e0bec1b8417f88e212ec896417d8d6210fc026417b88961ac469384711b0e3bc20b8c5ed001905b6890800c81270cb404540398072024a018c0530061059e2ec800c82c712a40afc5d50019056e7e4800c82b3001c2d2818d03750546213800681d30c444e48a1f01d229da0a1c1430046002c536815913762c7c0df8bb5025a056c0a8415980462ed40a18b1f02b200347268b930b66001c0e383df208243cc1d28c9b1785056e84c9026803b00741534143801629b483a800b14da28cc0a14159801629b4469814282af16cc00341518042281a0a2d0150019050e7ce8aea823f330c196811f1aa50016002820a806700140194137800a1b9209ac005150504ce00292e28057001401540bd800a02f2097c0051f1d0486002907a823700146484117800a10c208ac00526ad040e0028dde81fb001494f40fb800a3dea079c005244d03be002891081db00148d640e7800a3c7a072c00521f50386002890281bb00140f940db800a18ea062c0051c6902ee0028edc816f001476940ab800a3b2a048c0050e71022e002872080fb0d0436580b280f72bc40838abb124a2742039c00b02be03cc07e86bb1ac22f02038c44b1a3232840dc87cf1aa2149c6f280aa809f001402884cc801b0034336804f00e201ec587404f80fa135c0068073000e16d40488543009e159c04586230852040a045c00d0b6a01f403980070116109c3368b808117013c00685b500fa135c03983810115024600685b500fa01cc00390dd0091022e336845300fa135c03980070ace39ac2a18545173901f6045804f00fa0034039866d231a001c0488b8517523c6c5d14091801a19b40398755000e04cc5848b9a811b06ec003407d81160034039800716ca271403e408b8b6a003203ec66d16dd01ee0bf800c80e300340bf8071173600343a6817080e719dc00640718cda0032027c673001900e63b881a4801b00e4038804f16e200345d28073085a) (ReplayFast.packedGroup 6 0xd60a185fb001d00ce00781431ac247fa018cfc30009006e6b08a77145a0174750400f801a00147e189ef02921a940a1800f13ee10b40d5400f801a28140028fc313de0524352814300764a1439a85f90bbe032c2e785b308722342002c09f001a00d4007801b009a052401884a9000a1c7c38e83330d321a7c07986b904c2021405d803300ca020c454899b00a61412019c00d007600d40a480310952001438e869f01761a6435c8069009a006c1cc8033010a1b7c38f80f30cde01040ef888f087e0282020c00f0076159c42d86010bf217046ca8d9d07b616440f7403380761a7c13086990d72003c1708e230f1e140c03281e70cde107c42d85930de22e62002c0bb001a052401884a9006a003c00d804d000a0e741d2809b0b9e00ec00588310d32050c301808b0066024c6a680b31dea01044e4403393ba32c45164005806a00340a4805705062ba471680310952003c0a68d6b0b8e177c3a5812700ce02740198505000a21840ef882e80cf015c0068149006a0a0c6b5800f007605342e385df0e961ae40338069977a28148508b1880cf003402680350036003c01d805704c205241418d6b029a171c2ef874b0d7201943498e2d02c201a45928b0500ce03941064069801a00ec005803500d2428400a8fa114ed015e01884a9001a00d4007801b0b9e002c0268149007602c434f869d26760e6c1d081430c061ae439e83a5029a022c07e80f900ae171a018c031001a00d400781490b9605341cf83a10e3a1a6c04dc73d0121015e77a809314fd00c60068035001e052401d85c50bbe3a5c2e5814d0062015c30e857d0d321ae4041866f013618e41298157014313f4063856e813705f431e885b083e1bb42708b7c81071ae400f802f001a0524141808504c200d4007801b0b9e013401d814300ca020c0938ae9062e3d5c39580b31a99015e01a800d001e17142ef85cb029a3a5c026801b01720a04042803b0136223c02880568137002c01a800d001e17142ef85cb029a00c474b801b0b9e01340a4803b073a0e94048873d10621a640a186030116024c53f877b1459024e0a185cf0136353404980b30ef6272204dcab314ee2ec46834093a2aa17dc750408b940a32c40954069941a4a1437640658b9e00ec005814301f23bd44e680b315663a6c53f4057a55a011475c819f04bd00c674b801b001a05241418281010a00ec005901b0d2e1d2c1e88393011604bc01884bf01ae0444063403180ae026c0738ecc8037003401a809f001e002c0a4803b0cba4c6425491e300ca0a0c36d86170036039c064400f8aea003a00dc01b030617142e585df029a054c95680ff006101960a184a90cca216c16481990c5500d6026803b00160c9c01a865d001a01a4006807c806b00340a4804d0076173c0498065139a0c6439580a1006a050a050ca05141a01c40ca89ee80cb00340a48327009a00ec0508143018a01c40328ab314fe05ac54840718b6601c2032c00d02920c9c049803b0142050c06286110232341c33781fd00e205bc31e885b16fa107c22884e10302019208cc00d0292046400681490cde01c40ca8b048233341c75081fd0892080a062cbbd16320ba4337807110b61bca050c62300763e6a049c00d00160c9c01d8069939229dc0e7812a8083173c395803b001629dc174885302863d5c4688d4d0b8a0f8c8508323064210140208517039206f436181dc809b00340a4832d216642bc6618161050601340918136809b441400683cd009a261c0a4806902a6050c006800b02d201e4216800e80f3173c468814280d3330c1968ae9024e42bc34a828100f2027400285030a0a2264417404d801600ec0068a33012242cc0b290af050209840a681490bbe1cec026807902863c244fb81ef173229441748896809b002c1e681391e12024c4fb8a510c22062a007c01513ed003600780a1216605340b290af04c2003402686b9130e177c010806881430284006c00f001a1e0c0a140a180420034007800b002200ec040809f82ca051204dcfa9255902060a1808115222dac18c85751c0e173c33282c91149021e21688008103020408c8e72810312bc7968081164e22945cc40818d7620042e78665087101a678488c116d501360068143226a003e04f8042801b1acc05d831d109e00340078217009a0cb4857898704c201a42e7930f0cb6047c062915880d31ae445d8042809b067c10b866b001a003c03486b3063a002c008884f0086020404382b70142026c93d804d11de07d40b0866f02ad026e335800d001e01a410b884f0016010c00886b30102021c158831d01360314206843b0732055e2b38156813719ac0068069042e213c005804300221acc040808701360adc050831d2159026e2ce82ea810f030c06a831d05c219742e7822115220c64703857500422daa040c2170cd6003400786b3109e010c18e81f70102026c15b82e11c5e021c32e83a51441026e359800d001e085c040884f063a07dc33580690142026c2b680d702ba0f44446804d0876055e42d82251ce9021e0cb83dd095e2c941f28b1881030a041e78a2f056101a63598234801f020486b800f010e01fc33585df109e010c03484af116e02266d38b9880d3213c021866b063a2df435d8068810f1acc42787bb08a2110439f8229114502060d78156801f213c0218167095e)) (q (ReplayFast.packedGroup 6 0x16cc2b385b5001200840a185b3005a005a00dc023033a08040304007800e002c00d92870b6616d402580390012050c01d80691b1e01ac02882470cf237e49b1806480d71d44081806e80d316d4003800b001200e43a88143077e040c02880648037001c01c85b5001600240a18021001e00ec19386a700ca006c5d88a0500cf1bb435c92f310d1019674380428097001c01c800b0b6a00242d98df1009600848e080e10cf21d444ea92cd13c1012e2da800b0096000c011822f00c304ac52c898e80a316d400481430006008400d819c8097001c50180398b6a002c0048003033e37c401c800f009500e62da80090286008c010802f8036281447b89dc803700ec1008038800f002c00485b50036003c01081430b66000c017808b00a239cc03c80690c7e284c4e48a1f063e139c2fc862b052a001c27084b9072101465488a45209627ba017c0090b6a006c00781430b6610e4042401b8b6a002401081430b66006c016c4390385006e04580651ac2087c52240178cc201e2004c66b0012005c3de863111f9005e00b86b11a3216d400480510006049457980050372485c07240178b6a16cc00d885b0ace005c08e81250012000c016818f0c6218dc12a820d000a019c90b80fa805b094c004401b8c72002200bc0090c72002400b90690f7a16d402885b30006159c42d804b015229a40949287021a006c2d68df503c6094c033401ba12e00b200bc217001319ac00d85b3002e2984358844b1ad205f49349149201600240898ef101c601c2004c5b308961ac475d852301ea14140048a3b0289005e01780170b6616d4001856710b6012e0cf81db04de3712017c59d24d201bc2ce92690b6616d400180a9002e29a401691d50d660872016c829045e03a200bc0170b3a49a200bc5b5004600840018043005e005c335812500f6069200bc11d024600bc2da85b30cd60494010801b000601dc4778ca30ace216c2ce863d0e6a005c74492cd0466457c01640178c7a1cd43358021000601dc651865d11fa3a2490b85b50b9e16cc12c824704ba216c2b38043004600840ba804b1bf248fc29886e70bbe438c0b880c1041e02b40db806100d6005c64089ee80d7008c0358b550416396c6fe87911a5901862638e28809712448c8874908ee14f40ea813b028e373c1058dd2805f00840a4401b8b6a006c0178021006701040a4402f8006006c085822d1fce3ccc80f80d114d204a4228926907461c7493d8f00803716740018e2b021616cc2da9269045a169c799815b017e034c00d871d19c20fdc93d8d0503ee055c7c58343066d006e090862d0006398c085857b024223bc02588471e6603446a9822d0b4e056c06992690c2600246508fe70a0a19ac2da85b310b61b9c6c780328007006c336800300360dd41e28751030e0fe2016c0671c6638fc09f81a08007006c001802f0096048c01680330a6a044c04d403384de19ac019402f803619740018061023a01cc057826504de076c00d8a89021a0504017802d001615ec04181f1012616942108099013719ac42d40999bb637542e08d84812709bc0ed8d730bbe19ac2b3885b1b9e342c71440838af60f8436a407380c20474132801b021a00b400186b11e9a197400d86b1151200bc8a48d7300e314a4004814480c300b400d800b000604a433580611a321ac4651844b000a2bcc0388043222a083432e8243049e05fc2e7817b0c16095c25481eb00e6044c78881851f2606d40fd86b90cfd01ce3da856f1bca03d4041406780ce39aa038c0710035018600d802d001604a433580030af6018490880410c220e3c35289e906d207f408a81e103c6104c962885b0346019e66c820b1ce1018600581290006052400d866b0006008c005808500f628b4095908f14ed00b6337801b801616d400d85b3005a0184091811d00ce000c2bd803b00e637843538e7913d101ce01d80230286010c30390d70126173c039868100f6431a049c239024624ec07781d91502028a03dcf9d00f5006e0018067028600b403489c90076006a034cd6100d1022e5028d61025502165228f9d159d00b671e80610b3a0214016837500063e4c2d981d50b4e03843db83ad09fe14a44db8679014a08f41b5402d810a15ec030859d0b4e16cc091811d1cde022c77b8375005a295c33c8191014a292a045c061010a16742d98067023a06140d681f303d2038428284ff0e6a49fc7a3408580c2021473785c8810b01842ce85b302463b641ba8158810707cc0c4406180c2019c00180f70b66008c0a18083010a35840e0812a810b02640a5820714b10186033803b0006099407b85b30c1a008c0a1806103b609bc6d68bb10132080c52c40618006019c01d85b30286020c6b08a7700c2089a041c9c900d33e744e840678006003c0a1803b0b66019c2e78a33046209bc04582030c01019e007832d0b5a1f4402180230006050c1378e730296081c019c60100662812032c02314b225fa02ec9c9070a00e202bc04d14a2421c08d404d94a205442c74041801e1a94002403582a22292007c00f000900ce58c87971779003e005800d02921a8c01880330286003c00d8015006a47642e74035a59e071a00dc5b3003500ce018800b1466003c0a18033006a16cc21c8826806b00d4005800d029221641df82188067002c01980410b2a2942020c00b0066) (q (ReplayFast.packedGroup 6 0x3f402c8211107a0a140048007005100262f985250079001e01d8211005e097c00081b70ade03d4066804b000e00e401e83630d721bd401b8049039627d2003c0250b4e1bd401b80350fc20122002c08d009e008a000c0150006009401d8011002e00140008007001a015c4a787e10041001e005820302560124365805e800300ec000856700ae0032002c0110076006c0008025000e002c002800900b6011c01f8041008601140df859f0056003c06e908104bd00160088017003600040058007000a096c00e801f005a009c026915e805b009498d402784c6084c02e401f804a00ec00f802b0266161403a81ed01820112002c01100360004003800b000a01440d88053001d0016012800b01aa001416c81bf04be003c02a81ba8037009401d8011000e002c2b38de50352006c02090cb0b3e037412f80ab004a016441e402180422eca00cc5671d01005e0038003002200d401d801701be009a00bc00b000600640188033005a080c0008567025a015c7ce80168033006401a402f820200ba02fc0df1541017672f8e4907b636fa029c05312b604c42298057037500160e8800480130024666405b8012073400240578d0a0012028c00902aa0012027c0090f69013600483d6809700244aa404792ba0012022c0091331010e0048cd680830024802403f80123ea201ed093000900e650e8004806b00240f7403380122c72018c009162900be0048314805b0024514402780122c6a012c72d0009005e0048ab680271cc40024001800a19dc002800b004a39ac00080170cda198c693800301d613fc27e86a7026a4432000c00b002e025c012808d1f82095412d8d23049237c4727800100261b2c4ef402594e633ec31780e6802f0024002800b002e371400880250006262c7d4872d0122009c31a8cfa804f375c04640178022002c01289a3012a005a012c0050016009402285b71436393c7e08d2322be036406180032346043c2c381051316359c02d824904aa011c05b80011be239ac73881e51bb20af401e8403042a074c03140258016042c00191a28047001439881c51fd2082c6df4021809200dc0d94009800a0e04004401d81da1f1200dc00502e644ca004c00300760074501800900362b5a004c6a1067a002200ec005003a19dc1018066803b280c083801b9f3a002200cc03711a1005e2d4808c802b19b400240118cee0012004c0050cee000c005812b0012080c05d80110d5a293c3588a6b006e1a9c7398310802300140058677001219cc0364009800a0e0400485a70eaa00541fd8e3d1fcd0026002800d032619dc3aa8381002a39bc1ff825b0012004200ac1b7001618040954011800a4bac39889a2801b002c001812c8013081400240078cc600160018007001a0044374800b000a01740048a1e800f001c08b8004800f005c01d800b000a003405e8015000e287a00bc0050062002c00b800d143d005e01d80170d6a003400a4017801600ec0068a2d14a20054053812b0046006446590f31c9a14d417085df02da3dc421980b50c490056005805c802300ec0058a77001b3e840118049001a26bc7ce8ad920ee053485990b8801b00540674005800600147ce800b001a47fc0a1866f00210036006800b148a005c40084a903ae002c522817100ae15cc0af40118016003400b8011148a2944026803502a215cc0b881631001005e01d800b14ee00467ce8004801b00140058f9d025500160028009001a393400d400d959e00144e8800b143e00ec57881070a8e00340d38a7b067603c40ca804300fe1aec84482910de1003601d8af1020e151c43a85c9157637a487a83a500410016002800d159e00ec021810715e2151c09e80430cba050c739842d0035003600e80030086005c00690af04c20f3400580110e12008635c81710e950036006800b002200ec120802500421b2c55982e714fd00863658990802f002c008800d0086005c25780270481005e0058011002e050c69290b50482008435c873d0cfe3aac386826120f23a92010c00d0042177c3a583a5007e0632012c00b011d008601d800b0112092c04781ef02f226ba00bc03b0c4614e413090af01010016002866f000616ea002c143000a2b3c00b85cf259e006e0018ad8802f1aa40a18005159e041c01d8af1263212a4001808715b100163548005001621240088143138607f448682e102121b2c54890a515490056020800d0291003e0078cd30412399a007c213040e3352004c033000e000c00480151466003a00ac97f140a017c0fc90b3001f001c0cd800300133e8400a40078016001c00481b704d100260038e97154604aa003c14f1459000e0108009000615ec02740038b6a00240a185b30006001c01d800b0042005c00781ff2096080c5594017941a080c502400f8256080c53b40078016009400b800f000e000c2da819f0012050c2d987b504de36ac010801a804b036c0034017802e4254010806b0b6a0024001807d00ba287a007c017000e00ec01283270b66000c27c84eb1bca0474007821b209d003e2d98de5001216d4007857b005900962da80090b66001c00b857b0076003c01284f909d637943da811d005b06240f9817102bd009600b8123000e16cc01282230dfd009600185b5033e16cc0048007002e008401d8023001e050c6f287b5005e3ccc0124017800e) (ReplayFast.packedGroup 1 0x98011002a05dc0018001001600148d1824910e10016005898b000e00540024007805a19342d2803c800b002c874812d004a00ec00c8005011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34641 : (runProg 6 (evenMask 217) (s34641,get4 s34641 0) p34641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h74 h76 h84 h94 h107 h108 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s34641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3757,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z882,(R Z5292 u112 112),Z882,Z882⟩,⟨Z1659,Z6178,Z1659,Z1659⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z7554,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4454,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1064,Z5443,Z1064,Z1064⟩,⟨Z1831,Z6717,Z1831,Z1831⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7771,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4688 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1219 84),Z5595,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1973,Z6911,Z1973,Z1973⟩,(R u116 Z2916 116)⟩,⟨⟨(R u74 Z679 74),Z4942,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u84 Z1438 84),Z5762,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2119 121),Z7295,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4043 u60 60) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,Z5340,Z909,Z909⟩,⟨Z1713,Z6338,Z1713,Z1713⟩,⟨Z2556,Z7606,Z2556,Z2556⟩⟩,⟨⟨Z290,Z4494,Z290,Z290⟩,⟨Z1105,(R Z5488 u112 112),Z1105,Z1105⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6780,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u74 Z483 74),(R Z4774 u76 76),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u57 Z1250 57),(R Z5645 u60 60),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2010 71),(R Z6995 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u71 Z733 71),Z4992,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5823,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7371,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4286 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),Z5369,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1746,Z6418,Z1746,Z1746⟩,⟨Z2629,Z7668,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z321 71),Z4539,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z5524,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1902,Z6818,Z1902,Z1902⟩,Z2831⟩,⟨⟨(R u107 Z535 107),(R (R Z4811 u60 60) u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z5680 u112 112),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2038,Z7196,Z2038,Z2038⟩,(R u127 Z3257 127)⟩,⟨⟨Z771,(R Z5054 u60 60),Z771,Z771⟩,⟨Z1584,(R Z5858 u60 60),Z1584,Z1584⟩,⟨Z2310,(R Z7446 u28 28),Z2310,Z2310⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4342 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z5399 u112 112),Z1023,Z1023⟩,⟨Z1771,(R Z6538 u28 28),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7734 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4624 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5567 u112 112),Z1182,Z1182⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6850,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u127 Z2866 127)⟩,⟨⟨Z631,(R Z4856 u76 76),Z631,Z631⟩,⟨Z1379,(R Z5703 u60 60),Z1379,Z1379⟩,⟨Z2069,(R Z7249 u28 28),Z2069,Z2069⟩,Z3326⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5248,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6006,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2403,(R Z7502 u28 28),Z2403,Z2403⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),(R Z5305 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1674 1),Z6202,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2515 57),Z7572,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z247,Z4470,Z247,Z247⟩,⟨Z1073,Z5448,Z1073,Z1073⟩,⟨(R u116 Z1847 116),Z6725,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2748,Z7784,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z405 1),(R Z4703 u60 60),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1223,Z5611,Z1223,Z1223⟩,⟨Z1977,Z6940,Z1977,Z1977⟩,Z2924⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4947,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1464,(R Z5768 u112 112),Z1464,Z1464⟩,⟨(R u121 Z2126 121),(R Z7310 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4106,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,Z5346,Z935,Z935⟩,⟨Z1724,Z6358,Z1724,Z1724⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7618,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z294,Z4504,Z294,Z294⟩,⟨Z1114,Z5495,Z1114,Z1114⟩,⟨Z1871,Z6786,Z1871,Z1871⟩,(R u126 Z2807 126)⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R (R Z4782 u60 60) u76 76),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R u121 Z1270 121),Z5655,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2018 71),Z7011,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z742 71),Z4999,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1555,Z5832,Z1555,Z1555⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7387,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4295,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5375 u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1752,Z6438,Z1752,Z1752⟩,⟨(R u116 Z2642 116),(R Z7689 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4548 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z5528,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1909,Z6831,Z1909,Z1909⟩,(R Z2849 u63 63)⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R Z4824 u60 60) u76 76),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R Z1336 u94 94),Z5684,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2046,Z7204,Z2046,Z2046⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z778,(R Z5206 u60 60),Z778,Z778⟩,⟨(R u127 Z1589 127),(R Z5869 u60 60),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7455,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3551⟩⟩,⟨⟨⟨Z141,Z4379,Z141,Z141⟩,⟨Z1038,Z5404,Z1038,Z1038⟩,⟨(R Z1791 u43 43),(R Z6558 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2704 116),(R Z7742 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4644 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,Z5574,Z1197,Z1197⟩,⟨Z1951,Z6860,Z1951,Z1951⟩,Z2878⟩,⟨⟨Z641,(R (R Z4866 u60 60) u76 76),Z641,Z641⟩,⟨(R Z1391 u123 123),Z5714,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2078 u112 112),(R Z7256 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3355⟩,⟨⟨(R u1 Z823 1),Z5253,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1639,Z6034,Z1639,Z1639⟩,⟨(R (R Z2427 u43 43) u63 63),Z7516,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3967 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,Z5323,Z899,Z899⟩,⟨(R u65 Z1695 65),Z6230,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),(R Z7589 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z268,Z4476,Z268,Z268⟩,⟨Z1077,(R Z5462 u60 60),Z1077,Z1077⟩,⟨Z1851,(R Z6754 u28 28),Z1851,Z1851⟩,⟨Z2757,Z7820,Z2757,Z2757⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4722 u60 60),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u84 Z1227 84),Z5627,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1987 7),Z6954,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z713 7),(R Z4964 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5776,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58) u170 170),Z7337,(R (R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58) u170 170),(R (R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58) u170 170)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4227 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z5353,Z943,Z943⟩,⟨Z1731,Z6374,Z1731,Z1731⟩,⟨(R u116 Z2590 116),(R Z7646 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4508 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1124 u94 94),(R Z5504 u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1885,Z6795,Z1885,Z1885⟩,(R u126 Z2815 126)⟩,⟨⟨(R u74 Z491 74),(R Z4789 u76 76),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 Z1277 121),(R Z5661 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2023 71),Z7024,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R u71 Z749 71),Z5030,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1574,(R Z5839 u112 112),Z1574,Z1574⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7413 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3505⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4303,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1010 84),(R Z5380 u60 60),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1758,Z6470,Z1758,Z1758⟩,⟨(R u116 Z2649 116),(R Z7696 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4568,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5543,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1921,(R Z6839 u28 28),Z1921,Z1921⟩,Z2854⟩,⟨⟨Z615,(R Z4839 u76 76),Z615,Z615⟩,⟨Z1358,(R Z5690 u112 112),Z1358,Z1358⟩,⟨Z2052,Z7219,Z2052,Z2052⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z783,(R Z5233 u60 60),Z783,Z783⟩,⟨(R u127 Z1595 127),Z5974,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2336,Z7468,Z2336,Z2336⟩,Z3611⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4414 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1047,(R Z5410 u60 60),Z1047,Z1047⟩,⟨(R u107 Z1802 107),Z6602,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u116 Z2709 116),(R Z7749 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4659 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u20 20),(R Z5584 u60 60),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1957,Z6871,Z1957,Z1957⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z649,(R (R (R Z4887 u60 60) u76 76) u112 112),Z649,Z649⟩,⟨(R u84 Z1422 84),(R Z5730 u60 60),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2082 u112 112),Z7267,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3373⟩,⟨⟨(R u65 Z849 65),Z5269,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1650,Z6058,Z1650,Z1650⟩,⟨(R u127 Z2441 127),(R Z7526 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4022 u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z904 84),(R Z5333 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1703 65),Z6306,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z7594 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z286,Z4489,Z286,Z286⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5483,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1857,Z6759,Z1857,Z1857⟩,(R Z2766 u125 125)⟩,⟨⟨(R u65 Z431 65),(R Z4739 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R (R Z5636 u60 60) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1995 7),Z6976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z720 7),(R Z4977 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1490,(R Z5786 u60 60),Z1490,Z1490⟩,⟨(R u108 (R u74 Z2166 74) 108),(R Z7357 u28 28),(R u108 (R u74 Z2166 74) 108),(R u108 (R u74 Z2166 74) 108)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4246 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z5358,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1739,Z6398,Z1739,Z1739⟩,⟨(R u116 Z2602 116),Z7661,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4528 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5517,Z1129,Z1129⟩,⟨Z1897,Z6810,Z1897,Z1897⟩,Z2825⟩,⟨⟨Z499,(R Z4794 u76 76),Z499,Z499⟩,⟨Z1288,Z5667,Z1288,Z1288⟩,⟨Z2032,Z7189,Z2032,Z2032⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z761,Z5044,Z761,Z761⟩,⟨Z1580,(R Z5847 u112 112),Z1580,Z1580⟩,⟨(R u108 Z2282 108),Z7428,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4308 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5393,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1762,Z6510,Z1762,Z1762⟩,⟨(R u116 Z2693 116),Z7712,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z334,(R Z4581 u60 60),Z334,Z334⟩,⟨(R u71 Z1172 71),(R Z5549 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1925,(R Z6843 u28 28),Z1925,Z1925⟩,(R u127 Z2860 127)⟩,⟨⟨Z623,(R (R Z4847 u60 60) u76 76),Z623,Z623⟩,⟨Z1369,(R Z5696 u60 60),Z1369,Z1369⟩,⟨Z2057,(R Z7228 u28 28),Z2057,Z2057⟩,Z3318⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5241,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1606,(R Z5990 u28 28),Z1606,Z1606⟩,⟨(R (R Z2345 u110 110) u125 125),Z7478,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4427,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,Z5418,Z1054,Z1054⟩,⟨Z1818,Z6634,Z1818,Z1818⟩,⟨(R u116 Z2713 116),(R Z7758 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4679,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,(R Z5591 u112 112),Z1212,Z1212⟩,⟨Z1966,Z6903,Z1966,Z1966⟩,(R u116 Z2909 116)⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R Z4899 u60 60) u76 76),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1429 84),(R Z5745 u60 60),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2102 57),Z7278,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3380⟩,⟨⟨(R u65 Z856 65),(R Z5285 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1654 u94 94),Z6078,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z7541,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,(R Z5294 u112 112),Z883,Z883⟩,⟨(R u1 Z1663 1),Z6182,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z7556,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4462 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,Z5444,Z1067,Z1067⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z6719,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7776,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z386,Z4695,Z386,Z386⟩,⟨(R u84 Z1220 84),(R Z5596 u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1974 u110 110),Z6920,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2920⟩,⟨⟨Z680,Z4944,Z680,Z680⟩,⟨(R Z1443 u76 76),Z5763,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7301,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4044 u60 60) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,Z5342,Z910,Z910⟩,⟨Z1718,Z6346,Z1718,Z1718⟩,⟨Z2560,Z7607,Z2560,Z2560⟩⟩,⟨⟨Z291,Z4501,Z291,Z291⟩,⟨Z1106,(R Z5490 u112 112),Z1106,Z1106⟩,⟨(R u108 Z1862 108),Z6782,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u74 Z484 74),(R Z4778 u76 76),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u57 Z1251 57),(R Z5648 u60 60),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2012 71),(R Z6996 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z736 71),(R Z4995 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1499 u125 125),Z5825,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7377,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4287 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5370,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1749,Z6422,Z1749,Z1749⟩,⟨Z2632,Z7673,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z4542,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5525 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1903,Z6823,Z1903,Z1903⟩,Z2832⟩,⟨⟨(R u107 Z538 107),(R (R Z4819 u76 76) u112 112),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u74 Z1317 74),Z5681,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2041,Z7199,Z2041,Z2041⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z774,Z5196,Z774,Z774⟩,⟨Z1585,(R Z5860 u60 60),Z1585,Z1585⟩,⟨Z2313,(R Z7447 u28 28),Z2313,Z2313⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4362 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,(R Z5400 u112 112),Z1025,Z1025⟩,⟨(R Z1787 u43 43),(R Z6542 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7735 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4631,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,(R Z5568 u112 112),Z1184,Z1184⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6851,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u127 Z2868 127)⟩,⟨⟨Z632,(R (R Z4857 u60 60) u76 76),Z632,Z632⟩,⟨Z1384,(R Z5705 u60 60),Z1384,Z1384⟩,⟨Z2072,(R Z7250 u28 28),Z2072,Z2072⟩,Z3351⟩,⟨⟨Z811,Z5250,Z811,Z811⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6010,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2423 u43 43),Z7506,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),(R Z5308 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1689 65),Z6210,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R Z7578 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z263,Z4473,Z263,Z263⟩,⟨Z1074,Z5449,Z1074,Z1074⟩,⟨Z1848,Z6726,Z1848,Z1848⟩,⟨Z2749,Z7798,Z2749,Z2749⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4704 u60 60),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1224,Z5614,Z1224,Z1224⟩,⟨(R u7 Z1981 7),Z6941,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2928⟩,⟨⟨Z705,Z4948,Z705,Z705⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5769 u112 112),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2128 121),Z7314,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4115 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),Z5348,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1726,(R Z6362 u28 28),Z1726,Z1726⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7620,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z295,(R Z4505 u60 60),Z295,Z295⟩,⟨Z1118,(R Z5497 u60 60),Z1118,Z1118⟩,⟨Z1873,Z6787,Z1873,Z1873⟩,(R u126 Z2809 126)⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4786 u76 76),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u121 Z1271 121),Z5657,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2019 71),Z7016,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z745 71),(R Z5000 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1556,(R Z5833 u60 60),Z1556,Z1556⟩,⟨(R u107 Z2226 107),(R Z7401 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3500⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4298,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1007 84),Z5376,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1755,Z6446,Z1755,Z1755⟩,⟨(R u116 Z2643 116),(R Z7690 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4562 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),Z5529,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1914,Z6832,Z1914,Z1914⟩,(R Z2850 u63 63)⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R Z4826 u76 76),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z1341,(R Z5685 u60 60),Z1341,Z1341⟩,⟨Z2047,(R Z7205 u28 28),Z2047,Z2047⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z779,Z5214,Z779,Z779⟩,⟨Z1591,Z5954,Z1591,Z1591⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7461,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3608⟩⟩,⟨⟨⟨Z159,Z4399,Z159,Z159⟩,⟨Z1041,Z5405,Z1041,Z1041⟩,⟨(R u107 Z1793 107),(R Z6566 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7743 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4650 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1202,(R Z5575 u60 60),Z1202,Z1202⟩,⟨Z1953,Z6862,Z1953,Z1953⟩,Z2888⟩,⟨⟨Z644,(R Z4877 u76 76),Z644,Z644⟩,⟨(R Z1392 u123 123),(R Z5715 u60 60),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2079,Z7259,Z2079,Z2079⟩,Z3357⟩,⟨⟨(R u65 Z843 65),Z5255,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,Z6042,Z1640,Z1640⟩,⟨(R u107 Z2438 107),Z7517,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3996 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z901 84),(R Z5325 u60 60),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1698 65),Z6294,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R Z7590 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z269,Z4484,Z269,Z269⟩,⟨Z1079,(R Z5471 u60 60),Z1079,Z1079⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6756,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2758,Z7822,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z424 65),(R Z4723 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1228,(R Z5630 u60 60),Z1228,Z1228⟩,⟨(R u7 Z1990 7),(R Z6961 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z714 7),(R Z4972 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1484,(R Z5777 u60 60),Z1484,Z1484⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z7347,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4231,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z945 84),Z5355,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1732,Z6378,Z1732,Z1732⟩,⟨Z2596,(R Z7647 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z314 7),Z4514,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),(R Z5506 u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1893,(R Z6796 u28 28),Z1893,Z1893⟩,(R u126 Z2816 126)⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R Z4791 u76 76),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R u121 Z1279 121),Z5664,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2024,Z7026,Z2024,Z2024⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z751 71),(R Z5034 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1577 u63 63),(R Z5840 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7416,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3506⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4305 u60 60),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5390 u112 112),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1759,(R Z6494 u28 28),Z1759,Z1759⟩,⟨Z2651,Z7699,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z331 71),Z4571,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5545,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1922,(R Z6840 u28 28),Z1922,Z1922⟩,Z2855⟩,⟨⟨Z618,(R (R Z4842 u76 76) u112 112),Z618,Z618⟩,⟨Z1360,(R (R Z5691 u60 60) u112 112),Z1360,Z1360⟩,⟨Z2053,Z7221,Z2053,Z2053⟩,(R u126 Z3301 126)⟩,⟨⟨Z787,Z5235,Z787,Z787⟩,⟨(R u127 Z1597 127),Z5978,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2339,Z7469,Z2339,Z2339⟩,Z3613⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4415 u60 60),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1049,Z5412,Z1049,Z1049⟩,⟨Z1803,Z6610,Z1803,Z1803⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7753 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4666 u60 60) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1208 u20 20),Z5587,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1960,Z6873,Z1960,Z1960⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z651,(R Z4891 u76 76),Z651,Z651⟩,⟨Z1424,(R Z5732 u112 112),Z1424,Z1424⟩,⟨Z2083,Z7271,Z2083,Z2083⟩,Z3375⟩,⟨⟨(R u65 Z851 65),(R Z5270 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1651,(R Z6062 u28 28),Z1651,Z1651⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7533,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4030 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),Z5334,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1704 65),(R Z6310 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z7596 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z287,Z4490,Z287,Z287⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5484,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6764,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u74 Z472 74),(R (R Z4749 u60 60) u76 76),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u57 Z1242 57),Z5638,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1996 7),(R Z6982 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z722 7),Z4979,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5817 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u74 Z2171 74),Z7364,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4247 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5359,Z958,Z958⟩,⟨Z1741,Z6406,Z1741,Z1741⟩,⟨Z2605,Z7662,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z318 71),Z4530,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5519 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1898,Z6811,Z1898,Z1898⟩,Z2826⟩,⟨⟨Z514,(R Z4795 u76 76),Z514,Z514⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5668,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2033,Z7191,Z2033,Z2033⟩,(R u127 Z3245 127)⟩,⟨⟨Z765,(R Z5045 u60 60),Z765,Z765⟩,⟨Z1581,(R (R Z5848 u60 60) u112 112),Z1581,Z1581⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),Z7438,(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4322,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5394,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1763,Z6514,Z1763,Z1763⟩,⟨(R u116 Z2695 116),Z7713,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4582 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5562,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1928,(R Z6847 u28 28),Z1928,Z1928⟩,(R u127 Z2862 127)⟩,⟨⟨Z625,(R Z4849 u76 76),Z625,Z625⟩,⟨Z1370,Z5698,Z1370,Z1370⟩,⟨Z2059,Z7232,Z2059,Z2059⟩,Z3319⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5243,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1614,Z5994,Z1614,Z1614⟩,⟨(R (R Z2346 u110 110) u125 125),Z7480,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4446,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R Z5429 u60 60),Z1056,Z1056⟩,⟨Z1819,Z6654,Z1819,Z1819⟩,⟨Z2719,(R Z7760 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z367 71),Z4682,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1213 84),Z5592,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1969,Z6905,Z1969,Z1969⟩,(R u116 Z2910 116)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4901 u60 60) u76 76),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1431 84),(R Z5748 u60 60),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7280,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3382⟩,⟨⟨Z859,Z5286,Z859,Z859⟩,⟨(R Z1655 u94 94),Z6082,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R (R Z2476 u44 44) u46 46) u176 176),Z7546,(R (R (R Z2476 u44 44) u46 46) u176 176),(R (R (R Z2476 u44 44) u46 46) u176 176)⟩,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R (R Z5296 u60 60) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1666 1),Z6190,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z7568 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4463 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,Z5446,Z1070,Z1070⟩,⟨Z1845,Z6720,Z1845,Z1845⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7777,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z387,Z4699,Z387,Z387⟩,⟨(R u84 Z1221 84),(R Z5606 u60 60),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z1975 u110 110),(R Z6922 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u74 Z683 74),(R Z4945 u112 112),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1447,Z5765,Z1447,Z1447⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7302,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4098,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,Z5344,Z915,Z915⟩,⟨Z1720,Z6350,Z1720,Z1720⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7612,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z292,Z4502,Z292,Z292⟩,⟨Z1108,(R (R Z5492 u60 60) u112 112),Z1108,Z1108⟩,⟨(R u116 Z1863 116),(R Z6783 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u74 Z485 74),(R Z4780 u76 76),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u121 Z1265 121),(R Z5650 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2013 71),Z7003,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z739 71),Z4996,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,(R Z5826 u60 60),Z1553,Z1553⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7383,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4291,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5371 u60 60),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1750,Z6426,Z1750,Z1750⟩,⟨Z2633,Z7675,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z324 71),Z4543,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z5526,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1905,Z6824,Z1905,Z1905⟩,Z2838⟩,⟨⟨(R Z540 u76 76),(R Z4822 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u74 Z1322 74),Z5682,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2042,Z7201,Z2042,Z2042⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z775,Z5202,Z775,Z775⟩,⟨(R u127 Z1586 127),(R Z5864 u60 60),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7448 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4363 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,(R (R Z5401 u60 60) u112 112),Z1028,Z1028⟩,⟨Z1788,(R Z6546 u28 28),Z1788,Z1788⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7736 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4642 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,(R (R Z5570 u60 60) u112 112),Z1191,Z1191⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6857,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u127 Z2869 127)⟩,⟨⟨Z635,(R Z4860 u76 76),Z635,Z635⟩,⟨(R Z1389 u123 123),Z5709,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2075,(R Z7251 u28 28),Z2075,Z2075⟩,Z3352⟩,⟨⟨(R u1 Z814 1),(R Z5251 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,Z6018,Z1637,Z1637⟩,⟨(R Z2425 u63 63),Z7507,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3927,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R Z5310 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1692 65),Z6214,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),Z7582,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z266,Z4474,Z266,Z266⟩,⟨Z1075,Z5451,Z1075,Z1075⟩,⟨(R u108 Z1849 108),Z6748,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2752,Z7803,Z2752,Z2752⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4711,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u84 Z1225 84),(R Z5615 u60 60),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1984 7),(R Z6949 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z707 7),Z4949,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5772 u60 60) u112 112),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2136,(R Z7322 u28 28),Z2136,Z2136⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4116 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R Z5350 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1729,Z6366,Z1729,Z1729⟩,⟨(R u116 Z2587 116),(R Z7633 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z296,(R Z4506 u60 60),Z296,Z296⟩,⟨Z1121,(R Z5501 u60 60),Z1121,Z1121⟩,⟨Z1876,Z6788,Z1876,Z1876⟩,(R u126 Z2812 126)⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z4787 u76 76),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u121 Z1274 121),Z5659,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2021 71),Z7017,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u116 (R u108 Z3114 108) 116)⟩,⟨⟨(R u71 Z746 71),(R Z5010 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1558,(R Z5835 u60 60),Z1558,Z1558⟩,⟨(R u107 Z2228 107),Z7403,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4299,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),Z5378,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1756,Z6450,Z1756,Z1756⟩,⟨(R u116 Z2645 116),(R Z7691 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4564 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5530 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1919,Z6833,Z1919,Z1919⟩,(R Z2851 u63 63)⟩,⟨⟨Z599,(R (R Z4836 u60 60) u76 76),Z599,Z599⟩,⟨Z1353,(R Z5687 u112 112),Z1353,Z1353⟩,⟨Z2048,Z7209,Z2048,Z2048⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z780,(R Z5220 u60 60),Z780,Z780⟩,⟨(R u127 Z1592 127),Z5966,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2332,Z7462,Z2332,Z2332⟩,Z3609⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4403,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1044,(R Z5406 u60 60),Z1044,Z1044⟩,⟨(R u107 Z1796 107),Z6578,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7747 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4651 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),(R Z5579 u60 60),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1954,Z6863,Z1954,Z1954⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z646,(R (R Z4881 u60 60) u76 76),Z646,Z646⟩,⟨(R Z1393 u123 123),(R Z5725 u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2080 u112 112),Z7265,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3359⟩,⟨⟨(R u65 Z845 65),(R Z5256 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1642,Z6046,Z1642,Z1642⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7522 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4002 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),Z5328,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1700 65),Z6298,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R Z7591 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z270,(R Z4486 u112 112),Z270,Z270⟩,⟨Z1082,(R Z5481 u112 112),Z1082,Z1082⟩,⟨(R u108 Z1853 108),Z6757,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2761,Z7834,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z427 65),(R Z4724 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1232,(R Z5632 u112 112),Z1232,Z1232⟩,⟨(R u7 Z1992 7),Z6965,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z716 7),Z4973,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1485,(R Z5781 u60 60),Z1485,Z1485⟩,⟨(R (R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58) u170 170),Z7348,(R (R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58) u170 170),(R (R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58) u170 170)⟩,Z3445⟩⟩,⟨⟨⟨Z35,Z4239,Z35,Z35⟩,⟨(R u84 Z947 84),(R Z5356 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1734,Z6382,Z1734,Z1734⟩,⟨(R u116 Z2598 116),Z7654,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4516,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),Z5509,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1894,Z6800,Z1894,Z1894⟩,(R u126 Z2818 126)⟩,⟨⟨Z493,(R (R Z4792 u76 76) u112 112),Z493,Z493⟩,⟨(R u121 Z1280 121),(R Z5665 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,Z7182,Z2030,Z2030⟩,(R u126 Z3201 126)⟩,⟨⟨Z754,(R (R Z5040 u60 60) u112 112),Z754,Z754⟩,⟨(R Z1578 u63 63),(R (R Z5841 u60 60) u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7417,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4306 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5391,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1760,Z6502,Z1760,Z1760⟩,⟨Z2655,Z7705,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z332 71),Z4572,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5547,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1923,(R Z6841 u28 28),Z1923,Z1923⟩,(R u127 Z2856 127)⟩,⟨⟨Z620,(R Z4843 u76 76),Z620,Z620⟩,⟨(R (R Z1364 u28 28) u155 155),Z5694,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2054,Z7222,Z2054,Z2054⟩,(R u126 Z3303 126)⟩,⟨⟨Z798,Z5237,Z798,Z798⟩,⟨(R u127 Z1598 127),Z5982,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7474,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3633⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4416 u60 60),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1051,(R Z5413 u60 60),Z1051,Z1051⟩,⟨(R u107 Z1805 107),Z6618,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7754 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4668 u60 60) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1209 84),Z5588,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1962,Z6877,Z1962,Z1962⟩,(R u116 Z2905 116)⟩,⟨⟨Z652,(R (R Z4892 u60 60) u76 76),Z652,Z652⟩,⟨(R u84 Z1425 84),(R (R Z5736 u60 60) u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2089 57),Z7272,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3376⟩,⟨⟨(R u65 Z853 65),Z5274,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1652,Z6066,Z1652,Z1652⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7539,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4038 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),Z5336,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1706,Z6326,Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z7599,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z288,Z4491,Z288,Z288⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5485,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u108 Z1859 108),Z6771,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u74 Z473 74),(R Z4768 u76 76),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u57 Z1245 57),Z5640,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1997 7),Z6986,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z723 7),(R Z4989 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5820 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 (R u74 Z2177 74) 108),Z7365,(R u108 (R u74 Z2177 74) 108),(R u108 (R u74 Z2177 74) 108)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4248 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,Z5360,Z961,Z961⟩,⟨Z1743,(R Z6410 u28 28),Z1743,Z1743⟩,⟨Z2611,Z7666,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z319 71),Z4531,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z5521,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1899,Z6812,Z1899,Z1899⟩,Z2828⟩,⟨⟨(R Z515 u43 43),(R Z4796 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z5669,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2035,Z7193,Z2035,Z2035⟩,(R u127 Z3246 127)⟩,⟨⟨Z768,(R Z5049 u60 60),Z768,Z768⟩,⟨Z1582,(R (R Z5850 u60 60) u112 112),Z1582,Z1582⟩,⟨Z2295,(R Z7444 u28 28),Z2295,Z2295⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4332,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5395 u60 60),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1764,Z6530,Z1764,Z1764⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7720,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4583 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z5564 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1931,Z6848,Z1931,Z1931⟩,Z2863⟩,⟨⟨Z628,(R (R Z4852 u76 76) u112 112),Z628,Z628⟩,⟨Z1373,(R Z5700 u60 60),Z1373,Z1373⟩,⟨Z2062,Z7242,Z2062,Z2062⟩,Z3321⟩,⟨⟨(R Z808 u112 112),(R Z5245 u60 60),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5998,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2347 u125 125),(R Z7491 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4447,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,Z5435,Z1058,Z1058⟩,⟨Z1822,Z6662,Z1822,Z1822⟩,⟨Z2735,Z7769,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z368 71),Z4683,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1215 84),Z5593,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z1971 u110 110),Z6906,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2913⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z4925,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1433,(R Z5750 u60 60),Z1433,Z1433⟩,⟨(R u121 Z2115 121),Z7282,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3384⟩,⟨⟨Z864,Z5289,Z864,Z864⟩,⟨(R Z1656 u94 94),Z6098,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z7547,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R Z5301 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),(R Z6194 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z7570,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4464 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R Z5447 u112 112),Z1072,Z1072⟩,⟨(R u108 Z1846 108),Z6723,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2746,Z7782,Z2746,Z2746⟩⟩,⟨⟨(R u1 Z398 1),(R Z4702 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,Z5609,Z1222,Z1222⟩,⟨(R Z1976 u110 110),Z6926,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u74 Z689 74),Z4946,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1461,(R Z5766 u60 60),Z1461,Z1461⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7304,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4103,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R Z5345 u112 112),Z932,Z932⟩,⟨Z1723,Z6354,Z1723,Z1723⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7613,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z293,Z4503,Z293,Z293⟩,⟨Z1112,Z5494,Z1112,Z1112⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6785,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u74 Z486 74),(R Z4781 u76 76),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 Z1268 121),Z5653,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2016 71),Z7010,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z740 71),Z4997,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1554,(R Z5830 u60 60),Z1554,Z1554⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7385,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4294,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5374,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1751,Z6430,Z1751,Z1751⟩,⟨(R u116 Z2640 116),Z7677,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4546 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),Z5527,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1908,(R Z6829 u28 28),Z1908,Z1908⟩,Z2848⟩,⟨⟨Z551,(R Z4823 u76 76),Z551,Z551⟩,⟨(R u74 Z1328 74),Z5683,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2044,Z7203,Z2044,Z2044⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z777,Z5204,Z777,Z777⟩,⟨(R u127 Z1588 127),(R Z5866 u60 60),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7452 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4364 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z5403,Z1032,Z1032⟩,⟨(R Z1790 u43 43),(R Z6550 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2703 116),(R Z7741 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4643 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,Z5572,Z1196,Z1196⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6858,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2874⟩,⟨⟨Z638,(R Z4862 u76 76),Z638,Z638⟩,⟨(R Z1390 u123 123),(R Z5710 u112 112),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2077 u112 112),(R Z7252 u28 28),(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3353⟩,⟨⟨(R u1 Z817 1),Z5252,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1638,Z6026,Z1638,Z1638⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7512 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3966 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5319,Z897,Z897⟩,⟨(R u65 Z1694 65),Z6222,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R Z7588 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,Z4475,Z267,Z267⟩,⟨Z1076,(R Z5452 u60 60),Z1076,Z1076⟩,⟨(R u116 Z1850 116),Z6749,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2755,Z7818,Z2755,Z2755⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4716 u60 60),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1226 84),Z5626,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1986 7),Z6953,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z710 7),(R Z4950 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5775,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z7326,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z5352,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1730,Z6370,Z1730,Z1730⟩,⟨(R u116 Z2589 116),Z7637,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z298,(R Z4507 u60 60),Z298,Z298⟩,⟨(R Z1123 u94 94),Z5503,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1879,Z6794,Z1879,Z1879⟩,(R u126 Z2813 126)⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z4788 u76 76),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u121 Z1276 121),Z5660,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2022 71),Z7022,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u71 Z748 71),(R Z5019 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1559,(R Z5838 u112 112),Z1559,Z1559⟩,⟨(R u107 Z2233 107),Z7405,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4302,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5379,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1757,(R Z6454 u28 28),Z1757,Z1757⟩,⟨(R u116 Z2646 116),(R Z7692 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4566,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z5540 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1920,Z6834,Z1920,Z1920⟩,(R u127 Z2853 127)⟩,⟨⟨Z609,(R Z4838 u76 76),Z609,Z609⟩,⟨Z1355,(R Z5689 u112 112),Z1355,Z1355⟩,⟨Z2050,(R Z7217 u28 28),Z2050,Z2050⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z782,Z5223,Z782,Z782⟩,⟨(R u127 Z1594 127),Z5970,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2334,Z7463,Z2334,Z2334⟩,Z3610⟩⟩,⟨⟨⟨Z163,Z4408,Z163,Z163⟩,⟨Z1046,Z5408,Z1046,Z1046⟩,⟨(R u107 Z1799 107),Z6598,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7748 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4655 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R Z5582 u60 60),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1956,Z6869,Z1956,Z1956⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z647,(R (R Z4886 u76 76) u112 112),Z647,Z647⟩,⟨Z1421,Z5726,Z1421,Z1421⟩,⟨(R Z2081 u112 112),Z7266,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3372⟩,⟨⟨(R u65 Z847 65),(R Z5266 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1649,Z6050,Z1649,Z1649⟩,⟨(R u107 Z2440 107),(R Z7525 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4010 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z903 84),Z5330,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1701 65),Z6302,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),(R Z7592 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z271,(R Z4488 u112 112),Z271,Z271⟩,⟨Z1088,Z5482,Z1088,Z1088⟩,⟨(R u108 Z1855 108),Z6758,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2764,Z7841,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z430 65),(R Z4735 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5634 u112 112),Z1235,Z1235⟩,⟨(R u7 Z1993 7),(R Z6972 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z719 7),Z4975,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1487,(R Z5784 u60 60),Z1487,Z1487⟩,⟨(R u108 Z2164 108),(R Z7356 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4243,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),Z5357,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1738,Z6390,Z1738,Z1738⟩,⟨(R u116 Z2599 116),Z7660,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4524,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),Z5515,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1895,(R Z6808 u28 28),Z1895,Z1895⟩,Z2821⟩,⟨⟨Z496,(R Z4793 u76 76),Z496,Z496⟩,⟨Z1282,Z5666,Z1282,Z1282⟩,⟨Z2031,Z7188,Z2031,Z2031⟩,(R u126 Z3204 126)⟩,⟨⟨Z758,Z5042,Z758,Z758⟩,⟨(R Z1579 u63 63),(R (R Z5845 u60 60) u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z7418,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3519⟩⟩,⟨⟨⟨Z88,(R Z4307 u60 60),Z88,Z88⟩,⟨(R u84 Z1013 84),Z5392,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1761,Z6506,Z1761,Z1761⟩,⟨(R Z2665 u123 123),Z7707,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z333 71),Z4578,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z5548,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1924,(R Z6842 u28 28),Z1924,Z1924⟩,(R u127 Z2859 127)⟩,⟨⟨Z621,(R Z4846 u76 76),Z621,Z621⟩,⟨Z1368,Z5695,Z1368,Z1368⟩,⟨Z2055,Z7227,Z2055,Z2055⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z805 u76 76),Z5239,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1600,Z5986,Z1600,Z1600⟩,⟨(R (R Z2344 u110 110) u125 125),Z7476,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3641⟩⟩,⟨⟨⟨Z194,Z4422,Z194,Z194⟩,⟨Z1053,(R Z5415 u60 60),Z1053,Z1053⟩,⟨Z1814,Z6626,Z1814,Z1814⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7756 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4675,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1210,Z5590,Z1210,Z1210⟩,⟨Z1963,Z6902,Z1963,Z1963⟩,Z2908⟩,⟨⟨Z654,(R (R Z4896 u60 60) u76 76),Z654,Z654⟩,⟨Z1427,(R Z5741 u60 60),Z1427,Z1427⟩,⟨(R u57 Z2100 57),Z7273,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3378⟩,⟨⟨(R u65 Z854 65),(R Z5275 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1653 u94 94),Z6074,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2463,Z7540,Z2463,Z2463⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4042 u60 60) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R Z5338 u60 60),Z908,Z908⟩,⟨Z1712,Z6330,Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z7605,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z289,Z4492,Z289,Z289⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5486 u60 60),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1860 116),Z6773,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u74 Z476 74),(R Z4772 u76 76),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u57 Z1248 57),(R Z5641 u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2007 71),(R Z6993 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z725 7),Z4991,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5821 u60 60) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7370,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4271,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R Z5361 u60 60),Z969,Z969⟩,⟨Z1744,Z6414,Z1744,Z1744⟩,⟨Z2613,Z7667,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z4535,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z5522,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1900,Z6813,Z1900,Z1900⟩,Z2829⟩,⟨⟨(R Z519 u43 43),(R (R Z4797 u60 60) u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z5670 u60 60),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨Z2036,Z7195,Z2036,Z2036⟩,(R u127 Z3247 127)⟩,⟨⟨Z770,(R Z5052 u60 60),Z770,Z770⟩,⟨(R u127 Z1583 127),(R Z5855 u60 60),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2308,(R Z7445 u28 28),Z2308,Z2308⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4340,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5397 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1766,(R Z6534 u28 28),Z1766,Z1766⟩,⟨(R u116 Z2697 116),(R Z7733 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4584 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,(R Z5566 u112 112),Z1177,Z1177⟩,⟨Z1937,Z6849,Z1937,Z1937⟩,(R u127 Z2865 127)⟩,⟨⟨Z629,(R Z4853 u76 76),Z629,Z629⟩,⟨Z1378,Z5702,Z1378,Z1378⟩,⟨Z2068,(R Z7248 u28 28),Z2068,Z2068⟩,Z3322⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5247,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6002,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2401,Z7495,Z2401,Z2401⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4451,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R Z5441 u60 60),Z1060,Z1060⟩,⟨Z1825,Z6706,Z1825,Z1825⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7770,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4686 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1217,Z5594,Z1217,Z1217⟩,⟨(R Z1972 u110 110),(R Z6907 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2914⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R Z4935 u60 60),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),(R Z5761 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2117 121),Z7286,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3385⟩,⟨⟨Z871,(R Z5290 u60 60),Z871,Z871⟩,⟨(R Z1658 u94 94),Z6174,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7552,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34641 ok34641)
