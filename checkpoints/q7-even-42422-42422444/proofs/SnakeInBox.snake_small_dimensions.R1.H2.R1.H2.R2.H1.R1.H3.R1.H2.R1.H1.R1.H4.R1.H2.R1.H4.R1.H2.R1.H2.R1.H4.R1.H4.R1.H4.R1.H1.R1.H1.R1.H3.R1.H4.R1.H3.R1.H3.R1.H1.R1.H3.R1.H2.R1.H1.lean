import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s41488 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244331) (lf 6272586620770541846548) (lf 155653)) (node (lf 18144022470681) (lf 8412417942723020161048) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341807) (lf 7896071253637961613364) (lf 4228341807) (lf 4228341807)) (node (lf 15101321377) (lf 1130507969201946632) (lf 15101321377) (lf 15101321377))) (node (node (lf 9887652997286160605188) (lf 3408231) (lf 8191120063133374562326) (lf 9887652997286160605188)) (node (lf 15369412773) (lf 963853890255241240) (lf 15369412773) (lf 15369412773)) (node (lf 56629748359235) (lf 8265042165009354391606) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712016103) (lf 138000521756704) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403111059) (lf 819740903416971292) (lf 8781650066171335786528) (lf 10403111059)) (node (lf 95119232770189) (lf 1116978477548388380) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362766885004) (lf 125351439925306) (lf 114362766885004) (lf 114362766885004)) (node (lf 9445818463007429755056) (lf 1130525565817438282) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253525) (lf 136348770959418) (lf 8191246189211708604484) (lf 1253525)) (node (lf 169328347856916) (lf 94564040261676) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104419007622332438) (lf 1035937872572366920) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3187075) (lf 855780695350951944) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3440955) (lf 1044926382947483668) (lf 1204363)) (node (lf 123708011454623) (lf 810731499703140376) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575585) (lf 963869282344288308) (lf 12953575585) (lf 12953575585)) (node (lf 15504007363) (lf 1130507969470382092) (lf 15504007363) (lf 15504007363))) (node (node (lf 647215) (lf 3359091) (lf 8191246163922941165590) (lf 647215)) (node (lf 12282290339) (lf 9150611964845915668504) (lf 12282290339) (lf 12282290339)) (node (lf 8486430125394151096454) (lf 1116992771199811638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630361895557480490) (lf 1130517866685792292) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10537312403) (lf 819749699509993516) (lf 891809494383247398) (lf 10537312403)) (node (lf 4228243499) (lf 9150485866255372320796) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 9150485886046581620800) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 5682263782215928414216) (lf 1728691) (lf 1728691))) (node (node (lf 85772310036618) (lf 1035937874518523976) (lf 1071984269562069086) (lf 85772310036618)) (node (lf 11437512780695877238806) (lf 8265042159511796252716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101255833) (lf 8486529212276024311894) (lf 15101255833) (lf 15101255833)) (node (lf 3178761) (lf 8191246156226359771144) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 8191246162823429537812) (lf 4630683653)) (node (lf 2885984291) (lf 8264961083723387158552) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 8855446060660679245876) (lf 5570617411) (lf 5570617411)) (node (lf 1062975421309026468) (lf 1130517865612050452) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7600842271574581133446) (lf 3408255) (lf 891809493577941018) (lf 7600842271574581133446)) (node (lf 1450149) (lf 6715425576528734748700) (lf 1450149) (lf 1450149)) (node (lf 14027399367) (lf 963875879145439290) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 1130511270018580522) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256632915856673923090) (lf 98965106933812) (lf 1044939578563608618) (lf 10256632915856673923090)) (node (lf 106114751783085) (lf 1008892085552283676) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396716473473078771728) (lf 1008911876761583680) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577781943) (lf 7674521149379438624776) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186381) (lf 126453166162010) (lf 103914386186381) (lf 103914386186381)) (node (lf 1499289) (lf 1116987273641672748) (lf 1499289) (lf 1499289)) (node (lf 6107586587) (lf 1117018059967332442) (lf 6107586587) (lf 6107586587)) (node (lf 3326223) (lf 6124994649384040972300) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122313) (lf 3424599) (lf 7231844335302459260950) (lf 1122313)) (node (lf 1351717) (lf 8265006119719660945432) (lf 1351717) (lf 1351717)) (node (lf 1459205866317692932) (lf 1026920777309962294) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 135805726941383) (lf 1130491477735243802) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14027071633) (lf 83571944144920) (lf 891809493980594208) (lf 14027071633)) (node (lf 10994520702001000833058) (lf 819740900128636956) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1486237360290619458) (lf 1026938369496236090) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 132507192107241) (lf 1130512370872401982) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 18143619768329) (lf 1008906381149601846) (lf 999907980739330118) (lf 18143619768329)) (node (lf 1466419) (lf 810742496966901804) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 963880278534307912) (lf 5839151123) (lf 5839151123)) (node (lf 2105533) (lf 6125057697579801018376) (lf 2105533) (lf 2105533))) (node (node (lf 6375596059) (lf 1117019160485757030) (lf 6375596059) (lf 6375596059)) (node (lf 12953559221) (lf 819754094268170292) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 9150621013826612281444) (lf 6376054815) (lf 6376054815)) (node (lf 3244315) (lf 855780695619387404) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 6125039689778361270292) (lf 548883)) (node (lf 53328528777241) (lf 6641602569237720039448) (lf 53328528777241) (lf 53328528777241)) (node (lf 105565935550638) (lf 8486367063997741006900) (lf 105565935550638) (lf 105565935550638)) (node (lf 17248821409) (lf 1130517864806744072) (lf 17248821409) (lf 17248821409))) (node (node (lf 1206988891270258692) (lf 3391851) (lf 936845489583292438) (lf 1206988891270258692)) (node (lf 125905692565637) (lf 1035911484024766488) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 9150485880549023481910) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175145189) (lf 1130514567882424352) (lf 16175145189) (lf 16175145189))) (node (node (lf 7748434236364146507923) (lf 963856091224653852) (lf 882802294994272292) (lf 7748434236364146507923)) (node (lf 103915728511117) (lf 8265006121918684200988) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1080990361923141690) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 138004280246352) (lf 811059) (lf 811059))) (node (node (lf 50029859676187) (lf 105562176700480) (lf 1044949475913236548) (lf 50029859676187)) (node (lf 12148170901) (lf 1080958476085575724) (lf 12148170901) (lf 12148170901)) (node (lf 14967038151) (lf 9150666034429723279432) (lf 14967038151) (lf 14967038151)) (node (lf 3252619) (lf 936845488643768328) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3350935) (lf 882802293920530452) (lf 1597587)) (node (lf 123705863938193) (lf 810731501850624024) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953559201) (lf 963869283418030132) (lf 12953559201) (lf 12953559201)) (node (lf 55531981545509) (lf 1130525561656688652) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1302673) (lf 3375481) (lf 1071984264730230806) (lf 1302673)) (node (lf 15503646887) (lf 9150666008041444212760) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 9150593966940080570422) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 1130496976098770982) (lf 1941733) (lf 1941733))) (node (node (lf 10268876933) (lf 1008900883591462956) (lf 7674737338654227218470) (lf 10268876933)) (node (lf 7449600047) (lf 8486466129995403804700) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 8486466149786613104704) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7305577260705321746440) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 1117002668079775816) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292311) (lf 9150485875051465343020) (lf 12819292311) (lf 12819292311)) (node (lf 1843353) (lf 1035945569153761366) (lf 1843353) (lf 1843353)) (node (lf 3293449) (lf 8191291192222633558024) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 8191291198819703324692) (lf 13221568645)) (node (lf 3422871587) (lf 9150404799263056248856) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 9150611980239078457396) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 1130491477466808342) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5435957261) (lf 3539327) (lf 1044943975536443418) (lf 5435957261)) (node (lf 15637717129) (lf 7896017197248293535772) (lf 15637717129) (lf 15637717129)) (node (lf 14027399365) (lf 105560230330426) (lf 14027399365) (lf 14027399365)) (node (lf 131957436235982) (lf 1130525563669954602) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10256777044239291965458) (lf 1026919680415924276) (lf 8781541985277836836906) (lf 10256777044239291965458)) (node (lf 132504104607919) (lf 1026906484061798428) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353743) (lf 8855464081656258527296) (lf 132506252353743) (lf 132506252353743)) (node (lf 25233924214) (lf 6125012661583527231496) (lf 25233924214) (lf 25233924214))) (node (node (lf 720662262378037388) (lf 136348770959450) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 2039989) (lf 8855446056262632734764) (lf 2039989) (lf 2039989)) (node (lf 52232909840411) (lf 131948912394330) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 8781325796003048243212) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143287027277828) (lf 3211615) (lf 1044923084546768918) (lf 9740205143287027277828)) (node (lf 55528894275589) (lf 9150449835259330035736) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369543875) (lf 1116992771199549494) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394278) (lf 138000521707546) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812111379) (lf 1026904287253135384) (lf 1071953479075741728) (lf 1812111379)) (node (lf 783720904639398026) (lf 819740901202378780) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198019) (lf 123151745499194) (lf 13893198019) (lf 13893198019)) (node (lf 132507191877809) (lf 138004280098878) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1261025489527685128) (lf 1080963975187660854) (lf 127557308907600) (lf 1261025489527685128)) (node (lf 3557187603) (lf 8855247897879028072492) (lf 3557187603) (lf 3557187603)) (node (lf 1728659) (lf 1026930672914874440) (lf 1728659) (lf 1728659)) (node (lf 210014640652382) (lf 1044925282630533128) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10805829787) (lf 136348770959466) (lf 10805829787) (lf 10805829787)) (node (lf 12685058205) (lf 819754095341912116) (lf 12685058205) (lf 12685058205)) (node (lf 123160269340830) (lf 1117019159479009382) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178785) (lf 1044942875085275148) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 7305631310497920057364) (lf 1138821)) (node (lf 53330676293657) (lf 7895981166252251250712) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 7896107282434980642868) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1130484879725854732) (lf 7181475939) (lf 7181475939))) (node (node (lf 10537246853) (lf 3285391) (lf 7305793441184017317910) (lf 10537246853)) (node (lf 30239724199971) (lf 8412724187497681911832) (lf 30239724199971) (lf 30239724199971)) (node (lf 12027736550504451858498) (lf 8486466144289054965814) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16175145161) (lf 1130534359092019232) (lf 16175145161) (lf 16175145161))) (node (node (lf 29139004465171) (lf 1008892087766876188) (lf 7674728330355460833316) (lf 29139004465171)) (node (lf 6936768500368374268044) (lf 8855301932278463594524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 1117024657037197370) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 138004683096174) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707987) (lf 105562176831552) (lf 1044946177512521798) (lf 50031738707987)) (node (lf 846776247694688404) (lf 864785692495446060) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122609976533143) (lf 117654858448982) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 7231979435594699227144) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3473729) (lf 127555161194516) (lf 872488965)) (node (lf 7084274890716363292816) (lf 810731502924365848) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17248559265) (lf 1026919677798596660) (lf 17248559265) (lf 17248559265)) (node (lf 1603336999258325028) (lf 1130491477332590612) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433739) (lf 3473785) (lf 7305631313796454940698) (lf 1433739)) (node (lf 11879637157) (lf 7379472334386467536924) (lf 11879637157) (lf 11879637157)) (node (lf 44535120437257) (lf 9150611981338590085174) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929895) (lf 1130512369261789222) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12147925125) (lf 1035922481355735084) (lf 1044946175365038118) (lf 12147925125)) (node (lf 16040468655) (lf 1008892084881145884) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1008911876090445888) (lf 16040845519) (lf 16040845519)) (node (lf 974935) (lf 5903633718300100444168) (lf 974935) (lf 974935))) (node (node (lf 1946378253) (lf 1026938372113596502) (lf 1946378253) (lf 1946378253)) (node (lf 16577388695) (lf 8486466138791496826924) (lf 16577388695) (lf 16577388695)) (node (lf 16711950537) (lf 9150666042126304673878) (lf 16711950537) (lf 16711950537)) (node (lf 3260685) (lf 8781650052977196253192) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 1071984264596013076) (lf 11074183301)) (node (lf 12013838499) (lf 1008889885857628184) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 1080962874132480052) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238163494748198) (lf 1130507970141470742) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9731940489) (lf 774702708119928856) (lf 792724804620042272) (lf 9731940489)) (node (lf 1908873) (lf 8486313007608072929308) (lf 1908873) (lf 1908873)) (node (lf 128106595131529) (lf 1008916274136809530) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407076245678) (lf 138001864065092) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6715326495144419672198) (lf 1080962875676033076) (lf 891820490170613828) (lf 6715326495144419672198)) (node (lf 106114751766673) (lf 9150620974244193681436) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206673) (lf 9150620994035402981440) (lf 15101206673) (lf 15101206673)) (node (lf 2040055) (lf 6125039683181291503624) (lf 2040055) (lf 2040055))) (node (node (lf 846764701413179532) (lf 1080987064931844192) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1116998272919437464) (lf 9150611975841031946284) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 191321466421276) (lf 1026943867457142880) (lf 191321466421276) (lf 191321466421276)) (node (lf 3277079) (lf 7305604284502109274124) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13490004101) (lf 3490145) (lf 1044925283570057238) (lf 13490004101)) (node (lf 12148056227) (lf 8486403077401597247512) (lf 12148056227) (lf 12148056227)) (node (lf 15369576645) (lf 8265006136212335362102) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 1130514567479771162) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3422740499) (lf 1080947482513244184) (lf 7674728328156437577760) (lf 3422740499)) (node (lf 1417261) (lf 900805692213379100) (lf 1417261) (lf 1417261)) (node (lf 14027415693) (lf 131948912263226) (lf 14027415693) (lf 14027415693)) (node (lf 141303419314353) (lf 1130525565414785092) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268893333) (lf 117656804573242) (lf 1044942878440718398) (lf 10268893333)) (node (lf 12148170915) (lf 7379517379178834346028) (lf 12148170915) (lf 12148170915)) (node (lf 1613973) (lf 8412724213885960978504) (lf 1613973) (lf 1613973)) (node (lf 17249018097) (lf 7305658325498614562824) (lf 17249018097) (lf 17249018097))) (node (node (lf 10671579287) (lf 6641530511643681980440) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 98962086772788) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 1130484879457419272) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 6124994653782087483412) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 792723704303091732) (lf 1138823)) (node (lf 88521357631641) (lf 8486276976612030644248) (lf 88521357631641) (lf 88521357631641)) (node (lf 175926223028256) (lf 8486403092794760036404) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181459523) (lf 1130493675819008012) (lf 7181459523) (lf 7181459523))) (node (node (lf 253969) (lf 3441009) (lf 1044942875756363798) (lf 253969)) (node (lf 1324114368627269666) (lf 9150593950447406153752) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 127007486173379) (lf 1026920777310224438) (lf 127007486173379) (lf 127007486173379)) (node (lf 58830516477995) (lf 1130507971080994852) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10182728842672787832836) (lf 85771235967004) (lf 1044949473765752868) (lf 10182728842672787832836)) (node (lf 8707709974640019669132) (lf 8265042150715703230492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 8412616123096857378880) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 792710509358055432) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426501148690) (lf 963880280480464968) (lf 1071984267951456326) (lf 10404369013426501148690)) (node (lf 34638307581975) (lf 8855301941074556616748) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040023) (lf 8486511197877514797142) (lf 2040023) (lf 2040023)) (node (lf 3482023) (lf 8191237149027105013768) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 7674728321559367811092) (lf 1409392645)) (node (lf 8265006124671624741008) (lf 7084369463003828371480) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4765294659) (lf 1116991671688183860) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 138000521658388) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1695879) (lf 3219847) (lf 7305658335394219212826) (lf 1695879)) (node (lf 1450151) (lf 8486276978811053899804) (lf 1450151) (lf 1450151)) (node (lf 1477224663142137864) (lf 1080963973644107830) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7449960551) (lf 138004279902246) (lf 7449960551) (lf 7449960551))) (node (node (lf 47830433718291) (lf 819754097288069172) (lf 882802295396925482) (lf 47830433718291)) (node (lf 12819226791) (lf 1080949679992815644) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 1080969471202115648) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 7010438362724686807048) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397525) (lf 1117010364392734806) (lf 88521223397525) (lf 88521223397525)) (node (lf 1499317) (lf 1026915279752085548) (lf 1499317) (lf 1499317)) (node (lf 6376087635) (lf 1080987063388209242) (lf 6376087635) (lf 6376087635)) (node (lf 3211535) (lf 792714907673067532) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122439) (lf 3162451) (lf 6051252714582900473878) (lf 1122439)) (node (lf 15235080355) (lf 1116976278525132824) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 900819985864540214) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 1130517865746268182) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715081) (lf 83572212318232) (lf 8191102054232423186464) (lf 10805715081)) (node (lf 58827026571307) (lf 819740897981153308) (lf 58827026571307) (lf 58827026571307)) (node (lf 8560226109437932765320) (lf 1080973869248479290) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 202317723713616) (lf 138003608895582) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7896026205551422750854) (lf 100064886734902) (lf 127556503601220) (lf 7896026205551422750854)) (node (lf 16174817457) (lf 6715425585324827770924) (lf 16174817457) (lf 16174817457)) (node (lf 8855446076609906933904) (lf 963880277460566088) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2105595) (lf 7305631303900850290696) (lf 2105595) (lf 2105595))) (node (node (lf 4228128799) (lf 1080989263955099748) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629418) (lf 1116987273641803820) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338135) (lf 1080987063388291168) (lf 6510338135) (lf 6510338135)) (node (lf 3490073) (lf 1044923083875680268) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1400971) (lf 3424613) (lf 7674593214670058078230) (lf 1400971)) (node (lf 12148121765) (lf 963853889181499416) (lf 12148121765) (lf 12148121765)) (node (lf 1613957) (lf 8855301946572114755638) (lf 1613957) (lf 1613957)) (node (lf 15638257893) (lf 1130534358689366042) (lf 15638257893) (lf 15638257893))) (node (node (lf 10134659219) (lf 774704907143184412) (lf 8191246169420499304480) (lf 10134659219)) (node (lf 164929764360204) (lf 1026906483658801180) (lf 164929764360204) (lf 164929764360204)) (node (lf 14027366541) (lf 123152416636986) (lf 14027366541) (lf 14027366541)) (node (lf 9445818464107210014896) (lf 1130525565549002822) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1253527) (lf 123154631229498) (lf 1044949475510583358) (lf 1253527)) (node (lf 819754100241744018) (lf 819749697295401004) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232641372183) (lf 9150593976835685220424) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952513) (lf 792727002032717832) (lf 17248952513) (lf 17248952513))) (node (node (lf 14966579351) (lf 7379400274593406222360) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211759) (lf 98963160514612) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510223393) (lf 1130493675550572552) (lf 6510223393) (lf 6510223393)) (node (lf 3227943) (lf 7674521155976508391444) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286725) (lf 3260715) (lf 792718206744870932) (lf 286725)) (node (lf 35736342749209) (lf 8486204919017992585240) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228309039) (lf 864790090541957172) (lf 4228309039) (lf 4228309039)) (node (lf 123710025113761) (lf 1130511267736879112) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1206980094371930116) (lf 3424615) (lf 8781415873493153955862) (lf 1206980094371930116)) (node (lf 15369281669) (lf 9150548914451132366872) (lf 15369281669) (lf 15369281669)) (node (lf 47834058006599) (lf 8412616117599299239990) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 1130507970812559392) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013723795) (lf 85770967138332) (lf 1071984265401319456) (lf 12013723795)) (node (lf 130303739125925) (lf 7379562406379015110684) (lf 130303739125925) (lf 130303739125925)) (node (lf 129756332376204) (lf 1080989262411497530) (lf 129756332376204) (lf 129756332376204)) (node (lf 974947) (lf 138004280197194) (lf 974947) (lf 974947))) (node (node (lf 10805780617) (lf 900825487650652224) (lf 1044943978355015748) (lf 10805780617)) (node (lf 1387137825643986964) (lf 1008900880973905964) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856248573974) (lf 8855473093253559795784) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3195139) (lf 882802293115224072) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3473723) (lf 792727002838024212) (lf 1335435)) (node (lf 106113677893785) (lf 7084360455804573614104) (lf 106113677893785) (lf 106113677893785)) (node (lf 17248559295) (lf 8265105214304626065460) (lf 17248559295) (lf 17248559295)) (node (lf 15504007331) (lf 1130512367516958732) (lf 15504007331) (lf 15504007331))) (node (node (lf 1216014783430770704) (lf 3391859) (lf 1044943975268007958) (lf 1216014783430770704)) (node (lf 15503515811) (lf 1035911484293300248) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 8412724203990356328502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177957) (lf 1130525563267301412) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147925139) (lf 900814492534374444) (lf 7674728331454972461094) (lf 12147925139)) (node (lf 7449468971) (lf 963856088204754972) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 963875879414054976) (lf 14966989007) (lf 14966989007)) (node (lf 1126035161941164210) (lf 5903624711100845686792) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 86871821664394) (lf 109960223342664) (lf 86871821664394) (lf 86871821664394)) (node (lf 12282388647) (lf 8486403088396713525292) (lf 12282388647) (lf 12282388647)) (node (lf 16711868617) (lf 1026938369899003990) (lf 16711868617) (lf 16711868617)) (node (lf 3211529) (lf 1044943974328483848) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 1044943975133790228) (lf 4630814725)) (node (lf 3422855203) (lf 8412535036313332006936) (lf 3422855203) (lf 3422855203)) (node (lf 6644359235) (lf 9150593965840568942644) (lf 6644359235) (lf 6644359235)) (node (lf 1062977070777794724) (lf 1130525562193559572) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1187857) (lf 3441023) (lf 7305793443383040573466) (lf 1187857)) (node (lf 11879620745) (lf 810733698726395932) (lf 11879620745) (lf 11879620745)) (node (lf 114912455614601) (lf 105559156588602) (lf 114912455614601) (lf 114912455614601)) (node (lf 110620845065368920025317422) (lf 1130512369530224682) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10256777031044749778962) (lf 98965375369268) (lf 8781505956480817807402) (lf 10256777031044749778962)) (node (lf 132503030849709) (lf 8855446047466539712540) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298454544) (lf 9150593972437638709312) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577650871) (lf 8191029983444245594120) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223348365) (lf 9060565082) (lf 88521223348365) (lf 88521223348365)) (node (lf 2039991) (lf 8412724198492798189612) (lf 2039991) (lf 2039991)) (node (lf 6107521051) (lf 126450951569498) (lf 6107521051) (lf 6107521051)) (node (lf 3178773) (lf 792716007184711692) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 7305631311597431685142) (lf 13745036271621)) (node (lf 55528894275619) (lf 8412580072309605793816) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495683) (lf 1035927976698921014) (lf 13490495683) (lf 13490495683)) (node (lf 131407143297191) (lf 1130493676758532122) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 83572212580376) (lf 936845490254381088) (lf 14027202705)) (node (lf 10994736874783114616866) (lf 8264961085922410414108) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1486246156383641666) (lf 1035945568885194810) (lf 1486246156383641666) (lf 1486246156383641666)) (node (lf 132507192074449) (lf 1130514569895690302) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143619751945) (lf 1008906381418037302) (lf 127556637818950) (lf 18143619751945)) (node (lf 3691421747) (lf 8264952087519248678956) (lf 3691421747) (lf 3691421747)) (node (lf 12470404365078690807826) (lf 8855401035659521736776) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1941693) (lf 792723703497785352) (lf 1941693) (lf 1941693))) (node (node (lf 4228112407) (lf 1117019160754192486) (lf 4228112407) (lf 4228112407)) (node (lf 12953559213) (lf 8264961099116549947444) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 1080989262411546724) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 882802293383659532) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548899) (lf 3391797) (lf 6272613642368306118676) (lf 548899)) (node (lf 53330676293661) (lf 6715389545532692463640) (lf 53330676293661) (lf 53330676293661)) (node (lf 105565935550622) (lf 864790091615698996) (lf 105565935550622) (lf 105565935550622)) (node (lf 1153045214564843680) (lf 1130525561388253192) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 95118293082253) (lf 3441003) (lf 7231979443291280621590) (lf 95118293082253)) (node (lf 125906229436549) (lf 83569997987864) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687948871) (lf 963870381855916086) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016101) (lf 1130517866417356832) (lf 16712016101) (lf 16712016101))) (node (node (lf 1220629) (lf 963856091493089308) (lf 891809494249029668) (lf 1220629)) (node (lf 130304007577741) (lf 8412580074508629049372) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 1117019159478976570) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 1130534362313244752) (lf 679987) (lf 679987))) (node (node (lf 50029725442067) (lf 1008911878707740736) (lf 8781587035567761784900) (lf 50029725442067)) (node (lf 12685058213) (lf 1116987273641410604) (lf 12685058213) (lf 12685058213)) (node (lf 14967038103) (lf 1008923970718351446) (lf 14967038103) (lf 14967038103)) (node (lf 3260675) (lf 999895883427069960) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3375425) (lf 891809493175287828) (lf 1597603)) (node (lf 123708011454621) (lf 8264952076524132401176) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557105825) (lf 8855401024664405458996) (lf 106115557105825) (lf 106115557105825)) (node (lf 195719848542276) (lf 1130534357749841932) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1433745) (lf 3408249) (lf 6051252716781923729434) (lf 1433745)) (node (lf 127005875298467) (lf 6715389547731715719196) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 8486529194683838267446) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 138000521805862) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147957909) (lf 1008900883859898412) (lf 8191246172719034187814) (lf 12147957909)) (node (lf 11879702699) (lf 963856089278496796) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 963875880487796800) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 7674512142180183867400) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214830107) (lf 117656804606038) (lf 2214830107) (lf 2214830107)) (node (lf 16577454263) (lf 963864884297777196) (lf 16577454263) (lf 16577454263)) (node (lf 2040009) (lf 8855473100950141190230) (lf 2040009) (lf 2040009)) (node (lf 3178765) (lf 1044949471886704648) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 1044949472692011028) (lf 10000375941)) (node (lf 6644097059) (lf 864774695634288664) (lf 6644097059) (lf 6644097059)) (node (lf 13624713411) (lf 1035926877456089140) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 1130494776001740822) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731785) (lf 702645113813434392) (lf 792723705108398112) (lf 2214731785)) (node (lf 1450121) (lf 810733700873879580) (lf 1450121) (lf 1450121)) (node (lf 114912455598217) (lf 1116998268757737530) (lf 114912455598217) (lf 114912455598217)) (node (lf 131957436235950) (lf 138004279935018) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 100615985488019) (lf 1035926879402246196) (lf 891817191635730494) (lf 100615985488019)) (node (lf 12953460909) (lf 9150611967044938924060) (lf 12953460909) (lf 12953460909)) (node (lf 15101206729) (lf 9150611986836148224064) (lf 15101206729) (lf 15101206729)) (node (lf 25233924214) (lf 792718205939564552) (lf 25233924214) (lf 25233924214))) (node (node (lf 846764701413228692) (lf 1026943869403299936) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581209) (lf 9150593961442522431532) (lf 1581209) (lf 1581209)) (node (lf 794715) (lf 136347495776346) (lf 794715) (lf 794715)) (node (lf 3162391) (lf 5903651734897633214476) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1188989885118226436) (lf 3277151) (lf 792723704437309462) (lf 1188989885118226436)) (node (lf 10773348923200854310916) (lf 900803494398197784) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543875) (lf 7379562420672666271798) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 1130507970409906202) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3422724115) (lf 1035911486239457304) (lf 8191210140623480274976) (lf 3422724115)) (node (lf 95669055742090) (lf 8855256896282189807644) (lf 95669055742090) (lf 95669055742090)) (node (lf 113263322349706) (lf 125351037190202) (lf 113263322349706) (lf 113263322349706)) (node (lf 132507057856721) (lf 1130534361105285182) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261025489527668744) (lf 1116992772206690358) (lf 127558248431710) (lf 1261025489527668744)) (node (lf 3959873587) (lf 9150395803058917769260) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 109958277054536) (lf 14430134467) (lf 14430134467)) (node (lf 210014640652350) (lf 8781388844198808289288) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10805829783) (lf 1117024658043895920) (lf 10805829783) (lf 10805829783)) (node (lf 12684992669) (lf 8855256909476329340980) (lf 12684992669) (lf 12684992669)) (node (lf 123160269275294) (lf 9150666050922397696102) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211553) (lf 1044943974596919308) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 7674566191972782178324) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 774702704831594520) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028256) (lf 900818887560986676) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778806339) (lf 1130485979237498892) (lf 6778806339) (lf 6778806339))) (node (node (lf 11610988677) (lf 3309935) (lf 7453367393773962166294) (lf 11610988677)) (node (lf 56628540137507) (lf 8486511163792654336024) (lf 56628540137507) (lf 56628540137507)) (node (lf 12027736550504854519879) (lf 963870382929657910) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 9150666052579048063176) (lf 1130494776941264932) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 29139004497941) (lf 1026906486007955484) (lf 7674737337554715590692) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 9150449837458353291292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 7896107289032050409536) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635))) (node (node (lf 10404224882845128286226) (lf 1080969472745799744) (lf 8191291226307494019142) (lf 10404224882845128286226)) (node (lf 1499191) (lf 8265006130714777223212) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1080981565830021206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 7305766411889671651336) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1071953478270435348) (lf 1409359877)) (node (lf 8264866511433774596240) (lf 8855247886883911794712) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197630113) (lf 1035926877187555380) (lf 141300197630113) (lf 141300197630113)) (node (lf 195719848296484) (lf 1130493676355878932) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1695883) (lf 3506553) (lf 8191075029336124031002) (lf 1695883)) (node (lf 1368229) (lf 7895981168451274506268) (lf 1368229) (lf 1368229)) (node (lf 1477224663142154308) (lf 1035927976967716918) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7584211051) (lf 1130514568285077542) (lf 7584211051) (lf 7584211051))) (node (node (lf 6641530511650192507012) (lf 94567328989228) (lf 8191291208715307974694) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 1026906483659063324) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1026926274868363328) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 6124994647185017716744) (lf 974903) (lf 974903))) (node (node (lf 18143888187405) (lf 1035945571099918422) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642742935) (lf 963864885371519020) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950489) (lf 1026943867054456922) (lf 16711950489) (lf 16711950489)) (node (lf 3293453) (lf 1071984263790706696) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 5903651740395191353366) (lf 13221666949)) (node (lf 15235063971) (lf 1026904284635545624) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 1116991671688314932) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 1130511268676403222) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10805715085) (lf 810731504870522904) (lf 7231871362397781671968) (lf 10805715085)) (node (lf 1044931881714614408) (lf 810733701947621404) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15638077641) (lf 1026930672914726970) (lf 15638077641) (lf 15638077641)) (node (lf 1974385) (lf 138001998282822) (lf 1974385) (lf 1974385))) (node (node (lf 7895918115861830975622) (lf 1116991672695062580) (lf 909834888680128580) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 1080949679992946716) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948497) (lf 1080969471202246720) (lf 16174948497) (lf 16174948497)) (node (lf 17249018089) (lf 6272613635771236352008) (lf 17249018089) (lf 17249018089))) (node (node (lf 1302559) (lf 1117015861950873696) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 1035922479409578028) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 8855464099248444571744) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 6272613637970259607564) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7379382255801213173892) (lf 3514795) (lf 792724803948953622) (lf 7379382255801213173892)) (node (lf 15369281699) (lf 900803495471939608) (lf 15369281699) (lf 15369281699)) (node (lf 13490495621) (lf 8412580088802280210486) (lf 13490495621) (lf 13490495621)) (node (lf 132506789404901) (lf 1130517866014703642) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5570224147) (lf 1116976279532273688) (lf 8191237162221244547104) (lf 5570224147)) (node (lf 24741897609229) (lf 963856087936090140) (lf 24741897609229) (lf 24741897609229)) (node (lf 13624713357) (lf 136347495645242) (lf 13624713357) (lf 13624713357)) (node (lf 132506789224625) (lf 1130534361507938372) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805780631) (lf 9060433978) (lf 7674737351848366751806) (lf 10805780631)) (node (lf 12148170899) (lf 7896026213243641315372) (lf 12148170899) (lf 12148170899)) (node (lf 14094467220) (lf 8486511190180933402696) (lf 14094467220) (lf 14094467220)) (node (lf 17249018081) (lf 7674593206973476683784) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819095707) (lf 6715317487938654404632) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244527) (lf 1008905279020417076) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510338129) (lf 1130485978969063432) (lf 6510338129) (lf 6510338129)) (node (lf 3195173) (lf 792716007721582612) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 792724803814735892) (lf 1204359)) (node (lf 106113677910173) (lf 774702705905336344) (lf 106113677910173) (lf 106113677910173)) (node (lf 21475368992) (lf 900818888634728500) (lf 21475368992) (lf 21475368992)) (node (lf 15504023779) (lf 1130494775330652172) (lf 15504023779) (lf 15504023779))) (node (node (lf 385041) (lf 3457393) (lf 8781532967083465801750) (lf 385041)) (node (lf 1324114369164140578) (lf 8486529178191163850776) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 127008023044291) (lf 1035927976699183158) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098570) (lf 1130511269615927332) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10182836931262867980292) (lf 1116978478555529244) (lf 792727004045983782) (lf 10182836931262867980292)) (node (lf 8707709976289488437388) (lf 8412616103305648078876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 8486403099391829803072) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 8190984947447971807240) (lf 2056371) (lf 2056371))) (node (node (lf 87421711769747) (lf 109960223211592) (lf 1044949476315889738) (lf 87421711769747)) (node (lf 65424633159703) (lf 9150449846254446313516) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761433) (lf 1008923971389489238) (lf 1761433) (lf 1761433)) (node (lf 3514795) (lf 1044942874816839688) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 8191237155624174780436) (lf 2483134469)) (node (lf 8265006124671490523280) (lf 7379517368183718068248) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5033730115) (lf 8412724202890844700724) (lf 5033730115) (lf 5033730115)) (node (lf 1062977070778040516) (lf 1130507970007253012) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1433759) (lf 3416479) (lf 792727003240677402) (lf 1433759)) (node (lf 15637815463) (lf 774704904928591900) (lf 15637815463) (lf 15637815463)) (node (lf 114912455614661) (lf 1116992771199942710) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076833871) (lf 1130534359494672422) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 47832447000599) (lf 98965375107124) (lf 891809494651682858) (lf 47832447000599)) (node (lf 16040452263) (lf 1116978477548650524) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 1116998268757950528) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130791) (lf 7231799291609604079624) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397517) (lf 123154631229530) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581239) (lf 1035922479141044268) (lf 1581239) (lf 1581239)) (node (lf 6376087627) (lf 1117015860944044122) (lf 6376087627) (lf 6376087627)) (node (lf 3244303) (lf 8191020978444014092300) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1237127) (lf 3342675) (lf 6125039690877872898070) (lf 1237127)) (node (lf 12013887651) (lf 7379562404179991855128) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 963870381587251254) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 1130525562327777302) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879456905) (lf 864774700399067160) (lf 1044926383752790048) (lf 11879456905)) (node (lf 58827831877675) (lf 7084369465202851627036) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1117002666804314170) (lf 1663051) (lf 1663051)) (node (lf 202317723713616) (lf 16846225584) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1253401) (lf 900819990092513334) (lf 1071964475265761348) (lf 1253401)) (node (lf 16174686353) (lf 810742494819418156) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 7674566185375712411656) (lf 2056429) (lf 2056429))) (node (node (lf 6375612447) (lf 1080989264223535204) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814629402) (lf 9150666019036560490540) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376087639) (lf 1117015860944126048) (lf 6376087639) (lf 6376087639)) (node (lf 3522841) (lf 792724803277864972) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1663115) (lf 3457381) (lf 8191102048734865047574) (lf 1663115)) (node (lf 11611185285) (lf 8265105198911463276568) (lf 11611185285) (lf 11611185285)) (node (lf 15369543813) (lf 9150449851752004452406) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803303) (lf 1130493677161185312) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403094675) (lf 810733703893778460) (lf 1044943975939096608) (lf 10403094675)) (node (lf 97318390292645) (lf 1035913683047759900) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513037) (lf 1080987063388209210) (lf 15906513037) (lf 15906513037)) (node (lf 8892402629997261095088) (lf 138004280164422) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88520954912905) (lf 125353654517818) (lf 1044957172092092478) (lf 88520954912905)) (node (lf 1482805) (lf 9150404810258172526636) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1026930673317609544) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248821441) (lf 7305676339897124077576) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966841503) (lf 7895909108658213191704) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211743) (lf 1080962874132086836) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457250336) (lf 1130494775062216712) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 8191029990041315360788) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 548869) (lf 3440941) (lf 8191048004439824875540) (lf 548869)) (node (lf 18143888220177) (lf 702645111867277336) (lf 18143888220177) (lf 18143888220177)) (node (lf 96111964126363120197550110) (lf 8265006135112823734324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17248821457) (lf 1130512367248523272) (lf 17248821457) (lf 17248821457))) (node (node (lf 1206988890464952324) (lf 3457383) (lf 882802294054748182) (lf 1206988890464952324)) (node (lf 99517413499013) (lf 1008889885857890328) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630151028807) (lf 8486403093894271664182) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803301) (lf 1130511269347491872) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161207443) (lf 85771235573788) (lf 7305658340891777351716) (lf 14161207443)) (node (lf 103915460059277) (lf 7896071240443822080028) (lf 103915460059277) (lf 103915460059277)) (node (lf 129755929673868) (lf 1117018059967332410) (lf 129755929673868) (lf 129755929673868)) (node (lf 974899) (lf 1130534361910591562) (lf 974899) (lf 974899))) (node (node (lf 1319065) (lf 963875882433953856) (lf 1044946177378304068) (lf 1319065)) (node (lf 169328347742228) (lf 1035922479140782124) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134471) (lf 1080973869248757832) (lf 14430134471) (lf 14430134471)) (node (lf 3219847) (lf 891809492369981448) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3522875) (lf 1044928581970771988) (lf 1597579)) (node (lf 123705863938201) (lf 7379508360984463310872) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691323553) (lf 8412679166894570913844) (lf 106115691323553) (lf 106115691323553)) (node (lf 1035953273856082082) (lf 1130514566540247052) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1187979) (lf 3539315) (lf 1044949472826228758) (lf 1187979)) (node (lf 12282355879) (lf 9150620972045170425880) (lf 12282355879) (lf 12282355879)) (node (lf 8486466157489772093574) (lf 1008906379203444790) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1974509) (lf 138004279885860) (lf 1974509) (lf 1974509))) (node (node (lf 99516339658901) (lf 963864887317676076) (lf 1044942876830105638) (lf 99516339658901)) (node (lf 4228243495) (lf 8265105201110486532124) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 8265105220901695832128) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 792714907404632072) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1080973870792310856) (lf 1286173) (lf 1286173)) (node (lf 12282388631) (lf 900814490588217388) (lf 12282388631) (lf 12282388631)) (node (lf 1843401) (lf 8855464093750886432854) (lf 1843401) (lf 1843401)) (node (lf 3227913) (lf 8781541966586139164680) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 1044946174157078548) (lf 9463472261)) (node (lf 6644080675) (lf 8486322012608304431128) (lf 6644080675) (lf 6644080675)) (node (lf 5570650179) (lf 8486529193584326639668) (lf 5570650179) (lf 5570650179)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 3473791) (lf 7453376403172240179226) (lf 1140957193)) (node (lf 1351817) (lf 7084360458003596869660) (lf 1351817) (lf 1351817)) (node (lf 15638012103) (lf 1008911876090232890) (lf 15638012103) (lf 15638012103)) (node (lf 132507192058063) (lf 1130514568553513002) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256777044238889312274) (lf 1008905281637974068) (lf 1044942877098541098) (lf 10256777044238889312274)) (node (lf 12953460911) (lf 9150593952646429409308) (lf 12953460911) (lf 12953460911)) (node (lf 15101206735) (lf 8486529200181396406336) (lf 15101206735) (lf 15101206735)) (node (lf 1117028512710705334) (lf 1044917586049024008) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 103914654638221) (lf 9329000538) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581237) (lf 8486511174787770613804) (lf 1581237) (lf 1581237)) (node (lf 52232909905995) (lf 1080990361923141722) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 7231799293808627335180) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40133852274697) (lf 3178845) (lf 7674566193072293806102) (lf 40133852274697)) (node (lf 29140078338053) (lf 8486367048604578218008) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907571876035) (lf 100062672142390) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805189808295) (lf 1130494776270176282) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1204243) (lf 1008889888475185176) (lf 999895885037682720) (lf 1204243)) (node (lf 10994736881380318601250) (lf 8412535038512355262492) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1486246157188972619) (lf 117654858416186) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132507192074417) (lf 1130517868430622782) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1261025489527685140) (lf 1035927978913873974) (lf 1071965574777389126) (lf 1261025489527685140)) (node (lf 3959857203) (lf 8412526040109193527340) (lf 3959857203) (lf 3959857203)) (node (lf 1761491) (lf 9150548940839411433544) (lf 1761491) (lf 1761491)) (node (lf 140754267504828) (lf 7305649318299359805448) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 6375596055) (lf 131950455947370) (lf 6375596055) (lf 6375596055)) (node (lf 12953559197) (lf 8412535051706494795828) (lf 12953559197) (lf 12953559197)) (node (lf 123160269340878) (lf 1117018059967381604) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293467) (lf 891809492638416908) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1161964990027153412) (lf 3424565) (lf 792721505279803412) (lf 1161964990027153412)) (node (lf 35736342700049) (lf 774702702684110872) (lf 35736342700049) (lf 35736342700049)) (node (lf 105565935485086) (lf 8855301945472603127860) (lf 105565935485086) (lf 105565935485086)) (node (lf 1859683) (lf 138004279656456) (lf 1859683) (lf 1859683))) (node (node (lf 10537279629) (lf 3457387) (lf 7305766419586253045782) (lf 10537279629)) (node (lf 8412526040113556504708) (lf 1080947480969560088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664488512367419458) (lf 8265105215404137693238) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15638241481) (lf 1130525562998865952) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944596496403) (lf 85771235835932) (lf 936845490522816548) (lf 15944596496403)) (node (lf 103915460010125) (lf 8486367050803601473564) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 131948912394298) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 138004280361054) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 50031738724379) (lf 1026926277485690944) (lf 1044957172494745668) (lf 50031738724379)) (node (lf 12685058197) (lf 7379562415175108132908) (lf 12685058197) (lf 12685058197)) (node (lf 16577650887) (lf 1026938369496268886) (lf 16577650887) (lf 16577650887)) (node (lf 3285391) (lf 127555161096200) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 909823891684802580) (lf 7158066364012550996100)) (node (lf 123708011454617) (lf 8412526029114077249560) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953460897) (lf 9150548929844295155764) (lf 12953460897) (lf 12953460897)) (node (lf 195719848542244) (lf 1130485979774369812) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1695889) (lf 3424633) (lf 6272613645666841002010) (lf 1695889)) (node (lf 127005875364007) (lf 774704901707366428) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 1026920777712959542) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941677) (lf 1130507971215212582) (lf 1941677) (lf 1941677))) (node (node (lf 10537312389) (lf 1026915282100977708) (lf 1044943976341749798) (lf 10537312389)) (node (lf 11879702695) (lf 8855401011470265925660) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 8855401031261475225664) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 8191020976244990836744) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 1008923973335646294) (lf 15944730714125) (lf 15944730714125)) (node (lf 12282290327) (lf 8265105209906579554348) (lf 12282290327) (lf 12282290327)) (node (lf 1646745) (lf 9150621006130030886998) (lf 1646745) (lf 1646745)) (node (lf 3195149) (lf 8781587002582412951560) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 1044957169273520148) (lf 11074117765)) (node (lf 11208532131) (lf 900803493190123544) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 8855473082258443518004) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 1130496975025029142) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5435957257) (lf 702645114081869848) (lf 7674584212968361459744) (lf 5435957257)) (node (lf 1908913) (lf 8264952078723155656732) (lf 1908913) (lf 1908913)) (node (lf 15638012101) (lf 963880277192015930) (lf 15638012101) (lf 15638012101)) (node (lf 131957436039342) (lf 1130534359763107882) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 118209782145171) (lf 98965107064884) (lf 936853187909517374) (lf 118209782145171)) (node (lf 11879686289) (lf 1035913683316555804) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 1035933474525855808) (lf 16174948553) (lf 16174948553)) (node (lf 25233924214) (lf 7305604282303086018568) (lf 25233924214) (lf 25233924214))) (node (node (lf 846764701413228684) (lf 1035951068658057312) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2040001) (lf 1026915280154820652) (lf 2040001) (lf 2040001)) (node (lf 745501) (lf 1117024657037197402) (lf 745501) (lf 745501)) (node (lf 3211543) (lf 6272586616372495335436) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1188989885655154697) (lf 3318163) (lf 7674584207470803320854) (lf 1188989885655154697)) (node (lf 10773348927598900822020) (lf 8265042148516679974936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646789) (lf 7896071254737473241142) (lf 1646789) (lf 1646789)) (node (lf 9076843046387410583718) (lf 1130511268944838682) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5570207763) (lf 83571944275992) (lf 1044939577892519968) (lf 5570207763)) (node (lf 94569476931722) (lf 9150404801462079504412) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027415749) (lf 126450683035706) (lf 14027415749) (lf 14027415749)) (node (lf 132507057660081) (lf 1130512371275055172) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88520954929301) (lf 1116992772475125814) (lf 7305793463174249873470) (lf 88520954929301)) (node (lf 3959840787) (lf 819749694074175532) (lf 3959840787) (lf 3959840787)) (node (lf 1728709) (lf 1080973869248626760) (lf 1728709) (lf 1728709)) (node (lf 210014640521278) (lf 792724803009429512) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12819112095) (lf 1117024658312331376) (lf 12819112095) (lf 12819112095)) (node (lf 864795044384964764) (lf 9150404814656219037748) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1008928926440472734) (lf 1117024657037197418) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244321) (lf 1044957168736649228) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 8191075026037589147668) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 8264916047727113371672) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 21475369022) (lf 8265042163909842763828) (lf 21475369022) (lf 21475369022)) (node (lf 6778806307) (lf 1130488178260787212) (lf 6778806307) (lf 6778806307))) (node (node (lf 11611119757) (lf 3375473) (lf 7674728322658879438870) (lf 11611119757)) (node (lf 56628540203047) (lf 1008889886529028120) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504854511682) (lf 9150548930943806783542) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61030076801067) (lf 1130496975964553252) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 29138736029701) (lf 1026906486276390940) (lf 8191246171619522560036) (lf 29138736029701)) (node (lf 8707655931444491223180) (lf 7896107269240841109532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 900825484630753344) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 5682227753418909384712) (lf 2023603) (lf 2023603))) (node (node (lf 10404368998033204142098) (lf 1116998269764829248) (lf 1044949476047454278) (lf 10404368998033204142098)) (node (lf 34638307680295) (lf 8412580083304722071596) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843415) (lf 1117010363385856086) (lf 1843415) (lf 1843415)) (node (lf 3350935) (lf 7674701293364533772296) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 1044939577087213588) (lf 2483101701)) (node (lf 8265006124671624773784) (lf 9150395792063801491480) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933595480224) (lf 98963160776756) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108474425541) (lf 1130494775867523092) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1302663) (lf 3539321) (lf 792723704705744922) (lf 1302663)) (node (lf 11208532105) (lf 774704903854850076) (lf 11208532105) (lf 11208532105)) (node (lf 1477220814650114056) (lf 8855473083357955145782) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584211047) (lf 1130517866820010022) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 1116987274648551468) (lf 1071984265803972646) (lf 1237015)) (node (lf 12819226795) (lf 1035913683048022044) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412361) (lf 1035933474257322048) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798679) (lf 6272568599774962565128) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214830101) (lf 1035945571368353878) (lf 2214830101) (lf 2214830101)) (node (lf 9076653868811560468630) (lf 9150548925446248644652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711753881) (lf 1035951066443415642) (lf 16711753881) (lf 16711753881)) (node (lf 3326221) (lf 5682263784414951669772) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 6272586621870053474326) (lf 13221798021)) (node (lf 11476983971) (lf 83569997725720) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 9150666023434607001652) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 1130512368188047382) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 11879456909) (lf 819738704125280280) (lf 7305658338692754096160) (lf 11879456909)) (node (lf 1400875) (lf 8855247889082935050268) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 1035937872303685690) (lf 14027399305) (lf 14027399305)) (node (lf 202317723713616) (lf 138002266718282) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7896026202252887867526) (lf 1116991672963498036) (lf 936856486444400708) (lf 7896026202252887867526)) (node (lf 132503030833297) (lf 1116978477548781596) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353737) (lf 1116998268758081600) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105593) (lf 792721504474497032) (lf 2105593) (lf 2105593))) (node (node (lf 2214846491) (lf 1117015862219309152) (lf 2214846491) (lf 2214846491)) (node (lf 34638576050203) (lf 8855473077860397006892) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 9150612004428334268512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408153) (lf 792721504742932492) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155211) (lf 3375461) (lf 7231871356900223533078) (lf 1155211)) (node (lf 125905692565667) (lf 8855337958876459368472) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 8486367065097252634678) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835916005) (lf 1130525562596212762) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3422773267) (lf 1116976279800709144) (lf 1044942876427452448) (lf 3422773267)) (node (lf 164929764409380) (lf 85767947239452) (lf 164929764409380) (lf 164929764409380)) (node (lf 15906463885) (lf 1026943867054456890) (lf 15906463885) (lf 15906463885)) (node (lf 141303419117745) (lf 1130514570432561222) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805780631) (lf 9328869434) (lf 1044943977952362558) (lf 10805780631)) (node (lf 12282388643) (lf 8264961094718503436332) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 1008916274808094792) (lf 1761367) (lf 1761367)) (node (lf 17249018049) (lf 8191102041038283653128) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579355) (lf 702645108646051864) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244511) (lf 1026919677798334516) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510338081) (lf 1130488177992351752) (lf 6510338081) (lf 6510338081)) (node (lf 3162407) (lf 7231799298206673846292) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 7674593213570546450452) (lf 1335431)) (node (lf 123705863954589) (lf 9150359763266782461976) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575613) (lf 8855337974269622157364) (lf 12953575613) (lf 12953575613)) (node (lf 15369789635) (lf 1130496974353940492) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 3482023) (lf 7453376400973216923670) (lf 647185)) (node (lf 1324114369164197927) (lf 1026904285038542872) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 127008023109831) (lf 100062672404534) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545429098538) (lf 1130512369127571492) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10268876947) (lf 1116978478823964700) (lf 7305676356389798494246) (lf 10268876947)) (node (lf 1433647) (lf 900805694495195164) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 900825485704495168) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 1044912088490803208) (lf 1859795) (lf 1859795))) (node (node (lf 711654513434574986) (lf 1008916276754251848) (lf 1044957173300052048) (lf 711654513434574986)) (node (lf 11437512784544503578662) (lf 7896107278036934131756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101255881) (lf 8855446079352376918102) (lf 15101255881) (lf 15101255881)) (node (lf 3547567) (lf 8781532959386884407304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 1044942875622146068) (lf 4630618117)) (node (lf 1335331) (lf 7896026202248525037592) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 8486511179185817124916) (lf 5570601027) (lf 5570601027)) (node (lf 1062977070778040484) (lf 1130512368053829652) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1695903) (lf 3359103) (lf 7305676349792728727578) (lf 1695903)) (node (lf 1368201) (lf 8855211860285916020764) (lf 1368201) (lf 1368201)) (node (lf 13490512069) (lf 9150666024534118629430) (lf 13490512069) (lf 13490512069)) (node (lf 61030076833839) (lf 138000521838634) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 47832446984211) (lf 900818890580885556) (lf 127555161374762) (lf 47832446984211)) (node (lf 16040583343) (lf 8412724189696705167388) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 8412724209487914467392) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130775) (lf 7305586267904576503816) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 125353654517850) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953510041) (lf 94565114265644) (lf 12953510041) (lf 12953510041)) (node (lf 6376087579) (lf 125351439925338) (lf 6376087579) (lf 6376087579)) (node (lf 3260687) (lf 1044916486805815308) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1368199) (lf 3359063) (lf 6272613643467817746454) (lf 1368199)) (node (lf 15235113123) (lf 7896071238244798824472) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 100061598400566) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 138004279771158) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026940553) (lf 900803497418096664) (lf 8781415878990712094752) (lf 14026940553)) (node (lf 58827831894059) (lf 7379517370382741323804) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 117653784674362) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317723713616) (lf 138004682637422) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 18143619768341) (lf 963870384875814966) (lf 909835988191756358) (lf 18143619768341)) (node (lf 132504104607889) (lf 7084360466799689891884) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 8412679177889687191624) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 8191075019440519381000) (lf 2056381) (lf 2056381))) (node (node (lf 2080595991) (lf 1117018060974129252) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814563866) (lf 7084369478396991160372) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087631) (lf 1035953265735155812) (lf 6376087631) (lf 6376087631)) (node (lf 3162395) (lf 1044926382410612748) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1155085) (lf 3539301) (lf 792727002972241942) (lf 1155085)) (node (lf 15369347237) (lf 8412679151501408124952) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 7896107283534492270646) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 1130494776672829472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013707411) (lf 810733704162213916) (lf 1044949473497317408) (lf 12013707411)) (node (lf 103915728511147) (lf 85769020981276) (lf 103915728511147) (lf 103915728511147)) (node (lf 15906414733) (lf 1117015860944044090) (lf 15906414733) (lf 15906414733)) (node (lf 9445818464107209818288) (lf 1130534361642156102) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805780629) (lf 126452897726522) (lf 1071984267414585406) (lf 10805780629)) (node (lf 29140480991253) (lf 864785690750566444) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672326) (lf 8855464086054305038408) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1157561459784024256) (lf 1044928581165465608) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 8191210140627843104918) (lf 702645110793535512) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592311) (lf 1116991671687921716) (lf 4362592311) (lf 4362592311)) (node (lf 15101321425) (lf 1130496974085505032) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 1044917586854330388) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286739) (lf 3457325) (lf 1044919785877618708) (lf 286739)) (node (lf 35736342732825) (lf 9150287705672744402968) (lf 35736342732825) (lf 35736342732825)) (node (lf 864796144030826654) (lf 8412580087702768582708) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101206689) (lf 1130514566271811592) (lf 15101206689) (lf 15101206689))) (node (node (lf 1206988891270283277) (lf 3359083) (lf 891809493309505558) (lf 1206988891270283277)) (node (lf 125906229502117) (lf 1026904284635807768) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 8855337975369133785142) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789388489) (lf 1130512368859136032) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161240211) (lf 900805696441352220) (lf 7305676355290286866468) (lf 14161240211)) (node (lf 97318390243469) (lf 864776896402423836) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756332327052) (lf 126450951569466) (lf 129756332327052) (lf 129756332327052)) (node (lf 811091) (lf 1130525566220091472) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 963875882702389312) (lf 8191291225207982391364) (lf 1269787)) (node (lf 12148170917) (lf 94565114003500) (lf 12148170917) (lf 12148170917)) (node (lf 14430134423) (lf 1117002666804592712) (lf 14430134423) (lf 14430134423)) (node (lf 3227907) (lf 909823890879496200) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3244351) (lf 855780696156258324) (lf 1335443)) (node (lf 106113677893777) (lf 7896017195049270280216) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953559217) (lf 8486466143189543338036) (lf 12953559217) (lf 12953559217)) (node (lf 1876069) (lf 1130517865075179532) (lf 1876069) (lf 1876069))) (node (node (lf 1187975) (lf 3252619) (lf 1044957169407737878) (lf 1187975)) (node (lf 15503581351) (lf 1116976278525526040) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 8855446061760190873654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177901) (lf 1130534359360454692) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537345173) (lf 94567328858156) (lf 7453376409769309945894) (lf 10537345173)) (node (lf 7449468967) (lf 8412679153700431380508) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 8412679173491640680512) (lf 13893198023) (lf 13893198023)) (node (lf 991351) (lf 7231790284410349322248) (lf 991351) (lf 991351))) (node (node (lf 18143888236565) (lf 1117002667811340360) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819292327) (lf 8855337969871575646252) (lf 12819292327) (lf 12819292327)) (node (lf 2040033) (lf 9150611998930776129622) (lf 2040033) (lf 2040033)) (node (lf 3260681) (lf 1044946173351772168) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3490121) (lf 8781559987581718446100) (lf 10000343173)) (node (lf 2886000675) (lf 819738702179123224) (lf 2886000675) (lf 2886000675)) (node (lf 6644392003) (lf 8855464075059188760628) (lf 6644392003) (lf 6644392003)) (node (lf 61029808365639) (lf 1130488178931875862) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 2214731789) (lf 3506559) (lf 8191246166121964421146) (lf 2214731789)) (node (lf 1908901) (lf 7379508363183486566428) (lf 1908901) (lf 1908901)) (node (lf 13490512009) (lf 1026926274868150330) (lf 13490512009) (lf 13490512009)) (node (lf 132507192058031) (lf 1130517867088445482) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044239291973655) (lf 1008905281906409524) (lf 1044943976610185258) (lf 10256777044239291973655)) (node (lf 16174686383) (lf 8486529180390187106332) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 1026926275271098432) (lf 16174948559) (lf 16174948559)) (node (lf 2039929) (lf 5903651732698609958920) (lf 2039929) (lf 2039929))) (node (node (lf 103914386137229) (lf 136348502523994) (lf 103914386137229) (lf 103914386137229)) (node (lf 1482905) (lf 1008900881645305900) (lf 1482905) (lf 1482905)) (node (lf 52232909905947) (lf 1117019159478976602) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227925) (lf 1044917586317459468) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1188963496839159812) (lf 3195229) (lf 8191075027137100775446) (lf 1188963496839159812)) (node (lf 55528894341157) (lf 864774698452910104) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 1080963973643714614) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266394310) (lf 1130496975293464602) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1543675923) (lf 1026904286984699928) (lf 127555161292832) (lf 1543675923)) (node (lf 96218878664867) (lf 8486322014807327686684) (lf 96218878664867) (lf 96218878664867)) (node (lf 12175328519692063694914) (lf 1117010363385823290) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 141303419363537) (lf 1130525565012131902) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1261021641035644936) (lf 100064887128118) (lf 999913478297469008) (lf 1261021641035644936)) (node (lf 3557187619) (lf 8486313016404165951532) (lf 3557187619) (lf 3557187619)) (node (lf 1728707) (lf 1008916274136957000) (lf 1728707) (lf 1728707)) (node (lf 7449862207) (lf 7674584199774221926408) (lf 7449862207) (lf 7449862207))) (node (node (lf 6375858207) (lf 136348502524010) (lf 6375858207) (lf 6375858207)) (node (lf 12685058221) (lf 8486322028001467220020) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926440472734) (lf 9150666049822886068324) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391773) (lf 999895883695505420) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3473717) (lf 7231844334202947633172) (lf 1106053)) (node (lf 53328528744465) (lf 7379472332187444281368) (lf 53328528744465) (lf 53328528744465)) (node (lf 105015575691422) (lf 9150449850652492824628) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 1130534357481406472) (lf 6913040483) (lf 6913040483))) (node (node (lf 11611021453) (lf 3539307) (lf 8191210135125922136086) (lf 11611021453)) (node (lf 1368103) (lf 1116976278525394968) (lf 1368103) (lf 1368103)) (node (lf 12027736546106405347394) (lf 8412679167994082541622) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16712081641) (lf 138004279853088) (lf 16712081641) (lf 16712081641))) (node (node (lf 29138736029715) (lf 1008892087498440732) (lf 7674701308757696561188) (lf 29138736029715)) (node (lf 130303739076749) (lf 864776897476165660) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 136347495776314) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 1130534363252768862) (lf 2056439) (lf 2056439))) (node (node (lf 50031738740763) (lf 1035933476472012864) (lf 1071984267817238596) (lf 50031738740763)) (node (lf 12148056213) (lf 7896071249239915102252) (lf 12148056213) (lf 12148056213)) (node (lf 14430036119) (lf 1035945568885227606) (lf 14430036119) (lf 14430036119)) (node (lf 3293443) (lf 1071953477465128968) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3440961) (lf 936845489449074708) (lf 1089541)) (node (lf 123708011454609) (lf 8486313005409049673752) (lf 123708011454609) (lf 123708011454609)) (node (lf 17248559281) (lf 1008905279020679220) (lf 17248559281) (lf 17248559281)) (node (lf 1603336999258325028) (lf 1130488178797658132) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1302667) (lf 3449251) (lf 792721505682456602) (lf 1302667)) (node (lf 8486322024707295297670) (lf 7084324429206577840156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 8855464076158700388406) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 1130511269750145062) (lf 1957999) (lf 1957999))) (node (node (lf 12147990677) (lf 1026915282369413164) (lf 8781541983078813581350) (lf 12147990677)) (node (lf 12819243183) (lf 9150548916650155622428) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 9150548936441364922432) (lf 16040714439) (lf 16040714439)) (node (lf 974951) (lf 1044916486537379848) (lf 974951) (lf 974951))) (node (node (lf 1946378261) (lf 1026938371845161046) (lf 1946378261) (lf 1946378261)) (node (lf 16577388711) (lf 8412679162496524402732) (lf 16577388711) (lf 16577388711)) (node (lf 2039961) (lf 1117010363385987158) (lf 2039961) (lf 2039961)) (node (lf 3244301) (lf 1044957168468213768) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 8781650059574266019860) (lf 13221601413)) (node (lf 11476967587) (lf 83568923983896) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 9150620987438333214772) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 138000521674774) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5436088337) (lf 774702707851493400) (lf 1044925284241145888) (lf 5436088337)) (node (lf 15637815433) (lf 8412526031313100505116) (lf 15637815433) (lf 15637815433)) (node (lf 13490495625) (lf 109957203165242) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317645164718) (lf 138001461411902) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782210711) (lf 98965375500340) (lf 127556100948030) (lf 118209782210711)) (node (lf 16174686381) (lf 8855473069064303984668) (lf 16174686381) (lf 16174686381)) (node (lf 16175079633) (lf 8855473088855513284672) (lf 16175079633) (lf 16175079633)) (node (lf 3080313) (lf 1044919785072312328) (lf 3080313) (lf 3080313))) (node (node (lf 846763051944411276) (lf 123154362876000) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2039961) (lf 8855464070661142249516) (lf 2039961) (lf 2039961)) (node (lf 794653) (lf 8486529217773582450784) (lf 794653) (lf 794653)) (node (lf 3227927) (lf 792718206208000012) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10268778629) (lf 3440993) (lf 8191093041535610290198) (lf 10268778629)) (node (lf 11611185315) (lf 8412616101106624823320) (lf 11611185315) (lf 11611185315)) (node (lf 15369576645) (lf 864791190053584950) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266164902) (lf 1130512368456482842) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812127763) (lf 83572212711448) (lf 7305793446681575456800) (lf 1812127763)) (node (lf 95668988559498) (lf 864776894657544220) (lf 95668988559498) (lf 95668988559498)) (node (lf 15906513099) (lf 7114276922) (lf 15906513099) (lf 15906513099)) (node (lf 141303419314385) (lf 1130517868833275972) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268893333) (lf 109960223064122) (lf 7674728344649111994430) (lf 10268893333)) (node (lf 12282405043) (lf 7084369473998944649260) (lf 12282405043) (lf 12282405043)) (node (lf 1728661) (lf 1117002666804461640) (lf 1728661) (lf 1728661)) (node (lf 210014103650366) (lf 7231871349203642138632) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14966595743) (lf 6346382606463792283672) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 900818886352912436) (lf 1564735) (lf 1564735)) (node (lf 122609909481630) (lf 1130480481410842632) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277089) (lf 1071984264059142156) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1044923084412551188) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 8412490000317058220056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926223028256) (lf 8412616116499787612212) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 1130491476795719692) (lf 7181492323) (lf 7181492323))) (node (node (lf 6346382602072256233604) (lf 3408241) (lf 8191237156723686408214) (lf 6346382602072256233604)) (node (lf 1324087980348203042) (lf 8855446045267516456984) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 127007083520195) (lf 1008906378532306998) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 138000521789476) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 83417800140907063963435012) (lf 1035913685262712860) (lf 1044943976207532068) (lf 83417800140907063963435012)) (node (lf 8707709976289488486540) (lf 900805693421453340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 8265042170506912530496) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 5903588682303826657288) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426501156891) (lf 1116998270033264704) (lf 1044957172628963398) (lf 10404369013426501156891)) (node (lf 30239992635415) (lf 864785693569187884) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761481) (lf 8412724221582542372950) (lf 1761481) (lf 1761481)) (node (lf 3449251) (lf 1044939576281907208) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 7305793440084505690132) (lf 4630585349)) (node (lf 8265006124671624773776) (lf 819738698957897752) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1597507) (lf 1080962874132348980) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 1130496974890811412) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433735) (lf 3187075) (lf 7305649328194964455450) (lf 1433735)) (node (lf 15637733541) (lf 8264916049926136627228) (lf 15637733541) (lf 15637733541)) (node (lf 1477224663142154248) (lf 9150620988537844842550) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7584210991) (lf 1130525563401519142) (lf 7584210991) (lf 7584210991))) (node (node (lf 30238247673875) (lf 1116987274916986924) (lf 855780697632653354) (lf 30238247673875)) (node (lf 16040452267) (lf 85769021243420) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434569) (lf 105560230543424) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 792716006916276232) (lf 7986798647) (lf 7986798647))) (node (node (lf 10477894764999764770828) (lf 1080981567373705302) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953510069) (lf 1008900880974168108) (lf 12953510069) (lf 12953510069)) (node (lf 1117015867253129368) (lf 123152416637018) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3162383) (lf 6272559594774731063308) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7305604289999667413014) (lf 7231862348606289805445)) (node (lf 12013854883) (lf 1080947480969297944) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 864791188308705334) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 1130514567211335702) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14026940557) (lf 83571943882776) (lf 7674593220167616217120) (lf 14026940557)) (node (lf 32438747504683) (lf 9150395794262824747036) (lf 32438747504683) (lf 32438747504683)) (node (lf 15638012041) (lf 109958276907066) (lf 15638012041) (lf 15638012041)) (node (lf 24696987758) (lf 138002669371472) (lf 24696987758) (lf 24696987758))) (node (node (lf 7896026205551489900678) (lf 100064618299446) (lf 999906881227702340) (lf 7896026205551489900678)) (node (lf 12953460881) (lf 9150666010240467468316) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353681) (lf 9150666030031676768320) (lf 132506252353681) (lf 132506252353681)) (node (lf 2040041) (lf 7231844327605877866504) (lf 2040041) (lf 2040041))) (node (node (lf 2214846487) (lf 1035953267949748324) (lf 2214846487) (lf 2214846487)) (node (lf 32439015923739) (lf 9150620983040286703660) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338139) (lf 9150621011627589025888) (lf 6510338139) (lf 6510338139)) (node (lf 3424537) (lf 7305631306099873546252) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1269899) (lf 3391845) (lf 7305658333195195957270) (lf 1269899)) (node (lf 125906229436579) (lf 9150485864056349065240) (lf 125906229436579) (lf 125906229436579)) (node (lf 1876165) (lf 864791191127326774) (lf 1876165) (lf 1876165)) (node (lf 128108608659657) (lf 138004279803930) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5570256915) (lf 774704906874748956) (lf 7674737335355692335136) (lf 5570256915)) (node (lf 1351104630041640972) (lf 1008892084880883740) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906513093) (lf 1035951066443415610) (lf 15906513093) (lf 15906513093)) (node (lf 9445818464107210014928) (lf 1130517868967493702) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268893321) (lf 123154362794042) (lf 1044946176975650878) (lf 10268893321)) (node (lf 12282388627) (lf 8412535047308448284716) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 8855446071655795523656) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248952545) (lf 1044926382142177288) (lf 17248952545) (lf 17248952545))) (node (node (lf 12819095703) (lf 7084252369413516525592) (lf 12819095703) (lf 12819095703)) (node (lf 4362592315) (lf 1035926877187293236) (lf 4362592315) (lf 4362592315)) (node (lf 53332689952801) (lf 1130491476527284232) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 7305586274501646270484) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 8191102047635353419796) (lf 1597575)) (node (lf 123705863954585) (lf 6715425574329711493144) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575601) (lf 9150485879449511854132) (lf 12953575601) (lf 12953575601)) (node (lf 15369789603) (lf 138000521592844) (lf 15369789603) (lf 15369789603))) (node (node (lf 385055) (lf 3539313) (lf 7674737329858134196246) (lf 385055)) (node (lf 10847144912193109418018) (lf 8855464059666025971736) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7896134315035445444742) (lf 1080963973643976758) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1630363545428901930) (lf 1130514568150859812) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 99516339626131) (lf 810742500255236140) (lf 882802295128490022) (lf 99516339626131)) (node (lf 3154468903) (lf 8855337961075482624028) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 8855337980866691924032) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 5534689829625983565832) (lf 1859763) (lf 1859763))) (node (node (lf 86871888846986) (lf 1026930675263766600) (lf 1071984268622544976) (lf 86871888846986)) (node (lf 11437512784544503578646) (lf 900814489514475564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950551) (lf 9150593984532266614870) (lf 16711950551) (lf 16711950551)) (node (lf 3383707) (lf 7674737322161552801800) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 7674737328758622568468) (lf 2483200005)) (node (lf 2617548835) (lf 819738701105381400) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 1008905279691817012) (lf 5033746499) (lf 5033746499)) (node (lf 1044961022799544484) (lf 1130514567077117972) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1695919) (lf 3383707) (lf 882802294323183642) (lf 1695919)) (node (lf 1908903) (lf 9150359765465805717532) (lf 1908903) (lf 1908903)) (node (lf 110514274869385) (lf 900825483422728250) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960527) (lf 1130507971483648042) (lf 7449960527) (lf 7449960527))) (node (node (lf 47832447049751) (lf 963869285364187188) (lf 7453340383171314171946) (lf 47832447049751)) (node (lf 11879702701) (lf 8486511165991677591580) (lf 11879702701) (lf 11879702701)) (node (lf 12396716465226540187664) (lf 8486511185782886891584) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781975) (lf 7453160220494521352200) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914386186389) (lf 126452897726554) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711688375) (lf 1080958476085837868) (lf 16711688375) (lf 16711688375)) (node (lf 6107586635) (lf 1080989262411497562) (lf 6107586635) (lf 6107586635)) (node (lf 3293455) (lf 5682272791614206427148) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1630343) (lf 3408215) (lf 792721505414021142) (lf 1630343)) (node (lf 8338730055520019054755) (lf 864774697379168280) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715075) (lf 1008906378532044854) (lf 55530236715075) (lf 55530236715075)) (node (lf 127008828350631) (lf 1130534358420930582) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879587985) (lf 963853892201398296) (lf 882802294725836832) (lf 11879587985)) (node (lf 58827831861283) (lf 7896026204447548293148) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979607107) (lf 1008923970718318650) (lf 58829979607107) (lf 58829979607107)) (node (lf 24696987728) (lf 1130511271360757822) (lf 24696987728) (lf 24696987728))) (node (node (lf 13745439023113) (lf 100064886997046) (lf 936857585956028486) (lf 13745439023113)) (node (lf 8855301943827497320592) (lf 7379508371979579588652) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151171) (lf 8486466154184659615816) (lf 5839151171) (lf 5839151171)) (node (lf 2105581) (lf 1044923083607244808) (lf 2105581) (lf 2105581))) (node (node (lf 4228112411) (lf 1080990363466727526) (lf 4228112411) (lf 4228112411)) (node (lf 1414162721943142426) (lf 7379517383576880857140) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376054863) (lf 8855473108646722584676) (lf 6376054863) (lf 6376054863)) (node (lf 3195163) (lf 792727002301153292) (lf 3195163) (lf 3195163)))) (node (node (node (lf 24740152582149) (lf 3359079) (lf 7453250300183650320406) (lf 24740152582149)) (node (lf 12148056197) (lf 8486466127796380549144) (lf 12148056197) (lf 12148056197)) (node (lf 47833655337027) (lf 900819987072614454) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175145191) (lf 1130496975696117792) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161191059) (lf 819740903148535836) (lf 1044957170078826528) (lf 14161191059)) (node (lf 97318390292621) (lf 1080949679992553500) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756332376260) (lf 1035953265466703930) (lf 129756332376260) (lf 129756332376260)) (node (lf 9445818464106941382832) (lf 1130517869235929162) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10268876937) (lf 136348502523962) (lf 7674737355146901635140) (lf 10268876937)) (node (lf 169328347856932) (lf 900814488306401324) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104422856248672278) (lf 9150611991234194735176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 8781415865796572561416) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 8264843990133075312664) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 7379562419573154644020) (lf 4228341815) (lf 4228341815)) (node (lf 17248821471) (lf 138000521560072) (lf 17248821471) (lf 17248821471)) (node (lf 3195179) (lf 6051225691885624573972) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p41488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102470f80c708423a02957c3391d564a3c92a8ebd048e387c92392df064e0e4c14b87f90f121eec95792d783a607b405180c71d014abe96b8ed71d564a3c92a8ebd048e0c9c1c982970ff21e243dd8e1f25be4abc05180c3018e3a041e083bb25b14b7e28b851b25bb3b548f08ed2a5b7038496cc60704714abe957924b1cd207840ea8ed923863a0296bceab251e495475e8247064e0e4c14b87f90f121eec70f80c90a22028c0e992af249639a40f081d51db23a0496ac511064e1fe43c487bb0192028c0e987f70f0a212c96885290a5a3b547698697087e138a968c6010bd54abe0e98e4f07820eec0eb81e5081a3a0476c80ab0c0208e219cc339255e074c93d52afa48e4abc19c927d06460ce415983a7057a103c0fd81f725a24b4e7408e971bfe4aac72752d18a2e147428d8ed5259f478477c52afa55e4a3c92a924ca59b1f3c0a052cb9cde478473852c980ce00040a052af85664aba963d2c301454afe95f80a2a58b229c3e752c38f9e4b0645387baa57f1ef495ed1dd02814aee0ee81e11cb54ae6002848ea56f11a431d52af86724abc94f52b59cd2077472752b380ea070c91d52b1916e1f2a957ce97248e0ce403a92ad249a0c8c0f681f703f6074c7408e4f1db2147495582bd1bfd4aae01a80cb02c24a8e03380a32487490c3d0524d857e3b2a74dce9b1bf212b474e52478eba1d6c923924d00ea4a8c927833925560c4c956c25505dd4aae950924ea54f191424a52a1883e4a82927d24f1d763b7419792a7252a491c92682ff1d9a0c7c0fd8f0f2472028c3dd87890ff24924954c39325494a9e76e84251d22032c1658e0ea54b107c20452a3a49a491c1838edca5430e9c204529f874e103a94ec185046149a693487f4a53707740a0529783764a02948c8b70fe949ee20783bb0819493692680af253549367159247251e109474880c70eba1d6c9488ecd06324a6c0fd81f703e63c3c72f8e79035249340b09296a49b48e4926927b01460c7c1588ebaa537491c9479299865e4a5294bc2c31c1d4a5620f840ca52722e43ef52919c56491c94784251d22031c926832f05e20bec1778ea7004e00ac01d92791cf206a404087ab0f021f74948840d017a07ec0fb84eb1e1e397c78280ef0b920652948d247083e4a3e3ae875b062e0c6c03c833525154a3618d928b849e0bba944d1e109e613c477e8ef31e16143421c84ab250a3c3c29485eb0bde17c42ba91caa50f22dc41d52858a1a078405187b70f761e043c48851107e14f42ea848ca5071ee4051442583da0cbc212840ca4f703bc93d525fa4be1efa940c077033d48f691e81a900ea38aa923d2551d9a491c93e8e911dba107c204839307520e9c72f8ebb048e0c7c16082cb052e3a9c70787f5006a032c0b0927f8f021e84033527d83da1084206527b8f6e1ee43dd87810f0a1e243f487df0f9e08540ca85d5028549e60f991aea4ef03e40a85275852e49ce3e8927191221fea937c14124db019c935c7cb24d322dc3d0526791721f1292ac07924a949961d4840ea4c73c2c2788e2aa3ab01ec8ea52618fa6091c92fc2970f221ff292ec22b0c15496e8f08592a4b32304444c8bb1111495e3fe80a30f221efa92ac33505d5494e1d4925188421022927d24d1d22074c923840d084a3b72926c1d303aa075c73c8e5f249701dc9225249848e0a5a923c32f1db9491608081a2a48722dc3db52418c7648fe1638640a47b06940d381a91c8a38ac91dc04b012d48e628c8515246f3bf48f08f04913702a4055840e8f331e6444d523588ee18ea919c7170e1e0aa433452058a6613fa8d7c0770345102e39391ae8813102c05d840890370cf436880bd08191e763ce881a84b3481440e425784ae096439151f987ca47e2918c28f073948be45e9212a45b1c9c91388bd8f3e22f2915c08d0a0d48a63948748a44f1c9c3b65201a4022072912c36524471d341c092219156487e45d880a8f2f22b43cb882f0829217642e879f8f3e22a43a6521d8e6a121c2be521b82160e0290cc7270e99485e8ec802ca42b1e7c41552138e661db2908c211082d483e3cf882b082d483620b839f241720ac409c8bf1025482609381ca901b203420b8797105d481e45e9205917e2022901c36307011f6609d839e8f371e6c3ec5201917e22a28ffc797102e0e7a8fec8bf10b90d76457880c86930d741a480c0a3f7009c0148624a3f3089c04681cca3ef1ce48fac13b0afd47ce38b91baa3e3083420d51ef86660ba28f6c6a908ee13fa8f5c461001a20dc45b877ea3d31da436a91e7917a22fc44a51e5915a22bc43751e38e660ff41ce51e180f6149c22884eaa3bf0f8c3b2417b80b203640bd8072a3bb22443e851db8ca6196c39151d984a2094c39151d780be149c24f51d58a5213aa8e9c05901c2060c26a8072a3a314c406051cf8a16150211dc0d900b2060c2678072846b08ec0548234a39b180c2918558a397123429e91c99076471e45b8850a38b381c2e48e0a8bd3148402f84bb089212822f2c5e9017a17928e1c1ef0c06148c2f551c180b2148426184a0a37f0fac3b251bd8e3246ee1f28764a3730cdc17551b78e9618b48dac8ab10ef22ec43b51b38e3246c63568764a35f1d2c3b591ad915246ae45f88bca3531cac3a651a78e5a1d328d2c5670ad200b28d1c36b07e20f62259c4870965) (q (ReplayFast.packedGroup 6 0x295473082d79c8e05846fa42b58e6217643b642b1856a4d74178925526e20ac440e88bf101249ec98a927d24ca074c0f981fb1cc2391c7338e7505ae4bbc6fa8161148e2a2c1dc85dd14624aac9ba42b5a6e20ad4158881d117e20ac76782c11d3210549b7537586ca0dfa9b8c2b505e20e4c9b8937526c63afc16b937787264dd417893631d7e492c728937705e63b3c71082cb1c024dec0e981f503d23b9c74192ab0a2a146428793031dc54dee06a924b1ca201dc0d19297003600a474181d72556142406084eb06624de677185171dd54d8e03b9362a6ef3a641608ecea6eb4d749b9c1f3081d4dc61c982b51cd6102420f8e68856b0ffc15a536385da0bac01392f5817646ba15ac2b1103a22fc45483f7056a0eec1e192191aa90ad663b83cd243232ea158c2b1056a0f7c1b5836507ee4d8c60583b918ed0ad615a83ff07ee4bd47318e6926df1c5c3ad82cd0c7a4dbc63b8cad04ce4d8a9b7c3bb0772302c1338d46856b0ffc15a536d84ce3a929b5c42d252e387c1798e96a6d30dfc1e9c811106a22d48d342b5a4960f4c1f7871b0e1e0fdc15a826105660ed463b9363079a32ec9a1c37f07bb1c9c98842b5856a0ee41e28c76856b492c3ae87170eb21d6c15a8be918ee0f3465d87272626099c1798cad0c7a0b3421a8e1f06db07a494b42b58e361c5c387875b076a0eec1e182bf0552302c6aa863d1a9a1c9c6a382670c1e46da158c3db07ba0db41b5836505ae0ac415a93611bea4bbe1658e68856b0bc47358e01249639449a18e2101a24bbc9b281bb1c763a0c0ae924b1ca2034497781bb1d06075c9b28e3b02821f2c3e888b711221f0c3fd9369249200fc75682b51d314d0e1798e9905863b3a158d3431cd601dc9258e5126d63a0c0f481a3252e03ec7108e3b018a057c158536ba496394406581610561492e0f8924a85634d9c17880670f421e8c45b88b90fea1f149248ead26d238841798e9905623b3a9b4c07726ca38ec08b81a5033e06840548013012d4d9603b9364a6cf01dc01880331c4238ec9b2c0fb037a06829a1d35d26c24d8c20681d303ee07ec0f68e471cea3984065816102821f2c3e888b711221e843de80a30a32145428793431ce14d8e1dd83c517d14d869ae935f83e649ea9aec33d065e1e129adc36b07fe0f6a959c0d325654d660b0815f1c624a5c7085357867a149437186cc8f3f0d941ed879f10394d5673386971ce147168e28df4a6a703bc99353518e2e1c3c36886cd0cfe19b29a7c52501814ca628c8515265149960fb9264a69b0344977534b81f649e291dc0a9015e48ea9a4c40f077a10329a3c05b03ee0ea40a8532386ca4c8a987d30f1c8e0754724534583a639fc0ea81d71cce492c72652bda57a1ef43fd80a30d820a7a9a1d1e126063954018934182c2019a99fcec523c23b0a99ed303267700c40415339914e1fe299bce4d1c6e37f499ac15f02814cce3f69331914e1e92997ce0723c23812996c6971d654cae28b851b26533acc8f08eb0a64f028c9618148a6370394077931aa64b15d42bc85ef1d6d4c8e1bf825907b54c8645f881ca63f192c77d531d8896141a98dd2791cc94c6605e840ea62f4ae424a5303a3c24c0a98ac3cb07821022989c37f262348843a5530f83ae0774730417b808e05ea986ccb90d6a32ca985c03300cd4c26759864b1de94c1e45c87aca60b13c437e53039dee13c471153018726492297fce651ce2192c8f08e6ea5fb46ac43a52fb9dee164478352f9809a025a97bc2470f1a0b8c3fb88b90ffd4b0696087f88b2314b42c852f5858e39da979c1d50352028c04192f18f6e22dc3d552ef80ea011404b52ed8d66341a975c75d008a011c0e7478180621e4403582990f42002c3c0883b091d4ba628b851b1de94ae6421879581461e543e047918fea1ff43c087910f42210495c52e78f76028a3c4c0a30f6e1eec3c087890f4220fc95cd2b900d54b8e453883e86030c0417552d98ffa21b442052af8a5217ba929c299248b08f4177478d848e0a623c2c7850f1a4b4c92252518c9610fc24a52459bfe032c9298e808f1b1e140618099255e491c19c8eab064e393c92292e71d7a091c9698dff01963a0494b92511cd20a5c07787fb0f1a1f440a0815b02be38e421081c304614b4e1688edaa48b1e1404c924725be0ce4755832724894ad621f857909291e1692392df06723aac193878503a607dc922c1ed25a51e16957807506723aac92392e71d7a49ec05b80bf0f0a4ad496c4785848e4b7c193924b1cd2491414c86450c963b6c76991e125c63b5405186970f721e1442585911db2172427386b5086e372434884a0a48b492c73492df064e1fe43c487bb014649140f08e8125a23b62973c33524f54b96325848ea5c3009c17752d9a5be0c9c05187bb0f121fe496b925125a73b6c16382d125a54b5e14b9249047a3af419a82eea4a30e4c92852b580ea491495a92d5a52e3a02957d24725be0ce47558327251e387c92a8ebd255e102496c92e125ae028c20780b1017e491474092d51c9e4ad40f292811db208ac2f552d5848e0c9c92592e31cd23b4c0f0864b1db20a648e192d51dad49160ea81d71cd2491472752e3a49639a40f08ed90b2316442f752e1848e0c9c3dc87bb0f0a1e243ff87f90532192c76d8ed323c23b5434b82e305e60b1c74b52d9a55e) (ReplayFast.packedGroup 6 0x4f7e9b081e903a60c849558e8f857e3a3a126d3a326c2061c15881e903e6074c12686971d7e39fc19482b325563a52126c39326c24f7c1268645256a4f8433182b31d394f861598ea6849b02f405d80b5055e1b441268ea6a7bf4e8c9b081e903e6074c05e80bb27c21b449d18645256a198c7708e8727be3b0a9f0ceeb1d223b349efc32125554f26256848ea6c3492c0fa8e5b03e639449c38e4b26c24efc72e53c18bee150a9dfc0bd01761964368538783d207d40f9924b03a64efc9c38e491ca2396c06583252786028c3dd88a70ff202ec0579249052e4914726538783d24f049c3939181963a029c3d3bf03d207d492581d3015e4f2419293d9270e05847188e8d01f606840d293dd0ffa21b49c853dd817602bc9248297248a39fa9ecd2c910da1ff414b8007000649ba9e0d3bf03d207d40e980bb015e4f2419293d927823a340b092c910da1ff4924829727b7491476452c98f521f4c96453d9a7920c949df81e903a602ec06580c51c2e4d9417f8e311cfe057c073924924e605029e0d3c9064a4efc0e980bd01764f0444887bd0ff60a7432280a30da24f5e28e9238a7834f249df93c1279a4f5a960d2c105394f5e0f480bd01761d9c9eace9127a61b329e0c7ef0fa24f249df924b03e61c6c387828f076a07a405e80bb27a21d9c63793c106b21b3474853c9a77e07cc0f481f503a602bc9b38e831dce032c0b080670f421e9445b88a70f961fb40a0814701ca17649e453d39d1e1b9474853d187ee31729e7ce8923c23a1a9e6c7ef0fa2074c05781610282051c07285d5279306840d28214a783074c05781610282084c07293c0a77f4efc92581f51cb64f0c0f98e51064a07a472480cb03a602bc05187b7116e1eac9e48e1300624f349c38e2d01f606840d28082a79b492c9e48e13006207d472d93c303e6394419281e91c92032c9e5c1d3254549fe93f87b6a793492c0fa8e5b278607cc728832503d2392406581d301461edc45b87a126ca38b401993c782c6019a9e2c2ff1c254f0e28a85191cae478472a53bf83d207cc05d80af07324d9c74180cb02c2019c3d087a3116e22e43db87cb0f5a4efc18f8ecf1d7e4d8c17f82ef05e238840138081278306940d053bf83e607a47418161019607d477381d3277e38ec07381430af23b848f08ee30a2a028a9dfc1f303d23a0c06581f51dce074c05780fb0342069405185150a1e146499e8ee2a77b3b3c1cc8e4ea777075c940875d00ee068c07d81ff03a2035407281a5063e091c0a087cb0fa222dc44887e90f7a1fec10a80a3053e17c403b81a30036142435d80c10bd60cc491c8f0ea7733a5c75e928b80f24a2a9dbc3a925494ed69da8e7885f7093c17d53b587aa3b3241cc8a710714ece1278316a76303e49a353af9052210a17fc07505fe0baa9d6c6e50d994eae97880a2a38f14f48e387b6a7530cc437b436d8196031473e836d1c354e9e07480e71cca492c72553a59d7a0f5476753a380f20cca9d0c85708350bee03c82fb05d94e1e0af9386a6db1c5c387936ca73f03149cf4e33819603147408e7b060e385a708c031006638cc70883071c714e7e0408069273b4cc43d7539b81de05029ccc1f3272f0cbc206539587ee10529c9c32b05dd4e463df87b30146143c28a8519267a3a229c7c8c1103f22ec40f538d8196075c1098141258a1fb29acc8911005067e3ae8077033e46bc07d81d100fa492c9ac8e2d270f058c72447b590521ed297cc86d0f650c1e03a80d5060e4be242bc8ad105d1e563ca88568667095419982eea70b21b43c753839cb64d863b38e5ea487028c9218068a6bf1ba4366520f8bb63b9a40ed20f103922b645788aca61b39ac9258e50918f218c43988c6926705741c042d786ca0e02158c2b105ae4d849c389331d9d4ab61778ebe9267492c499875d0e2e1c3c3ac875b26be4ab49c2938d086a07a40d1819f252e009c115831706360bbc15982c7017e0cdc33485eb0df24e0c1ff8c9d194a4c342eb91a0a70733bc67c85d71e194ab6499875d0e361c3c3ad83b5054a4ab415983bb06264e3a9afc9330eba1c6c387875b08224e3c9b783b5054a4d7a9b7c41127064dba9c7cb8707ee2e5a9c6d38319914e169c28b8692671d743ad807900ea0c5c499538b9cf24e263b38e74a70f0b5c734536ba4920a5c9228e66a6c30b5c9b08e68a6bf4ab4159831285af0ac416b935d26be4daa16bd36b05ae1c6c387924b05720ed49c0938306964e161ff8b78a7070ffc1fb8c76a7030b347745377882a485690a881c85af2e1c1a5833f19920b5c9b5924b0e361c3c15c82cd076a31941fe8ee8a6db19a4336852f0d994dae1668e7685af10340f982d685634db49ae935f26da4dac15882d7884a39849ae93150596499416b8a54a6db4dac15887170eb64db473582c1059a398c31e8d0104ce2fe41e283b919924dbe1fe8c64a6db492c38d87170e1e1d6c15c82c1059a0ed431e8c651a024dbc66483c526da2fe29b7c2f126c60ff475f8ead063e4dda9b5c2b10e361c5c387875b26de39a49258ecf26d633241fe8c65076a0ee415982bf17f23a5c31e82671a014dae17893631d7a492c7278ecf0eba1d641dd843518ca07a49b5839905663aaa9b4c26126d14dfe910837ea6fb229c3d28066a6f71d643ad93718a9e1bf29b7d35d26c24c5493e926525de))) (q (ReplayFast.packedGroup 6 0x3ab49cd923b0f9e386c453882726823aa4190840587aa10121f9c1ff026a09340fe82af02c2032c05d83f31cca3ab491d8e1b1d3a06940d38e3526823aa41ea8eab1dbe06045254e9da476386c1268e6502c2032c0e980bb1d3a0f549a08ea8a477093473282af02c2032c0e980bb015e06a41098e9d0fde0f544488ea90f620bac178803101013b7e0e980bd01760bfc1838ea91d260c841ea82411d3a069c71a923b05e20d4c17086cd0ffe3aec45c932b25053a760778e9d03250fce0ff824d02c2032c0e980bd017602d43ae8759073239ac95680ef07e606940e6926f042610d43f687ef05fe229c4488ebf0f0e1e943e787bd063e050c05185751dbe01a400684a9090610dc24f8ee09dbf00d41608e9887e70e649568135259a3b7a157c13508220abc1c9840907e60e6493792cd255a3b7e76f8031006a388474c830727793b7e1268e6b01de058406581d3017a02d405780690f4222dc3bf87cb001a050c21b857509d63b8c21d843f1dbe3b8425e849ea54f00c401b92a71c414ab605d80af047a091c95652cd83fe04d412681fd26c23b949c88edf095a3b842c492cca6c312bc9b0939f8b123b829c8c24d1cd603bc0ff813503fa058406581d32722050c3e588b70f564e7c27c933b1c414e7e0d484f91c414e462ba92cd8bfa1792937c24d072610241cc8e6b01de07fc09a81fd02c2032c0e981a5259a08543f688a70f4a1f3c93781430aea17949b093878bfa3b929b0c4a9017a02d425784b11dc23b7c224849ea59b1d740ff824d039a0e4c20483991cd603bc09a81fd02c2074c2f885e50aea050c3e588b70f4249bc2c48ee1095a12bc76f84f91dc94a9e27c8edea4df0584065806c9d3b1f843ef88a711721f3c3f58143042a3a6e2ba85f10bc90fce20882af072610241fe8eac855f0584065824d03a60abc16c8e6527361f2c45b87a107e63a4c331c03500cd0fce06580670062386c1838eaa86db00c433142d982c2032c12681d305b239a41f98e6305f60db473343f382c2032c12681d3017a02ec11f93d925920c9c4368e790ffa3a6a16cc1d305b20584065939b0f9622dc3d083f31c3e00c403343f382c2074c9cd87d111221fec3e588b70f42032c05e80bb07e64f640338327000600d42488e9b85363a3e32286d08cc706a404044919d9a0bec75343f382c2074c065836d863e4f62157c2af0eba07fc12681cd05b305840e982d927361f2c45b87a10fa222443fd81610196074c05e80bb27b2019c18f8327000600d49dc829b05fe19143688ecc85b30584065824d03a602ec9ec831f1cd20bfc73342af8eba07fc12681cd034a0584065813503a63994077939b0f961f443e788b71122229c3d087bd0fc2064c0ca82af1d66478427884f31d623ad475784af006e01a2157c1d30e361c3c2e48eb703f60ed4756936f07e61374051424d83a602ec057871b0e1e492c0f981f503d24e1c9b0824d055e0ed41b68ead1d6e39f477d92a71d524d8c17782f1004e06840d282d927a23aac9e682ff1122386c3d8808085b3058477d836d04264e343f793a7112238d43d893650102386a157c0bd01760abc74d82af274609349b081e903ea07cc92581d305b23afc73f80cb02c2198c05187bb0922229c00092cc8cc74e8c73f80bd01761c3c3ac871906523b3475e86d10d9a1ba4331860b1d8e164c76185f70af2100466f4491a6c207a49d18e7f02c2032c93f42d9a6c207a416c81611d1d0b66248824d26c207cc0e982d900024d9c0a08321258d0b66248824d26c2074c05782d903420394937449183d2032c06284911d010b660f482d9272207cc16c93cb05bb0c8476742d9855e4d840c382b103d207d40f9924b03a602f405d870f0eb21c6416c849124fe028c190832305ba3a0c77586d10d9a1ba4331860b1dca164c77085f70af2337a248c187056207a405e80bb019603347458e1709e23a7474442d9834a061c15881d3018a124416c92a289230314157824d26c207cc0e980bd016a02049cf87af0f5a12a445388b90f9e1ee40a380a30aea15e419083231dc23bac33184a4855f07d415c8ed8849b4d849c381e903ea07cc0e980bd017602d40578393049a3adc7738e8d2746032c0b08ec906420acc751803504824aac03387a1116e20ec3bf93e11e0247842758ef9005610dc22582af001a3bc4322813d095a12429f0c0bd0176144c28b8ef91e1e4efe33186d087f31a5c780424da6c24e1c0f481f303a602ec057824d06da3ab473e816126523bec9538ea926c60bbc1788027034206941fc88b90f5a020470d934185fe3aaa1fcc7b90fd6028c1fc8212a54f4e1c77d932926c207a473e816103e63ab41b681d306424a8a77dc0310066386c9b28e34849b02f405d824d1d37147428c92390da2198c9df8efa849b4d840f481f3049a20ec45b87a11d3600d495393411d054a9e74d8035049a20ec45b87a127464d840f492a71cfe4d060659340a7bf0ca476652a7849a20fc45387bb03d2074c19080a301963a3a74ec69726be3a4274dc24d107e229c3dd81e903e6074c15993df1d3239ec19080cb014509369b0824d254e0acc05e80af00c23a7c8f084eb1d3a10dc22585791d3612329efd3a305663a52953d36103e60e4c12692a727464f7c92652a7817a02ec05a80af1dc647842758ee1005610dc2bc92a7055d) (q (ReplayFast.packedGroup 6 0x33ba209c06303d607dc16c824d0176032c06280cd1cc23a0c7468e911d02385c74582ff09e239fc10fce8907aa1a5c2e48cee80c70b6403181d3017602bc7258e5b043e4f0c2098e4d05de00ac3d28e5f064e209c3c780c5278a393a413c0bd016a19143258e551cba131425047a580c602bc05e80bb0826393417586cd069e393a3c7d2570531104e03182d91cb64f0c725821f03a602f405d831f0826397c36886cd0c8a0a643fe886d0f7e028c0668e4f0dd23962209c0631c960c7c16c8e5b2786093472381d30176104c72b85c90d2e1d9c728927d1c92032c05187b911721f7c42585df89ce00240d58194882702f405791e109d6395421b844b0c96394c01b84ad091e20ec45b883708c1101605e80bb27590b6603181f91c9e0abe1668e5c843f02ec057823d048e0bbc726406383a602ec38d870f026a0abc16c841300c60fbc1928399076a1e942ef80c5043e07bc74c93dd1c2e1fe417f88a71cfe209c202421f87320fbc09a824d03fa3a740778399064a02f405d80af043e0f543c7829d052e191411e86d105de496e3b38ecc8f1f074c3fe886d0fa605242ec85db07e6088464b45df87321e94077832507de04d412681d324b607f474e878f047e0a5c3fe886d0f7e1f4c05185df0291496e0e98399064a02f405d81ef1d324f743fe886d0f7e028c9ea85170a364f3a74ec3ef049a07f476c842d07e63a7462b4e9987321e941f7875d0eb207bc21a83f31d3231da3d2c24d0f4a1d9c73c8e69017a02ec366824d1dbf1b9473b478f8176087c1ea93b9085a0fcc0c685d715b60874638421f843e3172031c24d00c639ac1578e8305b204d438d870f076a02ec3c78edf24b604d49c093bc9c671a5c75f406381760abc3c78edf049a49f47308063083e3a022eec2ef1cfd104e157824d017617743c784131cd649f4730478f83de07ec7414413817604d415785dd1dbe104416c80bd015e1c6c3878063076a3a0c92d8413063e0c9c71993bc88274ab40e980bd017602d42098ee5019a143c05187b70f721eec45b88b9114e1e8442587f9053219143688eeb0c963b848f08ee30b92138421b80050bd31284254806a88273a0c92d839b072e4ab407784110bd20a643fe886d10821e3c2098ee28f1f02f405791e109d63b8421b85790a3212522f4c0bd01761c6432286d11dd6192c7748ee10bd206143038757046a0f44223c12f0ae5104e3c792a7082600344168445088e49be45d88a391461c3292dd2ad01de074c92d82970ffa21b43df87d3029215e477091e11dc614542e480a3019a17647728607192d496e05e80bb015e0c7c1938ecf1c673afc7758e3305d5018e16c82af017a02ec93e84090726018c18f83271d0239fc74892551c670d3c366406381de496c74485c90a2a074c05e80b527ba1ff443687bf0f1e1f4c3f280a3273605240ca80cd00c615d42bc81a51d163a1c71984c1047e127c21b800ca4b7074c05e80bb015e47842758e87005615e417781491cfe48ee3e8831f24e2492276fcee724fa3a322eec2d9055e04d4126871b0e1e0fbc1cc83b527a24dbc2ee87a51d323b641668f0c9d3b0c9405d80af07aa063476482ef05d60bfc11e82f11c520a5c062803101024be43fe4e9987320c940f780ef03a63a747438e991d1617f42f2857502921f4444887fb27b93a660f781d3019a143474c4e9d83de074c8f085891d12179426e85fd1d16033474cc0a30f76229c3fc93dc8f4b39d40f78e608bbb0e649e88325026a093405e80bb0e1e1c642e985dd0ece0fdc2ed8e7918b61b442c986571ced17761f78135049a174c0fe93d107ee087e07781d30bba175c2ed932718be316c10f859d146e019462c42d9855e04d412680bd017602bc38d870f0e32399473e927d03de0ed47568eb705b20c1c2e48eb323c213ac7588593005615e41778ea907aa0ff462d430787fa4f4216cc2af1cfa07bc75b80bb026a49f4756871b0e1e0ed41268e65017a02bc16c8ebb0d9a0c1c75482ef05d600ac2758eb30b920fcc1a98eaa87e731bc1ff8cc2860f0abc73e81ef1d6e02ec09a927d1d5a0934732870f0e320f541838cc30b92176c759925b19810c1e1578e7d085a3aaa16cc2af1cfa07bc75b80bb24fa1d9c75642af860e0fcc95483f3055e0c1c16c81fb1d6e4ca498d824d1cca058406581d3017a02ec9cd938d0f961f440d488b71122386c3f487bd05fe085c0518ea90bee0c8c75a935f1d750fce18381fb055e0b6405e80bb0f0a1b443668eb91d6e07fc09a870f0eb21c649ab86570cfa3ad43058eb10b2617dc2bc84af1ab50b660fd816101960b6474c83f30fda229c3d287cf0ff2019c0b081d30002050c2ba8161019602f405d80b500da12a49dc8ed9063e1e342bc8645094a3b4a1f9c2d903f6058406581d3042e0fcc3e588b70f42019c01880371db217dc70f8ed109f23b5a1f9c1d30196058410981a5042e3a6416c81fb049a0fcc7318e750bb2050c07280e71c5e01441c7818102653a6616c8161019609340e986630f421e9445b88a70f961fb410b8e6907e707ec0e980ef0286176476c42d9a5520b62183c2af02c2032c12681d307e63a747358ecf01de4e6c9c687cb034a06a445b92cd1c421e840348307006a3a6274ec1d307e63a740b080cb064a4f6274ec3f303fe04d412681fd055e05840e980bb1cca) (ReplayFast.packedGroup 6 0xb3478852478d661ad4976818d16993bae9238eeaa4e33bf49388ef2a74f01ec03180c3018a03349d382ef003a030428f8ed705fe389a9fec03101094fee3258788a7f31d9c782436d80f20ccc1778eb3003a00ac11e824f064e3a7c05180350f6e1e3c45b864506da4c229fbc2bb1e054fce03185bd27e201ec8f0852b09d63be421b844b1de200dc25693f31e0e4fd41988ed8a7eb01ec29584eb003e4f8e9f186cca7e7033428693f3063a0cf477381df25c94fce28680cd0d9a1b4436986450a7e472496753f18b7a170c78053ef8a1610fc967c4af091d3a8e19982ef1d6e093c19292cf1d454fb60628e1ea7d717dc4bc53e98a4a1b343748ed4a7c301e4177801d27c14f8e03d93e2a7c31d743ad807905d60bbc060824f27c14f9e2ba815b02a54f9600f80c0a4bf497c05153e38aa603029f0c0d706354f7e03c833705de00ac29584eaa7bb1b449edc6450f1d4f467628eff00f20ccc19b80cd27a14f5629287170e1e01e419983370d9a1b44371866ca7a30bbc2578eb3049e0c9474f92cf814600d496753cf8de63ba29e6c6cd277e3b4c3748ef6a7971bcc78653c99e1e15e472f53c59d7e496e92d8ec89c5338a42788f06a7873c149d6c7671e014e9e7648e1d1d8e17242788ec4a737397c77580ef07aa06629c8cefd1d0e087c28881a926054e36270933ea7071a5c27243f98ece0fe291ece911dd648f41ea82f10332001c17047c18f82028a9b0ce5b0b92395a9abcf0f0b9248da9a0c8a70f0d4cf67708ee723c21724771532ba67e1724764531ba63606640779382a6374ed41ea85dea5f302f405480af0eb6025c00b804f09d613fa974c2bb0ded4b9605192cf8f6e22dc966c7a100d54b2e73f81a71c6d4ab60af81429d3b05840a1406380c60ae474e52a985624d5473c52a78d2e139a942c32127bd49c601b84ad00d5495e45b923990a214fa752c1a915e10b9619083d50012002c0cc84df05c93a7676d82bf00c5177e3b38ec88bbb478478042d98af24c9a126c1612719087e9748efd0a263c120fbc7b70145018e0318eab00c6087c2028eb880c7177c05e80bb043e1b44322806303d60b640fb8e8d0196093476c80bd01761b3436887170e1e1014374866d1e0e47842858f00849b074c05187bb114e1fe405d80af0f1e1e349ed41f78bbe02f405d821f0da2191403181eb049a074c05781f71cc2032c2ee8e771d330bbc11e878e9cef399c729c2470f1d177628a8519259507de2ef80bd0176087c36886450d9a018c0f581d303ee1774729878f0a2a14649e74e53819a3a043748e8a8bbb02ec057823d048e17720fbc0cb0bbe02f405d821f0da2191436681d303ee08fc3c7850f1d3210143748f0883ef032c0fb821f00c607ac16c8e531cee3a6605e80bb0da21464742cedb0cae3b4a73bc24d043e39dc03181eb0d5e02f405d86cd1d32177c0e987951d0939de73484051ced3a669e98e809d0b02f405d821f0d9a1b4c368806303d60b647298edb0cae1b8c7698ed70bee39b625785429ca702f405d86cd0da21c5c3878759080a1ba43368ea50c163c248f082fb0bee3c0c76585c9106f0f5467441f78bbe02f405d821f0da2191403181eb03ee0b640e98e83255a3b9c065878f0a2a146477187f1a3c23b822efc0bd0176087c366806303ee02bc2ef8325063e3afc2098ece8bbf02f405d821f0d9a018c0fb80af1d5a0c847548eab08270d3c175421f80c607dc10f826b84d60c9c1948eac84d73aec1928eea843f104c03181eb03ee0b6412681d3017a02ec057875d0eb2087c75d8e791d223bac787923901461edc3dd88b7114e1e843f887f90bbe3b3417782eb005608f412782f109d63a9c78280350b921e3c14b806b04d619141c984a90c4e0c1c788875707e61a4c2f4c3590869177e1268e7903a648e405187b911721ffc3ef80bd015202bc1ea824705c20bc491e8193032e002400085c91e0a47842758efd08964bcc7798e2b095a13c49428f0a843f104c03181f705b2093410f8eb71dce39d42ef8ec907aa17a428b851b104f4b3c78045e98bbe3b2412381d3017a02bc05187b90f7622e445387ff107e0b9434b8f0123c213ac77c84370896192c9e48ef08bbf074c05e80bb016a02bc177802b047a093c2758ea31e0200d428b878f0146191432587b71df222dc1b6421f80c6087c0fb87671d9d087e28e8413049a074c05e80af043e0ac473285df1cce4d54051869723c213ac3dd92ff1cde10dc22588a71cda20fc9e445df849a074c05e80bb016a02bc17782ff005608f470a803101461e3c3db86450c9622dc737836d8f4217a210fc06303d607dc10f87671d05087e28e841303a6028c10f87b7116e1eac03181f70ece02ec0578ebf05d60bfc178836d1c41087e28e841303a6028c3dd88a70ff220fc3dc88b910961f7c3db88b70f56018c0f581f7017a02bc10f91e109d610dc2ef844b0a6613c44138e53106e388c0d4933c9ca73abc70d80370352020a41bc64b0f19209e73e8e871d0a192c9e445df815e02f403181f703d614740e980a30f7222e43ef884b043e13ac21b91e10f76229c41f85df1cfa3a2c74384af25c9177e03181eb03ee14740e980a30f7222e43ef884b043e47843db88b710a21d9c7728ee10bee12bc29e421f8a3a074c10f87671dc6172434b85de843f087c74147a58d2e)))) (q (q (ReplayFast.packedGroup 6 0x3a440e68ea4a4e31e240318e530a5217ac2f7857500f613ac225843723c20c0419081df01461edc3dd88b7114e214441f9271282e50bca18ced3280301ec275844b003e1d6c19693e528020302a0bce5300f61e2429484eb0896478403185eb086e17bc2ba83010642077c05187b7116e21443dd88a7107e49c42c5d3f10b163952938c333091a12b42fe8eee9ca71e240318e530a1217bc93894170b123bd29dfc33b277d505e3c483011ca649c428483d50a2e142c26e941728620cec9e6541780c614242f783ef0e361c3ca1993f3043e505c75d859107320ed463254338b123b4a938c0630a1217ac289850d24e1394e3c480631ca6170ca158ef4a863018c9fb85ef0b123bf2a13d2fb1cb1505e77e85911cbd4fc60ef93f0a7ef14b42988efca7d312bc938c5fd1dfd394e2e18e5327ee3b52736c00500d5394e736847d06020c840ef85c31d664c24729524d8da219643804e6d9cda3b54180832103be028c3dd88a7107e1ee445c87ff0fbe1edc45b88510f12018c17283331d3617ac2fe8ed69cdb0c0419081df01461edc45b88510f12018c938832d249a3c1429886cd27d217ac3698eff0be239b2926c3010642077c05187bb114e20fc3dc88b90ffe1f7c3db88b710a21e241728333249949c623e87890e2e1c3c9388f050a624e7619886cd0da21b94336527186020c840ef80a30f76229c41f87b911721ffc3ef87b7116e21443c4806305ca0ccc74d924d0bd60cc4760524d80c63a6c2f785eb0aea125432286d11d8317f47854e9b8a4614c47854333895e123474d853c8603077c3c4830100f6478429484eb0056112c1998eaf27be0bbc176832b05e23b4c8f0851b0a1a3bcc9319271006e4e740424eaf80c6136c99f851b0a1a3b3476393f506623af2199c0630a5217bc2ba807b09d6112c21b802b23c20fbc760833327be0bbc135832b01461edc3dd88b7114e1e8441f92711da6123424a84ad0c963aba760c0630a5217ac2f8807b09d6112c21b84db267e3b04a0b84ad107620fc45b88a710a21eec29e80a31d8e0c749fa928486031e240318e8f060250ac10f430186024e8c926541780c617bc2f58575091a12bca0b53a7a7460aec765430186020ca40ef878900c650a49d3942f0b863bd42c8852d284e395aa17c06328563ac29d3c0790652077c05187bb114e1fe441f87b7116e1e84031847d1d323acc9848299053a08f4005800307260e64177849500ce395c05b8575274d3a6605187bb114e20fc031843f1c323a6405f85ef0bd615d424684af285b17f475a4e9980f21ee445c87830f6e22dc3d082ef047a093c7498035001a01ac07484ad1c6a15c47574e19887e01e405187bb114e20fc031864b092a15d42f780bf1d31062e03c80a30f12018c19582fb05fe0bac17782f1047a062c70c942b8a5a3a7e2c485ee9c331edc45b87ab27fa388a0c5c0a30f7222e43c187b7116e1eac70c803528263acc70d843f031538663dc88b90f061edc45b87ab1d3e386421f80310317062c04054298652077c05187bb114e20fc0318ec51d524dbc76185910a5a509c726536f80c610fc325849527de15d476385230bdd0c063c48e8f07de018c38d870f1d9a3c1403c83331d760c0410f850b09ba164478583b51cbe470c9b780ef07323a44632818d04990c06766807906663aec1f7826b03be018c05187b70f7622dc45387a1107e0c0477e85910a5a397ca13c5ef01de0e642ba93268603018c21f8301095e3c2ca08c5231d4f17f42f5430180f2018c246806b0aea00c401a85ef1c563a9c05f830089231eec45387f90f6e22dc3d08ecd00f20ccc75d83ef04d6018c248832b047e198c177829702b6007401383930732054472f4e8f8a623a3c9d1833b0da219647654e8f80c614c42f7941124a63a3c2c49422a84b0e649ec5423a83e3bd4761850b27aa3bdaa0fc47d0a26143476293d51dfd494e1928eaa9d1f018ca08853103be028c3dd88a7107e1fe4a0f94231d86494c19b8e8ea84714c42f7857503be1644a108ea927e23932a10c7590eb60cdc36686d10cae4f8438052539d623b0c03c833724a5507e03185310bde15d42f593d1087e12542468645095e1b4419b94178bfa3b1a9e8c47d1d8a4f549e854118a624fce2f787170e1e0cc436686d10dca162433653f181de38a61cc93268f134fcc2de93f123c23be43c48e291de23b9ca088f0f282e0c8c28d82472827192c3c74ef19c52077c1ea8ef09c5303140668e289de33b648f08ef11e1e3be428d832301461edc45b87a10f76229c41f87f928260aec78654139e1e0c8c77c851b00c61c5c3878eb70ce2091c325829f12fa123c2498393073200142ba8e5b00d24e9e0ad81568f134fcc2de8f0f27e2478477c851b00f63b241998eb7064e192c9d394131dce077c3c453a78b7a3b249f893a706563b623c4cef123c21e2477c4ef1a3c23be425684af1de213b4783541d9d6e3c3c38b870f1df2506e33894198c96341a17fc32b05fd505e75b9415a5420ce2a09c06300f20ccc19a8eb705de103c193823d07260a5c3fe886d0f7e028ca08c1d51db21094746418b83160032a07c4af281e1ac429f540f895e124c2ea853ca81b4f942128e8aa8174a54770540980c6501e94a8eaca80b0e4c20753e580f64f92a01c44b2803035428353e58a3e038c9f284eaa7ff) (q (ReplayFast.packedGroup 6 0xc060ef80bf0166009c07280f905de06640ca83d52595062e0ef8189001210fc0cc83d527a1062603187890602062406580cd238e4a649444189876606243c48063031617ac2f785fd0b123bda94ac0ef1d39472619e806324f50ece0c4818b06024ba497683b306724a521d9c30103161e2403185ef03124ba49768eeb0a224e8c2ba832d252a103c2128393076647242c48ec31caa0c8c9a952ed8a66018c3ac875b06764efc36686d11dc21964206841f0e014ba603192e9252a4a643c252e98f12062c8e58189252a3a1619e8e850da14a560c4878900c6062c2f78301273d472e03193f29d3301d428141898f12018c0c585eb0602062474c91cb252a0ce49c352958f12018c2f587590eb60cec36686d10cb217f438051cb9d3206240c583010f12472c775851b1d4a1eb441f88a70f76028c0ea8785238d472e74c818908fa1e24031818b0bd60c0438b870f270e0cf436686d10cda1b8c76b51c79dca470c7414e9983121e24031818b0bd617c42f78575060212bc74c819106723b3a0c8c33b03213a66257850d03121e24031818b0bd617c42f7857506020c7477587ad1d32063c8e380a29d331c3c23e87170ce23a648e5431d895e14340c8831d067a0cdc75f8ead048e4a542468437087e4a8477152959076210445b886d10a21ff42a182990da619143644189857206228e4c18703aa4c3c7418e538766103a0c8c50d0d9a1b4436986452391062623e818b06021e240318ef31dd6146c0c892951d4a20fc45387bb014607540c48e531d123a0c197940c9ca7470c2128ee483130c0423e818b1de63bac28d806303224a543c48ea5107e229c3dd80a30312063c0ea883b116e1eac26d8e53267649c2752c51b08fa018c2f785750bd63a9421b843f25424c249f48492a54301ec2755295863a4a541354ea58a36018c2f785750bd61254325942c83230c0423e818b1de63bac28d878900c617ac2f884af1d4a471c0c8864b25423ab419184250146075473e419183161e2403185ef0aea17ac2f8830108fa3bcc77584af238e146c38787170ce206448e552a188fa4c24325807b09d63aa40159392a397146c97691c9892647242a151c78a36471a752c4af060211f40c58ef31dd6146c3c480630bd617c42f78575087e472a0c8c18f01460c74193940883170c043c4852d0a62062c770878500c602fc18087890a5a502c0c5c3010f1214c4291818b1dca1e1403180bf06021e24291818b252a3b920c5c3010f1214c4294819103160ce42e18ee283171e2429885230eb21d6c0c886fd06023bac0c583230a5214b428487170e1e19c476a8697049a028c0c788539c2e1ad4686424d8f76229c41f8e9927dd064618087890a52214c0c892a11dc506460c8885306021e242988eeb031614b429187590eb61a5c1268d070d6a4ba4686424d895e335c38b870f0d06199a0c8c8530f1214a405f830100c606340c885c31dc6103c206842507260ecc2088e89049a395a429c3010f12062c29480bf00c6214c75292951dc53a963c485310e1e14b438b867106023bac05f80630d2e341c325940690a70c043c485311dd6062c19185290a1202fc031818f01461eec453883f0ff25024123864b27de0a7ca028ee283171e2429883010316214c9d183391d7d214e3c485310a461d643ad818b0dfa0c0477585290a5a142438b870f0ce23af4429818f1c2e3a663258eaa9c2f4bb468448538f5a3a6476a47ad864e3aaa0c5c30103164e8c9508ebe83170c043c485311dd614a429685230a1202fc05980630e2e1c3c33887ad10a63a940c582ff1d7e3aa4212832726de4d1495c418b860238840c5842503aa385a752c75b00fa140a429cec526123b8c17592ed081a0d4c68447ad86021e2428480bf00c6063c0c688530f5a062c17f92951d7d062e18087890a623bac29485091c3a062c70d485386021e242988eeb0a5214247628eb303170c9c0c547ad806210fc04187af0f5a229c45c883f10a60cca180c78900c61c6c38783ef0602030c06580c5019a4a2493883d5272201d47529417273a4c0c97d91c31d123a1c73e859127e60ed47248e9128630e64a0dc69718c94beea0b83ef0ba61c6c3878eff25f6509c75a83b507324fcc63286971e15505e291852d1ded3a963c4830101960314066939100ea4a2493883d50186018c75285eb273a394c27886011d154e7602e832d01813a963c485291d494e4671391c31c2d394e23e87170e1e3bcc3388e5323863a247488e7d0d2e5062729ceff1e161a5c72952899d02470c76b5271a4c6470c73f82ff1c2d498e71382ff1d8d493676682ff1c553bce38b870f27393a9618080cd0f12148c2e18efe9ca711f438b870f28363ad2180c78900c60c041ea8e5323c214a49388ea528623bca923c7590eb614cc28892371ddf0cec7774ef38f1214a48f080630bd63bcc9f98ed29de7478426d81870eba1c5c38792370ce214449818ef700fa470c2a79391039a491c57f4ea5a4e21e240318e530a520c041ea83210eb21d6c28d850d1d4a1fd419d940127ea3bbe92686cc8feb01ec29484eb089610dc014801f00c617ac2fe832100c63ad47778247006e12b403587a1116e1dfc3fa800d249203a407783931c8239640b781509d4b01ec3c4852909d6112c03185eb030e1d74779928924c63c2c25691c30a96) (ReplayFast.packedGroup 6 0xf541ff87671d92491414f484383be028c3dc88b910961ffc3ef81891e1e3c2c248851f27f20b9617284e08f6b0c0429282cd1e110cce32286cb0dca3c22180c3010666142428685110a16472c91b433386663ab4180818900c61ed42f785eb239615d42f88eeb273e1c5c387847d095e139432586711076370c45b86b310a2150a3dac1890a5a14c42948ee11dd63b8c325843f0f6a4fba273c83d1172212a199c30100c60ccc284850d0a22142c9f9923686670c0403183330bde4fcc135858909cd162e03c832b0181139e03185ef0aea4fcc0ef80a30f76229c41f84e50b163ac2272c4af1c210db61ea89748667077c180852d0a6214a413580a30f6e1eec45b88a710a220fc1b68eb11d6610fc199436d83be028c3dc88b910961edc45b87ab0a5214b405f80b303120db425793f71dea13942708697000a36d21b6c1df01461ee445c884b0f6e22dc3d0870f0a621c5c29686710a5202e40c4836d1dea39b4270436d83be028c3dd88a7107e1ee445c87df0f6e22dc3d0818900c60db41ea819919da0394004800101de192c246806927ce397a1b6c1df01464fec248430183120c04273883706da3b9c7568ee103c2017c8f08ee3108609ac05187b70f7222dc45c87a11096138421b800b1cda12a497648438662210c36648378a1e142c413436d89ce0c04711826b25d24d4c8f081df01461ee445c884b03120db49818e5d2636077c0c487b911721f7c1ea819901ca017c0318837273605d42c781529cbb1ee445c884b03123972981c4a900be077c21b800b25db4f6c250436da3c21ee445c884b0fbe1edc45b87a103be0624981836d07aa065c0cc81a5000201a40ad931b00c64bb441b436da3c21ee445c884b03be0624248938d065613841b652ed81be4bb29b7c32b06a9388e77983310d9a1b448f086e50c8a388c75c81df03120c9405187b91172212c2708f02a677028c3db88b70f4201ac001878e9c47388c75c435580f20bac1aa80c09c47002c0ef83250f1d139e1808189016602fc2848e231dce3b840f091e10a5e3b8c1358eeb01461edc3dc88b711721eac42584e1000a139c97dd3831d7d139e17f82eb09ce3882711c509060206240ef8e2304d6028c3dc88b910964ba48f0933b25f6397498dd2a727593976299875b09c2397499f52fb86020624711850903be09ac051933b25d2018c3dc88b90fbe4d4c98d84a90f76229c3fc80b9086e0024005819907aa4bec2ba84a30c8a0a6297dc509017e02e405993f10ece396c76482ef0b1e4bec0bc533b8f7222e43ff87df03be48dc24882e526754d4e75b93458ece3aea98dd1e10f7222e4425930326761d9c0ef8509017e02cc0c4931aa6771ee445c884b0a1206242709236a6373a8c78092a71d914c0e3db88b70f4239b2976c42d04614ba677c87671df9388e0ef8509017e02cc295852f1dea3ac419280a30f6e1ee445b88b90f561f7c3ff884b09c200141728db59d860bfc1758e2309cf0bc4042430183121c5c387847d0a1a12bc1808ef304d619c42738ee71d5a3bac0f0864b0146370c3db87bb0d6622dc4538851107e150c2ec8e1089cf11f41808ef304d612bc2868189030e018c0ef80a30f721eec45c88a70fbe20fc708857509ce037c6da807b09d6007c01480c106564bb498d4db58f76229c41f87b91172212c23e850d031236d496792e909c24c2270dcea905fe386a974c50d031236d43dc88b9109613847824db5887e4f0a273c50d095e11f477987bb114e20fc70887b91172212c3ef87b7116e21443d081df0e1e1c5c338883709ce01ec27584370a7e1ad496744e78a661d6430584af0a1a11f40c48db5259e4c2432584e71d6e39f435893c0906f14cc3ac860b03123c3c74884910bee20da6dac189000a002421f848900d2065474482091b69384623e848d092610dc21f92a126123c12180c4af0a1a11f40c487170e1e0c047738ead03c23844775826b0ce2192c0518dc30f6e1eec35988b7114e214441f85430bb2124a708c0bf0a1a06242958ee3087e1ed49f786450d96210e3728ee88f6b20f445c884b09c11e2671082ff1d7d0c06257850d00c6077c3c4826b01461edc3dc87bb116e22e445387a110a21f7c41f87b50aea4ba4180884302b605b4034800500664b3c722864b1c69210e42185f10a790c0605c8189030e018c3ae830102a6056c0b78069039600d470852e983be028c3dc88b90fbe02fc0598189030e4c6c9e48ea305de15e411e94131c951ed63dd88a7107e1ee445c87df0f6e22dc42887a103be02b4257850d0312018c2468493000a00240348199032a056c1ea81a50a7a12442f882090c9608cc73e478983be02fc05c80b30a1a018c3c487b50aea4ba40518321064a3adc754857905de392c97dc02725db05d40a952e98f6a1e2429580bf095e143403187b70f721eec45b88b9114e21443ef883f03164b3c32286cb0da61b942a183b30be205d4421c0ad085a08e23dac52b03be02fc05984af0a1a4b2c0518321064a4f44754843f05fe0bac2468e1b05e2210c3da93fca5971ee43dd88b9114e1f7c41f818b09191e2629581df0a1a14cc3ad878901460c841928ea91cbb0bfc28147898a5602fc257850d0312018c3dc87bb1172229c3ef883f0316123496785750c8a1b2c372817907673c342bc8e5c82f302e4180817902a5))) (q (ReplayFast.packedGroup 6 0x12b40748ed10ae238e2002c3010312018c38d870f0eb21d6c29980050a121434288850b106e48dc9238e8501ea1c0427291e10b223b8c75983391d1d139607a85110a1a142c91b850903123b8477a807b09d64f7c757844b07aa3bb4258924481eb1444286850b246e20dc284818900c61c6c38786cd066e4cfc07a91e10b223b8c7598339876a395c0b8c3d50732317207ac50b0a1a144491b85090d9a0cdc99f86c903121c5c3878ee10cda0f5467885370d06333a002c30101ea1e1418080f5000a3b3c7698edd02e2062e0c580631d3d05c6180852d031503d600280f506023b4c2978e8481eb001435783010312018c7678ed303be478429794211daa4efc75e93a51d56494c1238cef27b6028c34c8ced0f721cbc45c864d0fbe22040cc88bb01ee03d445140058a660c040c487170e1e1d643ad847d000a1bf40b88339249e19c46e28eab0c961acc6e141718a660c043ac875b000a1bf40c4817127461eb20b8c301000a05c413584e50146077c76744e580c61eec453883f09ca15d42f7831d9d9e093676e818b8ece3b62002c171095e14cc18081890eb21d6c357800507de0cf436686d10e0219f433d840b1add0016180853302e201b4031800503be27042f785eb0aea17c418e406d8eb21d6c777400582e212bc180806303160b7405187b70f721eec45b88b9114e1e843ef883f0ff22eec1ea8ead26764924035806d0c8a0e4c002815b0da2123405b85750276055c728400186020b7405187bb114e20fc3dc88b90fbe1edc45b87a105aa062403193a512e606640728009000203bc246806927ce393a0c5c3011d9e3af49ef83371d1e062c76c41718a660c040c487590eb605c49d1824d06721bf43d64bbb83122eea3d6d3a51dba33bc3598cf0849b05c405f80630a6209344e08e53257509360b880bf00c64a7c12645439db215e4727424d8a5602fc2578301247a05c49d191ca82e312bc18081710f5a09340ef8eeb0a863b3a6e2cdc90d7237122a1ceab1d46192c3c8424d860205c43c2830102e21eb42a182d5014611f438787170ce214cc3ac875b0dfa12bc94a92651d6e3ab475d852907aa09349848e16a52b0b5418087ad24ca4d14756526581461ee445c87df0f6e22dc3d08189030e4cec035864b00023bac9da819890773b3c3b38edc8f5b09ac3d6924e8a870c0405f81711d564ee476e823f282505c6180853102e2078476c41718a620c0476c830102e2150c18f8eaa8a87150c29584af0602028c3dd88a7107e02fc76a843f091a15e49328e4e82e302fc29580b3095e0c0475e82ef004e08f405f80b90602018c76a93b9087e00d403587a1116e20ec3bf848d001a15d42bc80e91c9e38e40b881529d47018c05f840f072602cc96b8eaa8a8714c405f80b3095e06242a18eb71dce0c94751933b1d9219141ea86cb1e1a49163488cce8a8714ac05f83011d9e062e257830124a6028c3db818b259622dc32288510d961b4c2ec8542a47b0b7405187b7031622dc32288510d961b4c29f51cb86023af28e3d4011dfd3be6284850d0a22142c91b93bf28023bd2760cec11e16148477e4ef19d8e14847614ec18a4a14bc77b4e6d8a62149478347a59df23b2478791e107aa1e947804e3383123c3c7648ef11c663c020c8c4af00c617bc2f585750be2064272ec07500f6140a719c43f254d388e67485d919b9384621f84e097770664000806a9383077c0f08ee686030ae4180418b8f76229c41f87b911721f7c9f792cf03163b8a180c06325320c023f8c0632531177696080a289230c7c92443018312018c18084911dca038c2ee850910864de44e087f08bbb0c042488ee501c6062403185dd1dce471c29181d5108617bc13589c10aea028c77087bb0b22229c72887cf2529177618084911dca038c0c4806303c21774421826b1dd6028c3dc88b910962704770805f23c23b8c5dd80c106564bea5ddc0791c6627124e0ceeb1d5a1c5c387847d0c9619c44df89c11b8633b406086b30656371475f834305b62eea421c33126bd177618084911dca3ab40c487170e1e14842928ee10ce23bac3258dc30d664f3c6e244918602018c24885090bba17bc9f988430b12142403185eb0bfa3bda421c50900c617ac28d8ec08bbb210c9eb8f0f0a36145c2ee92e89087142477983310d9a47843748f070a2a3bfa248c1df0602018c248884327e609ac05187bb114e20fc7088ea5285e1244180884303be018c9f9826b01461eec453883f1c223a942f585ef0aea174c9f885fd284d38460318ec10bd5210e0c487170e1e02cc05f85230a5a14c42948e9b282e3ad477f86710c96370c676869707ee1acca148d351b8a1ed61a982ea8923077c18087b510864d4c0ef83010f6a210c13580a30312384423e91e10922388c1ea83f919dd388e02f80630b171d9c7838ec901c6162a248c1df01461ee445c884b0ffe1f7c0c4849105ca48da708c26b0602062403187170e1e19c49748e110c9626fc6e18ced07aa1d9c3598ec926de3712708c7b911721ffc3ef81df03123c2c24880e307aa091c0cb819905c248f407482f11c8a06c49598e2a9087018c77983310d9a017c37483551d6a3b1c192824727b91ed618087b504d6210c97485211b6b3c1c3b38f0a90871c5c387847d0ce24d4c0ef80a30f76229c3fc80bf01660624421864b19da) (q (ReplayFast.packedGroup 6 0xcc41ad86cc83130cc419986cd0da219140c481e70f4a0004031871b0e1e3bcc02f942b06aa0d2404d8307076a492c73284e5864a39da200c3310d9a11f41ad8ef287671d6c72e435b80c60d6c9ce43338312079c3d2800100c61c3c38c80b30a1214c4297809b09ca0ccc7398e6d2496068c72c859301ca15e466e8401076513960008531013614bc28480b303ce1e9419881970642028c3db88b70f421e221d9c3ff264d0cce15c80010a62026c29585090166079c3d2806307663acc7388f01064a0cca1d9c0010a62026c28480b30662018c272924b0346009c17783b3064214de1928ea8876710fc25781e70f4a0cc400280a30c8a1eec36588a70dca20fc1d9848c89cb0004298809b0a12079c3d283311cca0c9400286451dbe1b2a0c4c1e70f4a0cc400080630eba06247358ee500ee4a040d1801b01f60644000930d1cd601dc03181a301f638ec0af93670562142429585310a5e3b8c77384e51dc106260f387a506620004031875d0a6e06243d6ce730b1701dc94081a3003603ec0c8c58b018106260f387a50a6e0004031875d032206249df8e6f00ee4a040d1939d01f6162a0c4c1e70f4a14dc3ad8ef323c23a640f387a50a6e3bcc8f0805f03220cc436686e503120c84000806327e6030404d883701be028c3db88b710a23c0c37286d303ce1e9435791cf1e1a17dc9e941918662079c3d285370d9a1b4c0c48321000211f428684af1de6064404d80a324ae1eda3d2c00100c6032c06280cd1d16389c94b8e728a6f0004298809b0a5e14ac28480b303120c840f3833100c6028c3db87bb116e229c3d087cf0f1214dc7398e6d2496068c72c80e501f615e49568e408f1300040318e6f2496068c72a80fb1c7a1b6e019815f00cd14de000806300ca39c4780924b0346395c07280fb0af24ab471f4333a496068c72b80e505b30e6416c418983ce0cc400080630eba0ccc0c493a31d8e399c77c80772502068c07d8537273a162e06a80df03a114de0008e672496393403b8063034603ec71b815f00660ac429585310a5e05cc764819709cb137c20cc4af0af201a41f9c48d06734a1c3d041e78a4a210a061c00100c639ac75f807701850626198806303123bcc36886cd00be195c1aa8eca83130ccc1988001016614ac298852f0312065c0b9809b064a079a199c0c5019a498a0f3c5090662000405187bb114e20fc0328e731cda0ccc92592b51cb1065e00080631cde030c76141898002018c73280c31d5105ce00080631ce23b14061d2e10345026e0f181e71cb6492c73a4065895e001405186450f6e1b2c45b86d32471001695c93ee80030004065800500ca3a043c2833d24f901963f8800580020334065800502e60ae404d80630312000406280cd000a019406580c3032e3884775807509e23b8c34b89c3060214840608347068a372469b8419106620d444f86de86033ab477587170e1e19c4770864b1b85065e04d82d500c6062400080c5019a001403280cb07aa33bc0cb847d23c20c043b386970f4a470c744430180c60004061818901360f544ba89730196033400280c500ca0c040608347068a33c466186db063b227c41a88330835065e0c4809b07aa001467787170e1e065a180ccef0e2e1c3c29081978ce233b435c93fe8137000406680050196026c0b9d2890639026e00080c50f124e9c00080c51c36032c0669271000a49340318189013605cc974805f0b1505ce38b870f08fa192c33889bf0b15026e031818900020314066800500ca1c5c38785210ce24ba43258dc30d661d9c9e58dc480cb1c5c3878ed71dca3c2c93183d50ece33bc78386970d723bfc67691e10a52471c338400580020334061818900c60014292884306724fb4767807507aa25cc060833b1d560194769809b060e31741f993bc80cb001429288430002018c06193ed00ea062406683391d9e0f544b980c106763aac2788ed5013a026421f809b060e31749de83cb02ae293c0a8857500ca03942468199252620f204dc063000a14944218001019a0ce476783d50312030c9f6807512e6030419d8eab01963a0404c809b0e361c3c1c983b524920eec0b981970ff9001600080cd018a030c0c480631dae3b94713926306620f5403a897301820ae429783310e2e1c3c1998ced059a19b2000c30100021e148e4800180020c04002853687e70f2c2c78156832f21b411887e5034a065a002c0010a12001418080631dae0fcc19d93cd27ea144c76a43f386023b3c0028ed709ca00040c480630eba1c6c38787590f5a3b4c96e85151db2470c2c88435076a0c1e18383f28f5b000400283010a26146476a87f51db11396000830109ca14da34cc0631d4e3c3a29bd2df1db91396000830100c6139475f8537267e136c28a8e8f1d9114de757941e89cb14249ef942128450ce676b8ebd066e4f820c5d1e10ce103d69968eba80030c0400087852392000600283011dae000407a8ed30a423b3c0c58edc81eb0c0476781df00023b7419480a30f76229c41f87b91172212c0028ed700c603d49d1883b282238ca07acedd1dae0c742918ea480030c040028ed70a4a000419d86cd0dc63b6a000c00506023b5c2928ecf03be0624031925301461ee445c87df0ffe212c0008ed325ba50841728ebc80030c0476781df000a3b5c0c4847d27aa3af49d280010332) (ReplayFast.packedGroup 6 0x3ec32c83370052494c0c483f90f4a1e2429f47a58d921d643ad84a1098a13043804789848e19149ed878d0a2a1ff472d8e4310da0e640af92c88cb3494c03187590eb61b4436680c103221c0432b8eb1065a0fe672a83f91c7906463ae8190831338dc1fc8e4c80cb001406180630eba062403b92810346006c07d806500da0cec060819181c2035c0e84065800a0624925832d0186065c03b8063034603ec9298065066e06442c5ceb30a7f395c71f83f98732057c9ec432d8002018c0f181d901364b44724419780c6032c96a93ec832310fc289925300ee018c0d180fb01ca492c05187b70f721eec45b88b9114e1e843c187cf0ff206440cb82dd9c9638d499292ac832f01dc03181a301f603949258247001a00cc71683992491064603b8063034603ec9258e370db639320c4c0c301e9019623e9350800b030c0008063016602fc28485250a6214bc3d2809b01ea492c0d1802701f60bbc0c880051caa38f4019815f2545001606180bf0166018c07a81a3004e0bbc0c880fb24960004298809b0a4a01940c486450cb200120c8c2dd1d7900160028f0883131d643ad86cb057e1c02032c0b300c6030c07a81a301f6492c0008531013614943d2850924a6028c3db88b70f4205140328e570db638fa0a2c7a51cb21b6c72040658a12030c92980010a62026c29287a5017e019207ac0011cd1030e00082b100c6062407a8e6b261a3bac03b81a326ce00a407d8e3b02be030c19186971dc647842758ee10a12147c29487a51dca3b9c25781e52485030e07a80c306563afa07ac18900c61d6c07a814527460cb42c581970f5a14cc03d84eb28064e720a2c0f50002018c0c8814500f647842758e6f0052068a0a2c191031209ac07a80010562018c1fc807724964a040d1858b034a039407d832b0f1217bc2ba853f104e1a5c7598e571c7e0e64019815f028a20de3e588b70f860462413d24b1d8a39340f187e48a7f397c7668ebb03c60e64930853e8f130cac000809b0f121f943b388268fcb01dc03181a301f6039492580010562145c34b8ea91c6e39340af839902821f4444887bd0146032c0628e7f252e38723c4c001013601dc03181a301f603949258f0f0a7e4f5c3e888910f7a1e2405143f98002018c73787ad00be01e419582eb069a03020c8c18904d603d40008063032217bc2ba83f909b601ec275802b005210dc8d78e791cca4bfc28d8495108221b43fe939300021e3473343f981ea018c0c885ef0aea17ac0c4826b00020ac438d870f07f2492c2c583b5065617f42d0859d0c021e940cf87e50fea12bc9f486971d8d1fd651d83ff14991f96031819f249600041588e5f1d9a3aec748839927750fe623e821f000239e47328e710f5a192c21f82fb092a398c420823f10da1ff414c4191831203d40008063032201ec2758029235e4e2a0c8c18908fa09ac07a80010562018c10f81910b160cac92d83f900ee018c0d180e52496000404d8e5f27923aec1cc93270f13032c06287888b171d742c547ad80024aa207ac2b901e9065e00082b100c639cc73c93e526a903d600080f50666026c05f80b303120ac4031826b032e3b043d6924b0346009c07280fb05de3bc434b87e523c24f9477b47e588321e942908ef48f5b39cc2908e6e866702fc05980010562018c2918e9b0a5239cc77f81a30d2e009c1778ec6832f062407a80bf00c6065c9f28db4832f000404d818904d602fc05982b100c6065c92581a3004e039407d82ef0832032c062925b0f121a5c74492971c49065e28480bf016600041588e791cca4d5417f82ef1c2a08f4062941281eb0ae400080f5032e026c0c4826b0665065e05f80b300020ac403193f7285614a40cb86971de90cce0668509017e02cc03183332496068c01380e501f60bbc20c91e11d62395471e839902be4afa20cc50900020ac420c80a30f76229c3e7853f0d2e3acc72b835b1c7d14fe72f8e4506b63aea20cc50900c23aa4726839901464b0c99b4333819a142405f80b300020ac47378e7923c24d5417d82ff05d6398c70a82f1014600d49788084800b12bc0668509000a395c71f803302be490a07ac18906660ae4043c0bf0166018c0d1802705de03ec072924b00020ac4043852901ea10060f18e5f1cae05ce34b8e4c81eb4a14066850900020ac40b9835501461eec45387cf01ea192c72f8e4506b70e6499a4173819a142405f80b3000a3c1475981731cae100471f4087a4961c3c23e87170ce202fc05980630346009c177928501f6039494081a5095e0334284800105621c6404d859308320d6c9e280a30f6e22dc3d588510a7e14f42f885f71c460b6c04387810d621e2674892971c551e062ec8d8e8833000404d92851e1e3b2475b8e5b1c861006123839902be4af21add285095e033400082b101461edc3dd88b7114e214441f853d281e175472f8e291d750d56766864b1d510cce00082b11cf20ccc9d183548667000473c8329095e033428482b11cca192c1998355a6aa14a49c4433380020bfc3c08e14832300049c541898002018c3ae833103ce1e940c48e6b1dca01dc94081a3003603ec0c88001261a39ac03b8063034603ec71d815f26ce142429585310a5e3b8c7738ee1087e10620c4c1e706620004031875d06661eb419981e700c60ecc20083551de60624a15883686ab))))) (q (q (q (ReplayFast.packedGroup 6 0xb747598e571e0a4c241cc8c6285bb065c06192a907aa1c6c3878005076a0b2c0ba424d95b20ff4577419f8732395472f8173283105d60008dfb1be650c4707417182ea05c20cbc0c325521c6c3878005076a01b40008dfd1d7e3b147548e4d1d9a03bc1cc81450bbe14b42f7857502921f4444887fb05863a5411f8296828b1c5c3878ec30ce20d542e18c9a81871c6c3878005076a000419881e7018639ac7388df500b2036c0a2852f032d05167328e4707321c3c38c80651cde164c73a85790b76322a061c0050186051402f852f2856079c198875b02e2036c0cf41458e361c3c1da806d00ca05c40a280651de6079c1ea824d0eb6140c16cc4ff008a08ea126c7190e1e164c28487590c160b949b082dd01de3acc77a8f01049a0b62172cc5d1c463adc1cc8e5a85bb14242e493611d6e3a3473680ef0732033c62f80a30f721eec45c88a70fbe1f3c0c98209028105c638d870f076a00046fd8df31c0247140b840c383ce0cc438d870f076a00043ad8dfd1d7e3b147548e4d00b2036c1cc80c30a5e067e74c80c081873934387871900ca3b0c2c98ec90af217246454005800a030c9544189868a03020bac3d502ea1a5c3b3941c82eb3c3c16781888187001406182cb02e9064634b885283131d9c788417580021c5c3878dfb1c02381c70783d50d2e33bc8e285910ce2506470240058186016c0008331000a037c0ba8ef3018216441658df5000247141b68e0082eb00040c48531000205dc0ba82cb1c1505de00082cb1c0d05d62848005018601b40bb88b90f7220f43fb886901460b2c2e4852f0a12079c02d80011bf63824702843f0322178c2ba81752602055a0c8c5d9033d05de2e4852f0a12212c0bb8e111dc105de2848190800b079c198805b00da00040bb8df51ce6398406d80cf000a065e1d980c082ef079c19880c300da05dc77986d10b2219140cb8eb71e023a3478382470a16033c3c7419783ce1d642c8860b08fa0cc402d8001032e471499e85c901b60f5477f8e8927d603020cbc1e70eb21644305833100b600040cb83d51c023b9474180db0bee26ec06041978b1e388a0bbc1e7018601b428485310a5e00140cb824d02ee3a340678e6c849b3bfc0678e8882ef0f5407a87590c1617240c88ce91172176441e8177149e083c7438e8b087e067e29d848c832f3b940678e828323212c3ff87df0b920b9207ac0011bee033c70440c380020b2c6fe406d80da0c8418f8eac80db14dc75f40058a6214240f380a3000a01b407a80c283130b2c6fa40f58a62000407a81799c0205161678ee881eb0e4c000830705964712061c50901461eec45387f901660cc4061936b1cc9030e28480a30f76229c3fc87b911721f7c298800127020f5406182cb052e37ea061c007048e066475985c91d6d01b61988359059a4db436540058f7a224443587b911721f7c2848ebf1d8a399c7638ec91cfe17242fb85e30aea05e2000c005000201b43c2408791221f22036d1c9000101962988ef280c7107c9cc40058fe200060618ecf0186018c002800100ca01ec03180f5034600a427585290499019602e852b06764f8c03640018186001426d92dd01860014000807b00c603d40d1802909d6021c28f85291b69000600080630a564a8401491af1cd1001600082b1000a01949d187ad24961004002806527461eb403b8063034603ec061819724964a140a281891dea395c71f803302be49fc051850927ae3a7c7804189800a01949d187ad00ee018c0d180fb0186065c92592850312028c284821f0a2a145c74f8f0e8313000415893a302e61edc45b87a103121a5c36d8e3683131edc45b87a10db63912032c0c30002018c3ad80f5249601940f181d9013639248e192970a050196061800504d603d403b8063034603ec0cb924b0b16001413580c301ea01dc925819700c6068c01380e501f601940c485150a2e142c34c8f0a831301dc03181a301f603940cb924b01461eec45387cf1c9e38e41ad8eaa828b00140618001056205149d1818882e705cc72f41899daa3af434b8edc828b0014061800101ea492c0a2809b065a021c19941458186001413580f500ee018c0d180fb01ca009c38d870f24960ed40cb847d043e01940a285ef0bd618042ce85fd0b42067c3fa84af27d23c2c75a8e190fc90516002826b018603d403b924b032e018c0d1802701ca03ec032847d043e028c3dd88a70f9e0b7400280c304d603d4925807700c6068c072819708fa087c9de8e4f0a864c9a032c0bf05de1062002c0c30002018c0028065028a0174036833b277e39bc03b92810346030407d8190828b001406180f524960cb4061800501ea01dc9258063032e068c07d80e524a614fc2f785750312392c71a8eb302be050c3e587d1116e22443d087bd028a028a0c4c00500c614fc2f580c300ca03d403b924b032e068c00d80fb0052494c3ac875b03121b241fc84a10aaa1a443804189800a018c29f85ef0aea030c03280f500ee492c94081970346006c07d8659066e0394929864503121e3412387fd27b621b43d487d3028a395c1cc8148828b1c6c38783b501860004158875d0eb2142c26e8145060e470c21a453f818603d403b924b00c6065c0d180fb24a614fc77d8e4b1c6a3adc0af9329254514fe061800500ca03d403b924b00c64a040cb81a30036) (q (ReplayFast.packedGroup 6 0x153427f408187260204158806d000a0cbc20f840d03f610941f780011bee47146fe8d3719de0f5c20a882d1176202c98a83b9151624cc61a408180da0014197841f081a07ec21293b7261e022401dc2fb05fe495417882cb000237d46fb91c51bf237bc077803b0352031c04081950f56028e45b87dc81130014197841f081a02bc21293b7261e0b2c0008dfb1bfa0c7c34b80a31c1d01b600293b7055d001606180051daa492c3ae875b00ca0af416882c501ea07a494b9281063606940dc936300da3aac71c8e1f1d2e3af49de803f05e608fc14b87fd10da1ecc04440f59dd21d643ae843524961c6c38783b5030e0ac418384dd09be05dc0c880bb1d02078c929924b01ea4d940bc40f582e201fc70f8e971d7a0bcc07a4191a4a605dc03b81a301ca03ec0c88e7d1cf638c41cc823f007e0a5c0c9c00d270a1ff20c8c077034603ec0f19253249605e67558e391d2e4ef411f927502e905de9258e4e82eb039c0ae814081870ae4002817500ee07a40d1802727264a5c0c382b1059600043ad8e071bfa1a5c0618e0e82eb00040bc80050596061c158924b00ee00046fd8e071bee37cc19281d90732028c70785170d2e37f49b182fb05fe0bc46fc8def018e03d601d802e8147000419881e71c1203d428580a30f76229c3fc8175053e08f412382ef1bf905d619880010c8a1b2c3728e0c800b001415e8065057200120b9c1eb018105c60638e1e81370004706408580f246e203fc0790eba1d6c94682ea800b00149698065800237fa002c001000a02bc05d81d300ca39ac7388df51cca0c9403f92a91cf20bec17f82eb05de145c7318e1505e2005401d802f0192031c73991d31cc101fe73283251ce2074c05e80bb015e079c3688e730c8a142c04282ff05de385411e807e810b39c40f38e730a1602ec05e86d10c8a3bcc73280011bea074c05480b5015e1c6c38b871909ca03240678e151cc2011404281eb013501960329380813708640e180730586042424b825f0059021605e80bb0d9a079c0ba407f81921e3a032c177010a09ac03f8005017602bc38b870f02e207bc04d82fb05fe0bbc015806502e600047078df71bf237bc28b818f8076051606392f280cb026c17f8064813700140b8871b0e1e05141da808500fe02f405a87170136063c26182cf0cd21624252418f81361c5c38787590eb60b3c37b86691d960f540c88f1082e31c6c3878145076a021403f847d000a02ec057871703fa05c417f82ef005601940c78173859e19a48e04171a4b60f541728c6518ba1a5c9ab4145800a07e40cb8085800a10147818005017a02ec36680af08261c6c3878085076a001405d80bd0da2191436681e700fe074c036814503de01940b883d502e6392c75a8e7d01de142c06780a30f7222e43ef8193034a05d61a792f882e707bc000817307320b2c6f94173848e02ec05e86d10c8a079c0e980a9016a1d6c6328c5d053e13fc26e87fd0892013c43687bf014603d425f80730b36127a0b8c1ef03a63b1c73f8ea91c9a142c06783990bb9051638d870f010a0ed40f3800500021d6c0fe8065028a0c1c16c91c4828b02f405d86cd03ce086c1a992f8810b001405e80bb0d9a02bc209800503f2079c0f5807f08fa02140b883d5059605120b8c7590c163b1c73f932b1d9217dc64b83ff19d105163ac860b000247147058e091bee17dc6744085800a07e40f3875903d6182c0a782cb000247147058dfd07aa388a03fd3810e1e001405e8ef30e2e19c405d80af0e3601fc7598f05261205d405e8ef31e0a07e49d6407f800a02f4779826b0e1e1c5c338821f03a602ec057875d0e36067c1da807f03de4ffc0a282d505f60bfc17582ef039a0bc411e817102e63ac47258e7d1c363a4c21f80ef035200ec063800d010a02020b9c3991caa3924709864b018e1e3a0b8c00102e237ec1678eb882e305cc0b882cf263d05ce6318c9b031a2b9a0b8c0011c0a37bc6fb864b03522b9a0a2c70f0e2e19c404d8145059e05cc75c407f8e361c3c0cf83b5000a02f477980bb015e05c40c793c5059e01fc175419f800a02f477981f9032d05d61da8e570732318c65983d507ee1acc7628c750f6a32d20b9c399033e0f547264145828a0f54a0d409b800237f41ea8174800b0004002817880ff05cc03f809a82e71c3c38b86711d721c6438785930b86326c645931f27923bf2002c00500f20cac177801d05fe1d6c0b9850301c6148c060417382e6065e165818f8002383c3b38e0a82e7001417f875b0187079c281409b86960c1a042d3410f5d01963ad8502805f4eac04240058e2e1c3c002802f2552077c0ee89c11dc63ab475f8eeb1ca2164434b86711dc20c04325818f1a0d00be0328e6b03c6026c0178e4680cb077c0ee89c11ca200be2c88064800b000400280c32552065c16e81790e361c3c1da806d07aa00bc7598e571e0a091c077839918ca1d9c35c8f01053e14b42f787fd0aea21b43e98148805f0f5423e871b0e1e0ed4036817501b600bc2e18cef02e61a5c1cc8eba85cb01fc216830680ff17249b083991d6d00be1ea895918ba319426e85c902e61a5c26f80ef1d763c3c9fb82470bde15d49f881490fa21f3c44888a70f16200c3f0800d05c2064c017807f05e2069404b8e2a85bb00040bc870f01861c5c338819725521c6c00283b507aa) (ReplayFast.packedGroup 6 0x440998e1305b6383a715c2f3036642bc16090aa9c5301d403b8fb505e6400c1608ffe9c4f0ffc2054e2580ea01e47ef81ad2045388e1798fe09c4322ac90f93749c3f01d403b82f31f9d387603d80750a9e140a70dc6110c59384e03c8e131c3606a40d6900a9c37384c03a80791f6e069c7e94e19816202bc03d840f0009383e707891893ab08ac0e649558216073a48ec7390fb123d64c088f512aa24740c689c892ab0f946fe822b13aa172c4e448f580ea01dc47a891d07ca255470d89371c3201e403b89e905b642ea4b6c077216925561e2895512da0dac130937510124c841ef8e0d126e0b6c4f44e1b87ca01d403c80770622386621681cc91eb386470d81a500ea0084008807900ee0f2c1e288f5026625540898fb51ffe0bcc8004e1b834a0084008807707960b041e288f50266255408990029c3324dc03a80791c3224dc1f1807500f20b0435683169c330d2c1884e0b87ce382a706c6ad07c601d403c8e0c9c2f1a9c18b4e158b1e208a709c07500f201dc7e690ad03664002707c18d138938361a583169c1709e418c4e058e5a3812704c81f1029381e8ff88c29c0b0e7c701c74d0f3a22d2700c5590a0537fe396836b07e248326fec07500ee07320acc021015e05442cd81589bf71c0c383857c84b7096c12e87229bf308fc20f4df78a2e49426fac72f0ed537ce2168421229537c630891b69bdf18cc6e2d1b50e95370e30886309b6b1b5c6c7c7991161337611491a6996b1aa43494c638c1e185c65647bf8f7e1eba5ddd37d0f5d2bbe354863a938349b40a14973858e3eaa45fc49f0f4522ee02a802c830703640c18072917310ec21c915c916f1aa432048858a4e2212457cffb0b123fda453c1d7258e051a452c7030ed1228e1ae882e91430b6c3599142913f0ffc917489d812a0742449c60f0c5922463ba8764911b1acc3b548878ee21f92442c45107f1220e3158787111521fe3b8876490f71a8c38048798cb20dfa439c8ab243121c6384862a90db1a1c31d486b88ee15ca433c7430b2521963bc83590df1218e3bb876490c30d8c1fe839e87c30f843b2485b88ee190242cc82106ba0b5a34fc6b30d3d21463b187610ded212e19a840c90931de43b2484788ba18aa422c12d0ae5210e30f861d0059087610e860a8453215c20b421d845208740604841825e0e4241fc36507bd20ee3a48835915a222a419c6110d4120a619a9372904f145c0fb482580ea034c0604817889212f41b64811a63a4a82247c48f067201aa405c1f102020672403c6ad0a09200e05680ab0d991ffe0f1839902811ff619281df24bd03fe04a81cc81fb00a407e80ff00da197632e86610e451fe6312872286170c2c352835e8feb115422987228fe749a414c4433830a08e2215c43308561d923f8c52107f11fbe2cb80728fd708fc3319269052d124e249829a8c07180c11c4427884e1d923f3c16f026505ce02d81728f7700c43dd46ed8dea1bb43b247e58d4a1d923efc1fb0fbd1f8e10a8083260e1faa3efc33d23a1124e96c84928fbb4ccc10a47db814606523ddc7bb00cd1f5e1b283d8842714841b641178f861fa408b82130fa70dfc3e8d21f105a10523e7c6ef0dd61d92187c30f061a1d92211c4230ec91f2e08c814325621f0a251c119010e128a3e4c1ed08190c56998806a86230c543b183108f8f153438047c5809a034c1868491838a025a20cc49124e610623dfc77f0231113e36d8416889b113c22687228f7b019c93584188f771e8c98380828f3f1cb43cf47b983ae4aaa3dbc32527e11ed628a92b482eb075c0ba47b383ae3a723d6c31f25ed1ea600091c48f4b22bc4414793915e21823c5c8af102d1e2645787d68f0f22bc43c478391761f9a250c8a709411dfe45387c6894b22dc25241f7916e07da20fc8b7083d1c3645b88488db720d44194699906a209232cc8351021177e41a87da8bbb21cc43845d190e6218a2c8c873108d163e44e888c8b1722744424563913a21122aac89d10f5137e45f84de8a8722fc443453f917e21fa253c829094d14de43688928a1322443f744bf917212fa24fc8b9093d13ae45c87f289cb229438644df91421c3226ec8650ba112fe43385d0894f216c2b144a590b2158a006c7930019128e3c5800c89431e1c006449f8f06003220fc77f00191066077929a88274d7493d440580f247ba200c0e123990bbe03c82ee85d301e417442eb80f20baa176c07905d90fe602f84a082a3016c0a8415780b6055a0acc05b02b101ce02c8072812f01d404b415580b605520a9c05b02a5067603b819c834301dc0d043d780be128a1d9c05f09490db602f849e8077136c01d435b80024cba1aac16f27610cce22891d68477012411d432f8002382a196c0011c110c860008e06860f000470243018002380a17dc0011bf90b960008dfa85bb00046fc42d9800237da157c0011be50a7e0008df084d700046f7423d800237d210fc0011c01086627d876483cf00cc0d141d38d521d920b6c1eb00b605b493b41a3a6161e8c45c87c50231067e44e8806832f10c43b286a9078a0a320c8c3e3062505e63bd91de82ef0f9c356831282e31dec1f191b081eb1ab427f40c38b960852040c607046901b602f84a680c74d643f1403b800a018c00292a5000a1094197841f276e103498781fb00da00ec16580808113))) (q (ReplayFast.packedGroup 6 0x26de2b2886a93271c9c3b448ed8aca15cc23b88e70c56184447649518016042c0c088f30e9e22ac90f85cf119604bc46982d711ad229e1cc8325114d23de122805900be244c7d046f18aea17b229ac6ad012a141a122c5390de223dc25584af00b60164122859b030a26dc4a88477059a3cdc378853900160f044b483cb132611fc4f5874f116a1b6c455921f095e017402c85351ea20e6420b4951817202d402c85e71f3114d60ad853913b20f2c1e383c1132625444b4820b06c604f41c0837f007e098c251424591ee14e437884ab095e14d42548e430016396c12285b69cb7016c02c8e4f859a3cda122c00b13d61d3c459879b115621dc12285f902d539261668f82848b15942ba810b01ce15cc23b869313b218cc3158645048923de00585390de227ac3a788ab10ee12ac257892d016a029c02c8e491ca23e6c2b88f2f08ee276472d8e4302ba393c11c84310c5623dc30889e49cb702e405a859b0bd91bc63788e49122702e405a85ea8de312bc48986f11cb5397e1fb92269cb702e405a80590bd63e2a489c4ab095e02e405a8059122617ac7cc4e59883a103272bc0b5003646ba489c92d1225277616686fc92630e341f2812707a124b605c80b500b217ac19749138d4a12ac257800b016e016400e876512260fac1f482e9059a0b1c33f86891cae24d43a788ab10ee24b47bc82f31e3217e40e28f54925b24c4729892c926b24d44a9826713b9395e02c8f629cab487c1bf49138016173c48d874f08ee22ac48988770cfe245c729c60f0c55065e0cb874e91ef1d9405a80a700b2006c00783e108520f8c1f28097033a23dc47d8f231e2606a479048fb91f63c5c0d68f4691f706cc0d38f1491ef246c47d88f70e9e11dc455891310ee38ae1338632848b0914221803f001a4ebc24a4e25817202d42f647bf8f7e020a005c7570015264e4c585391325387640682d680171664005448f80b23cba005ce251c56002c247813b0b560f0c4ad448f9c56394a005ce2b016a0f340538e2502b608e470e80b9016a016c2f690668007002c001848e9ca716ac4cc4e1d8b563872715c0b51c5602e42f68e489ca3016c02c8f449c9f01647af49e58d4a2792726c6a30c75392e02f8e4b095e12c481b4e4b80be016479484ab1e4d392602f8059232e391e2578fae9c8b1aac3b24e4391ca14e44784e418cc61e8414a81f68fa70d8c3e94e3f90f2224a71ec3ef076938ce39786b523d138ae05c80b51c5638ca71bcf4102ba3caa719ce2502b602d40538e331c4a16ac71e87550eae01641978e371f5238e43b24e3d8eae056c02c8e3b1f5e38de71b816121fd38ee05a80a704720f941194e398172029c35285589c6f016c8534e3582be058480a4e3180b601647a18e311eb938ce1e682389c6305747964e2da32e192c8d04e258b5e3892715c5990bd938a636d88c89c4b0f341e188db11aa0ff4399876d1c47232436d8414913b0fac44e4e1f82c2058c7fe4e1d933a23741088982903305840b18ff88ba3174440c491f91d6237424388de90ab017c02e884f8c3619b241cc0b9014e247a0a3d26b028d1e463c8829883bf07740ef920c8d87482c20b453d8e3a1c8412f450b847e0c9c14c43158a7a0c5442a40d1808a034403944618a161384230883910990fe629783f88a6f02b405586d089c7138c3618537109d38660ee80ef0291384e2b586ff88b21c8a37dc6fb0ebe1bfa707c211045308a43a74e0d9022140a4eac18707b508be11785510c1525b626d869a92cf22ac4afc8770c5525662b287430e452556308862a8cef186c33b487190e20e02441c6b30c22220c34d494f86e6048c1c8493b82420742495c6b10c2e1a6a23ac3eb0d5a025418b446588ca11d4016492787fa105a43ec6110c5a21e643c887c924301d403c86ab050e0c623f9c7f300d519de33b863a923f1b8c2ac4919a3561daa47cc26726e923d61ac870087a70a0431e41979156487c16b4159879a23d40ac81971c1a248449383d30b92172c49543d3878a247c1e588d106d60f4c47c490b8d4a3872482c62d11fb15544074197879a065c47a48d987c601d403c83531c2d23361b1811307011fbe03a8077039d05661e688f502b2065e0cb89588b930f9403a807713a9065e1e583c511b224ec1b18197120a0f4e08983d30701065e49d836300ea01dc1f291a71156487c4aa838082b30f3447a8159032e0f946fe822b0b92258c2e5895e8b930f141f28dfd085a10842e480790fde233483e83992235233615f913c8fdf01e489b45c980ea0b6c3f783d51c4617223f7c2db1c3e17264b387ef129d065e1e283cb05e2386400880230b9210b42108429119a242c47e8e1f032e25b247ec021002204cc0c683d511fa409a485c42d00420044099807900ee389485d48fd91c6044c4a148cd80f201dc48088cd11fa42ea477c35d26e9233603d8079121a0ffc48c82db0b8644fa2e4c021079600441e28133079a23d40ac88ef1202233470785c911fb0b6c48c47ef87a64dd22e4c8fd0b920f4c16b45c9919a02cc05780a500f6004403c890d0b92417409d815f12161fbc7a945c982ba058c83f8f350b9201cc84085970b4a179a707c07900ee246416d90552002057485648ef80420f2c00883c50266056403a80771c260b6c7078e291c563efc7e5815d11dd383e1e583c50042) (q (ReplayFast.packedGroup 6 0x40aa0a2c441095e0514825904d0bfa244a0a2c441095a12a429d814500b20a7c0184145895e051229dc441095a12bc02d85950a7617f43ab86012026032c40c85a900ba407402d8ff911be23cc24385770af6120c3a488a904960e6c1938325081514ee02d90491ff640ec30390151c6a14ec72b90048a77032c27c8fbb088706a43dd4441891e01641668f248737075c3c7424b8496092426f40098c960c9c97392e3092a00242218441264e0e6c1cb818f8e92137c45440f180b217c404380f1031e14ec79541bf80b202e405381bf0ab114ee25480b9014e156402c848f037f1bcc792418f8be224b400580f1010e12a405c80a700be017402c818f0a763e7c2ac8e39030216dc2ba83e111ee06fc3e789310cd623ac108898e837f017402f80591ee2016c79e80b70036003c00e838d02660f441f581bf07260ba47a68f7b2476386247bc05900be02e42f880a709523e7c2ac81810036003c47b813312e60b1c3e78689096e3d941f58563126a22c4914497380be01647d148f7817217c405384a90ab2016402f838d0f9e3e8a1f0c01b001e1de43b283e107ca04ca0c7c18f01e2021c0c0897312fa192c47b4973895202e405380591cd615644b98f669cd712a400580591cd616dc7d98fab1cdb24b40058e39126302e405b805d00b2006c007801d0dd21b9c3b2838d02660fac498874305a60a3442a86d09cd70164735805910720b1c7b5497d80ba01647bb82c71ec123de04380f1031e12a405c80a700b20c9c47b897d0ab239aa47bc51b0d5e0604005808701e214ec254805f00ba016c02c8f450cd6075c2b885b711ee3e6c2ba820f08724c5a4bec05912fa39ae1638f6692fb0164379886f858e3d8a3c4c74f11e5063e078800b010e063c29dc5fb10de1e240b588ad0e9e0604479417d82fa271a0c7c26101e212a405c80a700ba016429d855912fa063c37482d29ccf186c31e4e6380ba01642b88f6e831f12a429d8e390172029c2ac8e630dea017449680590036003c0c08765071a04cc0df81c71eee3ecc7a78f1d0a360c9c0c74e6380ba098402c82d292fb12a405c80a701e214ec2ac892d001620e437981810f9e0e3402e80590036003c09983eb0d1219fc49a874f1156487c4be8f6d00b2192c7c7497d92960b5c4be48a78e9e12e42c8c591116514ee02c80870833244c7d440f1810e12a429d88a70ae2060473180f1095a399c3de892d001602e405b80a700ba006c007801d0ab21bcc3e7838d026624c41f581bf07260ba488f805b210a44e485f81610831399e0c08571125a399c7348e390de6271c86f4e69a1e2091421691549ccf02e405385590f7b0b348aa40f1801606042db85750172029c02f80f11cce0604496805f0f7a43dc35289c68f7b0604496805f1c721bcc4e390e081e300d4496800b0036003c73480f10de61f3c1c6813301e724c40df839300be016c84380cb02c21ef486040f18196017c02d909f02c223cc331874f0f421a2433f88a92562239c47587b30c1e1ca407880f309bd39a605c80a700be399e2ac8e65859a457a731c4a9114e021c73184ad058e02e4053805f22261564379910a9cc714ec2548571114e021c73182c7114d398e05c80a72222156437991089cc30c94a124e438b9e246a48bc67f0ab1229e29d8087114e017402f866b095202e40538571122e12b48c485590dd2456248bc05d00be19ac05c80a7232a15643749162914f14ec0438917114d389671c89c6914f12a402f91951c7202e4053855900b6428c02e912d125a002c0c085b70aea271c87d80cb02c223ac47992290e5222a48d592270ed21b0445349178a76021c254892d001602e4053805d00b612b44768917224a46240c085b70ab238e42ba89c721ea032c0b088f711e6192c24288a70815271e1228e3b1091245e2b8853a91ef23ac09385cf122d23b62b890988a7714ec489904c8cdf487c1c2466b8cde1c44335453b810e12a405c80a700be14ec81f855900be40fc379902a915f172c4e3453b810e12a449684ad086700c40a24245816a029c2194145859a40ba018c0b9014e156441c80310de640a2018c6f30da613b427c87cf0a760514823851b006105162898031848a02d4053801b07d60f8c0ce8237201a3ee4819900300620c9c0a2453b80ba406a122d033205a192c193851b016e007421f84e30d2e0ba48114087848a017c02d80871c4a4282043c8af048a390c05c80b500be021c2f69040810f14ec12288f711da06140ad80b500be006c0738e2521f2021c0d281a7033a431a043c05f0066046404387a70cc6445416091608f7f06cc3df4e25915e38920d6ce61216206b47eb4e618366069c7e84e5b8c22259a721c18111d9276638587050af923b645784a9001616da457c8f70962091429c805f00b623b40ad88af13b215c484889e582c243ba4ecc92d001602d40538e3b047210c40e989d8915f23b40ad88f70962091429c892d016a029c02f805b115e390c71d82390862396c0af90a313ca424272dc24511ee23b402d88af1c8602d40ad80a7047210c471d84b10a7224b402f8e4b208627964f286390ec922be0b18161115d390e02f805b20c627ae0af901093cb24b400580b5014e38ec11c843113b31d9435289e513d62764308895192ce1d3a476c8f712a2166c258800b11e61d3c455887711d9) (ReplayFast.packedGroup 6 0x12a4136803101e2017c73c80b9014e156400085d300be016c0c0839b2146058447283e10b321eee46f85d511c10f860c088e500be016c2db83e10ade236c2c9820b0e86232c09783d08dd71ef4258803100be39948ca44eb82c20c0e3ee806684db00c43dd826d048e08fc27580b700be00748a3911706060ba2275c0b700be007416386ad05d2441a136c7bd006e12c401880f10952017c02d801b001e060437590a3232a079471c883d0be243ec065816100ce1e8c3d384eb0a1208540d281330b2a0dec1c783b911be445c46a813d04da117c24f46eb8eae1ef4258803101e212a405b805f00b6007416688b7122e1bac27786ad0d520ba43498645210e438489d915d03ca032c18f85150f1d245e02f915e916f1ef425880310952017c8af883d8c0e38e23dec1470062017c72b47b58c3618ea3cac56311e60ce6458874e806312bc2568147091e00c43038339095a051c22181610dc743d416690de8887016c84c805b08670b3484240318672056c25784ad0002051c07885d30952016c018843302c242541cd9098886739a405c80a70ab238e4712839b8172029c2ac8757073616da19cc147095a0ce40c0903d059a40a219cc0f10952051c25684af086615e42e988df067216540188443091f1ef48c4444391be000402f805d073644948ac86e90cd639248c7439b80be016c3ab856f0b260e6c3e78743071a0f42018c001207200c481e433981e212a40a384ad095e10cc2bc80b9014e123c2ac9039028e12b425780b9014e12a407884330af2123c2ac91890ba6237c73984430671123e2ca88de8887017c02d873f0ade164a219c05b212a3fd484c8757030223cc21988f108831d3c45887990dbd10ce0c0805b00ba41d42a786e32136192c48b88ea86731d5c2548693058e22da0a3c571028d0a7e02d805903b607947984147816e02d40538059053e11042198795028e123c82584f709f2153c3038fbd202e110c8039031084e0d7c44e9280828f03c473d844108661e542bc845d0eae051c25c856311621d3c2ca89b8828f03c473d844108660b340a38fb909f240ba0a3c5190f2a0794166857900ba031481784ed0c0e0b1c80d900d20320ce40b086631c82051a19cd00d205a40640b087b50672198a3cac05b1ffa0b347f944338882016414f8e7b09521174078805b086615e478f8ff900623ff2219c44100b20a7c0788e7b095211743ca84331079109e2178426907b1e5428c80b9014e017402d904b20423ff427684f90ab207948228fbd107a37dc82886e9206120f6062805d204202dc00e883d25c64c1c97393fd063e0bc417490248f2b016479581bf1e5d110673d84af088115063ca85409cf715c43dd4e79a086017c29d4e7785b6468a73ac6b50c9939ce02f805b0e3a1c442c94e718d6a0ff46fa444382c2032c2214e6f817202dc00f92a124fa0012736c6ad06bd39ae00d800f07ce0fac0994e638c96142a730c8fd0c651e3618f878c9c93192c4754dfb8d4e1d9247bc05906420192370c72d04974c44901414585e63de2078c0f100b2092c0a285fd1f5e01641668f8a87371bac1f04145828a092c1cd86e1095623da4f2ce491f3524b67cd80591c9123de47b80590ae23e6a47bc2cd11ed0c8605c805d00b2007c950803b80760c8247bc0590ae23e0a370c24b0db301647d58419859a3e221cdc24b00b2017c0788fa1017202d42ca85ee849703c402f805d00b6092c25884ad0b2a16a42d3839b232644a484f860121ee032c0b081d711e6237c3958749115246ac730876c8737017c02d85fd0c0e428487c816111e6237c3958749115247f42be855d11c1092e07885a9028a03c447b85fd0c0217fc4968419000216542d3857111be23cc395824b0eca0e34469922511ad092e479872b0196017c02e805b13ca45fc84a9123090e120c2bb91890e9222c4454879904960e6c193918b0db21b8447849e58e5612bc3a488ab115221dc8fe8dfb0c561aa4473492d80be15c4489d0ef095e43c247bc57111db46341669156883315c402f805b083212bc8c090910c02279220cc419230e4254300816121e110662fe8607212e058487940f1828a03c4005892d13a623dc48989cd0e521d244558877083212bc25684a900b615c40c088e511da398c84a81611cd1398e05c80a70036003c2ac87cf0d120e344e589450266183c735862e91db06042b880b9014e016c8c488ed0ab238e40b08e25938e43d220cc0f111ee244c4e68487135a051425480b9014e017402c84190ae23ddc7cd81810c9612ac7128fb2883303c400589d31226273439487491156487c47b892d028a12a405c80a700ba016473184ab08323dcc2ac87cf071a251416b8976883312ac25480590c9639b441c84189cdb02e405380591f5a15643798f8e9cc7002c4e989cd0e521d2445491ab1cc6192c3b449178172029c48b4913801612a40a281810b6e017c02d873f0ade244c2c94e259f5639b42ac48f792fa051447b80f10302002c4e9805f1c4a27443a788b10f321b7c2588e57a3060b348a84e2591ca24b4254805f00b6395c851918302c212c487d8e252329395e00589d3125a19fc4e687290e9222a48d586a507c2395c4c54e6b84ce0fac4944e578eda38d61fb897692fb017c02c89359f4624c61668f8491ef15c40a2c1450f77017c821853b859a)))) (q (q (ReplayFast.packedGroup 6 0x33403387a125621f8c84380e70ffe37cc8a582450f8218041c9916103ca05023f1c05f0616017489047c1816e02d421084068f7f00244be81ad0952017c02c83070eaa0c2c8af47558172029c0c2883d0c0e271c2ac430b861610b43aa47b9a30612c48ca4755816e029c3528e6c8a330b0431e430b859a0c2c216805f00b20c1c05b80b5014e00740c28245046218243b283eb05d20b0402f805b2146445c8a38feb02be0bcc467430b885a017c02c830709d602dc053830a89d702d40538185048a08c430481e7838a1d920d6c05f035a438402f82cd21f506b602f805b035a14640f384eb03ae421a275c05f22be25f40048163019600cc043830283cf079c043897d0a320024065803309d61d52043c5f1010d1d5602f805b059a428a0f3c519035a25f4004805b00be427c07381630196079a29dc0cb00cd146600d81a5016a00240ce81a700be432416690c089d7075c275430d8e5621742be41c1816a006c0e0819c835b02dc05a805f00b606b40eb81d9211a39640d681d700b6017c0ed90a10bfa016c02f8059060e12a405c80a70ab21f3c85141ad895202e405381ad0ab20c3402f8059060e1f3c376805f22c50c3625480b9014e06b42ac897d00120c3428c86f302c6032c019805f00ce1e8c98381bf1fc91466186897d0012058c065803300be3fac28bcbbb037d0c3605c80a7095206b42ac897d0012058c065803300be02dc02d800f003a13e4278853b00ce1e843d192670a2e0c3404b83e905d20a3434485192122039c08c45198066017c02e805b225a428c8c8914701ce146228bc0cb00be02dc00e8755069e1ba437982e90a2e1ee48cc882723211ee6193831f22911d5601987548a2f017c02e805b20ee449c88e9105225e0c8c28b87b88eab017c02e805b2242421c8a8910b01ce22e46fc41ad92fa00240b180cb006606b49be87ec835b17c44be800902c6032c05a805f003608540d28755033a06b23dbc6050ec91d5627c84f10a76017c02c8307028914ee05381a5001e025c0d38163019600cc05a805f00ba016c00d8305061a067486290b7217a430c85c90570876198c073839b0f45021e2fb80868a3310ec1cd41bf836606fa1cdc247093d06fe063808282fb04643bf87e0828f06cc3f140f1818e1efa018c4770c7600be38e8572801312a402f805901e2174c0a38031005e00240be83071e520e6c4b9417d895201640df8f9b095206fc29d85190172029c71c855900ba016c02c84391e5e3d140c0857902fa07947af8f770eaa1ba47c6475580be017402c866b1f660c9c32589cd11d61254971820f25cd06fe29d85d3073606fa2a0c5b7053f15942b94009828e00c449687b7005e03c42e984a900be017402d805903021d5c3e085b7053e15bc49a85930e7e26bc0048fa51ee23e7c28e8327019e17dc4e686b50a8100260a380310f6e24b40c08757095203c42e9805f00b600bc2db856f0b261cfc4d787c1126a15d414f805d00b214643aa8009095617dc7b78f9d0c962732004c05d00b23dcc7d6864b139a23ac4f0820f001126be05c80b70da124d602f805912633d5c7ad84ab1eb124b602f80591f4624967cd84ab1f551f060188059028e1edc0c080b5005e029c11c842d0f82245e7c184ab1f111f0602f80591f0900be018814700be016401789350433016449680590432181c7af87bd859a3d5210cc4ab0db100be018805f00b200bc7d1805900be24c20a2c605043100be07881450ba607fc3af860b09f61ef40188059005e3c723dec0f10ba607fc01881450ebe182c02c82cd09f600bc78c478f80b222dc3e080c71e311bae28c81ff0ba602e405b8059275e1254322864b0f7a1b3c7d9414581e214ec0a38031028a1d9430287550af21baa3aac05b00b23cec2558f408dd716540a3803101e214ec37581450eca18143db87770ef61d5428c81db13721e3c28347b780b2392c795478f930a02dc05380590302237c103820d1212002429a81bd08160d7c3db8f4a8a77174c05c80b500be016c02c801f00361c6438782af254246bc2c985790f5226aa01ecd8f0da900be2d38147006201644f280f1028e00c437580590a7600f425580c7028a14640ed80b700b200743c78fab01363da430287650d5a0ba47be831f05e600ba3c7c4ab018e076c0a2851903fe174c25480b700b2007416688f71f123d8c302823f0eca1ef4356864505d21e3c45bc31f1ef11ef63ad875f0c161f3c65a414580b601640a286ef9c9e3d120a2c059028a14ee16382c11f1905162bc86ef028a0b343de838d038e14ea3dec0591e491bbe3b180591e5e3da43218181071a39ac2ca86ef127e099c4d74145859a02dc02c801d1e4a3d8c78c81811cd61bbc17481448ddf165449246eb8062017402c83e19eee09b602c805d01e70b347b6403180be017401880f3225a0b3489040f38f7a00dc01880f104da1bac1f086070dde076c079453b8036003c2d4813281e7032c30285f10002017c02d801b001e03cc82190a30eca06041c68133034a13aa079c60500be14ec3ab80010036003c0c08765071a04cc16680f28ddf017c87d82cd21c10f86375826d006200040a380f10ba612a405c80a700be15641f086ef208605f487d46ef80be1bbc808839b83020e6a377c0b9014e156437780b5030a08e4119839b0fbb46f42b943e18dd6) (q (ReplayFast.packedGroup 6 0x3cc043801f0eaa016420c414181ce209c47240c380b2057c3de4087803e12a400480c3010e057c07980f0822f4a8428140f380b239bc16c40f180b23eac3aa8f5e810f01040d680870b4e1664064c7e30015021e02088f30186007c00480e7035a12a402f805b0ada021c47285b70f1222ac459881f0bba17ec2e981e50f7e173c2e585930f9a1d0c94988d5032a4d6c46b40c3803e1174020800901ce12a40ae81d7018617c406485b70f1215d445881430ac647743d384b9006614ea064c0c30be217d400540c38012057402088e50b4e00240ae804111ca23cc043c041035a12a402f805d0b2a0a4448f85790af619ac3578083917a1da200fc009003e057404380cf03ae06b425780590186020c78e84f31f4e3e34064803f05823da2064c1ad087e0164257805d1eee00240ae81d7019e021c0738f8d05823da46fc87e90281030e01c81468107002400f815d00821d5c479808711ca033c0eb81ad095e039c148847f0af61d2445a86db058e020c01f826d1bf203c43f48325082a085a041c059059a3d8a00fc1ad095e010402c801f0106045c1228e3b018610b473780590eca13f478c4083803e06b4257804100b203cc737860901063c743e084fd045613aa041c059010613f41668f18810739bc02c8765059a10a42758f18803f06b425780410012039c02c8039003e020c08b8601019201f428684af0a6602dc02e8059003a140c35682e903823ddc7d38f7d1c8e10fc18f839b03ca4a0a0e0c05d00b20b347b68f8b1f0e3de445b81e5087e1202041c0c90a1a12bc25480b5014e01640798e6f048a08cc71d80c3085a06943b286a50382020c3d792e303ee1d5c34985b70c8a15d424a843f1f0d07de257850a838312bc02c86391f1903ce02c84af022d030e21882448083030c02e8059008203cc7bb40418b5201020a0c1b5042901062cd8040818f1e5c3a740418186061402c8117001206b40618041018e021c4d685790af606b400480c30082031c043800b13a61d2445a86db02b6039c078800b13a60c9491640f1819e075c28681f7257e085c1cc8414818f1b640ad8185018e016427c81c11e31031e073805d00b200e406380f11ea1031e02c80c7022f045c7aa40c78072039c0eb80c7028206fa0e0c05909f20702190c2cd0a3105063d79307258a0c840a180a108fe05020e0c2cd1e390106020801f803e02e49504041835a030c0e0815b001201641cb83e1087e3e0c02080e700ba01647c08f6d1f1a1ffc3e6849f047e21ba1f0c0591f0d0e5e06181c100b23e1c05b80b507c210741cb43e1835a138c06184830382002425485a107c238e428243e189c606140ad80590bfa18142d983e103ae07947ae43e18eca12a405b8059003a201c2a782e91eaa017402c83e1087e144c02c81410f1e3c6c2bc86ea8b43051425480b9014e01642ac87cf1f19142e02c8f8c89c702dc05a934900090c863e683212505120e0d680c300b2070448b448187364a0a1cbc3c1080d07de3f687e9258a07dc190c4830285070606181ad00120704166892c8383016416681c10dd23ecc02c80e700ba0b047bb8f9b1ed2192c21c8041047e064c28541c189520b340c280b9014e156419085fd0c0a168435681c0864302dc05383cb06bd070619080b7016a029c02c801b084e1d941af83eb0612067447d8909034715e47d7411780b20b347af40c3830a06b425686f10186045c27c86e2822f030c0c2805d022e436c16690d0822f030c0d680090066039c08b818502b60b347ec80c509020b048674117818606140d68009022e03147ea4117830a056c01980e71faa439c24082c72195030e06586f1035a12b400480330002056c25480b9016e029c00e80c3034638e42ac86d30f6213e427881170de61ba437a9185231e1d94289843f0c960c9c27183090d2e0ba48a24117895202e405384f109f215640eb800901ce06b48ac915310721f3c289843f22b6070419390bf257e4a0c0fb81a707320e5c24f823f022d1ec6065803324da12a405c80a70ab2039c05a87bf0f6615d423f8483028217b47f686f31fcd068e0eb80cb0066056c07385f10bfa1eac0a381a30f7e3fb41668fe68a13075c0738509258a1fb410a81b31fd20b347f147ab819613e493685098f7e23b2061c6f1035a12b4004815b095216a406141a3819649b2061c1d7019600cc02e8837107a13b40d18fdd226206cc0df8513087e1eac3d8870d0a12030c27041a38172029c2ac80cb0066039c02e86f303463f6a41ec0b9014e156402e91250de6447a41bc05d09f24494166911e8de306b40048033030a056c2d48663019620dc03384af00ba039c05c80b50f424ac43df87b30de244ca41bc0cb006620dc033883d095e00cc07387a125621ecc23f82cd1bf2443241ec0cb095e00cc073911900ce08fc3d087a325621ecc23f849e906f12bc16382c122d1068e0d981a28cc712bc41b90fc890308fc240866308fe22fa41bc2cd21c5120611f80c50cc61e8495892911bf2050c240809f0531209e2fd87bf0b9e20da148c5950b52237a0a0c03901ce075c0df80c70f5e1eac96284a103ee0a440a047e38af2237a3dfc1e50af2050a185c8570e9d06b6004897d035a0c2c02f805b0f7e057c84347c1816a029c00782310466025c27e81788f7f25f400481ad0616017c019805b0f7e) (ReplayFast.packedGroup 6 0xd743c383831d0618c2746c45d0ae53a2e08592029d13187c139863c8ce71a8c30d86730c753a1e39f87229c9f393c6e14e858546188c12f4e8388ba042c2b94e81920a0e1273fcac50b9e301273ec52b0df539ee1fe91a7114e22a42fa91ab242539e610589269ceb01442b948f58ef223d228cc6a70a3139ce3cb874a8fa70ff43e94dc59b8a2552737c9e524b239aa736c5cb166d39ae35c872f0ed1063e1b1818e9cd3034c04b4e658bb21da272cc4871cb21d32731c53f11513966458858b0c99395e1b1873709bd394630b86b90d95393e47e83849c974ea43804e498d121c02720ce230ffd38ee05d82309c73099c49ac935234d050e1ac81429c4b153c3054e1383fe106a6fdc54f0ded37de1058207145537ce2a6867d0ded36161338b729b07099c65ac36306fd1bfe22b86fe9777099c1c249e58c2e1ae434d49c783fe1b8a4e0c2a90ce126be1a783128f7b0ff43de49838c3619cc31e497d8a3e14ac37e49738a561b42227c44f1191259e13e8312927b00044ce493586c64dfa496c51f0ab1249616b838106c63182490c20b040e2a4248fc73f0ce118e61f18638922f063458d46f18de21d3247dc121005923b6950851f0a0d13462688b0a91cf082c50248df8bb23632467c207114d22f623c884491730fc466e48b78002269a456c0011305229e1fe8cdc913f00044d1486f88da15cc2d6813290bb0634158483d804e00a417780bf254120ee0f9840c9073061c41f48378ee61d92413d3a10e99150e2a188948fff1ccc1fe876a8fdb042c0c381ce8fd7116495046f58a9e1ddc37a47e98c2e1ca40c7425984b21f5a3f1c3f7243248043eb47c78e5220ec49547c1a40e1daa33bc46f0ced1efe07085588f7b203490147b98a561b323dac8ad0e9d1ece70992a08f631a2c28447ab8cea1ed23d3c8890f2b225c36a47918e5e1ad43b4478f86ba0e123c4c6b30d72360a3aac6b30d72313237ac34f0df90c2e185841a8de319bc45546eb8dd6376a377c8a308351bae2eb8dca8dc71ddc30546d9817608e2365c4870c991b2635980828cc70fdc682463986960c6a0d6c1ad1b09185633c863c8bd71acc20545a18b1e23143b5459f8a9a1a1c2c4c46f09b115ee35a8df48a7707a4060451986a6050a28bc81f2345142e000893c8a1309f432144eb8e4e46da271d28b063513461048a62892b000448344918d0619aa247c6890c85120e10889f0890302ac05482ef004e0672230c34d0635110e3598e2688670ffc9ad8419a71e1daa203c6b51c4d1016385838087c30cdc3664315819a0c521cbc733113d0c0e3978e7485ef10ec23040fd8a5e03f20d9c533036506fe35287c6807300e40df42e987fa484a062c0c527f90a460d08029250202f495081f3000909b61f3892084ab0b2c16886fa84671a4426c42198a5a162440b421784ce0bda10ac7310ed107de069849083b71c7c3364069a4d601a2001c0030f2107660fd85ea83831d0c3a083d6836712bc3dc41ad8d6a1acc6c041a3847e0c9414b41478c4600b2041c72701050516224821282871de437e414184aa1012083c107235d03ce29485ea81e304049a340c387d602663bb8dfa810f1b2405f86ca80cf1ad43b588c30f161e941ce87090c9d01060278096803f0124268807280131ca430789670e95000600081ad00b6016400484ad0ddd00260208001035a0024043805b095e007c02d8059055e12a43aa844301e212a402d84f90066032c0b180670a2e3f1a033c4f9059a0b1c41c809902c6032c019805d00b6019c3d087a325224c1c0df8fc11cc63f2204cc05b20d5010600081ad0012010404384ad013200cc2fe86050c0e17c402d8059055e1d940a284f720c2425c7e280cb02c6076c0a340998bfa181c05b80b500ba016c061809f013203cc0b181d903b6429c847907b058e1074203906f07261faa079c05b01e1030e303805b018603c683482cd20bd030e256805b018603c4219909881e3016c27c8fc7059a3f0a061c163019600cc2f881b30605021e02d80590002021a020c05b00b2000402080879c9e3942020c001035a016c257801fa14a0b348444001835a021c25684af003e123c043800109521d540208009010e057c0d6801f021612a4078829f018503c6004808702be06b42568033003e039c2f885fd0dc6032c3d58508819312ac7d44087801206b4020801f010e057410c80f1095203242db40f181e612a402c8757124a14cc0784087803e01040d680090952021c06180c982160a7a061c0c90b6d021e00f8041035a016404388f30eae167c49288df0bfa068a043c041003e06b4004810b0952017c02e859511be247c2bc857b0ae61d24389871d115219c48d586af0ed1007e020800908ba007c04387570186057447988a7010e1d5c0208009018605740eb80e7095200cc0658143028216da0a1c0c30196002401980870eae01040ae88f308ba039c0d684a90b2a0a4448f847f0af61d24455887700ce19e43d088e7083e185431541418aea2702061c0870eae0104004801f0286030c22e81410f2a12e20a0c009035a021c0a180c30066198c1668141052217f42bc90e4828300240d68041003e021c0a180c30eae05020a1c0f3010e1d5c00f84a9008206b40048755028600cc0af81c1028305048f287888383057c30082910af20b348b341438952))) (q (ReplayFast.packedGroup 6 0x77a1a8c6ef05ad0d061a88341018124ee8d7808d127541560238072a09b18ec7448464a0930f9c8d8504787ce1d92822c0e1269d40fe1f591b08c670984319503d86ca40ee089922287a7186c1e950398bae484a816c0bb017a1b32808c6a30d1240441f482810c7a1c7c420497388ee25ca725c3f71c4525ce35187770a9e392c37b867312e613fa808d0250d461a24744902d08ee40a4321863b04c21c7438f87110ae6048481b802d00b602d405b840d2066404281bc07500f614123f8c8850fe213fa819c2b3076940c62e58d789f7f01dc03a80a5015e3efa817c36507ee20321a3c3470d8e1bea816c6890d461de48f99234a0571d041548ecaa053187495b502787ee2fba812c6a308f63bca811c2a104bd3e763938f9ca0430f9411581d0a03b0fdc51b501b83f6103280cc7410cd9404628588b7000224d44ad4fd788f63f5a76dc7ef024e3b6a806c61f04ea18f2805c6c705dd1b6605586d89fa707a48d74e9d9d3a3f4c6dd50078a621b42801c56b08b50d0e18c831b06860bba08fc3e903a2073408f90028f830fdc3e0937485eb0b6c17a44b38a6612ca802c46b0ace15ca801c07700593fde03d8ff69cfb1d8437c45478a8e39f2800c3f707b53ffe3358fad06653ff619582ea83e307c40a9415183e204040a84ff991ee07340e880771fd603ec9a58053000a3fde225802c9feb0d4c18d4ff3866a0bba7f6cfdf16d53fae0158027235e49e405e8fe9a5420012406c80d06fd3d960548f648b8f207c93785c707b53e763988f9c9fcf0cf4368419b8336072c0f5810890c31ccc4304fe587ee105a7c4cf8922aa12b48af43f98fe20fe437d4fc385b63f0a7eac7411fb61c8a7e3cfc71fa93f8e1fb8c589fc333f42ec8ce6820b04143914fdf97fa0b6c6294e47a32e391c8ce4fdd86e20dcc0164fd787d211ac7eb4fdb86ea0ddc0164fd9a24215e4839481b903600127ebc12f1fa13f5666583ff18f53f4e2ec8d949fa3253c1c8837100593f3e68786b91a153f362ae85db24393f2e04a85029f930fdc1ec4a7994f22a142ed8a7a8ffb08fc3fe4fc787fa0fdc6344867829e219a7e2c78b11853dbe3938f6e9f874dd41fb82589f830d941b18c5e9f7f08e40e4497192ee17644b84fbd9c4248627ddc3f70af5022e04581cc9f731acc8f44e8184ce3a02408c8110a053ede1fe840a9f6b21dc4aa4fad8e7e19a2730ce6106fd3ea663b8a67027634aa7d2c2a91c793e7e00089229f1f0b547c74f9d8e5e36b27c7c4db0d413e365eb8267189d3e2e22483d69f0f184434d4e3d8e6238f27bdc5db1ef53e061fe84149ef715748fa46cb8d621b2a7b9cbdb04ce31523cac8770f293d363988f4d0ed13dc63598e229edf1cc43998c94902314a44084f6d9c521daa7b5c3fd089e1ffa7b2c0ad0bdd271e2e989c68a8b15442a280c09ec31cfc39181478c42051a044c6a508da02227aac5671e8d38f68fe91ab0aba176c2bf876d026a38f27a9c73102760ba47a6c8c70afd23d6352854d11e91ed615a87b5118521e62b9845d0f0f21e46e146318dbe17e420d435d8f0e0d741c2837f02161c2431885729e9746947a3c4670ae53d06138827f0059125e3a082a90c42125c3364f378d4a141a19cc5550671246648c874e831f1cb40c74919a36a386a44ac919112939061fe86b31c813cd61fe8c969e5b02440e84f1584ce3c52795c18703953ca679292590edd2296452869c8c631174318431d8a720c72793c2e9240e32d2741c2671d0529e62eb85d914f116862d08f258c221a72791c5cb18693c86133887c863b0c7436f4f1f8dbe3c7641884149e37172c60148a3a422228c1c047d5a43e1f5278bc52b0dfe4a8278ac3631c7d3c4e38082c309b120c63cc88309e2308445094f0d820a0552785c4db24093c263598ecc9e0f136c22e84fe9e0b17643c845d58aba17548fb4f038d661ffa780c72f1abd3bfe0c292089dfb1ad436b486d8d4621b2170c241094220041704efb8c3618fa4c1c6a313053be635186429def084420d4ef58d661b52779c6891de30a0c3214eef8e661daa776c6170d721a72033c73300cd3ba61b1872d0739380603a807b014a02cc70048dd80022372772c5cb151d3b8e30b86b10d393aa67548572854f19b433382a70d993b862ec85d718413b7e16084349dbb07b40e54edb814a02bc11c8dfc9db3072c0e780d3047123b647685049daf1cac3968c8c9dab116c01649938d66264a769c22708693b463a082a90c3619e43344ec38ab61c2c7614ecf86c64da2711ce230ed508562ed82149d9b36d490c4ecb8cda19a4297836c9d931aa433b403d807a4862763c10b24453b162ed87689d87486c2b947ab8d5211dc3d54ec1a69a136275fc00917a53af624383029d771cbc35a85d923d13ae61338eb78e4e3ada1eec3dd07093ade90c91b711561c2472a4eb582a2164a759d187232612b47d44e6d9d66173c7364eb39b6e17345a04eb196f2233450d4eaf8b9e2ba246fc5d711bd3ab61fe82b49d57173c5d047bd8226081c3de4ea9824e16da753c7410c461c8a752cdc10b963752751c04b1d3f035404b4e9d8bb6175c6cf4e9b9d3636ec2e68b449d37172c2e78b3a9d33024423c85069d2f30c42e58c3a9d2b3a5456685cd185d3a562e585cf15953a4e65185cb19313a4658385cb16113a3e2ed8d969d07) (q (ReplayFast.packedGroup 6 0x914085801d016e017c02e805b0016254c39885b512d625fc16b880923560ad43b483ef0d5e0ed438f867113c239ac4f345b592a60d8c09d897709131cc470382b4848b09144c280b7001616d44d64245816e23cc3dd800a8327173c05b41399c523f9200ec139003a236c39e8751017215d405a85ed0016238405b805f032643e4108898511e5064e00e82448273007446d873d0ea202e42ba80b50bda002c47080b7014e017445b81390b5a23cc11c821121b104e646d873d001622dc2d6801d11b61cf43a880b90aea02d42f6800b11c2254c05b80a700b60164479823904223d74833815f13a204ec09c83d1202a23043a083ab0ae2487c4f090eb21e60e14244803703251d4646d873d001624a239ec8db016e1d44494873d10cb00044324929925226e23a8c8db016e15d43a88944930b16b445b48e1816e2654005873d0bb2261246dc0b70b96236c05b8001138623842d6899a91c3175c47049c391b6270c3a3801d02b60f424e1c743139526fe1b589d491b7236c1e0800111b626fc2d6895a937f26fc392874d115246ac174464f81ce15842bf4295852a193a4dfc8db003a26462d688ac91b700743a383d10e82236c00e8725016e020c413898f0d722642413c211104d236e00e88db245a0fdc46b493f8e8e0f4200ec01d016e24fc02f805d01061abc4df866b0b960004341899a937f020c2e589bf0d72270a4b8c81f0b3d250602f80591f42192c7d8459f86ca0f6a00ec941016e24fc2cf87250e26000400e897106ca488c0858e3588da15ca47fc5cf11fd37e62f986d49b1f16b42854941816e172c4a049d38d5e020a4c5c64b010524fe2cf80b71316254c49f85d900152746392876d0ed20e64325896b0e8227824e6c4ad2311272e05b85d90bae26aa4d6c0010039262e2cf80b70002262c4cec00b10cb16ac00ec5d91331003e02c835900ba0b4c007801d10ca41cc351828c9317167c1dd896b079623cc1b189b912d604ec05b8001134e1c9402f805d128a1d14341866b0d5e1da4461878b073e25de1ff897e92c311c443649458bb226e249ec5d912b9167e2cf873d1253165c45b459f8e7e00042cf85971341167e3a1859f00021c942cb895b06c624a4763829e9253165c472c45d000211dc004899e8b3f165c28542438ef21f9205bc001133a02dc2cb89ac816f090c05b89450772258409d83c711c9132636b83959b1e1d2a05bc0b7139a0e544b08741048624f44e9872b00be0174000899d0d0619ac82e83c10d5e0fbc47283bb13161d347ec88b524461b6c202c15d082d0e5605b89cd0486017c02e836300022674341866b0d5e10141cc8394880b017405b89cd00be00044ce86830cd61abc49e840b13a50e56202898b0ffe3f148f140b7848602dc1ca8960816f02dc49e89d3078223941dd83b9128a00044ce80a7016a08e4264824300ba016442a83dd04c20b4c1a789290b3e099c4e540b7927a274c1e088e50776262c264864504861cac05c80b700b2274436788270d6a05847d9485582be05747af44c98992258449e89d30e5600044ce868d13960ee442a8944917f0d9426f4855927a274c3a588ab10ee183c315845d115225dc2c4d21f06ca3b0c26f44c984860e5609d839511c9101612183cb0776239409d8960872b00042d6899c848700044ce85ad127a274c121840510aa273471a864b09920e5420544c990aa273471a84890486192c3248405052624f447289d30e561d24459879b11621e64455921f10ee00044ce805b24de156c2b08ff10b1222fc06586dd02ca274408586910ae6132485248bf8002267402d8df9117e00cc01b83830c5e25144e5868d050241c22c4c001133a017c02c8533139e37e445f80370c5e272c34685889bf300d46fc92cc9fe3016c02c81671e8a042c2668572939f0334067816890ab101449e89d30002267402f805d0d0619ac357906a8cfb143418a4405927a274c395874911621e644558889243e00044ce805f00ba258420289cd0d0619f433587412032274435788550c1a0ee44e589cf128a3f648db8dc51f0e1b549378381007e16fc17b4fd9927a274c02e805b06c20ed41f7840a9c6b017c02d90a3059a421a202c96111ca24f44e9872b0e9222a48fe88ab243e02d4053805f00b601641dc83bb128a08e471a8f3d20c616040b184049c6b258449e89d304860eec4c5864b1c6a102a487c6830cd9090e121893d13a61cac1e083c712c2380c4a2424380b601742ba80b9016a090c2f3907a8487016c02f805d0aea24f44e988e50b6e12a402c8f330e56090c0b1905b048a10b47ec424380ba016c472805f20ee016479980b5014e3fc42b89075087200dc1218945078a04bc4c58239121e081c82d424391ca016c02c805d1e6624f44e980b5014e380c4b083bb131608e482d86f1244608341218369117f22fc0354e0386c6380c1d0493d8b5624f283fc36b07e20e7283ecf2504c20b5418950738d4e1de41a986f8a0df1c8c2b783908b3f017c02c859e8cfb017c02e8001133a19f433586af08160fbc82e896120d7389c4bb505d80be017402d874120321c7c1da46778d4619da0d1c25b05dd064e11f819303450d1e33f8346900f025440344978d06125a47ac69111e93bce3518ef2a0af1dec92e47b18d561ec242dc6a910b54036355900c8ddf478400241df83aa) (ReplayFast.packedGroup 6 0x22ac09f813d0bb6487c40f83c7185e002c2cf9375032a00fc0be504187fe29e49164063928a4d6c17180630329407e22e84db100d40761ff836b0276381280ac2db128918ce22e8632a0171d0439f8c8d0e26402c22e901ca0171d048058ca30e4a405280ec573021604bc5f1800b18bd40566e28ca4a0171d04392871310d6042c0978be31f82488a142c28502620e42721ce43016d3d2e7a5802c9ff713fc2828fcb81ae025a7bac6ad1f951776355827d0bb921261f2884894973dd41fe83ff14953fc61f284348dd30cc4374835e82e305c42ac4665895e033232fc0e31fe1144632f86650e450ca6288832925cd3fc6198934e9fc7005c0394fd98dd21562036c52f00d9041608181049177113445d4fb183f2054a066c0cd00d5115e294845690b321642cf4e638d4e0d3c4d54651a452398c32846638cc6352a2c6c58d18e60ffc663458d87fa0fdc63045858b1a16143914f9b98e20ffc66246518c1e1942229c4530ae53de60f981089eeb407451c4f6d97c62dd41338ca2926724cc20b4f6387ee0ff462f4f1981ba4152780c3fd1fc53a461038f6a9d0f1cc47804e3184220d42705c4af09563e6a59fc5651d0d26ee1338fc280230044011828d1c5a2cfa1e9c6a907a524463548e30921b469c90091a2823f01d403c8e0a8033006403a80250022008c4dd8e91023e24342e589109d23250c2e5890b128d244648589109377173c2e6890b1375395603a8077104d38c623b90369c5b00440118e2c967f0fac59f49bd87d204bc3f74915937a173448a48d391a60ba2716c34f051937ce3528df29c2f01d403c875f0ec20c62703c34f0df1363e38a871f0ccd2cfe03a80791c2d10fe351843e93f711dc321463d8d5218f2179cf791e320bcc7b149e7857a19b20edc71503b5278603d80750a012756015802906f12746154834f0d4e19fc16983c101a20c6c18887610e021be406e900b002a01ca017c477005e216a4e7c72b1b89272e4e58ce90b9e2bd24e5c5cd0b962bda441c5070a06117426d888293873a442e785cd1a6126e61118127113909d630f827510b526b613e885a93570f9c13c8312933b0fdc7b68fe482230da4088838093370fdc007c00f1fc9265643b8e550e1218ba124c23f04920dfa253c70906fd06fe348834f037d0036253800c80731e8c98380389323143c18a498f8e820ed24c5c36505b60f7a29fc53f1011145e28b882c930b0fc420a49778c2225dc3a5445788ae4a824bfc45d1d8525de45588a91b8a11742c449718cf225ae30d89698d5248d24b2c27d0d5618f20eac1dd03aa0784833495386ce0e024a6c7630399252e7f4844b000925161ff836b07b125063548642927b153c27f493980f20cdc8224929866e0bba479c521076523c68d183f126ed2386385858091a738a44934395872a1b7a434c33d0d9921960138132904f0f940e647e7a09612bc82147bb852208f225dc4bb02891e9e07c87e687b70dac1ed475196d20b5c5c4473d83f2055a360cb3f14060844586464b9456176451346479632175c58b46158c3619d431e41f19db207ac0e54101820207c22fdc15702aa02a400980728bdb149c228806c8bc7178c108820b13f5178e52e82091609177630d861483231a9c0c8416f82de16d607c81548aef042c0cb405580aa0a3228dc7290d721da2265c5e3032a4a4c43444918d661e5470d448d8b16231221fc3590ef2260c34487010df2190c29286d10a6e0cec16983cb0092132c03944038af64bf4449426584ca4dd2122c6110aaa163c83e862c841f0f8c1a98779086906ee3d3869a833b01547fb41758e66381c909401b837607a40ce801b104901a663f85cb19010076289843f0919003e4b8882c80171cac9124003803a02dc02f805d00b6002c12291a9115246ac00785d9056a020c1f786af000624e41da871f0ce2252c735894c8007003c05b800b048a363c46985d9235222a48fe80030e1647da007c245001602e405a85ed016e100c107800f02b606040c283c1127a01a2007c00b048a0074201820f016e46a445491ab0e8e02e405a85ed0b6e17643c88175010625a41e886af001d083e05b874709220eec1e085b70e56176404186af041e263c41388ea8923000449e895b12ca020c357820e82eb46a445491fd235622ac90f872b00be017402d85d9056a020c1f786af06521b041da83610922192c7168941214215f426981e30ac2464c06692bf02be0e02034c9d30002017402d80590bb2020c0ba907b21b23dd4034901e82eb017c02d864b128243e4850904100d3032c0ba803300d1100e0058245016e46a445491ab06c63ab420180028923017c02e805b225641ec323857709bd100e1e589908007002c05b82450bb2020c3578393235222a48d580010e8e02e405a85ed00be016c02c85b707a2000c10788eb0f2223c4007c691001d083e02f805d0921000e8d488a923560ad420185d9010622cc2ee879b10261cac09d83a11e8642844c5851b0006273c10785fa848b02dc2e589aa801709144dc800b10ca02da122c0b700022674122873d0b6a02da39ec73d048a02e405a85ed016e1d444a2896b07761eea46dc05b1c62236c80a81611ff5236e0af816320cd1eee0ad80b7016a029c02d8239132a38c4108901502be419a3a8c0b700160f0c49e473d816e1cf443289448e7b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfdc893912b919244a636d9394a24f1cc44468b54a24b487c41693948a7f1fd4338448f88ee0fac58083e715ae410459787630bba09f4284848f16a2216c0178b2116ae1cd4306810b16aa0b5c29f86ca801f061c007512387ee2c02890c3eb1d3542de85b8416a23f173461b511d8b9a30c288dc5cf14554106820859507d6166474d511783ea4a02888c3f1103a43ca886c3f124214106888910d032e410258bc5cb162d44562e68db2a2272c642e68d66a22316541f583e71d2944362ca83e707d63a541f183eb0b2a270c2cd9041221a39941f59111221a172c4fe51118b9e44362ca83eb221a2a142e689fea21b16541f5810b022615942b9910d08ee2cf2886c3eb0b2a042c08985650ae611743a788ab10ee25545a0510b95e2044c52650b98b9e2fca820c3eb0b2a272a806c52b2081392613e834f1df21be48068e4909f242e2883ca8f0b9a281a126d10704994426137827b0059441e1fb83ff15b544162e78adaa1e3044c87850ff8212051a328c7290ca1402e8058aa8a1e70fc41ed4fe584163f9280bd01710aa41a2878c20706a143be108820715ed0aee15d93a306211206240831091cf239c6a08b41040e2a52247c27d091d43ae34490ea834f069c7f250eb84fa3be2873c3f7245943961fb859ea1c71c7c38a871b0e42096c9d189290cd115f62ae85db0af943861ff82b4a1bf0ffc9094ed3823a04a40164e65842230a2703c68f1c0d39263518e489c231cc4732460387ca3b4a0f7c1ef0c05144e2898e109fb3038c7ec45098d5a1422142c3e705091ba607186e8927b1a9449e419186a606421f0c52b07c13fd63538ff489ab135478c48698e1e1c5c043866d0a5e4784434800486871a9c1a150d98e5639627fcc75d1ff13dee3988f7a9feb0f8c7fa4ea786ea3a9a117c77b045d114e2248452828b0ccc0a28502a1a3014490b50878e221c7c38b9086a19f04b4090814691cf239c1048211161d239e4738a66a19714cc36f50c98d4e46fa726c3f1181523ee35484772052393438e861f0ae622f447d47b188ee1ec2833c13b20cd431e2b285929c5304ec7144f2b849e24a2733c73b1cce0acc4274f23833e0be2714c3ff06d6122261fc2ab04bd217642e8f23187d314e1b0926e98170dac48e4bf98e620fdc9ca8e290ed9217642e85a718a51196346846497d3042c795485d90ba174c9168bf907ee0ffc60583bb17d1431619980f4a187186c42d485d90ba1dcc629877b1816486445a86db272a2fe2628c4ab21811426237868d0a112b4e1038fe490bb2b4c2d3885d18a211046294e2585663b2a61ac6b50e5e2252569c5330c16169c0ff8c53243222d436d8ad30456106c6054ad395a6173461a49d387e20f6c0d38cdc90bb274c60d81ff0b4e314c5fc885d181630a61fb822890bb389442e8595185138964e98a318456306a42ec9d3183628c442e908108520fb2518cad305622fe40c68c3490bb16a451886a515a62fe442b8c0b02f2217461a4857840e46a442b8fe49897159c81d8f4698371ddc71249d38a9e169c62986a50ba61ddc60d89d30ded306e2ca8c290b4a169c6299219115247f460d85d3186a157490e867f18954306307864c92cf1aac1f1834b12cd42fe394800908ba48a44558589115118b61338e3e870718b447e8382a17b42f46f586b91bd942f635986b51bd13f662928fd8a177188c17750b992520c423cac6b30f2a255244ac8950da93aae06f823887070d941c14ab19562169c75550b7a4160e7285ac3ff171542c61b5926ea15f2dcc1e18bb4894f099c43b921f094e18b22fac3f7243248b445a85f50db63f92856c3f705690d261a487791fe1426e12b8378a0370cf40fd909b20360f94855d34b03a13b5609685711da9406e19e901aa14f102c45b509b904e103284bd03b0c4a47ec00a81329c0f1dc47034e6186ca398284ac46f128142463949312a11f14a482047f58fea0db271dc0ab1c7538563598f248ccb33441088cbe87e7199428683f2846f029405782368d3b0b6c77142878d3a38541ec413f90860a1c09f508987ce0a1c7e847d5822605943ea9202a10f1fd41eb508580560bb278cc17f1e3142063528862a09b0fc41038cdc9de315942b3902a88cb4134744884308ca3bc283eccb5240e1ffa83dc7790d4e0d4c380507587ce3f42838c4790ae541ae1f581caa0cf1d3c0b2879b1165412e1a786a7208b153c3804f1d9e3a1b5a820c44b254138363b18e0ca07700a400b8132a0172d5c0898c549dff11b42db4e039c6a16da4e7c1f5235d26fe2368506908311cc02b47f39742172c5cf47cb8ae611746e2472586c640ea25ec6b10da905f69ae840c827f1aac3204035a0161cfc39d87250e2a00d466f836b07fe04fc0be810b025e4894611417d8e4a1c4c2b984bd099a486420588a90d5e204c918866a827f0ffc09f92191156487c40f937518460fa42db89bf1dfd04fe0d28261027a308c1ff836b0b6e48b4702922502b6079401f80e70f9504f61f48840806b402c39f873b0e4a1c4c322813d02fa294409d91a9115622cc90f879b006a04fc67c40358ae63aa4085812f095205940b38bf301960d8c70183831c0a0c9411f80350fe504fe09e845d027d05f609e873f0e761c4c2d68ea908ba33e409fc9cf08ee33d209ed00b034a1cfc1b583ff203a410490c8e05245a) (q (ReplayFast.packedGroup 6 0x4003877b06c61c9409d891d120e00cc1f78ff080bf0f140034003800e000445b83bb078a256c001850b0e5a15941b18ec70002001c1dd895b0e5a0f2c46e83c50a161c94483857300be11dc89e899f1c723e7a02fc00700020eec4ad83c51d9e142a02ec91b0721016e097896e80b312b487b4033800e07fc11587d5120d001e2d188ad0fd20ca400388eb0e521d34455881f0326125405a803307d20ee446a85a5025e235c76c40378d621b5a019c9cd0929001e24a85a5115a02dc10880b50652029c11c8007032600dc02d803300be01644f58f58806702dc4568211006e0ca4001819300b600cc00380b5014e08e405c85790bce236a019c033000e168c45683b90732257201bc597092900ce00381930652000445680b5014e017c02e8059041a02dc11c821121aa3d440af90090066435c2b890d3006e10e41f9857500b704bc0014033816a0ca4053823900ba125426990da800f22b403585a3013a1ca43a688b30f36017402d8059000e3ccc02f90770652000405a80a720b6059411c92db006617c433e9078813b017402d8059000e3ccc02f90770652000405a80a7013a124c82d88b304724b6c3cd85f120f20594286803306290276456806b81d61252003c8ad092a03ac101809d014205a40668193034a000424988ab1166487c3cd8165006601ac3d087a32522499c14e8299000e08fc65a811a89271fa42d184952352165c4d9420382d203342d18329000202d4053805f00b6080c106823920c6417c1609059047e16748d491a7092516769d088ac841b169424a4203915a168c24a87e9000208441068203016e4cec2ce832513661e5c8d44169819a22b424a80eb0b4612543f48329016a029c02d805902d23cc42ef8239116a16748d489b2819b125445680cd01d708444c440cd8b461ca43a688b30f360ca400080b5014e017c02d816502d200cc066906304724b6c30085f1108d03362d187290e9a22cc3cd816502d21924019810b0b461d344548193034a12541948001016a029c02d85a5139a08e41bd906909a613348328573019a156c3d184df24ce03ac08d45a3892a168c2d288af016d211e84f89912141168e2d18494832712542cb84950b4a16ac7218495139a0ee42d280b711fe064c45684950b4a02dc1948909119604ec1088dff1205064e0c984958652000445688dd108e0ee41e4895b134e239424a820722712396000884707921fa44d083291346239448749a380021fa44d089a3108d2396097859511c9268e00083b912b622b41e489a7234e22a48d58e71134925fe354899e92df04f448dc7210ae5243e1f488f7210216da423c7e9000226842859137121e042c00089a70e521d3445488ab243e21dc4b7937506ca098401787290002267c30784df108e3b0a472c001134e0ca42db856511ca15ca487c0010fd2268489b89a70e521d34455921f0a160b5c4b747e98fd2243c45b83c9226d168e1e485a2921f26242cb87e90be2000c2e7890f0792246c0978e3492af09e409e49238ba6020a3f4c05d00be1fa433586af0816017402f866b115a0fbc82e86af1f6e0fdc4ab47e98d061fa43a38001115a429c1fb896e8fd30004322867f1346269434189de801b03dc2e0800c8eff081c833432987820ca21fdc3eb06250ca600085ad06520f3c4d343298b5a0fec19485ad0002256c3bf868900ba01643f48ecf05a51fa62d6800112b622b416087e9113f20b47c047e98b5a00044ad83290efe487c89f92028eff0d8c396800100ba01644cf874b126a3ae445582611246487c1a782d30cfe268444f8dc512fe1fa2327c34f227917de35786d6865316b419483fb878e142a194c0010b5a26948a0899f000216b44ad872d06c622b49118eb7007e1d2c45a86db115247f40ad91331ce60e5420d83fb019e0ca43bf859b0b52266405b85cf0bee193c08c51418b5a00044ad88ad078e142c8a087d384c21f4a8a0c0010b5a256c1e3850b06c61cb4911913f821600ba487c71d0e26017c02e890ea27b0fac04a86ad063544ee1f586ab106d235e0c390f311ad27362cb89cc87330e6466e5139917225ba4d1c6b3134544de2d38599000516c679884ad20c5168e2d885a3000544ce39684c8a2631a9c82349898b4a02da456c8ad016e172c4c448ad8b4a22b20c9c5a5032527362d280028117089c04541b383663eac4e691949c1742f48be41b38366382c7d140318d5200c2897c6af20f93d068be91770d2e4502770d3a3062514ee03b853a985f3b847a08c2ea25b2cec2ed8b2ea1ff34bc2ed8d3aa16746942b941e58e3a43fa0ebc13503ae07540f290b2a24f1ca435884c8a243448468f45578aae1bf2891c3af0e4544866c48c1d0fc63362860c0a9017a15627a0c5db184538867108748906b48a441a8ee289cf463c8a286972309032e01980cb278d038e0718558803b144c273801c91031ddc2a787010a06035402048018e42159c2b48f410279113e227857a891f1c5438f86688083140c02084fe85c7025435688ec813f0fac2478b4b22420f9c56b8b0106ca0f8c5899041165e1d843b182f1224e0d3c0df854f0e021bf4590867f0d5e2d4439a860f090e43044408877243e207c937837f0aba157c2b08ec304c609a4250845d22461f8440089550b3e1f5c0ca809f05c5449e1f58b0107c62c4c8208b2f16ae) (ReplayFast.packedGroup 6 0x245e892937485570aac80c47cb824200023dac3f70815191e3da8d26848f0d5c46d8357072e0d0c123877906ae322466d83ff1afe0f1460f8d8706b2384c3238ba91b060b6c12c46478d4e46fc04a928e872f35e42e58d6e86870d0c1abc35713d60e5c48b43db8d4a41121cbd2191156207c1cb87a307fe0f6c0c683cb14d640746ac85950b9e1f2a1cbcaf1072e191c2d489f9203a165458a491786ae22da3e5c18d1acd0d5e4f58247122e486445491ab00d2333c1ff8357135e40e43e583ff243222ac40f8c131f7a38e43eb82611bfe2e7a3e5c3ff243222a48d5903911561c9c6b586110f9642c24d7d2190e4e22ac6ba861121621f2c4d78c148f97156c09787ca999f33442e58cce922f27ac1238d15122d37fe16a8190922f08ac48b922c9a2b0fbc1ac8e1293d727ac7388dff0732345c1cb85d71a293b1e4de88009bff27ac73882470b5237fc52d901d0b2a344a738c247162e27ac65f8e7119a21ed4666859b149a199466e4e719ce232fa4d7d21f103e360c9ba89451742098416a86a707d626ba6ffc3971bfe30a2738c8a7245a37fe0ff891698ff0fac07f49eb962e316463589eb190239943da8a3b0b3631f24f5c59513d5245e2e98c1a91b72c842e68d6e8f3f0b6c2d045d18b5229da244c13b0911091e1238cdb191217441e58a7706d60ffc6b786b71aca165481846b78276176c0ba45d1848e0d0e66d8d6f0686172c2d48d78868734846448a77063e35942ca8d790422175c469431f87fe3dec2e88c0a848f0c7c6ff83430d6e1e7c1ff92191156207c1ed8ed507fe4864455881f07b6487c1b582470b9a06bc1c08c128f3f0d0c5ef8add032e262408985a914751ade6418c1707fe245c3cf434398b22fbc3968363244625fc2d4910a863f06946ff831f07ca0d0c46d8c7f07fe091c60e879f032e3ae40c3810b019a2e9a123c3ff06d61cb490c8e27245a22ac45486b7103e46ac409894526b60e7c1ce81e101de091c7384c7f97be3ae475b843916e1236e1f28c83182e0ffc3cf8197030e042c0e5822b06ad0d0e6698bef1d723adc21c8b7e863f06946ff8b1711b6486445588a9103e46ac409834318fe1cb41b583db07b20e7c1ce831f03ba03bc1238e711ce6347a738d22d07b61cb444685bd18263ae40314e4383fe41aa63fd2191156207c5ef8c7f1d72065c2cf81ff16e2042c0c3906a86872c5c62c8343197d37fe7218e711bfe0ffc7638b1f243222ac40f8ed307b53b1e3968749245a17ac455881f1d8e0f6a76acb1f1da706346b64e1585b63852738c3c51ce13b1e2de8d6a8c6715cc31985de9ce3390c6ff812f07d22c5c39687491156207c1ed8187039607fc45c922d0b7a3452721cdff078a486445a86db272a31aa6ffccd9078a2c5c6ff4e1d8696384e3bd822b1fe1381e3d68ee89c0b44a445a40eb8d6603aa6ffc5eb19ad35a62de8396922f245c6b44c7f991208a46354b179e0231ac78083ff197d27ae6448c6b18b231fc63e85db21cd277e12d82ec939b173c58b49b38b9e30524d3c60f217d269616d8f24934715943ea49a1840e106a4cfc5cf1af126662ae85bd0afd264658185cf1a2d262656e85cf190125fe57885cf19a125be26d895d85b620ca4adc10920e200b245bcadd0b9a31fa3d1caf10b9a333a1c3c8b71af10d361c3827f04e2142c00081090f45030619f834d01810cee055833b00e60b4a49cc7231e2e15b427f41eb83d6055a48dc0ad017a08c2487c3651e41027604e81ce921346bc41349078b963452481c467005923fe865853491f7480c08588e4831f1174761818e91ef099c730454385b61ac477185430dad1b0e1f882110d86302a475c8bd0f412396709889c91bb246442e410587d6041246dccd31afe34641cc8c8283e3036c039415182a207c246bc71d1de114fe38e87210a7d235611d80d103a1232e05780bb017a07cc0f6821d09f6253245dc1f31db90d5e6b885cb1ad106261ab8188916f173c5904001800242ca29dc0010a75079600081e4915f0004868480180022002456c0012211211e0008ed2908700048674831800223ea412c0011da91fa600090888fbf000483a413f800204fa10ec0010439051e00081468fab00047b0434980020d223d1c00111750676000819c8cbf000432f47a180023d2a3cbc0011fa91b2e0008842831300040c4467d800224e21a0c0010681119600084648c9300047fb460180023f722f3c0011fad151600085448bbf00047e845a380023f6a2cec0011049143600087de81830004060402d800200b2285c0012349125610381131c39124e1338382887309840b443f38d5e3e1a051c36b21e60fc470281df082e03bc0d58195014613721ccc3f106871cb47394125824a2272194c2610c710c561e18b70841b0f0c62c42038d4a46ea0c9c4db127905a61a5913c809f013c0fb411b844a2272082c6ad012a0c62075c7990dad033604a81ce81731abc05bc6a71c0d02d639f85b6814f225c36b40a1883620c436b409d9fa60742035c095113a073c1a180271fa500ce07c8152800f04140a94001800e0f3400040038c2e1b2a000c033116e001c001834b11ee0f141dd842700023e7c285895b1c7225fa02fc3652121000e001803380be2732001c003116e16542d4805f000e000446e850b133200cc1dd895a806746a445488130e56))) (q (ReplayFast.packedGroup 6 0x1a0c13c8801059a0dcc1f3894f0d5a0c6c049814702ee44f41f3839102161c9c3a3874b1156222440f82d508121ab42db857111021c3c3db84ff09b61dfc11c8833213d1dfe34f88571202339457e8a550efe332242bca4719262ba4632885718ed23ae2e68afc91030e442b7886920de0ccc00243738e420dca434c72320ea19c2350d2a109fd130e3af89aa86af24a43354151878a00640a8835688c716543db84ff07a70ccc0d9435790021ab408f83e704f20f4c1dc85dd0e8e0d5c4a78409098601740988389028e1a842b284630fa91a862b785b70d423ffc00287b709fd200613c93a3057205da350c80300e6026c3db865d0365130e356811f04f2119c23c85710fbd118e4348fac87a71a9c1a7834d9dc2034418d4239933232e20a8c3c500320ee41f382790b2e17743a384090e4e11b402e805b021616940a8877d1cc60d3c261808927460b4c37d84db00c21abc3a488ab116622243cd8e8f081505461f38279129e1ab408f846d00ba04c40a390490e1e001404d91e109aa2aca00cc0190cf20f4a00cc3b9078e0f1400c834d0cfe16940a883e9137a04bc400857311aa026c84041518e4e1d2445588890cfe05443528dfb11021abc26d840b0b1a09347c385cd193905463938749116a1b6c4558889103e1a946fd88810d5e136c0a8840b20ba0ffc7c38cc882a3106c2318414803305441a6837b00321d1c11c812f1002380a11cc1510e8e16dc1a686a508da15340448507269a47841194019814a02bc11c801888c71a8452543998b1a33721a6c3c707720f141a687270e9622ac43b88eb2122118c4de812f100215cc22e8955073232e2231c7270e9622ac40f90d70b9a118a4ccc72707330e6468648eb869a1c9c3a588ab103e165447585cb08c523ae5e48dd9194e405467d4371951a172c54b413d937a04bc09e8801129e0dc447544639b9234e464f8cf11fee2efa1d0c05b08c604f21a6c3b9078e0d341e283a092030ffc9ad922d0b7a2a2c80e8d9087431c9c3a488b50db63c241d087270e9222d436d83991f0233221ccc749115247f4455881f07324d6c6958fa9133234da350c207049918062e78d40869b16541a643a1a26231921a6c59b078a05460a889bd1386450c48041518e9e22ac40f8877078a10242b2873f07420fa4097857302a20d3400291e1211e164a1a6c12f078a159439f8f470c020d344f58b3e87431d3c4558889103e21dc204856506e60e844f58b3f000a39b44e189cb09b618448a1906b0d4127ae30686210c4618ac4f58e8c874341641d0839920b9450e3968749228322d436d8985139544e657285cd193144de55685cd170141ae16d8b759556173c5ba434d937a180409789bd027a0d340c38e9322660dac835513399ea172c675460186e227ac83886009d5f3abc652437386e20dcc1c490711e8e00b2835c3df21e641aa898d39518ed17ae1fb85eaa25335046cd8e4d19f138d61ff8c0a91c304ec470891c95671a0c4f384d892c726f471a49019202173c4b141ab9fee43cc1f888b903562acc60589eea24b08ac81080fb104d44567e2888ca217043c14c4e118d66384230cca910b9e28022afc55f167a172c599455f8b9e44521d0caf90b9e33d214cc813027624741d0823f064a0a643fb849f0c32157c26f4fb78d663eda604c85d1e063022884c75f0ec20c4a71ac12f100238d2145c12f00b609de2b9828b04ed43de6f18ddf0d723eda84ac2812129439e2e68c9ea1af2bac5a98abd162239dc57f50d5959e173c61d50d38b9e2cca5a1cb430b9a36e2868c7130e3a0a9a85fc36318cd3be62388ef89d1f16341268a4b1f0e059c0b582071f51237e46f8e8e89871a9c1a782791cc63b849d184c30cd64f5437390469dc33b841694ec18e5242fa239c6a50a9a165c23680890a0e17b4760446388e6118c30050cf926a30121a4c0ab015202b4113840f069129061038a4096df2dbc1338c72a19711dc4a050bf8e561cb46484e498d4e392213bc2770a1542ce151850aa14f1d1c1ab509f9a923f767ee8caea123378c6578bcf1a063fdc6a450899eca182a83cc85d16d240545fd5077a262398c83ad3df000941a606882d299bb33748344e6598e6328c5218e6518c1337666e83990422294a835cb951a8e0b6c66350699a7a0e6467a5063903e41765ca8d47202a331a73dcb0b1cf62cf282dc5cf1a79416657285cf1945412e816840ea08b13e47fc8f60a0131abc6fd4ff785b624327eed1a71fb722d47ebc6db1f011b16362849d0cd53f56355827d13f511a630e846915dd213e30d884f08923b2a7e9c5cf15253f462b48f5088cb00c409084649f3f16a47544f618ef646ea7a8c28304e600b27a5c61d0c3e27aa211c7110769107620e8422855b0ab43664f339236182a798c3e910c53bc605e8531253a182a774cbf307ee3012036c06d0ded3b8e3a086c7055a19a2360c6c1040e082c549496d9bf61a944b688809dbb1ddc8254e059c0a486276cc53d000125b6357896c9d1f3a3c6d94ed580760192769c46d000139f602385729ce31d8c73e4e39a0820c624f5c13113d537ee3bb86a51bf50f6e3bb83da9bff143460d4d6789b6022268ac5cf1609334669e85cf1615333e29087f4834303ec0d04b9f8bb6397a535c17d1fd1211639085a308e621124f5c123005926be58585cd1a65) (q (ReplayFast.packedGroup 6 0x22ac90f8ba510ba3ae449a920312de35ea01fc03f1b01160e14090a68b0303544408ec10b06160449f8749115621dc763812f050215cc22e89551a8a349c30b8b108b071d1c1e885830bce2b6406a88811d821d24455881f10ee22c43a38ec7025e0fa4140857308ba3e2c2db895511aa23843b38baf1cee3382470c7990b16238400190f691c300dc6d245e78b062b6406a88811d821d243a385e711c2404447087491156487c5598cb512de480a559c8a923562ae2470c7491152204c455881f15a2178c0c78ab31c9a2fda2f1ca9b0bc631122f3c8a9102622ac43b8ec7025e0a042b9845d12aa2a8a2c1c0d511023b043a488b50db622a440988b10ac61d1c1e887471d8e04bc1f4857308ba3e2c2db88d5146e0a042c185e70ecf121c383c3072101179e0048da285030a042f345838e8e1a4c0048a9d1b46121c20d84b502c6410a01fcc1914e200fc6af45819d821d2445491fd1026299c7d48d2b1a9a121c47085810b061c1c3b38e5895b303543a38a4507a12b46613818f1b41054613e827502a12ae66048c4c807f22ac90f88a9196a00fc9014aa3953636847268cfe948f23ec42e410382aa055c081819a948b26f44abc37312ad28de6d48aa31c9a341a06ac74701aa0f42505c47712831a244a04973926a1b844b7c261227d248623b8920929f1a244b949219156487c4548ec31cad178e49a803f0dc1035606a83f3850204fe42d89111e9600ba06ac7470b6e04fc4408ec10e9222ac44480d507e6178c3bb892118d631cc63a8c6d0c223964357854f0d4a27744b649219d821d241f98921116a1b6c455888910ee253c4d08a42929f255422e89a1141624f44b78a3692433b043a488ab11122aac5738ae50012153c352845d15b225bc27f45e39d821d2445887990b1622ac43b90a7195e25542f1892118ea314463c49219d821d24458858b0f3222ac43b8955116a1b6c2e6892118a2327a490c9a11489178e5758adf00062b9a1f9cae9148e31dc1038c2918c9035609f88810bc6248455c894f1d821d2445590631d821d24455887712aa117430888890b9a330c858855b0ae604c435281ef127a025c26d80d507e6155a55ccec10e9222ac4548813116a1b6c4a7881f0b9a06ac4d08a4e929f3b044a78b0316162c3458286111621253e76087491156253c85387491152204c4558617103e06ac57986b921b1253e40f8ab91cee2bea490cec10e9222c42c590a71242253c5688dd90c2e1d2445887990b1622ac43b895518a234b4588c6b91cb12b467848d4e929f429c760874911621e642e6894f15a22c4401b8a9e96231d2445887990b1622ac43b895518a22a32568cec1140b1d2445a86db1341253e76087491152204c455881f03561734676492192422c348938b1092433b043a488b11242253c3cc8036929f1d24455881f21ad24867db8b4e8bc704fc4408ec10e9222a48fe85e3124234746958d4d1a8e3ea424380090b06160422e85d30ab607bc60d92b30ae524867608749124222d436d894f130a29524a7cec10e9222a48fe8747209a081c1238d071a02339400484870276419c22e85810216156c2b949219152204c5878a051656393457e45e391023b043a488b50db6429c7c088b10b1634ac6a68d471242354a09fc747027e0f42293cad1031e2d1a09fc13f0e8e09b42db4463964a178c453426d8d4e09e41a783e706361ddc4318409000a41dc982413f8e8e0f44231827d027e11ac23d857104d904fe1f3894f027e04c402e44638e8e0f4485388810e8e3b043a488b10b16149c65784630b6d32be6578cab195a000c6474463a14e1d1c3498ec10e9222c42c588ab10ee118c4f9ccb31972324c490c60f1d79149e3a385270b6d13464f9892109a234f2293d0a71102149c76087491162162c66e8d911a8a37666a480031a4d36467db8fdc99bb2d2454e8d47209a3402293c279214e22043a386931d821d2445588770a4e118e4aa845d04f20f9c02e813108c21ab4039809b08c531463588c510979149e1f3894f02aa429c3a386931d821d247ed8d2b1a9a3ea42438009214611741d9852711e603d2653c10b00b92dce3448e4880d70fac03545578eee155a045c3e3011515f6398857c8bcf179c145c9bd05152db63438ef883df153c79b40e181c207ba022c04525d520963ae875b023d011600982910eba0114023809c899715bc41241e183c2132a3f4c6751ccd09b613687e88e4b1cb43924831922220c209fc26d027d000e39a8002968321dc75c861112aa2dcc5b6845d167f1cac2c44acf8ad215ca566c9851a012ace5048e771441292e70d8a4188ba0984309403f807e0d8c8854613820a3e3c403445f88be184c31549f3961628041088b3c93d727ac2e78a4093d72b8c10889f2935739fc241cdf709062b324ccc61112d9063e3a788ab243e21dc308818f12a924067588aba9103006449f4869a23a2b3a42bc6791df520065748b2b1d5a2d022f3c9bd0bcd1dfe389853e80330f1c00c46ef866613fa230c6ad011e118200bc01700a7024c02988ec850b46348cb84ad1f5d08e68ba8f97095a45c200cc3c50031047e18d811f06310546082913d023f0cfc17740198032054411c83b90812159439f83e704f2253c356811f10020b341b98177050a051c4d186ef10d108e60a8867f00320ee4356811f0bba) (ReplayFast.packedGroup 6 0x2e1c1f88e728a4f0ffc2bd4395831e00346a383c7031e04945cb8eb910b904962f1818f024a00341ca85270b5221741b1872d0e9622ac40f922313a6160a293c59b0b521cb43a588a9235620021cacb0f0b521802092c18f0e5a0034092874b115622d490f86db11f60f1c42e4125831e1cb400683951a820894092852711390a26017847704ea0a240004395831e191c6a9872d001a16b468e85390729191e0c7800d024e0f1c0358ecf10b918ce03c80750631179e3088a4b1b89063e0c7859b00190496112812485c33e1c419832305c1063e0c785e3878e00320c7c00d0b52178c0c7800d1d2a11dc4888747024e16b4754802f1eaa3f422f1c973031d163616a88348237049c08d4201a23e2b520c7c00d0b521634100818f21aa1cb43a588ab243e480c2f18b3d036a229a2f1c5cf1cf5063e0c78e948bab26cc563458d840200342d485d50bc61cb43a588b50db6163420a45e38e5a1d2c45587470c2237140c7845d1f3e156c8588bf30b962fc2100c20104ef16a4006413f88ee09dc09f42018402270a2eac5ad001907d60fa92ae840300342d4820085171f6c3e14201801a080409385d508ee00bc1458261219d17560938477005e0a2c13089351e35080639687491156222490f88770baa34f430889551c361174130805b0c2608022eac5d50b1a191a2eac72d031e37c46e2826108ba172c02d8c028a4f2174085824a88c700bc42d8447825a0484365410d805e216c096812112221b2a01fc5350c923dd200cc45d021621c2006c03f001a006463b810d0b2a3292086c5f518c9006600c810c873341645ba8eb905310436006810d0732111c3a74399a20a31c2086c03f0b2a0432140c2db0d723c92086c00d127e0a040b3845d0e9e396c73240198b2a00fa006c03f0b2a00342ea84630baa00343968749115621dc01f810d00321754006872d0e9222d436d88ab243e00fc42e92030216149a00cc5d5001a1cb43a488ab103e178c00c8281025e0e6487988b9030e390a2f1c5d5001a1cb43a488b50db622ac90f8a468bab003401f85951a82172c69b45838b9e33e2086c565050216542c18a9d1ba20434680458382ce26f409783e9117a119c31945278b2a149c6c18985136e3402293cbc7143644345c3446391ce229a1ccc16708ba34040048d06801b00341f9893e840b1a244184201980a360c5c9400d807e165401f893f0402081423185750b2e1cb46f88dc50086469c455861110ee429c22f800d13950b7e2e78aac801b469c455881f0e5a43cc48682df001a42c2102c201234e22ac43b803f02ce165422e89550731080601f82010b2a270a100c72d04021d24455881f10ee059c22e895520b90806396803f0e9222d436d8201040a29142ca84d10835118e26888a6840b00fc100872d0e9222ac43b895508ba16540b3914084031cb401f82010b2a33444c6895684031d2401f8595115621dc4aa845d02ce270a06ac7850009028e2e789f0807f00fc06a8201040a028c01f88810b4a3b043a48447916a1b6c4f5841a85332b042e78be2852b18442f34205814600fc4408ec10e9222ac43b8a3918ea31dc6398c6312aa081414a85a518e10a5622e8167220908163a488ab10ee31cc70d826112aa22245ee8b6f0b062b6c81e8c568147028c100c03f0e8e258c1e841679d8e111a086c3f11c1d028e01f80a301ab1a343a3909507a1028e01f80a30b4a270a051c10d0146035401f88811d8208047608749116222a440991ab0f3216942f186bb0b9e00dc0b38a9684031d2445887990b4a08042e7803702ce3672100c037165a059e3488472821b0a6473640a38e8e220401f80d5021a0f44051846302ce2c2c2d2905a82cf09e41f384a91d821d2445588771c36255422e80430b4a059c4fb85cf14c1059e3a488b10b16149c14a88b30f3622a48fe85d5194e04ec83381670402081497245d5961217545834463960a16942e78d248147118c7608749116a1b6c4548813235622ac40f85a50bc61aec2e785cd0146294235dcead13fd178e72689ca8a4f185c35d848b0c99118e76085a50e9222d436d88ab103e118c2e785cd0146337a14ac6170d7a0a52086c03f11023b043a488a923fa04342938a67053235042ea8d368a4f220401f810d1d821d2445491fd10260a6447388b914aa44a42ea8cee8533169401f41ab91d633ba086cb2b0b9e16946cd40d5807e220476087491152204c06a8299021a06ac58685cf0ecd06ae3a488a9102622ac40f81ab0b4a272a14ccec10e9222a414c85e30a4e063c2e785a518790a665948c270e4a29fa086c8811d821d2445588771152204c06a803f07ce09e438386c1161a29946a28e1b12aa010c467810b021a0e441b08298919f419c10487678b4a34fa360c8811d821d2445588771152204c06a870704f20f9c01f8aa312aa117402e810b0b4a1b048338fd314051c1e6948b29119e29fa2c0c5cf1b31035651b8d4c807f03543a3803f214e0a041e8403f807e1d1c2c083d08bcf29044aa458388ba184a2c0c0d511023b043a488b10b1622ac43b87471d8e04bc1f482810ae611747c585b711aa16042c18955191e1d9c65745839162162c6498cad090e1c1c4f9458199562554659403f8e8e220406a8ad90b02160c7608749007e179c85390110c2e22c43cc8921006e30722f3cec10e92)))) (q (q (ReplayFast.packedGroup 6 0x4ba098d3a306ad04be1f391b10bca3a7477341238b2e0092060c3c507921b34060827f04e20e3c769802481830f141e480250d9a0e841e2800d0792009402ec5a51d3500961e483c511420f241e2802505a20b2c00684091f8e453a012c02507d20f241e2805d01821fbc00684091f8e1f6c1b940c1825e009202ec02507d20b1c09e4041a3c2201a012c1770082009427c80c104f20f9c091805d21c60e42091c3e704f213dc18c40c18082009427c83c50792239c0bb81670b2a12ec30384f708123f1c0d487b7071609ac15c914e80bb15c4012c041078a0f241e388e7072a059c0bb8595024615cc30385fd00ba00942048fc7047100961e385b507120e3c1e483c50426148401284091f8e068410f81fd0a22030416941238e261c742b3821321a21494333405d8792239c0b3859500820f141e3839502ee0e3c1c4838d0262048c2048fc70d9a08e410f814704260ccc837802b0cc20bb47a0827480830f141e483c711ce0e540b38177008209e41f3805d0ae216541c887150e3e438c10c81db1b1e0a9c15c880309863bc210cc44904323b2c3af82b91dc1017602081670b2a05dc86281b28083059c4738177078e0f241e2839500ba16542048fc712420ccc40b8219015a1d7c020421984323ccc40b405d878a0f241e388e7072a059c0bb85950366178c1a1805d08a61d841b6852d1e650d0e0b3859502ee0f141e483c711ce0e540d98333081200142f18389026215bc1a143958d9636245908d211912361c3598e90868714441e982d284d70b4c374866a82ef059c1e383c9078a0b3416382bf072a239c135845d0b2a05dc29982751f8e3dbc4b18795110105de2ca8f5502ee11e42ef87df0ec61d8422580410a06034c844426b88123f1c10f8595068615cc02e85690ec2055413a853f0cae180449b85331ede09aa29fc71d0e2614fc338852d1236148430545b18bfa16c2329c6ad023d16c630381fd0a890e561638167078a0f241e38389071a16542b885b508120d0c0068fc7043e194c3008533072a3dbc2d8426b861a09aa2d8c409001a3f1c3008607043e1edc29984ef0b61194e329865b20dd09ae1358aa8926f422c79c84ad211916c600689b30b62255c49b8b57040e355a49bc00d061a24dc2dd8dca93670034135830d1e3e35524b1cde7061a37924abd093213a12b479f417780f205dc3664937a3d21acc6aa8b551976081c46948e1954e1acc55448cf919e281a426c0490ae5059e1e483c5126e1024470800d1f8e0fa44de8167109a1f6e160914e8e1b1f6c3868f2e927f3e5c8768163206923861e483c511c124de1e483c5059a0b1c47083e900b644f4366884c925b2c9c2438b469143021c00684091141112e22584ed211e3ccc95046cd801a02c405986cc872b0e5455349259a0a0b6c5e8490d925a1412450cfc7121916c62d890608f3f2a9c52c8aa10f3e2872366c6cd00f210244f48937130227b47e388a092433e5c8bc84af22e924363498e0a91cf0f1400642098412081c6a148e1801a3a6a467ca99041629a2465cdd70bb236b2135ccbd027636c2126c00d1f8d06a6204821f0f760b6413581a9049902d639d80b49173297c2eb8a60914f0b0c04d4895810e42f48d04395872a2aa2440cb570b9a3732274c4e908b521c62e58dc690ab12ac8c74583a332160c7d9484d8ae20dce1b98390906343f425790fa900313cc41e83168fb7387c80b46018fb6180425684b122e51f6e8b78f91095e45b2383c7071e891f0e25884af22a11e26399830c8ecf13fc44281b28e4b07ec465470d90aa3d12383d0a509624262300cf9309563e5213ac27516a90f4e1e98600835b1e240d646cba14e29da064cf9901923e82360c4ef0a27191c27384ad0a251af629080e28d770cf482546979f0612ac7c246479f4e3df434b8fb28c033a7c28045e3871e15cc22987130e3a38941eb4583895e467a289d19923221a5c8a344e1865a0c04255830687eb369c2ed8dc0873336c42ed8dcc872b3dbc186c6b311290a663988e50851702fc98c42758b9a372a06bc02f122211dc354900511da01340008275012e02b406b92a123d909de43b888912aa3c1c7c341a789ba1c34270412b8d4e04aa0d1d13d020a04fe19581a282570d3c154867f20d20c6a092d0e5034e0b5a006c277024a003465285cb193903a635981ba801b09dc074800d025603a4092874f1156487c006813f04cb099457185cd192d09962e785cb15c10476488802f10b6047409486ca827f049c0178261027e172c5f1937518bd04fe5f08119a6ea3172074c00d078e04fc092800d0e9e22ac4548399023206940ad859b01d20a6208cc5cb1d263db448c40e9903e487c1868be516ee3184492898b04ca0b6c07487d702320fd4145430d96822f8214ccc7316822f7209fc125001a0bc43a788ab115221dc90f8889027e416414c861109d625541ca826304d21174571859b1d8617340888c8d1dae22fc2d6898908be1284170884d0a26138428a830c827f04fc3a7818f916a1b6c0c743958b96173c09f874f116a1b6c570818f824e239209fc74f1156222443b8c7118e6173c30884eb12aa290456d4125824a00340c7812b922204ac09f418f831e2174396874b1156487c65a826106c6488c085802f024b178c0c78125072a2174396874b116a1b6c566872d1d72) (q (ReplayFast.packedGroup 6 0x3a1229ec85d094e2f1c5c38bb321c22de21dcc74f11561c9c085824b8dd622ac90f86570ea21acc6da41078e9e22ac43b88a90e4e017c01a845d0c52041c25385890cc1041e32b86ca806b394c4aa865717a500263a380d507ca041c01a810b0e4e1d24455887700121bac352877912aa46f422e88f51d5100d645d8eff0e4900263a387270e9222ac43b810b0dd6255422e80d51caa00246f882610a7a00d4393874911561bac2e583b91e12092a29ec843025a048435d92550a7a505485987ada1361c8a29ec6690ce21eb429e850a8f5b13147544009851603541f28fe700121de43f283590f09002606a83e507de041c39387490e6e002422e87ad021622ec39247ad8e4e145c3a447258e4a072a083c72701aa0f9409388bb03960fbc083857308ba1d24455921f103e371442e84a70a322e1a3cfc501038615ca374c2a30ce1145e76088ab0dd6449c45488131156487c3a884a70dd22fac28b8c2a8e6f22a440988ab0e6e28bc5f38c2718162fda39bc81f243e129c28c8b848e4b041c2b946eb90ba129c9128b868dd32224253885d144228cc34e8a2e8cfb0b1c83d867d20e5197e816865f0f723dd2266c4cd09a614d2107c095104e0d4c107882908e9037606e922a8d9b1c3c3b2405f9c36217475c805e8d972d9c1b98b688cc32e241b98b848c0308ac60d854f0d4a17241ac81431c261434046901a8a330b5c5f4859e86e71c9c35a84c886ab486445488131156207c39383ff12ee269c70387d681e30d5407881ca845b19fc04d42098c1e436206ac0d5001906be357827681ab009439381af1b8a11741169219116203ac06a837307c61dec8d9857302160824370820081ab48644558877035e386c130822d07c61ab444488b10ef20d4c0c8824505aa1abc41984db01aa1f920d7c025035e39b2203c5cb19dd06be42e8407045a0f8c90c88ab243e1dec2e68c9d240606bc15891b0880f08b417892191152204c455881f15d214645a9885d06c61c9c57e83ff128a101c3d6839c8a3339b411686ad0a9e1464357866115f908b60128601045a486445491ab1156207c90f87270b9a195c5de86111b8a117434b86cb07fe4d6c44681af0ea11b2e2c48b588d2f3c245c44657a43222ac40f8eb910ba3c2483c8bea8c0308b40129219115246ac39386010cae0ffc34b8abb111a2af2116c025045a1ba436586cd0cb51ba611686570d2e196a366d2191156207c75c85cf10ba40545f146cb8d96173c5c146cb9d7242e234bd2191156207c75c885d202a2b02116c6a50a9e08b43578142845b153c35292191156487c04182770ba6217460d8eb9045a2402330d2191156389c13b8ae88cb7196c2e585cd156d196e5db85cf1569195e5568eb9158518065558eb91581178e1b290be8bbf22ac45a921f103e1b6c09245578552189229fc18d0f75147628e8c3a8a6f28344d38a188a3b2a4459e88cd1945145e6058bfa8a2330ac5f591f514650f4e31183d289973d544ad44c38242132a25ec0ad1de10cee198833a8977133c46a42bb8ebe1c9215bc2b7057512ce2b980571db1017e5c3805f17a5112e49a8ca488931abc71341a98a3a06a2223c8fd1c550cf619e843487e7157445f43e98e3a111c2b94153959e054a1f3c77b0c1616547b243d386ea30fa1e4c22b224a24221dccf09186d036e06d831a87433c8c407439588ba12ca125d22304960d9463342258eca0744112877c87231bfc403438d889a0e321c7cfb107690e368ec87f883cb1c7c0f2438b8216035a1c4c389192a1cd465b43898e6e1ce46d643739686173c2e58b3886af3e243e1869686873c3c3b2414b82963de481942a782c6106a13fc83b0f92073213cc9251bc909c640c8e36812f23b40258fcb012e13fc05687ea84db05f4002426b8e561ca46d0424d897a3c2c3e342398daa086629982768413439c5754025877200920fec54f13ba37ea0caca15026f173c4f7402587e60f1401283c90499009609b83c5004a09b409b83c5081200940ca86a50eee3cc410f854f05a2077e1658700832b0f24473819515da17346504195841207f41e488e7004a04dc0ef821916aa065455f4219840e105c888882f031a1e2c60585951b29077e58082071ed61abc0ef8fce84130f1c1e488e7026e00945248733154e1e7c35786b91bf619fc55241fd826e00941e2826d078a0f244738d4b173631ec665836b026e00946aa861105b60a1c35786b91aa2077e33f8dfa826f08241e283c9001a009409b8ddb19fa32a40ca8bcb1cc60b54478419585b623c209bc209078a0f240068fc7004a0f1c10c813704f20f9c1a786a71cc60c6c16a8095001a07f41088417105a207c4a285cf15d904de10c8209078a0f240068fc7078e08e413581370b96328209bc211082e20ac8d5882f0f1620b440f81a50e660dac88888d3128a41fc81c87ff073e077c09b81950fc24ce43c686b90dd509ae1e283c9078e00347724239801a173c5aa8a0715da2afc108881d202908661e283c9001a172c6794209878a0f240068d430b9634ea0feca071492145c7f241e19ec63e6a0d4c0ef03c105de79a8d30825f082409782111689059e29b8556827b1f9c797412f94d2082458940599262244c258805882471a942a689be804b0fcc01240c1a3ce1b5a012c0250b4a0f141e4800d1f8e102409180c10efa) (ReplayFast.packedGroup 6 0x1ccc88a839c8a7b2f7c1338b708a5f1b6c32c86990249147e69083f719b5145e8138bfe8a2720c47af45118bb22fe2280d0b516f513d65808b2f17f22c4a263cd71042234621a4c1310e8200420efceb711b9062e26a81de802304c431387470d4a004438e818b206e09fe4218572831711743a38627026200443068950802319fc1dd82a91dc6062c80c866908da11e4233852f2056235c2cd80110f2e1d7404d894b01a209fa008c0250d4a02944858e5d002201cc7ec82d2831719fc15483490e321c8446b818b01110d2633f82a920321a9445e8573024e0d2404d84c700690d2645e867f0552406435290370e461e5c1a48451127a119c22d849b1d51062e78b818a80db01b426c44cf84ce133a0d7c54f0eee1a940d786fc89d31dec0e944cf804a2fb2266ca1d05b62962257c7f5199e12ba0f4c1d103d2073a1d9d0131eb6057c83240ad87660f5c0568fe287730ee41eb44c5899e000200fc073003e39f2261c84b272e0c5a257c52d0c1503ce2b5900301e6164a1f3c3e7237d032675980c9095e12c48c04499893213a20f4c1e91d55124e3a089c086af1bbc1ab448d918e1e42229c5ed11e63e2c27f444b8e9222c43cc824c885f10bc30f896888871cc4735848d1ca101360268e68885f11a44238030885719e430d84692055101e31a83e8851b0a3402a8e7483771e5480f81ba87cf179419743c9806607421dcd03b08a50de655f811314390d567ce876c8693125c42243418c1e124a0a2c333028a141219cc7770a9212f437e432980a20a32186c5bd1cbd0bde3aa885c859f420445383da857701e403a8316856342ec9d1901882530984085806a80df01bc09442a3859e0b2489e42398d6608e2127c0bb017a1b42094c093025211e402b422da43e207c28c42198ae20742107c26f04f61f2c4564131801a0026012800881c71de4352846d0fb902d633884c50cd102ae359888d061a0864460405f85ee3e1a004c0d507ca00244dc80950d5a02ac02f822b02f2041c2d28ff9045902ae04a83531fea083c23a821b0cf9017e3a788ab00be02d422e887712aa035400486ad012a0f9439380ab039e061c158842b227a09846f740ab821602aa05ac0d500be086c004874f1156222490f86ad100e14d481b84db0a3e0d0423a913d05aa0984419885d08964dd4203405f81aa00243a788ab10ee2274085805f08ba2554055c6ad012a2174194866e80bf035400487470a6a201c28f805f0b2e038c2ac8475227a02ac945405f8a6a227440384d50ade048472a8ea9099a130404d903f00be1d142178475227a093c098405f8346476445783790dfd002606a83e50e8e0024115805f0d4a1de43f286cd237a02d4210842d000a25f44a540b58d4a15cc0e1816d02463cdc2828ea923864784863405f81aa0024115805f08ba02d2125c7470b6d02d63a788ab10ee255442e84a7010b2f1c2e58bbc80bf0354004822b0e9e22a48fe91ab1156088c02f829f0ae6156c3938877010a14f43088e1b24de0df461786c90a21017e00480d50386042c115874f115246ac45580850b2e017c28385050a3e1efa02fc0d5001208ac111874f115622a48d5810b010a15942cb816d038604b40908159044e1d6c02f80b510861f543d689d5049612742ac92a10a01092e48f90c70d5e248a02fc0d5001208ac3a3874f115622a48d5810b010a165c31390a70aca21dc39380870d26017c3758261049622143cf85210f7d092e0bd81b3085a13bc16981410a25021690f853d0cae1a5c15d8443032e2d62004c0d507ca0024300808508ba15c4393902103961d2427e818711563d847da82b081bb13dc82240858012165406a85a907ca16940838e5501ba08b40428f550ae61c9400082a30e261c7481686e8845b3d8401a83390459021606e80090b2a1c9c06a85a50c4e429c72a875b0496021419982a3210a2754004877b01aa16a4085862707ca169485381070ade1d244558877243e1bac4aa865d05760d2403982cb1136180a1a4c6470962110215dc6570ea10a8e1b682130a5a415a042ce551086042c2d483e50b4a041c3a488ab10ee1bac70d8261010a130c27781b307ce01ca042c2a303b619ac0428e8484971d6c2ca85a5057e0b341638e1324aa0a2c35d82bb0efe092c8ed89d506d9092e42186710e2a3a1426184f507910376004859501aa16a41f285a50c4e429c08387470d2608b406e8f5520420f5c06884fb036508b67b08035013503763a3800901aa1d6c085822d0c4e169434980870b2a1d1439390a70ade1d244ef87231156275437583d701b908b6313874700121dec06a85a50d26021c2ca87450e4e429c38e8717210e47cc2b989df02161d2445586eb01bb03741f78e1305961b040d940dd81aa00241f287270e9216a428b8736806b037403940098012035401a822d04961d3c22e88ab10ee255442e84a7170e0d545bc422d8b2e166c1f281071caa1de41a487e500e608b201ac0d50012165c2cd83e5020e39542f4845d077200d219cc2cd00c900d619c80348bd3035400485970b360f940838e5504960ee63bc83490fca01cc1ac806484971c9c0048749053e042c12588aa820f04b47964009801203541f281070ef217a2083c0d51caa0f943a788ab115221dc8d5810707723cb429e8e1b12aa098422e87250ae6000405d872105d6))) (q (ReplayFast.packedGroup 6 0xb6c35983d9050e1a6438188c9111918d617a88ef100911063598df913250f7e0e782d510710c2e22085f9061503fe16b880926420d941f5810505aa0f7c1a8818703fe03fa1f8c3f1001d18a646081ff0459142630885a10e0a0a1a17bc2bf0662197a15fd13d1e5611d20b7c3f7001d027e4088f331c19014e13e90cb03d61aac8ef827d023a009434585dd00a6059c28481eb03a6410404f82bf02de121c6908c1f19b643c453b416f96e6014c4d6868b0bba1aac30e86350a121fc40b790bd05ed05be5b989ad0c6a09f40b742f7859a459215fcce7185a34bc8788a8280a71aac02990410c51014e4d6861d0e221c7c345850904fa05445b985dd03d61aac08e802f0b6e05e4012874f115246ac006810b0e4e0bdc012876b07de0afc1da80530f4d0bde32686b90d660bdc0cb8d088c9b21740cb88528c531d940f5c6ab0e321c3c38b871b0eba17745b9827d12ca021c0f583a1000a13cc2cfc2cd06350e86166878482cf059c685400f801e042c3e882d6801f02541f5889d039e07fc007435585ae25bc9ba416787420dec0b38d5107ee105448b882d243e207c16b87d702160b541308355020a3e340178de086ab059c6a883f7189e2d4424a852f154a23242cd83550b52232a1eac3f7012a4e54416921f103e0b5c3f6859e85ff1de486441679a16059c3148b5082cf0bfc0b386ab13c60f542dfd01108cb1a1c23243d5877632dc1ff82ff02ce1aac85e80871dd63d8432641679bc2059c6f48611077632dc1b590bd0e660ffc3b588c1111249bc7c385bf1b8d059e17f86a706a61de41f183bb196e46c438c83ff10e2375c2d285a907b6059c9bd801f049e104c10f42ff85fe2d441ea8025189e0bfc5a88bd7077632dc6f48d0b0b522a9446688092642405217fc64d05fe2f5a326c8711bad106639984188c5317346e343d58b9e375a1d0c025189d0bfe17f83c5189d0bfe6f48d0b05b6371c17f88230d32163c46486011bd642f434f85bb11490bfe1b282db13160f640c383ef1c2608ac1f281cb0596042c0e6807d0ef638745eb82ff1bc2099c1d0838485ff074c685823d05fe0f5417d450f8e621acc76241eb8c821d6c391416f90ae021a0aac50f0a2a466a056c02510b900a60ad84a902de02b47c583d711e600a40aa870682df056c31481eb02de17ec87d904302c63e8a314c75721450fee35383fa8c3f00544324603a33221548cf44a5849a2172227c603163e12946c4861f1a3e0f14227861f1a3e0f1460e84a51b124864455921f0c9a0984314464d8c3e347c1e28c1d094a362466c863da27e065a314d37519b1187e2528d89243222d436d939519b1180e2e68d6c8b830b6c12cc25905ad129625285af14e9129625285c119b117b61b183fd114517062d38d7706ca17042cc8c87003a17a61ff84888b83169c6bb83bf1a3e08442a4c1390993166400e4139827242b2252c0251839113e6be8c1d1d722e9c22782611f7a3362227c0950d5a1d1c08282d50c72448200ec549094a344c2278d5d003a132421f82610b8231f465a880926422e7466690151ac1170625283bb1a2513262528d13003a1de42f4439b87fe0a1a00ec39b094a344c6af8d630d6a132400e8b9d1ac2185c666836505b60a1c1ff83bf18f90076264801d0736357c6b186b5094a344c2278d5d0b8244ec0438ccd077e3bac1ff8c7c8b8335642e58d5a8993358c6b2839b1abe1ad474384c8803b2c541cd8d5f1ac61ad474385c11aca486400e8d608b83169c2e045e9889e2dcc6ae45c18b9e356a252c4a51999007630b88ab116222a4444858b235624ac32687690b760072252c39b1d0e0fdc252912b0ed512961cd8d5f0d723582227cccd0bd2113c1338fc31ac1113e1cd8d5f1d0e33342f4844f1ac617b45ce444f87ee0d94307857b089e30d446088c90bf221dc90f881f24de14bc31582d721ca03b421e85c1094a13722f6c39b1d0e33342f485ed1aca0f0c05b8c7d0d5e1ffc46486db130917b61fb8e728bd3189c689856b879a102e1dd8246814f129c053439b88160e6c1e68d128737102c2f6839b0d5e123a2a4c0251821123e3ff8fd71191102e2058d6307361abc7668d64881715ac2478d5d07361abc6b085e91aca1c9c2a4840b0e96098445588891e4a0b540c88d1307ee33322f4c56b069e19ec1cd86c70ad60f6c6ad85cf162a0fac04a888700ff01fc23a456b891e35741cd86af173a009460882670ad631f483e8d1300120f346b2456b973a0094608848f1aba3ae41e18d64891f10ac2478d65079a344c63e86790c3618f401287d31821123e63e802521863b3c6084419a02a0ffc20c439b804a30441cd8d65091e15246ae8ed1126a31f22a4c9191ac1123e1cd8d651ac200946088261218635741338b9d0e4e48644588dc5091e19fc0758d62891f35948618d5d08ba04c41548741246619ac2478333199e03d21cdcd61004a304432283cd1a2617a46ae86110ad6358c359860304d20f0c63e83630e660ff478185490b4223043c6921f111249bc3fb92031f0e1114076839a8c070f346898025182241f42f6c3c318f915ae2f48d5d079a009460880b7173a099c2b545e9879a344c39d86811ac20094608861b0bba3b443348b9d18fa0a3c1b183fd23c6152440a8d63243e32d41308267130635722b5cb9d1a2635847e18ccc8a93) (q (ReplayFast.packedGroup 6 0x310c90c843b09d622ac22e82611112184c2d6848318520f7233ac0290ced195e3b88052805300a46219219116a1b6c602939507b90ee63d88c3a805319146028281005230ec2d58c1502a216646118487077100a62d580291882305432b8ee90af5195e30786b51182230c46288770f4a1e64729830309561b52014c3c30b561a3c2cc8c151846121c5f1864500510ee62d783b8805300a42d78a2a8c7f13b4380462f8e7619d4427863e850321741ee828118862d8c1e183cd079e2f8c60280a30cae166461142818c5e30f43948b63050231043a588ab11121aea140ce950e8e18bc61e8729128e1d2c45588890b7e0a0461d45bf8d4616fa317c971187618bc74a468787fe0a1a33bc97118790a061ee8b6305022172317d219115622243178b6307ba0d246208e1510b918be90c88ab111221dc39385e710b90ea638683a9127d18663bc8b7287bb063c4b883dc88730f042db43dd831e33dc1ee8cfb0d12186467e87290e9222ac90f90cb04c200945f98385021600c21eec61919fa063c394874911621e643548477049a33e20c7ccf50c3233f401283dd14a22fcc0c78af70b9a33a20c7c18f021610e46628eb90e9e2e0c45a86db11c910e6111889d0d0d063e0c78cc524323ae44558b83087219ba0c7ceb90e9e063c5c143dd804a33d430c8cfd17e619dc6628eb90e9e2e0c45588b1116a21dc90f87990db60f7467d862f003323fc00c88e48c5f1d3c45a86db0c5d0f7667a802517e6186467e8677198a1d3c45a86db1d722e0c1a783dd04c244f4317d0ef08350f763a788ab10ee3ae45c1897926860f74384810b022618bc7aa8af708ba083c03546879d722e0a33bc61919fa1ba467a4619804a2fcc1e185af079a1862339ce5310ee225c77e46198b323f045288c5f19be078435b8ce8805304ec014453787ee355a267c5a92075123687d90f5095a3d7a238c68d0d55119661c8b3b119a32821dbc4cf16f505662d6800b0b561694071cee5153101b62e58a98801716b4005848d0ce6172c546400b8b5a002c5b6826112c2009405183dd021618da005c5370b4a16b430c81590b5a14dc2cb8a7d00da0edc0518a530016042c07141598b5a14dc2cb8a7d0ce61d3c45491ab14c642b4529406d801a14dc2cb85ad0ef2056453e868716da19dc238854d00d905660ac85370ce616942d6872b0e9222ac90f861916da09842e58025014632d451f41598a6e19cc2cb85ad001a05642328a4314fa46a48d6869888cb1a8c2324699a1c2294a29bc6730b5a1a642a6846d0e9e22ac2d683490a6a192c25385368d33172c23746738b5a16942468a970d322a4433b867315251a662d685a50b2e29ec3958749116a1b6c4558a95091a2a5c34c8a930d4a153413b86af1be61de4530939514a11a662d285ad0ce72a542cb8a7b0e561d244558889091a2a5c6b389e4891b16942d6848d1e122a52325c0250145146e2e789f4891b165c2d6848d150212963938749115246ac4588799088112363938749115246ac70885ad0b962a2a237c5cf13f911561db80a3814628cc2378a25091a28ac22a8a270c961cc434f885c88ab166422a448d8b4e115651a80a3146611542528a2c88df028c51985ab146a11542378a2c858712347e640a38d32028c2d586fd144a28b437582c2814728d422a8a2d129e11dc3398a2f243222a48d580a30c96146c42e469993e21a6488d42c389521a6432586a50dde217437e8a2d0586221c38c85e5117a0cbc0c180d11ff200d237ec6850d551bbe51a901108aa28b21dcc3b9046a120c3ab90fa8d33253c51684550d31028e51586eb145a165c2cc901101451bae22a8599146911563a38a3508aa288c374c3bb0011115622a8a34894b1d3c45887990d5225c423b84a5145d11be7648a2f0e521d24458879908de1aa425246cd878a2172365c5cd16411b1e0128c1e8d831ae442e46bf8e5e388a30ec61d0c8102ce05880b30da113d689684f48b6b2e2c1fb8b9a899f133c65841bb8d661ab40dd41038b6a3c3408146bb90ba1a745f946ab92d211dc48883e88d3f14e47dc43db86b20f6a21dcdc510b9080621d82008d031544915443ba43222ac44488770e4e21740d28681188e04c44aa86110bce2da45fd82db134a20cc3aa86bf08761d04154869f188217d41dd8c0c8d3f22a445587270be216540d38c2b0aba314c71e4681a43222c42c5872710ba1a042d28595183a30ac728897118991a0662085cb186d00f6359803c873712a4840854f0b2a24f40f7833301a21382161c2c30d5e1ae4517839b146a0d24340439b8eba1a9433d8dfb1ce228ac2138a23144214442cc8a2685870b0c4f885cf14560e6c51184550d33169c51a42c38eba1d841f2903f1446282451089a5111e222434c88971cee1b5c50f8a3307860b0a1cdc85d0c220f8c5048a2107360eec50f469785b61422330c3f70a110b0e51a82c31446020c2e986610a9e415c340c9f10b9a28a2330ca2b0bae28a2161c2c3146911562089219116a1b6c511939514410b0e3da8a2080db21ec16186a310da3c4c22a806c8c6f1c7431b857287bf176c699410587d602541ef81048cbf1abc711461584c2185232ec18d26b5195e7268e091ced19361fe8e2287370b6c1b5839a8803009409943d982fe4152070c0e10ef210020ddc611012a220c29981ba850f) (ReplayFast.packedGroup 6 0x46c20d1c37f0ba103862ca837706ea1c6c3a190410aca10c411b802d0b3603840d18234846f3b6c11b40e181c2119c218859b100e08d2070c3750b36165c16283a506ee0dbc1b087430aca192422885730b32164c08585d301c209841dd82c7036606d42238d210a3e307c6bc82111019111e3a792210702145c916442386ee273c43391ae81b7034406d807286f315942b98595208202547df889d0f42066c96d8eab0a92140a118c34f0ef904be09788ce83db086c7f8417b86f22daa0b9c4471b05037e2e68b2681b304ec0da40d3804a309a057cce107ee349a047c17b01b22134039401b87c61d843b1875d237e08d400d87c50c0e023a04fc2cd0365006e3b087630eba46fc1f182350c0e006c3b087630eba46fc1f1809f0469023e3b187610eba46fc1f1809e8037034c00d83e30ec21d8c3ae91bf0b4e08d200dc7610ec61d748df83e3046202bc00883e30ec21d8c3ae91bf046a1d843b1875d237e246c71d801b208e312c303809f2542023c04983050b3a03d40b985a303da15c42b684cb0542108c12f401b8a76006c06f848088ab0b5c1ee44459896025a1fdc0250875057e8308f5702be403a1e8d37507b90dc670d885c832b016c1b883dc826f1a2c355405b8b4e002a008c02507a1002e00888b10f32002c52b8a550d661b5a005ca5900b6253c005405b94b2002c5298a5914aa04dc02d8a0c826f0044455834f035d016e75c864a8023486452c400b87ba29544398889001621dc39380110bce002c90c88a910e621dc308862b08ba009439380a30b12146a008c87310ee002c70d82610c2218ac22e9219115200442f881950e4e28342c4805b0145002e1fd887300221d1c00588d1142e16fc4398011026e002e01285f1088a172c54380a30e8e15dc005444594a6054428d43fba43222c44548799235611041fd8025243222a4051887310ee1c9c54f86110c5611742c48a5687f7009405184a50b1a295a008c5cb08de17c417883fb00220dc62e58a4e8023207c3a390150b96020c36488e3147e1ae41b88a890b7e1d040088a8687f71d1c2eb8a791426293c90c88ab116222a440f8799235640542208a3f0b2e0dc480885f5150e22e42538454836b06d453943878c3618ba0dac0250146197c52d81b50c4e06b41c38e41089d0e1e0da8627004a028c0d6865f14b60e1c34587710d46123c35786b90df229c41608982836b0e1c1e683870cee296c0da83f7149906d652d83fb1ee2113a076c6b307fa3c0c1b187331182232490f888924de1b6c901869b088a03b420b81b509450fee33d826114b600940518675008a0e1c1e1834f016e28ec35783fd0e661ffc2d088c111920b5490f86db07f6480c20b81b513f119ee52d8675004a028c1c3867b089e0f0c05b912f147519ee52d802501460e1c3598a4d0f8219de39884c88ceb011401280a3141e099c32f8a5b1f86293232fc3cd070f192c1c3865f089e08141c38a77008a4864308813109d63ae44588261141e0fac353834f0256091435c8a708cbf3c2453b438794ee0e1c31fcf09089d0e1e01280a313f229dc90c863f1156296c2e7835914da06bc1c3463f93f248642ef8a4c8be70ffc777454185ae028a005c47700161502215cec908551266310849883fb1a940fe42ab8c460aaa144c911051110be488842e87133b041c445d1840231522a4c6ad100112a6254876682970ddc0a541fd8eee07f225ec52509790e5e244870b1ea50e1e4a7804483d71d640f541ad808a131c1e183970a920e1c22783bb035a430c13092191f7a22c43cc85d0835b0e1c227921911621e642e8844f035a1ed41b98d1a8ba31b5c1b986af1da233522a4c3871352336c2a48b210d521aac23b8407247d1526227854905ae20248d5897102ce0eec7dd8d208a93044c2e843978a920e5a2c6cfbd12de065a2a4c3bb070e113c90c88b111521e648d58971035a020c36a85f31ae60f747dd8d16870f253c1e1901108ee25041308387243222ac90f937512fd131e02284c70a9115ae1f288908a931aac45b44c78d121a2c33c844f19120dcc642404599a615ac68c83f7008a031c6bf40458ad634641fb84c70786320c20487330cee163434780450a9e15222c6c3c3190616346b845498cbe2142022c6a50d1e1dc443f83cf043e001416580450c7e00d2263c5491906131c1dd8d188a930e4c8538d7f0cea334c1ff8393214e35fc2638d19078a305c1b185488b1b009460b836307fa15262cc801d09121a32263ccd30b1a334c64182470cf635c426386990039131e6b884110b3629bc26385488d331b0c346c5af14dd19ee2d382468cef2c6c2e786758b4e35c22c6cd7b089e1acc3da83c31afd10ee1f38c4300520ee4620877905022dcc3748c3a87cf0f3401443b990ba0a0421d82810bba30f41dc80290502259c1df82d5106a310a1dcc02905020f9c61d83b9188617744b3858d18790ee614083b907cf2f8c1f38c230e720a0435683dd09070ffc05543e7805200241f3402990ba02e46208281005230f42ee843b987606ec74a43e78b32310a05cc0b9188600a461e8e95050205441a48c3a817310ec1408029187a02e41f588870e2e025435387710e7619ec2cc8c2f028a279c1f340b9850230142cc85af1846120c39883dd0172267221dc5ab0502165c611873110ba19d461d8611180a))))) (q (q (q (ReplayFast.packedGroup 6 0xf943bd822f0a960f142e8810700e605f40e888270216061c1dd885907fe32f20bec4fb23760e6419740e38e6610ca036c0e3002f05f40368a69154e0094051801702d228740cf81d71541067e0368a6902fa005c1f2877b03a61c5c42d40178016281c0be8aa7004a028c00b8a1d099a08c44078809033e163c9908eed1316059c0d890c3042e2a82118c231004a150200bc6ad00da29a41f18231140e05f43bd85a523620a44547818d1c5e08f400b80da8463281c0be806d14d21dec55380250146042c06b8159154206544878a1d07c61ab48d991b120e22a3c06d853e82fb05f40054203812a40820bec02501460d940368a690ef6080c1f191b30462042c553817d1542098443c423180162a9c0be8aa10c22098401283830145080e012817d143a2a8455380a3121e002a0ebc90f032905f613081d70406203c0cf800b02fa2a9c17a8a1c8407098401282030145075e130802501461e3c0368a6903ae086e1f181eb09d1075e0058a1d11162a9c4a78aa90d3a075a101d375032907ce35385351eea403437b406d80da441c1f58025014603061ea819480db03045548a8f03e62a844a7806c83e7287401280a304ce2a9c0f2cfc3032903063698aa7151e172c54c859515062384060850e83b3042c08241d792e2059a0eac6291339073613e82c70379070e242848b003906f623b86a915de1aac234809683731d8c27e8218830b0614304823482fb042c144416d84220c720a7c025180105263748148829b110442e414982923ae40128f1b005105260128eb90876172c2fa8bf0827f009475c843a825f1de410140cd8d4a4dc2045c0a305ae065203fc455087501460d68c1e8083410402880cd00fe1ab42cb859500820bfc2b88051011603ce04a812e80ff166c2cc8015002101062cc80510b3600542ca857100221c5c387804118fe0b8c10d816d01e501462cc859b002a00441a584750b3600540088051037a0d2c0dc8121208220a421a875f004201fa097c90d0a6901fe97a82ee80a33d54028407784e20eca028c0510696014444e821b0aca22f404a86ad00ee00548208475227a0084414802d0cfa01fc41e800480ff165c82080950d5a008423a822705de20f405f81711ee901462cd859520821ab404a889d03d21b64271847480434ecc18d40158b2e0eec0108015046e01443a18565058e04bc00a82c7007604ac3a18051002a0b1c03f90411bfa0e44107407f8042005411b80510e86159403f812f80760e3203fc12b0b3600540288743208215942ca85731db61b640e1820f0582201c03f86fe825700842cd8015046e01443a1856501de25641c68025212e15ca077c2c700770b1404d4021802a09ec154856500a200ec3a1801523b2166482086ad236204ac0a683b5083a04bc0108571058e165407786c50ef903be3a18051029a0ed4356841d0b36165411a8015046e0b044ac82c7208246c430682610b320e4c3be80ef01f6039435686450aea1ecc0ec84ff0dce04fc0ea81d720a504fe86d813f053a1fec8ee814920bd04fe19390e88043014401d89590e86159482091b102560aa40a683b50d5a107401085990b2a15cc0f281f30efa1ab4261840d09f20d1a097c6ad0b3601440908378825700ec82086ad00a2268c72e82bb0dda165470040ef825e13ac268403b802a00ec38b874305660b1c336403b802a126c24e8fe923c20b140e640158b36165c1dd86ad0aca00542b9904102560d3482080ef01a213cc09f876500760e9c002413f8b2a166411840ef8aca04ac07785951c72053c3a1813e829f38e4195871727460ac47d691e11fb2140a095c0ef002a41042b2812b0eb615cc2cf814f09e600140be83a113a240b20a7c75b06960c6c068806482571ab4820812b059a0c4a095d0410c6603bc02889590caa15947538015025641c44d1412b8e8605347f983b481df41040288015046e16642b280ef0d261a9c1a78313063604ac2b983bb09e6001440d83a082571d0c2b2895904b61894226857281df00542ca82370b3201443a190410aca1ab47aa80ef12b246c4312825b0626109c11840ef802a41042b2875b013615cc02480da802b1ab407780152082012c08f40ef846e01443a1856501de256411f812b04ae155a095c23f00a203bc4ac904101b615c411b814f04821894095805112b208dc312849d0aca476c2ca86a10d7a0b4a120c14f00a203bc4ac823f0ae2188c3f8414f829e1d0c02883b501de256411f90410b2a08dc2cc8565218e07ec3b2841d0efa090412d9397221109060958624847f03bc02887430dfe15c40128807207503be0a7904101b615c41c9857505ba0c04157804306c200ac21b811f26ca08f470c80ef0f9a127c11f824105ca4e8c17d436186c2475400281fb08250d863a185650b26478400281cd874e3b520a7c3610b2a02540a790410636492c0e6842d1d550d8600b814d080108de4db81eb0b2a410413e85990ae239141dd89410ef903861d182d280a30dbc1ba8377046e0384356903700a2166c14f802d0266114440340e18b3608dc070837706ea0dbc2b28051053e04cc2118c7e846f08dc1ba837706c201d448143618b2a0dd411b836f2082165c2b886530d5a26dc7aa85a31c0238b415d423786ea0142070c37501c2014682085650d5a024c8388051023d038638d904101c2) (q (ReplayFast.packedGroup 6 0x24721b7c5af00a1063e0288025079a2ffa0a6c6cd1a3903b6356805100be03b40128bff17de2d7c42e82db11e20f0c5ef40ed829a1ab402f80ed171a34747908365197d03b63ad80510ec603b4443844e81db1ab40c78ba50c221acc15d8b7106c603b215dc3c300a107567dd852f119106be1fb81d51f75063e0538267122e1acc66b40ed9e060ff483e818f118223241348263243e1b6c49980ec831f3c0c7e28860829b1aa4022405f879a01460288025029a063c02281310e9e22ac43b82bb06e221744aa80430e9e22ac43b88a9235622c43cc88890b2a007402f81af089d0aee028818f008a04c43a788b50db622a48d588b10f3222ac444921f10ee053475b826906de0aec020801d035e0eec227837900bf25543598ef50a1e017a15dc051031e01143938eb90e9e22ac43b88a9174a2554308845d0b120aea1bcc0191a390dbe393874f115621dc454837906de2c721bcc7270e9e22ac43b88a90b9a35ac1b7c9550c2211742c487a2831f01440a6818f0c4e25cc0d64361804a0a0e784885c831f009442e894f0c7d05360c7814d072606b4012843b0b96304a0a6c18f008a014400683c5098e1cb43a588ab116222a490f879923560a0c808844f12e605341dc42838baa3a2c06b4239926a098421f418f80a21d3c45a86db11621e64455921f10ee00940c7844f05061ab411c81df1aea217413085cf163a025400c86391a390a0e3a788a9235622c43cc8149174a11045d0418f80a205243f9805102621d3c45488ab004a005400e872b03be09840c78d750b9e193c58e418f911221dc31385e712aa18442ea845d0b12063c2e78af084e7076416b41d181a241540e8424787ee1462122c5a901450146363805119b5082e42d8477050609cc3e58f5080a30d941228b2100a2082c690844f07ee003c5d482871b0d09164cf8cdb0416348428f84950b5201b2105c8db19b6014422783c5183e0d941058ba9048a189c6c38687035909165d48051089e01141339375101e163c70a8d8684170544205405186de01445d48cdb1ade009460f8245129e18646bc8d21048e2c840c6820b1335091e80882459ade40c466d8025183e01445d48d6f048a348428f800f0d9509160288ba907c60d4c1de81b50eee01146c38025183e01445d486a719b6033435782bf16420914089880f05ad01466b780510776091a028c025183e336c6908051008a099c1b0405186de0e4c012862700a10dbe6b78247848e253c81843619f86361a10ec545043a182c29581e70a050d3616383a8868f0f2c03643418c1e185c6f2433d9baa0f741a0843a866f34141338bfc86631aa442d811d005e11dc222417d8e8e05f2113c3e5044e24ec8fc432b87ca42ac413431d86620cf218dd375126a31820bec17d04010c4e6818cff12563402059cfa12142058487c407b8d461a1403d82c113f501ee35186850ee21c0403d84c108d225ac1fc407b816601ec35186850ee21c0427686a30d0a3a2432b90250a1606f42b940b38d461dc43f484771de61a1431d86f90cae02cc1f48ffa86170f4421d4301823a16da17dc33712fa1b4217ac43b0b9630ca069c0d305ea36840b682fb0cb222d418590cb0602014a185c2f51b4209f40b643018ea61d3c0b342fb82da0bd46d0828902160b5c67142f585f629fc17a81670e9e22ac90f83131a520094613816d19c64dd416b82610216044c0eb8b2885f70bd40b3874f1156487c0128c2702da0c041a7830b05f644f2185cb290b521602180cdab060216a46cc4301862634a417a830b02cd0bd61e18c91062634a40128c2702da0bd46cc813102ce338c1f88b290f7a16cc53f42f599220c4c69483fd004a309c17a82e920721e0217ac3131a5205b446088c9243e1b6c47d8e79165105b6069816d063636820b6c2f5063a29fc5d885a706560c4c6948025184e3664180816d19210cae0128c27062634a44a783c31b320c04648431d8b5e0bd218dcbb11b52243c6714313879a059c17a86e91b410bd60b3802505ea309a180c36306020dfc1c08d8304c2042c0178da08603084490f882d124d05b60b683bf1a5105b66d58d990b5e16ac53f816d00390bee13082fa85eb0bd44b98c9085eb1d3c455921f05ea0bee9ba8ce285eb1d3c45a86db136a098408e90cb10b629fc20383bb1652268469442e58876376c5e5863507b90b8e235861c809b0aa41e08101131d00f6354885d0ef600f44c985330ba6415c305804d08ee23b215dcb7f004a336c0228eb917dd06be17181af0576009490c88ab11122174308867f13a20d244b642bb835e0aec17182670cfe274490c88ab11122e941a48998835f486445491ab004a06bc42e8c191cd6165400e85db182506be90c88ab0576099c352854f05ca0eec0d742e5974a2e8c35c8276835f1a941a786f5035e1abc66b87b51a390b8e13082bb804a21cc43b921f06e2386c9ba8cd6855b00542db429d8e824064156866684e301b487f82072259095e60d850d0199090623c850a847f25c423b894f0d1243ac21786ab08e616da11ecb911e222eda11bc267120a32d2118cc37177e3ae46df4119996a046210bc38b0709075e082921511c906c613e811c8347161c78640cb88a2116433840398072032a038c5b700e213120cfc5cd16a905f62f181a281c3038489141079a2216a42ca90570456) (ReplayFast.packedGroup 6 0x10c00180251e1221746778fbd01d70984086405b8e660ffc86f804526b61dac0d4839e80872724001805b1b9a010c2df8dc0808733cc00180f7194203fc69d80eb17820fc402140eb81d633ca07fccf301ee32841ff836b00b6373435280030ef246f46e5861101fe2f0480a8821078a3a0c61c40ff8ef21a941f28765012a3fd41a9928f057e087c164907281ef0eec6798d3b07ee000c07b8bc1001e010a07bc04319e634ec1338fc31b95016e02d8dc108ee000c02d8dc113920fa402d8dc10d52490202dc00300b633cc5e080eb804a30e41b281ac80b706ec6e54043804a30e200bc04301fd000e0c885a90006016c0c885a7002d016e3a788b5032203ac00180f7021e297c4fe852f00b5043e2d4819081ef06440128003048903562d481948007064400180f6818b326403d8c9e8007000c0d780eb018a34ec10380d502260d4467940c5800603540898727018a28140c8872701d634cc4a78d390de2098486184770d5234d42258d36818b1c9c00180d5022603ac3a79225115622cc43b8783243e129c337879b0222254c13480c5040e330a062c16b02ca031422f84a0818b1ebc3f080c5036e07740cc40d5804a2fc4012800301d6300c0d78c390e4e1d3445a86db15a5000e0c885950322000c2f881af16761c9c012874d115621dc56580d508562ccc75b845f04c609a457a922509ba043c20f4003835e06d45918b3b166a03541c98487032217c4393874d1162162c455921f004a2b2c0018b33041219441938249052e12fc3fb40038322253c59c8003166d03560128acb031e03520dac595032106be2d3819181d6270c0d785cf15ea06d459d819115c2166459186c3079e27f20c8c1af0b9e06440dac1af0b9e17d457a41af804a10ec07583dd1a622cc41fb85df092a1d3c54285af1b7506461e18b3a829b2ef475c8dbc81d70eec07540f78b4a0072075c0f7029a0f340128dcb01d6203c2328346829b0354012814d032225cc74a419195c2173c64b414d81aa00940a68acb031f25cc570414d8e4e00940a68be118ba40f42d48a3e829b035401289730b2a30845f8901d0489035606a80251862326459986e102262a1c2e785a91b6503de1e6814d01ee373406a8dbe81ef05340c780d501ee434c6d940f781ee063c0a680d519322ccc37081130b522a1a0c7c14d01ee0f3459d8ca11b8206bc0c783cb00da33cc08983ff04b20b540c882c707b506be1e68bc119420d8c0d6cf211b95063e1e68e9a829b0f340a68dcd129e3a6a0a6c0f7029a25cc64f414d81ee253c11c826481ef00941e68c37187203546188025129e3a52076cd8d00f6364a071ce051a0503666e78149178901a63a78591096d019e68886b31a1d014635c805080c737743598dde80a31ad46f140458e620ffc3ec401d80a2169c15d801c8087042c0eb401d80a20f3400e89071a2d0076028806900c6007458c802507ce1ef40d7401d80d20144031802507ce010c076889f243e007465a861500890076034805100c600941f3801d03fe487c40f8d8317420fac12383dc803b018c03483fd0086014420b882d105e487c3c5802507ce0d8c65a886123c60984147801d0b320e1c022401d80a2360c5d080410b5e036400e406380d20dbc0da821111a617640a6801c80bf08444694043808635cc6428051029a00742d781b51c523352021c04300c6009415d8bde8087010c031802517dd010e0318051008601ec227852711921b6c4c2818e80870ffc1b5806300be1cbc02880450086053400e80250b5e2d7c0da80b702761abc1cf8fc51be9010e30783ff0e5e113c35a85270806019c07188c1052642c4339843d01ee010c8f5414d8b320142031c05f00a205340d681d500f601142d781b50992183c1ff83630e5e302c35b813b102a1e740ba921f103e42c446485e1196a23343eb85611bea098c19186b900c507560a681ad07fe113c29388c30f1601442cc801d181606ba0d6c05f16fe06b40a641af8b5e06d20d6c051035a169c4bf41ad835a113c35a83930c8a03b40d781d502a201120eac3eb06c638fc339826108ba118407941af87d603b40288837010e0f3458b8eea835b014434785af079a02dc0da8cbf0d5e3dac76e8664829b0144106805f029a113c0d680510e5e0f0c2d783cd016e06d46358b170d5e26746fa849503fe230456e83eb045906b618a8050829b017c02881ad16fe2dc40a68b8d156203b402881af0ad5053602f81ad16fe0fdc0a641af80a21d740d783bf171906b635a86d30c8a03b402881ad03aa0fac3b280871dd60f0c02883cd162d07560ea85a700a107564e69112835b01443b98775035a262400a801d12fe264435a872f03aa267458c85f91d7506b602887750ec206b20d7c6b50e5e06ba0d6c151008a06ec68e83d519ad053635a8f1c80bf053402f8051035a18b41b2820c829b009411b844f0d6a1cbc0288bef1c96166400e814d1e0a169c21d414d9182222434e814c846f017c028802507862f7c11b836518b108de02883c3004a0f3463582f100f6011429e8bdf06fe20248d585990b4e00746408f010569017e11b805f008a009402883cd1e2a2ffa11bc02500be011430782370d820ff435f405f8e5e014403d844f0d6a1934028807b089e0de43ce88c90a4e017c65f437980a2063c02f836f036a13241b18393162e))) (q (ReplayFast.packedGroup 6 0x5243a788b50db622c43cc8de30c623742021c6830d4a1aa42d5802502ce028c1dd80a10086030442e85430ba103061b280c10c5a3792060c3650a863c846f340438d4a343c68886b1008502866a580a11aa9028e35685ab01460eec5cd40a38d5a16ac34181670726165c85787350b4a2f2c0128b6b0d520d042368411014616b40368b8b242220b42c4882a81471ab42d585b48143303c79083651995010e35485a5006e028444b8043042216b403640439baa129c21d40338066054a01ec5cb00fd002e3a380a31c42002a006d03b2009002607b80ed0182010c01280091896035c085800d08ee1aa4130827d12e21c9c3a488ab116222a490f8799235605f41c2885d049a00f417a40f7801203b40c080d681db002435582c70183002408680090e8e010c012801d0182174431e897318cd030600680ed01821acc07f885c81db1c9c3a488b10f3222ac90f802f01da03dc36a40ff92e63aba07bc10b0a7201fa076c00d0183086c198404380121a247ea80090d1206f40184009801a03b402180c10796002490c80f70b2a22a48fe80030b9a03fc5938f7b140103fe02180c1079603b40049219115603dc370810b000622a48fe8595103e1d1c1f2822b0396061c9ad8ce11ef6002a07bc00916ee44e41f2822b195a03fc63040ed80123a4c00192191156172c40f83dd1ad24d6a075cf61045606e2060c0eb001203041e280ed243200a4455921f0a3903b600480c10052328c90c88a92356166c1ee88df21bd03ae0218009069644f413092191156487c18d40d5808216da060c0c1018b08ac3bd83e30d5a080c81f809518fe3fac9a58edf023d030602180c10006031490c86e11156044c40f865d01a9031602180c10d5a000c0bc8291001231840c692ef0f7503060048ae516920d8c90c88ab115246ac40f872715f2000c71390df07fe251434a85c680870f1402180090506311a056c5cd0005010e1e2800900862f945b2885d243222ac40f901517e9010e1e2804300bf00a421d4043878a1de40048be506a603342248bf48053172c001c0290b5e03ac021800300be31bc52f8d23004a300c1b180290b4e010c001805f18de34c42f48cc280bf0f340144003804a030401480ad000630c403d8c3700be169c1dc405f815a03ac0218be1014617c40624003804a02b4001804317c1000e001805f015a009461b8b6110ba2fc41b586868007017c0568003004a30dc0dd885c818b0ff40568c21185e0e5a05cc6b310b9017e062815b00be1ccc014868f1bf61abc326405f805202b420880250172166402f40c5815a0304325405f8be202b401280a3185e017a056c0ad018316bc01440ad81ee03b406280c1015a084401483630e660ff409490b70912098414785991b1a16ac1c340f781da031401487ab022103b606080ad042203b407b40c581ee030406280ad042203b6133902f025200a41e18c5c818b0304056821101ee0bc401480c506c60ff44938489105616648d5816d0af603b2062c0c1008602b41088029018a326c35a80a0815b00a402180ad0b4e325a056c119005202b46d9807b1b7239046db4119815a03dc060826706f600a400181a507ba0c2c1b288092356204c99083c300b6325a088c043193103de07b80030082010c0608119042204441308129191604e462e412986c60ff44064111800602b408c80f707d603042088129191617b408581108253046406082110bb204e44698c5c823303dc05680c10822000c6c58043192e05dc1b1891d102a1e2c90f882f11f5044604a81e9227903de0568411176e08f40758bab02722e02075c599005103060608a13151603ac13381e481d72a2c0148043150e28fc03d8e411519030600183eb018102b62d3802880870f0c014c043005203dc75c80ad004a2fc2056c043005203dc0a480ad0e9e22ac43b895508ba2224075819312b903de0758003040a00a4056811105b6010c07b8d33004a1f8c618411181d6000c4ba85bf19d500a60018119025200a40a88cea8053000c08c80430e9e22ac90f80eb022204a4012804301d603dc6188c03129e17d401441298006046405680430e9e22ac44488770e4e179a08ccb8101ee2e447028042815b04a408c8043029a02b2094c0eb000627142df411981ee009469b800307d633bc1ea885c82234dd409482d681d7000c0758151023203ac021874f1156222443b8003004a217408882951861046600180eb00861d3c455888910ee1c9c08c8dc90bce36fa08cc04301ee000c075874f116a1b6c45887991156487c43b8119198605ac00c8dbc82d73c2402141198086000c08c80ea82cb207c90f810fa6ea0b5c13081d881d7043c0b280eb02d62ef4021874f115621dc5dc895508ba184490f88a91d862e0439388be82d7010c75c8f091b7903ae075810f00861d3c455921f02ca4dd47848cee81d703ac0014165821e0d84021411186e230c2087c10f004a30da087c04306f608c400180eb00861d3c455921f26ea33c2079c53501e6430411340f7804a03dc0878c3119d604440218003023348640cb8fbd1156042c130881f0209044607b810f177203dc0878ceb008636f490c88ab103e40541dd8c98821f1ba402140ffa43222ac40f819717d2262a07bc0f70086000c90c88ab243e043413083bb023103de00180f7004a250c2df8c3681ef) (q (ReplayFast.packedGroup 6 0x47623e82d505ce20fc0c68b2b090e2d3416882b0823300cc00e805d0e9e22c42b186ad1eaa00b425c85331cb903fe07f8131006604461e080d081ff01743568f5511d903de81b800080d7227411183eb012a073c356806b044a3fac412401984c244f41a7834b1a1a006466440d982621d3c4558877004a0dc4130888910ba0174308895508ba184c37480030e9e22a48d585cd002a03dc562405d8dd2009402e80d91d720a0c10040fda1ca397c079c5bd00050176079805d00522e4a02ec0f3004a2d745be874f01b222a45cc80030b2a01740768611172d03ce06c874f116a1b6c9ca8b891e122e1a076c72b07e5036606c80ed01e617c40a480fd0bea2aba07ec0d90b9e03b2079c0d901da17c40a482de81b321cc352802501b20524253854f10ba09dc35781fc81b300cc00e86a5069221cc43b80d90b52153c74c80fd08ba07bc49e839b03ee071c60d8f5523a90366012834901b22d6c0798b5c81b3189c00185cb07ba269c06c40fd92aa3afa079c5f5050103061fb80c081db03b43a788ab115246ac07e80f304ce207c00191370b9a0d94557830d200103f6012874f115246ac07e80030b9a165407b40fd815a2b1207bcac3173e2b22079c02503bd03b63a788ab243e052455b8b9307ba22d436d881f004a049421d40c18452271c91640b580660022051c169058a028c00291e10066007405a84f109e6138205ac759069607b41f28435000a1d6c0628021062e20f40ce867d01e5028e2108095065501166828ea5016a03b40608cb107fe352c11583e501460d9411688150b5201b402285951b4d03b60568b4a816b028c00184111a0a198c1b280ed1b4e0fd4398876d1182207c05a8fc881db165475240d7818a26e404840d5806616da060c3bb1a9502d613c8d4b07ee17345a5800f01470094624409180660352044ccbb07fe343a038c00307be0b0a025c0030096172c038405d80ba349c0128c0101122e3c1338cc106ca21f46954089811201746938d250b9e2c140dd8d2a8113169c025405d80960174038c5a71a49017668a8137009700946008d2f0096017469380710c2234aa038cd2f0e4e0094600874f11560174693921f10ee01c41be926f1d8611744aa8d2a80e334bc0128c010e9e22ac90f808880bb34bc3a788ab243e0094600807100ba297408e8261042d01c6697805d14ba261c03880911a4d01c669780711156207c90f802518023ae45c7810f198102460938f55023a18dc10540718e9e34ba02ec05d1a4e1d1c038405d8e9e22ac90f805d130e0094600846304c20e1423b810b07d24014105407180e2053a044d375198101c6697805d1d721d3c5c788ab0e4e330471080251802098440f921f04e5017658280251802044c025c197198100ce2d580328087361464740338066165c00180430b4a012c012805d1d920e243a488ab243e02d406b405d8066169402581310086157a025c05d0087169423881590066165c00180430b960f74654831f1b3d010e0989219115247f42e58d971ef6328a01ec3a303b500de7bf90dd02c2420a019c5ad0b4a00cc08580430e9e22ac90f8025007a000a019c46d0ae615a4390871d0e3200940198c4b006e23b4001903700860eec2d280d700961d3c455921f0b561df43b285cb014601c445683052045012e23680370a9a022434880c1012211b401b86910182009401981230a9a165c30f856f009621bc07681bf069e1bec49480fd22120b1411940ed8d22165c2d5823f02460094239934d1d460ca415482d281831c643ac809b031615ca048c57323c21c4c39082331e2e0952019c5a50b2e11b401b80430e9e22ac40f921f005240dc012843b00fe0c2c1ee810b04c215cc7aa81050e261c7439088ed01220004150825f05d6495405d8033076901c6012846d0b2e01fc185810b04c200040388093108102d6085803c8147000c2e5855f027e196a050c0250b960cf45e54085985a044c59740438b5a010c2d285ab1d35010e2d5846d0b2e16941dd80430a9a1a4404491e109b23a7400184db0d220b2c2a392a1092e059c2e58e6f1bb5010e2d285ab0efa01b42368037206e165c00185e51d3a010c0488085108a02842b980010ab61c4c38c871d0542079c051808712721a0c26082aa814702d485e904f2202172c0ae8f4d1b3d02862d285ab0efa165c2f28e9d006e010c0e38765065e135c165916a810b00dc2d584971eaa021c85e81c70685010e2d585971d3a179401b846d137e23b424b84d3112900de2d585a5006e1aa475280370b56000c01286ad0b4a172c5e5843b04ce0b9201bc0430d521694352846d0e9e22c43cc80370e820aa40428149014215cc001871d0b9619a42fb8dd2814316940428149004a1d3c455921f0d52042c0018e970b961152042c6ad0b4a00943a788a911561aa42368597010a000c2e5843b17862eb41ee8611167d00de35680250d52028435685a50d4a1aa42d5802508da165c1dd803680870eec02186a50d5a16942cb86830b560094354846d006e0286050885d17a62f344d38b868143165c35486ad0d4a16943a788a92356028406980d91c222f52050c02906e62f2201bc74f115222ac0a4826b006e35146038d470c2e16246634037829209ac3a788b50db622c43cc88a91156028401b80d90c62377a01bc617006e17442c48d028143) (ReplayFast.packedGroup 6 0x13e3a78e3d1151008e01986ad000e02d4095845300121d842308759003e007400987470ae2008c349804f00fe0ab430487b70bfe018c279831907c201442c140639c8e04f4289874f115247f41c9800700260554001805507521c340b1880b075a3eac7b48f771e9e033c3fe405595363f3453e404f8e8e00cc23c80d900e616a43be4023806602d400387610eb204ac3a3809908710026003876108c21d6405a803302561ab4012802305520024199814501ea084c03885211eaa133c2ac4009816a001c3b08461006604ac356804f004e1d843ac8033003a1edc004404f816a00cc1ec8f55022223b2011c01f0046009e05a8007006604ac045402380661ab400380b50256114c3b08759003a004c3a38099010e014434987b70c05007e05a8007006604ac00e86ad0e8e06c42ee805308ee07ac14482e321960f5c3b083010ade11843db801f0013027c1ab4007800e0fac3568095001211d416083188013034c00383eb0d5a046c013847900660024077913d01b60b3404d4009800e018c013903f00120bbc2b6825a801300cc004802708f2119c03c85a301a6001c08d809507d6010403180bb054a0cd41da86090791001e0698063004e119c23c80330012008c2d185a9009e0bb40a082eb24aa097405d80bf12960ed44ac8006809f009c06985950b5201d405d80d908ce02fc53580550d4a218c0fe85ef009d01d60198009004e11e423380230b46039c06980630e9e22ac90f805500ea4dd416b8261021602943d0850b0162027439140b181a61ddc352802708ce03643ae819b097609b4535809b059a25f204ec0ff004e119c011809d0c4902963bb86a505420f4c12f871703fa093c803821c80eb153c07f80d9004a004c0608c0680ab039c07f80d9002601545e68b950bd62f3a02ac0ff01be008c07380ff0e9e22ac44480d9002638146a3869d013a3512011c0e701a6009c23c80ff00661d3c45a86db1156487c06c80250026008c03c8075014a02c44c68949125e16a4485805506be01cc16b88e9054e0bca073c0ff002625ec07f80131a02034c019874f1162162c00e809d19fe0a642ca8ce0813b03fc013847900c6034c019800908ce168c00182a90e9e22a406c85951c7a0272069c00301fe004c06c874f116a1b6c2e59133272a34f2031c0d300c607f403186a50e1e218c01980090e82009c23386af049e248c027c54f0eee030c48586a51836087402780bf022d034e01980090e86022e3a3843880c700cc0048743004e119c0e0874101fe1d3c45a86db0726007406c80130e8e1a4c043807f00a246641d783ab076215c489a917d2152414419280e703c6018c0e184871a4e29f48f8932680c700cc00487410e86034c2bc808280a30144031407f80660f0400440278e9e22ac90f80270b36009414f810b0b2a022c03f80d901fe004c45a86db020a065c77b8cc6820b03fc06c80250026301c2fa8bf4804f009c00180ff002603643a788a9235622ac40f81050b960f7407e8d3c80e31f3c376811105a5009e2d480330012007408780710eee1a942a781ef127a0e6c3408e9901a2071c0e283330002027c2b982571836009c15083750e260e3a038c11901fe00cc00e801300121d3c45480d9004a0474603804b198e065c0858573000601c438987211f4a351208ec74f116a1b6c20a83f70e9e22c43cc86d701fe004c3598d00823303fc06f410f81fe1d3c45887990026278448585330dbe276a082c0ff0e9e22a48d580d9004a004c6038c25173e2fd207fc10d01ef0b1c35540ed8026009468181970401038e009874f115622240128313032e080442e892b1889037e06c801301c6352206cc3bb0169028e90c88b10f323bf47848b4c813b004c6938e0519c10176100835515fd011e00980de805709fc391401981460bfa009c0d902621d3c455921f0026207c02e810f00321d3c45588770c56117406c88a90e4e162200cc0030b9a1d3c45491ab1156207c30883bb01fa2c3a009c013000600cc00e80d902621d3c45a86db115247f445887991156222490f8877072601741788015003200ac08581a10cde09a4131804712aa117c22e85cd07023b0c579836905c2127c2dd85c30fee48744ec829b15f612b41548f48808f03643a788ab00ba22c43cc88b50db600640d5402b80ba1d3c45588b10f3222d436d80d90032000c43b80f701b23d5402e81310e9e22ac4588799116a1b6c00c88a90d5a15cc81b88ed0e261c842b48093005a005400185cd15e60a8471e40198d5a0fac04a80191eaa0274476802708ba047c1308994803302541f5921f10ee1ab4085866f04c2047c01588ed08ba255400c4013806603643a788ab00ba1ab4009810b008e19bc13080ed07d6049c06d40ed80ba1d3c455921f01b2004c08582d7000600cc1bd887701da03de22e895511d503b60bf804998961ab406888ec80270124009802700c200cc00e80d90e9e22c42b188ab10ee017435680f708ba12e40c18955132a14cc44e826101da03442d48e6c81db1ab4281883d05960c42024c061000600cc00e80d902621d3c4588563115621dc02e80ff08ba01244aa89950232005425a802b00460364019801d026201740768ce5090e341c0a3902b054623aa076c2a106ea09843a788ab103e487c454810505ae047412f860d01da2cac08983c11501)))) (q (q (ReplayFast.packedGroup 6 0x2ec2ca8033003a0364018800a805f031c043802e8063000c2e680df0886008a017c6932331003635480bb006611dc2ca897108a616a4012800d00620b1c320802f0e2e0b4404b84770d5200cc00e80bb0b2a05e402986050bfe061402c80ef019100c623b86a90c86073401840838e66120a02ec17300b902062e5806880ff0d941b1805080330eec00c83c507c623641a987790d4e01fc04c83cb0102226c3c284211bfd0206002897d18963fa203fc01901750116022807580ea01e601483dc80eb01040b7805b8876144405840458032004e01480a48017011400583eb0026020c012885d07aa016a022c033003a004c0418045010201d403f853900b60fdc78f40758b2a01d4009808300b601865fc85db0005011600580610026020c03c85bf0002000c02d83f70b9601fc2ca80750e62176c3b688c1004a487c47c885c8003000402240a180020282033c00100cd0216000808481fb000419b40fb8002041a07cc0011fc103d6000817a81df0004138406d800201b2076c0010a6d039e00083b681c700042da40e1800213d206fc0012259036e000850081b300040b340d780023fb2069c0011ee5033e000900a818f000485e40c180023f7a05dc0011d3502e60008996816b000467340b1800230b2057c001199502960008d42814700046ab409f80022d5a04ec001157d024e0008c0e811700045fe408980022fb2041c0011aa902060008dec80ff00046ed4079800227a203ac0011b5d01c60008c7a80df00045ed406980022f2a031c001173501860008bd880bb0004654405b8002343a02bc001171501560008d1080a30004634404f80022602024c0011625011e0008b00807b00045da403980022daa013c00115ad008e0008b2e803f000457640138002000c0cf80d7000600040cf800100260eec0444013803e08ac009401f802600041f281a5004a21745ec801f008a099c68783650be208b49ba9323102a2304404932107960eec0368cbb00b616f4909401f8002343c012885d0016004c115894f1bda0eec65d80890e660f941b2822d102a217c460839d0af617cc14781670d5e186c33c866b1f5a11f46d7801b8afa000a009c0010052376a005c00104e900260008bdb0d662f62003c0b90ba10006005800114160022000c2c700260094000800b000e03641f682ce8027004c00d80070abd006e3a788ab243e002c35186892052098400380d9004a00cc4b88477085e00c43f8801d046a042c162848d070a26aa005c003001225c43a788ab243e001c01285cd00ba000c2e68007014500263a788a9235622ac40f800701b200940098003135e173443480fd15f100060198007016a04ac004827d003e09ec0128c4b0d5a000472e85a30566002c0e08062801700cc00380b50256002413e801f0496002c30485ff04f6009462586ad000239742d182c7058a0acc00e81b31c8e15c4001801b0e82011a00dc2c500261d3c45491fd01b201541a685db015d002e05a800904f60094003801f18961ab40008e5d0b4609bc2858033058e00ec095824b23620c3c28385030ae2006c3058529000e445c2f781f909950006004827d058e00cc00380b50256007c1598025189609ec13786ad042600043a0803d00c5000601980b5049617f406c800701020094625821300260b1c162801d04c21d3c45885631156487c13580390b46002c0118001050a042c00183850bb63092011c2c5058e0acc05a874f115203640098571069a1c3405783b10045007e2d480268013007c05a874f1162158c00380330256007435680130e8e01c401c800900de11e404982ad0a0e14140f7853309b60124030806900061734496404988f2015c08580e2807340dc4d88e5d072a275a004c0b50066007c03880090d5a1d1c03f82ad00ea013c024869300f2020c0f8809b23620bf418484b30072140c00d908f0c1500e622e874700661a4c3a788b10ac6007400380d9002614cc04084b900a2414488180391fdd020e3a3801f00e200cc024869300ea02d403f82ad00260024169818300e6154430585d300a2020a03cc747003e01c401980490d2602d4003807f055a002406c833b097a1b3a024c04f016a0094003807f1896168c3a38033055a1ab4095807108a600241a786f5013a022c0248078813b00cc3568747016a0ab403886f50d5e002406c881b2362020c2e9801b1835022e35684f305f60c4203cc54f006600742b9893d09c21c4c78b404f816a1d1c019807f055a1ab4003812b00e2007c00e8571009e1a4c1a7854f03de03441ab404f806601fc2b886ad009e034478c8506809f01fc0198075004a001c09980fb01f2007c2b880b51896168c3a382ad00e204ac00e86ad01b2004c16984a9067e16c41f783ab0006031c0278d2680eb02d43a3803300fe0ab403882b900ea02d4152801f0d5a00cc00380d90e8e1a4c37a83390da101d615e807f057200940038c4b016a0a842858071003e026c31280e080e3007c05a8007004a01d403880790b460f046254079816a01c438f87210e9e007c01989d105521d044588799000e04ac3568479012641c40a28507021619c429980ed0d5e1b7203ac013000e2452038c0b50066001c095801f0e820aa403140239c7a000a004c0230012119c23c80b51c2e00cc00f82a90e82168c003812b00c7000c023c007008e) (q (ReplayFast.packedGroup 6 0x107c26e82151c7a1abc03386551bf500e60188078806f3f0c0054031805e0064000826706ca028a017c007000a018c02b802780c200f200cc019004a008c01c4019804a00041788019000a02c4045800701260fdc019809f00f603640058697003f19fc80440198116001c049800500b50056003802501260fdc0454007800e0f2c00280d48013009401140058b3200dc2ca859b0b3200340028599002a0b1c01d8009025e0042004c0250b3616640028027000200cc00a8565051a094c128801908ba0a7c30f8009006200bc03f8f210015002622e80050066002416282c7065a3eac2c2808923290066013859900020054014805c800b166401b85990066001400c8015004e009402f8007006200bc0008565003e11742b9810b1d021844005403180de020c034402f8876020c2e840078b52001a00fc05d0106007a00cc59b0b32009401380870ef2001429980150aca0d6435281430e02006433f800d07ca3fc4127831d081d00663bc8019085210843f28049005e023c10f402f8fca012416e4005804a166400680310b3200cc00a85650b3622f4032805f005e002402384f909da01043df828b000a10c48dd404187ca0862004c0270b3200bc0208033002a165414f90c102160484004808d0ab2000c04b80a101b10026000850509b6002c30880e9001100be02080270066166400a84f709f613bc2ca829f0016430426a812100e61efc05f85210a4a025c175869300ee00ba039c033218246bc4a6405f802a166c02f40658d4a154c039806510920042032c09b0de60192018c59b0b3200342cc8025004e010404383e50066005403680010aca026488c8ea105a2090c7b3809d221e036c018807f014721f4005409d87ca108486680f102c241b204cc8bd011e026404780e707ca000444d8073065a002c121878901a502668bc82cd2299023e07380db07fe03f2043c01500bf1664008405d88760174034403780820032013c03701ee1664086800c802b16640138015025a003200ac027002a11ec14f4027802a26dc01381210019009e2cd8015004a03fc0994015804a16642ca8001004e042c0058611002a0eec2cd806d00be3a0403480631c62015a042c00b0072022c04980c10d821982013c0270b3215942b9845d0b2a00a4000843b11ee0f72013c599002a165403485650ae611742cd806d0002002c30880270776018c908895f105900de2cc800c803f17440698e6100a9003e02a80ed004a028c00785d0801301bc74085d0800f027401b8e1307de001c82b853307760f9411580090b4e1dec005801f01f608bc2a581d100ca074c000878901ce124200fc007146100262d380c50019001e1dd85d3006e00942d3801f0ef602741f280c51c26002c1f781fb0826090c0e98001010a002400385c100cd02160058f290ede035c460921f00fe0e0201bc5950b4e00340478221017a021c1a58359004a169c036801f0be206941f2800b205a3ff41dd82b9059a0b2c7b781030cd6026c27480010c2200cc1b68437010a00dc06b807f0702203c404858f2356137c34d87690a2a17140d34085800e00241338084811f0d142d380990a8a023c04385a701320624298852d05720b34335409f806200e204cc5c90019021e04386a90b4e02647b0800c81331c5c19040878b4e03641ac80250002183c2ca80990ba2021c05888990f4a0c0c2d2807a81330d2c1ac80250b4e007c04c880f17760b5c02b40998aaa1e644498efd01a5023e82b800c810f3bf42e840858016001c004863500cd01de323808909cd007e00f86010139007e04f85a5004a169c08585950ef60f2c03680770c160eec04281010bf6068c0ab80030ae602a405e845d013205c4435804701ea000400f8030810b1dec03b860b0a66169c08583cb00da16940128595011e15cc38987190e3a1c840018ccf014a033c042808705a20af43368e3301b102962b9877b0c161c6481084fb2375023e03b877b0b4e182c023800c810b176c04240878166021c7a1815d1eb9021e085808902c6057a03bc3cb0b2a01dc1dd873c80ef1dec08583cb0b4e01b42fe85a50b2a02942b987130e321c8425780ab00ee02b40af8087011e3d62056c16302ba3cec0478f3c81571dec2d2810b014a15cc38c85950e421c4c25783cb0b4e01b42fe82d10156057484c90a5011e428a055d0fd21ea023c87d40a582160f2c2d385a5014a0344810800c814b0f2c2d3806d013a03ac16c815d055d027e115809d8b4e003200fc11302e6007a04cc4ed0f51025e39f85650a4614842cd8eb4803b11fc00e408f89560072044c4ad0039021e258801c810714e400e407b890e007202cc07b047d0126019808e808f08ac06e40238092174400c809301160fdc02386af0d4e003401187590006172c21d80410a9e025406680b110221b8c212920e808f01242e880190126011c000802908761ddc04583f7001a030c775800b0a120b542a784750dca07ca011c2f100460032029c7b70a6901260058047000206ec006404782a20032018c0070016022c20c80890116002c2e880310776024a018ce4b07ee1c1414340278776038a011c03901860112006c0ad001a027c0298031017619fc1ed80e0801b003400080ad008e014c011800b004a009c1b28f21013a1ab439880830156007c1fb83bb0091014e2ca80ba8063) (ReplayFast.packedGroup 5 0x1400f88c10036487c6c18a10803f0034007801f0c220d8c39982e91fae13942dc8002803f00146498a811b360ff400d90390005007640f80f321c9006e1b188c11186232490f878b0db60e042028860801300240f04001816e000200cc0090095005e0048408802b002453040138eae0002008c00918e1003e2d78000801b169c000400b87860002004c3cd0001001e00280588003003407f800d0002003c00440018016004400780150002001c00280250162021406b809f0e62036400f85a08023003c00980250022001c00280930162022c21d80d7215a176446088c3103e1e4c4ec8fc88027008c1e38090801f001c00b801306f600040058019008a06ec0074019800201e400189bb0101005e00c801700260014013800104ce00da00cc0170b5200cc008805700361a943bb854f00323a6427f81ef006a136c1ad876503ce071c60d84570ae5006e000805500ce029a00cc001002e015c1bd80fd003201f42b6835d100a0be200cc001002e0dec02b80fd002600640ff856d06ba20bc20d40198a9e1a942818005183615c40fa81c8802f00cc0088001000a1ab404a8145002e006c00c80308037025400081ef0061005e009800106ca005c13080a28033030c183823b1ff1004e0088007000a012c0578013000e02bc1b2800500960044000806304ce0dfc40491fd0035004e0b2885f003500460068019003a00441bd8075000e004a008c02f0022003400e83eb003211f40038005006605943568095023605bc40a885f118201b405c804b1c6a1cc403d80710eda03641f78021000615742bf813500561c6412080528057003423e801d07d61ab404a80210e8222f401c87a1005a00fc0a38571093200ac2a782b7053900e6006800502420ddc0268108805f004400e8007001a006400280030bb605bc0254011802200bc00280b501b200cc03d4011801a001c0578005003a00640288011024e00e407c8f2704c201aa01cc00d02360072008c007002100c602a81bb001500be3a0800d009e001c057801d07d600641bd847d000a1ab404a80750042047c154827b0056083c28585a3005a15c40a581cf09860132015c0950ace119c310845b019607bc17b402185560b34010401d803211f40008005005e00c405a803300f6036400e871d000600ac25388c0803b00c400c8001005e099c00280b5006601ec06c847d06ba007446180030057001c0578005016a099c2ed82151e4e1abc2498050803b0004006802f0032099c1ae88c3006222f40198005016a00e42d4806d0be201ec06c801d009e069438b871f0e22051c015800b01ca11743c38e4f1b8601fc1b3811510ea))) (q (ReplayFast.packedGroup 2 0x5d409d800f0029007603083dc800f003c002800d003d00060028007001a003c00086af003a0ff43ff801b003f00a453d401d869e00040028c8d0b9e0afc56f4007801e00340038005003a28f46468043042240bc62d401d801a003c003800507fa007c53e8d9700364844174882d003a338200fc3fd001e) (q (ReplayFast.packedGroup 1 0x6400680010875001e002800300323234399802508763674003801b111a366a001c00d07f6003400780170026000c2ed917a801f174c7e0801d0022) (ReplayFast.packedGroup 0 0x1600a4000800d00110006000800d000d000600280250006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41488 : (runProg 6 (evenMask 217) (s41488,get4 s41488 0) p41488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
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
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h24 h28 h30 h46 h52 h63 h64 h84 h92 h93 h102 h106 h108 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s41488 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,Z7056,(R u1 Z5 1)⟩,⟨Z759,Z4745,Z759,Z759⟩,⟨(R u63 Z1568 63),Z5343,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u108 Z2487 108),Z5996,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R Z268 u5 5),Z3786,Z7235,(R Z268 u5 5)⟩,⟨(R u84 Z905 84),(R Z4872 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1768,Z5447,Z1768,Z1768⟩,⟨(R u84 Z2701 84),(R Z6308 u24 24),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z424 65),Z4064,Z7487,(R u65 Z424 65)⟩,⟨Z1108,(R Z4977 u93 93),Z1108,Z1108⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5573 u93 93) u117 117),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2930,Z6664,Z2930,Z2930⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R Z4416 u93 93),Z7800,(R u108 (R u92 Z588 92) 108)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5227 u93 93) u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),(R Z5698 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3318,(R Z6830 u24 24),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R Z7105 u52 52),(R u65 Z28 65)⟩,⟨Z794,(R Z4785 u93 93),Z794,Z794⟩,⟨(R u92 Z1638 92),(R Z5382 u109 109),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 Z2547 121),Z6068,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3833,Z7275,(R u7 Z316 7)⟩,⟨(R u84 Z945 84),Z4892,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1814,(R Z5486 u109 109),Z1814,Z1814⟩,⟨(R (R Z2744 u54 54) u61 61),Z6384,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u106 Z473 106),Z4196,(R Z7581 u24 24),(R u106 Z473 106)⟩,⟨(R u7 Z1143 7),Z5000,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z5596,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z6732,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4494,(R Z7852 u52 52),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1365 u28 28),Z5251,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2275 108),Z5802,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3351,Z6866,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,Z7155,(R u1 Z44 1)⟩,⟨(R u1 Z817 1),Z4806,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),Z5400,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2611 u122 122),Z6152,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z3882,(R Z7346 u24 24),(R u71 Z333 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4937,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u108 Z1849 108),(R Z5512 u93 93),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u63 Z2842 63),Z6464,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4282 u109 109),(R Z7658 u52 52),(R Z514 u3 3)⟩,⟨Z1210,(R Z5038 u117 117),Z1210,Z1210⟩,⟨(R Z2054 u38 38),(R Z5634 u117 117),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z3059 121),Z6759,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z686,(R Z4632 u109 109),Z686,Z686⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5290 u109 109),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u46 Z2302 46),(R Z5826 u109 109),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3390,Z6904,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z7194,Z141⟩,⟨Z864,Z4831,Z864,Z864⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5425 u93 93),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2656,Z6236,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z369 71),(R Z4018 u109 109),(R Z7437 u24 24),(R u71 Z369 71)⟩,⟨(R Z1044 u5 5),(R Z4958 u109 109),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R (R Z1893 u5 5) u38 38),(R Z5553 u93 93),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨Z2905,Z6576,Z2905,Z2905⟩⟩,⟨⟨Z551,Z4342,(R Z7715 u24 24),Z551⟩,⟨Z1235,(R Z5200 u109 109),Z1235,Z1235⟩,⟨(R u57 Z2099 57),(R Z5676 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3203 126),Z6793,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4702,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1539 126),(R Z5319 u109 109),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u63 Z2420 63),Z5855,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3445,(R Z6983 u24 24),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,Z7069,(R u1 Z16 1)⟩,⟨Z771,Z4768,Z771,Z771⟩,⟨(R (R Z1601 u93 93) u127 127),Z5347,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u108 Z2499 108),Z6012,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3803,(R Z7243 u24 24),(R (R Z272 u5 5) u38 38)⟩,⟨Z909,(R Z4878 u109 109),Z909,Z909⟩,⟨Z1779,Z5452,Z1779,Z1779⟩,⟨(R u84 Z2705 84),Z6328,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z436,Z4086,(R Z7514 u24 24),Z436⟩,⟨Z1116,Z4984,Z1116,Z1116⟩,⟨Z1977,(R Z5578 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6684 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z603,(R Z4438 u109 109),(R Z7810 u52 52),Z603⟩,⟨(R u92 Z1317 92),(R Z5232 u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u108 Z2220 108),Z5705,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3322,(R Z6834 u24 24),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z7120 u24 24),(R u65 Z32 65)⟩,⟨Z799,(R Z4791 u109 109),Z799,Z799⟩,⟨(R u92 Z1644 92),(R Z5386 u117 117),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2570,Z6092,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z320 71),Z3858,(R Z7292 u52 52),(R u71 Z320 71)⟩,⟨(R u84 Z952 84),Z4901,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6404,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u106 Z481 106),Z4226,Z7613,(R u106 Z481 106)⟩,⟨(R u7 Z1149 7),Z5024,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z5620,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6741,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,Z4508,Z654,Z654⟩,⟨(R u92 Z1373 92),Z5256,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5807 u117 117),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3357,Z6875,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,Z7164,(R u65 Z65 65)⟩,⟨(R u1 Z825 1),Z4811,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),Z5406,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,Z6176,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z338 7),Z3886,(R Z7381 u52 52),(R u7 Z338 7)⟩,⟨(R u84 Z1012 84),Z4943,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 Z1855 108),(R (R Z5517 u93 93) u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6484,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z519 u3 3),Z4292,Z7672,(R Z519 u3 3)⟩,⟨Z1217,(R Z5043 u117 117),Z1217,Z1217⟩,⟨Z2064,Z5640,Z2064,Z2064⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6766,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4644 u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5295,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2310,(R (R Z5832 u109 109) u117 117),Z2310,Z2310⟩,⟨Z3417,Z6916,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3752,(R Z7200 u52 52),(R Z163 u3 3)⟩,⟨Z884,Z4836,Z884,Z884⟩,⟨(R u102 Z1744 102),(R Z5429 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2661,(R Z6252 u24 24),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z392 1),Z4028,(R Z7443 u24 24),(R u1 Z392 1)⟩,⟨(R Z1072 u117 117),(R Z4962 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u102 Z1898 102),(R (R Z5559 u93 93) u109 109),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2914,(R Z6596 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4358,(R (R Z7725 u24 24) u52 52),(R (R Z571 u28 28) u44 44)⟩,⟨(R u57 Z1245 57),Z5205,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5681 u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6804 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4716 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1545 126),(R Z5323 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5864 u117 117),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3469,(R Z7014 u52 52),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z7075,(R u65 Z20 65)⟩,⟨Z777,Z4775,Z777,Z777⟩,⟨Z1606,Z5354,Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6032,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u102 Z291 102),Z3823,Z7265,(R u102 Z291 102)⟩,⟨Z928,Z4883,Z928,Z928⟩,⟨(R Z1789 u3 3),Z5476,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u84 Z2711 84),Z6348,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨Z446,Z4096,Z7541,Z446⟩,⟨Z1123,Z4988,Z1123,Z1123⟩,⟨(R u7 Z1987 7),(R Z5584 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z6712 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z618,(R Z4454 u117 117),(R Z7821 u52 52),Z618⟩,⟨(R Z1339 u122 122),(R Z5239 u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2233,(R (R Z5792 u109 109) u117 117),Z2233,Z2233⟩,⟨Z3326,Z6848,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R (R Z7126 u24 24) u52 52),(R u1 Z36 1)⟩,⟨Z805,(R Z4795 u117 117),Z805,Z805⟩,⟨(R u92 Z1651 92),(R Z5391 u109 109),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6112,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z3862,Z7300,(R u71 Z325 71)⟩,⟨(R u84 Z997 84),Z4925,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1831,Z5497,Z1831,Z1831⟩,⟨Z2826,Z6424,Z2826,Z2826⟩⟩,⟨⟨(R u106 Z486 106),Z4234,(R Z7621 u52 52),(R u106 Z486 106)⟩,⟨(R u71 Z1165 71),(R Z5029 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R Z5625 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6749,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u46 Z661 46),Z4600,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u92 Z1377 92),Z5280,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u108 Z2285 108),Z5814,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3376,Z6882,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R Z7172 u52 52),(R u65 Z69 65)⟩,⟨(R u65 Z845 65),(R Z4819 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z5412 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2637 u52 52),Z6200,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z361 71),Z3984,(R Z7412 u24 24),(R u71 Z361 71)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4947,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1860,(R Z5525 u93 93),Z1860,Z1860⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6504 u24 24),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z540,Z4302,(R Z7705 u24 24),Z540⟩,⟨Z1222,Z5049,Z1222,Z1222⟩,⟨(R u102 Z2071 102),Z5645,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6780,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R Z704 u110 110),Z4662,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u92 Z1443 92),Z5301,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z5839 u117 117),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3427,Z6925,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3762,(R Z7213 u52 52),(R u84 Z183 84)⟩,⟨(R u84 Z892 84),Z4844,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 Z1752 106),Z5436,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2665,Z6272,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z401 1),Z4038,Z7463,(R u1 Z401 1)⟩,⟨Z1076,(R Z4967 u93 93),Z1076,Z1076⟩,⟨(R u102 Z1954 102),(R (R Z5563 u93 93) u109 109),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2922,Z6620,Z2922,Z2922⟩⟩,⟨⟨(R u108 Z576 108),(R Z4386 u93 93),(R Z7774 u52 52),(R u108 Z576 108)⟩,⟨(R u121 Z1270 121),Z5210,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5687,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u126 Z3301 126),Z6811,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4735,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,(R (R Z5332 u93 93) u109 109),Z1554,Z1554⟩,⟨Z2454,Z5960,Z2454,Z2454⟩,⟨Z3488,Z7040,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R Z7084 u24 24),(R u65 Z24 65)⟩,⟨Z785,Z4779,Z785,Z785⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z5358,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z6048,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3828,(R Z7270 u52 52),(R u7 Z304 7)⟩,⟨(R (R Z940 u3 3) u20 20),Z4887,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1803,(R Z5482 u109 109),Z1803,Z1803⟩,⟨Z2738,Z6368,Z2738,Z2738⟩⟩,⟨⟨(R Z462 u42 42),(R Z4108 u117 117),(R Z7559 u52 52),(R Z462 u42 42)⟩,⟨Z1127,Z4995,Z1127,Z1127⟩,⟨(R u7 Z1995 7),Z5592,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R Z6720 u24 24),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z625 u5 5),Z4478,(R Z7832 u52 52),(R Z625 u5 5)⟩,⟨Z1358,Z5244,Z1358,Z1358⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5797,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3335,Z6860,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,Z7147,(R u1 Z40 1)⟩,⟨Z809,Z4800,Z809,Z809⟩,⟨(R u1 Z1663 1),(R Z5395 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,(R Z6128 u24 24),Z2598,Z2598⟩⟩,⟨⟨(R u71 Z329 71),Z3868,Z7325,(R u71 Z329 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4932,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5503 u117 117),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u63 Z2836 63),(R Z6444 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z497,Z4254,(R Z7635 u24 24),Z497⟩,⟨(R u71 Z1172 71),(R Z5033 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,(R Z5629 u109 109),Z2047,Z2047⟩,⟨(R u57 Z3034 57),Z6755,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z679,Z4614,Z679,Z679⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5286 u109 109),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u46 Z2296 46),(R Z5820 u109 109),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3384,(R Z6890 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3697,Z7188,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z853 65),(R Z4824 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R Z5419 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,Z6216,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z365 71),(R Z3996 u93 93),Z7420,(R u71 Z365 71)⟩,⟨Z1027,(R Z4952 u93 93),Z1027,Z1027⟩,⟨Z1867,(R Z5529 u93 93),Z1867,Z1867⟩,⟨(R (R (R Z2901 u24 24) u52 52) u54 54),(R Z6524 u24 24),(R (R (R Z2901 u24 24) u52 52) u54 54),(R (R (R Z2901 u24 24) u52 52) u54 54)⟩⟩,⟨⟨Z545,(R Z4316 u93 93),(R (R Z7710 u24 24) u52 52),Z545⟩,⟨(R u84 Z1226 84),Z5193,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2081,(R Z5672 u109 109),Z2081,Z2081⟩,⟨(R u126 Z3195 126),Z6786,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4682,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5308 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 Z2407 63),(R Z5847 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3437,(R Z6944 u52 52),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3778,Z7222,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z901 84),(R Z4868 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5440,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u84 Z2696 84),Z6292,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z415 65),Z4056,Z7471,(R u65 Z415 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z4973 u93 93),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u102 Z1963 102),(R (R Z5568 u93 93) u117 117),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2926,Z6644,Z2926,Z2926⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R Z4396 u93 93),(R Z7789 u52 52),(R u108 (R u92 Z582 92) 108)⟩,⟨(R Z1282 u93 93),(R Z5218 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2207,Z5691,Z2207,Z2207⟩,⟨(R u126 Z3305 126),(R Z6818 u24 24),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4739,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1558,(R (R Z5336 u93 93) u117 117),Z1558,Z1558⟩,⟨(R u46 Z2469 46),Z5976,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3501,Z7048,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3522,(R Z7057 u24 24),(R u1 Z6 1)⟩,⟨Z764,Z4746,Z764,Z764⟩,⟨(R u63 Z1571 63),(R Z5344 u109 109),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2489,Z6000,Z2489,Z2489⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),Z3787,Z7237,(R (R Z269 u5 5) u38 38)⟩,⟨(R u84 Z906 84),Z4874,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1770,Z5448,Z1770,Z1770⟩,⟨(R u84 Z2702 84),Z6316,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4066 u93 93),(R Z7488 u52 52),(R u65 Z427 65)⟩,⟨Z1109,Z4979,Z1109,Z1109⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5574 u93 93),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z2939 57),(R Z6668 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u108 Z590 108),Z4422,(R Z7801 u52 52),(R u108 Z590 108)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5228 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2214 u44 44),Z5699,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3319,(R Z6831 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R Z7107 u24 24),(R u65 Z29 65)⟩,⟨Z796,Z4786,Z796,Z796⟩,⟨(R u92 Z1639 92),Z5383,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u121 Z2548 121),Z6076,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3835,(R Z7276 u52 52),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u84 Z947 84),(R Z4894 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1815,Z5488,Z1815,Z1815⟩,⟨(R u126 Z2809 126),Z6392,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u106 Z476 106),Z4206,Z7607,(R u106 Z476 106)⟩,⟨(R u7 Z1145 7),(R Z5021 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),(R Z5617 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6733,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4498 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u92 Z1369 92),Z5253,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u108 Z2276 108),(R Z5803 u117 117),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3352,(R Z6867 u52 52),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R Z7156 u52 52),(R u1 Z45 1)⟩,⟨(R u1 Z819 1),Z4807,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1675 1),Z5401,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2612 u122 122),Z6160,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z334,Z3883,Z7370,Z334⟩,⟨(R u84 Z1008 84),(R Z4938 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1851,(R (R Z5513 u93 93) u109 109),Z1851,Z1851⟩,⟨Z2848,Z6468,Z2848,Z2848⟩⟩,⟨⟨(R Z515 u3 3),(R Z4284 u109 109),Z7659,(R Z515 u3 3)⟩,⟨Z1212,Z5039,Z1212,Z1212⟩,⟨Z2055,Z5636,Z2055,Z2055⟩,⟨(R u121 Z3060 121),Z6761,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z689,(R (R Z4634 u109 109) u117 117),Z689,Z689⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5292,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u46 Z2304 46),(R (R Z5828 u109 109) u117 117),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3412,(R Z6906 u24 24),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z152,Z3722,Z7195,Z152⟩,⟨Z873,Z4832,Z873,Z873⟩,⟨(R u106 Z1740 106),(R Z5426 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2658,Z6240,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z370 71),(R Z4020 u109 109),(R Z7439 u24 24),(R u71 Z370 71)⟩,⟨(R Z1046 u5 5),Z4959,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R Z1894 u5 5) u38 38),(R Z5554 u93 93),(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,⟨Z2910,Z6580,Z2910,Z2910⟩⟩,⟨⟨Z557,Z4344,(R (R Z7716 u24 24) u52 52),Z557⟩,⟨(R u57 Z1239 57),Z5201,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2105 u42 42),Z5677,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3208 126),(R Z6795 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4704,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1541 126),Z5320,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,(R Z5857 u117 117),Z2423,Z2423⟩,⟨Z3446,(R Z6984 u24 24),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,Z7070,(R u1 Z17 1)⟩,⟨Z774,Z4769,Z774,Z774⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5348 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2504 u110 110),Z6020,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z287,Z3805,Z7257,Z287⟩,⟨Z910,(R (R Z4879 u109 109) u117 117),Z910,Z910⟩,⟨Z1782,(R Z5473 u109 109),Z1782,Z1782⟩,⟨(R u84 Z2707 84),Z6332,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z440,Z4088,(R Z7515 u24 24),Z440⟩,⟨Z1118,Z4985,Z1118,Z1118⟩,⟨(R u7 Z1981 7),(R Z5579 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z6688,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z606,Z4442,Z7811,Z606⟩,⟨(R u92 Z1325 92),(R Z5233 u93 93),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u108 Z2222 108),(R Z5789 u109 109),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3323,(R Z6836 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R Z7121 u24 24),(R u65 Z33 65)⟩,⟨Z800,Z4792,Z800,Z800⟩,⟨Z1646,Z5387,Z1646,Z1646⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6100,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3859,Z7293,(R u71 Z321 71)⟩,⟨Z958,Z4922,Z958,Z958⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨(R u126 Z2816 126),(R Z6408 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u106 Z482 106),Z4228,Z7615,(R u106 Z482 106)⟩,⟨(R u71 Z1158 71),(R Z5025 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R Z5621 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z6743,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4590 u109 109),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u92 Z1374 92),(R Z5277 u109 109),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5808,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3372,(R Z6876 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R Z7165 u52 52),(R u65 Z66 65)⟩,⟨(R u1 Z827 1),(R Z4813 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1692 65),(R Z5408 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6184,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z339 7),Z3974,(R Z7400 u24 24),(R u7 Z339 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4944 u109 109),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1857,(R Z5519 u93 93),Z1857,Z1857⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6488 u52 52),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z531,Z4294,(R Z7698 u24 24),Z531⟩,⟨(R u84 Z1219 84),Z5045,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z2067 102),Z5641,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6768 u24 24),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z701 u110 110),Z4650,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5296,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5833 u109 109) u117 117),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3422,Z6917,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3754,(R Z7204 u24 24),(R (R Z164 u3 3) u20 20)⟩,⟨(R Z887 u20 20),(R Z4841 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1746 106),Z5431,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2662,Z6260,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z395 1),Z4030,Z7458,(R u1 Z395 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4963,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5560 u93 93) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2916,Z6600,Z2916,Z2916⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4362,(R (R Z7730 u24 24) u52 52),(R (R Z572 u28 28) u44 44)⟩,⟨(R u57 Z1248 57),Z5206,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R (R Z5683 u109 109) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6805,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4722,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1546 126),Z5324,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5866,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3470,(R Z7020 u52 52),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7077,(R u65 Z21 65)⟩,⟨Z779,(R Z4776 u109 109),Z779,Z779⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5355 u109 109),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u57 Z2515 57),Z6036,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u102 Z292 102),Z3824,Z7266,(R u102 Z292 102)⟩,⟨Z932,Z4884,Z932,Z932⟩,⟨(R Z1790 u3 3),(R Z5477 u117 117),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2713,Z6352,Z2713,Z2713⟩⟩,⟨⟨Z452,Z4098,Z7547,Z452⟩,⟨Z1124,Z4989,Z1124,Z1124⟩,⟨(R u7 Z1990 7),Z5589,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z620 u5 5),Z4458,Z7824,(R Z620 u5 5)⟩,⟨Z1341,Z5240,Z1341,Z1341⟩,⟨Z2241,(R Z5793 u109 109),Z2241,Z2241⟩,⟨Z3327,Z6849,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7127 u24 24),(R u1 Z37 1)⟩,⟨Z806,Z4796,Z806,Z806⟩,⟨Z1652,(R Z5392 u109 109),Z1652,Z1652⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6116,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z326 71),Z3863,Z7304,(R u71 Z326 71)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4928,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5499 u117 117),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u63 Z2827 63),Z6428,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z487,(R Z4240 u117 117),Z7624,Z487⟩,⟨(R u71 Z1167 71),(R Z5030 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R Z5626 u109 109),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6751,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z663,Z4602,Z663,Z663⟩,⟨Z1384,(R Z5281 u117 117),Z1384,Z1384⟩,⟨(R u108 Z2287 108),(R Z5817 u109 109),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3378,(R Z6883 u52 52),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,Z7173,(R u65 Z70 65)⟩,⟨(R u65 Z847 65),(R Z4820 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R Z5413 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,Z6204,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z362 71),Z3986,Z7415,(R u71 Z362 71)⟩,⟨(R u84 Z1019 84),(R Z4948 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z1861 108),(R Z5526 u93 93),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2878,(R Z6508 u24 24),Z2878,Z2878⟩⟩,⟨⟨Z541,Z4306,(R Z7706 u24 24),Z541⟩,⟨Z1223,(R Z5051 u117 117),Z1223,Z1223⟩,⟨(R u102 Z2072 102),(R Z5647 u117 117),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u108 Z3114 108),Z6781,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z705,Z4666,Z705,Z705⟩,⟨Z1458,(R Z5303 u117 117),Z1458,Z1458⟩,⟨Z2401,Z5840,Z2401,Z2401⟩,⟨Z3428,Z6934,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z189,Z3763,(R Z7216 u24 24),Z189⟩,⟨(R u84 Z894 84),(R Z4845 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 Z1753 106),Z5437,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2693,Z6276,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z402 1),Z4042,Z7465,(R u1 Z402 1)⟩,⟨Z1082,(R Z4970 u93 93),Z1082,Z1082⟩,⟨(R u102 Z1957 102),(R (R Z5564 u93 93) u109 109),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2923,Z6628,Z2923,Z2923⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4390 u93 93) u109 109),Z7777,(R u92 Z578 92)⟩,⟨(R u121 Z1271 121),Z5213,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5688,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3302 126),Z6813,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4736,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1555,(R Z5333 u93 93),Z1555,Z1555⟩,⟨(R u46 Z2456 46),Z5964,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3489,(R Z7042 u24 24),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R Z7096 u24 24),(R u65 Z25 65)⟩,⟨Z787,(R Z4780 u117 117),Z787,Z787⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5359 u117 117),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6052,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3829,Z7271,(R u7 Z305 7)⟩,⟨(R (R Z941 u3 3) u20 20),Z4889,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1805,(R Z5483 u109 109),Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u61 61),Z6372,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z465 u42 42),Z4114,(R Z7567 u24 24),(R Z465 u42 42)⟩,⟨Z1128,Z4996,Z1128,Z1128⟩,⟨(R u7 Z1996 7),Z5593,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),Z6728,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z626,(R Z4482 u109 109),(R Z7835 u52 52),Z626⟩,⟨Z1361,Z5245,Z1361,Z1361⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5798 u117 117),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3337,(R Z6861 u52 52),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,Z7149,(R u1 Z41 1)⟩,⟨Z810,Z4801,Z810,Z810⟩,⟨(R u1 Z1666 1),Z5397,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u122 122),Z6136,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z3875,(R Z7332 u24 24),(R u71 Z330 71)⟩,⟨(R u84 Z1003 84),(R Z4933 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1845,(R Z5504 u117 117),Z1845,Z1845⟩,⟨Z2837,Z6448,Z2837,Z2837⟩⟩,⟨⟨Z503,(R Z4260 u93 93),(R Z7636 u24 24),Z503⟩,⟨(R u71 Z1174 71),(R Z5034 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2048,(R Z5630 u109 109),Z2048,Z2048⟩,⟨(R u121 Z3046 121),Z6756,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z680,(R Z4624 u109 109),Z680,Z680⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5287 u109 109),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u46 Z2297 46),(R Z5821 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3385,Z6898,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3706,Z7189,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z854 65),Z4826,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z5422 u93 93),Z1706,Z1706⟩,⟨Z2647,Z6224,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z366 71),Z3998,(R Z7421 u52 52),(R u71 Z366 71)⟩,⟨Z1032,Z4953,Z1032,Z1032⟩,⟨Z1871,(R Z5530 u93 93),Z1871,Z1871⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R Z6528 u24 24) u52 52),(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z546,Z4322,(R Z7711 u24 24),Z546⟩,⟨(R u84 Z1227 84),(R Z5194 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2083,Z5673,Z2083,Z2083⟩,⟨(R u126 Z3197 126),Z6788,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4684,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5310,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2413 63),(R Z5848 u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3439,(R Z6960 u24 24),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3780,Z7224,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z902 84),Z4869,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 Z1758 106),Z5441,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2697,Z6296,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z418 65),Z4058,(R Z7472 u52 52),(R u65 Z418 65)⟩,⟨Z1103,(R Z4974 u93 93),Z1103,Z1103⟩,⟨(R u102 Z1966 102),(R Z5569 u93 93),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2927,(R Z6648 u52 52),Z2927,Z2927⟩⟩,⟨⟨Z583,(R Z4400 u93 93),(R Z7794 u52 52),Z583⟩,⟨Z1288,Z5220,Z1288,Z1288⟩,⟨Z2209,(R Z5694 u117 117),Z2209,Z2209⟩,⟨(R u126 Z3306 126),Z6822,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4742,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1559,(R Z5337 u93 93),Z1559,Z1559⟩,⟨(R (R Z2479 u44 44) u64 64),Z5980,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3503,Z7050,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3530,Z7065,(R u1 Z7 1)⟩,⟨Z769,(R Z4747 u117 117),Z769,Z769⟩,⟨Z1574,Z5345,Z1574,Z1574⟩,⟨(R u108 Z2497 108),Z6004,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),Z3789,(R Z7240 u24 24),(R (R Z270 u5 5) u38 38)⟩,⟨Z907,(R Z4876 u109 109),Z907,Z907⟩,⟨Z1771,Z5449,Z1771,Z1771⟩,⟨Z2703,Z6320,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z428 65),(R Z4068 u93 93),Z7494,(R u65 Z428 65)⟩,⟨Z1110,Z4982,Z1110,Z1110⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5575 u93 93),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z2941 57),Z6672,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),Z4434,(R Z7806 u52 52),(R u108 (R u92 Z591 92) 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5230 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2217 108),(R Z5702 u117 117),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3320,(R Z6832 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R Z7116 u52 52),(R u65 Z30 65)⟩,⟨Z797,Z4787,Z797,Z797⟩,⟨Z1640,Z5384,Z1640,Z1640⟩,⟨(R Z2556 u117 117),Z6080,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z318 71),Z3841,(R Z7285 u52 52),(R u71 Z318 71)⟩,⟨(R u84 Z948 84),Z4896,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1816,(R Z5490 u117 117),Z1816,Z1816⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6396 u52 52),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z478,Z4218,(R Z7610 u52 52),Z478⟩,⟨(R u7 Z1146 7),Z5022,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z5618,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,(R Z6737 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z652,Z4502,Z652,Z652⟩,⟨(R u92 Z1370 92),(R Z5254 u117 117),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5804,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3353,Z6868,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R Z7161 u52 52),(R u65 Z62 65)⟩,⟨(R u1 Z821 1),Z4808,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1677 1),Z5403,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2613,Z6168,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),Z3884,Z7377,(R u7 Z335 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4939,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u108 Z1852 108),(R Z5514 u93 93),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2857,Z6472,Z2857,Z2857⟩⟩,⟨⟨(R Z517 u3 3),Z4286,(R Z7665 u52 52),(R Z517 u3 3)⟩,⟨(R u84 Z1213 84),Z5040,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z2058 102),Z5638,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z3069 u127 127),(R Z6762 u52 52),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z692,(R (R Z4636 u109 109) u117 117),Z692,Z692⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5293,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2306,(R Z5829 u109 109),Z2306,Z2306⟩,⟨Z3413,Z6909,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z159,Z3742,Z7197,Z159⟩,⟨Z881,Z4833,Z881,Z881⟩,⟨Z1741,(R (R Z5427 u93 93) u117 117),Z1741,Z1741⟩,⟨Z2659,Z6244,Z2659,Z2659⟩⟩,⟨⟨Z387,Z4022,(R Z7441 u24 24),Z387⟩,⟨(R Z1049 u5 5),Z4960,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R (R Z1895 u5 5) u38 38),(R (R Z5555 u93 93) u117 117),(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,⟨Z2911,Z6584,Z2911,Z2911⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4350,(R Z7717 u24 24),(R (R Z569 u28 28) u44 44)⟩,⟨(R u57 Z1242 57),Z5202,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5678,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6799,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4710 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1542 126),Z5321,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5858 u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3447,(R Z6985 u24 24),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3566,(R Z7071 u24 24),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z775,(R Z4770 u93 93),Z775,Z775⟩,⟨(R (R Z1603 u93 93) u127 127),Z5349,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2507,(R Z6024 u52 52),Z2507,Z2507⟩⟩,⟨⟨(R u102 Z288 102),Z3806,Z7258,(R u102 Z288 102)⟩,⟨Z915,(R Z4880 u109 109),Z915,Z915⟩,⟨(R Z1787 u3 3),Z5474,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u84 Z2708 84),Z6340,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z441,(R Z4092 u109 109),(R Z7517 u24 24),Z441⟩,⟨Z1119,Z4986,Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6704 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z609,Z4448,(R Z7815 u52 52),Z609⟩,⟨(R u92 Z1326 92),Z5235,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u108 Z2223 108),(R Z5790 u109 109),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3324,(R (R Z6837 u24 24) u52 52),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R Z7122 u24 24),(R u65 Z34 65)⟩,⟨Z803,Z4793,Z803,Z803⟩,⟨(R u92 Z1649 92),Z5388,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6104,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3860,Z7295,(R u71 Z322 71)⟩,⟨Z961,(R Z4923 u93 93),Z961,Z961⟩,⟨Z1822,(R Z5495 u117 117),Z1822,Z1822⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6416,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u106 Z484 106),Z4230,(R Z7616 u52 52),(R u106 Z484 106)⟩,⟨(R u71 Z1161 71),Z5026,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z5622,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z6745,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,Z4594,Z657,Z657⟩,⟨(R u92 Z1375 92),Z5278,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5809,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3373,Z6877,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R Z7170 u52 52),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),(R Z4814 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5409,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),Z6188,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z341 7),Z3976,Z7406,(R u7 Z341 7)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z4945,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u108 Z1858 108),(R Z5523 u93 93),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6492,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z535,(R Z4298 u117 117),(R Z7700 u24 24),Z535⟩,⟨(R u84 Z1220 84),(R Z5047 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z2068 102),(R Z5643 u117 117),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6772,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z702 u110 110),Z4654,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5299 u117 117),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5835 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3424,Z6920,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z3756,Z7210,(R (R Z166 u3 3) u20 20)⟩,⟨(R Z888 u20 20),Z4842,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5434,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2663,Z6264,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z396 1),(R Z4034 u117 117),(R Z7459 u52 52),(R u1 Z396 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4964,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u102 Z1951 102),(R (R Z5561 u93 93) u109 109),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2920,Z6604,Z2920,Z2920⟩⟩,⟨⟨Z573,Z4364,Z7769,Z573⟩,⟨(R u57 Z1254 57),(R Z5208 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5684 u109 109),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6807 u24 24),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4724,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1547 u93 93),Z5325,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2452 u127 127),(R Z5869 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3471,(R Z7034 u52 52),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7079,(R u65 Z22 65)⟩,⟨Z780,Z4777,Z780,Z780⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5356,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),Z6040,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u102 Z293 102),Z3826,Z7267,(R u102 Z293 102)⟩,⟨Z935,(R Z4885 u117 117),Z935,Z935⟩,⟨(R Z1791 u3 3),Z5479,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2732,Z6356,Z2732,Z2732⟩⟩,⟨⟨Z454,Z4100,Z7549,Z454⟩,⟨Z1125,Z4993,Z1125,Z1125⟩,⟨(R u7 Z1992 7),(R Z5590 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z6715,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z621 u5 5),Z4462,(R Z7825 u52 52),(R Z621 u5 5)⟩,⟨Z1352,Z5241,Z1352,Z1352⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5794 u109 109),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3328,Z6851,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7143 u52 52),(R u1 Z38 1)⟩,⟨Z807,Z4797,Z807,Z807⟩,⟨Z1656,(R (R Z5393 u109 109) u117 117),Z1656,Z1656⟩,⟨Z2589,Z6120,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z327 71),Z3864,(R Z7309 u24 24),(R u71 Z327 71)⟩,⟨(R u84 Z999 84),(R Z4929 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5500,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u63 Z2830 63),Z6432,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z493,Z4246,(R Z7632 u52 52),Z493⟩,⟨(R u71 Z1169 71),(R Z5031 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2035,(R Z5627 u109 109),Z2035,Z2035⟩,⟨(R u57 Z3032 57),Z6752,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u46 Z665 46),Z4604,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1393,Z5283,Z1393,Z1393⟩,⟨(R u108 Z2288 108),(R Z5818 u109 109),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3380,Z6885,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,Z7176,(R u65 Z71 65)⟩,⟨(R u65 Z849 65),(R (R Z4822 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z5415,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,Z6208,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z363 71),Z3990,Z7416,(R u71 Z363 71)⟩,⟨Z1023,Z4949,Z1023,Z1023⟩,⟨(R u108 Z1862 108),(R Z5527 u93 93),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6512 u24 24),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z543,Z4308,(R Z7707 u24 24),Z543⟩,⟨Z1224,(R Z5052 u117 117),Z1224,Z1224⟩,⟨Z2073,(R Z5648 u117 117),Z2073,Z2073⟩,⟨(R u108 (R u92 Z3116 92) 108),(R Z6782 u24 24),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u7 Z707 7),Z4668,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1461,Z5304,Z1461,Z1461⟩,⟨Z2402,Z5841,Z2402,Z2402⟩,⟨Z3433,(R Z6935 u24 24),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3775,Z7219,(R u71 (R u65 Z221 65) 71)⟩,⟨Z897,Z4846,Z897,Z897⟩,⟨Z1754,Z5438,Z1754,Z1754⟩,⟨Z2694,Z6284,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z404 1),Z4044,(R Z7466 u52 52),(R u1 Z404 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z4971 u93 93) u109 109),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u102 Z1960 102),(R Z5566 u93 93),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2924,Z6632,Z2924,Z2924⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4392 u93 93) u109 109),(R Z7780 u52 52),(R u108 Z579 108)⟩,⟨(R u121 Z1276 121),Z5215,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z5689 u117 117),Z2189,Z2189⟩,⟨(R u126 Z3303 126),Z6815,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4737 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1556,(R Z5334 u93 93),Z1556,Z1556⟩,⟨(R u46 Z2458 46),Z5968,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3498,Z7045,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,Z7102,(R u65 Z26 65)⟩,⟨Z788,Z4782,Z788,Z788⟩,⟨(R u92 Z1633 92),Z5360,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u121 Z2541 121),Z6056,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3830,Z7272,(R u7 Z306 7)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z4890 u117 117),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1808,(R (R Z5484 u109 109) u117 117),Z1808,Z1808⟩,⟨(R (R Z2741 u54 54) u61 61),Z6376,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u106 Z470 106),Z4116,Z7571,(R u106 Z470 106)⟩,⟨Z1129,(R Z4998 u117 117),Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z5594 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z6729 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4486,(R Z7846 u52 52),(R Z646 u93 93)⟩,⟨(R Z1363 u28 28),Z5249,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2273 108),Z5799,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3339,Z6862,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R Z7150 u52 52),(R u1 Z42 1)⟩,⟨Z811,Z4804,Z811,Z811⟩,⟨(R u1 Z1668 1),Z5398,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2608 u122 122),Z6144,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z3880,Z7336,(R u71 Z331 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4934,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u108 Z1846 108),Z5506,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2838,(R Z6452 u24 24),Z2838,Z2838⟩⟩,⟨⟨Z509,Z4266,(R (R Z7641 u24 24) u52 52),Z509⟩,⟨(R u71 Z1175 71),Z5036,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2052 u38 38),Z5632,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z3047 121),Z6757,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z683,(R Z4628 u109 109),Z683,Z683⟩,⟨(R u92 Z1426 92),(R (R Z5288 u109 109) u117 117),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u46 Z2299 46),(R (R Z5824 u109 109) u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3386,(R Z6899 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,Z7190,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z856 65),Z4829,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R (R Z5423 u93 93) u109 109),Z1712,Z1712⟩,⟨Z2651,(R Z6228 u52 52),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z367 71),Z4002,Z7433,(R u71 Z367 71)⟩,⟨Z1038,Z4954,Z1038,Z1038⟩,⟨Z1885,(R (R Z5551 u93 93) u109 109),Z1885,Z1885⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),(R Z6532 u24 24),(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩⟩,⟨⟨Z547,Z4334,(R Z7712 u24 24),Z547⟩,⟨Z1228,Z5195,Z1228,Z1228⟩,⟨(R u57 Z2095 57),Z5674,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),Z6790,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4686,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5314,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 Z2415 63),(R Z5853 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3441,(R Z6969 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z247,Z3783,(R Z7227 u24 24),Z247⟩,⟨(R u84 Z903 84),Z4870,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1765,Z5445,Z1765,Z1765⟩,⟨Z2698,Z6300,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z421 65),Z4060,(R Z7481 u52 52),(R u65 Z421 65)⟩,⟨Z1104,(R (R Z4975 u93 93) u117 117),Z1104,Z1104⟩,⟨(R u102 Z1969 102),(R Z5570 u93 93),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2928,Z6652,Z2928,Z2928⟩⟩,⟨⟨(R u92 Z584 92),(R Z4402 u93 93),(R Z7796 u52 52),(R u92 Z584 92)⟩,⟨Z1296,(R Z5222 u93 93),Z1296,Z1296⟩,⟨(R Z2210 u44 44),Z5695,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3315 u127 127),(R Z6827 u52 52),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z754,(R Z4743 u109 109),Z754,Z754⟩,⟨(R u63 Z1560 63),(R Z5338 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u108 Z2485 108),Z5984,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3505,(R Z7051 u52 52),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3531,(R Z7066 u52 52),(R u1 Z15 1)⟩,⟨Z770,Z4749,Z770,Z770⟩,⟨(R Z1600 u93 93),Z5346,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u108 Z2498 108),Z6008,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R (R Z271 u5 5) u38 38),Z3801,(R Z7241 u24 24),(R (R Z271 u5 5) u38 38)⟩,⟨Z908,(R Z4877 u109 109),Z908,Z908⟩,⟨Z1773,Z5451,Z1773,Z1773⟩,⟨Z2704,Z6324,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z431 65),Z4074,Z7505,(R u65 Z431 65)⟩,⟨Z1114,(R Z4983 u109 109),Z1114,Z1114⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5577 u93 93) u117 117),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z2945 57),Z6680,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,Z4436,Z7809,Z599⟩,⟨(R u92 Z1316 92),(R (R Z5231 u93 93) u117 117),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u108 Z2219 108),(R Z5703 u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3321,(R Z6833 u24 24),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R Z7119 u24 24),(R u65 Z31 65)⟩,⟨Z798,Z4790,Z798,Z798⟩,⟨(R u92 Z1643 92),Z5385,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2560,Z6084,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z319 71),Z3854,(R Z7290 u52 52),(R u71 Z319 71)⟩,⟨(R u84 Z950 84),(R Z4899 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1817,Z5491,Z1817,Z1817⟩,⟨(R u126 Z2813 126),Z6400,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4224 u109 109),Z7612,(R u106 Z479 106)⟩,⟨(R u7 Z1148 7),Z5023,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z5619,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6740,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z653,Z4506,Z653,Z653⟩,⟨(R u92 Z1372 92),Z5255,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5805,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3355,(R Z6872 u52 52),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,Z7162,(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R Z4809 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1678 1),Z5405,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2625,Z6172,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z336 7),Z3885,Z7380,(R u7 Z336 7)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z4940,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u108 Z1853 108),(R Z5515 u93 93),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2858,Z6476,Z2858,Z2858⟩⟩,⟨⟨(R Z518 u3 3),Z4288,(R Z7671 u52 52),(R Z518 u3 3)⟩,⟨(R u84 Z1215 84),Z5042,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z2059 102),(R Z5639 u117 117),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3071,Z6764,Z3071,Z3071⟩⟩,⟨⟨Z695,(R Z4642 u109 109),Z695,Z695⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5294 u117 117),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2308,(R Z5830 u109 109),Z2308,Z2308⟩,⟨Z3415,(R Z6915 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3743,Z7199,(R (R Z162 u3 3) u20 20)⟩,⟨Z882,(R Z4834 u117 117),Z882,Z882⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5428 u93 93),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2660,Z6248,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z389 1),Z4026,(R (R Z7442 u24 24) u52 52),(R u1 Z389 1)⟩,⟨Z1050,Z4961,Z1050,Z1050⟩,⟨(R Z1897 u5 5),(R Z5557 u93 93),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2912,Z6592,Z2912,Z2912⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4356 u117 117),(R Z7724 u24 24),(R (R Z570 u28 28) u44 44)⟩,⟨(R u57 Z1244 57),Z5203,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5680 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u63 Z3231 63),Z6801,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4714 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1544 126),Z5322,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2449 u109 109),Z5860,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3452,(R Z6989 u24 24),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3568,Z7074,(R u65 Z19 65)⟩,⟨Z776,Z4772,Z776,Z776⟩,⟨(R (R Z1605 u93 93) u127 127),Z5350,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6028,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u102 Z289 102),Z3809,Z7262,(R u102 Z289 102)⟩,⟨Z917,(R Z4881 u109 109),Z917,Z917⟩,⟨(R Z1788 u3 3),Z5475,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u84 Z2710 84),(R Z6344 u52 52),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z443,Z4094,Z7534,Z443⟩,⟨Z1121,(R Z4987 u117 117),Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),Z6708,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z615,Z4450,(R Z7817 u52 52),Z615⟩,⟨(R u92 Z1328 92),Z5238,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u108 Z2224 108),(R Z5791 u109 109),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3325,(R Z6838 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R Z7123 u24 24),Z35⟩,⟨Z804,Z4794,Z804,Z804⟩,⟨(R u92 Z1650 92),(R Z5390 u109 109),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6108,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z3861,(R Z7296 u24 24),(R u71 Z324 71)⟩,⟨Z969,Z4924,Z969,Z969⟩,⟨Z1825,Z5496,Z1825,Z1825⟩,⟨Z2825,Z6420,Z2825,Z2825⟩⟩,⟨⟨(R u106 Z485 106),Z4232,Z7617,(R u106 Z485 106)⟩,⟨(R u71 Z1163 71),Z5027,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z5623,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6746 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u46 Z659 46),Z4598,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u92 Z1376 92),Z5279,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5812 u117 117),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3375,(R Z6881 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,Z7171,(R u65 Z68 65)⟩,⟨(R u65 Z843 65),(R (R Z4818 u93 93) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z5410,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),(R Z6192 u24 24),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3982,(R Z7409 u52 52),(R u7 Z343 7)⟩,⟨(R u84 Z1015 84),Z4946,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 Z1859 108),(R (R Z5524 u93 93) u109 109),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2876 u127 127),(R Z6500 u24 24),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z538,(R Z4300 u117 117),(R (R Z7703 u24 24) u52 52),Z538⟩,⟨(R u84 Z1221 84),Z5048,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u102 Z2070 102),Z5644,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6777 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z703 u110 110),(R Z4658 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5300,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5838,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3425,(R Z6921 u24 24),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3760,Z7212,(R u84 Z181 84)⟩,⟨(R u84 Z891 84),Z4843,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1750 102),(R Z5435 u109 109),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2664,Z6268,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z398 1),(R Z4036 u117 117),Z7461,(R u1 Z398 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4966 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u102 Z1953 102),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2921,Z6612,Z2921,Z2921⟩⟩,⟨⟨(R u92 Z575 92),(R Z4374 u93 93),Z7771,(R u92 Z575 92)⟩,⟨(R u121 Z1265 121),Z5209,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5685 u109 109),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6810,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4734,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,(R Z5328 u93 93),Z1553,Z1553⟩,⟨(R (R Z2453 u109 109) u127 127),Z5956,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3472,(R Z7036 u52 52),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R Z7080 u52 52),(R u65 Z23 65)⟩,⟨Z783,Z4778,Z783,Z783⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5357,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6044,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z294,Z3827,Z7269,Z294⟩,⟨(R (R Z938 u3 3) u20 20),Z4886,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1794,(R Z5481 u109 109),Z1794,Z1794⟩,⟨Z2735,(R Z6360 u24 24),Z2735,Z2735⟩⟩,⟨⟨Z461,Z4102,(R Z7550 u52 52),Z461⟩,⟨Z1126,(R Z4994 u109 109),Z1126,Z1126⟩,⟨(R u7 Z1993 7),Z5591,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),Z6716,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z623 u5 5),Z4464,(R Z7830 u52 52),(R Z623 u5 5)⟩,⟨Z1355,(R Z5243 u117 117),Z1355,Z1355⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5796,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3333,(R Z6854 u52 52),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,Z7145,(R u1 Z39 1)⟩,⟨Z808,(R Z4799 u93 93),Z808,Z808⟩,⟨Z1659,(R Z5394 u109 109),Z1659,Z1659⟩,⟨Z2596,Z6124,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z328 71),Z3866,Z7313,(R u71 Z328 71)⟩,⟨(R u84 Z1000 84),Z4930,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5501,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u63 Z2834 63),Z6440,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z496,Z4248,(R Z7634 u24 24),Z496⟩,⟨(R u71 Z1171 71),(R (R Z5032 u109 109) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2036,(R (R Z5628 u109 109) u117 117),Z2036,Z2036⟩,⟨(R u57 Z3033 57),(R Z6753 u24 24),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z673 u30 30),Z4610,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u92 Z1421 92),(R Z5285 u109 109),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u108 Z2293 108),(R (R Z5819 u109 109) u117 117),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3382,Z6889,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z87,Z3696,Z7181,Z87⟩,⟨(R u65 Z851 65),(R Z4823 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z5418 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,Z6212,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z364 71),(R Z3994 u93 93),Z7418,(R u71 Z364 71)⟩,⟨Z1025,Z4950,Z1025,Z1025⟩,⟨(R u108 Z1864 108),(R (R Z5528 u93 93) u117 117),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R Z6516 u24 24),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z544,(R Z4314 u93 93),(R Z7709 u24 24),Z544⟩,⟨(R u84 Z1225 84),Z5054,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2076,Z5650,Z2076,Z2076⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6785,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u7 Z710 7),Z4676,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1464,Z5305,Z1464,Z1464⟩,⟨(R u63 Z2404 63),Z5845,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3434,Z6939,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3776,Z7220,(R u71 (R u65 Z231 65) 71)⟩,⟨Z899,Z4847,Z899,Z899⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5439 u117 117),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2695,(R Z6288 u52 52),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z405 1),Z4054,Z7469,(R u1 Z405 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4972 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1962 102),(R Z5567 u93 93),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2925,Z6636,Z2925,Z2925⟩⟩,⟨⟨(R u108 Z581 108),(R Z4394 u93 93),(R Z7785 u52 52),(R u108 Z581 108)⟩,⟨(R u121 Z1277 121),Z5216,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z5690,Z2204,Z2204⟩,⟨(R u126 Z3304 126),(R Z6816 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4738,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1557 63),(R Z5335 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2463,Z5972,Z2463,Z2463⟩,⟨Z3500,Z7046,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,Z7104,(R u65 Z27 65)⟩,⟨Z791,Z4784,Z791,Z791⟩,⟨(R u92 Z1637 92),Z5361,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u121 Z2542 121),(R Z6060 u24 24),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3832,Z7273,(R u7 Z314 7)⟩,⟨(R Z943 u3 3),Z4891,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1813,(R Z5485 u109 109),Z1813,Z1813⟩,⟨(R (R Z2743 u54 54) u61 61),Z6380,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z472,Z4192,(R Z7580 u24 24),Z472⟩,⟨(R u7 Z1141 7),Z4999,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z5595,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z6731,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4490,(R Z7848 u52 52),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1364 u28 28),(R Z5250 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2274 108),Z5800,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3341,Z6864,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,Z7153,(R u1 Z43 1)⟩,⟨(R u1 Z814 1),(R Z4805 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R Z5399 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2610 u122 122),Z6148,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z3881,(R Z7345 u24 24),(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4935,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1848,(R Z5509 u93 93),Z1848,Z1848⟩,⟨(R u63 Z2839 63),Z6460,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z512,Z4278,Z7654,Z512⟩,⟨(R u84 Z1209 84),Z5037,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2053 u38 38),Z5633,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3058 121),Z6758,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z684,(R Z4630 u109 109),Z684,Z684⟩,⟨(R u92 Z1427 92),(R Z5289 u109 109),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u46 Z2300 46),(R Z5825 u109 109),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3388,Z6901,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3718,(R Z7191 u24 24),(R u71 (R u65 Z127 65) 71)⟩,⟨Z859,(R Z4830 u109 109),Z859,Z859⟩,⟨Z1715,(R Z5424 u93 93),Z1715,Z1715⟩,⟨Z2655,Z6232,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z368 71),Z4014,(R Z7436 u24 24),(R u71 Z368 71)⟩,⟨Z1041,Z4957,Z1041,Z1041⟩,⟨Z1888,(R Z5552 u93 93),Z1888,Z1888⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z6572,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z548,(R Z4340 u109 109),(R Z7713 u24 24),Z548⟩,⟨Z1232,Z5196,Z1232,Z1232⟩,⟨(R u57 Z2097 57),Z5675,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3201 126),(R Z6791 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4698,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5315,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2418 63),Z5854,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3443,(R Z6971 u24 24),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z259,Z3784,Z7232,Z259⟩,⟨(R u84 Z904 84),Z4871,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1767,(R Z5446 u109 109),Z1767,Z1767⟩,⟨(R u84 Z2699 84),Z6304,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u65 Z422 65),Z4062,(R Z7486 u52 52),(R u65 Z422 65)⟩,⟨Z1105,(R Z4976 u93 93),Z1105,Z1105⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5572 u93 93),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2929,Z6656,Z2929,Z2929⟩⟩,⟨⟨(R u108 Z587 108),(R Z4414 u93 93),Z7798,(R u108 Z587 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5223 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),Z5696,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,Z6828,Z3317,Z3317⟩⟩,⟨⟨Z758,Z4744,Z758,Z758⟩,⟨(R u63 Z1566 63),Z5340,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u108 Z2486 108),(R Z5988 u24 24),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3519,Z7054,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41488 ok41488)
