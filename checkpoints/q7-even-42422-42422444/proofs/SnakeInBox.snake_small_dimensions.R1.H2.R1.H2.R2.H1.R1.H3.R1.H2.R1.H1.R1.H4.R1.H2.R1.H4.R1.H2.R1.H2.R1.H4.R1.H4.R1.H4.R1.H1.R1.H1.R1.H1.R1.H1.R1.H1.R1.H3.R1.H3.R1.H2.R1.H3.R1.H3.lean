import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s30339 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774704900767711243) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 8634058113476532584506) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544200349672429731908) (lf 1130531060959739942) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007269) (lf 7969903271426765963326) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1026906483658768412) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150619963546) (lf 1008916276150272072) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321749) (lf 5682263784414951669772) (lf 6510321749) (lf 6510321749)) (lf 17249018081)) (node (node (lf 119857237680274) (lf 105564659515436) (lf 119857237680274) (lf 119857237680274)) (node (lf 11953940559313576148996) (lf 8634103167064992415834) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134568226422340206628) (lf 936849887629803542) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3260711)) (node (node (lf 12013854883) (lf 1053952271081603126) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1130531059751780372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030211084363) (lf 828755801064947750) (lf 61030211084363) (lf 61030211084363)) (lf 3359063))) (node (node (node (lf 106501) (lf 442379) (lf 106501) (lf 106501)) (node (lf 1958065) (lf 109964048269376) (lf 1958065) (lf 1958065)) (node (lf 5839052823) (lf 1130507971886301232) (lf 5839052823) (lf 5839052823)) (node (lf 1693419988264484952) (lf 8560226109981379395658) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (node (lf 11732696719620923932702) (lf 8412697198885266473044) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 8523620439) (lf 7231817308207136849932) (lf 8523620439) (lf 8523620439)) (lf 3449251)) (node (node (lf 10478164982626875768844) (lf 1026915279752052780) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630279) (lf 1026943868799320160) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 936849887898239002) (lf 57731273252903) (lf 57731273252903)) (lf 3473717)) (node (node (lf 125355399856260) (lf 136347495612470) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906414733) (lf 134702523695130) (lf 15906414733) (lf 15906414733)) (node (lf 9224435015574619766954) (lf 8560181054193896308774) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3391845))) (node (node (node (lf 598021) (lf 116556688949259) (lf 598021) (lf 598021)) (node (lf 417827) (lf 8486529200181396406336) (lf 417827) (lf 417827)) (node (lf 12691900407449987498068) (lf 138001461477438) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 9187586568371679461560)) (node (node (lf 1252030385236402194) (lf 126454307012636) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 106115557171377) (lf 9150639019429028773972) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345441489) (lf 7231799298206673846292) (lf 141302345441489) (lf 141302345441489)) (lf 3260687)) (node (node (lf 4228128799) (lf 125355869110316) (lf 4228128799) (lf 4228128799)) (node (lf 4899528773) (lf 15436071014) (lf 4899528773) (lf 4899528773)) (node (lf 127008828350631) (lf 7674701306558673305632) (lf 127008828350631) (lf 127008828350631)) (lf 3375425)) (node (node (lf 7046832165) (lf 125352782102582) (lf 7046832165) (lf 7046832165)) (node (lf 909391) (lf 1130534359092019232) (lf 909391) (lf 909391)) (node (lf 1648386740300070990) (lf 7305793455477668479024) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3162479))) (node (node (node (lf 11611119757) (lf 16643981323) (lf 11611119757) (lf 11611119757)) (node (lf 11437512780695877238806) (lf 9150539933640156676168) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398278219) (lf 1103509465208782916) (lf 51133398278219) (lf 51133398278219)) (lf 2056413)) (node (node (lf 118757994446996) (lf 11543167020) (lf 118757994446996) (lf 118757994446996)) (node (lf 13356277955) (lf 15301640278) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 936849887495585812) (lf 15772459235) (lf 15772459235)) (lf 3277083)) (node (node (lf 12953329821) (lf 1035930175722176566) (lf 12953329821) (lf 12953329821)) (node (lf 119311039013063) (lf 1103490769752735756) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500738633) (lf 7674638258362913259556) (lf 66527500738633) (lf 66527500738633)) (lf 3342663)) (node (node (lf 129205167022243) (lf 109963645616186) (lf 129205167022243) (lf 129205167022243)) (node (lf 102157552558725185994768402) (lf 1130496976098770982) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056437) (lf 1044942878038360132) (lf 2056437) (lf 2056437)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 1026906483658555403) (lf 286739) (lf 286739)) (node (lf 103915728511117) (lf 1008908579568877626) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544200349672429617172) (lf 1130500274902138922) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8121147495) (lf 7674737355146901635140) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422773267) (lf 837755298369716252) (lf 3422773267) (lf 3422773267)) (node (lf 12685107357) (lf 1026930674659786824) (lf 12685107357) (lf 12685107357)) (node (lf 15101305051) (lf 6272559594774731063308) (lf 15101305051) (lf 15101305051)) (lf 3162371)) (node (node (lf 1286173) (lf 109962706092076) (lf 1286173) (lf 1286173)) (node (lf 14295802051) (lf 126458467762266) (lf 14295802051) (lf 14295802051)) (node (lf 128108474425541) (lf 7305766419586253045782) (lf 128108474425541) (lf 128108474425541)) (lf 3522857)) (node (node (lf 1351717) (lf 1008922871206674486) (lf 1351717) (lf 1351717)) (node (lf 128657491845314) (lf 1130496975025029142) (lf 128657491845314) (lf 128657491845314)) (node (lf 61030076801067) (lf 7674638259462424887334) (lf 61030076801067) (lf 61030076801067)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 981886979388424203) (lf 1409392645) (lf 1409392645)) (node (lf 1564839) (lf 8412670166292385923136) (lf 1564839) (lf 1564839)) (node (lf 1777753) (lf 1130512369932877872) (lf 1777753) (lf 1777753)) (lf 141303956300009)) (node (node (lf 5704425477) (lf 10469687324) (lf 5704425477) (lf 5704425477)) (node (lf 1581121) (lf 8634085149367948017748) (lf 1581121) (lf 1581121)) (node (lf 8523538511) (lf 7305631306099873546252) (lf 8523538511) (lf 8523538511)) (lf 3178761)) (node (node (lf 103914386186389) (lf 8265123224305089069100) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027664488512367419458) (lf 128657893703776) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 108203214782563847118798886) (lf 8560172040397571784730) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408183)) (node (node (lf 6912532515) (lf 1035947767908483126) (lf 6912532515) (lf 6912532515)) (node (lf 1062970472298791052) (lf 1130514567479771162) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7315693613) (lf 8781695105466144456742) (lf 7315693613) (lf 7315693613)) (lf 3539301))) (node (node (node (lf 221195) (lf 704523) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 126456722931776) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 138003206307928) (lf 136904298930389) (lf 136904298930389)) (lf 1007723)) (node (node (lf 1237138) (lf 136349911810076) (lf 1237138) (lf 1237138)) (node (lf 141300197630113) (lf 1117009264277127252) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214430691536) (lf 7305631310497920057364) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3195157)) (node (node (lf 253979) (lf 128654404042796) (lf 253979) (lf 253979)) (node (lf 7047028807) (lf 16644030584) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 8781623044573571514400) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506497)) (node (node (lf 1400875) (lf 128651317035062) (lf 1400875) (lf 1400875)) (node (lf 1513262256791076880) (lf 1130496975964553252) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1007735) (lf 7969930285327948841008) (lf 1007735) (lf 1007735)) (lf 3482023))) (node (node (node (lf 1216014782356914186) (lf 7822194192156302082076) (lf 1216014782356914186) (lf 1216014782356914186)) (node (lf 1531963) (lf 1026930672914841672) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 1130517868967493702) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2105565)) (node (node (lf 118759605141652) (lf 8043618180232095678508) (lf 118759605141652) (lf 118759605141652)) (node (lf 13624729795) (lf 15435874390) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 8781623037976501747732) (lf 15504007363) (lf 15504007363)) (lf 3440925)) (node (node (lf 123158188531868) (lf 900825483422728246) (lf 123158188531868) (lf 123158188531868)) (node (lf 128107132035269) (lf 1103509461450686476) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835916005) (lf 891813892295540772) (lf 136904835916005) (lf 136904835916005)) (lf 3244363)) (node (node (lf 26941055131661) (lf 8265096210403906191418) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 138001058676774) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 1071965575314260038) (lf 2056439) (lf 2056439)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 837764092583575563) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 128655343566906) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9002984002601856041108) (lf 1130514568553513002) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 8560199085085080240196) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 837755301054070812) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1053952272424058952) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 7231790286609372577804) (lf 15101305045) (lf 15101305045)) (lf 3252619)) (node (node (lf 15944730714125) (lf 8265096202707324796972) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369576645) (lf 1053962168028708954) (lf 15369576645) (lf 15369576645)) (node (lf 9003074085041039229124) (lf 7231844337501482516506) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309867)) (node (node (lf 827429) (lf 14227767350) (lf 827429) (lf 827429)) (node (lf 14027415693) (lf 1130514567211335702) (lf 14027415693) (lf 14027415693)) (node (lf 109412288167125515646877738) (lf 882806693175001126) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3178845))) (node (node (node (lf 4630683653) (lf 981890277923356683) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 12885606464) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 1130517867491098672) (lf 53332287348809) (lf 53332287348809)) (lf 136905775456441)) (node (node (lf 117108525670547) (lf 8412697168098940895260) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691421881) (lf 8486529211176512684116) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913288354633530064926) (lf 828753600296828940) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3326217)) (node (node (lf 121506840682637) (lf 9150566939844758159404) (lf 121506840682637) (lf 121506840682637)) (node (lf 13423403202) (lf 126459138850916) (lf 13423403202) (lf 13423403202)) (node (lf 128108608643239) (lf 7969732118148251156512) (lf 128108608643239) (lf 128108608643239)) (lf 3391803)) (node (node (lf 15436406946) (lf 1026943867054456886) (lf 15436406946) (lf 15436406946)) (node (lf 5436465223) (lf 1130494776672829472) (lf 5436465223) (lf 5436465223)) (node (lf 15906726061) (lf 882806693846089776) (lf 15906726061) (lf 15906726061)) (lf 3457383))) (node (node (node (lf 80999653353768227677749252) (lf 14630469643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 20669939732) (lf 136352327729216) (lf 20669939732) (lf 20669939732)) (node (lf 16711885013) (lf 1130511271360757822) (lf 16711885013) (lf 16711885013)) (lf 2056411)) (node (node (lf 12416458903) (lf 900814488306368556) (lf 12416458903) (lf 12416458903)) (node (lf 9445602264933595480224) (lf 14630469718) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214162190496) (lf 8560027921910960783380) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3211543)) (node (node (lf 1318945) (lf 11543756844) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 1130493675819008012) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 7969741127546529169444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195205)) (node (node (lf 10994736881380117200906) (lf 7379562422871689527354) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 1130507971080994852) (lf 1728595) (lf 1728595)) (node (lf 1007715) (lf 891817192172601406) (lf 1007715) (lf 1007715)) (lf 3506547))) (node (node (node (lf 5435957261) (lf 94568469331996) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909034) (lf 8265123239698251857992) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1126020867820241050) (lf 1103509466014089296) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2007229)) (node (node (lf 85232590831888008332066826) (lf 102266124582956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 128651317035094) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 8560027923010472411158) (lf 1876069) (lf 1876069)) (lf 3178785)) (node (node (lf 2886000675) (lf 1035933474257109046) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249747652) (lf 1130494775867523092) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020816129425608) (lf 1071957877390688292) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211601)) (node (node (lf 59926672416805) (lf 981886979388653626) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972369429) (lf 1103490771497566246) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056419) (lf 1044953873154637912) (lf 2056419) (lf 2056419)) (lf 3473789)))) (node (node (node (node (lf 1597587) (lf 102258474139659) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 1116994970625966138) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973401671) (lf 1130534359763107882) (lf 5973401671) (lf 5973401671)) (node (lf 7986667575) (lf 7969930297422576746566) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 8412580074508629049372) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211743) (lf 1026937269984608340) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832803997) (lf 7969660049559096819724) (lf 14832803997) (lf 14832803997)) (lf 3318163)) (node (node (lf 51129505521685) (lf 116559775957036) (lf 51129505521685) (lf 51129505521685)) (node (lf 14295801989) (lf 8486529217773582450784) (lf 14295801989) (lf 14295801989)) (node (lf 9003074085041038983332) (lf 7969786158045244817434) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522861)) (node (node (lf 125905692565637) (lf 123151745466422) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906513093) (lf 1130493676758532122) (lf 15906513093) (lf 15906513093)) (node (lf 129207851638955) (lf 972878685722574886) (lf 129207851638955) (lf 129207851638955)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 13422362635) (lf 11074183301) (lf 11074183301)) (node (lf 12886352044) (lf 8634085138372831739968) (lf 12886352044) (lf 12886352044)) (node (lf 66526963769429) (lf 1130531061630828592) (lf 66526963769429) (lf 66526963769429)) (lf 136904835801273)) (node (node (lf 117108525670533) (lf 8486529180390187106332) (lf 117108525670533) (lf 117108525670533)) (node (lf 141300197744825) (lf 1026937271729553492) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510223393) (lf 936849886958714892) (lf 6510223393) (lf 6510223393)) (lf 3260685)) (node (node (lf 8117414155484147122316) (lf 8634085127377715462188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15436669122) (lf 136354743648356) (lf 15436669122) (lf 15436669122)) (node (lf 135805324288199) (lf 882806692772347936) (lf 135805324288199) (lf 135805324288199)) (lf 3522875)) (node (node (lf 401447) (lf 123153758814262) (lf 401447) (lf 401447)) (node (lf 647243) (lf 1103496268653133856) (lf 647243) (lf 647243)) (node (lf 1957999) (lf 972878686393663536) (lf 1957999) (lf 1957999)) (lf 3457387))) (node (node (node (lf 9887652997285959254020) (lf 15301640203) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 34638307581975) (lf 8265096218100487585864) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885001) (lf 1130531062570352702) (lf 16711885001) (lf 16711885001)) (lf 893021)) (node (node (lf 14563942549) (lf 1008900880973873196) (lf 14563942549) (lf 14563942549)) (node (lf 4765294659) (lf 15033172054) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 8781397857995132813332) (lf 7181475939) (lf 7181475939)) (lf 3326231)) (node (node (lf 10625756950164884652048) (lf 102260353220662) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99135754527527676485877828) (lf 1103478675124649996) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274597) (lf 828759099465662500) (lf 7047274597) (lf 7047274597)) (lf 3211591)) (node (node (lf 129204227498147) (lf 8486367067296275890234) (lf 129204227498147) (lf 129204227498147)) (node (lf 5704933395) (lf 1103509463061299236) (lf 5704933395) (lf 5704933395)) (node (lf 811059) (lf 1071961177267748926) (lf 811059) (lf 811059)) (lf 3408249))) (node (node (node (lf 3288604689) (lf 954848888547098652) (lf 3288604689) (lf 3288604689)) (node (lf 105015911211163) (lf 8412724213885960978504) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 1130534362850115672) (lf 1810525) (lf 1810525)) (lf 9445858999802391134396)) (node (node (lf 120407060603027) (lf 8265006130714777223212) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021443) (lf 8412724223781565628506) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930430971941) (lf 7674638250666331865110) (lf 59930430971941) (lf 59930430971941)) (lf 3326241)) (node (node (lf 11476967587) (lf 954873077803057206) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 134702523645972) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355080093896) (lf 8560181053094384680996) (lf 136355080093896) (lf 136355080093896)) (lf 3391829)) (node (node (lf 11068532859376786292772) (lf 12482953274) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133264076869) (lf 1103496269055787046) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859763) (lf 7969876249829001691198) (lf 1859763) (lf 1859763)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 837755296490422283) (lf 155653) (lf 155653)) (node (lf 103915728511141) (lf 119859250413626) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544200349672429731860) (lf 1103512761730449446) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007253) (lf 7969930293024530235454) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 10469425180) (lf 1812111379) (lf 1812111379)) (node (lf 9224218816401005428890) (lf 8486529204579442917448) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321693) (lf 5903624713299868942348) (lf 6510321693) (lf 6510321693)) (lf 17249018049)) (node (node (lf 119859250954395) (lf 864785694911365164) (lf 119859250954395) (lf 119859250954395)) (node (lf 11953940565910847266820) (lf 125358956118106) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13134550210374361710628) (lf 972878684648833046) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3309863)) (node (node (lf 15235080355) (lf 13422362678) (lf 15235080355) (lf 15235080355)) (node (lf 14698504387) (lf 1130534358286712852) (lf 14698504387) (lf 14698504387)) (node (lf 61030211084331) (lf 828759099599880230) (lf 61030211084331) (lf 61030211084331)) (lf 3178841))) (node (node (node (lf 172037) (lf 864793387331960843) (lf 172037) (lf 172037)) (node (lf 1400999) (lf 900825487046672448) (lf 1400999) (lf 1400999)) (node (lf 7986667543) (lf 1103489672657010736) (lf 7986667543) (lf 7986667543)) (node (lf 206716307161192) (lf 8560262142076933308496) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1946329107) (lf 8412670146501176623132) (lf 1946329107) (lf 1946329107)) (node (lf 11732696719070832541726) (lf 119860995244116) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6510272543) (lf 7305604284502109274124) (lf 6510272543) (lf 6510272543)) (lf 3514795)) (node (node (lf 88521223397525) (lf 1053936877918928940) (lf 88521223397525) (lf 88521223397525)) (node (lf 47833655337027) (lf 8634112177562782056544) (lf 47833655337027) (lf 47833655337027)) (node (lf 56631493189671) (lf 1044936278955327514) (lf 56631493189671) (lf 56631493189671)) (lf 3506485)) (node (node (lf 1026915284114751620) (lf 8456421430) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472298791108) (lf 1130507970409906202) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1941613) (lf 7969930279830390702118) (lf 1941613) (lf 1941613)) (lf 3424613))) (node (node (node (lf 598033) (lf 119852807929867) (lf 598033) (lf 598033)) (node (lf 417811) (lf 125357211287616) (lf 417811) (lf 417811)) (node (lf 12691900403601495457864) (lf 134703329247300) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 9445854496202495295672)) (node (node (lf 1252047977422446610) (lf 1035913684658733084) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 106115557105825) (lf 1053958869493825620) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709622460577) (lf 7231817312605183361044) (lf 123709622460577) (lf 123709622460577)) (lf 3293455)) (node (node (lf 270367) (lf 9150611975841031946284) (lf 270367) (lf 270367)) (node (lf 48933703852103) (lf 136355146301546) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 7969849211738563002400) (lf 135805726941383) (lf 135805726941383)) (lf 3408193)) (node (node (lf 860197) (lf 15435874358) (lf 860197) (lf 860197)) (node (lf 1712209) (lf 1103473179177041956) (lf 1712209) (lf 1712209)) (node (lf 13503584176538450182222) (lf 7969876242132420296752) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3244399))) (node (node (node (lf 94568470126724) (lf 1032203) (lf 94568470126724) (lf 94568470126724)) (node (lf 11437512784544503480342) (lf 954873080621727816) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51133398278171) (lf 1130534361507938372) (lf 51133398278171) (lf 51133398278171)) (lf 2056381)) (node (node (lf 972878685320429716) (lf 94566456148012) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 13624713411) (lf 1117018059967332438) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 1044936278552674324) (lf 15369789635) (lf 15369789635)) (lf 3326235)) (node (node (lf 15100813469) (lf 12482723894) (lf 15100813469) (lf 15100813469)) (node (lf 128107132035271) (lf 1130512367516958732) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032805) (lf 7969786163542802956324) (lf 8121032805) (lf 8121032805)) (lf 3408201)) (node (node (lf 1053944578930204834) (lf 900822188511789114) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14698586323) (lf 1103478676869480486) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 936857586492899398) (lf 2007267) (lf 2007267)) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 548883) (lf 548883)) (node (lf 103915460010125) (lf 125356808634426) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307415701) (lf 1130507971483648042) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 7969885260326791331908) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 8043618171436002656284) (lf 5570256915) (lf 5570256915)) (node (lf 12953559213) (lf 126457259802696) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 6493920523659648335884) (lf 14832853205) (lf 14832853205)) (lf 3187075)) (node (node (lf 18143888236565) (lf 900814491930394668) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369543875) (lf 1035947769519194202) (lf 15369543875) (lf 15369543875)) (node (lf 128108474425509) (lf 7969849206241004863510) (lf 128108474425509) (lf 128108474425509)) (lf 3162411)) (node (node (lf 6778298403) (lf 1026937269984591926) (lf 6778298403) (lf 6778298403)) (node (lf 14027415749) (lf 1103478675795738646) (lf 14027415749) (lf 14027415749)) (node (lf 61030076604459) (lf 7969786164642314584102) (lf 61030076604459) (lf 61030076604459)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 1026922976333217803) (lf 2483134469) (lf 2483134469)) (node (lf 1958055) (lf 116561118134336) (lf 1958055) (lf 1958055)) (node (lf 53332287348821) (lf 1103492971191943216) (lf 53332287348821) (lf 53332287348821)) (lf 141303956299993)) (node (node (lf 10182981046450943836164) (lf 1116978477548617756) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 175926223028272) (lf 123159530176596) (lf 175926223028272) (lf 175926223028272)) (node (lf 8523538463) (lf 828752500785184780) (lf 8523538463) (lf 8523538463)) (lf 3211529)) (node (node (lf 103914386186381) (lf 8486484153190006341676) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736546106405347394) (lf 136354475212896) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 108203214755541699262988326) (lf 8560226083593100328986) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424567)) (node (node (lf 6912663591) (lf 1053962166686400566) (lf 6912663591) (lf 6912663591)) (node (lf 1062970471896088716) (lf 1130517866014703642) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1639370194860933164) (lf 828759099868315690) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3359079))) (node (node (node (lf 352267) (lf 8456421387) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 1035933475868033088) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 134705745166440) (lf 15101272277) (lf 15101272277)) (lf 1007707)) (node (node (lf 10805764245) (lf 10470015004) (lf 10805764245) (lf 10805764245)) (node (lf 7121298999747529801888) (lf 1008926169741606998) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1013430876934635680) (lf 828752501322055700) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227925)) (node (node (lf 4228112407) (lf 9150638997438796218412) (lf 4228112407) (lf 4228112407)) (node (lf 5436416069) (lf 1103463281961631756) (lf 5436416069) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 6494001601647080685604) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522881)) (node (node (lf 58827831877675) (lf 16643981366) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502259728) (lf 1103478676735262756) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974947) (lf 8560226095687728234544) (lf 974947) (lf 974947)) (lf 3359091))) (node (node (node (lf 139277) (lf 8043555121041219354652) (lf 139277) (lf 139277)) (node (lf 34638576115739) (lf 13422477384) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733373595) (lf 1103509465343000646) (lf 121510733373595) (lf 121510733373595)) (lf 2105533)) (node (node (lf 1269787) (lf 8264979109117012951084) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 126452293746774) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 828752501456273430) (lf 15504007331) (lf 15504007331)) (lf 3473693)) (node (node (lf 1335331) (lf 954868679756480566) (lf 1335331) (lf 1335331)) (node (lf 128107668906181) (lf 1130534357749841932) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608659657) (lf 936849888569327652) (lf 128108608659657) (lf 128108608659657)) (lf 3293515)) (node (node (lf 24741897609229) (lf 8412670162993851039802) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 1130507971215212582) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 972891881070067792) (lf 2023651) (lf 2023651)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 954857684640038923) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 1053944575842664506) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002017000365523092) (lf 1130517867088445482) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 7969930296323065118788) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 7822284264148849655836) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244535) (lf 136352864600136) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843421) (lf 7305577262904345001996) (lf 1843421) (lf 1843421)) (lf 3260675)) (node (node (lf 51129237069845) (lf 8412670155297269645356) (lf 51129237069845) (lf 51129237069845)) (node (lf 125908377215173) (lf 136354072559706) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229092) (lf 7305631313796454940698) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391789)) (node (node (lf 3020201989) (lf 1117009263874179126) (lf 3020201989) (lf 3020201989)) (node (lf 13624713357) (lf 1103500666028621846) (lf 13624713357) (lf 13624713357)) (node (lf 109412288176132714901618730) (lf 891813892429758502) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3162463))) (node (node (node (lf 4630814725) (lf 1008911876090232843) (lf 4630814725) (lf 4630814725)) (node (lf 4362477613) (lf 119859653066816) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769431) (lf 1103500667773452336) (lf 66526963769431) (lf 66526963769431)) (lf 141303956185305)) (node (node (lf 10537312389) (lf 119857237147676) (lf 10537312389) (lf 10537312389)) (node (lf 106115691421873) (lf 8634103163766457532500) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 828755799320117260) (lf 1843297) (lf 1843297)) (lf 3178765)) (node (node (lf 103914386137229) (lf 981879285223211052) (lf 103914386137229) (lf 103914386137229)) (node (lf 126457260597442) (lf 1035953267077333092) (lf 126457260597442) (lf 126457260597442)) (node (lf 135805726957799) (lf 8560027928508030550048) (lf 135805726957799) (lf 135805726957799)) (lf 3440955)) (node (node (lf 3288653861) (lf 1035951066443415606) (lf 3288653861) (lf 3288653861)) (node (lf 663631) (lf 1130496975696117792) (lf 663631) (lf 663631)) (node (lf 1941733) (lf 891813893100847152) (lf 1941733) (lf 1941733)) (lf 3539303))) (node (node (node (lf 9887580933094851559428) (lf 119855223881739) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 169328146415636) (lf 12885934144) (lf 169328146415636) (lf 169328146415636)) (node (lf 136904298930377) (lf 1130512370872401982) (lf 136904298930377) (lf 136904298930377)) (lf 2056379)) (node (node (lf 14563942551) (lf 954857684640120876) (lf 14563942551) (lf 14563942551)) (node (lf 9445602264933327044768) (lf 1117012562409111638) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9445746396616225063072) (lf 6494001592850987663380) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3227927)) (node (node (lf 35736342732817) (lf 1116987274044571692) (lf 35736342732817) (lf 35736342732817)) (node (lf 5973352521) (lf 1103473177566429196) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 8560036937906308562980) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 12550774955) (lf 7822284280641524072506) (lf 12550774955) (lf 12550774955)) (node (lf 5839167571) (lf 1103489671851704356) (lf 5839167571) (lf 5839167571)) (node (lf 1007699) (lf 936853188446388286) (lf 1007699) (lf 1007699)) (lf 3539315))) (node (node (node (lf 270353) (lf 837755296490635292) (lf 270353) (lf 270353)) (node (lf 11585104751532957909018) (lf 8634058121173113978952) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1126020867820175514) (lf 1103512764549021776) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1941725)) (node (node (lf 85232590957989897477251082) (lf 837764097147093036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 16643981398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139264549) (lf 828753600967917590) (lf 57731139264549) (lf 57731139264549)) (lf 3211553)) (node (node (lf 3422871587) (lf 12885426230) (lf 3422871587) (lf 3422871587)) (node (lf 1044953874296258756) (lf 1130496974890811412) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136355080093924) (lf 7305766427282834440228) (lf 136355080093924) (lf 136355080093924)) (lf 3244369)) (node (node (lf 59926672416781) (lf 1008908577555529786) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995625029) (lf 1130512369261789222) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056403) (lf 1071975470918910040) (lf 2056403) (lf 2056403)) (lf 3506557)))) (node (node (node (node (lf 1597603) (lf 116553870131211) (lf 1597603) (lf 1597603)) (node (lf 1450155) (lf 7822320312737077985344) (lf 1450155) (lf 1450155)) (node (lf 5973401623) (lf 134702523875376) (lf 5973401623) (lf 5973401623)) (node (lf 16712130791) (lf 8560226107782356140102) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 14227783764) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810589) (lf 8559955859918876213260) (lf 1810589) (lf 1810589)) (lf 3326211)) (node (node (lf 10477894764999764770828) (lf 9150539918246993887276) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369543813) (lf 8634103170363527299168) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 855785094605422618) (lf 1892455) (lf 1892455)) (lf 3375413)) (node (node (lf 94569074278532) (lf 125351037157430) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027366541) (lf 1130494776270176282) (lf 14027366541) (lf 14027366541)) (node (lf 9224444023324234498250) (lf 1044936279760633894) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 116554004594699) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 1103512762401538096) (lf 66526426865737) (lf 66526426865737)) (lf 9445854497302812360920)) (node (node (lf 954848892909928580) (lf 8634103132980131954716) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691323553) (lf 126458065109076) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944727638820388896) (lf 972878683977744396) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3162383)) (node (node (lf 8117414157133615890572) (lf 123156845821996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1646665) (lf 15301853284) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 891813892027105312) (lf 135805324288167) (lf 135805324288167)) (lf 3162431)) (node (node (lf 7046832167) (lf 1035953265466703926) (lf 7046832167) (lf 7046832167)) (node (lf 7449731147) (lf 1130517866417356832) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324327) (lf 1044936280431722544) (lf 69826438324327) (lf 69826438324327)) (lf 3506539))) (node (node (node (lf 95118293049477) (lf 15435874315) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437260579116744491030) (lf 8412670170690432434248) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1117015867454554312) (lf 1130534361105285182) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 208915397443676)) (node (node (lf 14564139157) (lf 1026915279751790636) (lf 14564139157) (lf 14564139157)) (node (lf 5033730115) (lf 1117015860944044118) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 828759098391920660) (lf 6778806307) (lf 6778806307)) (lf 3162395)) (node (node (lf 10625756967207516225564) (lf 981886979388424246) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 114912455614661) (lf 1130500272888872972) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755017) (lf 7010555471708161441828) (lf 66527500755017) (lf 66527500755017)) (lf 3227975)) (node (node (lf 129205167038635) (lf 105565599039546) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107619411) (lf 1044925281758674980) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 891820490707484740) (lf 679987) (lf 679987)) (lf 3424633))) (node (node (node (lf 5436088337) (lf 85767678771228) (lf 5436088337) (lf 5436088337)) (node (lf 102816351084699) (lf 8634085142770878251080) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321755) (lf 1103512766159634536) (lf 6510321755) (lf 6510321755)) (lf 8523800639)) (node (node (lf 120409073885339) (lf 8412580083304722071596) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042054213) (lf 8634085152666482901082) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 7969786155846221561878) (lf 57731139018789) (lf 57731139018789)) (lf 3359011)) (node (node (lf 12013838499) (lf 109956934729782) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 138001058529300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136355080077512) (lf 8781541981979301953572) (lf 136355080077512) (lf 136355080077512)) (lf 3424597)) (node (node (lf 11068532857727317475340) (lf 102263037804602) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51133264076821) (lf 1130517866820010022) (lf 51133264076821) (lf 51133264076821)) (node (lf 1728691) (lf 7674737351848366751806) (lf 1728691) (lf 1728691)) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 864776894657298443) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 981886981804605498) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544182333624451366932) (lf 1130534359494672422) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023543) (lf 8560262132181328658494) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 85770363125788) (lf 5570207763) (lf 5570207763)) (node (lf 12953559227) (lf 125357748158536) (lf 12953559227) (lf 12953559227)) (node (lf 6241820701) (lf 6051198665889813790732) (lf 6241820701) (lf 6241820701)) (lf 17248821441)) (node (node (lf 981886983818403986) (lf 900814489246040108) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111478853827) (lf 1026940570264436826) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134568224772871192612) (lf 1044936278686892054) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408169)) (node (node (lf 15235113123) (lf 109959619084342) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 1130488178931875862) (lf 15772246211) (lf 15772246211)) (node (lf 59930565173291) (lf 7010555472807673069606) (lf 59930565173291) (lf 59930565173291)) (lf 3277145))) (node (node (node (lf 303109) (lf 954865381221548043) (lf 303109) (lf 303109)) (node (lf 1564843) (lf 954868679890862144) (lf 1564843) (lf 1564843)) (node (lf 65426780905495) (lf 1130511270421233712) (lf 65426780905495) (lf 65426780905495)) (lf 206716307161176)) (node (node (lf 5704425491) (lf 116558702215196) (lf 5704425491) (lf 5704425491)) (node (lf 12953575611) (lf 9150566961834990714964) (lf 12953575611) (lf 12953575611)) (node (lf 8523571287) (lf 828750301761896460) (lf 8523571287) (lf 8523571287)) (lf 3547567)) (node (node (lf 88521223397517) (lf 11543429164) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687899719) (lf 126458870415456) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 7969849208440028119066) (lf 61029808136231) (lf 61029808136231)) (lf 3522869)) (node (node (lf 125355869642884) (lf 1008926169741606966) (lf 125355869642884) (lf 125355869642884)) (node (lf 990906280788394124) (lf 1130511268944838682) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7315742821) (lf 8560262118987189125158) (lf 7315742821) (lf 7315742821)) (lf 3457381))) (node (node (node (lf 145140366835716) (lf 126450683002891) (lf 145140366835716) (lf 145140366835716)) (node (lf 3959873587) (lf 1026926276613275712) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987481672) (lf 134703463465030) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 2056315)) (node (node (lf 1252047979033116695) (lf 128653330300956) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 106115288670369) (lf 136353669906516) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345441441) (lf 7305604288900155785236) (lf 141302345441441) (lf 141302345441441)) (lf 3326223)) (node (node (lf 2080595991) (lf 1026915281496997932) (lf 2080595991) (lf 2080595991)) (node (lf 5436416071) (lf 15704506474) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 8560145022098342395936) (lf 135805189808295) (lf 135805189808295)) (lf 3440961)) (node (node (lf 860209) (lf 126452293746742) (lf 860209) (lf 860209)) (node (lf 12396644407632502259728) (lf 1130494776941264932) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040943847) (lf 7969885249331675054128) (lf 16040943847) (lf 16040943847)) (lf 3285391))) (node (node (node (lf 253969) (lf 774704901438930972) (lf 253969) (lf 253969)) (node (lf 16711688377) (lf 981894675970048072) (lf 16711688377) (lf 16711688377)) (node (lf 6107586587) (lf 1130514570432561222) (lf 6107586587) (lf 6107586587)) (lf 2105589)) (node (node (lf 118759605059732) (lf 7084387488397454164012) (lf 118759605059732) (lf 118759605059732)) (node (lf 14161584323) (lf 125352782102614) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 7305766418486741418004) (lf 15369789603) (lf 15369789603)) (lf 3375389)) (node (node (lf 123708011454621) (lf 1116994970222805046) (lf 123708011454621) (lf 123708011454621)) (node (lf 128107668906183) (lf 1130517865075179532) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258185) (lf 8560081973902582349860) (lf 7047258185) (lf 7047258185)) (lf 3162443)) (node (node (lf 1417261) (lf 954865381355978810) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1130500274633703462) (lf 14295916739) (lf 14295916739)) (node (lf 2007251) (lf 972886383511928902) (lf 2007251) (lf 2007251)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 85770362912779) (lf 548899) (lf 548899)) (node (lf 130303739076749) (lf 1026922978078392378) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 1130511270018580522) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 8560181070686570725444) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 8412553052910864777244) (lf 10134659219) (lf 10134659219)) (node (lf 12953559197) (lf 1035937873914544200) (lf 12953559197) (lf 12953559197)) (node (lf 1810651) (lf 828743704692031500) (lf 1810651) (lf 1810651)) (lf 3195139)) (node (node (lf 18143888236557) (lf 954857684774584364) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 128657491050586) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 8560145016600784257046) (lf 125909316706469) (lf 125909316706469)) (lf 3195179)) (node (node (lf 368677) (lf 1035944469373550646) (lf 368677) (lf 368677)) (node (lf 14832771275) (lf 1130500273559961622) (lf 14832771275) (lf 14832771275)) (node (lf 109412288176133265261609034) (lf 8560081975002093977638) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 12482723851) (lf 4630618117) (lf 4630618117)) (node (lf 1958079) (lf 954868682575216704) (lf 1958079) (lf 1958079)) (node (lf 48934106603593) (lf 1130514568956166192) (lf 48934106603593) (lf 48934106603593)) (lf 141303956299961)) (node (node (lf 10537312403) (lf 85770363387932) (lf 10537312403) (lf 10537312403)) (node (lf 175926223028256) (lf 9150593983432754987092) (lf 175926223028256) (lf 175926223028256)) (node (lf 12913153246644708950046) (lf 7305649320498383061004) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3227913)) (node (node (lf 88521223348365) (lf 8634058105779951190060) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504854519879) (lf 15033417824) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 108203214782563847118569510) (lf 828752502127362080) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3522871)) (node (node (lf 1324114369164140578) (lf 14630469686) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1062970472298741900) (lf 1103509462390210586) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906726117) (lf 936849888971980842) (lf 15906726117) (lf 15906726117)) (lf 3408231))) (node (node (node (lf 614411) (lf 1026940568519524363) (lf 614411) (lf 614411)) (node (lf 102266595197074) (lf 128655746220096) (lf 102266595197074) (lf 102266595197074)) (node (lf 136903762026697) (lf 127555697860712) (lf 136903762026697) (lf 136903762026697)) (lf 1007675)) (node (node (lf 12416376981) (lf 837764092583657516) (lf 12416376981) (lf 12416376981)) (node (lf 9445602264933595545776) (lf 1026940568519524438) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214430691488) (lf 7305649324896429572116) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3277077)) (node (node (lf 253975) (lf 1053936879261270060) (lf 253975) (lf 253975)) (node (lf 57730333745221) (lf 1130484879725854732) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076843046387410583718) (lf 828753601907441700) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3547567)) (node (node (lf 10994520700901422022666) (lf 1032246) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15101206729) (lf 792723702625468452) (lf 15101206729) (lf 15101206729)) (node (lf 974931) (lf 8560262124484747264048) (lf 974931) (lf 974931)) (lf 3391859))) (node (node (node (lf 2214731789) (lf 8412490002516081475612) (lf 2214731789) (lf 2214731789)) (node (lf 34638576050203) (lf 1117002666804428872) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 1130534361642156102) (lf 120410684874907) (lf 120410684874907)) (lf 2007277)) (node (node (lf 50031738724379) (lf 8412553061706957799468) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 15704342614) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 7305649325995941199894) (lf 15772442819) (lf 15772442819)) (lf 3490077)) (node (node (lf 2617548835) (lf 1008911876090232886) (lf 2617548835) (lf 2617548835)) (node (lf 128107668971721) (lf 1103464382010146836) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 972878685588357156) (lf 136904835915977) (lf 136904835915977)) (lf 3342667)) (node (node (lf 59926403964965) (lf 116560715481146) (lf 59926403964965) (lf 59926403964965)) (node (lf 981901281160872082) (lf 1103489671985922086) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023635) (lf 1044949475108126800) (lf 2023635) (lf 2023635)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 981879282806915083) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 136351925076026) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834291348) (lf 1130522265135022122) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798679) (lf 8560226106682844512324) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 864776896133988380) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244511) (lf 13422805064) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101304989) (lf 7453151215494289850380) (lf 15101304989) (lf 15101304989)) (lf 3285391)) (node (node (lf 51129237069837) (lf 8486457131592242069548) (lf 51129237069837) (lf 51129237069837)) (node (lf 125907571875973) (lf 14630764634) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003056068993060733092) (lf 828753601236353050) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457325)) (node (node (lf 6778363941) (lf 116556688949302) (lf 6778363941) (lf 6778363941)) (node (lf 15906463885) (lf 1103509462121775126) (lf 15906463885) (lf 15906463885)) (node (lf 131407411962059) (lf 909828290939273254) (lf 131407411962059) (lf 131407411962059)) (lf 3211615))) (node (node (node (lf 10000375941) (lf 12885426187) (lf 10000375941) (lf 10000375941)) (node (lf 4362477585) (lf 8412724209487914467392) (lf 4362477585) (lf 4362477585)) (node (lf 66526426882121) (lf 1130522265537675312) (lf 66526426882121) (lf 66526426882121)) (lf 141303956185273)) (node (node (lf 14295474325) (lf 8412724189696705167388) (lf 14295474325) (lf 14295474325)) (node (lf 106115691421857) (lf 125358553464916) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510288977) (lf 828759097855049740) (lf 6510288977) (lf 6510288977)) (lf 3195149)) (node (node (lf 8117414157133615939732) (lf 8412724198492798189612) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 126457260597442) (lf 128658162139236) (lf 126457260597442) (lf 126457260597442)) (node (lf 131407277777095) (lf 828753601639006240) (lf 131407277777095) (lf 131407277777095)) (lf 3473723)) (node (node (lf 319525) (lf 1053965465221333046) (lf 319525) (lf 319525)) (node (lf 7449747535) (lf 1103478676466827296) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 909828291610361904) (lf 15906676909) (lf 15906676909)) (lf 3359083))) (node (node (node (lf 9887652990688889487364) (lf 15033171979) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 20669825044) (lf 1116998269160849472) (lf 20669825044) (lf 20669825044)) (node (lf 15101272265) (lf 1130514569895690302) (lf 15101272265) (lf 15101272265)) (lf 1007725)) (node (node (lf 14564139159) (lf 94563771793452) (lf 14564139159) (lf 14564139159)) (node (lf 9445602263833815416992) (lf 1026943867054456918) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859683) (lf 828753600833699860) (lf 1859683) (lf 1859683)) (lf 3277079)) (node (node (lf 53330676293661) (lf 900822184887795766) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047094345) (lf 1130494775330652172) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 828755800930730020) (lf 66527500755045) (lf 66527500755045)) (lf 3342661)) (node (node (lf 15772000427) (lf 8265006138411358617658) (lf 15772000427) (lf 15772000427)) (node (lf 6107603027) (lf 1103490771363348516) (lf 6107603027) (lf 6107603027)) (node (lf 1007667) (lf 972881985465417790) (lf 1007667) (lf 1007667)) (lf 3252619))) (node (node (node (lf 401425) (lf 864776894657511452) (lf 401425) (lf 401425)) (node (lf 11585104751532957843482) (lf 119860189937736) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224362949183415074970) (lf 1130534362313244752) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1941693)) (node (node (lf 85232590957989897410068490) (lf 7822284272944942678060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 1032278) (lf 1613893) (lf 1613893)) (node (lf 59930162520101) (lf 828759098526138390) (lf 59930162520101) (lf 59930162520101)) (lf 3244321)) (node (node (lf 87650737709102135901454371) (lf 1116998268757737526) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1044953874766045380) (lf 1103478675661520916) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 128108541542600) (lf 8560145024297365651492) (lf 128108541542600) (lf 128108541542600)) (lf 3342673)) (node (node (lf 59926403915789) (lf 1026922976333447226) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995624981) (lf 1103492970520854566) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056371) (lf 1071984267011932264) (lf 2056371) (lf 2056371)) (lf 3539325)))) (node (node (node (node (lf 106663500726404) (lf 123151745204235) (lf 106663500726404) (lf 106663500726404)) (node (lf 1450151) (lf 900825484362317888) (lf 1450151) (lf 1450151)) (node (lf 48934106488855) (lf 138001058758704) (lf 48934106488855) (lf 48934106488855)) (node (lf 16645021926) (lf 8560262136579375169606) (lf 16645021926) (lf 16645021926))) (node (node (lf 14161240211) (lf 864776898818342940) (lf 14161240211) (lf 14161240211)) (node (lf 34638576148511) (lf 1117009263874195540) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510305367) (lf 8781316788803793485836) (lf 6510305367) (lf 6510305367)) (lf 3350935)) (node (node (lf 10478164982626875817996) (lf 954857687458938924) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125908377182341) (lf 125359358771296) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 882806692369694746) (lf 61029942616135) (lf 61029942616135)) (lf 3391797)) (node (node (lf 125355869642914) (lf 128649974693942) (lf 125355869642914) (lf 125355869642914)) (node (lf 14832771213) (lf 1130496975293464602) (lf 14832771213) (lf 14832771213)) (node (lf 9224444023324234498218) (lf 1071957877524906022) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 1026937269984591883) (lf 13221798021) (lf 13221798021)) (node (lf 450611) (lf 9150593972437638709312) (lf 450611) (lf 450611)) (node (lf 66526963769417) (lf 1130534360165761072) (lf 66526963769417) (lf 66526963769417)) (lf 9445854497302812360888)) (node (node (lf 1237015) (lf 125354795368476) (lf 1237015) (lf 1237015)) (node (lf 141300197744817) (lf 1035944470984310868) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709890961617) (lf 1044936278015803404) (lf 123709890961617) (lf 123709890961617)) (lf 3211535)) (node (node (lf 2214846491) (lf 1008900882987483180) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 128658296356966) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 936849888300892192) (lf 128108608413863) (lf 128108608413863)) (lf 3277119)) (node (node (lf 860199) (lf 1053967664244621366) (lf 860199) (lf 860199)) (node (lf 647239) (lf 1103500666699710496) (lf 647239) (lf 647239)) (node (lf 69826438291535) (lf 1071957878195994672) (lf 69826438291535) (lf 69826438291535)) (lf 3539307))) (node (node (node (lf 10537246853) (lf 126452293746699) (lf 10537246853) (lf 10537246853)) (node (lf 11437512784544503578662) (lf 8634031099575349706824) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1103490773510832196) (lf 1794139) (lf 1794139)) (lf 2105595)) (node (node (lf 14564139169) (lf 1035922479140749356) (lf 14564139169) (lf 14564139169)) (node (lf 5570601027) (lf 123153758814294) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 7969786154746709934100) (lf 7181492323) (lf 7181492323)) (lf 3195163)) (node (node (lf 10625756967207516225552) (lf 1008908577555300406) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119310502125765) (lf 134702523580428) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121032807) (lf 7231916400593078714404) (lf 8121032807) (lf 8121032807)) (lf 3260743)) (node (node (lf 12550758563) (lf 9150449853951027707962) (lf 12550758563) (lf 12550758563)) (node (lf 5839151171) (lf 1103512761596231716) (lf 5839151171) (lf 5839151171)) (node (lf 13651140118577370775602) (lf 936856486981271620) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 3449251))) (node (node (node (lf 5436219409) (lf 981870486713974812) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150620029098) (lf 123158724870216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869909) (lf 1130534363923857512) (lf 6241869909) (lf 6241869909)) (lf 8523735103)) (node (node (lf 120409073868947) (lf 8486367059599694495788) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042021381) (lf 123159932829786) (lf 55531042021381) (lf 55531042021381)) (node (lf 59930162274341) (lf 855785094336987158) (lf 59930162274341) (lf 59930162274341)) (lf 3162407)) (node (node (lf 15235063971) (lf 981894675969933366) (lf 15235063971) (lf 15235063971)) (node (lf 12175328513094792527882) (lf 1130514567077117972) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 8560199067492894195748) (lf 1925227) (lf 1925227)) (lf 3490133)) (node (node (lf 11068532859376786243596) (lf 8265123232001670463546) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48933972254741) (lf 1103500667102363686) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 7969885257028256448574) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3441023))))) (node (node (node (node (node (lf 548875) (lf 85767678558219) (lf 548875) (lf 548875)) (node (lf 130304007577765) (lf 123157785346106) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544200348022960848916) (lf 1103478677137915946) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8523817079) (lf 8781695118660283990078) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 7084387479601361141788) (lf 1812127763) (lf 1812127763)) (node (lf 12685107373) (lf 9150611991234194735176) (lf 12685107373) (lf 12685107373)) (node (lf 12839366271999406669852) (lf 6124985642184786214924) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141303889002688)) (node (node (lf 119859250946194) (lf 8633977040986658373676) (lf 119859250946194) (lf 119859250946194)) (node (lf 125907571876035) (lf 8634112174264247173210) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568226422339960868) (lf 1071957876451164182) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3457321)) (node (node (lf 8338730055520019054755) (lf 116554004594742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772377291) (lf 1130494776001740822) (lf 15772377291) (lf 15772377291)) (node (lf 61030076801099) (lf 7305703377987562766374) (lf 61030076801099) (lf 61030076801099)) (lf 3342681))) (node (node (node (lf 565253) (lf 102260353220619) (lf 565253) (lf 565253)) (node (lf 1958059) (lf 8265096213702441074752) (lf 1958059) (lf 1958059)) (node (lf 103367511405016791359471638) (lf 1103490772168654896) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 206716307046488)) (node (node (lf 5704491029) (lf 1026906483659030556) (lf 5704491029) (lf 5704491029)) (node (lf 12886466746) (lf 8412724220483030745172) (lf 12886466746) (lf 12886466746)) (node (lf 8523571279) (lf 7231844329804901122060) (lf 8523571279) (lf 8523571279)) (lf 3383707)) (node (node (lf 86322065875085) (lf 94566456410156) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687883331) (lf 1035951068054077536) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 7674728324857902694426) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359031)) (node (node (lf 1368103) (lf 1026940568519524406) (lf 1368103) (lf 1368103)) (node (lf 1062963874826322060) (lf 1130512368456482842) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7315742765) (lf 8781623047872106397734) (lf 7315742765) (lf 7315742765)) (lf 3506533))) (node (node (node (lf 106507) (lf 128649974693899) (lf 106507) (lf 106507)) (node (lf 3691405331) (lf 8634112159970596012096) (lf 3691405331) (lf 3691405331)) (node (lf 123709622493385) (lf 118759604838488) (lf 123709622493385) (lf 123709622493385)) (lf 1040507)) (node (node (lf 10256777044239291965458) (lf 1053928083168247836) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 141300197695665) (lf 14228111444) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345375905) (lf 7231844334202947633172) (lf 141302345375905) (lf 141302345375905)) (lf 3178773)) (node (node (lf 4228112411) (lf 126455380754476) (lf 4228112411) (lf 4228112411)) (node (lf 5973286983) (lf 1117021358905032810) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 8560262115688654241824) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473729)) (node (node (lf 1333122667527847972) (lf 15704342582) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1513254010252492816) (lf 1103475378200330276) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16040935654) (lf 8560181059691454447664) (lf 16040935654) (lf 16040935654)) (lf 3309935))) (node (node (node (lf 647185) (lf 6862963500321660567580) (lf 647185) (lf 647185)) (node (lf 16644571321) (lf 1008916274136924232) (lf 16644571321) (lf 16644571321)) (node (lf 6107521051) (lf 1103496271203270726) (lf 6107521051) (lf 6107521051)) (lf 2105581)) (node (node (lf 118759605141654) (lf 7822257251347178405932) (lf 118759605141654) (lf 118759605141654)) (node (lf 15235326147) (lf 1053968763756265558) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 7305793440084505690132) (lf 15772475619) (lf 15772475619)) (lf 3391773)) (node (node (lf 15101075617) (lf 102263037575222) (lf 15101075617) (lf 15101075617)) (node (lf 119311039013061) (lf 1103500665357533196) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121032777) (lf 855785095276511268) (lf 8121032777) (lf 8121032777)) (lf 3195211)) (node (node (lf 26941055131685) (lf 8043735281518988918842) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 134702523793446) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 1044943977549987910) (lf 2007219) (lf 2007219)) (lf 3219847)))) (node (node (node (node (lf 9518817198302440800260) (lf 94561624227851) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 6936768500368374268044) (lf 1035930177333149754) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834406036) (lf 1130512369530224682) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 7674755369545411149892) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 102265050841116) (lf 10403094675) (lf 10403094675)) (node (lf 12684992669) (lf 128656283091016) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 7010429357724455305228) (lf 14832853149) (lf 14832853149)) (lf 3227907)) (node (node (lf 51129505521691) (lf 8043735273822407524396) (lf 51129505521691) (lf 51129505521691)) (node (lf 14295834821) (lf 9150639022727563657306) (lf 14295834821) (lf 14295834821)) (node (lf 128108474179749) (lf 7969876227838769135638) (lf 128108474179749) (lf 128108474179749)) (lf 3244331)) (node (node (lf 6778363941) (lf 1053958868151468086) (lf 6778363941) (lf 6778363941)) (node (lf 15906513099) (lf 1103490770423824406) (lf 15906513099) (lf 15906513099)) (node (lf 109412288176133265261609002) (lf 855785095410728998) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539291))) (node (node (node (lf 2483200005) (lf 954868679756480523) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176731369638) (lf 1008911876090413120) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 66526426882133) (lf 1103496269726875696) (lf 66526426882133) (lf 66526426882133)) (lf 136905775456473)) (node (node (lf 14295408787) (lf 8265123215508996046876) (lf 14295408787) (lf 14295408787)) (node (lf 175926222913568) (lf 1008922873220038740) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913288357932333383710) (lf 8560027917512914272268) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3260681)) (node (node (lf 103914654638221) (lf 119858310889516) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736550504854511682) (lf 1117015861346893920) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608643271) (lf 7305649331493499338784) (lf 128108608643271) (lf 128108608643271)) (lf 3359035)) (node (node (lf 15503515811) (lf 1117012562409111606) (lf 15503515811) (lf 15503515811)) (node (lf 5436465227) (lf 1130534358689366042) (lf 5436465227) (lf 5436465227)) (node (lf 1941739) (lf 855785096081817648) (lf 1941739) (lf 1941739)) (lf 3424615))) (node (node (node (lf 1155085) (lf 1053962166686400523) (lf 1155085) (lf 1155085)) (node (lf 20669939748) (lf 1053947874377547840) (lf 20669939748) (lf 20669939748)) (node (lf 14564368585) (lf 134706147819630) (lf 14564368585) (lf 14564368585)) (lf 2056427)) (node (node (lf 14563860629) (lf 864785690750533676) (lf 14563860629) (lf 14563860629)) (node (lf 9445602264933595545760) (lf 1053962166686400598) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214430625952) (lf 7969732111551181389844) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3162391)) (node (node (lf 516127) (lf 136350985551916) (lf 516127) (lf 516127)) (node (lf 5973286981) (lf 1130488178260787212) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266164902) (lf 7305658340891777351716) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178821)) (node (node (lf 10994736873683535806474) (lf 136347898544182) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15034097864) (lf 134702523777060) (lf 15034097864) (lf 15034097864)) (node (lf 974899) (lf 882809992917844030) (lf 974899) (lf 974899)) (lf 3424627))) (node (node (node (lf 3288473613) (lf 8633850931400998748188) (lf 3288473613) (lf 3288473613)) (node (lf 32439015923739) (lf 109959619199048) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020867820241098) (lf 1130534361910591562) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2007261)) (node (node (lf 85231410240267290920763402) (lf 8633913990591875072044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 1117021358502264918) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 7969732112650693017622) (lf 15772442787) (lf 15772442787)) (lf 3522845)) (node (node (lf 2885984291) (lf 1026926274868150326) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211819716) (lf 1103473178103300116) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136904835899593) (lf 1044936279626416164) (lf 136904835899593) (lf 136904835899593)) (lf 3178833)) (node (node (lf 26941055082509) (lf 954865384040333370) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1130511269750145062) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 1071971072872398928) (lf 2023603) (lf 2023603)) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 11543085067) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 12483280954) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106587207) (lf 1130531061228175402) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 8560262135479863541828) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 8265006121918684200988) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 1008922871206690900) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810645) (lf 7674512144379207122956) (lf 1810645) (lf 1810645)) (lf 3293443)) (node (node (lf 18143888187405) (lf 8634031084182186917932) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674949) (lf 1117012562812010586) (lf 15369674949) (lf 15369674949)) (node (lf 9003074083391570215076) (lf 7453250302382673575962) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506477)) (node (node (lf 125905692565667) (lf 119852807929910) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832771269) (lf 1130534358420930582) (lf 14832771269) (lf 14832771269)) (node (lf 131407411962027) (lf 936849888703545382) (lf 131407411962027) (lf 131407411962027)) (lf 3277151))) (node (node (node (lf 11074117765) (lf 105561572507659) (lf 11074117765) (lf 11074117765)) (node (lf 12953460909) (lf 8486511185782886891584) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332425) (lf 1103509463866605616) (lf 53332287332425) (lf 53332287332425)) (lf 141303956054201)) (node (node (lf 14295408773) (lf 123155772080156) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389089) (lf 9150611997831264501844) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510288929) (lf 882806691430170636) (lf 6510288929) (lf 6510288929)) (lf 3244301)) (node (node (lf 8117414157133615939724) (lf 8486511174787770613804) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15436677319) (lf 1053967665586847844) (lf 15436677319) (lf 15436677319)) (node (lf 131407277777063) (lf 8560036935707285307424) (lf 131407277777063) (lf 131407277777063)) (lf 3506491)) (node (node (lf 7046750245) (lf 15033172022) (lf 7046750245) (lf 7046750245)) (node (lf 5302214727) (lf 1130500274231050272) (lf 5302214727) (lf 5302214727)) (node (lf 1941677) (lf 936849889374634032) (lf 1941677) (lf 1941677)) (lf 3391851))) (node (node (node (lf 9887652997286160605194) (lf 123153758814219) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 30239992635415) (lf 954873077937373256) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950553) (lf 1130517868430622782) (lf 16711950553) (lf 16711950553)) (lf 1007709)) (node (node (lf 12416458901) (lf 981879282806997036) (lf 12416458901) (lf 12416458901)) (node (lf 1597507) (lf 1053965465221333078) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 8560036929110215540756) (lf 6913040483) (lf 6913040483)) (lf 3293463)) (node (node (lf 10625612834976808796176) (lf 954865381221548086) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7047159881) (lf 1130496974353940492) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498697) (lf 7305676355290286866468) (lf 57731273498697) (lf 57731273498697)) (lf 3162439)) (node (node (lf 102815948431523) (lf 8412580091001303466042) (lf 102815948431523) (lf 102815948431523)) (node (lf 5704933443) (lf 1103500666968145956) (lf 5704933443) (lf 5704933443)) (node (lf 811091) (lf 1044939579503476798) (lf 811091) (lf 811091)) (lf 3375481))) (node (node (node (lf 663569) (lf 900805692213346332) (lf 663569) (lf 663569)) (node (lf 11585104749883086422042) (lf 981894678385999944) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1126020317460381850) (lf 1103509466550960216) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1810621)) (node (node (lf 102814874558611) (lf 864785692227010604) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734143692867) (lf 136347898544214) (lf 46734143692867) (lf 46734143692867)) (node (lf 55531981545509) (lf 7305703369191469744150) (lf 55531981545509) (lf 55531981545509)) (lf 3277089)) (node (node (lf 11208532131) (lf 105561572507702) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1130500273425743892) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 7453376408669798318116) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3277139)) (node (node (lf 11068262641749675245580) (lf 1053944574500323386) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 46734814781461) (lf 1130514568285077542) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 7305793463174249873470) (lf 1859795) (lf 1859795)) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 125351036895243) (lf 1089541) (lf 1089541)) (node (lf 1564849) (lf 8265042170506912530496) (lf 1564849) (lf 1564849)) (node (lf 5839151127) (lf 1103486374122078256) (lf 5839151127) (lf 5839151127)) (node (lf 2039929) (lf 8781695123058330501190) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 8265042150715703230492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 116556688965716) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523620443) (lf 6272586616372495335436) (lf 8523620443) (lf 8523620443)) (lf 3416479)) (node (node (lf 10478164980977407000588) (lf 1008900880974135340) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 9150612004428334268512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 891813891624452122) (lf 61029942616103) (lf 61029942616103)) (lf 3424565)) (node (node (lf 1026915284114751620) (lf 704566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906513037) (lf 1130500273828397082) (lf 15906513037) (lf 15906513037)) (node (lf 9224444023324234301610) (lf 8560145025396877279270) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375461))) (node (node (node (lf 882795696851353733) (lf 14227767307) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 483379) (lf 1008911878103760960) (lf 483379) (lf 483379)) (node (lf 12691792317210438565960) (lf 134702926594110) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 9445854497302812229816)) (node (node (lf 47832447049751) (lf 1026906485403975708) (lf 47832447049751) (lf 47832447049751)) (node (lf 141300197744801) (lf 128657088397396) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709890896033) (lf 8560262104693537964044) (lf 123709890896033) (lf 123709890896033)) (lf 3244303)) (node (node (lf 2214846487) (lf 8486529189186280128556) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 136354877866086) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526599) (lf 1044936279357980704) (lf 131407143526599) (lf 131407143526599)) (lf 3350935)) (node (node (lf 401445) (lf 15301640246) (lf 401445) (lf 401445)) (node (lf 7449731143) (lf 1103509462792863776) (lf 7449731143) (lf 7449731143)) (node (lf 1648378493627318350) (lf 8560145030894435418160) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3195245))) (node (node (node (lf 11610988677) (lf 15704342539) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578646) (lf 116561655005256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869907) (lf 1103496271069052996) (lf 6241869907) (lf 6241869907)) (lf 2056429)) (node (node (lf 101165808402580) (lf 1053936877918666796) (lf 101165808402580) (lf 101165808402580)) (node (lf 5033746499) (lf 1053967664244621398) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 8560081965106489327636) (lf 15504023779) (lf 15504023779)) (lf 3244315)) (node (node (lf 10625756967207516209168) (lf 1026922976333217846) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 128106595147973) (lf 1130507969470382092) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274569) (lf 7305703376888051138596) (lf 7047274569) (lf 7047274569)) (lf 3293511)) (node (node (lf 15772115115) (lf 8043681238323460374586) (lf 15772115115) (lf 15772115115)) (node (lf 5839151123) (lf 1130534359360454692) (lf 5839151123) (lf 5839151123)) (node (lf 2023669) (lf 972885284000301124) (lf 2023669) (lf 2023669)) (lf 3473785))) (node (node (node (lf 1204243) (lf 1008892084880850972) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 9150593976835685220424) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869853) (lf 5534689831825006821388) (lf 6241869853) (lf 6241869853)) (lf 14093884496544902529086)) (node (node (lf 102265051635858) (lf 8633941012189639344172) (lf 102265051635858) (lf 102265051635858)) (node (lf 11953868501719538221060) (lf 9150593986731289870426) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13134568226422340206660) (lf 891813891356016662) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3227943)) (node (node (lf 11476983971) (lf 1008916274136809526) (lf 11476983971) (lf 11476983971)) (node (lf 12175328519692063694858) (lf 1103509461987557396) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 61030211084387) (lf 8560262117887677497380) (lf 61030211084387) (lf 61030211084387)) (lf 3539285)) (node (node (lf 97318390292645) (lf 8486484160886587736122) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132995510293) (lf 1103509463195516966) (lf 51132995510293) (lf 51132995510293)) (node (lf 2040053) (lf 8560181067388035842110) (lf 2040053) (lf 2040053)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p30339 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d82774cee900d13c9e01b82011e4b05e40cd4e5180d20f2c72886ba9e4730241368c209e43193c32981ff03c53c7e0358051008a3c7634586b69e3709b40e64f19893a2c8278bc04b03993c5611982ae9e130a5c1554efb8ff61cc63f687309de70b841984aef840a3bb24fbc16709a527263ed87448d3b1a743ba478b86822e922f0c5e10f162bbc328864f1356272425289f69ca719f45cb4c418c462c0632d87d90fda1faa577c29f0c9e2d12573c7210e0f1f243834a4f80c204ea4fbc64f133a0a7c57846a38d461df22f0c5e10f17194432786531402394c25289f68bc31784779472f8c0e188a2f0c645048a17840c48efa819b03345f2469f8fda1e2a2f0ca4f0c260914322869f04e61cbc39987f90fba1c6c395824f04ba06440d58aef0bc217c432f8b01188219443278b07094a2b9a580c6510c9e2c042528ade988315a4289469f8c261914122869e949f0914322864f149e2d1c306869e949f09143278f09149e1914139872f0ff21c6c1328c410452087c5f48f1118393c263278ef3168a191412282730e661f74395872f0ff21c6c7848f139cf23c460d9824e95df193c5a38651161e12945774f0f8c1a188c12e81bb05551f6e3ee87da9e1b1b0c03447798fda1de2785c23f04a13c265d48e9985563a643974f07847e093a782cc550776316a780c64f0ca6078c00b8ea49dff1944329808f024e04125d4c245053e09ca364c6c90fce1aaa5cecb9d0b162ea2767c3d51c8d3aee1148ebb03722fa2763c3bd07723bfa75dc231037208b40664eb982ee066a634c65304ca0a9a5a8c23f1df51c2e3f2870a8d5b1ab45a88b56979319443278c111ce6303a5d8cb630042014a37fc1710a4a06b2378c7d50dfd1ab60f781e917911a4637a868b8faa1ab2066ceab0452194c78080750d221a2c0d28ebb17360a9c5d882a9027a03345b8810b1d8d1a2e114869100ea3aac328864f170e1a2c09f814517622e6c7528ed3044a00647678b5517c20e240f48bf70b162522348c04b044a2f82345c229170e3aac780865300d21aec35f868b0d221bc4369822517c231a475c8bb098d331a432986510c9e030c15382a902ba108424e84a117e62c44739858b17ed3c0e0df8bc49e03194432783bb077e3bfe5fb8e7317e53bf60348ed9018d31a603f808718d13bee1278e8f04e53be63fc872e98d33a945cd4b638ca2193c7398b63072231a277bc24f1deb3a843114b5183ce2d42779c64f138d3bc65fb852518c91ad63f386b49ddf2fec1c88b549d7f19443278b9b175214947398ba69c8f177432d8e470f951e7e2ee8ebf0f3d3bb601b80629dd71f9c3864ee98d761f943594ee787760efc6324ee58ec21a76034869d0d893b8e3488ee18d7e01a23afc7d50eb51c0e38187990ebd3b7e7698bb69dbb30b47398c288d2b1a540344edb8faa1b4a76cc6d30faa1afa34ac6950d813b5e024804b17393b560968eb08d9f1f943674eb580d23ad435446e18f8a1b8234ac6950daa0302769c1251d891bf63f286fc9da31f9c36e4ecf8cc6197c11282148eaf1f943ab4ecd8762052403486bb0d7e1a2c348876f0eb60f1424e83289d971af40344ec98de20562763c15700d23ad43784ec58ca619440814ec3843e0b52380c6d50f8a1c02760c6cf0fca1aa275fc7f90f951a6634c87029d7b1fec3dbc7ed0f6d069632986511d6d06760ce801303493aee3298eb9856e0a9a75bc095020d3ad63f286ba9d670424085810d17062dac758c03500c53abe328864f077a0ee4756cc6d1ce631ba755c229043e3aa660281b918793a9e303867f1c7218823fbc0150036066a353c60f0cfe1fdc35387e98fd2196a752c6530ca2041a751c435124d38ee3038e3a8e5b180c187849708191a96352872c8d3f09cc39787310d4e1a7c38d87d70e52093c31181b704b93a3e747872e830706040c185fc8d471a8c3f04e859d0a1cba750c7d90e3b1fb438e46a18fb61a843a282aa9d3f08c41554e9d8d161dbc1e34e9b9cc2007274cc6a70e813a5e156825f1d2b1d04393c7f90e4d3a4e05a81348e3f1c7c15686a10e893a463fb8e8f8ff21c6a746c2511cc7196c731871e9d1708f40d5825c8f9f1f3c2ee477b8fba1dea3c4c7890ff21b92744c78d0f3a1cda743c7f90f113a163fc87d69d07059426947818ff21e02740c6e91cff1f7438f4e7d851a19e2344c2ff001e1d3c3f286889cf718042888673081939e6309829b04b939de0bd81791ce139d613f82251ce139ce17483888c871a0432142838ca60a1c1414e718ca60a0a39dc7e50e7539be14586789cdb1d74735c7c50da939a6199852f8a5e14e42fe4e678a0e399632d87a31cc71f743f74e6182f605f42fe4e5f8c76186c19c4e5d89260ea272dc61b0c811e4e3f287929cb3124c1d64e5788a6190a72ac5ff0c85394e3278653142539463f2876e898f131c25f86789c9f0d6c726c2e10665392e24d828f0cf1392624d86789c8f1fe43f44e458c461404721c7d90f431fb43d04e418be6179471fc5b71c7b124c33c4e3b8c4619fc71cc7d71c6f1fe43fb4e35813a0402719ce33155610bc56c4e33886610e454d4e318c1a1892717c3e507ce0072716c6251c57173c1274e298c9a09141498270943f38a42198435143d38a650e843d145d389e713897b087a2662713c433086a25fa712c1ab038d) (ReplayFast.packedGroup 6 0x51c02480690d7a1f9c3b3870d0dba015c151800d1d59022602b86510be217a42a88eff0112022e2928b0881131af43f3870d0dba051c02b80490ca219143278653054609b40b88a01140a03cc07a81cd13fe19ec7598083011602240f285a70a46391c5c181151daa2daa766c5251ddd0036006837a98f31d645e8c7e70ecd0c9e1e18057009219443278327076631e45f58c53029239cc62a80690d7a1f9c36e876717a20dea63cc32700ae088477f86510092051c03480570ca63cec1a98f451d9a09b4502867d028e012402b86bd0fce1b7476c8f5301a631e2766c6bd0fce1d9c02b80491d993d1619d8f3f85ae0cc279dc6bd0fce1b7435d87e50d52051c02b80491e7609b479ecf5d01e93cee328805709620a8a77fc651096231b21bfc37f18152f4632786511ce6015c02486610cbe002c07881b502122f4457783a89d9b0dec585c21b179112c633e8b14864f015c02486510be217a419083b1068a08842a8832717d61d3c0a4852500d22c2c35d86bf0fca1f543b7875b07961284766432784420d141d88057009203ac328864f028e01a435e86bf0d821f9c3ea87c50dba1d6c3cb8ecd064e0e2400c821b019212c2193c6bf0faa1d6c35e87e70ece17a419085f10aa20ec402b8049064e309477f837b1de13bfe1d880570bd20c842f88551064e1af43f3876700920dec63743278ca20b7c1938c6f1ddf19f45854ed98786197433084cf00ae19443298bc1054612e479d4ecd86420ca419682d705be2fbc7788c6e9d531f9c3b3837a98c7086c6054c5b845a1d3a628c0691db2030a5fdc045000a0ca25f7c6510c9e0e225efc21b18252d8e1a583c48d5b06e40de8f3c854730641118c05036a2f7a02bcbfb1ede015c15186ad16c601ac03b82291e7d2d8e02b8bfb1ede0a8c3568eaf0292012403486bb0fca1acc3b78bef045230847a38b630e7a3cfa5f7c21d05452ec603486bb0fca1dbc5b1c345078d1ab60a4804904da0874754821d1eda3abc03486bb0fca1dbc359864f0ca239cc3298c6d187a2d8c3568a1696c73d5c39ec1e91eed0a8e02b8f6f17f60a8c39e807500d601dc79f821f17611cf65fd8f6f00ae0a8c3a786510c9e0e2417182d71ce63abc0a4804900d21afc3ea875b0e7a087c7b28bef0a4a033239ecbfb0e9e3d1c5f58eff18a10a8e328864f07120b8c16b85e91ce617c42a88eaf02920124329826d054601a4035807716c63d5c33e8a0f0a4a3bba151c1490ca63dc436087c50e7a1afc3ea875b0bd217c42a88eaf180a31b463182a30682129419440cd819a2fa2356c3450d590a8e3298a0f03560a8a356c49f0789015e02b86ad044608a460546ad80ae1ab4112821b17d630360dc8c208e9f3aac62d46ad80ae302c10f8f6a80af3dbc5fd8eaf0292012433186510cbe193c1c4801b002a0b5c1718057044608747a28c0d18123b34013834100ea3d54034804f0d7608543f286b30e9e015418086ad09e2067a02bcf6f0ca2193c1c4801b0ca63dd410d81e300ae3aa603a807717632d6c1c88c3080af07945fd864f0ca23dbc1c482e31d5e05243298ea90cfa3de41e18391142e012403486bb0fca1acc076805717622d542928f729ef3198432f8653075a01847bc88ca9eeb3dbc328864f07120b5c5fd8f4518323b347ba806b1ea93a760348e9d0d753de60768a169eef008402a4f758cfa2fec7578049029201a436187990f8e3d145f085250b813dce03486c30f321f1c2e04f5f80ea3d7a7b7cbfb08ce3dcc6088f6f18aa08a410f8f629ee7088c10d8f629ee319f450b4f6f88ce31bc1368f6d8cfa194c50b4f678d161c3a771c3af05be30961a2832a97f72fec115822108ce052402486510c9e3d9c739839107160e2416b8b5b0c9e171c28d8f6517df0ef47718bee96b701d40358b5a97df1d6c195834117de06e46124f6b98123da60dc8be09ecf08ac1108f6297f708ac11084670ca2193c7b18e7307120b5c7b38bfb037230c27b3cecd1ecb2fcc0dc8c289ec730b47b0c1b917ed3d7e10f8c2c9ebb000c0224ecd809201dc1a28ecc9eb7130c1e74f5988422e5a7abcb6b072231d279fcc5716be119c79f4f5596ae304c233839118213d4e5cb8c5b010e09b407a4f51800a01127a7c33b00893d36739837f18a93d2e32886531e9309b433e8a049d672f0462d8eb304da079407a800903991b1636280689d5b19443278eac9e8f19443278c531ce6119c62a4f4588ce2f22729c421018512c676b86510ca612c450280f5010e394a258cf2d04da2e2433e842109613d0e01280448f17023405d45878bc22e745d743818b160e022c0cba5004e0d0402243798d161dca006c26d0016003407a837903a1108e16b82e308421e2c194426b8cfa021c23385870b0203d407884af096209ac2418423083e391a773cee718da0edc6374f418d7601a279fc39118a93cf661c853518513cee13689fc9e6f39cc6294f21973606e45cf4b999e4206d45cc4eff8a4a3cda1bfc58b06fd1f363f687cd0bb92f7e60c8f2117bd2dc6010802316aa3bfc5b84f39804e0d440224ec78ca2193c7634f3786820caa79ac4b907953abe1e08eae9e670ee40344f31984209645c647118f321c42796cf2d175d3c860bc8f209ca312e41d98e509e5f1dbc1e54f2d84da30623a9c7d50ea53cae0bc82149e53086c5f047618e7e)) (q (ReplayFast.packedGroup 6 0x1a343698f6b0cc2198e7298b868cc319443298107011e01fc0b8800f004606e45bb4587845602240e6c0091e41022600485e10ca2193c329822101122e8c3a78107003207342c584af871231520e6cc630113087400486510c9e194c04481cd1ce60e061c48ba70032041a0e6c221095e086c0d2814f011604545fb8b910cfa09644e641158ca2194c083807f034a00242f0804d0776162c5f08b8904b2030436a87c50d8201a4039806b17663b4c5ab408b829e1944329810700fe069460c838100963abc36a87c50d82073403440898bd208842f883210aa20024328864f029e022c1bb838900320b5c1718ea5174a2ebc75f8341077e19f4195885d0eb61f5435f806900d602241c88b4e811717a411085f10642154400485e11dce161c0d2821b0116012c330858b1de22e4433e81148cc31944329810700fe06940a78b971eb2301412c8efd039b01cc03581cc8b0f086c291c0090b0d04562108aea811717a42f883210aa2045404544af801217845d78b9b17322e721c0cb9704d63012193c14b172e2e44151c58b171109ae12c80c0839b2f047698b6a822b30642928be0811730645f08b890cfa09644e24089801201cc035807717762d947698baa80af0114194800d8eae1aa2004c6510c9e015c004807500ee00340448b5b18620e447af822d1d5608a42578be518520894604858b008606f40458a728113087c006c00900ea015c00681150a46087408a8057001201d40358077001a02240e68b5f0e9e2fac1c88c550b1609ac08a800d0e9e015c004807500d601dc0448b5f072231542c586510c9e010c0de8a7306c63162135cbeb0e9e19442f885e90c9e15446298525160d073608a80571e96073408a826d001a301402b800900ea01dc00680890ca2194c02181bd13be0d8c63e41cd8ca6194402b811504da00342f885e90aa227fc006865100ae193c3298a01140a16ec60281ab12b5045602b800900ea01dc0068089022a308461e8c09044619f45f28ea91852002403a80570ca2010c0de808b14ed0456631821d00123ca403b800d0546015c03a8089022a3bfc33e821b0012015c3288043037a29dc1b18c16822b19442f885e9064214942a88eee811330c462b8c751e962f7a006c00900ea00341108bc9184209b41158be5011230a4004807500ae19443298043037a277c045c36318710226110800900ea2f24610826d001201d40398bb700ae19443298c1d01a219144f8400d801201dc03a8c3118ae2f7c136800900ae1984328865d0ca6010c4ef826b08aa1322004c0091d5e08ac004800d03723b1a006c089001200341dc80cc801b0ef4004c00d1d76015c02486510c9e052403486bd0fce1d9c0e6800901160e0408a408b8012073404581490092003403486bd0fce1d9c35d87e50d66015c3318c570e9e0c9c62a83910e7a2d7a331cead00110e06136867a80130734004822300ae306476c8c0a84df0d8c29e8336839b08ac004c00d186a002402b8f2d03720032004c149001103ce3278eb2801309bc0068057009201a435e87e70dba1c340dc8beb04da03d40798009021207340f281e903ce2d547768bc484df304c006c08b0112015c328864f0ca630c40068381187a08a45f284af019a0894604858b14022c4413781bd036a30746348b0f049e12c63038ef4895f08a45f28c3d0cc619442f885e90cbe193c32983210a4a154458389ff161607242c581cb185a24ac1c882148703003414885b918b5003604484b1011230840a38057009201a435e87e70dba1c343b38381019a089c0068c0887030224610814700ae01241138c091e46305407a83470106021c1c0408b8766022a066c6510c9e3b72045c0891d9a022c11484af03720332257c4af01123b3404582291d563d944fe8b0b844a30224fec64f0ca239cc61680571615022e76684af00ae3cdc11189fd028e022a4fec6510c9e1d3c6298c0b1ce62ec2045c04900d21b043e287970d7a1f9c36e82231d9a12bc02b80eb011627f279bcf37186a015c76681b91e5b3b6460249fd9e5a27f279bc0891d9a12c602b8651184212c461e46c380d21b0c782c7990f8e170633e85c09db319442584ecd845a08ac25780890c9e3b347598bea9d9b3ab42578c130112193c1158be51d671ab42e344af829212ba756c26d13f93aa619085e90be215443288c2117ca3b3461e4c3583722faa60ac049011201a435e87e70dba1aec3f286a90392015c7918f3c9827089c7b44bc9844e30225d8cc551617162c58649fd80ae19ee3288653140519162108b8c8a4730847a58c3c895f01245d84381971a30d40678b7681130874044437f80d23aa435e432785be0e02135c6510ca628144fe84a113e104566298f4d0e9d022e11180490ca2191432786530cfa281458884af04da12e425a8bc904d62ecc60a80d31711022610f80570ca2193c044811504423c140458f36822b022402b80490ca2193c0a482210e9e01a435e87e70ece022c6298e7318aa086c1bf408b8e9e2fac32885f10bd20c84045408981120884757408b8aa2022a044c0570ca2194c1108089180a19f4502826d1e5102260a38049064e088403486c10f8a1e5c35e87e70ece1aec3f286a900ae19443298089064204547a483211616051c02b867d095e12cc10d8c130a460cec1e7452380ae01247a8837a822b) (ReplayFast.packedGroup 6 0x3fa5b9c071005a0152502c5ad1409040e07f8103013a11ba2c3c4ef0b0d14fe00c809101260ce429f85430bf90bb617682eb0bf92dc60988b7105870b24161867896e3018411c4b6b86be0cca5b2c3b30ed90b06160867896c700841a58b5696bf16bc2d04b5b89c214425abc9df00892d5624b8678895f08242574b5185b20ca25a7c08d01912c2e0ac8b0780a629ce35a86f2940b13842d049ff8d961ada4fec379078927c619380f093bf1aac35a8052925708fc13848878a3615d242ecf071d1e09c2422c01b03411fe6127871d0feb1d0c15547f381861fc67358692841b083410586788fdf146c2bc47ed857219e2063c421018d1fae3b68ec88fcf0ff405547e59cee066a3eec0ab0113022434947d585c20ce23e9c51b067119d634d871a84270b64195420f842619d410747d185c20d7c18f47cf8b5e19e23e5ce650a091f26170831e8f8f1c440e747c58b620852173c65b0e960ab2172c2e705ca17f23e0c25d0f7f1c9c38d44af895e0f3a066c04701991ee60258f1a8f6b01dc5b147b187663cd23d7c0471e3d1eae3238e3a8f4b17fc72f47a38ca639d2151c13f05451e7609f80c28f370ec46124799808e3dda3cbc64d16a11e463268ba88f1b00e40cd47878c8e3a9a3c2c5ff1cad164e32485928b2319242c8458f8c92163a2c6c6490b1903be02480ee80ab011c02a4059808e01620e7c04b039d03c602480f081eb012407a4051808e01421bec04d06f90dee026837a80a7011c02941d180960742138c64d04e111a6325846884ef193413b42758c9a09d2139c64d04e519fe323867e8efb1f743e747778fba1eba395c7dd0e551dd63ee87a28d7f1fb435f47138fda1c4a373c7ed0dcd1a3e3ea868e8d971f54365476d8fca3d023b2c7e50f811d363f287648e971d343a547398e9a1ce2392c74d0e491c663a687188e131d3438446ef8e9a1bba3b3c79d0f351d6e3ce878c8eab1e743be46ed8f3a1bb23a8c7c90f711d3e3e487b08e7f1f243d2469b8ff21a6a0bac7f902e91cf63fc87b48e2b1fe43d5470d8e7e1e1a37dc73f0ee91bde39f87548dbb1e643e343e18f8a0f8236dc7c50f2d1b563e287848da71f1437b45ab8fce16aa346c7e70d191b363f387508cb71fd432d46c18fe6196a35fc7eb0cb51af63f8865a8d771fbc32d45dd8fa61772356c7d10bb91a6e3e585dc8b571efc2d544878f22121a1f0c77707c105d637d8174801f1a6c00746978d2e003a349c693001d1a3e347800e8d1b1a3400745e1827a1782321c5ff0c8519ee2ff8e5a8a271804289459d8c9e167213fc65304fd18ee2ff863a881f180c20744718ca211c22d0c64f0b4111ce328847288eb194423a446f8ca211ba288c6010a21146630085188a2b180428a45178c02145a20ac603082910463018410881b180c20644138c06104a2cfc64f0b3d166e327859a8c7b17fc31e46418bfe190231fc5ff0c7d0a06329828084fb194c13e44778ca211da331c2e9066119862d986788c8b138c17945e18092020c08580ee8b0f13b400e45818e42148e3e48714895f0e7c26344238d0a0a2c71f42d38b6e0e8a165c2d30cd60b2a1c0c73f0ed90c9e3f286da8547020406041cd82ee0682034c6c100d1069622a84d2822b005c06440cd9dd20152045c8730536221a044c7c50d990026044822900121944327865301e60332004c089045200242f0808b0112089411686451d563dac2c58f60819b0734045c21f01130024328864f0ca6022c5d18107003212bc004808b0bc202245f582231816162c115874e81130224606808b8112022c06682230456053c32786511ce6002432983810c9e1944329811501e600245cf8b851dae2ebc03a83bf00d21afc3ea875b08462fba08ac009034a2e7c76b8baf00ea0efc03486bb0fca1aa45f782e30b01033604480cd011503ce0838019071103360048bef00323a94790408b80121784079808b0446148c0d2832701e6022c11185230ca2194c083808f0032022433d82a3019a31945be8c110046012c08a8eaf00d1045635d87e50d520452066c0f30116088c29186510ca6041c0478019011219ec00485e10c8a0a8c0268f330012178411186bb0fca1aa4066858b181e2dcc0118115808a0cec19840cd8d761f943548b8318da008c02281c5067631f429e83348117053c04482a301163d84066408b81e602240e6808b07723c040f2804d0ca2194c083807f1d8a042433d81a500d21aec35f87e50faa1acc369811503722dc40288b5504023c0a08acb8d04d62f92045c11501150a8e0798089001217842c382230a46069433d83270a461944329810700fe06941908ee700121784330804d00d21afc3ea86d31ca60a8c5cb466198222e44025842118a119166168c090b1630f22c3c14f01e602240e681a50cf61944329810700fe0c84773864500d21afc3ea86d30cc603cc04481cd034a1944329810700fe19ec1908ee70372161a322c5e9064217c42a8804d18de2e4477884211089161e6168f31171a19140268efc81e708ac044858701e619443298107003219845f28bf3067214d40e28c008cc302242c380f30ca2194c08380190372022461486ad067103ce00480f31735161e1158587029e022433d82270cc23d8a33dc07300ea3b7c5ad466185be0edc02686510ca6041c03f81a500d21af435f87e70faa))) (q (q (ReplayFast.packedGroup 6 0x12442074a879f9a386a541ca871db22a0a0cfc179033d401e1f18470a00b17f4172900389d60072800c2db06f53fae29a83329f433e840dc8fea9fff16bc27683850b353ff60c6819110d93fee0ed82109dcb012420c81491dca3e1a3c4c60909ae1e243114ff9893604ea7fbc49708253fbe7f786269feb11f41ea84009fdf1f6423e83d51fdd2c2e0148b0a8d831b0425d44c1879e12f625e84c09fe704fc03c8c509fe3066c28b44c1898219e2028c06d00a139b6736832e9fdf1de42004e53829a394a7f6c1b91b4104be097867898bb0d4462e4fe3897a3f8a7f5c1b51abd3fa608b806d00a51b2e36586de9617045c5854ca9805201b46544fe78a223f962fb84129fc713041cf867880ab07bc02a4fe189be144234ec7df0c4d0b1e0dc8c8a85830b1c16043c98d3a0f227efc1cb1c511a8e35186269fbb1c9412a4fdb868e0d3c6ed4fd98c1618927ebc6231d4209427eacd99037236e27e9cfd31c160d5c7064fd3869e0d4470e4fd186820d241a38e169f9f0d141a083471c253f361a383450692388a7e5cf3d0a0d3f2677a8f3a9e5b11f47964fc7836a35aa7e2c5cf04a13f0e3ec8fc18e3a3cea70dce1b06a60d5470e4e1b9c320d5c70d4fbf89b216942804fbd89be144a7d5c57b0af2137c28b454f8e3a09522a5c54f0bd6152a689c3411bb932a608b8faa9947328c68981111951328e08b810b19453eee24b8c189f730e1c2cd4fb78b6e01841d64fb585be0dea7d9c7d91f631c741274faf83223c1a7d6c1950b52141a7d5c05313ff27fc0554f9785123e5a7d4c027008a0c0436686aa9f4f0d141a58dda9f4b16d433c4fa387a610023fcc23d0ff12e1616c8b849f43353c0df8d869f3f19d41274f9d9e7a093a7cdc6cd05fd3e66155874b0ffd293e1478a4e9f2f123c07d81349f2b1c741284f93891e19e27c8ccdf037a334a7c7c1b9036a35627c6c4df0a993a5e0dc8db297f71abc3ae834517f5051e0a281471d2d3e2e74a82ac9f1317dc2fd81869f0f0b6419f83289f0b1d4c3b44e4985123922178c2f10bf93e0e04c80c89f030c7401c85169eff182c306899e9efb0ddc2394f7b8e7a1c6a7bcc16701c11e263ec87a109fd04763c4811c9eef194c14286789cdf1a147374f7586720dca396c44d0e593dce2ec82529e53136427f45cd8b9a173c7944f71892a133a7b7c3e3098611c45bb8c289edb181c3104f6b870e0eaa7a9c4df1ea50c5614785b700c20852183c307062a00720fec5a9031e08cc0fe4f6985360ab27b2c44b18513d8e6c883411b251c263d48709038d3d860c88e5e9ebf36046ca858b1b393d760d58d9a9eb3186c341863c9eaf1aec73f824e9eab115c31f4f538ad614427a8c61709ba391a659c1ef19650b560b382d49e9b0f3426946ad8d5a1d5420043a989360ea27a5c5b90cfd3d2612887250fc618927a3c19109b2158c7224f45888e10327a0c5011e7b1cfc3904f3b847a094279bc29f0f553cd67318f069e671f6438e8f069e6313642804f2d87aa100a794c4031e470944790c7250efd3c7e32686be9e2718347894f1d8e621ca278dcf0304bd3c4e12f86251e071a943f14f01847e3a323ccc021008a3c743cc4eff82c604da3bdc77b0d753bf661c840083eb1c7435f81f504a91a9e32385a70b761a9a778c04b1e192dae1708b6a9ddf01341dc876c9ddb183c33f4ee9858a08e2773cddf069637aa76fccbd0052338a716c2ad0e861d1438e87db1c593b762b08a8a9db3156c2aa8a849daf390c3114ed389b21412766cb011c61098e1c0800e84b7096c2e782629d9300840294ec788ce0dea762c58b06f91b063b386c08fcf00c43f34e739ce63afe2d7859c8d930d3c1fe80450d9202aa75dc09b020d3ace01e850f03413abe01e801c9d5b05bc0f58f169d5702540644ea98b1e0a440e4827c9d4f39fc3a24a4f8936293a73dc4570c8539d60b384910999397e26b85009cb70f4c21584029caf10642014e3f88ae12542664e3b8d0619e263ac491081931be04780fe98db0c3c20a4c69881a31962fb851098c70f8c3964c5b87c6103262cc4491851315e132863e98ab0ba41994c538c7617ac2894c3d847a1c941274c398eaa1b0261ac151099930c611e829b185b3c4c1554c2989160f8c2074c258b4a2e8a610c3e3082509d614b8274983b123403080fb0271306618b8412982f08f414d825e982b1af43a8859098270c5c28b4c118e6639fc7854c0f83b60a0a5f7c42f17de100a606c4e10b35302e2468c09870e11ba600c48f1801301617a840c980303ec2384bf7862639ea5f9c4e500392fbe3aa87e10c491dee3bd840297d7181c3124be58fb218925f0c4e509c600725cec48317392f7e21c84030802028417a813b075a05441e184ba97930f8c2374bc5850e19e25ccc47d17312f064e482ac977702d42074bb7814e047a38cc71903f52ece2178b9e9763076c2ce4baf8cb617243124bab8fd208fc77c827697532c043104ba783b609f25d2c23f04ed2e8e026804b17352e7e5808624973b0124023815502392e6e26c859097330f542344a738022066a0abc2e106ba0cc2028c15714e601425cbc03903412e4636786b2971b18040d04b8989ce166a5c3c49502752e160138341065600340224b83812a03fa5bec5b70755134622a84cb89a219a4265426b829609aa5bbc08f0246) (ReplayFast.packedGroup 6 0x18344cc51618c02194c12484e50bf9457e5a285a712a144a624c9128a2bb2c342d3892ea2b72d0c2d3894ea2b315a432051578b4e23828aac499016a113c20a50fb816a43ea851c3d10bb6428a7cccf990cfd454e0c6824ea2a3439c288514f8b4e24ea8a6c3310a9942062d99080a29718042d98e48a293425414d8f98a147428c209514781d611a2894c451225145162528ad89623191c3258b10a28702840a88134a283116433d513f831a407287cc64b21f144f63a182aea24f05548938120a00b194c00e8249200944ee0f78254a2732cd42b08a8ea167181c8595137961a127424f8af0a26b2cd42d48948a267182c5cf51318e5e391672287d90bb23ec2897c5cf1f3944b60508429225741843135129816a1052893c6e90dde39fc32d85d504a1449679e8e5ea24722ec2d4886ea157127c8554931926243644d75121816a104a88fc19518794476252849f15b5446e11e8f48934f26c423d89a6a23306e46cb5117887a29a288ac6090c162baa4e4c1551391444e2fc827ca20f39fc3ba8253220e1412888c2f521fd443e7218620a21b028479d510b8ac23912884d0ed1da521b62d285a710d9441e17a80a1082544167a082549d7b05547b4458d8b76163475e8eeca207243c23d89108d431a84311510185361fe287fc5a51dae3ca286ec23121b943f61ed8a9c9ccb399479450fb82c204ea715c7251c5539263298e48a1f30f5477e4be5847a1f345f250f7894a2b5256ec42f15b943d60aa9076a1e710e44d84f239e461022866c0a7090a4334769507b885a0f4c83d50f1890221fa877c23d0c2e1a6a5f9c5190a260c6c5f94e9f85223a7a84cd099154d43b679e8254a1d70a2424690e981f60bc423885fb044a09fa873c5f90f45410e8218e5aa1cb0f4c871d07b1e75438626c8649047a184c80e87210e361cfc34d83f31da5437e0ca90bda17a38c27d9c23d1f6618921ffc6250fb21e8438e8ed307fe095286ec151055d436e217899a8aab18242aa50d9832a407611e824e85e3123c144901c85df0bbc1784fdd9fba196a86bc2851c754356217843915a9163626e85bb0b1930f661e865aa1a710e4868c0a720f9433e79e8252a19b1e9c3d487250eaa4334129507d8b9a41f283bc29b20ed43362ed84069d433cec75086209f9318242ae8fc8a1970fac07e8470a19310bc45345558aaa188a2e9c7230e4a1d5432d85d3080d431e0539023a046101a61ccc39081143162d286bea187099c06f50c18c9213642d290bf9cca140285ec23d1f6542ee1778388a173305442c50b7892e0e2c20683e507c60e225e2c653178942d67858251047a257a859c60b15e12b3e2198acea163418431250af9d42189a856c7751da542ae2508acca1530a2c71d4c05885230127d5cfab0a31429e0758ba4a14b10e45ef8626a147028412850a18522097284fc23d04a542761888fb6a13717fc3408678a13310cc54c4b9b8b4a2e6a84bc0a1149d4256309829b0cfd424e05080eb02712f7e24d87d90fc21de43b38bdea0e7192426e86090f9a41ca848c3d315a1423e747892aa11b193478044b189623c2a0c2c18502f2144a845c3db153529ee21c843b14f54226217843b14d5421e21d8a7ca10b08f433a8f3aa1073a4433f508186223d4a83fc095020141f631290258fb21c743bc9024a0f73c84201507983120bd428b50778e3e3cea83ac647207141ce3ec86229f8b1afc35d87d91cfe3f14311506d8ad2137c836507182aa04827f0c5691fc141be61c8406a0db186c2a3506b918a029c55f50698e36093a833c5bb151541962dd8b24a0c716ec55d4a57886610f452b50618a9e1f6282fc0a702aa3cec75382aea0bb16947a349c9855e27243114bef87a62fba82dc5a51469416600a81a0a0af10e42045009a012039a71dc5ff1c75415611e8f50a0a72e947478f06a0a313742dd8592a09f0a5c4fc504d8aa215242b683309edb1d543f08f6ca0970f3422984c897df029c3058beea09300f41d650478e4a0942822cfc31c61410e3bf87251e75410618d903f8332145a81ec8c9014e2b1281dc31b075940e635f87d90e5d40de14b8796a06b191c35f87d91ed93a067408254a0670d8c2a88572a063023c05d4a6d886e10e42158a6ca05f2314816c5a5117940ae5df84b918e140a62d28b1c9df70a7c3c88efb0cfd2ef625a8bbca04f169455a4c158c92169460a50258806408e2ed8250975719345d54c1589b230527fdc6470c0e2e7a580cb010c4d2ef625c8bbc9dcb0ef477247898aaa1e22585c06d16152fee03b8bfa9ebb15747ae4fd380e60562213c60b084d01562d88ffa805700ac02a4fd19fa23f4a7b5c48d1ed53dbe2488f6e9c7f058c71f4edd8aaa3b7260ec28918392d8e0388b628f6301ec3d847af80421eba7a2c4911e89407e247901e9747122c5d15021830206c2800c3af20013fa60148fe89f6f126c7db4ed38b4a3b4a72dc4811cb51e163408784981b16b4606501f81f611ca80ec0fb08e217ec738501b8092012c5d2501984620b4280bc19503f5405622384c89ee305947b84ba381f6401a38cc5b310b2168c023804b0b6e16bc42f88171746065438c87bca027112431f50118ab2063c2d48e5ea01f005c00881a0a01b05dc0d8500b89c216b42895009969e03a27e6c17103593b6601c80ba884f10bc1e984269c37)) (q (ReplayFast.packedGroup 6 0xa2424a86532136168c11d919f072a23447a6877d08fa0654324823b1ead23467a6892f032a3e740ca864914ee43844be477d87aa11f426c864921f21aec17d89050efa23428cfceff12322a8c26c86491536467c4c84eff83ba0e5614484950ca6426c2fd80fb08ea0e5477f5087a10e26528dbc195129d3bf60ee849505123bfa22fc1950c2630f486c823d0e4a117c2ee49819dfa0bec4c04f9d85f63e728dad19d1692460458984a515e546ce30886131341467671f81dc88a7186c2294e3f8d0238fa7a6c681092a412a229c68108a615b431d49af8d02114c7a6467589b219d2498c9af233a24c28d8c7230eaa3e8a0d2c3cd034943f61ea90fca2872b5421a8e3914f1439e0c690bca19f3b347fd89c0935726ac86f892c975f2ebc392824f032a439c8a14ed3832a433c769512fa25e1402801c4e9200546862d28649032a1aec73f8775234146be1848412a2873b3446f5133a2663b3446a469d8d3a14027a3c5a50c0e3d1a7bec7d90f6e3012486c43308722432716ce2d228642c2602cf7d173514160ca85a91f3e0f440ca860d047a093c39087250e7e1f8c2828c050c493e767ce8ed28ceb065411e86749e63169479850e1a1c230f28d6d0d9139d46ae2fd8c00929716a42d2894aa353436411e86130e361a6c1e88c00a34f01f41e351a5832a4582884c74d0d651a7639f869c9c87390c3134ecf847a11f47674be58c1a2f921ffc3bb06f50fe61ff83f907f644228d0ced307fa09528cac5a90b4a245a798c6211c87390c79850eb9e42101a0eed19503ba2c748ca90eb16511b6e03486db09593e7e11e8f9ea1d7465487591a11275468e57e847d1555468626c8649136e2bf456c919f832a08f41ed86758c3219d480e519d8c3208f433a519b80ba3fe28ccc5fb231941968328b2c8efb08f430c877ca32f03ac09a5135a26a169c2d28940a32b43ac8ba90eb23272c548c8c49d15e9463e24091029d233a4480e518d816a1144207518b89b2163a8c4c191226d461e2fd87a2a30b120448c4e658c9239928c1c0b300ba04e28c0c0fb22f70a243d15179872a04da8b7c48122f12a86240847b154145ae17d8990a26f407479e8f30a1cf192c324892ca10f08f482ac1951fe33e747984e77835614a271cc30f22a930e60ca8f5695b7065449749819302447c4834a578a2200f40cd46a78c4a38e433f41dd83ba2b6c3534437886e10ac53549a9a27e24223f4c9ad0e7b44fc49746a7a1d6439c61c913721ce295c2d98ff10d4e0c4484346a7a2de45ec588918105ea415458a916f16223fc473b917b23020bd482a830b01ee45ac8b38b110fd21cf42d9828917e606248be8c3d0d4e26a282ac47b093e2b1c1ea90f9086e261482a8a8ca3033fc42d99087a10e14428b5d16f09022a8a89bd13714ad30e60ee861b09be0a242d98ff10a261444185916b187205dc8bfc22d0a91454606b863ea1cf43ac0ee914b0c6a18cc2b785b322a215a452b916f05123fc487385f90492066c28b830b22cd439e873917ba2be127c8ae50e7a2f6439c4a8917d893e24ba873c23922fa294c8738a94a2fb192424087e90e7a1a9c24f8b08a2f745e448c8ac70c921fa439e86a7157545e623d8aa2a2a3295c8b781dd229618d455f86330ade45428b9c01700360fb28a8c2391292293454790e7846610dc6dc4adb8d06452a52bcb2d21d645e473b8ff103ba45e456d8b290c920a242d9914f0d7e1fec87385690fca419428b830b14ae0a447768b2495b745cc8758ada9cef16cc1449151063639da8bcc0fb228b2bf48a28b2c968f191c3248b469d5308f4746451589be14525d9c60b17651a9e35385bb09ba3aa28b9d16f15552bee325864915f52c463248b10a2c32ebc392824f0baa173c5cf508789ca138c8b54e778512439c2d985110a260c2c73b916aa0af2afc2d38918a077126c2d9805d20753fc624d85b3002a017418d916498733c940cd824904f92b6e23e8afc94db1a8c2024a61847a183412e4a59890211f457f4a57851209fc124916a8c0b08cc15541dda1d645bc7f8831105720c6c18591610c0a077215cca5914da295c53041dd83ba02847f882f522de0ae456d915b161e2b142408c3895b745bc31287d90ef22a5c551849d15352a5e2409056857307740508ff105ea45bc59586250fb21de455584050bb63d220eec5b31fe20c2c18d828903ba421c56d914b152e0ae413e85f90492066c2894a9789360a2454b5087830a45aa0eec28915b63fc418d830b2296142428791730572421c8bc85ef03ba45aa8bcd16f22c145ce7f8828909362b6c54bd16f0622116c54b5161a2d6005c1f69160a10f088c53fd16704f907760ee818694b329648438a7ea2d311ec5524a9782c204d475580e294b32a5c556843514b12b6e343914a94ff29fc2168ada9fe345bc8b985b31fe2420430e849b0b6645948b4805d22c245aa530ca9d086229828bbc607222945d6250849f15a145a614485fb22d20fb28b9c5b322e63fc600d801509c63fc28b9c49b0b660e248b8c3cf074545be18b912922961a1c8a585b309320a2405a816108263fe409a85f70bf6304c75580df1e4e0ae413e516da2ce09fa8b5c28922ce00748b4c0f70f45350625b84b51a81350e6a184b91c05459e124824b00392c3e3258649161d2ebe3f18baea2cb0e241d551638c16) (ReplayFast.packedGroup 6 0x1d0a803c48b200d3c867908e5aa393139c5d851c79bca14846cc51c59bb214946e84bbb89322eea8e1c731237d47060538f3aa37f08fc13951bd889e30a28ddc24504b946e60758790974742545d18e78a083113c82051b5831244aa8d9c64d047e1a6a8cfc71d0c9a08fc34d86bf08f2428a8c6c245052609728c5c7d90ef23e8a5d3c287174d44ee2da8fe50a2d412e5d881db22252ec62d88bb0a0830c4c5e04f718926412a560c061158126be24989ae9ed712648c64f518b4a462a794c6851ee139d62db904098271694794406f8b66304a02ac28700a900ae037802a98b716bc7b54bfb8b6a467a509c64714252f062458c5a8ce719247a84147827a051a1d3c6851ce90e961d3867307491e7609f90e880af0d2c013804480072fec1a28e6b0f3a002c001805683eb2f040f9c65503e607d489e4bc18d7e1aec3a18e7f22760aba554c44b1c3529ee5e0862294bb29ec52e843d155146b62ce82230aa146ae11f82970e3d46a6271830d0a2146961468165170d46861f183e7020d467e27281970a25467607c80ad0271273e4e78a54a33306d46c75181803a03dc8b6517b85361a828bcc16322c3112c2665083852e420c7834f7b839607e250ecc3505591df63be842f087628722c7cf7b0b1d445611f9114a27302d47b24a138c9a19245095133861a0f94209513183ce24aa890c67d1acd3556335813a996736ac6598d54a23f0a6c14b88cca22b0a5c1395111890212ea885c0a12255441610d82210b393df627085131efa43f601e851094af17e40bd8a5694e7005c53950f985c60072874c081018542ce2c581cea123112c20a4aff89324482282c4e10a092b4e88e8ad309422bfa38fc71f049d119639887cd08ca09ca845cdcd0372369260bc613182d273e50c8293139d421e14b82aca033099c0724ffb9baa19f46f947bfa03a1efc60b4f1b81ee027c06981349c5b181c78d8bea92eb38b44ba4955852e25527c7c02300893a467488f8f1a993f2e0c68fb3846607da7cfc18d038d3e760c68f069efb13842d08f250a253a460df8e9093bb36fc0dc8d9e8d4f181c353497593ba0a7c4ba4f4d9b3206d46b64eff84ce37c277ecdbb0372366a767c4991c5e0074058840e9d4701841d44e9382c6132a748cf8f1b05274e12682e492d7274c14f896a9c5b0a6c14b8964975f26544f78e291459279e4f284a513cd2e8e39587fc961f125484d4ac98122024c2fe4ac3838a06f46c14ac189362df2552cf07052e423a548c23f047a2572531cf330e5d286e748909492fb06ac73c490b939a0a4c50b49078c461cbc88a490585261fe233ac4e10b62076c282c59d04420c5222fc19522090fe61ca842903ba19d422f897d07f214144828907086a248a482c607120a10a424a8a1a8a0b3a8c48543f9872a10a433a913508be07744be83f9216644e44a98a91086a2bc21fcc1dd085225f424a864909b20fe430389530a0a15844c14a1b816a444420a43f98c920774214897d17460fe44e6445f8cea44d422f8aa51292192426c89191436181c4978ecf11c1286e47189330c1a3b3a22fc675072a44d4552845f157e2c4489a8b0d08fa447c4e3445f954a298c22f843b143629d222fc4d90c922b043038aa3032a442c22f4ac18ac6421a531c1dd12f3058c268c3cd09a1117e4bc845f14c5286e23e91a08efb286c21a8a248ceb44d48ce894f16862d1c33a8ba316262d244e584d908bd19d65528b4309b22d1c33a8b130efa08f44e784a513412a960ee8495051243a254ec2fb1cc9264e7e5824e87f308f430684d9032a41547cf856114de0f6c53b439583ba0e541fc844b132526ae86f89cc932707744c0c4950d0a0594266497d892a0c3c1e6841512fa199c1d6812d099525f624a84c892a7065489849058ac224222c8c1c90b210fe61ca890507f2077424a826712a625f475580b501c525f61448e9292a7058c0ee43f9872a077424a919903ba0e543408289092a194c84d890507f245ea2c8c3770b210fe624a83f902461332482c39508960772468c557167d0fe620a839909910e561fc83951292437c4e343f98ca6077424a83f90d0a0a244a985e70cf208ec2fd8165072a241426c864911a21f647bf87cd12fa422c551497d87aa42424a9d18109b219241ca895312fa24bc1ea8be511c125f68c0899312a5252e148901887f30e541fc897d047644d48d589ab175e11f44a5497d92fa0e544c085a50c92264c497847d2265264e2d2819522c242f423e89ac930346ac1fc497d872a0fe411d89190b4a06542b18ff09297245c86f898e87f3252c89a83951efe2c444a9898107f225f45864981925e25f623e8b9e87f32c440ca83f9173d254e7bf8919032a3ecc4c8494ba26a0e540ee8495051203ec13f8e711dfa0a440e4804f1296254c4be8beb0fb23df43899017129125f64a88b4515ea065430583f892a73fec8d28950929728ac5638919032a181c71649318c8e1924561491b85360aaa468cf7f0c490e568da839511a1241614480fb22f211d2468c94b04762d1c33a91ab0efa13645a1477d8efa43f423e86bb1c8e39fc8d991ad12a519d65a3891b1582264c33a8ac909b246a23becad307a624c233acb0f153a246c5608993154a0f6c33a4395872a077414484950ca6426c2d18f4d157e3bfc5888b0d08fa0f544c0439583ba)))) (q (q (q (ReplayFast.packedGroup 6 0x481a939c095029232021bfc2df06fd15161df83bb24e515062a085450bf949f61d9807724f939460a18e50a5170d8c1985289876a3b82943cc8900961aa43b68c8d250b323c0a58c7f02824a0e0688c82a4e30b641df833f0a360cac3b086b1004e152c6419271190e06b41635271804e0b641df833f0a360cac3b086b1043a322c381c0750089152e0398044835b146c19085b9169a2d2c643854b036a3234642821f1dd2081c0ff8203191e32242638171079e03441b48c7f1922096420e81ad0e0649c2940cc910716325293fc057192149f6770868b00ad49ee02280050655000e1d8807b0005108e21183cea4f306e4643527786c2198a93ac36d1eb53c160a587c29cdb39b40624ef18a36088c644822b193a3c147785273992a47cc6494eaf838a326a74ec1ff04711f0e0258ee085cb0b947574765829a3a72251c0d319310cb60648c7e80fb0b1464640078372321c0bb807d0eca1dbc3e1875f077e0d141e580070a3606c2003c345077e1e6c19684a3000d3a7663f92731919001e003807d07623a72939c0d1190604f47558c80a4e3149416c83bf065d304660891bea23f0d7c7f54c6f8c0a3a9c8a94a0f881e2eec6374a018c9228024ebc1c5037e35fa4b8c971141e0a4c4e249cf938229141498a0c92c325844b7829f13ad258614d829712bd240e4b8829b052e2582467c9cf119e239414f8902939f447c471829311e525d64ba89cea4df38c44e0526d92da0a7c4ea4a018c96193450041cd8c02073234ac04b0d291e660358798a4d700d405d5269878e162c3b88bd106f948ee01d80ba93fb01dc1a989fca46718042ff9233247610bc0c88b1ea46718042ff8603085610cc9194a69885e29a2933c5ff04ce312a171c2e3063d002e0058328a4cb49946b781b51b3549960de81c31a993bf622b863a95872b0c77e526394ae06727c8c8d9032a26c26a9c29705362572669cf9119a606e466b4cc5998a354a4aac29b12a949864ca89ef052628b2723c01300360c7a279c4f31c8d497e0c48fdca4bb0f4c2178402a453029c9144e899c623a147144cd3837a07146694e4b8b6e392a6a5ce8908d133160de81c50386352a651cca31989496e0868158a4b30a141404bf38b662fca636c44d18d9495e00d8019049949562d985109fcb125c18b8fe500dd46262d29188a08f304c87f87a90b9e411a449ca270906224a887d10f1825494e32c92258ac64892451c4830902228a928c161016a293a927c287249e075c53f524f803a03f48b6503f8b6a0c7481f524d89ca065c03740a38486028c128524b89061afa921c60124854926300860318461f446135235a46a31c291fc22d0b3948d61a28c6a9f633ec42ec850293b348fc4ec85ff15e527664ec84392469491e03b8075185d491610e854882e705b40b9824ea467064455b4ef58c1a3bd480e49fd93fa0112422c03d108a0c7a4ecc429014203849198eab13b124d60c8818d126948ce919923ea48708140ce52418bb2093a91fc603153548f630085ff0af548ee300860303222a9a006c00d239d489e2d492268f3f1e7c27f4bbd8d6a3fa2585c14316152ee62148bbd096e2ee291cc35b06c6318291bc07700ad39962d28e64a46b2b640b19233814e22a2918c56315c12e460188b9084ef08fc0e58276a45f16c4916c4e70b3948ae0c88a629cef185c73b4ae795ce3e7a38ac23d0c2e06ac8a985290e2a1c6a914c4851d19217611f885ca15f02847858429215d489e0ca8e44a44b064472252238b6a144a8ddc497062e103280fc387203d3c0e14f860d0aba3634781872e9b1b06ac8dd4d539aa606e40da8d649aa7354c0df8d8ca443006c009828914fd487e0bb8b9692a7181c2d489529f0b0b6c1be8f85060148760c888eca43700ec2064271853e091413852198b661462525c49908252766338866f026925c652589d9053e25c290bc6170356463274cce2905263a62909c4970829413e24286be9a231a04224863a994f28c48278af499433284088810b194d328665081171a2133166498cc9021a3312908d213242148560c8818d11b5484e2ae85631661484659c8559167d483e2b28b38a41b0d1c6bc40c3810e030a905ce61172d482604380f084f309e408141a38a1e068a903c5310bf9481620e843ea4070d6c7795201804201124bdc60d0c1625ea8b0c49122c147f624891fc84e7091413951ff9e1623c28fec44b09a5327e0258049193d47ee76886f293a7006c00c89d2a3f316d428851f7851e16c45874d438d02134a6a0cd411a8547d626f85690a2547ce1748338a39716b48e547f18fe247a2897c38708ed391672285cb225d39167228622a3e3029c8f7c48520f90f1e1d783c6834700f40d151ed8cce3f828f5c0a11c353db61e9842f1eda100a8f4c25d04c2052c0614795895a03c47688794a3cf193c2d78e3a8327064c78351e588fe1afa8f1c42f23162faa8f0d16d012a00723dfc6130f7d477e2338d14a3bb149428f8de68263077c0e981dc825f04c409751db8b6e08e28ecc1270201475e0c181b0a3ab14f45b551d38672006c0d851d1829a106c8744f87877a3e1a8e7c3b705be0ca28e6c083027a03c27e9c34f16ad1b2625b81431fa50afe01186c8856b0afc15a8678818f05340634b9185b20cfc1fe82fe85473fa45c882a2a39713842ce51c3a386) (ReplayFast.packedGroup 6 0x1c942804e638b5206543d0871d0a0349042804e4f89aa172c7a5859c9aab15142fb912e993b10cc7ec4615827e05622eec4d70c2a17724c9c23f132530261f18c08953b169454e4c9b89c215142d9826d18b600dc100806299330c4490c4c9788de04120e8c3bb03a1325602781e91965324e17683309923005c00d8bf3063d323e3428f7680cf1d64355832900ce0112511c293053e288a348c34f0d921a442a54c8d81060afa645c3b91d8d322601c80370271321e2d890a891a3023c08045618b420e4c10b455b95a62cba0d6c1ad11a215842ad8b3091a3234459c4c858b5e3ee20f1c01b03c6089c7ff4c8383222d2c12a4c8188722ea263fc5b103b60a1c10b4b7d8f421c747b9850096cb0c647fb4b4d8cd20eb25a5cf3d0a052ab601c80e489a712442694a83879a396252ccafd22ea2c523e9c1f70b02093a3e3c30f24251dae2da85168ecb3ccc5f547018fb21c7489f46ff9cc644fa378c41b04bd1b5e0e582708c0b0a6c3024699815a293a2e1c5b103b616822e0c01d09de07842a2c38716bd14ee52c91691559128e24c805d06320eaa1c4c5b71d450cb604791d8858f01e4770426f851a0b42135c6691aa9081e03d8b6483a30b6c76241ad95063b7454940c1851201748c0407d82ee0b9202bc43308722892003c05724f2015c1158229193a323c0608c97076a06b464981bf190a001c03e851b0b8106b60d680c1192e088c644822b193a07448ea853d192231543808c9483a33abc02b41ad80ae088c64480c1192e012c0e28c9b0a8a324c0d68c9100ae32340df8c850182325c19082d906de403428d879b01aa1d7c1638c7e8183015c75780c104de324a0d6c1bf190a05dc75940c1818201f602b900d00f903061158c9d044632240258229191e015c0d781ad192a0e2c64882d9018106b664e8c8900960b7c060c51b077e01d40df8c85191a3acc648834124e20cac64c875f01aa3b840a58c7e80fb06fc64240579916128c03e8c971916015c1da80c080af322c34c8389191201f464b8077035a012c77086f11f9a015c10f832d191d06b66468765191501f6645853b193601f410e8c87035a0d8c1e780c723b608e45a681b5190a080c646909b04cd06b629d8c9b00fa0d8c0d68c9d04363224063869902e2087c36b8c8f071e0e6464a8c910776162c16d837d0ed21dac37887110dba3f340e8829f0b8501f634c853b1936324c37f81ad193a081c03e80c704d60efc10d8c890dae0e3c1cc8c951922162c1a0837d18f20caa135c2df05b24a0203ec36919220b641b48c91004e0cec1df832b0ec21ac403e420789461bfc64987c7192a0e2c648834119261bfc3e38c950716324416c81ad193a0efc34c832b0ebe087c1038c8f1906086c039826a840f324c29d86ff035a32741df8c9b0d322d345a581b5043e08e46428c8d191e081c10184c7079e0db41b480d11932324463f841d05b209640a58e6c8f8f324c37f81ad193a0efc34c82df0f8e01cc64187d306561d64775823904360794644817121651f4e19d8347079e130c64c47c7809a06b464e8c93077e087c11c8c8d043607949428c891e1a162c0b887c68ecb087c94246ff9926325c1d8807700ae0874643821b19120884646821f193a323c94287c30de21bfc196c25906591b5e5a68b4b0582323234cc21d190e146c34c8221193a149464986d718aa1d9464b8e4f0472031c5be4765843614ec64d8221193a087464385251926146c36b8c55192a32243808e4d19211c062c583bb004e0d2c7c284f10ae91b5e29d8c9b044232741b1835f1922086c644851b23e6325c1da8077192a0b6c36b4699843a321c28d853b1936088464e821f043614946448c9316d6324401386990aea0ccc62a82d7192a1c0464b80c70b660eaa380c3bb00ee1b5e1a592688d3314ec64d833b06c6325c03b83b5250e01f62a5807c8a8b0d7c648876524f914ee0de84a3843a321a1c4c21b1915084e1d8833d04250b1e03b8229044608ac6478c89193a052c025928884db138428b426b991205043e140f585c2447a063c493079d01f603e8c8280ff050c777405780ae324c1de807f190e08a4647807f190e0874645807501ea31fc0a680171de206c203fc1b91916015c649826b193a149402b8c9301ea31fc03f821b043e322464782590712031a135c1b90442322a060c2211939015e07a8c7f00ae03046438259191e087c16340c1818214f410e8c9b038a322a060c0190671015e00c8331018239ac357826b190e0874645807504da325c03a8057038a32448ea8c9a84db0d8c1ad8c9b1e723242135c0c11cd61abc0dc826d1916019c135426d837a326c1b1835f24fe325a060c0f518fe053407a8c7f00fe0302135c0f518fe01fc00c8221043a087c10d8c9d190e323c644814b009609b47708077192e0cc41b18c9b0a3e3f3434c86d704d50e263808fcc84db1bc43e98fcc81eb03d464e81ad8442322c115927881eb49cc04a8c810092026404b8b4d169614ec645821d190e03d413681bd193606b42978c92835b0efc765807700e6325c64181ad094509b607a8095190249cc02485451d963234039928281eb0254640853b1916087c647821b191209b410e8c8702e249cc03f80191dd63b440e880f50afa162c22e8389192914ee0dc8c87002e025c04c8b4d1696071464d81b10a76)) (q (ReplayFast.packedGroup 6 0x1cbc3068984864f0c9c542495592aa25a44aa8a2313a125564f1829312aa2612087c10f171125fe1e891ea8aab135c3048554823b0474234487790ee120c4bf4ceb99ea06fc6755327a03a3cec0c480a121b94c9617a9323a1462f92856d0ad0e65437652790dd25e54c5e1479316a643495c64952af8bee17ec9574f138c163102673cf3d0a05330667384211981121e2d28a8e864f16a448441479f4a3acc1fc410f8cc61542081c10308e503c615581c904620c52043c24525260a4c7898147055a021c08780f1064e121a98fc5b7215141a60c884d7047a43bc834531d88ae058c6a15147851e0184560813906ee451a8d6c4e723594c6e0e4859ca63310bc53553178b6e018410b4e119efe3102694ce1108ce34a2889c1db2226170a7c0c31d1f02104a98ac647152909e6605901f0bee12341c3854504f211ca989c4e11909170689780fd0b814c462c385fc9833122c1f18c18a61f12343e7530d8b6219e2985d26b003a38bc984c3091db94c1e16c82fea60b08f40508fd6a60737946cc85251be54c061e98e6ca5ff0ec45c2415f814e410a0adc5b10b3901960af806502b54bf63428167034930862458c20a5f7344422485ed1c354be60538c82a5ef14946af52a5847a4a9297ac4d719054bce14780610b6e0862978c28f0b6a2c3a339c5a70ce54bbe2108cfaa5db01940224ec19d82030a974d2e91ad14bae30d863ea5d314946b8501589224052973c49109914b9664285f71815342e9668d0aa5c707847384e3587c638d2970c2270b414b7e6ac86391ac53f9e2d98317092e3f9a837c31124a936d60c48c988ba7174c12885d50bb641ba634c56f0626113431d86670cd231a25fbc5eb0bda11345fb4911921a247c21789108b17162c6da4cab9956483e2b18567150932ae9078a9283cf079c65552dd863e4b6e2d98fbca5b325441198a528d2b020434a52d7885e2ba296ac28704f94b4e119894ea5a338bc20952cf853e276a966c421083637f2728c07b1ca14b2e1f583e90039027e2fb809ea59316dc54152c79b66107467a52c5883a378a34ac14b0d294a862b792a0a5873b6491d8516a58300dc0d04a198c8e193450c52bf9c662cac579842b15894af658e81cf95c2128459d417182e2073a95dc5b109de07642ce50f7850e076c3e24fdd890a029c7ee489da0ca2ca2448c41b0185022e045889d1121140e26b81910a052c8687b8b2094df127c24e8a6ea57313b4277925a9e673ccc3104b558c062d528eec28504f937d66fa91dd1b354ade1df8b849e973d2c5a44c799f6a31e48e752b583b6472a959c41908363422958c0610b6e4592892c1911f5e156489252af99261542281c5590a054ab68dd85f700dd470e07591c2a557113c3e352a9889e318a90bd00b062215e274ace9505593e2e7c59216a54f4a4c78e92169d1f3cec7479292a54b18347eb52a38876189a950c31116b54a7e170840c9f2b173c7ca49e392aa278a94ec6090aba188a94dc56b1f79470e8e182aca533137473b5297862209b2917c26701c53c3e149824504a21c6c392871d0e4e1f8c3a18f0e9fd70ba462a8feb245d4a5600c8015017527be4f78254a5233dfc7eb50038b8a2e22439c873014e255a4f7c891014e27ba3e8c03d0a1e1f42045c08b113b4a4444e829f10e9027e04f9002a5270a4c1395291852e0a4c4424ff1847e3c060c88ff0912f12140538f009127224c2428481112d4a3e8c48a4ca0b72b1c2408b2c9473416c51c528d93da029c44749eb93d647044465289968a169459d5287937e16944e3528594864a0e2d28a4ca06f062481b52818216421a4e7c8bd156a434459c496192c2273a939c09701912c5e5698b16a4b702bc05b801c9c3304f470c4ef18c1e3bc2915ceb324e51a4601386909ef7169c7bd52018ac648aa8d3c3b5234d0fe627883f8872b13c41ca4bb7890a2eda7dac3b71f6945a6248916898af1a0c62b4c878c9e321a8d7c497235d31b624b8c6ca3ef193c8fb51cd80d648027c3c4191f0d463e08591cc9ee31a047b84bc989162f228c1c12311a12d6e2d68b5a993f011c64f44658c9a11928c0c4912121438632390e0a06740cc2bd5179851246027f8c5a51fe1413630d904c874f112c1d35137892a45e282ac5a720a9434e2d29136a02f16a480b41a58926069285dc49b23053f3e259918e94ef1214869446d88da42ea532ca6514ee12845384e9b80723a6a70cc06d24b5030e0a280c285670acc15e86788d87053c3614e099f9e38641a783531c11386670c8e0aa4ff3e9c6f1527d8922112434084c8a4f3124c2d983cd06220e8a939d24103b949c6395825ca4d306ac29552418b6e3922903c4f10ae5363630b8d8ca3b3186c836822b1f1947562b68f58a32f113463151698892103a8a0cf83169e103a182c3050819447e2258bba9d07125474150ed8142465a7ecc66305a53ee626f806e98af186c62b4fa58b6e2f127c2c4d71ced3dce3008fa49c330d2c70c47898ada45022aac78905ea15543ec919f0fad3d2e59f85bb16853ce624685b307060c2c1d54ef189ba16ec2944a2d945a029c44e4eef812e09322cdc5a1044e166a76ec49708193b1e5398ed89d8b43b472f4e959d2a0972759c5af1c913abe3068c4084db16b41364ea383221402736c64d048a1f3235ec7771ced140635e865b0e7e) (ReplayFast.packedGroup 6 0x16948704c818902320277ec6811df91e560168fd2829305243ca519f8ad2476264ac231192932460098c909813123460442078286081a507d1a1141d3cd63268f349efb16b47be45058b62141246ac7a1244e136460988d5119a0bd4305919e8b234c5c2c88ac0a5af0a4c4775055847a4152957c6270fb21c743d0864909b24c946094ea18c1a3a82891c5ed255d42ae18e8c40807f017401f4bdfa23642ac7198bde87e7136487f83f30d3542ae0ee911a9b6b26dc240899099eb2ad482788bc97bf4d242408a2b13222afc48c8f4913d922c623d84831161219e433847f11d12abe4c5848113612a9e432848311b128965508aa6912b289482788948eeb234c82788648b971aec62087750b96182c30684ff1335291e2b18a0a930b0bd44c249e39486278c55a431d863a4d8c18e920f2102448a18ecaaf063a36d490790ab19ea192452385a30cb244d42b18e39051e018455a93311c622f7c1e99230948f183471c90ab2662291c96b52618cce19ac1084db5863a25e49074aaf863a483c557920f2102483c2a992611b6a42f2980c85f184a216296bc563156942ae2b18b1c99eb158c59a44f988aa27da18ec55319ea13e4907831d088e0dd6187837499eb4cfc907908119e927de34289f699eb33d49b1823d0cb2195c2b1936899eb4d8c2b18ab5117a029c8e087230eaa497457044f999ea13e443c90aaa37b3e8c45450cf936e10e44c84cf5a41e446c9ac830f26be433a27cd20f19ea4d9c980920f09f24d8c7669045162202848de51318b664cea4f4c0a1184121e62d9913089e721e4217887a863b13cc90783110aa649542728c990b6627a496b849706394d5e82b914f0b4e029c21c904511c103a60b380e8a1bf26c4241888089e74dac4f49357226a483c1e68497061e13cc867930121be4d662148c6326b5437e86f935912754c069809360a19f26dc9b2935889e73dfc9b8865b0e4a433c11e901d214613ca9b8c9b726df27349b6c4a1133d433e98090cea6d7483c1e68cf4a6d32ad491488bca6c7158c4df49e9a41e0f3490793630b6a27a4855d0ab241d4d8e9b193678ac64c029b2c9b70866267a9b1ccf5241e158c9b0c9bf26bf41149aec44f01421f1a67ac56319e94d6e9ad88b708fe2bf29adc433090622a29acc47b090622cc4418c2126ab02848225301963a10cc57052d7a41e0f34855d0ab21024cfa855d0ab2237446c45284831555446e2408485116d42ae99890ab223549862ae92d71575436e86d898aa32b2ad42178ae0a237446c5cf860d26aa26dc53b8882a23719244e3911b157d448e2ae89c2a1e327b4930829712d5435611e8962a157187c4e784f989f2169485e89c6a13347044db4305889e103c227830524b5412e8558b2095bb3c1c80e895e953f13749804971953e10e456e4903920625c2593d0d5213121b643691f120950c7618e819a936b2af421c8b26931b26cc21c898c931f26d4240898e931343c44c4848310f11b0e1e086c2937b26f446d85a511bd26f62d385a9137921b64369122a097465448985a71565228e451904b154d4d5e2b18b36a6ab158c4c5520fa41e1fb278dc28f1e35319618b8c648573187c15c43f587ea4112523c481173d23f652385a711f925a630f8968a69b0284554520f8ace154c907861f269a25a29a9c5b716a94d4623f8b02a69f2cd44df894114163d24521534d89be4cf298cc3550692378a907c56714be483c98c85530ace137c911818913064d2e84490bca6334c642b38a5ea6334d2c2b39318a697159c4c190e712114d260ee8b29147626dc49d8f49140d446e3068ecd2236192405388c4a68f2a3c2d389088ef712143bd53458e361c9c73c50f1890a43c2881c43508762a627a4c1cb1d11278e11e860d1c6247c485e8f490fc622f40c480a113c50fd61fa8be49d0b3a1436b4f73851e3dca7e7cfcf220611f44945343861649529a0d28d04a94cfe2ae8ae915762fbc4604f8d89be3e34170914ca67b0c5c92a4c658932154c2d98fe7243202c46324e7d892a1a1473e53298b6a39ba8aac6470c922d1259ecb3d0b4e251a3f6c5670aba2a2a158c2b10fd90c76008831d267a31962a991a90c0214442fb85f10bd64ca2557c31322a927a6189844f18c927964f2843313d12a7e5578433153d015e02b8a2f085e289a632c55318c94cf62a985190a260c745f04a578bf2295a99dc31718cb31948dd4a5794ae144a898c55323520c5c7f3851109ca496a3b2cbeb0fc61d2c3ec8731052e1d948988f088ef7029c3bd5339891219e299bc563266d43ee14690fa96432c8457c53378aba2cca269c44b02ce134a99acffd090624d2999c46f0cde17f2998d3310ac64262998c56321a94cbe24b932d081e1034184925aa65b125c1f28e2f24b60c6420a44e989d613a294fc3e5253d13a62fb84e924b6103a445c889094a222a995c2112582085290dd21b081d4ca674d841297df12145f751eb9e0e3a9c78451478142293c89a4b378c8e192459b4cf5956a412c67a8b1ca097228c24288b499eb187c21c89ce986b0a1c82542e387123edc01e82e292d332ac4c189690fb21c745428a69847a06441274a67986a0b9a52dca6914b5288e532849f094a299a4e8c061093604da139c29f1df2274413949e38e9643724e8c0eb200d0b5634282d4930b126c8a349698c46))) (q (q (ReplayFast.packedGroup 6 0xc7412f80330c1a188c3ec871d0c3e003c79d8b270142021c47280a323824322051c60d0c461f64324902719e9021e8818a5a8067097c231829909ee12cc18e861f0066021c32c89ce810f192418e84b3006608f49b440338c1a188c3ec871d1e763bd401787e30e961edc39886490b4a13648878c25006641540c58711173e2f94051847f08c20f74043868f0e1e1da478b8f5107fe2e6a27bc10904be118c18e803309ee278c89a44f785321834231831d0c461f6438e8f3b01420424019816304be1f8c3a58649173e4c9c55a847d269e3e5c58143df851204d475590c285330a6412f860d0c920f7c4518b9f13c621b21efc60d20b90a66231860d063a188c3f1874b0fb21c7499381dd113100ce3068f31221e00cc31187d90f6e309426c85a50e621c743248f3b03162e7c5f287110d2e0f741ef87dc84bf097c14c860d063a188c3ec871d1e76028457092ab11f10a6618e800f04bf183418e86230fb21c74324825f0532224c89a8eaf09ee0a6412f913915c22c0c2528b3a91270a6412f846307c21244225860d063a188c3eb87270fb21c74324823d1dea3cec44981890142386c20a88f7173e161418c8f891d12282a47bc60d0c461f6438e84f79e7602847b2935111790f8605a88f68533097c225860d063a188c3ec871d0c921364449425f863a192414c913507c2097c1f0829903ba4d3a1f0c299063a27c418e83e085330c7423184f70c1a188c3f1874b0fb21c743248ef5264e097c814902d037e272212fcb1d269222f205fc299017e097a27bc60d0c461f6438e86490b4a13dc88749f18c9218342d28f31266a3aba44cc60d0c461f5c39387d90e3a3bd444c897f85264daa44cd13f2439224e79d897f17c91a26344911715a91a2621a8a7909422a22231c463063a27c43448893063a112c306862311321f6250fd24d265a46ea44cc71d203a06249564895889646ea3bed1f306dd1a2650f8463063a183431187d90e3a2254344877d2685225644c91c114511a2619d860d0c461f647e0860d21fe188c3ec87a11f7e00cc3db8c2509b216943eb8649047a062c75787cd112a0fcc04283dd0d1123d614388f4943f224c18e860d0922112c95280a1082a0bd487f8a4291fb0bd4349489391fa118c18e889313e2183450f86210fb21c7479d93772039224e23188fd063a183450f86210fb2224c24b92af148523f6231831d11fa27c630686230fb21c7444d91c1145523f623188fd0c3e113c1898bc10b664aac8dd849707ca4cb41339165249a275676a900891fb183418e86230fb2224c306831d0c461f6438e910d2555224e44988fd0c92431247eca35145229dc44c48f58492075c4688e7088c70c7423188f501c2058c30688fd0efa18843ec873113aa23dc998933b0c1a19247cb8c4108fa28ca4eac60d0c4202847e148f581c223f43be89d521ce23d2070c0e10cd644da4eac28f01c228aa47ec60d0c3e4c1447248f9886a25a247bc163149d239624a816308aa48bc75581350cd6069237bc60d26091a4e2d98faa81c312540b180b5089604d475580e088c71a4c02b860d063a187c31087d90e3a118c22d86f711ca44fc47c48e58936187c147806126aa04e475590188def0c7430686930c9228ac6408a310b460f4c99d86c7851e1bda2c8c9f10d8d118e231831d0c1a1a4c02b86210fae19242c88a27145e0f4c8408a3709ba43ba2c8c463063a183434980570c421f843b387d90c9242049aa8a2b190216442d388fd03ba23dc54f88e48b23427452783c302a24442231c69308c60c7430680570c421f643db87a1144e28bc51a8a3907a613646098fbf1cda0bd40c489d50b220e52231c69300ae118a37bc0612149118e18e860d0c92118c51492851901118e30686210fb21edc38e86490b4a4c9464084628d271a4c71c8a1e8d271a4c05a8fe5031242f2349c31d14860f8624c92ae85bb30a45e080a105ea411a044c60d0c923102007c60d0c461f6438e8f3b1dea00bc11e87b70c92169426c8c2521fe062c044904f1d5e1f34051847f05ba1a4c00783e10dee10d417f4089805e188c3ec87b70c92136461290ff03161f3404282dd01121f9a7c4ce2f0bf63e240eb81a721424b5296bc31d26d644fc96b53798c922c0486f84d90b4a064434e5377831202847f2537590aa2e7440553738a1e3eda9b5c60d203a1a840d98a60a6cf08cc4925365a27e24629b1d2f304364c5a9b0c36d0af54d7e10b821b04314d6e7f2806f016302e40588be0a6b306e46d750f99f6e43e41c4534989062c029a1c60d0c421f643d081911f7d2a9e18e89bd0d7e437c9138aa6a67f12047c8533b8b4e24027a4ca171e922542998c90114a61b5c4ed47118b4a38c43eb86490c1a08f41f98b9e8d2f436423044639452436447a44618066309426c86491e76062c5f282dd010a1a5c349871107c211842318b9b25263c5a992c5a52649234e4c5922711a5095e1e9860d04ad4c9679884d9221e4c8e0c482f50b21095e26e9073064a14ac12b842689ef3abc23c84f69f1338bc0eb8f889fbf24947ef89f889ef42f417a84f726454c7619a82eb08191e560358794828f126c0a3530f8ca24c3a5f9d1af17e53a0e3428e8289a71a1426951d9892a4c72889c28722252fde2b78bf6a35f138c9a150e187ca46ba852c48121491bc630886f09fa7) (ReplayFast.packedGroup 6 0x267a12fc1930156187c12f4277932a12144424193801e26fc929831d001e064c324827705ba1694440898b21b6434216ecc41086a2c0213bc31d001e02ac0c9864902c609dc4cd898b21b641f45d980a1149e26f213bc6490b4a310416e8276886b182c2e784f32452261a16ec61f10de239213bc60b12f62a744c34193801e0c74055844b0c924a1c7e280a10b96484a055c0ab094e003c0c98db508520c5c27b8875178221fc23f89a48327129c00780ab1b6a0c7400786270fb21c7423c8317032609dc14a818905ba21fc895847f014230844d242dd890611ec43e89e922550a567f2806f015e02dc5f04277862e02d40ee8fe51842062413b847b1e0e257213bcf0712b5064e18b87d90e3a49342c2925b0142138c037818904a902ae2538659001e0c7421a80ab05ba2abc469933f1c8902ae21a84a70cb2003c324831d0c4e1f643eb8aa703ba064c0558aaf11a6136499f869c8157042405588768327196422e847b134e3e4472140ab87de1cc438e88d511b6257c85a82770326072c041892b01560a542c8487791aa25ba21ac4a70cb2003c18e843505ba489455742dd885213dc43a90df10fe11fc16e89a490eb10f423d848309ee21f4954887689ef38e471344358cb24de444984f70c4e1f8c3a587d90e3a196405a887521ba10d40c489a7183a2b72449c6270fb21edc3d0865913122abc26c869d2646304a43ac60b016a43744cd81891c8913de31387d90f6e1e8432c896d12de120c26c869d18264c8c43a44a79126129c0078649063a433c580889909ee26da44cc00f22ad13de27b8899130e29dc43d489989ee26445f7888289ef16cc4c884f7133d224e00784a70c920c7444984291c4e287c840917722ae3102449c31d001e19242538b0122ae0c7418b8497249a161405080af016e2f848da806e8b0b161489d486d831242c2253c00f0c920c7443684a7136216948b18c40894f10cc25385a5133521be0508fc490db003c324831d250e2c022e5c2f50b951b1e879898a894f192470840339efe188a007c4a7112621b4007860d063a188c11e8fd70fb2028438e901d03123f94363803310de2afa019c31d006608f43068fd70142188c3ec871d203a06247f2816314223e5c55f847d1619129e436800f0c1a0c7411e84a71dea3f5c0c480a11fca41aa437d1c111891c4643780a7122d129e0078711112621b4306831d1132188c3ec87d70e3a1c9c96b860d063a188c3f1874b0fae1c9c3ec869f047a3f5c0508ef503123f942d9849502c60a247cb813523362c4407580f717c23abc28b915d22be415c17a8b990536305c48d91e3094e02940268ff30559226647f860d063a1c0431148939126003c388860d063a188c3ec871d0fae1c9c96b913f11fd224e007871110da183418e8623047a3f5c05087d90e3a40740c481dd227e24e44378a771fca245a388c711001e183418e823d10da224c8358fd6912708f4306831d143e10a47eb9377217921b6007886d16691f7630687dc90db183418e87dd8c461df63ec87698e3a29a239ec5d7080d1c46306831d0d8e188c3ec87e30e3a1d2c99346c7801e293234bcfe5062e49342c2c19925a1118e7968ff501422612230cf370b0609c221ac6230fb21edc3d084d921fe4c8c7df43f189ba16ec73b43df8042014214cca25154211f457c418b95f211fc45a400f831610a4007860d063a188c3ec871d047a3bd479d818905324ab41ef8257238210ec45043df8c1a188c3eb8429255a16cc3ef874f0c924204188851709aa1a6c1f88a9b1576105c93442998c1a118c18e86230fb21c7479d80a11dea06240c58429001e1f8c3a586490c3e4ab4993829911ca095c1fd843b268e310214cc429255a44fc4884257953610d452f418b8532003c230818b0c1a118c18e86230fb21c7412b83df23e244fc43843df863a183431187d90e3a4d921eec45521020c4493c83cd0ef9095e30686230fb21c7479d8ef503121de432483df23e20f7412b84df1cea1dac17a830b1fea183431187d90e3a3cec3eb872711664dac1488293249e4a3212bc60d0c461f5c3c087df0e9e22a4450825711810f762d9861f08aa0c4413383dc87bf183431187d70e4e1f6438e8585158d0a6623081630316118c18e829907be11f430686230fb21c743f1874b264e1cf430686230fb21c7479d80a10fc61d2c99387d70e4e3e5c7a4858585364daa1ffc61f0af10f7e306831d0c461f6438e8f3b01421f8c3a593270c922e7c1ff85a71f2e249449784a522bd0a6630f84610c1a118c18e86230fb21c7479d80a10fc61d2c99381630926062c1ef860d0c461f6438e913f05311186230818b001e1834231831d0b0a2f7c3248b9f0b4e4d5c43845859dea183431187d90e3a3cec0c487d70e4e187c133936b05220a4c94682870b0a116c349830b063645b453f8eab0446340c12c8d988b0b194c300908106221dac2fb85f90bd6475c96a821b1d2113de1e986c688c3062c3068463063a188c3f1874b0fb21c7499381dd17be0ffe306831d0c461f643988649173e169c82b8fdf11e20f4c744858517c90f7628b8ddf09aa0fdc5f242998066239a12fc44b092216cc18b91bb2426287c5e0826707ca27548b2418b801e183418e86230fb21c7477a93771e75028e1ed90ee8067183431187d90e3a1f5c393897e801f)) (q (ReplayFast.packedGroup 6 0x1f744e6477da44e2532051c93711b2247c05189288e23271c3888ea08eeb489c47144f39e8e13cc39787d90e3a29a44e34279870e09e488944f589ea11ec23f88b689eb2bf424188b289e713cc3be872e89e713d427989ad0aab127c4db44f5870e2f24279872f0fb21c7453489891106264486785cc89e71cbc3ec86470d0a13d41458d131c82302c2aa84f30d7d155627a8d130e5e1f6438e84f10aaa1dd497e89688eeb1c7432c8d3b14d226422aaca69110513d6323872f0fb213d435f871d0aaa139c43488dd08fe12143ba88651e76489c05088668eeb1cbc3ec8647244e1dd460488d691bb220c44788658e5e1f643988f3704e216e40e48ebe8aab191c39787d909ea1afc398871d10d2219424285551e76489c05081130f22219e4738f6510cd155639787d90c8e489c46e87750aaa2332434c685092616bc3278285191e2d542f18b1710d12196278922710c913d62d785a909261cbc3ec871d0fae181c4708be509ea180c64788f090cb21947fe8ef49c8717148e44e29847e4352378c7270de138563ec87e31c271c74398874b015513d627a8f0a9c230bd46d5c44b178113d678380a109ea46cc1e88aa89b3f2e9c74f80549753029c12a84fd2045028e26b80a28c133b345d4860911b924f6913893c935726ac4a84d8b9f8a17242ea8fd690d3489c4344d558ab23e1247cc31711f128263018a0892db13b44b64c6987ca4c225fbcbf718d1299e3238a66823b11fc08e4d53806a4c2a0f9c65903e53546328933292a715cc4a946c78d8e2c0269ec0dd05a134ee21d85cc9a7318344ca4d138c06193c2d888d496fb158c4a049b59e7a3eb24a9c22924c923b646d8f0311d924560c885071cbe26d439787d912a62df41fe891484df05841374d0384523312499d07512661afa57dc28d13a92bc60c68d58959f192c3248acf15f524ce32589329497191c3248af0816317dc0588a4a99eb126487d4cc995924b0a663c991219e3fbc4d64cc3a2ce12647678e2f003a102c78d4ca589321dac058913a99472464640893a994324647fa892e983b06ac55e45cd814e173481286209833029c87591c097cb24648e0887097bf35b40df8db88ac30a1c0ed856092ab329c4aa832512052ece6b38d8f036636ba5cdc0c901c92c5e1c3859a962319e409d8b0582c61a1a4d3c685134d2be68ab89c695a710ec7fa4aa78aa6402c18e4aa1a332359a54fc64f26212a760de8d8a9513461449d4a8192b627c448684391569043e273810e94f34b4c52848a386161a4a131c2df04c63ed2435cb0110d6310204fc5f9013d15ae2b588a294df063c85f4a6d8142129a532d21704d9129e60c84a69163154c5ad831c831722c40c54a5b89364ac24f8c9f1163929665a185a51671243e17a8f4483c7161c0f1801c84af422412b44f389e6121423e88b290d321a4242847f121d28fe515842f146128be2d488e0921b27c42d4890c93e7282c2d488f093cb4a4c5178e28931b2794217843913e521ae304860d131921a6434847d10d528e6503848113d928de8b791a2946b24042d48a42939327246a9926c945f07240758d5494531ffc7764a2786160072512c2970536258a511c5b925c9256e4ad894e9413125c3e749f18b5224ea4c2c9f1069e26124f8cdf7068e37e24c3c9871a7127a68c98b2c93c72b1c8318abe93ab19447c946c79d5e1b1a0f1c1e312d927265048a3f052626e24dec6130cfe49c43fe42e985d2166a4b5c96b052e0a6c4ab47cf8c9e1f3a4d3c6512671265e70183451bf9261e1a08d3a930b0d046fe497f8a6e16724bdcf19160925b61c28b5e92b716a459c455b95a6156c58b849d15ed14e629c8f5e92b3183464049179a02374c12c8d969133245c1ab8898800f328c1a08ca1000e25640868cc292b3331c1a08cc8922f22641a783531c290c7e00c831e913322641a583511c4524466ba81b51b3d23962d788e491ff088c11591ca91f338bc76e469d8d3a2a3a47bc68325d5239624b83aa91ab124473745859fb61612469c8d30a3e14846f448d39b2614746ce48b59b260d146cb48a38cc614d460648999c2e0d547094893912606d40dc8d629127362c0df8d5090ff00ec18f40038842000a176c33705da4a2a43ec06b00e632922c8c5911a79162e6a68cb103d6360229cc1b91b56162c6de42ed8a720bb243bca2314ca29bc540487580460084003415d80e605723cfd3190f3d21be93f8fa71a2521b62d98b548f3f37b41a28de68b9f173c8a245858b0a377a3b2c5691eb11a768338a948b9f45d48c88a588b970f4c57a4591869634e22c2c3411bc913de17d83d30f3d13ce551847f1149129e7f28317092e16cc8999165006e4b449268062886b13742dd84190a4d101607c801c815744549408f0a801f003c05589c685bb16ec4e1425f879a42720c9c43b23e102ae12f800f086a0b7412f81930156003c18e84a713223dfc4cf831d0c461f643bc871d08fa02ac0b18193001e10bc1e989730b66273447089ad0eca258c14480fb1f2e42ec05080ad17c2095483c8404894f058c23c8061149e0a3c09b80a1015a02cc5f08f7f0c461f6438e899108fa129c4cb8f0b01f62562253c42f07a629b417a886d0ed50b76007825f05ba10d6441899117de267a16ec0ab04be003c7bf81630c920c746209157149e02844c889cd1eda) (q (ReplayFast.packedGroup 6 0x104620884150bda19a431d4a0f8b6638f205ccef31bc900fe05c803e94030c5c90c49ff891e11c24f4c3bd1b2526ae2b4863c931b08cc4a04699a35e1a644c4cbfb003a06645f944e58b6a13940cb8516930317dc81f8e2e92ff1944246931e92e30c5c6524959879a40524a9c3871ef924f671a88d1155124e68f9833505d611ba499c5b309c22c5a496c64f0b5a39f2494c2f5031209b2491c92309ca4cf2491d1af24b63f9a48fd33b14992476273822312fd198624d8660922b22fc0538ab8921b2cac2408ac491df1a0480948eb83224302474ca3b090228aa43fc385158121a66348ecf063202e420a47dd851a0584059478794d6128454a43ab8cc63bcc1d5403f863200fa3bec5c51d7d16660eb92208ac7193c98644ff892e25b4184838504020eaa1d6c71d0e6224a202bc3ad0852015c05184f30c3e13fc05a911f07ce099c5cd405d8936017482444ff80ae13fc1e68257075913fe2798057075a10a474943ad814613cc02b83ad0c3e058c13384d10ef90eb6279859900c20a3c02b80a3001e16bc327861f09e2058c1f084550eea13fc1d68563189612f23bec61f09e215ec2b18df08b33028c2cc80570c3e13c43be83cd0af6158c77f477d89e6015c749859980ae028c11c861f09e211542bd856304ce06746dd81bf1add0f7e0ec9316875b16bc24d8e5d075a2e1c1c2887e871331ac1a08c6080af158c02b41e3870a007202cc1d5262d015e279849b0146042430f84f104ce078c0f2828f00c2015c1f780b51c7204e4755857b1a0a32f46718edf010227fc02c405789e6078c05183890fba015c311438989e6078c030861f0146099c00784f109fe37c41ef838718b60e241b3845a89ff01840f2857b0b320cec3cc8cba87bf028c30f86270fb21c7427981e300c207941338cbd0f3229a48b58cc683c7187c051826709e613c40ce81e307be38e42bd81911add078e278819d0146187c133800f09e6189c3ec871d1446078c71c857b189a35bc49a86bf08f6302456d41e38146189c3ec871d1446003c27984ff10d2407c0f1878689ff189c3ec871d144613fc3be47dd8c1a433a02bc7e30e961f6438e8057264e433a3c3cb9f206a193491388f283c7028c279800f203e21a432c865703c61e1c4b58c8113911df631387d9244e24ca3bac0dd01b6293a27fd2271f9d0b3e2a883650a91028e2b180a281833b0c16740a389e6030492884f302c2028a0a0c3990263002473e40a381461a14060913709e5028e279828d01820504051813107f2235c1f2830915fd050605c919a826313cc146849b0eea04d48cd8ff90efa05043ec87310f4216bc09882f50726166c07584f109aa161c27f80f913e628bc3c889e8826313cc1468775026203023bec0c109e60a340a087d90f421dd43be87dd18251df67318939124612843be47dd85ea04c23bac0c1016a13ca304ce2f153d04c624d87750269028e7bf80c109e6126c14680b5016604d4051860907f203dc2c381308c1313cc146849b018202d409a8cf505221f748d08a0f082610a417a83930c42400c3ec871d0e62443c731892911dd028e15284f3051a126c06080b5026a089467a8f7f09e21f748d08a0f045a104c21482f5072618842cf846f0fb21f5c89a910f1402398c051860908f624b23eec49b051a02d467a813507421dd68d08ff687bf1f7486740c189e6058406041418e5e189c311860d123d030627980c1028208941cac2370629050627980c1072a187c2788e33149e01840f282a9021205042bd833b0b3200241ef87750b6e126c160831525e605e45cb47758f5e32ea2ccc36b06da3eda1efc7af16cd05061ef8d3f1bae050465e43df81b6351c7028cbf028305041ef40c181820e542cc41e38eea24f44ac81e28b3313c489a84f303ba284c7bf92271945078e913891c818313cc0b081e309e206742d7864f09e6126c30f85990bc6139c06082b112a51666279839503c61664486813122ee3b5c48a459989e60e540f1901f11d113f67ff8ebf03c200721f9c19d198904c62e2813083c713cc0b0839509e6126c14683f309de139c8bb86230fb202cc0f180ad026a03e42cc84fc816702cc8cd43f387e60e542ccc971240226321f9c39510ca0fca060c28d09de13b406091790b3200ec7fc459989de13b42fc85af093647740608599075523a64d5922722fa24ea098c1311d7d21962d78b1687e7189c3ec92271f9e219478f83f289fb45dc3bc92271f9e0fcc7998f1f09fa32821f9c8e911d6127c479439589e6187c278839502ca293c3428f2913020f342bd80091c96036c625439589e613c41ca84291d060f344b4843b244e24621cac4f30c4e1f643eb8989072a284c1f9498989e6187c4c44a2394d228ba4c4c685051a126c3e784f1033a4bf42bd819117b10fce73184f1226a3dfc71488f1123225241f98f1e90cb13c44f98a2f10ca254249bc01b20b124a678590ed237d235e46b9178923f26e421989a291cf16a4537478794461e1a182c497089e4cb418244f38ac613ca471d0e107c62d942e044f38fba13ca46ec28703b6015463f896d00be087c53f44f3939a13cc46e9227001e238413c89ad094a267a46ec7dd0066237444189631c2a273246ec4f312e5236663f8d9f00be459a46bc1e114fd21a6303860d0ee913ce2b184f290cf0e1c80144f389e6) (ReplayFast.packedGroup 6 0x3c449549e1893601841478a4f027205448e14997852e01844cb87430e3a1cc47859093237d265e8438f0902a208c44e892f301d640da4c1c72514d11cf63aa873c925b1804496496980e61faa32fc6010a2e197c2fe494392ea015c4b047878f0e265a484cda303723722451d2b31a1520e6010806b1071228616d883999164424029478786a60d1c6fd469d9396028c4df4693832206344a145c38c3e228a235c6811ea90ae630d9158820702ac54982b904ae11ac45080e102050ae615c855301562a4c4b4831d2016062485e898285732a540558a9312d202ac549872f0fb21c7415c8189203a260a15cc5c3144211ac45080ab15261cbc3ec871d0572278425880a102c2293c7ce8908857302ac54985b308d6228424d86010b86288439787df0e9e1f643db87790c0e323c53e82b909aa137c2708a8b0d3a2a3c0ee8527093e128498b8c790392164a15cc60108d622840558a93093616cc6478a7d00de145c52f82b905ea2a5c7fa80a114ea05847cb45c381562a4c39787d90fc61d2c3eb87270e3a30c44c145c18cb638ac620446b88d617042e1931514be12140538ea9130511ae0558a93063a11ac52f84850f0d11ae0558a93063a11ac5428109094e0284349477ba11e3c2a349c46b150a0c5c2e180ab1526362c23f848314ea36ac53e45c388d62a1408480ab15261dec9a3831d0b860c5c253924d014226048dd842922560624349478784ae17323bdc5c10b8702ac549865914be029c12b907c8b8311ac54284e101562a4c037933d0312154c77a8982890f01bc99e81890aa6298a235c109015613cc54941038f0e29f2055ca951b0a02ac0818a2108ae099462b85750c85040e22b8983020629aa193c4930999040e11e810285ab186c2ba410389262a5471f88a10d020b540558a850bfe040c4f08fa512120c9c533848508fe297c53a83e318b231a45e0921b0142170417a8ed3151d040e1348e3f11421a040558a85152a4c5425284cd099229d40a88f6f0206421c52f838b07221d0c8278c5b090d0b560558a85152a17fc4c1829b053e28844f08683028e0b5454780ab150a2a544c1829b144211ac4848195047a184c45085c314fa1dec1d38a5e8ef7136498a80a704a61c6c34d83d314d5170e0558a85130611ac4848195064e08f498a84831ead0b56055846b064e2a544c1829b14420a7c4f082850d0617fc98a82d5114228248f38493261e297c53e8a7507aa10dc3bd446b952a260c14d8a21047a0a7c4f08653050a1a0c30980ab150a4c54534871b08d6076c54784d926a625fc34d8a5f07aa29d2235c2d511422a544c1829b144202ac5428191053e278432982850d064c5423584871fba4d4c52f446b952a260c14f89e105362884148925901d647742fc80ab150a29a438d8e87190e170c1bb846b14ea2e6424b8a5e85ab2a544c1829b144202ac5428683053e27842ff8146815729ac54a883905aa27846c68a21054e2a544c1829f048a02ac6ea86f10e361d0479d9087014205440718eab0942346c53e810b1c7e228241cc4571bad0b5641c823105aa28843298d87189a0a1c1198908989b29ac54a84a1189a29f216ac0ab152a0a1416a8d849baf128453e4839930620e46c6ca6b01562a542508a7d08ae26ae0b390089353186c4d545618b6a13842b0826c90732a543098a21053644047cc82ab031216e43a1871d135216d495a91f50d3912ae0c69100815729ac6c68a8b152a260c309823d1072099451081ab12fa0a6c74a87290d4a1cac637871d0e621ffc3a289091dda128415585b90b7a1a742558235256a1fac05589e09b1b15a496d8d8d0b6a1fdc6cfc4df0ad2186c8a6822b066241b26c6c61b0ad2361c31d8fe102ae467a6c3ca950d02361653e84a114d52b9e0d5913f04662b9a5d4c7790e3a413c2428ba89ab70a7c6c6458f8b4e072c2c78f0a8b0308cc2c04b9b863a3bd22c0c18d0a0f3dec2c08f9c830f0f8c0c385ce8823263452141af87ce2e6a0c3c411092242442f6845107c6058c49e8d110aa60f942fd85f724fa0e2c99782f50732400c0d7904d030e16e41138189033a0a0c2838d5b0e3a40726adcd5b1676434c5a24d5b8ff642549478a428a0f4a1c4e689bf0a0e1ea444189631a7625ca6a3c233125d104622883e50bda17dc5fb8569229a0f9c2fd85f30c0618ec208866700fa47d269dc74b0e4a1ce40554d138332065c00e487590ea01120bdc17b1ddd341668281c51fd934166e381bd1b0d33de56d8dc493bb27740e281bd1b091d4e02683b71dc10c0619e86b70ea61d7c16c82130602146c9034b4d8cce2d3247dc191031a23ea10bc66b0cce08e410d821699eb15a49114ce7948622f40aa8b1c922706344894ce38146003a663c55b014625ee4bd904b15c932fe18e903899770ccc7e844ff832e16cc24b84ff24b61a5a652c05d0341166e27085b30b35328e6738fae99430a1c27092b503b639d44b68c81845a29fa63fd321066131363008a0e8f8f111c3e34b9f8ab2135c2954b87875e1ed25b3c74d20012d56025876c80171b3c3ab8421077a002c7294b17a2e639824bdd04b12f52b6e20d841919ed2a7e48c8233145529be5378d75037e36fa537c1c50386356a275d3671461061e00d84eb030e089c826420f84460874107431f80220c7a517c55f0aca2cc2511c21f25a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6435a8053021204343d1d0311a291dbe08d831f011a33cc7798d9317ce2fa43b78d9908b61e8c56485091b360d2405547a38c5e366c1a4842114d51dbe20e8375868e29aa181c09301220b845f38be91cd10bfe0398049192203d46ce83c100d1046e05083ef0606365c17f8d9906ea1dbc679835300ee1e8c05a80e7113e054420d843f0f061b5436786af018647347a18e8102351e8e1818d9705fe12d46cc476f85fe36641818d9706a60bfc6cc83031b2e0dd43b78d93096a02d43318d95179229c483f91de8edf0bfc6cc83031b2e0d0c081837585fe36641818d9706ea0c3c6c8836f246e1ac437d84b5170e36548f985351b3a0ed43da437585fe0c0c1ba476b876612d44fe42ff889e0c0c6cb840b1b220d2c1f7802705fe48da384d23705b63e6c35546f78ab6015c4bd4699868e110a315c0c31a29110e00691cc86070c0c06c862b1a690c0e05a83ef1b3231a434c8d9117821bdc19d80270886032c69a84b70a961aac35786cd0daa0c0c27984448887009c6cc8cf301ce460c68a841b01861b4436c86cd0e1a0c0c27984428def0cc46c9833f083229aa34ccc691b320e6c187838b1b2a32c41988d93068e198616f83b7239a1aa43ab8419065118ae1f7840b1b2201cc31583ce85ff1aac366930705fe3cfc6c9462b804e0cec1b080451b2618a635586cd260d18769018d928b2f0d54081458181a633ca29dc04b1ca114361d78d948a0b0dc408144f7819633ca103d1cd196100063b9876f0d16081c000804489031e640f4846d844e3602202c419239d098e354800b019e33ca12fceab19e507e61d88077078a1dcc3af868b24f503e65c08b7f0cf103ce07980f904c503ce88d80f303ca03e40ee8a3881f303cc0f2911b146e0b5c07c81f9147103e607981e5223628dc16b8db501f228e4474825f13ca1ccc73f90d887bf1fdc53983ec83f3138407c80f30cb206347ce87210a4628dc2a281c903f208cc474426384c603e4079858111d103e651b83df080a199c43380f9063a028c1ef80f304be4204236898f14ba439a236d11b146e03cc0f282d701f228e482d8db51d0a1cba202c0f90146446c51b8651051a097c300866087bf446c51b80f303ca0b5c51c905b01f203cc1ef8b250aba1cbc3ec871d1f390f7e82d848105cb128454d42998e12404207cc0f9121a446c51b86510c020a34341866081f3097c88d8a3708f20a3432880f91c76243207cc0f3146e079488d82d70b5e28e413180f30396446c51b81e505ae065423c80f920a61c840758751180903e607981951e0e436407c4263957e120459440f992ae12044ae40f39512446c13183df01e6179460540f381e6018462d80f90ca221942fc85eb09de165c172931681e70e1c64285f701e5098e131911b15121014236853b01460a621efc46d04c60f7c051890c87bf098c88d8a89080a11b41ef8aaf063a11b4131911b151210141ef81610dee293a236ca8904c625fc51b44238272072485342f183b60bc21efcab709022c7a1d4c29301e1098e1318a8885df18e46e240f981f20fac89742d7a03e0772131ca37223611e41318095051e03ec9b187a3126e32248b3427b844e1522131d11b051e11e44748a3904c612044cb8b2c84c70a3c4cb8ac684bf2ad42408b1c83b306245534197993613842a281d918160c6c965417f833a08e46b241078cae196427b40ad8c3618ea04ec04d04c502563008095013700247254095812a293c14789d1011e1014030810903ca13c404e93170332065c68990f905ae46bc185809b079e0cec2b7826710fa3ea43d78cb68137197404e8315262e0a3c04a89d10332293c047821d01362f84689830b1582018479c82211ce615448d7825f25e215e204ec09b0cba0254527828f13a2023c0308601013a344c1858f3915820bbc13d8eba813b086c979409b812a293c14789d1011e026c20285eb1cea02740568bf30ed618a4185801d03ae05fc112800f12ea099c55040f3893611ba056c095149e0a3c4e8808f00c2344c79c810703a602762f78095149e0a3c4e8808f00c24c5c18a8d131e72288c083409b8136138473a8d1307be007204dc30b10fd025604a81d50a090256030849b051e16d404a903b1f6e0ea4185809b02724d8c0cb8d1301ee03ca04dc0951f6e0c2c0568422812b11b430e846d131211b434c806109360a3c2da8601015a04e404a809d01f2026c9af8a5b0012143433085fd12e218ac072469988da1a644b8c1630936018414780d702724d8c68980f914b60c441e7469988da1a640b1849b00c20a3c4c48923015a04e407c809514b60394188845a8d3311b430ed36300c2126c147850f1a26467452d446d82c610141478601235e00243308b050ade0f3c9b993628847344c9b1440582c2108a079c0f31e721012211c49b0b6a108c00490a8884725c4527828f13a2023c6898a090d32143c560846d0a1618042119081046e293c14789d1011e0c54752861d0bfa09ec92b4423851e2744527808f1f6e3a9421149718936180414785b525e625c40b08a4f13a2023c3ee8be10a2e0c440048e7d263e0b0422d900894131a642708e75051e282452789d1011e288498b826d03b2289a510c50f10fe344a504c64f093616d430082c303aa0c5234cc1610d3127861ea80a7210903c64f080a11e161c6c38e8ef90e86) (ReplayFast.packedGroup 6 0x33c8c18bc104d2117405d8003096600d401c8cb11a9a011c8e6806b0d521b6c38583c11d5a11b46ce4053819e02f4073403b800a36440678d99000612cc19f803b07de014c679920500161e0a029c03b000a033c1f78d911b320cfc0658d35004e01cc3148044807700ac01d8cb100a6074467940538006033c6cc80051b220cfc190841d14d60f341b7403b819e36640028d91067e473435487571f0d00160028d93019e36641a380cf00a6365c015839b196200146c9803b1b32473435486af0d9e1b5407a83ef017602340478cf31a2a107406140f5819e366400184b3083210fa029c0051b26033c6cc834301ea1dcc34580531b2a0e4c10340f5800a364c0678d9906860ec400184b300ee0f12029c0cf1b320d0c3af8404800b00149018d96800b001465880cf1b320d4c8e686b10df601ac00184b307660f12002c0cf1b3200ac758839b0726365c6ca83af00ee0d4c02987730ee21a2c5e88f43008a35340028aef04020df456180f50a71014e1cd8d97019e366400184b300ee0d4c02941238d521b3c448410d9cd2366a067c003019e049c091810d1b2200ec20587c9092616cc1d5410d8006049c658802100d6011c0948d97098634d40a181451b2a0ee416d810d1a2a05641c086c482b33654015837b08ba2342086c10d1141051606781230cc504a609187ee824f000c0158be717d23ac42db81271a9a04a46cb84bd041206fc6c14129800600ac2498eb1019e0f0c094844708163f62094c3c3000600ac2498eb1019e04a416984550cc504a6093802b006a033c170835d2476393418192dc824f000c01584931d6216dc0678be717d20804105820d1b0212f42628d97076634d4016853b1b220d5420587d11b35033e001802b09662fa46c98123019e365c45a83b100ee00b46c881f9078a146c3b9868b0f3647347a18cb11a9a3ac41d084930a1e082c84d8576819f048c6c98003098634d40938d910816033c22b8cf308420eda093c003098634d40398d930682009c131804482471154001402d800612cc3da402b805a36440918d97005632c40968d35024e345409e80030966042403d815910fa1bd2091c02d1b2200ac658812d1a6a049c68a813d0266000c08484b317ce2fa4013807302b21bd43458045069e048a016c02b19620e6c01641239fc63662016c02b196204b469a81271a2a04f408480030966365c03d81590df21bec0168d93076222d41e5402d805632c40968d35024e345409e8003096604246cb807b02b21be437d802d00a70e4c28683c4805b0b840158cb1025a34d40938d15027a000c25981091b2e01ec0ac86d3006a0cec1aa83531b36366420587d106060bfc00e402b821200ac6c8802d1a6a014c6cb84ad01570cec77988b480a7014c68a8129005a34d40158d9100062f9c5f480ab1b320e6425e40ab8212480c6c98347239a1abc36986c880a700b469a802100d6000c08484b3160e3862016c02b1b22042400181231a2a13dc0a2802d0986366444886d11da24824233838b1b2900b603580471b2e00b46cd80ab00a60ec41d78d931b2a0d7c33140ab80d61acc7644053828a1db2016c02106aa046a015c06b000600ac6cc805319e600b408484b316c6365c2618d35160e1852029c443005700ac67980531a2a000c259834f239a1abc3698e19019634d2029c25f0057000c01681090966014c35c86d30c2a058c69a400381560cec00183671b22067c0158109072232c4016811ba39a01ac4ef402b833e000c1c880ab196200ac055833b02361e640f28ec680570cec65891cd0d561ad46a687990056162c10d8d82833f0cb40cf8443819e36620cfc19f088632c20e8c08d24d5067e3158d9b06ce02ac6c88d9505b60cec8e6806b0d521e647d4874d03ca13c427d8d4d0072067c6c081e903a2360c1108d9c8c57365400180ab06760d8c6c9866108870d9c6c88443021204b43488d34888700d408d878b065b365400180ab067633cc315836d06c636646c9841d0886473c658875d1cd6030c63c8d1508ba0cb2315ccf31b2a18ac6cc879500724992315c00301560cec1b08d9310fe110c8e78cb10eba2b0c9328e6b0c562bba43fc00301560d843d1c4211b251e56679841b19e602ac19d811b0f2a1ec435486cf01861e8a3d8d1cd158649945778cb08f2b0d9c6c8802701560cec0848795196204b40938d351a2a3b042a54793873632c2315c1270c550d9e001838b1b2a02ac001835b1b260d9c6cc833b073619863308cb0895b01ec0108b568007365c1d980031b3212d405587b11a6a032c67984ad067621fa256c41b029a1b3c3c98891095a345422e918290ff01dc1d984b51e5d1ec66cb80ab06761ec4000c07b00011ed691b86b10df61ed243ec68b246d000e6cb80ab01b234d40018d9306ba364491b86b10df612e41d987b48007036469a80cf19e6000c6cb479b9b360c843af868b008a0014561879b0442234a433c391196120e61e38d94815702ac6c883cf1b2e1fbe1a581028edf08f49a28f3a81573bcc6c980ab1b320dd620c837481573bcc6c980ab0716365416f839b19620e641cb811b019e33cc22d876f00762f9c5f4842114d60d246cd86330cf202ec084812910723452055c11b1de622d4055845a876f0e6c658838b1b2a110c1a48d9b076e0b7c43387ef065d219e03580210076)) (q (ReplayFast.packedGroup 6 0x9a627682e8817f186405f42638d02115c26641f1890607bc0f8912684bf15a428a420d8c1a440414d8189154e1a82105d00f020108260768d4b04e901c63bc869f00e1081e18783cd088e25645a68ed5099508065e0912d1841068e270854502f2254c0d18f2718b507e624b869683a32d2414b8a50833f21bc081416f8516158a0acc313116102b62b480ac829f124c7d24145814e174a095d0fd0a2504a63078f98824f138c28b412384ce161208dc8d31be9045e0da92e8821b06440c6894481eb0a948ee40e3890a1732069c4e72635033e99e83170161032e30f8a648187180432982850d0a283a055c6012651024e14281d3054a0a02048c5b30ca2180404a82d71cfa003a041d2fd0205018e031916480ff49344c0889480f706ac0004073810e4bf4593407187aa118a036c49b051e0184211931680d3124c84d4067837236f2029c0ed0f2100c618e8f12805300c401480531282063477a89be80a700c4014819100a63bd447040538052489c018c029033a2df41338057047210445784029847229e40ce869304ce3562011d18b193900568a78b28801b332c0df8cda800b30744ca400384424912000c0050676000c66a8023001a00546c8835b1b2e01dc02286b10df6000441c4015802a3664002833b00063354011800d006234d40008d9517ce2fa41fe87091b2e0d8c01486ab239a1ec46588053158500a60018cd5002a36641fe80011b2a0b6c002802306763e6a00ac005067600340008d9506c20d746cb80291b21001600a80051b2e019c6c880311a6a0d3c7ad8d98802b00146cb800d066200540018cd5006234d45f38be900d23e3c8e680751962360c1cf8b71095e018a034c0011b2a0ee400683310032019c6c882db006234d4354874d06f6322c22e8d150202058c43b4005800236540338d91069648dc0028a6b0d5212745b340679de60032029c39f16e100360368d93000236540018cd500a6365c45a802300ee0032029c06d006234d403480011b2a364c16f800319aa034c0118d990d320d1c658806707361b34029406d9b2601b420c8d9880db00c469a80d300d333cc6c980011b2a000c66a802300da01c403491ce80e3364c0188d35116a0d1c1a48d9924ea366a036c7a319e500a691b8077005101a63ae87611cd61ac497690e8806300c46cb84b900f600046ca83b9028601341e44031828600046ca800319aa01a46c8803100e201b419d836100e6364a036c0011b2a000c66a8083196201b47f4807f0d65020e03480831b263d8c0494083810602440384093800633540348d910062050c0008d9500e701cc3a9868b008902460008be717d20cc4175801500320e7c1ce84c10cd604ac64b8bc500c5020e0008d9500d2364416d800319aa3454233918f0dc60e0464540719b32000c66a80011b2a01a46c880831a2a3aac03840838106042c23387e70d96463a034c06919e602440018cd5010200046ca83b9028601340398c508123108430e406981260cec04880011b2a0ee40a1804d17ce01cc0348d150156366c0658d992406030c6c9845d05be41fc75b89690ea612cc24e875f065e146c2bc86332455032e0008d950772050c02684b712d1030e9018d930002365403983b9028601341bf40ab86921872034c073000633540008d950772050c0268467231e1b840344093800236540018cd5004601cc022807f0d5102460018cd5022e1e4a038c00302a2038a029cb911b2100b60b790b280531ac437d83c68003000c66a805300e234d40008cb1022e00a493b8001196201c469a800319aa045c0168d9100623d8c08d40018722365c0388d3509720ecc03d809100020f12048c02d1b220cec19e86631b2501c60388cb10722014c6cb80911b26198c1b280d319e600b46c892370d1601dc56183b3043e086c6c78f051b010246029858100a6024c01680911b21024e0018cd501021602038c04700a6000c66a80d319e602040a680710126364c4f4842100d63142049d27700a501c602980d319e605340018cd50102011c0168d911b2e00a4038810901220ecc6c9866306760d9475a87b081230cf41d88e5308421b643b08b50805b014c0018cd5072632c40168d930716365c0148071022e34d445a88750d52034c0058cf2811b00441258c0f00c5014e0468d9706ee01dc029408d90ce0ddc03580539b3236540018cd50046014c3b58d9680a73664029800319aa008c5f38be907220e341c5838f196236441a7804502361aa4084811702221cec3678d351a2a47440b48cf305520b0c15a8b831b06363c1348481029e0a8433e8d9c80a736641e6838b1b2200ee1a78102801b003402240298076000c66a80290156046a01dcd9716c63642016c35d0cc500ae3ce8bbd0da1001691b8379170d000e00180cf005a33cc00280cb0995001601d8d9300a60cc401d8d93000a033c015800305d631d494a4053879a000a016c03b1b26033c6cc802b17ce2fa402980190122024c0478d15011a00b46cb80c302461ec2061c3631cd100b6029803b1b2600146c88be717d200b41da853f1b3902360498091003200ec6c980051b22033c6cc8be717d20cec1a6810c80a700146c880cf1b320d3c0298d15019e366400184b30836224436c8e6b0e1a1abc21f83ef005647349358cb080a7033c6cc841b029a014c0158b77000a) (ReplayFast.packedGroup 6 0x20d410482c287d3407440f43dba03620aa161c11d04eb028c42c42098fb21c743738821041244fc40b42098092011c80e8f3b0312028404a8fe510162edc41f41f79942171a08fc73120361c743738049008e2064401901d176e062403788248123204c80d8bb7173220444008091102904761618835023e047440b411f831a08cc29c88610092011c02581f70e2e1bb45ce820902a22edc08f881d103614348b042098a461d1c78a411f847a011c0258233031a1f4a08ec3e909f601240268047023e214c406811d0aee210208ec8610a76047c42b868109f620341f4885300920134023884b07b604740a89160823f14ec42a83eb10c2145429c8049009a011c025851708fe12942c0855704ea082439b83d10dda047c0509169107d155e43086810bfe155c2b184911075160628b8049009a011c2bbcb990f1e1bbc5db4557850e209a28ac8610d0214e41f4804d0096155c3de87390aee14542c0847f217116061f488610bfe0b0c024804d009620c44268275182a20a423c8fa48a2b0fa442885b510c21a042ab87bb0eb61ef439c85ff058601240268b99107e12445e285148aef213c25288468aaf4c0442f8861009a012c828885b0a7f186c2b48efc8a7714e416183e900920134023853b10a620dc0aa811d07b6212a29dc49f0a2f21441f4c863058620d4024804b0a2e14e45ce86e51df209d41f48279105914e627d880a8a2f0fa42d888610bfe13ec1618049008e145c40288330d0212245e2882320361cdc3768bb7181220ba28bc3e904f220b4024804b04ea1cdc376886109f60124023880b10aa2edc41f8c591042028474743e987d2217a28ac049009620b413a883487d314541f4901b105914561f4804d00961cd43a88c2520a2216c416885910c2012402585b523ea0624829450d8d0221521f5c2c310690fa6161883510c2123400482870b6e426c28a83eb07d2143228ac861091a002414385b72136432c23783830a1b218427d804d0096202c42a885f26ea120c3758c150ea221648288d130a1913ee4308e3f09f51436169885a89f7215443184a1109113de056841085870b0c131886085872154161886109ee210c250885289ef0f1c22887190d0617fc024804709ee1e3c3778739203613ec24e883b176e392440344fb893a209a27bc049009a2e6424e883a8587218427b8719091a0b0a27bc6830bfe13dc416901b047e1ccc73f84fb107e122c6439153102d13ee02480470e32406c57d873710161bb45db44f789ee01240258855101620b442f84831756169c4bf881689ef1a0c2ff828d0e32275227ac1db0b62444c116859e898b187c01444c1879e3eda25ccb25035626da257cf2b043112b60c88940893316640ee448189ae1564473446d94b202548ad446b96f22dec33c430186022dca1e3c265078d118e0bb92c088ab108468743fd87fa040a221ccbb020510fe111821d042110d64da90d888471564762440b8446408411492d4871f06441c743fd950e393444c43cb875601ea1e3c3c70d0618fc2f785ed11ee0ff403d8223075606c4114821d23ba19dc1468017059603fc0b383ca880b10b408143fd93564dc21e5c4710b9d0f265d88962859b0a2c16681ff23b90f1e47b8263164a23dc5a083c589422ba21dcc3471ad10ede57589c5157a230c54683d3090a10b4871426382ce124c13143af9186029c55e43ab84520874166439d91fe23121c0c0a711010bae3cf810282a7155c0814089852e258a018c03101120e9c00740b7943e038403140738b4a2b82018c073085e2afc05b8073085e24c41c085a5006102de039842f126202dc1c08ab302a600c2039c0b700e6338c56f4073801e02dc0398a4b016e0e0418e8ce31d5e266a039c5a500e5054e2d29194816f02dc0448381063a095c7bf83cd25fa16cc18890811cb228fc02786230fb21f7c373871d0ef21d3c1758a9b11522bb457a8ae9014e2edc26e85bb0a4e048481181531dc90bae18e842f158e2afc15a8aba816f095c4bc80899c66338c0448433016e2c6c324860b073a0e0485540b788524ab40c4808908662e6c4db4063892e31a425383170b6602dc5e0806281130e741c0831d05d626640448ad685d70e741c08429063a10f453583ab20822b3c17543ab873a338c1c0831d1336022456f439d99c610a41d5843315da0e7457043ab99c610a418e89b7254a3bd40508189255a4aac344439d8b4e287c492438f831a24821c6c0a104a90bae17592ac8703003c1c0838d074e095a1c6c38125fa003a1c0c38109ea03cc214831d185202841c692a51c4d0e3663180f2870310a423c80f3016a10541c68ce307010e3621e84331c7229aa1c0c31722850dfe0df8d6886fb08cc49d437ba0ca2c8a16ace7b05aa11aa1bcd1af126d0d9e00b932f063d03de07b896d0b0e16bc91f8a7e86cb08f43e08f3a86b7135c473434d851e158a0cbc095032d07663068e7f0fb640740ec86228533135c53481910ab23d020c7c5590466063c14c4343890a0cfe053833d83220954641873d0e450cbe3d081911f610cb6653898514d50c8624a8f728607138499e42ff8cce4d7a175c1890b810ba67f2802885c3192c4f042a18bca0a82048d01f0121083e806820e85b7126443442d78c062352169c4df19e90b0e32990d6856b183c21a42a18be6448a140c4851831))) (q (q (ReplayFast.packedGroup 6 0x5762f1866d220a05721aec10b175905763708031063a312c63b80dd06c20d7406a8bbf18e231845ca9237027e1abc3699267055240ac0ae46ef8bfe2322370c6010bc6177c2ff800324221b82375c6010bfe1bda373c6010bfe331a372c66d0bc64412371c5e30cda1b42370c5ff0b8e3d2c63d46db8bfe484236ccb350b762cea368d105001d182e300819d17ae06d45fe44a983aa44143e242e7852e0b9a20fc4950c1502fe14d823d07a6094438d87230e3a1bc43aa874308060ab4242829b0e521d0c05f82ab00f212a42c342358c2a196a042c1ab2202286c10487bf083e1dbc11a85bd010a18720f7c65303de0772305c6530c151b368908d708d973bd49bb92a483b303cc0ec86ba828b12140a246c99a7628a2363c28f132d1b1611c8d588d8729dc05389b11f922c622e9c5ad09c2187c06585790ba51ae64f588728d6b2c9c330469f81e613cc593869e8d670924971464580ae1912059c0b30c11162e21d858a8d5744d435f46a1923224945f788708d3f187c4e7469987a62b82104d0690caa0a620f3ccb30412079c65a4697802a10e482b462b8c560634388469381c63fd4459469192321a34438468f8c964792346c43b01c51a2e2a9906f0fd919de079831d226a1b1a330c8bd01c62ad2322c0f30d8d18ae2d38be522ad18a685e8af88c3b05342b04295852a116a30ccf0713dd185614d823d0e961c943528c2c876f44fc7538f14875f0ebc1db460b8512426a304c28911ad06560ca8412896f12dc6a2460587ca19122e9c12b1e49173643784bd0b09172647885a7142102ae24980090155170678393408b3717042e485d51ded16663008cc88b1710f4555441f8f7e107c8344035806a1fca2c3c0350fd5160601a86c2858f00d41634577806a1fc22b0c03518a1155e01a868c8a8700d4765453b806a3c3229cc0350d1d148e68f83411a39145e6f083411bcd145642e8a068a1b403421f42cb8452087416544fd8ae608ec2ba44fba59e294a276c73904e1128e1c2859a88d315bc18892550bd61902219c451078d10be4d4866723e9104e2d4850087d74704053907a85df0bbc6e343e9800218e46d043db9a8e28ca025c2550cb21c8439f804a86270c4c551843921790c4e0ac8ef485e7029c94842e980ae2c0a161cef5135909d60538364847711641e3420b98aa30320f7c289161d07a60f481ef1aad07ae10581eb03de301a105cbc703d22f2a104ccb3192a07ac6ac41fd83fa06e40e28da483fb2a746e641fb945e040a08ec68305160eac11b8ac2819f38241b78102812326fc58e8ae1128210cc873406d9c52093a02ecf2104a901363098efa809715647b040499252174a023c0a100d900fe2738544806b218c08e8209006a1f644108275253a216c273803f0ff61d0c84a86050b722ec440b403f905a012c1048821023a3a6401a87d90c1a188c39481bb231900d60238189007e00d446e8274806b011c0c480350e62047480d88190c1a188c55383da808f0124023803f0e3a09d408e8ca109e60fa2024c04704ea00fc38e86750091011e398871d2036013201fc03504ea047401f804700ba07f418983eb154e4a5c0484047807e011c0c68812808f09d408e8189008e4a5c553803501234a8c081404783fa00fe01f8047102e065442c4047807e1c4c023804b00ba07ec2d48858807f1c4c13a84e100de062401f405d8e3a0b0a026d01d1031012608e805707d100fe104804700963ecc40b40358e62406c416820b012200d401f8317033900fe048871d041200d40c482550142093c2ed820b0e26011c0258c21007e01247d9881480931a7c3898049009a011c02584690cb211fc0fd8800807f125c20983e70bee484c87082750b5e193c144819d019e00fc27e822d11ad00fe301805d097a0db41e740358122125c13a820b0e3a08ec18c826d214600d41c3803f0d3e1c4c024804d008e012c1744035892e1c7418c90a304ea16bc34f871300920134023804b0946239401a8c2105d30bcc80b881505d22002179c049009a213440482e988fe11a211dc71d012208ec24b82750b5e180c174801b00320f946348fff070a13b418482f30c120e8c2a18361066d0ba604882e9047a13ec217827503c2496a217c23d04ea143428b8515193e023c2c3806f085d145e13a8049009a012c68b8b5f011e161a28ac275072609b4217c42f0239143611e84fb823a3f94217c057103d0ba61058209023a024438e82a90c3e094405082e8847717ec11d8251014243845b291668417082404887e30e961c7413a81db12da236413a8279041210bc0c48255049e028411d8c0f174e0a441568151149e082a217c5610312095408fc0a103f1024639882750122047c80d8825085e328441e442f80ae047208fc0910d3e0474024804d1732047c2178057109910be13a82790e6204741edc05707b5047e048809504ea1384650811e812302440fe43eb83121c4c104804700963eca189c7130412011c0258fb3102507f63898209008e216418981fd10250c4e42c87130412011c0fe804d00921a7c5cc88150e621b9c13a804720362edc408901f1001024634f87310dce0474024804d008e02443898209008e012c7e542c3a03a203a13ac11d04120aa40074209823a20d413a811d041220847bf8e310c46159c4588103062620fc21788488413) (ReplayFast.packedGroup 6 0x1c2c37e8b551e2e3f3414e80c9183e099c5c582b7027e2ed207ac00b0046180407a819d02f23c9c0f28b8d007a05746178b5901f2308a0aec0f502f22e3401e8601033a0794793801f001606e45fc8b5317da03e61a5879881eb007c012c025037e0d3a012c023004a2f2a016c01f004618042ff857324220afc61b401f804618042ff801f0ae648441118c3701f2008c30086710cda05dc113401f81ea073411b802d003e002c0f5815c846f002c30085ff067615ec91a41eb8c0206740f5853701f107ae08185ff0c0200a40ce85e30bbe151c1b581bf17ae19bc2ff860309f24afa0aec601039a00b40ce801f01ea146c00582370a6e07ac0ae8c66846f48d428241eb8046002c923851b03d606fc5ee41eb876a06fc5ea8b8517a5073600f80f50a7a06fc1c88bd8805b007c01681bf07222f52016c01f01ea002c0168537246a040c1b8826f01f100b628d800b0c02178c2ef85ff0a8e15ec016836f02ba0ec4011800b248e146c0e68b851885073601186710cca17fc13382291a790576011924718e64adc62f402d804619c4336826f02b9007e011800b0a3603d461b853d184e14dc61d8c2f039a2d6400f8bcb031a08dc611839318563b8c1118759180e3bac01641cd804630dc617801f068a1e6411181ea803f008c30085ff04de0734231819d1846007c5ac81e5060103d601186010ce219b41688023038a03d2137c03d039903d60e18bca801703d4137802318660714005426f84de17fc30183cd257d09be13e800a81eb002c30085ff01ea32aa0aec223042103d61b080f504560d8400585530c02178c2ef85ff0a8e484207ac00b0aa618042f185df0bfe0572012c1b517c5002e0128023001603d41b682cc81eb002c91e80230599002e012800b0c0217fc9b08bd8804b03d428d800b004609bc15d833b004a2f2c5ec8bd506d20b3c5e982d9058a1aa43ab832b077e2f7429b834f83722f0a162c0230e062f2a012c26f00460b1415d8023004a0da4166c1bf186d009607a826f05760b340118373004a06fc6114025804a0cec28d802305b206fc0da8c1b17c614dc61d83bf06561d84358854b176a035c1aa8b74859b008c0df8c32857709bc00586010bfe040c15d82cd0af631da166c10300460d1c162c1bf184d0aee5ea834717ad09be005826f0c0217fc1b1857a84df2f6463b826f079a12ea137c1031de60d3a07ac00b004603d461b80f9837e2f6207ac6010bfe15ca005c2c5072203d4148800b0aa60aec0c480230c02178c2ef86650bfe180c908854904ce09bc2e2831d14b22d1c5628fdd0ddd03d601186010ce219b4168800b004603d40e28c1e81eb002c2a985e30bbe45fc00586010db5002e16680230cde180433886650cda002c1b18c3701ea03e490f82bf83722ffa07ac2cd00160aec011836306c231dc4ec9239186e01d407a82bf06ba106c5ca435d81a23aac1ae8bbe81eb02042358b9480170b3419d82bb0cde19c4332866d01ea0dcc06d80f9001603545ca439180461804338866d05a305dc1118227a6560672005cc6b004630dc03a8f8f00161aa207ac2cd0c0217fc1b6857305a218040ce82bb004619c4336860b01ea05dc111932a81eb02f401185e30bbe179c33885ff0cda17942a882671ef2089c10a839101e9182e300900f033a008c301860a85a318040ce900f0046180c168860b972e3b640bc831485a317fc15d80230ce219943058b6d16ea099c06882d1037208a45b7460b859a0db42358b9306aa2e3a235c6010713403c064435588322762166c103247a0b34300893706610aee15d8c43058b00f401186010ce219b40ce8b8d073612ba15dc0230c0217fc60d82bb189615ec2b983630a36311416281b900010b160118c1b00ea08ac95b8c4e8577008c0e28c1a8047008c15d923d066e178c2ef80028577008c08186010bfe0aec1628c6706aa15ec63542c58576008c08186010bfe0d141a4857b18e10aee01181030cde19c433285ff0c0619b491e82cd07360b1415d8c6b18960d1c63b845b098612cc06d8bbf161603e21a7c357069e3182167c027004a2f4a166c38906923172162cb6906922d8215dc02304fb18042ff8caa846f01dc97f40f59aa21b9a011c2bb04fa008c33786010bc6177c2f385ff0c0619b410d9105043a088411b84fd01ea0b3c819913513ee182c07984bb17723cd450342bb843a08842ef85e304fa008c30085ff0ae60b3c133900884fb0aec10f85e70ce217fc1338c3f043609f437189748577058415d82c5067619bc30085e70ce21994301866d0da62f3c921819d201e0b3476c8b5d03ca03fc23587af02222e82369c2c5036a1b4610e8000897718042ff8603246606445938ae282bb1534908402380461b94370402382ba178c336802325fa1b42011c60100ae2c7401182f50c063dfc3008057164e18943ec871d0dea0dc425d899b227e248411b86e28977180c7bf860100ae2c9c31287d90ef203cc92e80a10c063dfc3008057164e18943f0876701e619bc2f185df0bce19c42f283c309761bac25081511aa224541c8813a8047180c7bf860100ae2c9c31287d90ef21b4c37a86030c02015c5938f7f0c4a1f643bc86d30e6203cc2f280231fea1024572899b159a029c4538c0113fe46e44fa46f58c06180402b8a9909422ae2369c60301e618045558fa315a9)) (q (ReplayFast.packedGroup 6 0x5ce01a810300e610ec30f85b31f560bd455386270fb21de40b980f31f46040c21d80e3115105ce553843b0c4e1f6438e800f0156028e89f869080e726440058035154e040c2e1861f0b663eac18d80730c92183431187d90e621c740078ac7227e246405580091556076424f8045091a11844f6924f05660ac41148e9080e72afc553843b01c62312038c48d008900d602b8025804a290c01284c5004a00d4028c0f9137d00d64df803500e2014459d407187c21a22028c0510c2a1f8a01ac025020600d407c88810326262a01ac00f00e628ac4b78a45087608f402890450fb21f5c05280a90e3a1de4393807112c229843538e2d02e6053401a4071887601443ec8a450c8e003c038901f008a11f451a86be806b16e40518ff5094a0bdc01a40a3a5ca0112039c0730989021e1e0858680e7003c2d8828f00e6258488180510fb21f8c38e87310e962b741558189046208440e4892b12be18545064073a20601443ec87e300e2262c30a8ab880e3003c178804508fa01c2028cbeb24dd009602880a3010e009430680a300e618943ec871d02772ad48e088bc804b028c0398881131600948f7407380e601461d380a300a20242039c0510c3e32ac004861f0d3a002c05180530e5e1f64398849b02c20a3477a92a5014204d409d80eb0f2201cc73e839f1e5101ce32386450cee24d44f9849f203e0112029c9c1021a3bd2028c0a31676040c11b805300a207ac30f80a3093e011434e88bd020610f45f587d70fb21c74323924b1e7609cc0508073094227d44718ade80e71284039423780a6028c58e41eb8146159c35a40518016040c029810903ca0aa430f85b7093601840b092510b1632ac2bd800900a20b043ba83150446422a028ccbd1a7e00840a1805080a7014c04dc00b0d0a026a029c6850516028c11b831d00a6270411e860d1fae02840f5891480a7002c11b831d0d0a0a2c05182470b6e053c72089a7008a096c39792a50fb21c74398805301422aa435c425b801608dc123828b0b6e269c022847f01462cdc9438cbe848f0c740518881117608f439787d900161cc43038685051616dc0a789a7111a011479b829f04e21624232423780161a1414584930ac5089e27085ad025601144a98bfb2596302a016c5ad045600b2106c1bd1bcd048e323823482271a0489b40458b9e044c71f8044823308f414d871e8227048c08c8b13146626b408983db041a2c52091c2e91625046658980a3008a2c4c581811902464a5c0c4892d15fa0c4c4d641239606044c4978b13020606342b382c282332c4c58a831d0e5e1f6438e8b030fd2044e04a804481a71cbc3ec87311e6e034c138410b8b5230e2022c123162626b42e784570d02089c022823d162a191c14d8613116648a4551849114ce042c0e68f3b0226046474a41cd85361c743a18a1c822708f4788410b962a191c11e8045116648a455185cf08ae1a04113829b0922299c63482ab0e861d143a0871d0e563dc479d8c17066224f45688113259a087c3788d18808b01140e683db14662c544d684ab125d011609185cf008a1a0458940458b9e053c022408583561dba022c1cd1466048c589810b162a02142d18b03135a280c7148b090b4a06441498613161a47ac55284e70089021658a8655160626b40c880848217173c22b80ad162a26b44598a031c522c243098293254e06ac3b7810b1d29081e17d8102824707345198123040e2c544d68d470419048e10381cd001e048c55189ad1166029c6508f0f1405048e2798b030b9e073418b861f08960f7463483310246040a113c1cd1465084e55392ad215e3f920a7c00b029d034e2dc80d283d7390455441cd839a07ac589820789e62c0a0f5c1cd162626b445981eb11622a9c18b831103124d2c55141eb847a1b2c1798aa2839b0f1c22b81cd03d62b444d6815f116507ae2198aa2839b10cc079823b020622bc4d28aab07d62b2a0aec155227904fe10387c6820313bc00b81e10d66151408040f981f213cc52140f989e62cec0e6800f09e604fc0ae8213053607ac7b480790afa183430f92110822472452381bb048a03e20e6c4f3053605740e681eb1ed2054475e85b90d4e2c7430f8cab08520f342654213923607ae3a287db1c621d0414d9231047a1bc20e6c4f31179057609f829b001e183431187ab0fc61d2c15583c10afa3da40a1807901ea16fa09fc15d09e60a6c28d800f0c1a187c90884110c461eac78181ab0b621f7c3eb85bd141629ec3a78e370e4e076c0a182c712fa096c7278edb027d057628d860d0c3e48448bd413f848e394c29540f9937a3a541e085bf028603d636e853a808b07242ce85b9210606cc4de402d844648b2013c0810c3900961c0898a80472ad400fc0a71179002e07a802d003e002c01280270cda008c3388601033a4cac0098215201e17fc92381c503722fe45ff857b06762ffc28d804517da48dc35486b10eae1bec1098bf10a6a469c60140458c061f441c98bf117ea018477180bb0ec201145b7402781ea19b401186710c02007c012819d265605ac0098215201e00b428d800b0bfe180c6178c0717c6306c92381bd186e15ec19d8027184649241c98c2b00c23b8c05d876116ea01163588f8e804f146c0118027008a4bfc6134045867618040ce81e5201e146c01185ff0a6a30ec1da80450d52) (q (ReplayFast.packedGroup 6 0x12ba0f9c28d093608020f8c46f008907a68038044834f2a7c1558a2a820f26ec5208615166503561488ba712c1033684c88b6810710b40414081810207d489340818cb207cc83886e90dda39fc3a4825503e20aba021c319198501062db8493017900ae90181030056064408380d524ea0644081802b2406041c06a856505ea0cbc3b18081077200ac08381910206480c06a80d101ae159417a832f0ec6020438280410716010c1a38fa1199a33b46a78d770442087c10d8d7b1ae6355c1dd82590d2901069018103034e08ac1118229038e010402183471af633b46b9814b07160e6c6bb8cad077607a4066408185ea0f0c08183591ada010c06b80d1199e33bc0408421077a1872083c27d005503566968d2f0c720d1c698402b8322040c2b28d6f052635fc01580dd1a6500ae0c881030aca0a4c6bf80411ade480c6bc810307160e6c6be8caf05be2f6c06d80d519a233c47f4808100560a8c35b8ca90a72109411e84db020d0a4e08185650322480c906427d89e215ea139c50900c509c6053891884df155c3ac410785f610b41e981070d5909b67798d5c8263112492688f8808f3c1c7858189008d002e005813084d7002c2e6416f801605ba12dc00b0699095e0058c92848f002c58b4241801631fa11bc00b134d089e0058b108423002c297420180161f3a0f6c00b1cf9051e005814683d7002c74d41d980163aca0cbc00b2455062e0058fa48307002c920417b8016323a0b9c00b0a8101f6005807c82b3002c90541498016274a09fc00b1c9504be005812e827b002c8eb413580162b22077c00b200903a60058e4881c7002c25e40bd801639ba054c00b0305029600584c6813b002c33c4063801617f2018c0630062113439685ed18da1a048a889ae80c700c48cb85ce80634aac050806300624aa404e80a51522458c05481591fad02a602b8b20814b018c95486f7013a4aa402281590d96028e24e899e813b028c031c30f088e1f1c04e806309ca04fa031c30f00620f342238e390966125c1f7833b09f20a9c13389431ba6373c6ea8051088a1b54357923680a313cc02840319c724aa41878031088e1f1c09f8f45259223d41f38d5280634aa4022864b00c6168c2d985af0146015c018831d03162c02051d2a90ab5018e954855b0016125c18792a900ae018c7bb800f12f642041368159120e06243ec871d26ba0952031cf7f00ae4aa4022864b014600c418e86210fb6018c0c592ab060a23d489a86ba80c7113c03140a38cd60404182409d98d2496a032c00900de06240328df1013a442c039c103006a01bc287858501d201cc007409d820600d40378df10a1e0f3c7734065802a01bc0c48065217a2642032c03500ca003c05e8073006a01bc032800f017a143c0c486270fb2027405280a901421c74071810310de04d425984c301de037c17b8eab0146376c29183bd0646052209ac61f002a116a077c86f01423c1c26180df130e093c75582410a4614e436f85e0817b00d409a8103017a0bd4051822680cb005430f806508b502f608185110a2e138c26f833280cb002c15480e3026a01bc0c48035020612cc0b38e7d1efe188479990b10fae0284052878101be02f475580ef0a1e01944c3859105da12f4142817a80cb00d4037850f03123dfc858810300ca1bcc76885e11a3a0d0421388a881df34fc691813d00ca47ec07741358b6600d204ecf952161005609a803510f23dfc31187d90e3a01bc0c4838d00de062400a8035062e326c43c8f7f0c461f6438e9213230210a404e90bd1399018e50f8062826b00d400a84a700de06240508f7f10f200c483086208163272428a409d808a40742aa4015806a0254037801501c2068c2e740738ad60cda00ac03500de062408180e1062e02c404a8c6503ba00545038ef5090e26e200ac01514260c5c21e8b0108f6080402240158c5210f400a406f806a01cc9ad806f006a01cc24d8095154e187c081809d11fa03cc0ee858b0c4e1f6450981410ef2102405087311426003c1468b010c52457c2e48161026a0eb4075829f174a455c0f688de8283415c35f409d8016003c2d98e7d0be617a42f885f50cbe0504794406f813a011401a826d05ea13840378aa70206028c4c88173006a2a9c270806f020609b417a809d008a028c0b687d71c6e1f6438e8073032e127c55541978c0e1384037826d09362a9c4968a2b212a0a6c2dc8a7b181a05441c58393099e44341354173806a2a9c270806f020609b417a809d008a028c563416d8e5e34e431140a388761a8c569409d806a3dfc5538623006a1384037854500e6407c64285b903922a9c3ec8731013a028c4968aab01a70b9456340a3a1e21eac5d7409d8fb21de401a84e100de15140398095203e302c1e8822304da0bd4081843b080203cc49682a70fb21c7430f823904ce38a48a988cf176501ce0818035154e01cc270806f013a3dfc31187d904ae1de438e84e100de09b417a8aa701a6229434981970145034e553823d0e3a138403785b301c62b1c06580d313da454c6508918813b2644346888280e700d40398fb907fe2802017d1770c421f7c3a787d90f6e455407188c511062304465823d1dea4a9426e85bb1de241cc01780a507ea149c79b816d07ae0f5429c8b01013a1c3c2d38f170b2501ce0818073087605cc0c9d1f11105) (ReplayFast.packedGroup 6 0xc940228279045e171c14e81ad8ae206b470f42bb85760afe02282bd88fe059a15dc0f7020e0aec0a082b3055216dc32882d704fa196415e837703a2163215ecbc905650aee60482b2856f0a9c10987868567032c2428166856316e4989822e853b00c414e42a982ce120c09d42a59c0a107468642a3940e24d479a42938c2e0b82071c23f047a038a100cf750885023e6088a06811b0a1c080805f07260074100808f011902de22580b6810305540404007800e2ce20e8c00703a109f60038b3e84ef001c8db426b800e40f2133c00712b5091e0038a18845f001c7a54213800e25d20efc00722b50756003911c834f001c52c41a5800e11020d1c00715e5064e00389a082f7001c51e416d800e29420b3c007119105060038b428277001c5954127800e2952083c007169104160038af681f3001c59740f7800e2852071c00712c9033600388aa8197001c56240ab800e02ac52c40c3800e0fe48a58b388167001c2364091800e272a043c007129d015e2d9830b024d014e36c8b3080a30f8c022401580f2021a005c0e304a9001e0038051012a002a003c00b002a014400380570c3e484459d82b11415002e005800700ae024499b80528123002c0038057166202cc0488701253902ce0058015000e015c4af9215137615745314091801600540038057128a23b449f400b8016001c270868b120e1f6438e80cb031200547838e2922a623c2039d0f1034d00d60d589cc802b01440058015006a4a5c03984950cea0a4c2d6828906220f34541903b1e4e03da039c00b006a187c02881d909461a1c15287dd0c1100d601a8073047208840288289001607647ff82bd059202ca039c00700a201bc30f8573006a0fca037c223036208a491040358016076c02883950c3e001c9088057120e1f8c2b9800b0b620144144850d04ce041c7ae89be802b00d40288289000e002c30f85ad09c219d400a85d30af2472c0958c8080a3002c0288073252e01bc018831119361384650906f0aa6062400389070fb21c74783861904aa279c053888a80e7001c30f857900160144181900b0312040c2b3806f000e241c3ec871d19421702028c06f00a2002c327804105461a7a037c00700ae187c039809100de15740d689bb11722ac407c92fd0d8501be061818d012201cc0ce800700ae187c2b98029117a01bc55a866117b64bf45408fdc81871a84048c073006201be0ce806e80e70aa40038091031a002c270861f1dea241c44187d90e3a01cc12a80a71321024600584e1000e187c065894710e201cc0c4929d04e24182039c0310af24cf2016c94704662922012c23312e5001e003805700e6001c02b8025005a187c97e802880e700b4048406d892605ea032ca0b053e26fa019c5b109ce075488285c5045d00b6016800a805f244c0538ffc805b139c0ea877c802b1fdc2e140078016001c84081030ace00542c586270fb21c742d680330312139c3be81df00d9001e01680ab001616b4019908102060054016802f0a1e059c4968a731d8e01947938493034605ec082856b008a001c45484a51195019600585ad0066420400a802d005e472c29985ad09ce193c24981a302f629cc1ef8247049a018a017c1670d0a002c5ad80ab1efa0e2c24984ce805b002c01685ad09ce187c133802f220a2b0a017d0810206002c2d680650852187c13380330a1e00bc03991cb0a6a1612039c0150206159c21d816d0fb21c74214861f04ce06240bc8f2701861e3403940c3801643dc036402f8a1e040c2d6823903fe00bc7f58a0480cb420408185670c3e099c032402f8c9e08e4101826a80170a8c005400fa37a2292005c13b0016003c01785b50066062418e8ef51322433c04a819280674a6c037402f8276003c005908100de0624079831d04fa166a007c00b01e60c740178a130066003c59e886a801f002c09d831d001d00ce017800b02760c74019800f812a003a019c31d120e1f7c3eb874f0e4e030c4a4803311c2356c4a840c3942645dc079831d01862844620915f1e06271a061c0f30b4e21aa019c8f307e22332017c13b0066025418e800b001f241c3ec871d001e0c740178439019900ce005831d120e1f6438e81dd01e60c7401986bf0d2e18ac13e40338e3a191c0a0400f93220c7448387df0e9e278c55f92991575002e00582a3001e0adc8af80c300661f6438e86bf028317543249153129900ce18e803281870c7406187d90c46183413b40c38cae457c465904f158d003e00782b700160c7439787d90e3a191c09d80c3034a41d42e48f9d042612c40a080a710e1069600582b7063a1cbc3ec871d02760acc02281a5090a0aec8ff8a6d12310aee0c68f9d04aa29b44f642b38cb20c7439787d90e3a11f434782b28187030c09d42b7827602ac00742b3911e084c452400b827616cc005800e834b04ec328831d0e5e1f6438e85b3001e07b4438913f110504ee15981a500ae009418e872f0fb226fc02b871d006204ea158c72f0fb21cc438e8046834b003c02b80250562059434281a48567015c59d42b180ae4af2154c8b10622483a109cf070312084a151c03100290a762bc892285270a2464487e484fb1a5c31442598142089e610804481c7028411340438b6e0a1c329931703ae0b6c0218fb701c61302021c3090085080624b92d083a7074c18a41f58462))))) (q (q (q (ReplayFast.packedGroup 6 0x496a04dc041008e091c32d87250136001c08f83248137011c0418041048e1aec071804700a20adc0a084d90322441a02bc047092e00c42db8317094e04140f0925a8083010402b85eb0bda0a2404d8047092e0a1402685a304ce077c7c08fb90202066a04dc289007e029202bc289007e194c0268047020e021c04886470dfe099c7dc8317065e015c07c805103d6089a049cddf02063792041c2bf00bd01b615b824a80bf0144181404d808e00c42bc804d1246011a026c10702de017a024d251008f032c024813b008e024c13580912086068a023c0f70196011c0b3864d009a225a023c0f70c9a0124079804d0cb61c9439c8047009201b400380f701e6013413b8f3480db013407b804901e60254326865b0e4a0a4a024c09b0092032c2d9806d01ee06b40d1831d1e161c8c3aa83d30106100a04dc49300921a1406580070136059c06180f700da062c2d782770282433497e82068187026c01f81a3000e0f4c18e8f0b0e461d5497e8207080d026e0038685063a026c14680c302ca07cc043827701ee05040e5850712961dea05ec64707a6184434d40a5820e191c18d808680930124052803f009a09ac846800b801603da024c04d014a032c0b3804902821924043818d1fb9012601480a502ce032c026804906523f72024c0a504d6032c01f804d0091029605280938616024a052c21301c602940b68c6f010d02de0d589bc8167029c11740ab893e0afa038ca3103260ea4066404d8156001c06582670122068c08383d30b4a050432786550b460b0c03882bf016e02f400580f7048a01345c4859f04fa072427685dc809b16e402680eb058902ae055829d034602cc065813b012209ac82140ab853a05042d381a3010e02cc0558167001603dc08381d10c220d2c33f858303d90d2e0b687fb1c261ffa14ec1a3053a0b0e2528106853b168c0ecc2bf181a138497040c383b2030a149cf9d010d092e64b82c283c74cac0bb9260820b198c8b840fd82d2037a05fc2df0209010605b800b0ca6010205bc10700bf04ec25081a28017017c00580b7017e02340ed8007050e078c02a8037020225b48b3801d181e390c07e827d09ae059c04882930195078e02f800b017e2bbc46e405f80be02fc10f90f680bf02fc8898c350b2a0a740ed92d50492092c889805f03c502360ed85b1069617e42d0808d0bf20a76143829c8697076c2d88ba7043e08b487b859f011b0e1404640bf816e069c005803f02da041c0918090816f02dc05f80ca816f0a1c3298ca1028202dc343886c817f041c1f7800b02ce09ac0b6809121ea02fc0d1434981f601121a3c071057e0e8a1a2cdcf020637421a0cd2b08ce3882088ccb91a420444670433b85a23582197ca731f710cae6ee81031bc50ca63238106816f15f405b41ed84d61dea049c653012607b4144431b8dfe0242049c16d0126041c048829b047a31ba0fac1f5051303e414441f58616194c0f681f48617199c00585af0185015e3fb8056851303ec15d80450512461a157c30b063645e20fac00b0051024e043800b8126026c005409381f2065c34380fb0125010e01885b7008602540fa83cf194907d62db8061051e075c257821f2441002e0058106814b03dc0e880f102d9002e04a8061051e126c2db8653060202943a1871d0015029604a81830d0e0c0432980610b6e05b405281f5055e08c45cb92f2855f440404841f5851e075c2578e9f24410296030828f012a16dc9b18a4f02a2029415781f5194908be1e984068177004c00b80ba82df1a14249857324220ca4020816f045e171c63e4329a42209f4003831d04ce135c22f8086864b038c128427989ae09e41ad4323a15a1b5a18ec3a7063a098c135431d801202843428165092a4694267839f03d90c6626c82770f950c3e0188553061e07ec30d8d11079d0c4e24e81a2861f0c5c186c03119550c0e15b81f08603064400341fb862e00c40fd42fb80a20adc20742f7938615644df42f385b60b644dd41d585b6270a082c2e11bd903e60ea80f9093a0412178cfa106ea224a176c2bf00e207c2174c071057e0b12172c33b0651040e1a0810285c30d1408142df8692040a16dc55f02050b662b2810285af0d4408142d186a6040a167c35702050b361928102859310c408142c788ba0fb2022c47100890b162398044858711d402242c188ee011215fc38700890af61c1804481fb03f402240fb81f6011215dc48f00890ade24580448567122402242b18ca20112154c49b0d8d010e0188042853b16c425442378c2e3a2a0d6c3ef035907861868604835b00fc079847d051a08dc022403f807e0acc01881030552112c63482bd008a2f045e483310716134c15b403f85520ac40d682b3053a078401f82be85630acc154816708fe01141f182b1112a001a158c2b302ce11fc02283e305621ea439282bb1e76024215dc2b3269a0aa2158c16708fe011427882b3028200c465582b305523844609429d88964cba13cc65908bd06b613c82b30062040c13e84790346041c2528325008a24e4604822f0b8e06b213cc29d056609e413e8317010e03dc0d18107094a01144998c210562050405084dd0b1d0a76159829d056600c4081827d08f20aec15f8939045e171c0d6832503450aee15f82b311c64ae44324279856600c415d8337020609f40b381a308fe) (ReplayFast.packedGroup 6 0x147c48b807e803b001c05f8789003a37b401b900d000200e40dd8db68073001c00680bf0f12116400e8037201a000432085ef1bda08e411081ff1bde0a0c10f851f1206374a01bc01d1bda00866b581c1036e1b446db401d800e003405f856f003a35ac010823911f636dc0c8898c804300740108fc700010086003800d003a02fc22c8deb0f12008421f8287045206c40438dd300363404653833925890086003801d1ad602fc2b787890b62171c6f7819100a5007600380bf0ade24dc807819d006e00740b5817902ee36b40f280bf1a4244646db8205043e32e46e9806b00421ee47b38f4e806f001c05f84591bd6348401e80370072377465c811119c201ac64640bf825e044c07c8089066e378c195850f017d03e6003811301f21144422893701c504be089900d043a36dc03a851b045208ac6e985811bdd044e6b58113037e36da089cfc70da103e66f5803b06ea37747798de281df0e8409740cb800e18bc2848134816b2cb41648af48087001c05a80430aea112407780cb0bda46ea077c0070922112434091610aea035c18b84148087001c0218b2d022605ec0b74043800e114400684b3016a05fc02f913101de010c07c417f85b62d020bdc007089244c20b7c007001a017c0778b2d0d02124408e818b01f34b64086817e81df11ec59d82d9032a05bc4a840b5800e017c30d80b51a22464459640b5823e00340038569016a04340ce92d90472041c1ba803b04da357a05ac0070aa615a402f8653050e03bc596847b02de03e431a8f6b016a06ba0b7c08d167623ac5a240f9850e194c9a940ef800e1a049a9405f800e0adc028811f05f6103490d80af01f2017c30d830901dd017e02f80f9050e0ac49a9800702ca00c42ba811f0d0205ba0b3c01b02cd05be1e783fc81f3059401880f9023b0b6459d40f9856e014408e8165023e0bec018840d015e01b41c582bf02de03e444288bf2312231a0b7c0071a86035c16a40f9823a059408f82fb014203e402880af00da0afc596848325123a320b6c00d01f20944641871d148a25843fa4167a2ce075c96a4165800e114402891ba80bf001c028805f08a246ea02fc03100bd058600692d90d8905066bf83751af1017e02f82bf023e42dc09dc00d033a043496c82390676041a08fc451000d047600380511ed50456006819d021a4b6411c8bcc820f00340ce810d25b208e46b140d9892e393498e40d3859a2bd2041c00708921a0425292e700be020c85b40cb91de001a060ca9b00ba2b1c2508aaa80bb2b1c54d8991001a001c51584a5056608f414d86110d02115c0e684cd203a05440da8e94805f2a7c006c00704ca00344cf8007001a098c06089b6801b001c006802f0196098c079805d078e10a403d8ae901824394555400d800e00bc02e83c7201a087416580d90019030601780cb01821c8c3aa8e5b023d0306003802f0d06034c14283ab020e017406081150942273208ad1c10229034e7858f3b12c500be00380d3005e0a2c02e80c10d060eac441811580f62302083c00700ba032c55d868307962642017c02f01a7029c08a402f800e00bc13180d3019603cc0608107110621c445283d3047a01ec339839c822b001c0658263022a2aaa069c05d01822302017c00704c608ec02e80c1019604ec0a0811d005e034c16d82f315d222e4558815f1631050602e84fc805f001c13180cb031a24d41c78913005e410c46d402f819600ba09dc0070476017416c819109fa034e003811d033a35ba02ec0070182032c8ea87651eb2154c02e826301e62aac45b8b1d040e0cfa02ec007022a3d642a9876523aa034c06584b301e601745708127840e0cf202ed04300ba06444df40d38196034a08fc4a1158d04560608107094203040658ac7014e232a083c0cb1152029c54d4105893e0aec1a440c182c2030207cc23f047a259a07bc2071e4503c62508b2481c70cc40cf40c1800e1a0c14680c0819b40340ce8a7302ee0c1c7a940cb8866001a04dc59701350296052859705ae030e70784671a4d029669487ef0681026e3f782e11c190246309823d053604640db8e948113001c30d856913523e348f64087822a06c203fcae9136612844e24071811225ca02bc41d15d101360268103007637f2026cdf906ea37da024cdd506ea00ec6e88e4d1b9d011e6b381bf1b5d010605f8de6807f000410683cf017d00a62e382690671002e0c88a0a800f00a409d8007008e01fc00540298016001c04a8047006212cc003800b008e49340fc898123760a5427f925b00ae0c4c15e400b808e01240288007062e2bfc024803f000e16cc02381d903be050432480511f7602848dd844b008e00c4003925f0529001e00381f50052002c02680410212084c03880f1024e12840bd404d808e001c1f080288017001c0fa80f6800f00a4003830d008d001e0058047007e001c083804d010605040d38e65211a0bd412c404d894a068a005c041001500a6020802880930b0c0d14041808e0e9c07c8041048e01340238049010e00fc041814103be038c04882f5062e0c640034091807e011c04181df048e196c39282270142094c0c48fb90601021e023805115fe0bd40208049062e001c0418141020e03dc043809104ee0c8a024c09b009200fa04dc0470136029404181a6814b011c028809503f249341768057057a)) (q (ReplayFast.packedGroup 6 0x88407280a1050a08340bd85ef174e17b40038245034e154c009800101a63a449ac900f01aa0a5476c890f25e9003600380d3001a01c419c8065048a0d8c072806b2529019600680d30faa47cc8048ac102d1015e5618e91034e24da006c0130002034c02b800d00c9019e106814e80cb001433e8066801b004c0698007001a0004002821b25aa17bc0be81b5034e1b34102821b25aa17bc124817b042e2ab40d0400d80020014006805799fa47146e880571ba90126002822f023619a457484a50089003614a81ab0019001e0698065066e001c0098005026215d4106850f02f617b403d821f029e46ec024826b04fa10147a6407b81a60cdc00380650aea143c0098e9080cb09140984043878607ea009c0430446087400981ed057205ec23192608027087411181b1045240348e9822b010e004c95d926102ce08bc1b0835d000a01ec023829504fa0cc42dd8417034e019410489c680f737641b68d068087088c10781ed057205ec333866b06d100d60ec8123137d001e1a68092800b001403d8349043a000401a8b40800b00146248c4700f602e4106824502f607b410e81ad044215d410f833706423754981829500860eba002c07b021a02d4106824502f608742f485eb000209dc0d68575043e01a473a814f0406001c0028347154104360f6817b041a02d203dc07b01a707b411f81b702f60834078407b9682034c12280f1064a034c117866b0cce0434286807a81a701ec11481b100360d540c085750666034c6d941819b5e36e40d881810036088c0d3810d25aa0ce404392c704f90d5611481b100360604806822b04460c7495d92d5041e0ce40438355034e0dac6f48dd91a0e37cc1b6c41d04f90dae0298a17251244921aac57509ca2f7c168839b0015058600080670a4a3a5a086c19d021a05821a4c1b7047d07ee1aa83fc826302e419b8131069a0c5c0fd857506ea379a098c34902622a6a078c0b905a203c21b0c37f1b650d4e20c830881e30f3c00540b981e208fc0db83cf00160b8405c835286bb3f548068bde81e30d7457480f116810d761ae822b04423f521aec3611bca4c0c1ae82291ff50d766f9835d1be2034c083836b0b4616c4029829913990dae1118df306d605ec2f5859d201a014c0c88d6c81a7069c069436b8cd6088c0838369843a078a1b0c35d1be2474c1b0407b80f627321b0c3370672069c49b8f4c86bb0d746f9851d0a3e37948e9800086bb154c1178667045600a48e342b3894a0acc1adc20d09990c9e106832686b30afc27a435782e20a6c4db435586a60b845b582d11bc90d4e16887ef1bbd0d466f4867d1ba10d3e24b9140869b0dd401d8dda86970d34168834a869b37ec1ba8e0286970b846fe40558036004c02a4349880a0b245554347880a09f2177c3470076040c17742a393e20a8a1a3cdc106ea370a1a0c1ad1d210cf60ef82d711462b620acc50f02b1030e484803b01850cee1458207053904c621b8ad880e3125c19c87d507ca1032006c00d00e10096006802481fb003407e40078262001a016c00d0059035600680d480e7003403940b1801a02c2198c00d12a90cbe20f800683df07bc003432d8a7e001a195c42f000d0ca600684fa864b11a4003432387d2001a177c2ef000d02b60568006863b003496c431b9dfa001a12fc25f000d0c66006832c80d301a400342d385a6001a10bc00d042d061e003800d030d0c4e0068410861b0034673430b9b3e001a184c00d09d50ae615c8006860f26a40034303801a247a180c00d25050bb60068a2c85bb003451a42d7801a272216ad2fb000d0b2e5fb800685874a8400342bda5be001a15bd2f1000d0a9e006928481170034045429d801a258214ac00d12050a4e00688ce851b003447d428b801a43c2144d1f5000d0a168fb800684fb00346534277801a476a135c00d12d509a6229800684cf3dac0034265a252001a131d06d000d09667f0800684a73dc400342519c7e001a125cc53000d091e3d28006848b190c003423f8cf6001a0b4c00d02d108ee22c80068473115c003422f9caa001a113c63b000d084e31a8006841b1a0400341ff8c62001a0fac62f000d07ce316800683db186c00341eb801a28aa0f0c00d1135077e00682a683b3003452141d7801a29320e8c00d1491072e2b48006836f15b400341af801a25ca0d6c00d0471069e2b78006834718e400341938c7a001a0bec641000d05ee31f800682ef00344804171801a28ea0b7c00d12ed05ae0068a52826b18cc003412f8c6e001a089c449000d044600689da81f306ac4df40c5894a127459640bf8a1e211203fc007001a13da035d1d9000d01563048498807b00345184039801a3a7201bc493099100862d78346803b0acc264400b800e02fc010856f003a35ac00581911675002e00e8d6b0322001c00680bf004215bc2b6801d1ad600dc6f78053031a290c4a080391b6e01540d9800b00020a5c1148dd28073001c05f80210ade15b4598821d00f626fa01bc01d1ad608846db81b304560002010cded0042007600380bf0f1200747558007017e00dc6f6856f201a067422c8deb155a06840bc817d1b5a000468081e5029a106c01c85c70afa05c4387822d1db6245c062403995d237bc0ad81ab139a0b744ce4037800e02fc2a98785003a3aac8068001037636dc1108def043e) (ReplayFast.packedGroup 6 0x33ec66e8077004d004e0d6801309420c246e581bd038636240668d60802706b418e8cf91b92106c4d1803d076e249a002c03f03da089c1068151078605a4840819d035a07b4113820d01e6199c66282230456001491682a3226a284c35586c10e8601cc215801315e900fe0f68227041a0f3c0f68227041a05440d6803f008600bc0208437035a07f42cb82270cba199c3f789d71c2e29cc931807c808706b401f80c1008210dc0e28e22808324ec0b883b7136d00fe01f82d1059e372a01fcdc90b2e3732014c4370801008e0c38aa8803713c4943801b110606bc0c8802312c60a5c3cb80eb01da0ba2011c4f1250e006c441864f035e168c323808d050e076c080899100d24cac5d489b70462057200dc1af050a26dc1548963093e0d6200cc8e1250e23744b140158232286c88081430029005e1ea847f0472083400b89bf1676470424981cc802f081c140801d067d004608f801717760994028864b01c200440d7817702e211ec37f831705b9004600b80e10022006449d89b7031a44045964019802e047c5dd8051003212744924019802e004400c811f1776014423d84b30c9609940c6823d120a44043fc810b0522285c59d8055055d006608f80171776028c0284017802e006400d823326de06341db910102aa232a00cc01902e205ac041803c803300644db89cd0106267a00ec55303aa07b418d4019802e08cc0c6811f22022cb4018801910f2047200cd13f0e421c1c119818d220238945a0832d020e2cec01d8434802f0004492811f092e254425084a512760d6c06b82fa802308cc00880e11275004608f8bbb00a21274184400b800208cc003893b04722384128887106120acc252815101ae41dc17d8270800f128418440058cd6199c91681e303b90006002823b0002001c00e8574800f001411d8001066e001c11c803e8003001c0028239023e08ec00080890022005c1e780c900160c7c04d4017800200140f6801103263aac32e80070476022411c811f079e00a40644011800203240048005023e001c11d80890472000404b8099063e084401140078452000402081ed000e14c40048f8324e6018a003c00101920004002804103da064c335865d023e08ec00b80110032025c04c91e102e6018c26f831f000e0cec1a24041810e0002014c663012e026418f82c10422029200ec005001208e400083cf01923e0c19b809705d6067c0fa82728027191c570899f007a24942d482348003001411d8000801b19ac333822306d100060098001001a001400e830709be072c04486670a2208ac0ab8262803b001408f8aab01e610a44db8b1d00822b62009c01d00360004009800d079e00a4002811f01e610a4021801f26c606b40168d59046623844c6891900820c22021c32b012a40ec75c402981120f3c0144041840e46c45344029800a047c00f93630681007e171819c803700f4250816a8003001411d8013001a0014000819700de04d4932803f06f20cca000c01309360034004800503be0004111821d201a06c418a804700360f3c19982950526067c16d81e70742010409a80ef013a04cc06f400180120014000813f012a04d4932803f126e0cca000c00103be06b49ac8ac31d220a5414985750fee143c0d58333004a36cc0818db08027001408f800d0026007c0f6830709be199c32e859901f9007e00f800d0026007400480fd000a4a5419a803f0052032c0114029a476008e1e7819e803f06c405d801e802700340798013003a00a402180c1000a10a411e8045208603dc011404595d2011416d812715c9011601e808515d1010e07980c105e6049c4df40298142007e00680fc803b08ec0024013800a08ec002800d002604d400e82d9032235bc49b8845079e038a00ec0f3000a10a4060801f0051004e0f6800d01e6001421481930aa606dc009801d018200a60118ae1208626fa011c9b121ca2b5200ec0f3024e0302009c1ed032606dc0118005001a03cc21480c1040e029c007888313061dfa006c2390009001e6f082df1bb500160038013000a09140d3819d001a0d8c01480d3005a0d7400e8e911ad2021c20e8cea800b004c0068007017200140d38363033a007401684191ad100b60c684ac800b02e4016841901a60014021822923a608ac1a8404380522b0a016c02901a6001c57483091b7600b46d991d3158500b601485210a3a00041158dbc8027004c0784029800e06b2009c007035a034c009802900860b340164043800e0c22014c3751b71004e00381ad01a60cdc00983091b65004e00680d3066e3794106817b0bda001420d82b3094a33fc25f8eab00890036069800b008600140068245034e004c00ec007033a06b41c783091ab1004e10684a5003900360058325001a001c0d691d306721fdc748400d800e067405c81ad096a24d46b483531ab1001e014800d0026034c02b80650442032400c8339000e000455081170529001e069800d000e019406480190672004400b8f8304423aac00981a1034e0122032c00d000e004c7488ac3034e0e2202bc029001a3aac143927304fd00a60068eab24e6077c1128282801b001c0698013001a08b410f80011faa015c19c816115d206e4963400d81a6003403285c70b6200a411080130002001407280e700f60cf49ac84a104f901ee87b812d02d1019600680d30b8e))) (q (q (ReplayFast.packedGroup 6 0x125c2f6840d003e077c187802f04fa0cc41648e1c805f12dc702402b803e12cc01581df079e3502015c03905ea00bc2a9801f04fa0b2401582b100a20bec0a4815924b602a4449823105f6028400f84a102ca017c2e8816c805700ac00f4039805e125c00f81df081a17cc2fd8051008600ae24e827c803f007c16b849102260d6c018801f05ae00ac00b82d48057005c001801103f215d200fc1df003e00c401d803900060fbc2488113069e03640248003022600aa024c01705f6105470d838b2342012470084671a4901260d287830d9e0dd468491d119c900ee01c849102260d6a01ccad9003f00c400f81df0072047c0068497044e17b40f6840d081e0364187803a8073077c011802f092e00e420685f30bf6010e12b804c807300e401180c500a20bec13380af071601b201cc1df0922044c01c835a807737fc5a782a48073044c001834f00e2228a00fc01f03be047c0018031005703641a5401f8056077c08f801f094a2cb200fc02b03d20bec07580a1003d00ae00691fc80530ca40d7401f9a82023a006c0310cd200cc015801f002200e401484e90076003494f914c807300e4019801f07f900ee0088669006600ac00f802909d200342a64039841a0f3a014c0330cce0b2c8d4830a804b2b84010c1911436000411e8a6903221c6c08c910107821c9c0a180791cf203d40dd8f010b7d000601d80290002069c4df85bb138e06bc01085b90322002c4b1801b11c206b40ce802525ee063a00dd2bb0b620a1c0ed80431869002e0c8912523d6006c0054001804200a4011803b0b76146c2dc8039138e23fc27085ad000244141784039910e00a2010c51b005200842dc85bb007600e42ba40218b72146c2dd803b005200e42a9864706c60d7c4e389bf032200844708011035a0674012848104f226441fd82bc8043191c95d83051322008400d847d0a0100e60d3820b138d00060118553035e15d44e3850b0a1e472c0e4803902f201540008199008f08cc4704045833a48540a040298076011c02482db008a26444df820703224bd42818ca3014e1e9c3d4896311061d543928147049e08342ed80f3005226da022c045007616ec2dc80568093011401d85bb0b72012402bc9c7239616b4270900b0392061409580558312066c55283c8809301542ac804880ab00ec4df404984a6011c01d864701e61204470801b1d45011e008803b0b76271c2dc92bb023e4cba022c03b035d010e10f932a80832d2c80e403f808e1f3201dc1ab007e00ec01f804502a6010426b823d0b76183c2dc803d059a14ac3d986a500860972022c03f09ae08f43078647008a097439487cd006207ac023c3d30079011602085bb0b72010e14881d702ee30d4194403f807e010689f871b0e4e19f411b403f847a16ec2dc803f053625f4394872b0e3a1d1480e81bf055500fe0ec81d702ee472c65081c9065204444958f1d046d00ee11e829b0c1e09743b4872880030bbc00040378eea000201ac0dd000100ce1098000805f07fc000402b83e60002013c0db0001008e0d18000803f04bc000401781ae0002001c0090002005c0018213034600dc0b480010006084c00f8023027e0bd400b806b01e600040db81cb0346154c09d8647005a009c7338034804f06dc0e581ed0b4644d448e85c5021d007e0008003034606dc00b80cf0a7a084c09f81ad0936008c0e58663003e0e9409282c501860b4444940238002000c0d1849701ae061c2074017800606dc1e78001002e035c01140178002000c0db821303da005c06380270316002412040278002000c77481b70396068c013802b033a00b401d8d628057000401380031dd2072c0ce802b005e06344a0402f800606dc13680168057000400181cb004e06740db8ee9002e06441364027802e000c0db8535063a031c29e8027094a0c22013c663054207c200bc001000606dc0e5821303460544068802f017e005c7748027006600ac03f403399ee2b6c977402780562b8200bc001005e0e5c0018213036e00241cc809d0396391c0d1836707160bd406880270aa607b40a8828f03160f3c0a480ff049a0b140ef82c700c6135401988a3018200f4509801708fa40bc45682e7111100ce045828b25f20a72017c00101ae034400181b70396084c0d18033079e124c017818b03be013418c833b01160a2c0538cc0805f000400181b70426068c2a98ee905de01fc0178309040e101422a8e0a8067000c0db8163079d009e2d781ed0b8a46b2001c00101ba000a009c2bb04b500168d7830a800707b4113820d02d2000400281ed044e19ac06b80d1041a19a40098231043e087410d8003006617e427484df25aa03cc01380eb024a0bfc0c4803f053a0104021804512c6048c1944045a50e440418040439e6a0a7c9434041942e4a2479a403fa5aa07b4113820d007e1e5c4fc84a1142d00fe16b8797140d009e09c805b013d004e002806103da089c334866b000a199c10a822304f613a40f682270cd6199c0028219041a085411181c9031208940e980b10026009c14589dc804f10ac0fe401384fa2772002c01103da089c1068151008200040f68227007e0014068866702a2004c000803f0086035c06880268087001c18e4027835a009c022804315e901160d681ed044e199c08381fd019a0a22021c42b158d009e25083b3096a) (ReplayFast.packedGroup 6 0x1f0a007c0010356003a00ac5750009003e14d9095137a1ff42ec86bc801306dc0024007834e001600680070012001400781eb00422642007c015001a003c003800909e224dc00c89b704720c6c0f68253108a110a00cc00700120014323802102e20c6c01e81ed07a641a40e84015800a001c0048647002a008401e802f07a641a40e88003212e410a00ad36d0009001e007819d035a16cc00c8007065e0cb40ef8029201a2772003c00d002a003c0ce802501e600143238007006a127c00f4007801e062400280072201006600e8025002a003c0c480192039009600a800f031200141ab817106fa1fe200ec00d001e3b1c060819d035a0cb41ee8337201a00ac0538cd2802b0034007819d035a001432381af13222384119801511063b1c053848519be02044db83dd00390056007819d0b6606240d7800511c208cc8f5896303de0cbc7be80ab136d00260068015004a03042db800f06f2062400481af03c208f480e80a7090a1c6c71b8727004e0964196908105ea05c421b8f22804f00340d7800f03322fec00281d1036200040d58d5b1dda0444148828722da07dc8188cd88013005400485b7001e0624002802702a204648d58963050e01a40b44027801a005401280c1001e0de40f28189000a009c4418031136e083411c8493065a13440c58247133e270c0ea82cd03be00a46ff4031801a003c0c480c1014e095400cc71d0e860062013c6470c2608f450d901d22021efc08c814307821c6c73f8079004e150c35d85ab0afe1a6c05e83d90ac100960078189000a26fc0ec811902a20c3400dc239064d00560078189000a0424147809500c226fc0ec83a9002a0464505849f02a200c2007c01b001e0b640128269000a00dc0b884a1007900de007801b004a0b64134800500424db44db40258ab213c400282f70042074200dc01b25b6006c0f6831b2579006e00d8005004a26fc598823d000202da012c00d00360014323900b004a07ac0d781d103ae08f4309823709ba00fc3944025806e00940074037800a402c00d800f012208f40a88c6f004e048c2d185130bd60c6c01b91490382286a01bc00500020dec4a38155012a2302013c00d08f203cc11c835a8037003c00d8027001a001432381af03b2402c01b81d1065a0b4c0798034806f326416d4027801a006c00780050c8e13c401481af14d20b642ac8e7f03a209a407986bb054e237416e401b801e001414d801b09e20bdc0f6831b26da0d5a00dc0050536003c4df801b004b32640ea401b801a001414d89bf201626440148fbd04be0cb416985a305ea0d5c0ee8145094221ea007c0250052003c106814f004a006c00781ad063607b411c8005198a094c8e9804502820a6c14640258036003c013821f0049009e18d85eb03da35d401381911222088c115815b00a6381a013c1ad1aea36fc0c88312804b340c537401b801e083411c85b30495003e007801b035e00944df900b012a07744708e29005231ba012c00d0036003c07980050c8e23ac0ca89c700b2238200dc00f0212006c0138037000a12840124037801a003c07980050c8e0764751830100b20b72013c00d01e60014323900b004e00d41698bfb03a2171c0d881ab000236a201ac3030dfe05da013c00d001e042400d80f3000a0a6c09185a3093e0a2428982b10bee17ac082813d03be244200dc00506ae26dc0b8823d002a31bc0c8893b163a0b4c805889d097226f2007c00d000a003c5558357136e05c445b823d014e31bc3b78043127612e41698b1c801f003c00cc005005e006425088a8803300142508ebd133d003e00680c101e6001432387430e8a1c743bc86bf0eee168c00c900b0512146417a90c7001e230446282b5115100660e785a914d23ebc00c4005800a192c326801b22aa285c650801e8037001408a864d0caa273459d9155142e0a647218b40800b0034563800d004e03cc00289cd047a05ac5968b3b14d2064408587230e3a30f44a886ed0e864a2401a88cb00c20ea450b801b044243da01ac00d01e6055482f80a7055a04841188029009e43da013c00d158e0c6c0f68005139a2bd45a08b3b07a641a2002c00d139a001401385b5006a083418d824b0bd217ac0c482b723f2017417a901d0e461d5457a88cb090a02ca01ac9cd165a00d401d8af502be232a01ac095004f00344e68005006e009c079804d03da137c05686670cba295c7de825900c6062417a83d1203a1c8c3aa8ac7006a1002026c17f12a21bfc161915e804f27341968005006e009c0bf4037806e0cb44e6804982d62d045738950806f06b418e89cd000a373401ac0b5004f46bc18890810401001611d8239165a46bc002833502fe009c0d6831d1b8e0b841e78dca804f003411d91af000a0cd401a8027006e2fec1d781b103560c8c66b8d37059a0bb40aa88ac80870a6c79d876f0e361c7471b87270e86425460b82ab055a00041e0814d00f206cc07a8fd30b7d00ee0068ac6805300a4512890a80730b64093403181f60aec09b402f801a030401e81af02be0782015c8a911820b34682401f857e3df2008c0c1001b125c00f800d0316004200fc02f0056000c0a8801f0966047c00b82fb018a00f4574849f13463e2c4fd402f803e12cc015827d023e005c06282fa805700c408f800d0056089c0f683fd001a00ac11381ed01b2)) (q (ReplayFast.packedGroup 5 0x2c0169101137d000e00a80050046000c006800b001e004400a80050006006c2a98039032a028400e80210032238200eca4f12a1006e00280230036003623c835b0019006e00285530072451c75140118076007c0028023002a000c0078011092a0d6a008c1910c8e00142a9800d11d6104c008801b0033193c00e40138032004a013c0190399003600680f2804b00640c1401d803204fa00dc00d157d005e0068aba8023003448c400f801a003c06089bf002210145704011801a22f406091c10e461d5405384850d32100a007c0050aa6002c00882070686220c01088ca801707640058005001a00640c881eb0aa606dc103834303c2126c0a381111fe2264c0eb825b05b9002e0e880018016003c0ec801b012a007400d8017001e00940068001000a008c00381ab03d6146c014840b1942171c0138da6805300340d5861703d607841948274804b003c0b5401d8016003c0ec4017835e003e012801b002e007400788ca804b006c04a801c801f02540028553001e220a00fc00d1569005e006800500460304053801b0a360074003801f139a000401281f7002e019c4db4025939a000401486c912c5005e00680c102aa10dc6a4801719d1007e00680c1014e185c0d591c10ede0d9438d802919422d148aa84dd0b9643ba00ec01d001600142a9800f137d00760058b3a8037007400d81e1004a00142a98ae700360074441401b801a00940c680050aa6002c06080a704aa1c84383801b062603e47cf401b801a00940c680c1014e095438e87430e421c1c24280050aa6001c00f82331c4a273432380811e2a26dc0a8801a803f003401280c10056007c0b7402b831a029c12a87210e9e00142a9860f000206bc0d587150a5a175c0818280804b00940bb4027880a00f2012c8e1000a154c28d800f0091007600e89cd003f00142a9851b0091007600f801d008e000400f8129004a00648a58a24804b007400589be803f06bc00ec001001608f40d58ba303b2006400e8001047a06ac5d180050aa6007c38a84dd0052075c2d680e8803f000411e81ab174605da00ec001047a06ac5d182370e521c7489f81768017002c008401980660012005c01d014e00644418019000a00cc0d789cd0016051c4b1401d80320644211801f0ab206442a784d70caa4bd401c825505f20bf438d87230eaa27343d6860f0002149c012801d07a6395a012c24307b21a6a00fc191009500763d680010a4e14a41de81a904de0b9200cc4d70ab20644020820907a60f5c1ec81ab0322156430b823d09ae0bf41fb909f0a9e1c6c38287290f5a071c11b91e904c215dc6aa8b9f00ea3b6c0a58175077e) (q (ReplayFast.packedGroup 2 0x7440028b310042270a002c0070007000400180050046072c00681d1002e2d044e18251118247042498026801b000c00281cb000200345928003000a072c00083c4801b000c00281cb001700045a04003801e000c323864b022a004c8aa40038006003c0058b3b002226340064011804a0aa4505400d9676) (ReplayFast.packedGroup 0 0xc004800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30339 : (runProg 6 (evenMask 217) (s30339,get4 s30339 0) p30339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h47 h56 h64 h68 h76 h84 h87 h90 h91 h102 h107 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s30339 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4055,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,Z5562,Z1108,Z1108⟩,⟨(R Z2157 u58 58),Z6444,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7783,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4960 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1497,(R Z5692 u127 127),Z1497,Z1497⟩,⟨(R u62 Z2360 62),Z6885,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5244 u56 56) u120 120),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1735 u38 38),Z5824,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2582 u58 58),(R Z7252 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3503⟩,⟨⟨(R u65 Z851 65),(R Z5450 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z6164,Z1897,Z1897⟩,⟨Z2722,(R Z7568 u28 28),Z2722,Z2722⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5595 u56 56) u120 120),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u47 Z2207 47),Z6500,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7835,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4999 u56 56) u120 120),Z440,Z440⟩,⟨(R Z1577 u23 23),Z5762,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u47 Z2407 47),Z6924,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3333⟩,⟨⟨(R Z678 u30 30),(R Z5279 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1765,(R Z5842 u127 127),Z1765,Z1765⟩,⟨Z2623,(R Z7357 u28 28),Z2623,Z2623⟩,Z3568⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5479 u91 91) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1969 102),(R Z6254 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2770,Z7616,Z2770,Z2770⟩,Z3776⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),(R Z4587 u127 127),(R u20 (R u4 Z157 4) 20),(R u20 (R u4 Z157 4) 20)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5638,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2265 u12 12),(R Z6536 u28 28),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3121⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5048 u56 56) u120 120),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1643,Z5784,Z1643,Z1643⟩,⟨Z2497,Z7045,Z2497,Z2497⟩,Z3386⟩,⟨⟨(R u7 Z713 7),(R (R Z5300 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u4 Z1822 4),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2655,Z7456,Z2655,Z2655⟩,Z3614⟩,⟨⟨(R u20 Z983 20),(R (R Z5498 u91 91) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6348,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R (R Z2850 u23 23) u56 56),Z7705,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z3818⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z4723 u56 56) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1365 u28 28),Z5670,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2300,Z6622,Z2300,Z2300⟩,(R u126 Z3198 126)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u65 Z1689 65),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),(R Z7132 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3446⟩,⟨⟨(R u76 Z796 76),(R Z5426 u91 91),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1849,Z6074,Z1849,Z1849⟩,⟨Z2680,Z7517,Z2680,Z2680⟩,Z3651⟩,⟨⟨Z1067,(R (R Z5529 u56 56) u120 120),Z1067,Z1067⟩,⟨Z2105,Z6404,Z2105,Z2105⟩,⟨(R u121 Z2950 121),(R Z7746 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4099,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1116,(R Z5571 u127 127),Z1116,Z1116⟩,⟨(R Z2162 u58 58),Z6452,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3020 57),Z7798,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4970 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 Z1536 126),(R Z5697 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2377 126),Z6889,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3317⟩,⟨⟨Z652,(R (R Z5255 u56 56) u120 120),Z652,Z652⟩,⟨(R u102 Z1743 102),(R (R Z5829 u56 56) u120 120),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2589,Z7258,Z2589,Z2589⟩,Z3515⟩,⟨⟨Z864,(R Z5466 u91 91),Z864,Z864⟩,⟨(R (R Z1923 u69 69) u103 103),Z6188,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2732,Z7583,Z2732,Z2732⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4391,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5611,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2242,Z6508,Z2242,Z2242⟩,Z3102⟩,⟨⟨(R u26 Z460 26),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1606,Z5770,Z1606,Z1606⟩,⟨(R u47 Z2418 47),Z6939,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3351⟩,⟨⟨Z684,Z5285,Z684,Z684⟩,⟨(R Z1787 u3 3),(R (R Z5847 u56 56) u120 120),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2635,Z7375,Z2635,Z2635⟩,Z3574⟩,⟨⟨(R u20 Z921 20),(R Z5483 u91 91),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u102 Z1974 102),Z6272,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u62 Z2790 62),Z7632,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5644 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,(R Z6556 u28 28),Z2280,Z2280⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R Z5054 u56 56) u120 120),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,⟨Z1652,(R Z5788 u127 127),Z1652,Z1652⟩,⟨(R Z2501 u111 111),Z7075,(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3413⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z5307 u56 56) u120 120),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u4 Z1828 4),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,Z7485,Z2661,Z2661⟩,Z3618⟩,⟨⟨Z1023,(R (R Z5505 u91 91) u127 127),Z1023,Z1023⟩,⟨(R (R Z2054 u38 38) u56 56),Z6356,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2938 57),Z7723,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3830⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),Z4927,(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨Z1447,(R Z5674 u107 107),Z1447,Z1447⟩,⟨Z2320,Z6636,Z2320,Z2320⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z5227,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u65 Z1698 65),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z7169,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3454⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5431 u91 91),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1856,Z6094,Z1856,Z1856⟩,⟨Z2694,(R Z7524 u28 28),Z2694,Z2694⟩,Z3665⟩,⟨⟨Z1079,Z5544,Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z6412 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2954 121),(R Z7753 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4199,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,(R (R Z5581 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2186,Z6472,Z2186,Z2186⟩,⟨(R u57 Z3030 57),Z7806,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4978 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,(R Z5704 u127 127),Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z6893,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3322⟩,⟨⟨Z657,Z5270,Z657,Z657⟩,⟨(R u102 Z1750 102),(R Z5834 u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2607,Z7299,Z2607,Z2607⟩,Z3524⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u102 Z1954 102),Z6212,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2744,(R Z7589 u28 28),Z2744,Z2744⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4439,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1182,Z1182⟩,⟨Z2247,Z6516,Z2247,Z2247⟩,Z3106⟩,⟨⟨Z473,Z5030,Z473,Z473⟩,⟨Z1633,Z5774,Z1633,Z1633⟩,⟨(R u47 Z2427 47),(R Z6961 u28 28),(R u47 Z2427 47),(R u47 Z2427 47)⟩,Z3359⟩,⟨⟨Z693,Z5290,Z693,Z693⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z5854 u56 56) u120 120),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2643,Z7407,Z2643,Z2643⟩,Z3591⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5488 u91 91),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1984 7),Z6300,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2807 126),(R Z7689 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3789⟩⟩,⟨⟨⟨Z268,(R (R Z4639 u56 56) u120 120),Z268,Z268⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5650 u56 56) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2284 76),Z6572,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u76 Z578 76),(R Z5210 u91 91),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1656,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1656,Z1656⟩,⟨(R Z2505 u111 111),Z7093,(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3424⟩,⟨⟨Z758,(R (R (R Z5311 u56 56) u120 120) u127 127),Z758,Z758⟩,⟨(R u4 Z1834 4),Z6048,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,Z7497,Z2665,Z2665⟩,Z3633⟩,⟨⟨(R Z1049 u23 23),Z5509,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2083,Z6368,Z2083,Z2083⟩,⟨(R u57 Z2942 57),(R Z7734 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z4934 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1469 u30 30),Z5680,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2344 u111 111),Z6682,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u126 Z3206 126)⟩,⟨⟨Z621,(R (R Z5232 u56 56) u120 120),Z621,Z621⟩,⟨(R u65 Z1704 65),(R (R Z5813 u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z7213,Z2560,Z2560⟩,Z3469⟩,⟨⟨(R u1 Z823 1),(R Z5438 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1867 u68 68),Z6120,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2713 u120 120),(R Z7530 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3690⟩,⟨⟨Z1089,(R Z5551 u107 107),Z1089,Z1089⟩,⟨Z2140,Z6422,Z2140,Z2140⟩,⟨(R u121 Z2958 121),(R Z7764 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4315 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R Z5586 u127 127),Z1128,Z1128⟩,⟨(R u47 Z2194 47),Z6492,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3034 57),Z7823,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4985,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1559,(R Z5755 u107 107),Z1559,Z1559⟩,⟨(R u126 Z2393 126),Z6897,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3326⟩,⟨⟨Z665,(R (R Z5274 u56 56) u120 120),Z665,Z665⟩,⟨(R u102 Z1756 102),Z5838,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2612,Z7349,Z2612,Z2612⟩,Z3534⟩,⟨⟨Z909,(R (R Z5474 u91 91) u107 107),Z909,Z909⟩,⟨(R u102 Z1962 102),Z6240,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2764,(R Z7593 u28 28),Z2764,Z2764⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4503 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5634,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2254,Z6528,Z2254,Z2254⟩,Z3117⟩,⟨⟨Z484,Z5042,Z484,Z484⟩,⟨Z1639,(R Z5778 u127 127),Z1639,Z1639⟩,⟨(R u47 Z2463 47),(R Z6996 u28 28),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3376⟩,⟨⟨Z703,Z5294,Z703,Z703⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z5860 u56 56) u120 120),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨Z2647,(R Z7445 u28 28),Z2647,Z2647⟩,Z3596⟩,⟨⟨(R u20 (R u4 Z976 4) 20),(R (R Z5493 u91 91) u127 127),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6330,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z2825,(R Z7693 u28 28),Z2825,Z2825⟩,Z3806⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4683 u56 56) u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1358,Z5665,Z1358,Z1358⟩,⟨(R u76 Z2288 76),Z6596,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z585 76),(R Z5215 u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1663 1),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z7106,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3430⟩,⟨⟨(R Z780 u12 12),(R (R Z5422 u91 91) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1839,Z6058,Z1839,Z1839⟩,⟨(R u20 Z2670 20),(R Z7512 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3644⟩,⟨⟨Z1056,Z5516,Z1056,Z1056⟩,⟨(R u57 Z2093 57),Z6394,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2946 57),(R Z7740 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4956 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1487,Z5687,Z1487,Z1487⟩,⟨Z2348,Z6700,Z2348,Z2348⟩,(R u126 Z3210 126)⟩,⟨⟨Z632,Z5240,Z632,Z632⟩,⟨Z1720,Z5817,Z1720,Z1720⟩,⟨Z2573,Z7243,Z2573,Z2573⟩,Z3475⟩,⟨⟨(R u65 Z843 65),(R Z5444 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R Z6130 u28 28),Z1888,Z1888⟩,⟨(R (R Z2717 u84 84) u120 120),Z7550,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3708⟩,⟨⟨(R Z1098 u30 30),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2147,Z6430,Z2147,Z2147⟩,⟨(R u121 Z2962 121),Z7772,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4067,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1113,(R (R Z5563 u56 56) u120 120),Z1113,Z1113⟩,⟨(R Z2159 u58 58),Z6446,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7787,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1498,Z5693,Z1498,Z1498⟩,⟨(R u62 Z2364 62),Z6886,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3303 126)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5246 u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1738 u38 38),(R (R Z5825 u56 56) u120 120),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2584 u58 58),(R Z7253 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3505⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1902 102),Z6168,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2723,(R Z7578 u28 28),Z2723,Z2723⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4371,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5597 u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u47 Z2208 47),Z6502,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7844,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z446 26),Z5015,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1579 u23 23),(R (R Z5765 u56 56) u120 120),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u47 Z2408 47),Z6925,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3337⟩,⟨⟨Z679,(R Z5281 u107 107),Z679,Z679⟩,⟨Z1767,Z5843,Z1767,Z1767⟩,⟨Z2629,(R Z7360 u28 28),Z2629,Z2629⟩,Z3569⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5480 u91 91) u107 107) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1971 102),Z6260,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2772,Z7623,Z2772,Z2772⟩,Z3778⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R Z4591 u107 107),(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5640 u56 56) u120 120),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2266 u12 12),(R Z6538 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3123⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z5050 u127 127),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1646,(R Z5785 u127 127),Z1646,Z1646⟩,⟨Z2498,Z7060,Z2498,Z2498⟩,Z3388⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z5301,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1823,(R (R Z5869 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2656,Z7457,Z2656,Z2656⟩,Z3615⟩,⟨⟨(R u20 (R u4 Z986 4) 20),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨(R Z2851 u23 23),Z7708,(R Z2851 u23 23),(R Z2851 u23 23)⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4727 u56 56) u120 120) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1366 u28 28),(R Z5671 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2302,Z6628,Z2302,Z2302⟩,(R u126 Z3199 126)⟩,⟨⟨(R u76 Z595 76),(R (R Z5221 u91 91) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1692 65),(R Z5805 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z7135 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3449⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1850,Z6076,Z1850,Z1850⟩,⟨(R u20 Z2681 20),Z7518,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3653⟩,⟨⟨(R Z1074 u69 69),(R Z5531 u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2115 121),Z6406,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2951 121),(R Z7749 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4111 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1119,(R (R Z5574 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2177,Z6460,Z2177,Z2177⟩,⟨(R u57 Z3021 57),Z7799,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4971,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1541 126),(R (R Z5699 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),Z6890,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3318⟩,⟨⟨Z653,(R Z5257 u127 127),Z653,Z653⟩,⟨(R u102 Z1744 102),(R Z5831 u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2590,Z7261,Z2590,Z2590⟩,Z3517⟩,⟨⟨(R u26 Z873 26),(R Z5467 u91 91),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u102 Z1951 102),Z6190,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2735,Z7584,Z2735,Z2735⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4399,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5614 u56 56) u120 120),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2243,Z6510,Z2243,Z2243⟩,Z3103⟩,⟨⟨(R Z462 u12 12),(R Z5027 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5771 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u47 Z2420 47),(R Z6949 u28 28),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3352⟩,⟨⟨Z686,Z5287,Z686,Z686⟩,⟨(R Z1788 u3 3),(R (R Z5850 u56 56) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2637,Z7390,Z2637,Z2637⟩,Z3575⟩,⟨⟨(R u20 Z926 20),(R Z5484 u91 91),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z1975 102),Z6276,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z7633 u28 28),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4619 u107 107) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5646 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2281 76),(R Z6562 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1653,(R Z5789 u107 107),Z1653,Z1653⟩,⟨(R Z2502 u111 111),(R Z7085 u28 28),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3415⟩,⟨⟨(R u7 Z722 7),Z5308,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u4 Z1831 4),Z6030,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,Z7490,Z2662,Z2662⟩,Z3619⟩,⟨⟨Z1032,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1032,Z1032⟩,⟨(R Z2055 u56 56),Z6358,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2939 57),Z7725,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),Z4929,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1459,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1459,Z1459⟩,⟨Z2330,Z6646,Z2330,Z2330⟩,(R u126 Z3203 126)⟩,⟨⟨Z599,Z5228,Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5810 u107 107) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R Z7205 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3455⟩,⟨⟨Z811,(R Z5433 u91 91),Z811,Z811⟩,⟨Z1858,Z6100,Z1858,Z1858⟩,⟨Z2695,(R Z7526 u28 28),Z2695,Z2695⟩,Z3668⟩,⟨⟨Z1082,Z5545,Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z6416,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),(R Z7759 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4215,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R Z5583 u127 127),Z1125,Z1125⟩,⟨Z2187,Z6476,Z2187,Z2187⟩,⟨(R u57 Z3031 57),Z7808,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4981,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1554,(R (R Z5705 u56 56) u120 120),Z1554,Z1554⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6894,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3323⟩,⟨⟨Z659,Z5271,Z659,Z659⟩,⟨Z1752,(R (R Z5835 u56 56) u120 120),Z1752,Z1752⟩,⟨Z2608,Z7300,Z2608,Z2608⟩,Z3528⟩,⟨⟨(R u26 Z881 26),(R Z5471 u91 91),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u102 Z1957 102),Z6218,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2745,(R Z7590 u28 28),Z2745,Z2745⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4443,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1193 20),(R (R Z5629 u56 56) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2248,Z6518,Z2248,Z2248⟩,Z3114⟩,⟨⟨(R u76 Z477 76),(R (R Z5033 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1634,Z5775,Z1634,Z1634⟩,⟨Z2454,(R Z6972 u28 28),Z2454,Z2454⟩,Z3372⟩,⟨⟨Z695,(R Z5291 u127 127),Z695,Z695⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5856 u127 127),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2644,Z7409,Z2644,Z2644⟩,Z3593⟩,⟨⟨(R u20 Z971 20),(R Z5489 u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u47 (R u7 Z1986 7) 47),Z6304,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7690 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3792⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4647 u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2285,Z6576,Z2285,Z2285⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u76 Z579 76),(R Z5212 u91 91),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1657,(R Z5794 u107 107),Z1657,Z1657⟩,⟨Z2506,Z7096,Z2506,Z2506⟩,Z3425⟩,⟨⟨Z772,(R Z5312 u127 127),Z772,Z772⟩,⟨(R u4 Z1836 4),Z6050,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,Z7499,Z2666,Z2666⟩,Z3635⟩,⟨⟨(R u87 Z1051 87),Z5511,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u57 Z2086 57),Z6370,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2943 57),(R Z7736 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4952 u91 91),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1470 u30 30),Z5683,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2345 u111 111),Z6686,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u126 Z3207 126)⟩,⟨⟨Z623,(R Z5234 u127 127),Z623,Z623⟩,⟨Z1706,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1706,Z1706⟩,⟨Z2564,(R Z7217 u28 28),Z2564,Z2564⟩,Z3470⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1868 u68 68),Z6124,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7532,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3691⟩,⟨⟨Z1092,(R Z5552 u107 107),Z1092,Z1092⟩,⟨Z2141,Z6424,Z2141,Z2141⟩,⟨(R u121 Z2959 121),(R Z7765 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4331 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5588,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u47 Z2196 47),(R Z6494 u28 28),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z3046 121),Z7825,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4988 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1560,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1560,Z1560⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6899,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3327⟩,⟨⟨(R Z673 u30 30),Z5275,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u102 Z1757 102),Z5839,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2613,(R Z7353 u28 28),Z2613,Z2613⟩,Z3563⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5475 u91 91) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1963 102),Z6244,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2766,(R Z7595 u28 28),Z2766,Z2766⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4555 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R (R Z5635 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2256,Z6530,Z2256,Z2256⟩,Z3118⟩,⟨⟨(R Z491 u90 90),Z5043,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1640,(R (R Z5780 u56 56) u120 120),Z1640,Z1640⟩,⟨(R Z2480 u64 64),(R Z6997 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3382⟩,⟨⟨Z704,(R (R Z5295 u56 56) u120 120),Z704,Z704⟩,⟨Z1818,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1818,Z1818⟩,⟨Z2648,(R Z7446 u28 28),Z2648,Z2648⟩,Z3606⟩,⟨⟨(R u20 Z977 20),(R Z5494 u91 91),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1993 7),Z6332,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2836,(R Z7695 u28 28),Z2836,Z2836⟩,Z3808⟩⟩,⟨⟨⟨Z290,(R (R Z4699 u56 56) u120 120),Z290,Z290⟩,⟨(R Z1362 u28 28),Z5666,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2289 u107 107),Z6600,(R Z2289 u107 107),(R Z2289 u107 107)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u76 Z588 76),(R Z5216 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1666 1),(R Z5800 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),(R Z7118 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3441⟩,⟨⟨(R Z781 u12 12),(R Z5423 u91 91),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1845,Z6060,Z1845,Z1845⟩,⟨Z2674,Z7513,Z2674,Z2674⟩,Z3645⟩,⟨⟨Z1058,(R (R Z5518 u56 56) u120 120),Z1058,Z1058⟩,⟨(R u57 Z2095 57),Z6395,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R Z7741 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z4957 u91 91) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1490,Z5689,Z1490,Z1490⟩,⟨(R u62 Z2351 62),Z6710,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u47 Z3230 47)⟩,⟨⟨Z635,Z5241,Z635,Z635⟩,⟨Z1726,Z5819,Z1726,Z1726⟩,⟨Z2576,Z7244,Z2576,Z2576⟩,Z3477⟩,⟨⟨(R u65 Z845 65),(R (R Z5445 u91 91) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1893 u38 38),(R Z6132 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7551,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3710⟩,⟨⟨(R Z1101 u30 30),(R (R Z5558 u107 107) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2149,Z6432,Z2149,Z2149⟩,⟨(R u121 Z2963 121),Z7777,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4071,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,(R Z5565 u127 127),Z1114,Z1114⟩,⟨(R Z2160 u58 58),Z6448,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3018,Z7792,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4965 u91 91) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1530 126),(R (R Z5695 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2367 62),Z6887,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z650 u69 69),(R Z5249 u107 107),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1740,(R Z5827 u127 127),Z1740,Z1740⟩,⟨(R Z2585 u58 58),(R Z7255 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3509⟩,⟨⟨(R u65 Z856 65),(R (R Z5453 u91 91) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1903 102),Z6172,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2726,Z7579,Z2726,Z2726⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4383,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5608 u107 107),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2209,Z6504,Z2209,Z2209⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u26 Z450 26),(R (R Z5018 u56 56) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u87 Z1581 87),Z5766,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u47 Z2413 47),(R Z6936 u28 28),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3339⟩,⟨⟨Z680,(R (R (R Z5282 u56 56) u107 107) u120 120),Z680,Z680⟩,⟨Z1773,(R (R Z5844 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2632,Z7366,Z2632,Z2632⟩,Z3570⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5481 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1972 102),Z6264,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u62 Z2777 62),Z7628,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3780⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R Z4603 u107 107),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u57 Z1248 57),(R Z5642 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2268 u12 12),(R Z6542 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3124⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z5051 u56 56) u120 120),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1649,(R (R Z5786 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2499,Z7061,Z2499,Z2499⟩,Z3390⟩,⟨⟨(R u7 Z716 7),(R Z5302 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u4 Z1825 4),(R (R (R Z5870 u56 56) u120 120) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2659,Z7459,Z2659,Z2659⟩,Z3616⟩,⟨⟨(R u20 (R u4 Z989 4) 20),(R (R Z5502 u91 91) u127 127),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R Z2052 u38 38),Z6352,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u87 Z2864 87),Z7714,(R u87 Z2864 87),(R u87 Z2864 87)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4922 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u76 Z1439 76),(R Z5672 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u47 Z2308 47),Z6632,(R u47 Z2308 47),(R u47 Z2308 47)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5222,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u65 Z1694 65),(R (R Z5806 u107 107) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z7138,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3451⟩,⟨⟨Z800,(R Z5429 u91 91),Z800,Z800⟩,⟨Z1852,Z6084,Z1852,Z1852⟩,⟨(R u20 Z2682 20),Z7520,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3661⟩,⟨⟨Z1076,(R Z5542 u107 107),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6408,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2952 121),(R Z7750 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4119 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1121,(R Z5576 u127 127),Z1121,Z1121⟩,⟨Z2183,Z6464,Z2183,Z2183⟩,⟨(R u57 Z3022 57),Z7801,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4973,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1542 126),(R Z5701 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6891 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3319⟩,⟨⟨Z654,(R Z5268 u107 107),Z654,Z654⟩,⟨Z1746,(R (R Z5832 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2596,Z7263,Z2596,Z2596⟩,Z3519⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5468 u91 91),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u102 Z1952 102),Z6192,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2740,Z7586,Z2740,Z2740⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4411 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5616 u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2244,Z6512,Z2244,Z2244⟩,Z3104⟩,⟨⟨(R u76 Z467 76),(R (R Z5028 u107 107) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5772,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u47 Z2423 47),Z6952,(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3353⟩,⟨⟨Z689,Z5288,Z689,Z689⟩,⟨(R Z1790 u3 3),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2638,(R Z7401 u28 28),Z2638,Z2638⟩,Z3579⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R (R Z5485 u56 56) u91 91) u120 120),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u102 Z1976 102),Z6286,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u126 Z2803 126),(R Z7647 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4627,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5647 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2282,(R Z6563 u28 28),Z2282,Z2282⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u76 Z575 76),(R Z5208 u91 91),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1654,(R Z5790 u107 107),Z1654,Z1654⟩,⟨(R Z2503 u111 111),Z7088,(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3417⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z5309 u127 127),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1832,Z6032,Z1832,Z1832⟩,⟨Z2663,(R Z7491 u28 28),Z2663,Z2663⟩,Z3620⟩,⟨⟨(R Z1044 u23 23),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u102 Z2067 102),Z6359,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z2940 57),Z7728,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4931,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1461,(R Z5678 u107 107),Z1461,Z1461⟩,⟨Z2339,Z6652,Z2339,Z2339⟩,(R u126 Z3204 126)⟩,⟨⟨Z609,Z5229,Z609,Z609⟩,⟨(R u65 Z1701 65),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z7208,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3456⟩,⟨⟨(R u1 Z814 1),(R Z5436 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1861,Z6102,Z1861,Z1861⟩,⟨Z2700,(R Z7527 u28 28),Z2700,Z2700⟩,Z3670⟩,⟨⟨Z1083,(R (R Z5548 u56 56) u120 120),Z1083,Z1083⟩,⟨(R Z2131 u107 107),Z6418,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2956 121),(R Z7761 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4223,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1126,(R (R Z5584 u56 56) u120 120),Z1126,Z1126⟩,⟨Z2188,Z6480,Z2188,Z2188⟩,⟨(R u57 Z3032 57),Z7810,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4982 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1556,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1556,Z1556⟩,⟨(R u126 Z2390 126),Z6895,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3324⟩,⟨⟨Z661,Z5272,Z661,Z661⟩,⟨Z1754,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1754,Z1754⟩,⟨Z2610,(R Z7322 u28 28),Z2610,Z2610⟩,Z3531⟩,⟨⟨(R u26 Z882 26),(R (R Z5472 u91 91) u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u102 Z1960 102),Z6226,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2757,(R Z7591 u28 28),Z2757,Z2757⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4459 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1199 20),Z5632,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2250,Z6520,Z2250,Z2250⟩,Z3115⟩,⟨⟨(R u76 Z479 76),Z5036,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1635,(R (R Z5776 u56 56) u120 120),Z1635,Z1635⟩,⟨(R u47 Z2459 47),(R Z6982 u28 28),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3373⟩,⟨⟨Z701,Z5292,Z701,Z701⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5857 u56 56) u120 120),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2645,(R Z7413 u28 28),Z2645,Z2645⟩,Z3594⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R Z5490 u91 91),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u7 Z1987 7),Z6306,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),(R Z7691 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3801⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4663 u56 56) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5652 u127 127),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2286 76),Z6580,(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z582 76),(R (R Z5213 u91 91) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1658,(R Z5796 u107 107),Z1658,Z1658⟩,⟨Z2507,(R Z7097 u28 28),Z2507,Z2507⟩,Z3427⟩,⟨⟨Z774,(R Z5419 u91 91),Z774,Z774⟩,⟨(R u4 Z1837 4),Z6052,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,(R Z7502 u28 28),Z2668,Z2668⟩,Z3641⟩,⟨⟨(R u87 Z1053 87),Z5514,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u57 Z2089 57),Z6374,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2944 57),(R Z7737 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4953 u91 91),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1471 u30 30),(R (R Z5684 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2346,Z6688,Z2346,Z2346⟩,(R u126 Z3208 126)⟩,⟨⟨Z625,Z5237,Z625,Z625⟩,⟨Z1712,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z1712,Z1712⟩,⟨Z2567,(R Z7238 u28 28),Z2567,Z2567⟩,Z3471⟩,⟨⟨Z833,(R Z5441 u91 91),Z833,Z833⟩,⟨(R Z1870 u68 68),Z6126,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7537,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3696⟩,⟨⟨Z1095,(R Z5553 u107 107),Z1095,Z1095⟩,⟨Z2143,Z6426,Z2143,Z2143⟩,⟨(R u121 Z2960 121),(R Z7768 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4343 u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5589 u107 107),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2198,(R Z6496 u28 28),Z2198,Z2198⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7828,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4990 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1565,(R Z5759 u107 107),Z1565,Z1565⟩,⟨(R u47 Z2402 47),Z6900,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3328⟩,⟨⟨(R Z676 u30 30),(R Z5276 u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1758,(R (R Z5840 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2619,(R Z7354 u28 28),Z2619,Z2619⟩,Z3564⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5477 u91 91) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1965 102),Z6248,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2767,(R Z7596 u28 28),Z2767,Z2767⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4567,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5636,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2259,Z6532,Z2259,Z2259⟩,Z3119⟩,⟨⟨Z493,(R (R Z5044 u56 56) u120 120),Z493,Z493⟩,⟨Z1641,(R Z5782 u127 127),Z1641,Z1641⟩,⟨Z2491,(R Z6999 u28 28),Z2491,Z2491⟩,Z3384⟩,⟨⟨(R u7 Z707 7),(R Z5297 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,(R (R Z5863 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2649,(R Z7448 u28 28),Z2649,Z2649⟩,Z3610⟩,⟨⟨(R u20 (R u4 Z980 4) 20),(R Z5495 u91 91),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6334,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z2842,(R Z7696 u28 28),Z2842,Z2842⟩,Z3809⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z4707 u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1363 u28 28),Z5668,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6602,Z2295,Z2295⟩,(R u126 Z3195 126)⟩,⟨⟨(R u76 Z591 76),(R Z5217 u91 91),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1668 1),(R (R Z5801 u107 107) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z7124,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3443⟩,⟨⟨(R Z783 u12 12),(R Z5424 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1846,(R Z6062 u28 28),Z1846,Z1846⟩,⟨(R u20 Z2675 20),Z7514,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3647⟩,⟨⟨(R u87 Z1060 87),Z5519,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u57 Z2097 57),Z6398,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7743 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4958 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1495,(R (R Z5690 u56 56) u120 120),Z1495,Z1495⟩,⟨(R u62 Z2354 62),Z6712,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u47 Z3231 47)⟩,⟨⟨Z644,Z5242,Z644,Z644⟩,⟨Z1732,(R (R Z5820 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2579,(R Z7248 u28 28),Z2579,Z2579⟩,Z3498⟩,⟨⟨(R u65 Z847 65),(R Z5446 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u38 38),Z6148,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2719,Z7555,Z2719,Z2719⟩,Z3713⟩,⟨⟨(R Z1102 u30 30),Z5559,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2151,Z6434,Z2151,Z2151⟩,⟨(R u121 Z2964 121),Z7778,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4087 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1115,(R (R Z5569 u56 56) u120 120),Z1115,Z1115⟩,⟨(R Z2161 u58 58),Z6450,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3019 57),Z7796,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4966,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1535 126),Z5696,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2370 u38 38),Z6888,(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5254,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1741,Z5828,Z1741,Z1741⟩,⟨(R Z2586 u58 58),(R Z7256 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3512⟩,⟨⟨Z859,(R (R Z5464 u91 91) u107 107),Z859,Z859⟩,⟨(R u102 Z1905 102),Z6184,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2731,Z7581,Z2731,Z2731⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4387 u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5610,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2213,Z6506,Z2213,Z2213⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u26 Z459 26),(R Z5023 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),Z5768,(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨(R u47 Z2415 47),Z6938,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3341⟩,⟨⟨Z683,(R (R Z5284 u107 107) u127 127),Z683,Z683⟩,⟨Z1779,(R Z5846 u127 127),Z1779,Z1779⟩,⟨Z2634,Z7372,Z2634,Z2634⟩,Z3572⟩,⟨⟨Z917,(R Z5482 u91 91),Z917,Z917⟩,⟨(R u102 Z1973 102),Z6268,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u62 Z2781 62),Z7629,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4607 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1251 57),Z5643,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2279,(R Z6555 u28 28),Z2279,Z2279⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R Z519 u3 3),(R Z5053 u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1650,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1650,Z1650⟩,⟨Z2500,Z7074,Z2500,Z2500⟩,Z3412⟩,⟨⟨(R u7 Z719 7),(R (R Z5304 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u4 Z1827 4),(R Z5871 u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,Z7484,Z2660,Z2660⟩,Z3617⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R (R Z5503 u56 56) u91 91) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6354,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z7716,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4923,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5673 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u47 Z2310 47),Z6634,(R u47 Z2310 47),(R u47 Z2310 47)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5225,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u65 Z1695 65),(R Z5807 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z7145,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3452⟩,⟨⟨(R u76 Z803 76),(R (R Z5430 u91 91) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1855,Z6086,Z1855,Z1855⟩,⟨(R u20 Z2686 20),(R Z7522 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3663⟩,⟨⟨Z1077,Z5543,Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R Z6410 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2953 121),(R Z7752 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4195 u91 91),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1123,(R Z5580 u127 127),Z1123,Z1123⟩,⟨Z2185,Z6468,Z2185,Z2185⟩,⟨(R u57 Z3029 57),Z7803,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4976 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1546 126),(R (R Z5702 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2384 126),Z6892,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3321⟩,⟨⟨Z656,Z5269,Z656,Z656⟩,⟨(R u102 Z1749 102),Z5833,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2602,Z7268,Z2602,Z2602⟩,Z3521⟩,⟨⟨(R u20 Z877 20),(R Z5469 u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u102 Z1953 102),Z6206,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2741,(R Z7588 u28 28),Z2741,Z2741⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4431,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1177 87),(R Z5618 u107 107),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2245,Z6514,Z2245,Z2245⟩,Z3105⟩,⟨⟨(R u76 Z470 76),Z5029,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5773 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u47 Z2425 47),Z6957,(R u47 Z2425 47),(R u47 Z2425 47)⟩,Z3355⟩,⟨⟨Z692,(R (R Z5289 u56 56) u120 120),Z692,Z692⟩,⟨(R Z1791 u3 3),(R Z5852 u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2642,Z7404,Z2642,Z2642⟩,Z3589⟩,⟨⟨(R u87 Z956 87),(R Z5486 u91 91),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u7 Z1981 7),Z6292,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7688 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3787⟩⟩,⟨⟨⟨Z247,Z4635,Z247,Z247⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5649 u127 127),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2283 76),(R Z6566 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u76 Z576 76),(R Z5209 u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1655,(R Z5792 u107 107),Z1655,Z1655⟩,⟨(R Z2504 u111 111),Z7091,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3422⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z5310 u56 56) u120 120),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u4 Z1833 4),Z6040,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2664,Z7494,Z2664,Z2664⟩,Z3632⟩,⟨⟨(R Z1046 u23 23),(R (R Z5508 u91 91) u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6362 u28 28),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2941 57),(R Z7733 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4933,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1464,(R (R Z5679 u107 107) u127 127),Z1464,Z1464⟩,⟨(R Z2342 u111 111),Z6672,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u126 Z3205 126)⟩,⟨⟨Z620,Z5231,Z620,Z620⟩,⟨(R u65 Z1703 65),(R Z5812 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z7211,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3458⟩,⟨⟨(R u1 Z817 1),(R Z5437 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1866 u68 68),Z6118,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2706,(R Z7529 u28 28),Z2706,Z2706⟩,Z3689⟩,⟨⟨Z1088,(R Z5550 u127 127),Z1088,Z1088⟩,⟨Z2136,Z6420,Z2136,Z2136⟩,⟨(R u121 Z2957 121),(R Z7762 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4243 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1127,Z1127⟩,⟨Z2191,Z6488,Z2191,Z2191⟩,⟨(R u57 Z3033 57),Z7813,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4984,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,(R Z5754 u107 107),Z1557,Z1557⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6896,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3325⟩,⟨⟨Z663,Z5273,Z663,Z663⟩,⟨(R u102 Z1755 102),(R Z5837 u127 127),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2611,Z7337,Z2611,Z2611⟩,Z3533⟩,⟨⟨Z897,(R (R Z5473 u91 91) u107 107),Z897,Z897⟩,⟨(R u102 Z1961 102),Z6232,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2758,(R Z7592 u28 28),Z2758,Z2758⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4467 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1210 87),Z5633,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2253,Z6526,Z2253,Z2253⟩,Z3116⟩,⟨⟨(R u76 Z481 76),(R (R Z5039 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1638,Z5777,Z1638,Z1638⟩,⟨(R u47 Z2461 47),(R Z6993 u28 28),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3375⟩,⟨⟨Z702,Z5293,Z702,Z702⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5859 u127 127),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨Z2646,Z7421,Z2646,Z2646⟩,Z3595⟩,⟨⟨(R u20 Z974 20),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1990 7),Z6308,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7692 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3803⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4671 u127 127),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1355,(R Z5663 u107 107),Z1355,Z1355⟩,⟨(R u76 Z2287 76),Z6584,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u76 Z584 76),(R Z5214 u91 91),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1659,(R Z5798 u107 107),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z7105,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3428⟩,⟨⟨(R Z779 u12 12),(R Z5421 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u4 Z1838 4),Z6056,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2669,Z7505,Z2669,Z2669⟩,Z3642⟩,⟨⟨Z1054,Z5515,Z1054,Z1054⟩,⟨(R u57 Z2091 57),Z6386,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2945 57),(R Z7739 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4954 u91 91),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1472 u30 30),(R Z5686 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2347 u111 111),Z6694,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u126 Z3209 126)⟩,⟨⟨Z631,(R Z5238 u107 107),Z631,Z631⟩,⟨Z1714,(R (R Z5816 u107 107) u127 127),Z1714,Z1714⟩,⟨Z2570,Z7241,Z2570,Z2570⟩,Z3472⟩,⟨⟨(R u65 Z840 65),(R (R Z5442 u91 91) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z6128,Z1871,Z1871⟩,⟨(R Z2716 u84 84),Z7546,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3703⟩,⟨⟨(R Z1097 u30 30),(R Z5555 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2145,Z6428,Z2145,Z2145⟩,⟨(R u121 Z2961 121),Z7769,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4347 u91 91),Z35,Z35⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5591,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u47 Z2202 47),Z6498,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3071,Z7832,Z3071,Z3071⟩⟩,⟨⟨Z436,Z4995,Z436,Z436⟩,⟨Z1566,(R (R Z5760 u107 107) u127 127),Z1566,Z1566⟩,⟨(R u47 Z2404 47),Z6920,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3331⟩,⟨⟨(R Z677 u30 30),(R Z5278 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1762,Z5841,Z1762,Z1762⟩,⟨Z2620,(R Z7355 u28 28),Z2620,Z2620⟩,Z3566⟩,⟨⟨(R Z913 u84 84),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1966 102),Z6252,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2769,Z7603,Z2769,Z2769⟩,Z3775⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4579 u56 56) u120 120),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5637 u127 127),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2264 u12 12),(R Z6534 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3120⟩,⟨⟨Z512,(R Z5046 u127 127),Z512,Z512⟩,⟨Z1642,(R (R Z5783 u56 56) u120 120),Z1642,Z1642⟩,⟨Z2495,Z7032,Z2495,Z2495⟩,Z3385⟩,⟨⟨(R u7 Z710 7),Z5298,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,(R (R Z5866 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2651,(R Z7451 u28 28),Z2651,Z2651⟩,Z3613⟩,⟨⟨(R u20 (R u4 Z982 4) 20),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R u7 Z1996 7),Z6342,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2848 u23 23) u56 56),Z7703,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z3811⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z4711 u56 56) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1364 u28 28),(R (R Z5669 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u47 Z2296 47),Z6610,(R u47 Z2296 47),(R u47 Z2296 47)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z5218 u91 91),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u1 Z1672 1),(R Z5803 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z7126,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3445⟩,⟨⟨(R Z784 u12 12),(R Z5425 u91 91),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1847,Z6068,Z1847,Z1847⟩,⟨(R u20 Z2676 20),Z7515,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3649⟩,⟨⟨(R u87 Z1064 87),Z5524,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u57 Z2099 57),Z6400,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2949 121),(R Z7744 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3862⟩⟩,⟨⟨⟨Z387,(R Z4959 u91 91),Z387,Z387⟩,⟨Z1496,Z5691,Z1496,Z1496⟩,⟨(R u62 Z2358 62),Z6884,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5243,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1734 u38 38),Z5821,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2581 u58 58),(R Z7250 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3501⟩,⟨⟨(R u65 Z849 65),(R Z5447 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1895 u38 38),Z6162,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2720,Z7562,Z2720,Z2720⟩,Z3715⟩,⟨⟨Z1103,Z5561,Z1103,Z1103⟩,⟨Z2154,Z6442,Z2154,Z2154⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7780,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30339 ok30339)
