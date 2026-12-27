import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s21359 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138001058627616) (lf 155653) (lf 155653)) (node (lf 12953460909) (lf 101166881767472) (lf 12953460909) (lf 12953460909)) (lf 1843361) (lf 3375481)) (node (node (lf 13825720464) (lf 1130511270421233712) (lf 13825720464) (lf 13825720464)) (lf 13624713411) (lf 17114718439) (lf 125355869110316)) (node (node (lf 10268876937) (lf 828753600028393480) (lf 10268876937) (lf 10268876937)) (lf 51132458688525) (lf 2089087) (lf 8486403088396713525292)) (node (node (lf 12013887651) (lf 828752501456273430) (lf 12013887651) (lf 12013887651)) (lf 16577716423) (lf 3195173) (lf 1103489670241091596))) (node (node (node (lf 1409359877) (lf 134702523777060) (lf 1409359877) (lf 1409359877)) (node (lf 136352328261784) (lf 1071965570348154950) (lf 136352328261784) (lf 136352328261784)) (lf 1099008066820260004) (lf 3383707)) (node (node (lf 1319057) (lf 134705074077790) (lf 1319057) (lf 1319057)) (lf 117111747289283) (lf 2007219) (lf 123159530176596)) (node (node (lf 1302559) (lf 6051198665889813790732) (lf 1302559) (lf 1302559)) (lf 7449862223) (lf 2105593) (lf 9371981937213971415130)) (node (node (lf 15436406946) (lf 7453367393773962166294) (lf 15436406946) (lf 15436406946)) (lf 52233044189211) (lf 3522869) (lf 1130507970007253012))) (node (node (node (lf 13221798021) (lf 1103478676869480486) (lf 13221798021) (lf 13221798021)) (lf 12886466718) (lf 1108016365720846534) (lf 109961363914776)) (node (node (lf 1220629) (lf 1103492972534120516) (lf 1220629) (lf 1220629)) (lf 1468216364308684866) (lf 991351) (lf 109962706092076)) (node (node (lf 12819095707) (lf 6493929530858903093260) (lf 12819095707) (lf 12819095707)) (lf 1843405) (lf 3211529) (lf 1103478674856214536)) (node (node (lf 59926672416805) (lf 101165808025632) (lf 59926672416805) (lf 59926672416805)) (lf 6510321741) (lf 3195205) (lf 1130511268676403222))) (node (node (node (lf 1207006482650996740) (lf 134702523826218) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 106115557171377) (lf 1630363545496207402) (lf 1572928)) (node (node (lf 86871620378770) (lf 138002266128458) (lf 86871620378770) (lf 86871620378770)) (lf 13490512009) (lf 2056411) (lf 116561923440716)) (node (node (lf 1008894837821472912) (lf 828750302298767380) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 51132995625029) (lf 3195157) (lf 1103463281961631756)) (node (node (lf 3288719399) (lf 909828290939273254) (lf 3288719399) (lf 3288719399)) (lf 15101321375) (lf 3342687) (lf 138001058578458)))) (node (node (node (node (lf 548883) (lf 1130514567882424352) (lf 548883) (lf 548883)) (node (lf 2523172) (lf 999903583229689918) (lf 2523172) (lf 2523172)) (lf 843875) (lf 3506553)) (node (node (lf 3288473613) (lf 1103503966308384816) (lf 3288473613) (lf 3288473613)) (lf 14161633475) (lf 16040960177) (lf 123158187999296)) (node (node (lf 12416458905) (lf 6494019600652427411464) (lf 12416458905) (lf 12416458905)) (lf 13758980237) (lf 1720444884563509310) (lf 9371927879724791709760)) (node (node (lf 6778363941) (lf 828753600967917590) (lf 6778363941) (lf 6778363941)) (lf 1745097) (lf 3309863) (lf 1130514566540247052))) (node (node (node (lf 2483134469) (lf 1103489671851704356) (lf 2483134469) (lf 2483134469)) (lf 21072691226) (lf 61029942616135) (lf 1245208)) (node (node (lf 1812111379) (lf 1103489673596534846) (lf 1812111379) (lf 1812111379)) (lf 125908377215173) (lf 2056419) (lf 139652204838996)) (node (node (lf 6375612447) (lf 828743704692031500) (lf 6375612447) (lf 6375612447)) (lf 1958095) (lf 17248821441) (lf 1130484879457419272)) (node (node (lf 25841543503907) (lf 8191264178321450680342) (lf 25841543503907) (lf 25841543503907)) (lf 50033349713947) (lf 3359035) (lf 1130534358286712852))) (node (node (node (lf 1188963496839159812) (lf 1130507971215212582) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 17047216286) (lf 1108016365720617126) (lf 7822320290746845429784)) (node (node (lf 10182981044251920580612) (lf 1103512763743715396) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1468229558850871362) (lf 2040055) (lf 136350985551916)) (node (node (lf 14966841503) (lf 8781325796003048243212) (lf 14966841503) (lf 14966841503)) (lf 1843345) (lf 3326217) (lf 1103486371437723656)) (node (node (lf 97318390292621) (lf 909815092638990368) (lf 97318390292621) (lf 97318390292621)) (lf 14832853197) (lf 3260743) (lf 1130525562327777302))) (node (node (node (lf 112159850864772) (lf 1130511270018580522) (lf 112159850864772) (lf 112159850864772)) (lf 141300197630113) (lf 7315693613) (lf 1785946)) (node (node (lf 18143619768329) (lf 138003608305758) (lf 18143619768329) (lf 18143619768329)) (lf 1646729) (lf 2056429) (lf 123159530176596)) (node (node (lf 1008911880453030032) (lf 855785094202769428) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 1531274456545656852) (lf 3227927) (lf 1130488178260787212)) (node (node (lf 4228243499) (lf 7453376409769309945894) (lf 4228243499) (lf 4228243499)) (lf 17114587295) (lf 3391845) (lf 1130512368456482842)))) (node (node (node (node (lf 1335429) (lf 137999447556128) (lf 1335429) (lf 1335429)) (node (lf 7986274327) (lf 882809987549134910) (lf 7986274327) (lf 7986274327)) (lf 1876069) (lf 3375485)) (node (node (lf 9731940489) (lf 1130534360165761072) (lf 9731940489) (lf 9731940489)) (lf 46734143692867) (lf 1941681) (lf 136352864600136)) (node (node (lf 6107160603) (lf 855758702970912776) (lf 6107160603) (lf 6107160603)) (lf 14832738445) (lf 9445881521099734106334) (lf 9371864833728054919240)) (node (node (lf 94569074278532) (lf 7453250300183650320406) (lf 94569074278532) (lf 94569074278532)) (lf 2040033) (lf 3244337) (lf 137998105378828))) (node (node (node (lf 10000343173) (lf 1103492970386636836) (lf 10000343173) (lf 10000343173)) (lf 4362592303) (lf 65428391780423) (lf 116558433779736)) (node (node (lf 10403094675) (lf 1130514569895690302) (lf 10403094675) (lf 10403094675)) (lf 125908377182341) (lf 1859763) (lf 125359358771296)) (node (node (lf 4228112407) (lf 7453151215494289850380) (lf 4228112407) (lf 4228112407)) (lf 14966972615) (lf 3252619) (lf 1103469878763061256)) (node (node (lf 1409195) (lf 7305703371390492999706) (lf 1409195) (lf 1409195)) (lf 9224371956933029675210) (lf 3522875) (lf 1130493676490096662))) (node (node (node (lf 1188989885655154697) (lf 1130514568285077542) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 175926223028272) (lf 66527500755017) (lf 9371846792941266337816)) (node (node (lf 954846693886673028) (lf 1130525565549002822) (lf 954846693886673028) (lf 954846693886673028)) (lf 1646665) (lf 2039929) (lf 126456722931776)) (node (node (lf 53330676293657) (lf 7453376395475658784780) (lf 53330676293657) (lf 53330676293657)) (lf 1745107) (lf 3260685) (lf 1103490769484300296)) (node (node (lf 130304007577741) (lf 7453376408669798318116) (lf 130304007577741) (lf 130304007577741)) (lf 53332690034767) (lf 3195211) (lf 1130534358420930582))) (node (node (node (lf 385041) (lf 1130514568553513002) (lf 385041) (lf 385041)) (lf 9445602263833815416992) (lf 1941677) (lf 2031736)) (node (node (lf 101715631349911) (lf 5460866824533992112136) (lf 101715631349911) (lf 101715631349911)) (lf 12175256455500821782594) (lf 2105565) (lf 136354072559706)) (node (node (lf 2886000675) (lf 6125039690877872898070) (lf 2886000675) (lf 2886000675)) (lf 1728711) (lf 3162395) (lf 1130493675819008012)) (node (node (lf 7449600047) (lf 999890383721447462) (lf 7449600047) (lf 7449600047)) (lf 193520556818524) (lf 3244399) (lf 1130534358689366042)))) (node (node (node (node (lf 1597603) (lf 1103475378200330276) (lf 1597603) (lf 1597603)) (node (lf 12886417560) (lf 909835983359918150) (lf 12886417560) (lf 12886417560)) (lf 59930162274341) (lf 3473789)) (node (node (lf 10805715081) (lf 134703463465030) (lf 10805715081) (lf 10805715081)) (lf 55531042086981) (lf 203417570787410) (lf 126457528238156)) (node (node (lf 10604470418) (lf 1071931485487693832) (lf 10604470418) (lf 10604470418)) (lf 6375989323) (lf 17249067257) (lf 8412724216084984234060)) (node (node (lf 1026915284114751620) (lf 7453277321781414592534) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 2039961) (lf 3391797) (lf 1130488178797658132))) (node (node (node (lf 11074117765) (lf 134701181108260) (lf 11074117765) (lf 11074117765)) (lf 516143) (lf 131407143526567) (lf 126454038577176)) (node (node (lf 12013723795) (lf 138001460822078) (lf 12013723795) (lf 12013723795)) (lf 8412670170696942895236) (lf 2007269) (lf 136354877866086)) (node (node (lf 10805829783) (lf 5903633720499123699724) (lf 10805829783) (lf 10805829783)) (lf 1695945) (lf 3350935) (lf 1103473177297993736)) (node (node (lf 26941055131685) (lf 855785095008075808) (lf 26941055131685) (lf 26941055131685)) (lf 1810525) (lf 3506497) (lf 134702523662358))) (node (node (node (lf 109961364447364) (lf 1103512761730449446) (lf 109961364447364) (lf 109961364447364)) (lf 106115691389105) (lf 7315677227) (lf 9371900836136794882072)) (node (node (lf 1252017190694215698) (lf 1130534361642156102) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 57729259970569) (lf 25233924200) (lf 125357748158536)) (node (node (lf 10625756967207516225552) (lf 6493929535256949604372) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1728707) (lf 3244303) (lf 1130525561388253192)) (node (node (lf 8707709976289488486540) (lf 828759099599880230) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 105785658228184424664121374) (lf 3539285) (lf 1130494776270176282))) (node (node (node (lf 1216014783430770704) (lf 134702523875376) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 5033746499) (lf 1957999) (lf 112161729380396)) (node (node (lf 12416393367) (lf 828750301493461000) (lf 12416393367) (lf 12416393367)) (lf 119860459299010) (lf 2007229) (lf 126459138850916)) (node (node (lf 15235063971) (lf 7231844335302459260950) (lf 15235063971) (lf 15235063971)) (lf 2023623) (lf 3211553) (lf 1103478675124649996)) (node (node (lf 11215908654132681342992) (lf 7453340383171314171946) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1843423) (lf 3482023) (lf 1130496975696117792))))) (node (node (node (node (node (lf 286725) (lf 1130507970812559392) (lf 286725) (lf 286725)) (node (lf 11879686289) (lf 1071957878195994672) (lf 11879686289) (lf 11879686289)) (lf 17248821409) (lf 3408249)) (node (node (lf 1187857) (lf 1103490772168654896) (lf 1187857) (lf 1187857)) (lf 14161584323) (lf 16040911055) (lf 112163071557696)) (node (node (lf 12416393365) (lf 7305658325498614562824) (lf 12416393365) (lf 12416393365)) (lf 59928551710733) (lf 69826975227967) (lf 8412634126500250615852)) (node (node (lf 15235113123) (lf 7305649325995941199894) (lf 15235113123) (lf 15235113123)) (lf 14966907031) (lf 3162407) (lf 1103490769752735756))) (node (node (node (lf 2483101701) (lf 138001058660388) (lf 2483101701) (lf 2483101701)) (node (lf 136352328261784) (lf 1071967769371410506) (lf 136352328261784) (lf 136352328261784)) (lf 9003074083391570215076) (lf 3408255)) (node (node (lf 1450129) (lf 138003608961118) (lf 1450129) (lf 1450129)) (lf 125907840311491) (lf 2056439) (lf 125358553464916)) (node (node (lf 2214846491) (lf 6124985642184786214924) (lf 2214846491) (lf 2214846491)) (lf 1695947) (lf 17249018049) (lf 1103458883646619656)) (node (node (lf 1884327) (lf 7453376400973216923670) (lf 1884327) (lf 1884327)) (lf 51133398212635) (lf 3359031) (lf 1103489670777962516))) (node (node (node (lf 1122313) (lf 1130500274633703462) (lf 1122313) (lf 1122313)) (lf 17047224511) (lf 1108016365720846502) (lf 125354526933016)) (node (node (lf 5704425491) (lf 1103503967650562116) (lf 5704425491) (lf 5704425491)) (lf 12027736546106405347394) (lf 1040503) (lf 119858310889516)) (node (node (lf 14966579355) (lf 828744804203675660) (lf 14966579355) (lf 14966579355)) (lf 1679505) (lf 3227913) (lf 1130500272620437512)) (node (node (lf 11068532859376786292772) (lf 7305793446681575456800) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 6241820749) (lf 3162439) (lf 1130512368188047382))) (node (node (node (lf 9887797121270329483268) (lf 138001058709546) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106115557105825) (lf 893029) (lf 1638472)) (node (node (lf 1253401) (lf 1103512764146368586) (lf 1253401) (lf 1253401)) (lf 1646789) (lf 893021) (lf 125358016593996)) (node (node (lf 1008911880453079192) (lf 7453205263087864905748) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 51132995624981) (lf 3227925) (lf 1130484879725854732)) (node (node (lf 4228259887) (lf 999900283486847014) (lf 4228259887) (lf 4228259887)) (lf 17114587355) (lf 3440993) (lf 1130507970409906202)))) (node (node (node (node (lf 548899) (lf 1103503965234642976) (lf 548899) (lf 548899)) (node (lf 2523156) (lf 1071965575314260038) (lf 2523156) (lf 2523156)) (lf 15504023779) (lf 3539321)) (node (node (lf 2214731785) (lf 1130525564072607792) (lf 2214731785) (lf 2214731785)) (lf 15235375299) (lf 2105583) (lf 125357211287616)) (node (node (lf 12416393353) (lf 855785093397463048) (lf 12416393353) (lf 12416393353)) (lf 112713566560397) (lf 1720444884026638398) (lf 9371954901322555981888)) (node (node (lf 10773348923200854310916) (lf 6494019608349008805910) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 2040021) (lf 3457325) (lf 1103503963892465676))) (node (node (node (lf 2483200005) (lf 1130511269615927332) (lf 2483200005) (lf 2483200005)) (lf 12953559213) (lf 61029942616103) (lf 105563317338136)) (node (node (lf 1812127763) (lf 1130511271360757822) (lf 1812127763) (lf 1812127763)) (lf 125907571875973) (lf 2056403) (lf 126458467762266)) (node (node (lf 2080595991) (lf 7010429357724455305228) (lf 2080595991) (lf 2080595991)) (lf 13893198023) (lf 3187075) (lf 1103464381204840456)) (node (node (lf 3154485291) (lf 909809595080851478) (lf 3154485291) (lf 3154485291)) (lf 122610245066955) (lf 3391803) (lf 1130488178931875862))) (node (node (node (lf 9740205143287027277828) (lf 1130511269750145062) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1581121) (lf 9076870067985174806694) (lf 8043681219631762702360)) (node (node (lf 83572884127876) (lf 1103492972668338246) (lf 83572884127876) (lf 83572884127876)) (lf 15503794375) (lf 17114783975) (lf 139649520484396)) (node (node (lf 8191210140627843104918) (lf 828753600296828940) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1008919579920498832) (lf 3178765) (lf 1130507969201946632)) (node (node (lf 95119232770189) (lf 828753601907441700) (lf 95119232770189) (lf 95119232770189)) (lf 14832804045) (lf 3293511) (lf 134700241584150))) (node (node (node (lf 918828891648401540) (lf 1103490771766001706) (lf 918828891648401540) (lf 918828891648401540)) (lf 9445602264933595545776) (lf 7315497005) (lf 1835104)) (node (node (lf 18143619751945) (lf 1130534363252768862) (lf 18143619751945) (lf 18143619751945)) (lf 1663051) (lf 2056413) (lf 125358553464916)) (node (node (lf 1335331) (lf 7453376399873705295892) (lf 1335331) (lf 1335331)) (lf 14832803989) (lf 3277079) (lf 1103469879031496716)) (node (node (lf 7449468971) (lf 8191246172719034187814) (lf 7449468971) (lf 7449468971)) (lf 9371954918371161129118) (lf 3457381) (lf 1130514567479771162)))) (node (node (node (node (lf 1597573) (lf 1130534359092019232) (lf 1597573) (lf 1597573)) (node (lf 170432221659174) (lf 891817186803892286) (lf 170432221659174) (lf 170432221659174)) (lf 59930162520101) (lf 3391869)) (node (node (lf 10805715085) (lf 134702926594110) (lf 10805715085) (lf 10805715085)) (lf 46734412161093) (lf 140753462198448) (lf 139651399532616)) (node (node (lf 6107127827) (lf 891787499989942280) (lf 6107127827) (lf 6107127827)) (lf 8707854107422429315212) (lf 9445881521099734106302) (lf 8486484168583169130568)) (node (node (lf 125355869642914) (lf 8781415873493153955862) (lf 125355869642914) (lf 125355869642914)) (lf 1843353) (lf 3260721) (lf 1103512759985618956))) (node (node (node (lf 11074084997) (lf 1130514568150859812) (lf 11074084997) (lf 11074084997)) (lf 8523358271) (lf 65428391780391) (lf 119856968712216)) (node (node (lf 12013707411) (lf 1103503967247908926) (lf 12013707411) (lf 12013707411)) (lf 8412670172896167502018) (lf 1728691) (lf 136354475212896)) (node (node (lf 6375596055) (lf 8191020978444014092300) (lf 6375596055) (lf 6375596055)) (lf 16040714439) (lf 3260675) (lf 1130491476527284232)) (node (node (lf 11544125602) (lf 8781442897289941483546) (lf 11544125602) (lf 11544125602)) (lf 9224371956933029675162) (lf 3350935) (lf 1130494776001740822))) (node (node (node (lf 83572548509828) (lf 1130525563401519142) (lf 83572548509828) (lf 83572548509828)) (lf 175926223028256) (lf 66527500738633) (lf 7822338305145354944536)) (node (node (lf 116558232961156) (lf 134703462809670) (lf 116558232961156) (lf 116558232961156)) (lf 57729259987013) (lf 206716307161192) (lf 112163608428616)) (node (node (lf 53330676293649) (lf 8781541968785162420236) (lf 53330676293649) (lf 53330676293649)) (lf 14698586323) (lf 3293453) (lf 1130512367248523272)) (node (node (lf 6936768500368374268044) (lf 8781541981979301953572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 69825498701915) (lf 3391829) (lf 1130491477735243802))) (node (node (node (lf 647185) (lf 1130525563669954602) (lf 647185) (lf 647185)) (lf 1597507) (lf 15906676941) (lf 2080894)) (node (node (lf 10805780631) (lf 828743704423596040) (lf 10805780631) (lf 10805780631)) (lf 981897982156300482) (lf 2105533) (lf 139652607492186)) (node (node (lf 11208532131) (lf 6272613643467817746454) (lf 11208532131) (lf 11208532131)) (lf 1728663) (lf 3195163) (lf 1130494775330652172)) (node (node (lf 1450033) (lf 8781650069469870669862) (lf 1450033) (lf 1450033)) (lf 1585320401457348640) (lf 3285391) (lf 1103472079396962336)))) (node (node (node (node (lf 106663500726404) (lf 1130496975964553252) (lf 106663500726404) (lf 106663500726404)) (node (lf 16644571321) (lf 8781560015069509140550) (lf 16644571321) (lf 16644571321)) (lf 13134568226422340206660) (lf 3506557)) (node (node (lf 11879456905) (lf 138001998348358) (lf 11879456905) (lf 11879456905)) (lf 97926090784102505085681668) (lf 2023669) (lf 136353133035596)) (node (node (lf 14631026843) (lf 5534689831825006821388) (lf 14631026843) (lf 14631026843)) (lf 7449731147) (lf 2105599) (lf 9150611993433217990732)) (node (node (lf 125355869642884) (lf 8781442895090918227990) (lf 125355869642884) (lf 125355869642884)) (lf 15101239449) (lf 3424565) (lf 1130494775867523092))) (node (node (node (lf 13221601413) (lf 1103512761596231716) (lf 13221601413) (lf 13221601413)) (lf 1040447) (lf 135805726941383) (lf 136349643374616)) (node (node (lf 14161207443) (lf 1130534361105285182) (lf 14161207443) (lf 14161207443)) (lf 8412670172895966150788) (lf 2007253) (lf 139653412798566)) (node (node (lf 12819112095) (lf 6051207673089068548108) (lf 12819112095) (lf 12819112095)) (lf 1843407) (lf 3449251) (lf 1130494775062216712)) (node (node (lf 26941055131661) (lf 882806692772347936) (lf 26941055131661) (lf 26941055131661)) (lf 6510321755) (lf 3522881) (lf 138001058545686))) (node (node (node (lf 109961364504713) (lf 1130534359494672422) (lf 109961364504713) (lf 109961364504713)) (lf 106115691389089) (lf 7449894987) (lf 8412697165899917639704)) (node (node (lf 87421443301523) (lf 1103503968053215306) (lf 87421443301523) (lf 87421443301523)) (lf 13490512069) (lf 16712130745) (lf 126457259802696)) (node (node (lf 87046201075363972919787536) (lf 828744804740546580) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1728659) (lf 3260687) (lf 134699302060040)) (node (node (lf 8707709974640019669132) (lf 855785095410728998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 12913288357382577569822) (lf 3244383) (lf 1130496975293464602))) (node (node (node (lf 1302673) (lf 1103486374122078256) (lf 1302673) (lf 1302673)) (lf 5570650179) (lf 8523735143) (lf 116559775957036)) (node (node (lf 101715631349909) (lf 7231844327605877866504) (lf 101715631349909) (lf 101715631349909)) (lf 119860593516738) (lf 1941693) (lf 136354743648356)) (node (node (lf 11476983971) (lf 720658410730946582) (lf 11476983971) (lf 11476983971)) (lf 1630359) (lf 3244321) (lf 1130500272888872972)) (node (node (lf 1369121227842879504) (lf 7453376411968333201450) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15101321377) (lf 3359091) (lf 1103478676466827296))))) (node (node (node (node (node (lf 548869) (lf 1103489671583268896) (lf 548869) (lf 548869)) (node (lf 12953460881) (lf 7453376415266868084784) (lf 12953460881) (lf 12953460881)) (lf 1859683) (lf 3424633)) (node (node (lf 1140957193) (lf 1130512369932877872) (lf 1140957193) (lf 1140957193)) (lf 15235326147) (lf 17114718415) (lf 116561118134336)) (node (node (lf 101715631349897) (lf 747672311913824264) (lf 101715631349897) (lf 101715631349897)) (lf 13758980293) (lf 69826438225983) (lf 9371846814931498893376)) (node (node (lf 1351717) (lf 7453223278585886048278) (lf 1351717) (lf 1351717)) (lf 1108007568218308758) (lf 3227943) (lf 1130512367516958732))) (node (node (node (lf 4630585349) (lf 1103486373316771876) (lf 4630585349) (lf 4630585349)) (node (lf 4228210715) (lf 1071978764487688286) (lf 4228210715) (lf 4228210715)) (lf 1099008066820014244) (lf 3441023)) (node (node (lf 1204243) (lf 16443179112) (lf 1204243) (lf 1204243)) (lf 125908377182403) (lf 2023651) (lf 126458065109076)) (node (node (lf 2214846487) (lf 6272559594774731063308) (lf 2214846487) (lf 2214846487)) (lf 1695943) (lf 2105569) (lf 1130480481410842632)) (node (node (lf 15436406946) (lf 8191246163922941165590) (lf 15436406946) (lf 15436406946)) (lf 52232909905947) (lf 3424567) (lf 134700107366420))) (node (node (node (lf 40133852209157) (lf 134702523793446) (lf 40133852209157) (lf 40133852209157)) (lf 139650863194270) (lf 1071983720075411622) (lf 9371810764144247308312)) (node (node (lf 5704458261) (lf 1130525565414785092) (lf 5704458261) (lf 5704458261)) (lf 1468229558448218178) (lf 17114800375) (lf 123156845821996)) (node (node (lf 12819095703) (lf 7305586270103599759372) (lf 12819095703) (lf 12819095703)) (lf 1843401) (lf 3260681) (lf 134702523547656)) (node (node (lf 97318390292645) (lf 882793494874718240) (lf 97318390292645) (lf 97318390292645)) (lf 15101305051) (lf 3211591) (lf 1130514567211335702))) (node (node (node (lf 112711552835717) (lf 1130507971483648042) (lf 112711552835717) (lf 112711552835717)) (lf 106115288670369) (lf 893005) (lf 1671244)) (node (node (lf 18143619768341) (lf 1130534361910591562) (lf 18143619768341) (lf 18143619768341)) (lf 13490495625) (lf 25502253148) (lf 126457528238156)) (node (node (lf 1008911880453079184) (lf 6272640663966070390804) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1531274456545771588) (lf 3162391) (lf 1103464381473275916)) (node (node (lf 7449485359) (lf 101166210678822) (lf 7449485359) (lf 7449485359)) (lf 140202699612319) (lf 3490145) (lf 1103489671180615706)))) (node (node (node (node (lf 1161964990027153412) (lf 1130525562998865952) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 20669825044) (lf 130854232637544) (lf 20669825044) (lf 20669825044)) (lf 15369789635) (lf 3187075)) (node (node (lf 3288473609) (lf 134701986414640) (lf 3288473609) (lf 3288473609)) (lf 8338874188302428700867) (lf 17248936113) (lf 136352327729216)) (node (node (lf 6789122479188201341064) (lf 7231979435594699227144) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 14832738501) (lf 140204310257855) (lf 9371972915721065496640)) (node (node (lf 125905692565667) (lf 828755799991205910) (lf 125905692565667) (lf 125905692565667)) (lf 1745049) (lf 3178801) (lf 1130525561656688652))) (node (node (node (lf 4630683653) (lf 1103490771363348516) (lf 4630683653) (lf 4630683653)) (lf 1564735) (lf 57731273252903) (lf 109961363914776)) (node (node (lf 5570256915) (lf 1103490773108179006) (lf 5570256915) (lf 5570256915)) (lf 125908377247941) (lf 2056371) (lf 136354072559706)) (node (node (lf 4228112411) (lf 7231790286609372577804) (lf 4228112411) (lf 4228112411)) (lf 14966972619) (lf 3195139) (lf 1130485978969063432)) (node (node (lf 368683) (lf 8781559988681230073878) (lf 368683) (lf 368683)) (lf 122610245066907) (lf 3440955) (lf 1103469879702585366))) (node (node (node (lf 1188989885118226436) (lf 1103490771497566246) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 35738356162593) (lf 66527500755045) (lf 8265042148516679974936)) (node (node (lf 954846693886673028) (lf 1130514570432561222) (lf 954846693886673028) (lf 954846693886673028)) (lf 15503843527) (lf 2089207) (lf 119859653066816)) (node (node (lf 1318945) (lf 855785093665898508) (lf 1318945) (lf 1318945)) (lf 1728595) (lf 3195149) (lf 1103489669972656136)) (node (node (lf 97318390243469) (lf 855785095276511268) (lf 97318390243469) (lf 97318390243469)) (lf 1008927827197329612) (lf 3342663) (lf 137998776467478))) (node (node (node (lf 112161729912964) (lf 1130512369530224682) (lf 112161729912964) (lf 112161729912964)) (lf 9445602264933595545760) (lf 1941733) (lf 1867876)) (node (node (lf 10268893333) (lf 134706147213416) (lf 10268893333) (lf 10268893333)) (lf 6107537483) (lf 2056381) (lf 126458065109076)) (node (node (lf 2617548835) (lf 909808495569223700) (lf 2617548835) (lf 2617548835)) (lf 14295802005) (lf 3293463) (lf 1130491476795719692)) (node (node (lf 4228243495) (lf 909818391173873702) (lf 4228243495) (lf 4228243495)) (lf 1843297) (lf 3342697) (lf 1130525562596212762)))) (node (node (node (node (lf 1335443) (lf 1103473179177041956) (lf 1335443) (lf 1335443)) (node (lf 170432221659158) (lf 8781541999571487998020) (lf 170432221659158) (lf 170432221659158)) (lf 55531981545509) (lf 3416479)) (node (node (lf 11879456909) (lf 138001461477438) (lf 11879456909) (lf 11879456909)) (lf 55530505183301) (lf 974947) (lf 116561923440716)) (node (node (lf 1270064574955216914) (lf 8781541966586139164680) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1695823) (lf 9445881521099733975230) (lf 9371927884122838220872)) (node (node (lf 1026915284114751620) (lf 828759098526138390) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 2040009) (lf 3309873) (lf 1130534357749841932))) (node (node (node (lf 13221568645) (lf 1103503965503078436) (lf 13221568645) (lf 13221568645)) (lf 4362592303) (lf 61029808136231) (lf 123155503644696)) (node (node (lf 14161191059) (lf 1130525565012131902) (lf 14161191059) (lf 14161191059)) (lf 7822338331541218279556) (lf 9224480056518695862450) (lf 139653010145376)) (node (node (lf 6375858207) (lf 666609717644263436) (lf 6375858207) (lf 6375858207)) (lf 16040845519) (lf 3293443) (lf 1103472077786349576)) (node (node (lf 1400994) (lf 828752502127362080) (lf 1400994) (lf 1400994)) (lf 9224362949183415074970) (lf 3408193) (lf 1130496975025029142))) (node (node (node (lf 900803498022609028) (lf 134701315325990) (lf 900803498022609028) (lf 900803498022609028)) (lf 175926222913568) (lf 1621361843598295112) (lf 8412634115505134338072)) (node (node (lf 116558434312324) (lf 138001997692998) (lf 116558434312324) (lf 116558434312324)) (lf 40136939708425) (lf 206716307161192) (lf 116561655005256)) (node (node (lf 10625612834976808763408) (lf 6051207677487115059220) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 14295916739) (lf 3162383) (lf 1130514566271811592)) (node (node (lf 8707709976289488486564) (lf 828755801064947750) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 69825498701903) (lf 3424597) (lf 1103472078994309146))) (node (node (node (lf 647199) (lf 138000118644778) (lf 647199) (lf 647199)) (lf 4765294659) (lf 15906676909) (lf 105564659515436)) (node (node (lf 101715094462601) (lf 7453151213295266594824) (lf 101715094462601) (lf 101715094462601)) (lf 113263389532354) (lf 2007277) (lf 125359358771296)) (node (node (lf 11476967587) (lf 6493974572352735019030) (lf 11476967587) (lf 11476967587)) (lf 1827015) (lf 3244315) (lf 1103475376589717516)) (node (node (lf 35737416622125) (lf 828759099868315690) (lf 35737416622125) (lf 35737416622125)) (lf 193520556818464) (lf 3309935) (lf 1130493677161185312)))) (node (node (node (node (lf 1089541) (lf 1103478676735262756) (lf 1089541) (lf 1089541)) (node (lf 136352328261784) (lf 999907975907491910) (lf 136352328261784) (lf 136352328261784)) (lf 13134568226422340206628) (lf 3539325)) (node (node (lf 1187977) (lf 134703731900490) (lf 1187977) (lf 1187977)) (lf 97926681079912863791333380) (lf 2007267) (lf 139651667968076)) (node (node (lf 14631002258) (lf 5682263784414951669772) (lf 14631002258) (lf 14631002258)) (lf 6375989319) (lf 17249067233) (lf 9371972922318135263308)) (node (node (lf 1324114368627269666) (lf 855785094336987158) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1117015867118911640) (lf 3473717) (lf 134702523645972))) (node (node (node (lf 11074183301) (lf 1130534359360454692) (lf 11074183301) (lf 11074183301)) (lf 8523341871) (lf 135805726941351) (lf 139648178307096)) (node (node (lf 14161240211) (lf 1103490773510832196) (lf 14161240211) (lf 14161240211)) (lf 8412670172896167501956) (lf 8523817079) (lf 139654620758136)) (node (node (lf 14966595743) (lf 6124994649384040972300) (lf 14966595743) (lf 14966595743)) (lf 15101173961) (lf 3547567) (lf 1103475376321282056)) (node (node (lf 24741897609229) (lf 891813892027105312) (lf 24741897609229) (lf 24741897609229)) (lf 6241869909) (lf 3547567) (lf 1130507970141470742))) (node (node (node (lf 1155085) (lf 1103478677137915946) (lf 1155085) (lf 1155085)) (lf 141300197744825) (lf 7449894955) (lf 9150566928849641881624)) (node (node (lf 10268893331) (lf 1130525565817438282) (lf 10268893331) (lf 10268893331)) (lf 1646791) (lf 1153058410315284664) (lf 136352864600136)) (node (node (lf 106113677910169) (lf 7453160227091591118868) (lf 106113677910169) (lf 106113677910169)) (lf 14698569875) (lf 3293455) (lf 137997836943368)) (node (node (lf 8707709976289488437388) (lf 882806693175001126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15101321435) (lf 3277151) (lf 1130500273828397082))) (node (node (node (lf 1695889) (lf 1130507971886301232) (lf 1695889) (lf 1695889)) (lf 6644392003) (lf 7449927759) (lf 119858310889516)) (node (node (lf 10805780629) (lf 7305631303900850290696) (lf 10805780629) (lf 10805780629)) (lf 1679437) (lf 1810621) (lf 139653278580836)) (node (node (lf 12013854883) (lf 6272631657866327261206) (lf 12013854883) (lf 12013854883)) (lf 2023575) (lf 3277089) (lf 134702523580428)) (node (node (lf 1369129474381430800) (lf 8781541985277836836906) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 15101321377) (lf 3391859) (lf 1130500274231050272))))) (node (node (node (node (node (lf 286739) (lf 1130512368859136032) (lf 286739) (lf 286739)) (node (lf 105564995944592) (lf 8781541988576371720240) (lf 105564995944592) (lf 105564995944592)) (lf 827491) (lf 3449251)) (node (node (lf 2214731789) (lf 1130514568956166192) (lf 2214731789) (lf 2214731789)) (lf 13624729795) (lf 139654017630414) (lf 119859653066816)) (node (node (lf 10805780617) (lf 8781397851398063046664) (lf 10805780617) (lf 10805780617)) (lf 14832738507) (lf 1720444884563640382) (lf 8412634137495366893632)) (node (node (lf 3020202019) (lf 8781388851895389683734) (lf 3020202019) (lf 3020202019)) (lf 1843413) (lf 3260711) (lf 1103492968776024076))) (node (node (node (lf 1409392645) (lf 1130507971080994852) (lf 1409392645) (lf 1409392645)) (lf 21072691242) (lf 1892455) (lf 3539327)) (node (node (lf 1543675923) (lf 138004682702958) (lf 1543675923) (lf 1543675923)) (lf 125907840344261) (lf 2023603) (lf 136353669906516)) (node (node (lf 4228128799) (lf 6493920523659648335884) (lf 4228128799) (lf 4228128799)) (lf 1827023) (lf 2105537) (lf 1103463281693196296)) (node (node (lf 1400875) (lf 8781541974282720559126) (lf 1400875) (lf 1400875)) (lf 52232909840411) (lf 3522871) (lf 137998642249748))) (node (node (node (lf 40133852274697) (lf 138001058676774) (lf 40133852274697) (lf 40133852274697)) (lf 139650863194270) (lf 1108012517094375590) (lf 7527172385566955733016)) (node (node (lf 5704425477) (lf 134703328591940) (lf 5704425477) (lf 5704425477)) (lf 1468229558850879559) (lf 16712130791) (lf 126455380754476)) (node (node (lf 14966579351) (lf 7453160222693544607756) (lf 14966579351) (lf 14966579351)) (lf 1646737) (lf 3293449) (lf 138001058430984)) (node (node (lf 103915728511147) (lf 891800694129475616) (lf 103915728511147) (lf 103915728511147)) (lf 14832853205) (lf 3227975) (lf 1103503964563554326))) (node (node (node (lf 94567664820356) (lf 1103489672254357546) (lf 94567664820356) (lf 94567664820356)) (lf 141300197695665) (lf 892973) (lf 1736788)) (node (node (lf 13745439023113) (lf 134705073422430) (lf 13745439023113) (lf 13745439023113)) (lf 13490495625) (lf 2105595) (lf 136353133035596)) (node (node (lf 8265006124671624741008) (lf 828753600833699860) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1531274456545771540) (lf 3211543) (lf 1130485979237498892)) (node (node (lf 3154468903) (lf 1071957877524906022) (lf 3154468903) (lf 3154468903)) (lf 17114587343) (lf 3514795) (lf 1130511268944838682)))) (node (node (node (node (lf 1204357) (lf 134700912672800) (lf 1204357) (lf 1204357)) (node (lf 4228177943) (lf 7305793463174249873470) (lf 4228177943) (lf 4228177943)) (lf 15369789603) (lf 3219847)) (node (node (lf 3288604689) (lf 138000521297968) (lf 3288604689) (lf 3288604689)) (lf 1613893) (lf 1958065) (lf 139650862661696)) (node (node (lf 1269787) (lf 7305766411889671651336) (lf 1269787) (lf 1269787)) (lf 13758931085) (lf 140203773386943) (lf 9372062987713613070400)) (node (node (lf 125905692565637) (lf 7305676347593705472022) (lf 125905692565637) (lf 125905692565637)) (lf 1843401) (lf 3211569) (lf 134699570495500))) (node (node (node (lf 9463472261) (lf 1130512369127571492) (lf 9463472261) (lf 9463472261)) (lf 532543) (lf 61029808365607) (lf 112160387203096)) (node (node (lf 10134659219) (lf 1130512370872401982) (lf 10134659219) (lf 10134659219)) (lf 125907840311429) (lf 1859795) (lf 139652607492186)) (node (node (lf 6375596059) (lf 7305577262904345001996) (lf 6375596059) (lf 6375596059)) (lf 16040714443) (lf 3227907) (lf 1130488177992351752)) (node (node (lf 11544125602) (lf 828753601236353050) (lf 11544125602) (lf 11544125602)) (lf 122610245001371) (lf 3473723) (lf 1130491477466808342))) (node (node (node (lf 1188989885655097348) (lf 1130512369261789222) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 1441187619047604256) (lf 57731273498697) (lf 8412616101106624823320)) (node (node (lf 116558434312338) (lf 1103503967784779846) (lf 116558434312338) (lf 116558434312338)) (lf 1035941177416278210) (lf 2023655) (lf 125357211287616)) (node (node (lf 53330676293663) (lf 891813890684928012) (lf 53330676293663) (lf 53330676293663)) (lf 6107603027) (lf 3244301) (lf 1130511267736879112)) (node (node (lf 103915728511117) (lf 891813892295540772) (lf 103915728511117) (lf 103915728511117)) (lf 1826911) (lf 3162443) (lf 1103512760656707606))) (node (node (node (lf 253969) (lf 1103492970789290026) (lf 253969) (lf 253969)) (lf 9445602264933595480224) (lf 1941709) (lf 1884262)) (node (node (lf 88520954929289) (lf 138004682096744) (lf 88520954929289) (lf 88520954929289)) (lf 6107553867) (lf 2105589) (lf 126458467762266)) (node (node (lf 2885984291) (lf 6493947550754970746902) (lf 2885984291) (lf 2885984291)) (lf 9003002017000365523092) (lf 3326231) (lf 1103472078054785036)) (node (node (lf 7449468967) (lf 8781559997477323096102) (lf 7449468967) (lf 7449468967)) (lf 53332690051105) (lf 3457387) (lf 137999044902938)))) (node (node (node (node (lf 1597587) (lf 1130494776941264932) (lf 1597587) (lf 1597587)) (node (lf 136902151184537) (lf 8191264204709729747014) (lf 136902151184537) (lf 136902151184537)) (lf 57731139018789) (lf 3441021)) (node (node (lf 1187981) (lf 134703329247300) (lf 1187981) (lf 1187981)) (lf 55531042054213) (lf 974931) (lf 123158993305676)) (node (node (lf 120407194820755) (lf 909801898499457032) (lf 120407194820755) (lf 120407194820755)) (lf 5302214727) (lf 9408965512754617893054) (lf 9150539935839179931724)) (node (node (lf 125355399856260) (lf 7305703369191469744150) (lf 125355399856260) (lf 125355399856260)) (lf 1646745) (lf 3375413) (lf 1130485979774369812))) (node (node (node (lf 10000375941) (lf 1130525563267301412) (lf 10000375941) (lf 10000375941)) (lf 8523358271) (lf 131407143526599) (lf 125354526933016)) (node (node (lf 10403111059) (lf 134702925938750) (lf 10403111059) (lf 10403111059)) (lf 8412634141899923931268) (lf 2040053) (lf 139653278580836)) (node (node (lf 10805829787) (lf 8781316788803793485836) (lf 10805829787) (lf 10805829787)) (lf 1695949) (lf 3318163) (lf 1130493675550572552)) (node (node (lf 1417261) (lf 828753601639006240) (lf 1417261) (lf 1417261)) (lf 9224371956382669815962) (lf 3440961) (lf 1130500273559961622))) (node (node (node (lf 109960827576452) (lf 137999850209318) (lf 109960827576452) (lf 109960827576452)) (lf 106115691421881) (lf 7449976907) (lf 9150503878454858579992)) (node (node (lf 1237015) (lf 1103512763877933126) (lf 1237015) (lf 1237015)) (lf 57729259986953) (lf 25233924214) (lf 119860189937736)) (node (node (lf 10625756950164884619280) (lf 6272568606372032331796) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1794259) (lf 3211535) (lf 1103503963624030216)) (node (node (lf 8707655931444491223180) (lf 7453250308979743342630) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12913153249393756454942) (lf 3490133) (lf 1130493676758532122))) (node (node (node (lf 647215) (lf 1130534359763107882) (lf 647215) (lf 647215)) (lf 5033730115) (lf 15906480301) (lf 109962706092076)) (node (node (lf 10268893321) (lf 828744803935240200) (lf 10268893321) (lf 10268893321)) (lf 119860593524939) (lf 2007261) (lf 126458870415456)) (node (node (lf 12013838499) (lf 828750302432985110) (lf 12013838499) (lf 12013838499)) (lf 1826967) (lf 3178785) (lf 1130496974353940492)) (node (node (lf 35737416605713) (lf 891813892698193962) (lf 35737416605713) (lf 35737416605713)) (lf 193520556802080) (lf 3342703) (lf 1130494776672829472)))) (node (node (node (node (lf 872488965) (lf 1130500274499485732) (lf 872488965) (lf 872488965)) (node (lf 16644513944) (lf 8781650087062056714310) (lf 16644513944) (lf 16644513944)) (lf 1099008066820260036) (lf 3359103)) (node (node (lf 11879587985) (lf 138002266783818) (lf 11879587985) (lf 11879587985)) (lf 125907571876035) (lf 2007251) (lf 119860995244116)) (node (node (lf 119857371898002) (lf 5903624713299868942348) (lf 119857371898002) (lf 119857371898002)) (lf 7449731143) (lf 17249067201) (lf 9150611997831264501844)) (node (node (lf 1368226) (lf 891813891356016662) (lf 1368226) (lf 1368226)) (lf 1794139) (lf 3506485) (lf 138001058529300))) (node (node (node (lf 13221666949) (lf 1130496976098770982) (lf 13221666949) (lf 13221666949)) (lf 140200686117023) (lf 131407143297191) (lf 94568200896536)) (node (node (lf 7748434236364146507923) (lf 1130512371275055172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1630279) (lf 8121147495) (lf 105564659515436)) (node (node (lf 10671579287) (lf 6272568601973985820684) (lf 10671579287) (lf 10671579287)) (lf 1679561) (lf 3178761) (lf 1130496974085505032)) (node (node (lf 26941055082509) (lf 909828290536620064) (lf 26941055082509) (lf 26941055082509)) (lf 6510321749) (lf 3178821) (lf 1103489670912180246))) (node (node (node (lf 1206988890464952324) (lf 1130500274902138922) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 106115691323553) (lf 7449698347) (lf 1409068)) (node (node (lf 10671562903) (lf 134703731245130) (lf 10671562903) (lf 10671562903)) (lf 13490512009) (lf 2089211) (lf 139651399532616)) (node (node (lf 864779649745617040) (lf 8781343814799604269076) (lf 864779649745617040) (lf 864779649745617040)) (lf 1744981) (lf 3326223) (lf 1130534357481406472)) (node (node (lf 3288719403) (lf 891813892429758502) (lf 3288719403) (lf 3288719403)) (lf 17114603743) (lf 3318163) (lf 134702523695130))) (node (node (node (lf 1695903) (lf 1103489672657010736) (lf 1695903) (lf 1695903)) (lf 13356277955) (lf 13503584176538181550126) (lf 123156845821996)) (node (node (lf 101715094446217) (lf 720650714149552136) (lf 101715094446217) (lf 101715094446217)) (lf 42336231399437) (lf 9445858999802391134396) (lf 136354877866086)) (node (node (lf 15235080355) (lf 6493992586751244533782) (lf 15235080355) (lf 15235080355)) (lf 14967005383) (lf 3178789) (lf 1130507969470382092)) (node (node (lf 106114751766673) (lf 891813893100847152) (lf 106114751766673) (lf 106114751766673)) (lf 15101304993) (lf 3252619) (lf 134702523744288))))))
set_option maxRecDepth 524288 in
private def p21359 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a9c3fb42e18f521ecc0ff8b2f03ca137c03c85590a6215a42e382e115421fda170cb2f1662038c07480e50e761e6c018805905c20b9c427884b10ae09d421482c896632ae406c4b2f89c20c6c18f8b2d90a229744274aa7811a022439d8aa70ee52ae605280ab157116a631085a8965710ac21a88d482cf0284200816695732ae43ec4b2980fe0922593c4e114ba0bdc1848784964b023c04687329647082453a84d4964313a427384928ee306e43b84b1f8042012258ec851086a23322a6c60f0a992a5e54b81fa963713843ec87eb086a29743f446198932139430c85fa9633048c03c8061162f1554306854a962b02240df81fa955f0c8c5574b1386360c7c46645398b9a01e429c855e8a6f160c2c4852b0a6e14fc2e58ae69623156403c4b0f80f215542ac852b0a6214fc2e38ae795ce0132586c5ff0b8d2c2e57581fa961305ac0da4aa3901a2a8c4514b0782e20672582c885160710d45804aaf89c22aba578c4ed09ce137c5784b0184f20b2257fc01503692bf6270831b063e221c52e888495cb06ec0448ae495f729744684af989c2137c1908a3b10e52ac605280ab15721f6a3d4c1ff15621ea427684e709be2bd45784af78fd229743f54af589be04ec1244af38a9a183c2c74a918062014a40fc32301011ea656981b109c2137c55182430492067c125807f024205240a0801902e60bec3d487dd0ef6207c42f888b110e0e9c0de867c8f532a4422f87a8952313843bb881b0fb621c443981bf15212ac65438ab095e309c41214aef8bfe15a2576c4a909460c942204aeb8a6e1652574cae90fda04cc3d54ae9825604bc3e44ae7800a0b0a572c1e515312b8e0b9803903212b86306856495bf038c0294ac38046022c0748a95809201e454a853e9563067c27684e915ba07540088ac2914f117c3e2482b90561cdc16a882e8f5307ac4438833101223740dc808f06422a620ffc4ed09d2229c3d481ff1562075456ec17b03692b6e21382c89567137c12c824283ff137c0ff8121049107fe0ff88911563137c558824283ff216c45381b703fe2b6c0478ab283ff07fc18a8a8d010205244754adb83c2137c56d47a98f52229c0db84df0396073443b889103be2aac0908149027623ac4098a8d011e2b6e54c8ad58496090a559c81309be2acc1214a9d8a56159406c4a5f8c1a160a3d4c795114e2b4c5498813010e13b42748ad510ee076c56d8a5f029205140a088eb0fa21fc454e80e301d203943d44a9d951a2a7455e807903ce067c42d4a5f914e2b4c26f8adc8f531ea43af803d14bd2b6e4538ad309be2b6c56ecab104892b6e3ca88a715a62a4c409801515721fc456a887709da13a40ed817310b6079c00c8087153a138403f8149028a0bec47587d111ca2a340558ac9874e2b2256cc60f0ae52b563ca88a715a62a4c4098087153a06dc27084df038a06d441e8015003200a455c87f100be152c295857115aa091403f8149028a0bec47587d111ca02ac56bc3a702292b564538ab115a713b42748ad083ff229c27684e909be01ec12281ff012e2b460ec8acf83ba2b360ba81b4959718342e14ac9822a01e42b9860f0aad2a4e09d84df04bf097c12248a79526229a563c57702ad2af60558abc9527137c549889104b20914562c07b040d2a4e0d88877152606e441e81bb0f2a00e4561ca8900cd2b060558abf80f22af62ac8531157715a406c4ab9828229ea55bc03900cd2ad62b2860d0a7d1586307856095272a4c555c4df04912a4e27084ab094605240a2814111d62a4c5554ab384b6229a558c259114d2abe18482f6955b14dc2c44aab91ca2aa652e8384954f04140178052954b162403c85370ab9066e2708a9a8327064c008819a9547137c550c25b04852a7e270811a953b04842708123024a1fc43e88a9b816e047a54cc1f9152f01e42c68a958c1a1552549c7f109c22a461d3867c951f00dc0334a8d89c20c7418c88d914ba2392545ca8710792a2626f807b04912a1e0b9819e950b0db40684a8380262a0600c819094ff00d451e4a7d8122015a308c61109c929ee270811e945f12f451745a78a361204289453d8a7a169a53cc17d02fe12d253bc4bf08a2134a284c4bd0a1129ae53585a894eb180c2ccc6150b3129ce0bc801a94e3130c28445a38c42168a527c20b0b371394527859a94df0f2427f4a6d88de13fa2eac6070ba929ae31086008a7714ec2d2821494d3181c2cd45e3840a02020d7c183035d0fc61f886050c0e178a28cc51909b9299e26182370425299600780170569298e0ba81ae94c30e0c1bf80be94bf026c0294403850e100a52ec32b050e0bea52dc0cb002a065a52cc5830c1a163252bc4df0a3e08ac27f4a55899e0b3a529c5c914a317cc2b54a4f8c0e185a0bcc17702f212d2526c1090739292e050810705d20152524c3350101291e04c810500a528d604c8107146905a607e839c82c705a403d8162948b026c02b440386560bca1ffc40307fe13fa521c755074e1d62519c2811465290619282db147f09fc1674a3d813a0b9402b4a3b827a0ff419383ea94730c9416f82ce946f027451ac2e500a928ce182832305e528c627282510c2618542da46198c4218422f4c6030b1718542f441c3838613942c585f90c3128be26a85070c0228b6310861e9457130426b4a29845e089a513c17b0349) (ReplayFast.packedGroup 6 0x21240d287d9024201fc27082e1107e06d40d88019036e0bec42883a70aca0804421808d03c62a622b2c4e109be08ec38442e184721fdc57a8849034a08943ec4239971608e42b282e11566211a170c2391716159455c80e901160534090807f0952128c26f884315e20b842438857088e2a74028804910360b4400e801f0042212c3b9879b061e09fc1b682b48acb208c074808b0f321594306853f0b1a012400e801f004a22040f081fc910301ec3bd8b9d11011e6609080e9177a139c26f824309da05344118271034a2eec3eb80d9014a029c3cc803d0206032a5dec82301d2022c0d28bb10a7e150c30685ff0aca16445dd87dd03c207e40db81b903621f6a5ddc121157b02ac06c4823829203a404581a502422acc3f088a301562af44118a9d17612af60d287e101d2022c090807f1706218c0aa8abd03ce15f403c85f306320c742a88b37113d2ec6011804884732ec411c88488b272a842c8423997761dcc0d287d9171603a4045812102aa15f411c82250be620fc2c981b1171e06dc0fc8842977706943ec8b8b01d2022c09081550afa08942f9883f0aa22d5c0d84b8b89be092c1218b8b1763083c5d881a50fc602ac074808b02422ee40258a9d953a14fa5dcc07b003a007c012877f173a22aa5afc16b02e22d7a5d8c14d01ae06940a582d1176222ac16a8bb586ea22ba5d8c1a50fc602ac074808b024201fc03d80d90aca18342a5857702ae0fb41a582fd061e2cd43bf4b9d861e01a25c5c24b09be090c117884896af06dc573c01f00bd2aa643b8b83107915ae5548870858b07a40ef887c834b2b9c5ab813702860504090807f09c215ac42988b5101a2b7404580e910e607a4543883700462b0c024853f0c1a170c59d88dd14ba0bec468801904e60a040d288c5084e0b541624b3b80fe137c18b831b11a223ac415c43f090d15ae5ab84e10ad620ac5be883e90572d5c41587f515ce04dc3fb80e9028221245c5812103d22a52596c48f108520ae0108b550f35206e01282d900951fd62708b2c8ad701fc27084df0ad60c64190831d151a121c21f8bb1119915ae573882b0b9217cc2b58b9d0fea008c41585c30c1a14fc56e8ae7026e206c3fc808b16752eae0f8887690371fd441585c70bfe156409b8121008607a403c808b164a1ff45da845f17551fd641585c70bfe156409b814102422a1c40d88270fea07a4045807895172b7427384e9092610fc4368885100e22bc0f4808d105f09340fe482b95162ee4543807f008613844198a5d05f620bc139828110560b0240dcadd150e206a5dcca8b17692ede03f84e11162297417d88af003209cc56dcadb03492ed656e8ae7026e0504090807f09c2067c00c82fb101222c45da887095172b74573813702820484545845f10ca1fe40f88a871586206a545cbb71772109c5808a8b087e2a1c4174bb980fe137c0d2848702e620f25dbcadd15ce04dc0a0812100fe137c5db848715ba109c580843f115e201c5da886c976f22ec4098877176b07a45614bb385aa0b0a573c19b02861f245cf81410f7a2d5c3d98add0f6a07a409b87af0116048403c855d0bbe17d42ac85ff0b8e1554306853f00fe138457387d108be1f1417d80191766109c0d04ae780fe137c243843f084e1f0c3e682d715cd2ece282847e97630bec00b811c975f2c243fc4bad86422a325d5c48f10252e964048a5d100d2d5e5ab8ba4975301e42aa860d0b1a07f25d3c53f00912e960cd81430f922e7c0a087bd03da04dc3d7808b024201e42aa860d0a7e2d543cb8021174703ac0244ba1971e1d9a5cfc4e106320c743e28a5d0f852d5e09b8141041e2d5c401808b01d2012429f860d0aca2e725becb7d03692e760a08137100603a40908b550f422e6e05380d8973321f410787b6972f2bbc2ba4b95972a1fc25c1c17517052e561128876972705d40ec4b91815e2cca2e6c5b30b992e3e0e481b0962f2c5c03c4b8d8aae01e25c5c08b16b21fda5c4c85f044a21f25c3c4df04852e162db8254970707140d94aa7954e05525c0c08500be012c5bfcaa10a9d2df600a811c96d32da403c4aed89062bb25bdc4e1040e01ec08d4b6b89c22daa5bcc23304a12dde27684e9036a076a2d5c6150b552dd6577857a96e702540e682068b6f18142db4b7185aa1f9a26ac4d516df139430186150c252db60298b6b801e04725b4c5f30ab52a4603d8a9096cf12f426a4b6588f2124a302c6070c092d8e2ae807896c31f8c0cd87bc8ba718542e94b5f836a21925aec8b1063622ea5adc2d9004a01325acc137153d066e09f819a96ab13845aa4b5789c200843d08b55816204725a9c23b04512a3e0498a8e80d70c3c035461f8c42187c2844b518fb6117c3f54a4394861cba5a7c4e109be28ea5a6c32901012d2e39f887510da03a416b8050965b0c7418c8b2c9693137c5a3c14104912d160b9819096670514070477196661dc43bb4b438122014a5a0c09d167f0b7c02d4b3d863e0c6c18a8b2716261e2416f8a7d805e29f259dc0e900912ce6270887114ba21b2295c1e500f21554295858d09be090c12581fc966f138417b8b2705fa2cd600f8060966706fc0dd881a966303d40294aa78af62a862ff85428a6313843aa8a5d0ea50b8626f82e1028a0922170c7a90a62138426f87b305c2049409987f71476214a298c083011e)) (q (ReplayFast.packedGroup 6 0xbdc5578a33164e0cfc0ec88bf03760b6433b427d89ce13a424980cd15ba048413e8553150e14d22a9c2c503c6219229ac079152e1554306858d105e21940dc882684fb033403f84df090e10fc0908b87049609f40ef8ba884fb03340a28add0242010c3da8ab101d22a745a5421195ba21d40ef80790aaa18342c6882f03fa22e41258b86819b048413e80cd028a04e42a985350fee212442987f5011601e42aa860d0b1a084441788428423123c10845358422033409c827d0f9a14d4406808b091e222c126885702d605c40da88728a6b154c03f84df0422121c21380cd0272069409085350fa6022c4118a59036a05ac2954a598fb623be0b8852a9047138418c831d15ed14d62a9807f09be08442438427019a04e409084e1104614d4440852b06320c745d24881811a123c3fe453582d605c429a48238f9a154c03f84df0422121c213812109c212a4251808b088e0afc52e882302d6001c0b881b516720c6456448238a56067418c85830c1a123c2c6882f110d1f362a9807f09be08442438427019a04e40a2827d0242200c5af88b5011614ac2bfc4e106320c744588a5d115d154e10880cd028a154c0f681e1091e21f22a9c211019a051442481e31659084606681450422093e12781ef03e22122127c85b03da22ea108c211019a051413e8121049e216c45d88eb151a01e42aa860d0a7e15fc2a98877036a06c40b58175036e20f4011852b009a062c22788ee8aa7069411287f0849f0844066814504fa06942a98853116a1fb412787c1844a21ca2aecafb11b9093e090807f09c206d400c816b02ea0bec41b88dd00460c6c2958079084e10d42aa88d10c1a093a2a9c211019a04e40a2812109da138426f84e706421f0413785530f9a01e42ac85ff0b8e157441187f710922144421850511011c261268708910309341d3870890470c8409080790aaa18342c684e709da051409c826f1046219443e81b1109706dc0fd48238a0a08bc19084e109be1c2452c83a7110d1f36066814502720c840d281210f99154e066814502721f0419081a50242154c3e6c7d90fc61f4c3ee824d14b11f061908211034a048403f84e10f821f643e687db16a201e422f8a5d05f6156458d87e904e60a042ff87e70b8e2eca3e6c1a5024201fc0da8b8f003205ac3b4801f00f214ac2aa8427086a18343f4824f8a7e093a3e0c3210422048403c85590bfe171c2a9855d0ab617cc2ee85550c1a152c06681450f9a14143e083a710e206c45c781b715ce1e223e6c86503622e3c0db8ae70efd1f0609083da8f2f14141d383da8b87138426f886510e214141d387208abb01fc27082eb05f600641398281036a21a441f855d1671154e1908211024201e42ac85ff0b0a1554306854b019a051403f84e10aa60bdc17d82fd05022abc2e185bf166d170e4258773004a01822dfc435160d157621a8bb28aa7089423ec45f116108460668139028a0694045808d010a1f4c40187fd0eda2e3c07dc2250ff1033613e821102421ecc3e48553173e03343da80fb0fa207bc23e852b011a02145d087b688fb10ac3e640fb842209f43e4807f0f662e7c2a9812109be121c213847d0a56078407d452b954a0672066c21104fa1f245cf87b30aa6048403f84df03ce03343e88487084e06742c485df0aba01e423ec08d01f7123c3db40cd84221ecc0f3827d0f922e7c4538553034a1eac090807f09c2297417b82fb0f860bf400b801304e60a0421a87c1004a0b5416185c30b8a171c306860f0bfe16fc29685590536003403c835f0152022c3cb87af0f7603ec066427d8422051c0a487bd045e08440a387b30aa606943d581490f7a07b409e87af0116048403f84e109be14ac0ce842708fa121c3db87d1086a1f0c52e87c5063601e42aa860d0a9609f223ec5530f5e022c09088570fa211f452c455382d605c40da87b48a5708440a381490f7a1ecc09e87af011607b42c1860d0b1a14ac0fe8b988a57051c10881a50f5605243de85890bbe154c13ec27d05c308943da427d828e04f43d7808b03622e3c0db8ae70ecd08e6270831b063e2e92108c2e1041e069429587e30472200c17080d704f6208c1088895110209f445d807f09be121c27084a909462ae4223427d834a1f8c5af80d7024207bc1908a5917322b940ce85890bbe15742e5807904fa0214458877f171e117c4324ae589c210d44578ab994ba22c455bc3a70d9929660f7808d175122065af812100f609945cc808d03c2215c45d8321153206dc0d8886515ca06e43bf8ab7104d215e0f0807f09be121c213819d14b207f2295c23904f6208c10882e115ea2e1c29581e103ce1ff43fc879b840206c2295c12100fe137c40082590ffa02342958813090e109c0fe85910bfe16140ce8b07175d14d60da87f88a571ff4190852a842308e40d2879b04f608443f18af50fa509ee09e81491005084606b82390f36208c12582e1170e08440f081ef10ae2e62127c2cf05a20132108c21116be02ac13d819d0b12177c2e5827d11620c64127427d80fe138452e82fb115e09cc18e82c884f701fc26f8427090e22ec21588b8849f04842ae853500f202345dc824f001a16d413d827d0bfb18542fe849890af123c45d4823954622d23cdc20f05c11e663f6813d0fa50b8611c87f715ea212411782390fee04f442987f515ea) (q (ReplayFast.packedGroup 6 0x6d40ba856b119a0c9438ac081091e176e04b81dc8ad706d400c84e1065e0bea108c225019a08442b4c0a11699084618e82bf074e138419481a510e21fe43cc82f70116007c17e8b1903c615aa0d2c3290952128c26f8add01f7111c24340cd834a03ec0468085019a1f743b48aaf091e1fd2066c569027601fc06680fb011a084440385db044a22ec0428b2708f9176e03f80cd01f60234108880715ba21dc2b4813b10ca04f4439850502721ed4055886d0f7601cc09084e109be0f6c16e85db0e2a17fc0238aba900f08e424788848f7708442b4813d019a2b74546813b1571084610885688f632abc3c6479990e61ddc1d38aaf10e115ae247885e8ad303ec04580850eda2abc40480cd15ba1fe42b4845f102515a607d808b110103ee06681a500fe138440880fb0fd2297411c87f481f7204407d80cd15ba048403f88070ad204e409d813d0f322ac403c85570c1e15cc08a87bb151515a64038811019a048403f84e10ad205240a387990ad62b0452e87b10f7615cc307855715aa01e23ddc115015608943de47b180fe033440881490f322b740908a590f6201e22b5c07f019a15a411c8ac08ad3033456e85690ad601fc408879903fe07ac07d8ab310c515a62b580cd01f62044558880715ba048403c8ac9156605140ff84e115ae226c52e85690156229a2b4c801024201e42ac85ff0ad21eea44dc81111352b5e0668add10c52b262ab860f0ae6048403f807b09c2045400483d9154b089445788bb14ba11f21ecc55b0be617742ab860f0ba221944368b3910e621dc178850505fa0f641f682dd0695157e2af8078900f20440668add100e04ec09e8aa5044a2a32470c7c9074e1f12403c811019a01fc270880702921e644708ac91582297411c8ad5844a2d72560c1491022033456e8ac095932b74436823914b11e663cc81e903d622bc11c88ba8f332b74432886d04721e62470c12100f2201c3d885590bfe15a40a483cf0242044c11288e110051ec62aa860d0aee05240668add10ca1ec43fc4ac190da0894457452f8bfe14ba52ccb39063621da46ac79914b1201e40880fb034a033456e812109be2a345588ac902962b540ff81eb00f215543068577100e1f2446a880c900f033456e8811151a0694564814b15aa07fc0f580fb1562048427083a7100e29744048ac10f89201e4088121100e1f0c560c0e915812b5607d80cd034a052c559881100fe08e444d4ac9819a204456e8a8d028a2ae61128aa4956313842478bad11a22cec33b4aa589c222bc45a8a5d074e22c2546cb39074e21ca545c0ab0f69296643281eb11752386415827c91ab03a456a81548f7720ac3dd48bf8a0a0f6a447c2fd05ed20ae07480d8902315ac06682bf0952128c22081a28feb033456e81a50f9b2d443f847b1819a2b7409081470f6a03a411781548d5f138426f8505074e1aba3ccc1e91755165625184ab070915ae24780fa84f72acc45140fb819a0694090807f09be03ec3ee827b10fa04ec0a281490f521ff43db888b090e08e407480ab084e223c44282d7063a036452982c684f7033456e80fb10be069411287dc8473137c4154211857e128c2558139027a0e1207dc0cd024201fc27084df042208e42438427087e09ec0f180fb027a15ac03c85590bfe171c2ca879116022384164827305f51e4616b8b0e8b2b06940668add0b2915ae0668add034a15ac2cac7e9044a21b22b5c0cd15ba069418e87c10f3103ee13d80cd0422069456e80fa84f708e4066807f09be121c21f842704222b74090827b0b2a1fe44088807101a077c2b54595842209ec11c80cd00fe137c243843f084e2b74090813b0aa622e445788b50ad70b5c18e8539058d03ee07d87d28473033456e87a90aa608440d28595172a069406682110f522b742a98595024201fc270856b08be08e403c85590bfe171c11287eb14ba0bec3f4878584e60a045b882c08473138411c83210f0915ae09084e1094612ac3fc87db15f204e409e807910e6156c2f985dd0f2e15aa3c2c31f027a157233bca5d11b91656090827b10061f8c45a81390afe1ef403c80ab0aae183c2b98ad7024215fc03c85590bfe171c5db421189ce13a410884928a872c4c46c831711c909f645a81470f79084613e80cd024201fc26f8487087e16540db867703be06e40dd854304220524474878d0f0a2abc29f88dd0c1a2cec2c8c55500f1150e06687b1028e2a1c41b42118b2a19dc0dd81b7019a01fc26f8487087e04842a1878511aa08443c88317155e23822a1c5950cee06ec0ef80cd00fe137c243814d024214fc2a1860d0bfe15542c88079151620bc18b877f155e22c23d8c0e90ece2b8c3d8478580f6014440d804905ae22fc00e806b0f0919de066807f09be121c21f827d15ba010c4398149028e154c43287b5105e164c5a5459589d2033403f84df090e10fc13e8add024213b432f81d9155e1654439886d10e2052418b8553152d165627480cd09da2b7432f81d9155e01fc26f8487087e09f40d2812103be1f340a485950cee09343f487eb062e2a623e6c0cd00fe137c243843f0242234446e8317152d19de0ef827d044a1656066807f09be121c21f88b5117222bc0a382d70f7a07ec074859500a2177c2a3427d819a2b7403f84ed09c2137c274827d06420c6418e8a8d1672121c21f88cd11aa) (ReplayFast.packedGroup 6 0x334384821116720c6438a887284232b241084709862a176a2dfca8b0f1a1c2457c8aa30cee16fc56e855300f21554306854b09c22ea445d845f11622abc19187f50efd1e362df8add10ca1c2443b8af9154619dc2a980790ab617cc2ee81c109da138426f84e7045e15941378a3b117e1e32384caf9154619dc2df8add0aa6137c38482250652121c11c8427115e1e4445c470995ba137c19484870472109c436879110e916fe2708ad70b7e2a942df8677019a1c245ab8baa8e1316fc57c8ad7049e01e42ad85f30bba0704384885b1576214a384c5bf15f22b5c1278aa30382138426f870916b61f0423d86f28f832e7c46c47098b7e2b5c55186770382033427684e109be139c43b8b3916e20bac55487c10a0a0204050826f0e121fe25adc0790aaa18342c6852b02d608bc0d981b703f116fe57c8ad7049e01e42ac85ff0b0a2d6c11288490b7e22ea5adcad7049e2be45518b5b1092219445d84350a5605ac0d981b7152d214e45f885296b72b5c57c824f00f21554306858d174a2a8a56bcaf90cee2e245d782c500f21554306853f044a22bc424817115ae29044558b5b11712ebe1948677019a2ea45d5c5db10c92ea657c8aa303c601e42aa860d0b1a2e9611781fc95f304b40918af910012e2615f832901f52bde19285db08be217a3d4c7a91086224427084a909460afc21a844b0ddd2a8e545867710fa04b45d2889103e201e42ad85f30bba2a8c442887d112204b40e08375117e222a551c677174a07045518add17112a8e5518af6974b19dc19480cd1743176c5c44a85807e2a125cfc37b173b083c3e84b8b8362219257bc2bf094612a422584e109be21f4421889111162a4e28284350e4119de0668677062a2a3233bc0cd0cee04b457b8a93169e20025b8ca59044a2d5e19288ae96270ca419288d894b30c944364677819a137c124867691ab01e42e885568cef19dc56e80cd091e2d5c589867715ba123c46a8a5896af219445d8aab08f9296603c822514b12c4e33b8add15461e3647588730f1a117c46e4a598ab617cc2ee81c1117e2962400c12d025e22d233bc0cd09be092433b4245819a137c12282591526200233bc0cd014619dc18a80808cef19dc05180cd162622d45a5c32701012c4e05180cd025e020433b884906460c9419488b1115e093c45d8279086a01e42ac85ff0b8e0b0c16b88b88cef03345898ae3062a13842478bad11d60c7c18d867716952c4e551812d1626123c12780790ab617cc2ee8b57044a03345b8812d038222fa5c3c50516e32cb44394b138652093c589832511a12c4e09680790ab617cc2ee81c10952128c15f844b1626070427084df16ae10d411d872096af04b403c822514b1174630785d096970894596886c966f01e42aa860d0a7e0134001852a965b06c4593c20301012c4e42988bf10b523460e084e109be234446c8b0f8a0a1bca3b9c83f171e1dca57dc77f171e219257cc4e109be28ec4014af789be048c124880295eb138417d4af189c2137c51d87fc8edb138426f8a3b0ff22e3c3b64ae590ee2e3c3ca40fb8952128c26f80fa95c7138426f80cd062a09ea56bc4270a552b5646c83830fa12b2606682eb16720c7c44088769583137c13d4abb86ea213a425c84b03652ae607180e0885f09e403c85590bfe171c2174ab186622a32554c1f1025a01e42ac85ff0b8e21c441f8b0310da0e0c3d841c183822a8e06684e109be0c9c13d4a598aaa183429f887715ba216c0668aa9176206d40718015041e03843e848c5842206944364211857e0c5c108483783c607b442147b1841e1ed238ac4e109be033419a827b87f20faa108c1a510e1070627082110e2a070452e88d1106e1ec43c688b504f6048c551427b91d609ec0f5831f02e2223e21a852a8f1b1ec4096878c8f6302143d8478d91d607ac2708a5d11a20c7c03c85550c1a152c447888b155e0c8c3fa878c906f084438a88eb09c2070452e88d1063e21cc56e885303de10d44628a8b116a04b441b48c594b2070241bc83709c2297458788d0906f138452e88d105aa28cc46241c184221c5447588dd03820234042888b0f1a2e3c41b41c18e2a23740e08a8b116909ee429827b0f510706108871511d6070456e88368383084438a88eb038220de22f887283831c54429821111d60c6c09681f100f20e8c1d48ab10382222a219c45b0c3110be21a82c8838307c454b81b7036605ac0ba852b106e10cc21781c10c312ac62aa860d0a961c545c781b116ae1e323fac1bb0fe9223e0668aaa8feb223c44d47158fea0334191871495570c8c546c0a3010122ee0ff88ba951703345554a59819a020c40f48e186460bea44dc01f00c51fd61d380cd09be226c45387f48f33022c04687991011229e112887091370e9c44d808d010a221c5c78788913708441d388e5175a04bc06684df15ba06d4428801502ea07bc419807900461554306853f0092038c070824911c2083c4584881865e1c52408c08d062e1e42403c08d010a1dea3ccca93110d1c5627087988bb713b427481b1036a02040ba85da8423084406684df0e2a092445a42118652033427082110f331e6417b421189be08441d380cd0feb092445847bb8372197a38ac0cd09da13a41128873036206d40ba83290e291e661a1808084230e9c06684ed09d208941088a8d0362)))) (q (q (ReplayFast.packedGroup 6 0x5ac366884f0f661fdc3b9881704f202ac0148087001a14bc02f46cd841e1f0c3d78767086a021c29542e185c2089441f4677973a216a2cac5950b8703bc03f80fb09da139c09c81470d9a08941ec81b50b8609b413d855c8957083c3e242e1841e0b821ecc3d910e503be25587d90fc61f2425580cd0e5e03bc0da85c30fc112ae3b680ef034e12ac57d8b83104e00a4424848f16ba22ec45881b502d622bc13c84350cee1ef4055852d801a14b430785c5160119de066874b01de19dc0da44ab89561db60518713864a02022e1c09b0b8512ae39084a309560e14389872181462d2a389c48f01de06d433b86cd894612a422580cd09c2137c39d875f0ea6290c54987588a5f14bc2a74677802a03dc07045c380222cc2108cb1700c503be07782110f9a04b42dfc8b10ae62192108c5bf0fc604c40ff82110f5516fe096812b10021ef4108c383042103be077848f08fa123c2df80ef81de21943d8883e88b70ea41d1850308b6115c30c40ef81de123c23e85bf844a1f322b9c45f11750afe06682250e9503be27084df091e0afc51d80cd0e7e03bc04d87db10e62cfc1ec455790e221dc18d85590ab617fc2f985c70bba15cc2ab88728ae721c443b831b0cee1f6a1ecc8770952128c436844b0d9a170a15fc871091e21dc18d883f019a1cfc04d87db057e138425484a309be1fe438983d900f2021c3bb802f0ae60b7c2218b2b0b8621cc1f5833d00d115ce0178a4487b321dc18d85590bfe171c1ec8557870621b413c86cd05910f662ab860f0ae621dc18d80cd0e7e026c41f886510e60e9c08a85bf00120f62389c8770952128c52c8327064a1b34439844b0b8519de3cb88648acb00bc5a142bf857e07a40f38848857f19dc432427b874e228a108c33501f5033654580cc83830c5418b8239115d03360e080cd0f6a1f8a066c2110382033427084df04f60afc56e82c51102159409381ff065a0fac390819b07fa1f4a2b2c4e114ba070406684a30956159438987e88acb138452e80cd094612ac3c2856503821db23c2c1c103361db63ee87f1011a0c7c03c85590bfe171c191878515e90afe13d81c1057e07fc19683770e410afe270827b14ba070415f87e9109e066c3d442bf842209ec2708a5d019a128c25582bf0e27066c2b2c11f002e0bec1968384857f20dc15f82eb03821fc43ee87d916360c7c046832315ea0a043f382d5166d0afe2708a5d03820334197856b15ea005c1408a7b0fce1f743f487d90fb6009416a808d009a14fc30685830aca2c1a13dc27b0e2609ec1278211057e1ed40e087f10f321f743f587e90fb20c6c3b6813103fe0e0c3d5476d811a070403c85550c1a14fc2c6876d0f93083c3d5476d811a1db400a884a8edb07043b68bb100921f5c00e802502ea006c13f87e68edb033455c42bf84f60afc389cadd0f6a1e622c4c24d02a9154e38987d0885f221c42f845f11210afe108827b049e1ed415f85430382138426f87f10fd61f642a981c10fba0234217427b83820334194858904f616241948211019a2a7c3b647c18d7e08cc36547a9841e1f0a3b6c83703821fa41ba81c1019a176c3ed87dd011a07fc3f68823035a2a5a2c4c0cd153e1622390c1c1019a138426f8131024e07fc3d783fb07d5162619482110382138426f87dd0fd6078c24384270fde20442a9c12703fe28ec3e942c5858a154c42f421183820334270848f0b121f8c45d811f002e084422f88e1116108461088589891e03342c48add153e1db22c4c7210382033427085890f52297417d87e9002e047a3d4c48f0e42033454f80cd165a1e622c4c48f049e1c840e080cd09c21ea417582fb0032005c1398a7b0fe21f6458d831f0592172c2ef8589036a070458387da8f530334247824f153e1ea23dac0cd153d1ea615f854303821fc43ec87eb0f3210d413c8b8305921f5c2e5816d0bbe16240ce479983821f32390c0cd0e422b743d4879916251ea62478add0eda1384066811f002a068425484a3057e11023b6c1c1019a1fc45558b508e43070419380cd09c21c84589876d023e00540da879994b2117c555832511991db619287e88e43033455581c103fe123c12780cd153e0c540e087f10fb22d445c781b50ed205ac042888e8e27117c3da46cd90ee10d441f467783da20fa2b2c42d0fdd09ee11c8a9f0fd10916565853e8423070406684e10fc6219457f811e83ff04c409a87c903361fb20e0c0cd03820844041808d04f609144038aaf0f322d340ff87a915ee2212122c27b0422022c122447d88fa22ea13dc5650422021413d86770efe22ec557847c8cef08942b2c1c10422023413d808b09c2137c2b28af110fa2244587888a8acb0704108808504f6022c27084df15ca1db457d856515ba2c3c4394565842202143b9808b0eda09ec57280cd0106159404045bf89c212a425184df057e10d42258b870e4115960e0827b09c212a425184df064a112c46884350e42159428282d711d1159627083390e2509ee108808d019a0ca42478ba084232a2c2df827b042215fc5da88b484230894108427b842216fc18a80cd09c2137c18e822504f622d22aec22f0ac908462df8677038208445d687150d9a0c7c18d8ae30ab91e3612685648abb13842ae46cd89da138426f84e7117623ac51d826f10260934366471595fa2242108c5bf0cee) (q (ReplayFast.packedGroup 6 0x3bc56e81a5116207fe432848f0ae506960778add114e03bc2478add04f903d6199823881df06945a781a501ea03bc3f1883703fe1f843ee80cd0e5e13b426f84e908fa093c3eb87db03aa06e43e041ff8fc607fc3ee87ed1046033439784ed09ce092c135847d0fae0b843558768834b03d43f580ef0fc620dc3ee84ed09ce09bc3e987e3034a0bbc3c641a5811e049c07dc0790aaa18342c6882e81eb03bc27084df01f622c407a8a3b116a0e9c0d28894857f00d451b41a5819a1d2c23e824f10fa209c27684e109d221940ea81b90d8503d607d80ef11622c8444a887d1006023c42481e1019a1d2c26f80f5066a02741748159104e05b42438427033a160c306858d03f606dc0dc8b8a82b300cc02b40f59006048c066874b116a0c64194809d02b206940da85db05be00440a580f500a90566066874b013a21f404781e100f215642ff858510ca22e45838535085a00cc33b88ae81f7138426f80fb147605620adc3a9074618620acc0fb019a05643aa88a7049e227a0acc15b01f603340ac852f0eb2228c127c099020a11f415f805282b703ec12780ef106e04b406684ed09ce092c135815b0eaa221c46e847d175a20cc17086ab0f11056e27380ef09da09ac07d824f02b2056c21786ab019a290c3ac850509c2137c379415b82b6092c41b812d019a1d7c475810508fa2eb41c185650f290e0e41e82e1811206fc54c415b819a1d0c04c810508fa056c15fc011005e2ddc0d9415b819a014c3a1415982b21d9c07d4159849e2e5407d831b02b2024c1278081057e0c941ec415981de05641278837025a0b8411287770112155c03c4159844a217a07dc24f01de13b4273826f01f6056c4288887101209340ac88dd028e12aa0adc0fb09ce13b4077826f049e056c0a3833d03620e0c0db855d106e04b43c2824d011e0bbc54c43838fee083c3d7433d8aa60cf422f820f107d0cf6107885a82b7139c27680ef04de140c2a140fb89ce13b4077826f049e20dc09680cd09c2137c07d8755110e2394404824d011e229c0ac88dd085e017419383eb02b615f42f9855b167a01e20acc8e509be141434740fb81de093c27084df02b210cc281842f067a0c9c1f580cd0e66024401780fa867b20dc09680cd09c2137c126808f067a216c39d8b2f064e0fac0ad8b690af90cf6047824d025a138426f833d063601e42aa860d0aee0e0c193815b07d50e0e096808f063601e42ac85ff0b8e0334107872d07062c0c3a9433d811e093409680cd09c2137c3af832707d6056c2be85f30ab601e418b820f15a9056e1f68091005e056c0718069067a0152281c0ef049e139c276826f0a06204c357880c8a07138426f824d0a06116e343845b0d1d140e2708ab711d510ce27384ed04de20dc06684e109be1d0c42187fd0e2a2244297888b086600bc048832701f60faa219c12d0ef6021c03c85590bfe171c10787b707062c12217c4ed09d22b3c0d84159849e14b42e1815901222d2a0acc0ef049e139c276826f085e089427684e903b220dc27084df10ee1fe412681590d0e19d434783bb0752119c28184328b8703343af845f0e7d093e366824f036a170c0088a4b0272112a366c4e909da03bc12781b1036a05d40ee85c301262d322e1c24f036a05ac0d881b701de20dc09685c310a2221c404824d011e2a6442b87088b8703bc12781b1036a05ac00881b70952128c26f85c300f601fc2438773028e1e1436680cd0e761ccc592824d10ad1e165cc88428ee701ec27384ed04de004441b812d0952128c0a585430ee6111c16f80df00a91dce066875906321e122e1c4e909da06c40da817503ba06dc3848837025a1dcc2e18785819a1ccc592824d15311dce06687430b8702445a6424f81de093c2e188510ee604e4255477390e205c44438809049a023c42b45c3849e170c3b3c13905c11b36223867785be015a2e1c24f0a5a051c170424f914e03bc2e18225049d0afe15f802f1495093e27084df147620dc09680cd0e7e217c4398319074e093c33b86ab805e291a33bc0cd0e7e041427084df147621cc0508777011201e42ad85f30bba05841f683d68b8714b427083291581056609684e110be1ddc3fc8089049a0564343857d05de2da22cac55b00f114b627384ed01de09bc2964543911614be1d3855c8a5b0894270885f0ff221cc1268ab688fb00cc523424f89da139c135855c81f70e4c1c7805481df0334077812101f61f8c3f5872f0fb207b424787cd0fe22e0c5c781b1036a0c6c3eb8769036e0044014824f0422021c52587d2849f033439782ff147a1f9a07dc0cd0952128c07d824f0e96123c23e8865036a0064296447d849e123c23e424f849e2144255824f01f603343aa889f01ea2d02127c4a3049e123c07d84a905c206d400c844b0a5b110c51c444b819a1cec107872c849f123c07d80ef028e093c16f844b002206d413e444b80f6015a13ec22510ee1abc439424f819a1d7c357875881f703bc03f80fb0a86093c4588849117622bc5af8279086a09f43de80ab08be219457d8b83104e00a4296427d909201fc07d88bb115e10d425184a90896138406b827d074e1aaa127c0ef049e2144255807f01f6239458e84a30952112c26f814711ba141435d424f81de01fc07d824f0a8604842e18595027a19dc17081a717062e3c0d881b5036e) (ReplayFast.packedGroup 6 0x8dc10a4283895e108420f804105060ad23bbc2ad08451dce1e783b28ee3103c00d4769897a135a3b3c60309ad1d7e29384fe8ebb103c206801a8eb30d4c1d8475586ae0eca3a9c5b704a51d3e1f185028e972dbc26b47478c0a135a28ac4cd0a291d0e00781908e7f0f241da473b807601a21fec0a107f917162a685c48e6f09e416b873385861cbe122804c8e5b04f40508b4a8e532b842a547258972065a38ac025011a0b640264709805e01a2379c13f016e0462306c05f0c1a055a366c357078a0f741d846af81620ffe09b811883a32c2c2b641cf8d5e2a3c01b81d1039e058c06a84bb07fd16860bc85a08d8710dc21d84b48d5f027c547803703a201a406a83cb0976098a142c2e900b509a614282b484c709a413184fe8d570c94167467d890a14420afc13902bd19e6293826c8cef0514040426184c213fa28ec4cd0a3a0f7c281467596fe0182310c14701c1187612c824087fb0ff40b2461b879613fa30cc1491491185e0ab85430019185613a82c08c270524390460f828a2d32306c54d0af1158e2b1854e8c0f00640cb45ff864a0d2a12ec25d09fd170e2e1853e8bf709fc15a40058b0a157c29f85cd009a001416045f996ea03622fbc585158d17d606c8b97022917ce0bc81988bdf0ccc51f45ed82562a722f3c13b0bcd17ae25b821c8bcf096c0af45e584b608622f0c4cd0a21177e05780e08bbb04ac55e45db866602020ebc02700bd074e0eb84fb03a5175e28782468b9f00540cc45c7849609022e1cae10b4d01ae04b806a8b8309fc15c4285850a0a0c25a45bf81420d2a033c09700cd16f60438b188b77049456145b383c620ba2d8c03d14b5169e092882a8b4b033452145a1807a06422c8c6070b4914be30a852e8ac717fc2b145858c1a16422c1c60d0b9d16062de85ba8aff16f42d8457d8b7a16822bbc5e70bc915ce2f385d68ae317e42f7455d8bf217aa24cc6210931156e2d985f68ab316cc2f645578b6617822aac5df0be9154e2f985dc8a8717cc2be45358c1e1702299c60f0b01139630e84e48a63186c272452f8c261392296c61709c912662fd8498801b14cc00642c581160b1228cc4df0b4d145e25b8518884312e4210451589be145a289c4df0a25144626f85108a07137c28a43b389c20eca1dac4e107690ec627083b0883f12e420f442589721092211c4b908450dbe25d836e89bb12dc26e43b789c20eda07ac2eb01e913ae0668530895700cc522447d806a28d222dc0cd0eb1112e0668754886703343a743fb819a1d0a1f5c0cd0e7d0f86066873a87b3033439b43a9819a1c921d1c0cd0e950e0e066875c867b11cc27f42ef827203c407042c5954e012213dc08d163d07fe11581d48337078c047824d03f10416017809115bd03fe09e83fb02c103d603c8b4900f2137c121879b00f22acc3f0807901ea2acc26f824309c2218c10081ad0cf903d603c84df04920524559827a812b18342b84079812a069403c8b6b03fe01ec13e40ef811206fc014805e812b01e45ac809500f2043c06680ef15ba0b1407f8b610e9622c4401887d024a03d404787a1014e03940ff814305de2afa07fc079019a041404a80ef15ba0b1403c80ff03350bbe18c8b3a83ff2a7c03c419b833603343a18b250e5a1ccc0988b550e52029c0728a9f02861d6418c8abe81df025403c810f019a03bc5b0874b1092200c43e812501ea023c0f087a1014e039454f8143116a15fc55f410581fe1d52077c07901de03fe0858b6b00a601ec54f40f5816203fc5488a7a812b01e45ac80f515ba01e427684e709d20bbc1368b7b150e067c0ed81ff0022025408242ef81ea01e40cf8011002a29ec03d81ff0216014a0ffc0f515ba03343aa873f091e117c3af41a5819a1d1a07ac07901ea22c42708b7d03fd03d603c84e116fa01e424780f503360cf444f4105968603ee1cb805681eb03bc085809b09c22db2077c19b089501e60778add01f61fac3e680f50fd20c5c13c81a500f21f743f187e1019a1cbc04c8add0fb607a4082847d00a61f5c007801d005e00d40dc83a30ed21f9c3d5808905fe04c4108407995ba1f8c3e9812701ea1fa43ed81e90fba023c03c85590bfe171c12684e709da09bc177817315b50bbe3ee8add0fb613b427487d703aa06e435f41a581f603bc56e848f0f9903ee0d28895034a03bc07d82ef10fa03343a5809915ba219445884ed09d613a4082847d00a6209c0ea802f006a06e43bf838311550bbe066874b01322b7427684e9150e0bbc0ed802f00a6041444a43a3827203820d2c22501f603bc56e81a510c6033439f809910e2217c27684eb09d2041423e805303aa00bc01a87770ee221a41c1c31305fe19e2177c09f040e093c04f805302ba068c5768080849f00440cf4239827202020e0c019057503ee077823901f622c4590887d1006023c09180cd0e962b7416284df01ea0704457827900f215642ff85c70652121c21388b905860b4c53f88aa81f703bc56e88a701de08e407d822509ce13b41378add10be21dc3fc824d09c2137c22d40fb81de08e40968add058a03d4112885f0ff2231404780fa847303bc56e848f0b7e06960778add114e123c0d280ef0952128c11c809b049e11040d082e1802209f61748056849f0c9c04d84eb09d20b7c02b802f006a2ac418983e1069508e656e85c2834b))) (q (ReplayFast.packedGroup 6 0x2b7e119825295ab2b542494a8b87822a2a035c03b00d52b6e1be837309692b5e03e848695ab0ca41a5459b864e0d2a1b2c3bf041211942cd4359892e0d9205ac0b3016a12d2146c3590519275e03d82468abb149c13742f785ee275a20ec55d08390a86150836e8c3f12f430f4acf831229ea309c51b09021ff42c1c6130925152e2c1854a8a27146c2894ac9889a1bda3b3c4c10ecd29b628d8a6c958f062436545cf807a173a068c011002a0342561c0c5149d2b0601b80d08323107c02081908bb301fc1a542f7865a0bda1b3c5d906cd2a0654082b483ef07dc0fa8594957b0cb417a4abb88da11221f8c3f109ad289600880190569275e52e82f7144a0e12189c9d70625220625c846d11012ade156828105e927e625e857c869b0d344fc836e82f305e40c8420d841a1362558c46d08491b160c486c48d9306243644aab8d0e0eec3444aa9850228f2552c4bd15492a9e23687f0954b12fc35d468188c6119c3404aa38d120f04341469788da1a5a46cc8d903652a7e1f88b668bd3118c2f487f68d7f062435f48d9881e236254ec04105711d9e2fe876695370c8c17b4a93818a1f721b4c5d906d11dc644f8208855f109421082af0ee12a2e0a883f694f71f8c5154a759002111a381c4630e051a5e00c80130d2d296e05182068e07119c2328702910b00640d9469785160a0444246958d2e1a541e086a08d2f0f0c1df869694b300e40344a4b812e0762523c4bf0e9529160f981d48fbb1f742be4a43802601a245ac1d503b200e445a4a3f864625dc17a4a3d86460bd2195c28706560bd251dc40b146f133c25a4a3588a21be23a3c5ad097a1d1a517c22f0ea5289603f80e0943b027402b49f98182082a4f9c0c5041527c65c284d693d7088c4104507898608dc28348cd881212fc2fe88cc93af0cdc17d4961865e25824bbc28b0502107a4b0c1b500320bea484c13f153523de1cc80ce91d7031431e48e981c20e12106c20d0c050d6e1ad84b491cb12bc1c248e18082065a46ec013032d187e30f84d691b305d421147538ea628aa468c137010118d60628634919b180c26948c58fa606d245fc4bd0e9521ce5b784d88c1b021c30645af811e21ca031c4f50b5d00a601480628b67023c2d948bb803e2e020bec17d0341222e0a1888a8faf149c3eb48b9846e29c22ebc1490bad22d604b806887fb04f41fe489b810a226a1d6c14307591ff628d87fc916310d429b4733802a003c0cb419b8372066a29bc7330a6d22be1f18754915700f406946d385320a5c369479b803e1e6a1d6c0bd0759229e07b856481230244384435386a60eca06ac14301a9228e0bd81b28f3702143cd8048913f197c0c4866c912b004c0654891899e1102406c4351019223e1e5836e8a630ef41a7836487ef14c41fb488b875e047a443c49f09360e12442c191084517e60ab8125014e17e2440c51b09fd21f60928b9a90ef04a40ab487582660362439c1bf00bd21c616c88bc90db009c043806090d310040b04563804e021c2b14865895e0dba431c1e103ce24221ebc4cf0709018e0df806284cf0f5c2ab856e84c3099c130421183de084242fc1ad1451216e2698a750415215e04681e110a7161455f853f00020122428c1e7160d213e30f8b668b1f062c0fd85330b1d1eee3dd83ea909703d42254367877a0d9a224c40b084108362cc820c888b112425284449093007c54a484393ee06ec4ff441b880e106c26c483f86a20f2c3bf483d82060db41ce450984661422178c27905e1158e030856301911cce00580030e6520de290859c906711b420f482f8a7e2b2c160455d8aba0822415c59303f5209e07288f69047208c07480eb12b5208e4b080e712ed148e29189f113d610a44f945238a4628742158a1e8a4710b421a8a248a2f132429143f58aee0fd2262c4c50a2d205e00582c88b5f13e42d7481383c214aa29bc537033920360f7819c8cfb146c33e480980fa201e2878486900702a408a43ad875a047a400ca79033d02ae09580ab01ca17d2351c637018a1a8a20dc6030b16106a3fec481099614423fcc03100b11fde203841a8fbb125c3ee47f586ae0ec415e83848fe3102c20f429f853e0aac00d47ef9202277416a89de8fdb27544f0845f13cd148e29184dc8fd729a41044519899614622cec4c909b915f6105857d0c16135a2aec55d0b391fa611d8a2e8fcf166c10447e38c0616641044367869e0d9a3f0c1ad05da27e44c8820f13ad1f761b385d9841615f42ec4737803e01222d7c72503b515c62b885ae8c4b0c5c39b453d898214f229dc53b0c4914f610a84d70a7a182a3edc35707691f6600f804b16fe226a3ebc22b040209c22b9c57306c91b8627e82708dab1bac37082950da91f4e0c0818309691f460b981a08f9b027c13282068f930bd417d87c587921d523e1c3190b091f060f6813516211ef604f87b7827602023dac03300a9187e30f86008bd317a426947b396de28aa3d8c3330a211cbe39782c68f5f0e9c17847ab807a03423d4c43f034114c62bb85308f43029c055891c8f3715042a6805e8133026408380548f330c7c21482c2857b0cac15e4797828209023cac387071e0ad206ac0b10231033e06a800f019d1e361478364857b0a1c16742b38566004c15e45738ae614c23c4c3d307760fca3c2c35306dd1dfe156836e8ef7) (q (ReplayFast.packedGroup 6 0x7340e4881903b6123c0e08175107607ac13e882d063e097a13ec1cd039209f440c42db839a072440c81db040601c403981751692097c13ec3250eda1ef409b8825044a1f5212fc829091e20ec41c849b09de20b413a87990852172c2aa872d08fe144441a850504be20920edc20103b6022c04287f316e61daa108c03f01a5076e247849d093611c4108844308822a1c56e883b09f2076c40c8b8104f908460ba848f04221f440d08a27107220ec00c881905b61aac41684290db50b6e247883b067e28f413ec45f106108460e08175091e080413e8b73038a018c10886ab0d8a213436d4211891e05d40e0827d038a08045b98063036e0d1419f833905ea2c9c09082db118e23b43c788df10aa009417f831b04210b6e16d82dd10990b6e25d86ed0dee0d94372427d897212ec41c883b102a20a421586f90db61bb419f82990dc907060ba848f0972127424d84bb04fa0acc16d844103820684470883b105a20540f788b0838312e425d80110381170e0f78b3684fb05d423881b705fa0cfc1878b89038a1dbc00f889b0a9e2a8402640bf896e080410d827d001e080c2f68b27017e02143be833700d102fe05f80af0f7209f4100820309721ccc41085ed164e1f7c3ff80e9014a170c3e947df867605922f6c0bf097617b407180ce8bdb01fc13e8015017e02bc25c8733104202c43ef815f0f7a1ffc04587b9014a17b43e9415f8f72224c0cf820f108902fe0af80bf0c51057e13e8201096e02fc11188590406039c07587b902be1ffa06dc201096e088c0ba88a501b6039c07587b90ffe037609c816681b712e43218641082e0b8c44b40bf84fa010c25084b7093e080406e80db017e04dc10d810c8fa705d43e940dd8936127c3b6872101ba0e1242cc4b704461e7213ec2031686003c13e484d909a10ac21688d6909b2164214884c968708042acc4b704361d12029c053170905d610081750ab22d0a5c4c4b909f212ec0ed806315392d0e25b821b0d8a226444b82d714fe1d122acc17505a2127424d84b70402123c10d889716862904008855882eb08040ba82d90d892e1e16c88a482eb080436284b704020b4c10d889902ea1d125c2c4b704461d125c0c30906551b1625b86c480c70064009806282eb0b44101805708e213e453e817503b6004c24e849b091e1aac56e844296ff00ec5a146398c7203143524b7b96f618a25bec3bf0ccd2dee33581510cc12dde29084c916eb13745b8c39904312dbe08582848d7f1afc3674b6d8136042c02d4b6b813600d402b4199857200640cc4a3786a228da4f4ca2b14d628a22acc19f0885115600f845513d215642a44b69937203a44ce4b61961a2cf248ac42d1229210e421894e898f102c2638447150e11225afc921082e24b25aec0f901c12d6e1ab83b6855f11cc157486588e6107a044c3cb055a21940444b2f84662cbc56f4b5996fe226a5abc4c116451b1610d88a48c0f010430382b8832f1b1437a4175897200cc0cb8175032613e427a8a7d09560762234c24516790b2e23482ca96ab05b40f0819c96a309140274b4f812e2d26187873a968b04c45cd467d87ce19f25a1c4b909761702522c0c50d4d0eae1178a2904a2069c522428985120eac17d473f8e7e035606a83b08597062416544818a3611b42404a6f899a0fa428143d989da13a40ea83d890030dcc40041f983f22ec2511c4bb09c20f1c27f405f804e021c02f846b10d9286611d822693df11cc21249ed861200dc03648b1863e22c24f4c0850099264e4c989ed143210d45114993932627a421489ee932710b42158a1a92cb004c02b46c98d921bea4b0c03302f11f4e011804a8b271f4c0d941f98b2607e24a4c1ed03d225922b5c01f0095133e0078017056d0a1604e8284858714e4161800b801614aa24ac68f0d6a054431e41ff88e207fa20ec3c7115d0b2e591849508390666020819885570b2c267840b154e2aec1558b45088d0bce19682f28abb264c0de89488a7708ac100855c891b130c29d8a70891304dc050881e84bf04ec12f41c78ad625840e3849f09ee0eca0e3c48d09120cbc4b081b5036200640e38a6f05e92d0601080a901160454580804a967f04cc5cd4b3d862e09e41604b3b8152048c08a4b39827203c40b04b3185d202741fc859a965f2cac2da4353878e0d4a52bc47114ad2cb61178228965716ac1144b1f821e2d4a58ec35707c60e12440c4710a4e080424942a985521fc22d7c0270b5d21f6072887c8fef137c440477788c61fda044c4730eed00a6044802883af021c0eb4823878a208a479c47511e52c6e2c385450092000c0ce4b1986820bd22c1c03100a912063fe84810b061462309c6130a312c5e01f82b4962712140404b0f847e0202585c3d314e12c1e01a8058960b0b342418890854b1034152841e96071094210840d05692c0656c854095fb10f425a4afb86460d2a57cc2f900f123ce207818d0841209e117870e90470f743aa43a9904623e441388f283230fec0c883a886b7133c1ad43f788d60f041fb47bb846608a21ecc3fb0f760f6234bc69705e9176603d85d895ef010420f41918362197c0dd83ea82ef12c40bb819095eb04fc05b80e095e3050408f4aed802a1d0a00dc28100352b9610081dc8f7706c43dd4ae395ea01e21d2c5ab0bfa0e94114433186620b3a3bdc4c30ef5) (ReplayFast.packedGroup 6 0x16e0f7814b126d015e19787c8808f03cc0b34003808e249c00188f105d20d92023c935000623c4018891f008e248c09081e1011e015c16882df125e10b414482c280af011c49181e1126a000c478812100fe01ec53f805b00ae05644968b5f01c6004c490816d15621b64169892f01ee28e448d842707020672028cb6f1251007652885a6800724d402389230006022c48f8139027605f2001c01d008e248c0908003125e10b416b82c303da24ac1128109156a0142001c0471246000c112892b041e0dec48d42258276051448f80e91235000e1708931008e248c1128933003a04842c28937087a206c5d88049125a24840018a41084e14ac40981e7124e2e0c492443d808e248c090853f02961f0a170c2dd05c1052e0f0814a85c30a1c023892300fe1d8c3b082bd14aa109c03b892d004a0b64026853f14be21444928a5d06ae231203bc3050655007603f822512660c7418c892f12620a1c00e82d105b224b41828b190bb10076039822512660c7449780770a7e0c644988287009a007401282dd125a0c143ca85d8844b011c11289228513011c491831d126608960a3814902fb05f448d407794be01dc0238923044a109c428819d16122492112cae1008e248c144892b044a24cc0a382c7841e246a144c13b028a050448f891b0f42169a112c319126207e616e82bc839b023c046891f006223c2084c121028a05040fc891a808f011c0e688f0808f04243b18761044a011c49b81a3087a2002112c17b021204e448f808b028e24cc0a2892b024201242a38aa115d6067c56e8173124a24840cd8379124e0c84247893682f7008c12f4109839a246c084819f123e04ec4958137123a05ec0bfc22512490426478808b01d2067c0b989210046012429f8ae1021204840bf41f98f4203620e6c19f00f60b820bfc0d902821e82023c93503b611e40e68923008e246c0cf81a302fe0dec44841cd824207e448d8139123e022c0e682d706f624ba0fcc0e9123e04ec0bec20f1255011e074891f027624ac09e89330a0a0c8423c8289008e24d428a817d03f217c458682c70dbe0b744974289827624ac0f8813d1266141419081210abe156c23f8427034507e609d892b03e204f44998505064211fc0bec7630ec2109c21481a102fa24bc0bf8164821324d4084893711e2022c495812100fe1d8c3b08a871242008c0d1819f15ba0124213843d087e24945508a79125e0de4312831d12620a2449941eb91e224ac12681e301162a1c49081f9036e06e44518924821323c40458109123a050c0f5893306422a1c2dd89208297123c493410983d604844788109125e10a418f87908213053406b810f02961d8c3b08109033d07ae0f585588b0b07bc215852b0b0a000c5d3458783be028c493455995ba24922aac2df12ca28e2299c1db126d144607180e901c2246a22fc1df0372171c0fc44418142247a1fec42b12690e062c38a5101b2083c3d0892b02820202003c0070339026e04d808086ff049c0f1858486f307a458840f181e224a21b2cb6d12510bbe216893485b709944944099801e026213ec1b903f5093e127805684bf2a1c490423981ee0afa101c3051551076e18f8321125e05c61ba893282d707842958a9702d605c40db81b31249073621585c2839303e449441c5838a247c17780f1016e2474097812d126624ac12d85e713ae0f7c0b141c5824624740e0c0f915e9062e33e808082eb08bc386416586f20dc425a410986fe0e0453c40fb845e191206ec23b104d034e06981bd03722502069c93b037625fa05fc8eb0cb1018e28d8a6e805f0804031802f017e2e14398810900c61d1405fc20101ba00bc3ff8031820e0a12017c063017e12ec1008559006200ba029c2750f3100be10084b704361e740db802f0efa018c2ac805302be1ee2029c1d70a9e2bbc43e402f8402018c2ac8203005e03ec02940318062034a0afc0f70509037625b810b0445018e0318201096e086a031c0630406080406e823902721f7a06ec0dd00c6080c100840102ea0594331813b067e057c008806881b72b845cd406381ba018c05f84bb0402062c56080da8317038c3ff808b00c603740e4886102de008c10181b700921504299818b038a07041878896838b1cec44b81c1882e229206ec0630976080406e80e3019e036e06d885881bb05d425b8201036e086c45d877c80c707040e681c500c612e425d847101ba2e24020833f057503760e081db02ea09f406e848f0f260c84396878a81bb05d413e8073040202fc0ed81cd01ba07040e28063036e1f6417e825f091e0ff416d88e30642236a16dc31b05fe232213ec1c1039a071403181db09ee127c101827d05b61e1c19182fb010204dc09e83b285b7123c3c981c508be1dd213ec201017e076c0e680dd036e021413e87d881bb12dc25d80e304461eac42c80e701ba1ee213ec1c1039a0714031820105fa09f43ba8781091e00943c78793147a07ac3c3827705b6038c025853f159616143cc81210eda1e0a16dc4b704461df213ec2fd038207340e2806303b602fc101820104be09f417f8867091e117c464427d803e21bc24788e303d609f4071804b0a7e16140908165068a198a13ec4b70446227212fc4f7093e0bd455e82f900fe04641d941cd83821dbc0ba8201039a038c0db88ba839b12dc4f541c185b6))))) (q (q (q (ReplayFast.packedGroup 6 0x16e115852700b506660208198858f2da448542c3810a2122127c09d049d049e0948127109d074e0da81d2839310042df40d38392034c49f42af86d6033a144c9b7131203a4480425b891a188c31385990b56160412d820a84bf0f3c1f78755021e2cba12dcadf01561eea124c7e30ed109061df874a844b2dc410d420f85ce0aca0f5c0eb1681076e0628684839b0f5454f4063961e018c589419d854e27ba08cc119023a050c1d8419b8336067437141c980ba034c4be81bf1315071600a8019144a0abc15c419d8daa066c14986d883371b4c36a417d86b2135a0bdc2410a0505c6117823b0e0905ae18c87ae82cf11842b8822681ab03543ed412b812603ee01b806881e3133428940b782021fe2019c03300b1027e00b889480eb031434f405b840209aa028c13702c1007623a84228017023c0be4007847603ea001c30900da004c51e40018006248c00080b70b0e1562001c05b000302dc050800b00a202dc00e8931123e027c497812b123623c40018923000214fc5708a5f068e0af421380070b4d0076095891b00a20c6c18c80748003247c00189230256246c02888f101d202dc005809f125e020c0248167000224b45208427003a2c6a001c25f0256246c02888f101d203c449380b70106000c5d8854715d605ac492819b08be24aa0b5c54715d603c449380b7010607ec0db88a2813f04ac48d80b700a20c7c18e80a100eb24dc03a89328017002c095891b00a223c404f80e301d224a42f2891e813f05c404f8923016e020c02888f102f62a5204fc12b123602dc02888f1013e03a4220409f8256246c05b816b013d05c605b812b123605ae0928440813f027c493812b1236014442b88f0813f04ac48d80b7013e247c092808300a2214c47840f1814602da005c12b123624ac005820f1245002e02888f102f604ac48d892b0262014447880b70106002c00180f11529059e02888f1004a02dc041805111e2002c001804901e30284078412b8016000c0e480e0816f000c40f8931025602dc497412b80061c4a05bc003016e2d2c49940b7926a02dc02888f100060204194893708520794408812b125102de49380b7126904ae0e28133123503c6288891e816f014447880b7084e04ac49181710fa203c44908023064a24bc21482d7126e0134197853f02d624c2095c0b7000610ac21689370bb624ba05bc0b7126e000c095819d124504ae0e680b7126e0144478800b00060204166892f05ae0c8c4988279025617342a48a871242008c0f5804f1572059a0e6c00303b6248c0b887d1124203c40e681eb80a223c416b8023062a1cba0edc0b7126e000c0cec08103de01444788003062a03c40ce81cd8eda24ba0cec2d70a6d03c602888f101e2059a05bc003016d05fe04e855482fb0794588417180062a32078c08b01e2247a0b3c1cd124e000c0b387211265059e0b3891b039a249c001876d125e05c416b85c90b9a29442a488750002013a0b3c08b123e0734493800301c60b6c0b340f181e2002c00180e082e3000c04181cd124e2d3449b876d010224bc191812b04f224c20b5cacb167904ae16b8798821304a43e140b781462d3203ac0030e42247c49380751246076c47880e903d501d6001820f1256143c124400b802e01d4497812b123a002c18a831d062e24cc49883af05f5002e005893302d602dc48d80030e5a0c9c48f8081024a027447880e9016e246c08480a5157d05ae00180831695002e0058923016e01d41e7812b123a02f400a83d70341002e05b891b041e24ac00589270256247449482590f2d002e0e680b7123604cc03a892f02120bbc005412b80ea24bc05b891b021204ac0be8923033a249c0bf81cd084e05ac499831d0017157c2e6800b059105ae0b5893702e224ac0edc50f000609220cec003151a05ac194893682ff05ac49b8329016e246c001816b126e249c0be8923041e24ac403893301020734095810902fe157c2ab801715ae14041ed839f074e0b820bfc0b7123605f4491820f125605ac49b8075125e000c18a831d01022024499417182fa248c05b82c682d705f449180b71236000c0b581cd124e083c495861d125105ae03a892f063e05f44918435016e246c095810916c6157c55685cd02fd01d605b891b02e205f4491800300ea1db44934075839a01d40ce842702d501d603a88f1062a000c04e808080eb02dc48d8015000601d407481db1252247c49b87a91246083c495825b048101d60398075033a109c05b891b0212029406c8a511636248c21f8532833b005c19282dd059d05c6099817082ff205c40640b780060a24040844102fe24dc0ce80b7123a048c161800305120204041817d1246042400a8224858705fc49b817d07fa248a112c8ef044905fe161800302fe092449542c380060a24040808302fe24ac05b891d0176042400b85010a1e24cc09782c312620c641d385950aa60f6a144c28915fe249418a807d02fe24ac0be8923016e247408483250c1e0c9c4978937126610d409788ee851305f405b80bb05120c9c19183b7123a0c8c498832712660e9c1928937088a248c192892f086a1bba170c2fb12610b0e17d82f507920eca144c00301062d32112c1b5124905fe05b891d002a06d40bf419d817202dc190831f126629844974109821205f600a819e829710e457e41099246) (ReplayFast.packedGroup 6 0x8ac072868509fa08ac02a80e5000e0d4406084c115561d2c23184650d0a1a2c3bf868281cb13041178a2b0ea614f430186010c1621f42d585a30b0215b4514821304a22bac0f3808f04fa29ea063cae110f902fe5a781d280eb01d420f40ab813a0d140ac40758eba063c212405587260152032c0850e6d01561f6800707220e3c1c3805500ca140405584bd09ae01d4301860b0c6618c431681190b56174c2c083670a62031c119824905ce2de40898291011e0442055c6ad01aa0d9c3534075897a135c30185ab0b3208cc10580ab08c2089c03a83a1074a116445f406587220e3c02a8387000e13cc05f86a90d4e18c426683df0a0608b40a7806509ae182c2c0825301ca14f2032c4bf00c9053e2be84bf0ffa1a9205fc0bf0d5a18cc061c4c1018a15f205fc36701aa0ef41f687dd11d6031c06280c3099a0f7c281862d045a02fc301860b0b32174c2c082090a62094c1288291011e16ac088c229044e04440b78616817f29dc032c7fd0c7101561c38391000e08ac34386850d1a18ac1de8a92800f08ac05f8065000e0e1c02a814f0d1e1a3431581db13f1053e1c9800680ab001c1c983871046043c115806500aa053c08c80c501561aa20a7c15300a90466055863c80ab02fc003838707260e3c411822b00ca015435e40d5948a18ea02ac0cf0486087411d863b12d21bcc4ce820d01ce0ffc04c890a800f02fc1158065000e0d5c27e811907660f3c02a80d50d7a019427d86b50d1e1aa41df82410a5e1f9c4398a47092e188c0c286bb0ae611240a740d580aa13f41ab811907660f3c05f822b00ca001c06a838d071212541ab86b50d1e18f43498a8b0d3a05ec060836f107e0a3c35b8453083505ee10583f50b3d054e260857c81ab019435e4055823202fc11580d50d1a13f41ab83b3079e0e7c02a414f882e110208cc22b021e02fc003806502321acc06a870b165a29ac515411980ca0e7c27e8119029e1a3435e825f00a9053e26084d70c0616ac5a98b2d0d1d046630885a90f662d4c596870e80cb13f42798064817f08ac27e84f3099202fc1f1817b115d02fe0038357045613f427984fb07160e641c88667029e02fc1df86b50c6a046410585970b3228b42d485b50f762de408781f307660f3c5b2850a829f13945278581018a23ac3158b7b15bd046611980bf8d0a0efc34440ab8e8e1eea003c22b09fa13cc003806587c6088c457400780ca08bc0db822b000e019412184fd088a0e7c08c814d01560fb441183dd07220e4c087821d019e08a4106899d141225a405f812504ce01cc0e840ab800e02ac350800700ca046405586a902a218c41cc80d50d4d02ae08c822b09c60e7c0a7849507321af43ee853d145602ac170414f823201941ab839f09fa08640a88153029e07bc114810f07660f3c02a41ef836e01940e8c5ab0b6a15fc31385ad0b2229a43bd8a670a0e082c1288b9b03de074210cc39f00aa0f3c0948755021e2cb42d6857f14d21644313820b0ef6141c072832104cd046603284e306ae0e7c27e82530b6a16e42d585770452043c41183b3079e0fcc02a86b481ab130c11d84fd0c3e135c1e786030eaa16ac58f406584560d5c27e806501aa0e4408c40d589fa001c06a822b048611140b1868f045608ec0678219041a18aa06ac39901aa0466115868c81ab08ac27e835700cb130426b86030c021a3c2d58a2d04762d4c21e8a7080ab08bc12d88b8800f0e2c115821b045613cc145824300aa0e2427e800700ca038c1c3844502c60b1c3fc820c80cb118c0ba400781aa119402a838d09fa08ac279828b056e090c1ab8007023216c44e6830b137201944ce86f3015e18841d9430b82c61abc411406587121fe448581b701162ec429f854115c215342d3889b014a253403280ca82330d7c1ab888f070e1114185816302310ade1af83570e7e0ed4366888f071a1bcc0b182bf07520c3c08c428b87c61074111c4cd02f7140c0a0817a841b25a44dc80e513390466121800712d226e44ce894d014e158a06ac389071601542328357045613f421c8387071a058c06a836f01821a6c08c89f9092a1c4422989c50832083208cc6550e0e1c74145871881ab08ac02a84fd01aa0e1c1c6816308ca0e2c222836d05020adc01a822308f103561ab80d50232133c1b74055871a08ac2328331055a0e2c21c8055079e1a7434d861f04661a0a02ac4fd07b608ac1c3816306620db42228389055a0ac41c58465043a2adc03e805508f30ea4317433189fa0e241c5835706de0e1c1c68445013e08ac0b184fd09f6107c252840b04461fe43fa833107c6090c5bd89bb137a23e44dc82d502e1016602c83a888c308cc30f445f845613242798b74888b0ddc37987548883142435b4175847605d221ec10f0ee510e61ab83e3083a13341ed86f306560e121f3c3e70f61046608c83b4884708ec538435982460d62145c15105cd07ae09181ea80af0a2c02b43fd897628da178c31705e10dae16e836a808f04e402342a187960a820c8cad303210fbe042856a83ff08040ff43b188e20ec21edc3c70eb102de17480b687af133433e43d589062c621d8c22b15c90e062298a3486d70c940e4426784ce2e6a1b2c03d14e50d66043815685f706ec57342ef85ba100c41185fe80a70b4c02942e795be16dc3b442e19656180a16dc2ad154d)) (q (ReplayFast.packedGroup 6 0x137c1dd8ab3036a212c07a83a307d629742758171088e10b410081ad0e010eee0098a1d09da138426f84e709d2005c00c8493036a0fac36f86d7035a08ec36083a303b22a245788619155e16921dcc013143a0e0a1dac375098d059e11d816683cf11b451f414b8346079c0a543b1862e2c421d5c3ab05a60b6447e43ab93860b5c47d43a18cd2197c3f08664871f05ec15689ee86ff13c437042a193be0c744f1409381260cba0c4c1890c7d027e04f82a086c701fc2434361803223720d3c193034d0b2e089814e858f227c5ab4251800e05b60b68249834e00aa0ffc2c7049102fe23a80be81e3080407841a7800e069c0ff83b1012e018a0ffc1ff02f61c0c1b041ff86c6069e003867316ce180c2d5825103fe069c50c4251800e05ec12886cb05961bf2128cb670c0616643b84207813a2b520bec329090d05ee0bd8667076a05ec103869502fa2ac2103c4c1157605ec003837f040e094442d437f805622fc33983638a3a0f5c1a48b0e82f70e1c0bd83b50f650d860bd887286bb2d640324355837e253a147c525051d0d3e294828e85db19741768656861703e41c2430789be29b217dc4df11890bde051834a85cf1884599850282a31a340a886b2852b0a5417342b786921ed214ac295121a0b5c507429585b20b4c48742498c9209243274293852a1c7c14982970e350a5614a82970e2d07ce1d981f3076d0a3e27082b684ab192c32883d30c99094e17b801705f108be11d863c8417082c4818429120d085601f82b884270c1c57d420b885624520f9c30714790756010801f000102b637382ed0de100ae330800703e600ac071838d04160d040ea867b0cfe130426986010b46180c056835c83ab130426986030b56217a056c5ab045e2cb451781230b56130459681d5042a02b41a785f4841b29f4480420b800e07cc330846f02261304269860b0b02180c2d5816d075507ce01583930982001c0f98695076a13520f9c38d0055075626089e908b217f2044c40b07f900ae147800705f600ac26084d30c0616641c3862913e6199a015c4c109a6180c01584d116f60e742cc82090416061406080890cd619941fb865e805700ac0b6c18516ad00ae268839d08da104410681630982134c30585810c061664268822116f6044c4da81b70982082c12a8253005607cc0f181d503ba2b742b289b711f205b4109858e841b130426986030b32082c06080891546083434142fb871e001c268822102c62dec4e0428f89821344110800709a6180c2cc8241051e0aae351820a851f0e1c0b1830b13810906003828f000e130426986030b161ddc231859904810a3e33384631456180426082ab0e9509461b188cc848321cc1dc8a7b051e105412841ef848207ba157c08505f50a8e20682a285430d5415040fd81fa0aba1aec3bf09a9071600881c48673023c1bf430b8d1618dc0a886b085cf284c48882d514210b1e14b82950ca50aae20385e906c21262103c2c70d49001e1738389000d045e1f485e0800f0b9c1a3800706720b9a078c22b08e20c2c0ff4007840e11c417380070776184c1a2806301e208b41ae82ab022e0ef45bd8752822f01d43fb833f002e0bd408b83cc86bb146c2388b271626124a0f3c4a103cd0aae1cb82e6840f0b9c1c482e705560eec1d0834708da146c26680f1040e124c30782e305ba175c4728832822f0d741f28117076d03c628d8a6f162603c21d0c2e707760cc61a3806285570b9c1a282ab06621c0c1d08b7d0f650eee1738345077619ca1dec6cf089a1b421ddc2e7067e05ec45f83b588ca19921d0cac90de905ee0bd866485570b9c155865f159e19b21a6c34d16fa1ba2198c33f05cf198c19882e682fb0a3c0be4093812607621b3ca4b15a9053e23b814e869b0efc335433184da2aec0c28a7a865f0c2c0ea426d8cda114c331415d8a4e09ac136815d0bc5097607e810304d9095e12b825c817f23cc05f8424861729640ec4177896205da019c033160e1092151c2a3106505de0bb842085cf114433742e186860cdc04042c787861a6215bc3c509fd065600c801303290a7e2938329091e0d1c468826e84830e0412083810db10a662f1849285231bcc5ad419190960642145c339068e020213ec02f158909c625e83bb07a60fc2114cb0b0f1208b40a6853a821f08ec51685a914e20f3c114810f06a5099e266874e84bf250c4c081bd1319096e5788a6f023d09461a68766849b05141c2406387ae018a124c2990c8d090622686da82fb14b430285d502f908ce57a87f4844f09d414d4223878e1e1210ec31109fd086623b81dc80df01bc0254213811602344f8420d88ca21ca0f7c6dd0df6113c37f41e78962129c25684b314e905ce20781730841018e0318b0f01e1076e27784f904e1074e15c82b508e611220e8c1d113460c644d241d1863a0c5c4d4418f933a09344ca417b878219aa0b7cb3b160204720acc32f05e9054e046882b0e29053e25d861a8287051409c867915890476010808b1745046616a8615004a2d4203ac47500ea23cc14f411388be001c33840bd823a046c48480bd002e01fc16783848223050c08d40e5899a09fc1f382ce800f001c0a9405580522bcc58a401d827629ba003c055000e08ac0728aab09820444343834f14f61ecc3b384d7030a104c20286030d16174c3c6801c8223) (q (ReplayFast.packedGroup 6 0x9c00f806510fa17e42b38aef14a20fb42a685610af621b406482fd05fe0d7c4ee803505ca0ad42cd827313c605c400640b381f6153c57780e7016626ba073c01f0bba057c4c440b38012259c059837701b321f44c440b38012259c00f806513c604a45cd8989027e207a01fc32300ca036401f890105d22cc41a589e301ce02ca01fc0d913be022c077853f0a8a2b2c2a1801f00ca03d44ee89e500a6279c24782f313b2207c076803e81eb0c8c00f806505020b8c0c3834b13c60fb443b40ef811600244b3802113be007c041804a81b3277c0048967003e26bc054812301b22404010808b01ea15ec2bc8aa115b2012c08a80ef0fdd03d64ef80d91202022c0048967004226bc0918323003e01940ab83ed06960b44171804b13ba14fc5658ae101ea177430a8989028e0a8206cc9af064601941748b310696278c06c8709129503ee004896705fa0c24436894a81eb019440f40ef873e28ca076c08f0b11039e1f680e7080226da073c00912ce007c0328129010e055c2bd881f15de04fc5cd898881b300244b38027063a0fb400f80a9025e10044db808706b218342fb8579036e2b6408a839f03560be444289d4815f2cfc4c4409f874e200a01fc14113b50026004839300f900a61f780850ce9002606c806500120c2407d4009801202dc4804009929600a405889af00120b4400f83ef0a7e2b84057809e805300fc4ee8009005222ac4f282d11296272c20b833f0492115206cc9e1007e2774004801f016e0b7448089df062e0462059c0911295013e480801f009d00fe1718008804b2d3c4a54009801200a447b401580ca0bf417f85d9103e2782004c01513ba00a41ce8169020203b44db89011312009400482410d210096014839d0202240400a815480130094045801f00ca012c29f854115962b8429a85a700120a7417e85ff0b36277c1508614802b00540148210802b02bc4c480b1135e007c2ee85670a9a00a453282fd002a277c01f839d02d204044db890101160c3c59a894a807f007c03283990b0624044f282d70c81005601f8029108a211c2e08211002a02cc06c840b06b5036615e85ef036a1fb204fc5dd131100a600f806500520db404f83890bfe0d2c2cd89e307b602dc3f7838d07ae0952065cb3d13bd027e014806506460e241a5405b837e0d72014c2fd06be01941b6838d00520db41e5846f02c2058c07f81370276016c1a9809f151e0c4a014c9dd016e240401489b6814709e418b882f07dd00a6084808b004a007c025853f0a822b8429a82270536277c004837b0b4e262200fc0a31296032c4808085003e26dc07180650802058407f81210276276c01482d105ba0b8c4ef82a113ba09d41608b0d162207c40f189e7091e2762014c0cb1202007c4db806501c610040b081391312039c4b3813b02c6028c4a58845108e176417e846f00b603f413189d901de226c01481bb01b2272a077c01f136e0194071840102c221140b188470196240409c898901ce259c07e85d908de098c4ec80cf06da27742a78aa10e2a2792065c0e30509028e00f89b701c60194434810512022d3c4ee801f136e038c4238121026e04f409d8139135e278c4ed898901ce259c0e7812b13b20bf4184808d03c6278413b831911aa05aa03ec387019d00de1bd89de803f038c00f82851201007e01b894b0086053418f89e3025203ac4b38289015e022c0718b9115ea0dec4ef82a1074601f44d789db003e278c07a861513c22c341bc8b1113aa078c0f889d9038e279a01bc043029a03ac4b38037051202bc07180ca80fb2a144ee4065812e02744a58901054e019417589e7013a240405089b7012e252c05189d9108a211c03e82d102b2259c05280ef02ab2774084c2d913c903be1b68a4104fe00fc21d843703a60dc418040a59202277c041c2d713c901f605089b705e6029403e89e101060c0a03ec0a313b2025c4a580a1136e027448082eb13ce0bcc0ac8967014a0b742a0854d00fa21144238287057a29541b886c301660d940774083814226dc1798083054e15142a1853f0212055405189d9054e02744808097129607d43cd41598a8215342d781d7055e272c0db80d994c62752052c9df0a7e2b8415382eb13ce056418b82a113c20ddc4c485dd01b226bc052888a82b314fc56582c10c2a2cf413989dd13c20c140ac42a7813a028403d82a687472a143f7431f86ee0a22181c37513c50c0605a836481df03bc4e542eb814226dc17582f3825204944f1837713110bae17589df063e028c4ec81e5013a240404b894b003e0284041807b152a0a9e07182a685d7028c4ec81e5013a240404b894b003e02844db808306ea0dec4f18289064204a454a42a7936e240414480eb0bbe259a121c173033d08ce3d387a509fd07de073835c838712a423a841f054e0c3c27681c316d62b420e1c305032106a6351824101a9061e1d782f282e3154418083030632021c0eb859502aa061c0d481f7038503d613b82ff02d6152c0304079879208cc3e2401b83261b2441c40178026005c00c84df09c2033450e80f5033e0f8400d80790896212c1218a89165206d457883fb0496218c1ec8a83036e2c8430c87b70cee116c5748b2506322a6200dc013002e0064175801b09d610cc169838281eb004c50e81a50026287400c83b9033e0f8427084a90946) (ReplayFast.packedGroup 6 0x44c23882011496018a029c21f09be044c029851f029e13341a884bb00b30bec238820101261f5a029c387099a0e2408983510442058c0528af50166014c238851b015a288c058825300b202aa059c00f015b044c238851b1446096a054c11308e20f5c05440a589760d4420e8387099a044c05283cb060d029605281630442094c05689be815f2e4c0ee40ab8442058c01582ed014a26fa054cb2703b902960a8863a81470f8c1488b1c813f103414640998f3a1e7c27f4091827a292201dc2b3057200ec10c400b82520c840054083818a199a01bc3ab006d01f6185839c80e3008c54a406f822202f200bc4e1002e2be2032c17d0925018629381b500a1014e28d84df05950146115820106cd013e46982d5118d00de4e389c505aa23fa018c341097211b4018828f0d9a044c19d8696806b00d418c8321143500d650b831b143d00c61c88035068202b42368341147e00d41c98031006e0e1c06780d511e900de2368341147e00d41c98401006e0e1c06780d512c500de1a08345072600d401b846d147e18ec07580e90d220b5c1c380cf12d60dec4ae4037880211b41a08a3f006e27240188917006a0e4c31d80eb00fa25b201bc341015a00d601a8401072600ac10f87d6806b0cec0158349006a2c3c28e4035806a2a941a0817b030a001c5914035870e11b42058035154e0d040bd8345150100d657b842080630d141a0846d097200c40558421156212a425884a5006a0e6c1344031868a0adc15f8ab0805b11ac2964029897228ea012cac70df9007e0c48642802b1fc422484c7008217ea006c40908f6119c0d6816680130094480800d13ba042400a89e30012259c01289010042007c0578a510a8a013a00ac375003d003600f800d136e00544f0800912ce0194192802913122d244a5837506d6278c17e8133015e039c2b389af15b2027a014c37b003d00960068031136d007e00689b7080200344db801f027201940798160803f00a40128989002a27844ef8037167a007c2b385d105e20e7c01689e3074e26bc00689b7026e0b4404c811e805b00344db8065027a2924016404b866a201a016c9df002a278413c83171312009401b82c9003e159c2e8840905e2279c2188457005a056c4d7402d802a278400689b7027a1744178839f0235007e4c4800912ce029c00f88750bba2d144f189af13b6019430c8015108a00b201bc00912ce029c00a801f00ca21142e48a5110ea17745a289e3135e276c30c802d8fda0eb45a3850d05f500a64c489df002a27840048967003e240401080a500522cf2012c00912ce262400a89e113be0c5c00f82fd004a277417f894b012224043f7802d0c2a00a62e485cd14a215240378b9a804b277c00689b7169e252c012847d1201009600a89e1003e020c051400d805204a400a89e10012259c00f802513ba00b4006803705a20ba416e890113be022c0258aa1076100de01289dd002a27840048967006e252c17f886d0a9a018201bc00d004a00a4094801513c200244b3803713be01441d8807115de014c3f74037801a00544f08029063204a40578a51006e1652038c00d005204a400a89e100a22d841d84061801a00544f08029063204a40288b8c80a7229c06c403781160832006c0710012259c01289dd005a00544f0801f001a262401b890106f6277c3f780ee806f00344c4803713b200944ee801513c200244b3848f13ce07c44ed81450eda277c453894b05fe279443685c500a500de03281e303ca276c30789e6801b00544f0802513ba00244b3802910fa00dc480800d129629f40048967014e00544f08319003e0b4416f80f513bd00de528854500e200944ee801f10362792012c00912ce00944c4887d14a2151453f811d120100960128a7f1202279416b8036804b01844d78025027e02a411c8900815300544f0800912ce007c03280210116012c29f8acb01020c9406540258012259c00f8989004a2404010808b009601de063853e804b00544f080c900490186014801513c200244b383a703d62cec4808575057e2bbc07b80d8807f16cc19c858c805300a44f1837513be00fc4ee82d313c900fe4f18327007e0fe4032834b005200544f0837513be0c3c4a58061057e03dc064406181062402014c02913c50146043808b041a252a014c37513be00544f080090052259a01fc37513be00544f0800912ce0b44014c377167a01844c44015802a02a4181401580a2252c00a89b70012259c03b89dd005a007c01f82fd016624043f78028815300544db812900a2252c00489670646021c00f806505ba0dec05789890ace17e42a683ed01f60d2a028c30900a10186529887c80a300544db807713ba00244b3801f00ca00fc16e8403057a17fc1118aa7072607fc351401580ca00544a583090646290c17a401580622404042800912ce01dc4ee802d003e019420080610fde00a417e8015072e014405440618012259c03b89dd005a0dac1ba82fd13c603b403040f590ea15bc2e6861481df11a402540ed8a9e2bbc057c00912ce007c1bd80ae80ef0b8c03b8323060a00fc0e489b681cf00244b3801f00ca04cc5cd856711a2153443689b6815300244b389af120202a400f806505de1fbc1f7853f012a039c08a839f1535039e032812f025a278c4ed832d0f6d03264c4800d824a00244b380a7010e)))) (q (q (ReplayFast.packedGroup 6 0xf34154848680970804293822b08ea12e427080b100960d1c47981b5065d012e2938475097208ac27080b100620144440805315760d5c0254053831a06d2025c02100a62d1c02583b70646121a029c0530a4e08ac27084b9016214ec01885d90059014e293822b09c212e4058853b068e079c440829f01222d6a010c52700a6099c11f802080a7018c03d8053006212e452b82e10799017e0e1821c80bb0fa41268a6e807b146c013802b099a01b2013c02708da05dc02e84810072146c01884df09721334031807b068e03941708a3f04d229940518041079a05ec33884cd014606c426f8086804f017c02e84810072146c236803109be12e4212841f030a298c5768a83095e129433e803d004e062c03382d1059e0d0c51f807301460f3403b8087898a0e6412b82e7074101de53d867080e700ac036c22509ba19c2013c51b00f629bc00e80630cee00ac11284dd004d019e236841f094a062c1a3866280bf11b42668a7f09be12e4212841f095e258202ec46d02e612040d04039871600e402bc02b0ce101362368421006212ac1034039899a013415682b106a20e2c25c803902f619c2026c46d09be12e42668351009a1684212403d807a00e2026c031009a1214031807b05c20d1c2df835106de0e2c1c68063040a087c1bf404d88da146c1eb8117053100e626f8178805b15a444040278752043431d402180c6024c04b8acd0151006600c81bd037e217200cc81903762072001c021005a123c001400b89de13e413785ea80070df418e831900320dec0db81b1000600e4066800b06e6052a005c0cd063a0c6400c837b004e06dc0d88003007203e4005844709162b6c05c8b5d05ce0d8a005c31d079e0c6400c837b0016009a01cc78310d606ec4414027836e27fc0138a6300060d544e7402793fe06dc4fb88430372009c4e7401986f6281400c800f017202ec1be88cb019a06dc25a81af13f606ec033895080330dec5028019019a0dec50288cb036e0dcc1be81b113f606ec0dc895113a200e45394019803203341bd81b706e60df402681b313f5013600988cb036e06ec0dc895113a201ac04f85f2806b04e42b4402d80420dec010802d036e0f3c190831d006a000c4a989fd037606f45038321063a274c1018a150922288416c804d12ee0652026c31505ea0cfc331402d86420c74066802d036e02f40d9402d86f6235a010c0cd06320c741908315036e00844d689a705ba0a1c0568a5506e2000c10187cf036e2a9c2c9855d0326261a010c021036e0f3c0e88319091e015c4cc4021863a0084016848f132d00b60db802c804307e41e782dd06e2008420080a10426297424483b2804306dc066805d087e10ec213802100be25ea010c021019a06dc02f87ad12e201342c98972809b01cc0db885114be14fc02682d912f201ac49c848f037625d202fc0cd023a002429f8a5f00061d9449e88510b2624fa02ec43708760a1c0db805d0f72256c05a89ed06e20d942c9825e80bb0a1c16e805d07aa123c4ac805f0002025c18485fe80bf06dc0dd81bf12ae298c4aa405d86e210dc21d8287036e27b402e84bb016a0d94247859301a501760db89ed02060b74143805d06562194036805f01a206ca036c5cf0f55017e24780d280bb0c1458b403586f600d202bc057128e01ac4d082dd13560b643314057836e06fc0dd898514c62642016c02d131e298c0018983037e2512016c1b7037606e44a28983004f00e4036400981d60022005c1c100ad0026016800905a201740058129010e04742a2854302ae0fb42a0854d10da0f0417e805f0f36009c162824b036e0b0c0fa8a31012a01dc0628a0305ee0c9450682d7141500b608e85410a9a04a404385450a86055c43683c10f36002402e800b07da0bf429f8ae1062a0f4443e816f005a03043cd8129023a15042a6886d010e15142a1815707820024016831505a2017400583ed05fa0bdc50140c185a20bdc06040098252021c08e85450a86055c004805d001615042a6886d0782017c3cd8027058a092c0168a31012a01dc0db80c594b603064d981c1133501760948087023a15142a181570a82153443683c10f360174016c1bf0fd600b202ec129010e04742a2854302ae15042a6886d0782017c01382c5146208b403b805d0012123c0c78a0105ae0dec4ff405d804e04a4162811d0a821534436805f010e15142a18157078228c4247805c80ef01dc08e405d812a04a408e85410a9a21b417e853f15c2009c162805d063a0c6443e80c5018225ba062c1c113320cac4cb40958252021c08e85450a86055c29f8095004e0b1459d823107a22a52060c37b1361017611a82c2801704a4043811d0a8a150c0ab85410a9a21b41e0805f004e0b14550832100160b0c0f88a30801304a4043811d0a8a150c0ab879b004e0b1402e81b7023a15042a6805f10da0f040fa80c1146207b40f48009114627d2060c24b036e296a02ec129010e047429f8ae1004e1e6c0a680c1152a0c8418e887d00860174086899f05ba18b202ec1b700ba0dec505848f0362210a05ec18303022b6a059c905122610d448c40b187920cf2056c319063a26b415e89a680db0c2403640ab82920202052c4bb0739016611f818a808b0114331405387160d4426684df0226014c015851f029e0e3425d821f00b1014e1c680528127) (q (ReplayFast.packedGroup 6 0x2416c811d0a7e2b845cd87ca801300b400b849b096e12ec24f887f100a00241a0807d073a0dec07181030f7e1e8c43e8a510a8a09ea004c02d100a126c25b84bb093e00bc03e839d0bfe040c04b87a300121e02017c02f006a0c6419588c0806b00b4402802f06f61efc074833b0692005c43f866309ee12e425b849f118e00fc454808102820ecc3f282ef11820e9c0b787a3020618ec229865a805f008c33140058006198c01d80330972126c25b84bb093e00143e3837b00fa00d4467400591ce005c4448663097212ec16b82d9119e230c0168b7f04fe0acc405878b153a0bf40748036800700ec019801709de13d41a382dd05c6124c00188891186239c04687150a8e2bac44380171112183c45981e30b6607f4405824b008d000e00b84f509de124c17182dd068a0d1c168888701ae183c001887f110621ec13a831d05822c34002808b16721fea002c135002e0de40178add10b9000e0468003063a001446388b70c2a04d40f18538800b0c7400288a90c2a091438a4005863a023409a81e30009000e04688bd11a622b438a813503c62a840a98003162100ee01d88a1007a1ffc0208347002e21e427784f505ba124c44c831d0c1e00fc4494041807600cc25c84bb0cc601041a082b3112e0b541bd88988083198c25c84b7097602941bd80df11320b5444b82e1056500f601d8047002e076c01e80f3068a005c0ed80a109f213bc135814502c100f600b81db096e00f420080a4807b005c07981da8077221c16e866300662e1c44382dd0066005c27b84b909f213bc25d84f50f7221e444b8b7f04fe0acc54e877d042a0bf44108099037e07da01bc05b106900d616a83410566230a019c0330eae12dc44380350726087c3a2403585ba1cac25b84bb073a1d1407182dd0266005c3a0802d02061cc4393808f173615b45758aad002e1d0427784f5092600d4213843f0e7207845aa885103f61cd439e81b714c500d63ad84b9096e07ba019c757002e1d0427784b7097613d4019837b0ea20c7401b839d05a20d1c17184930e9a185430785cd0e92078c09a855f011e00d43984037897212ec1a283410cc60acc00fc01f0eb500ce07c8744805f005c09a87c11622078c4204019802e00643bc876f03721dd2016c4b7097610045264029802e02340428778804f010400b84b909f212ec27a819306c21c9415d830f015d009644b830f0ef9008e021804f003f007c4388750803f0b4c16b874c803712e425b80271125005e25c802f032612dc00b88a51042001c3644017805e005c102849d003e2c1404080230242018c25c819309ee13e427784b7097613d412c8265043e038c1c98397069a006c00388390f96203c45b8025032e09745b6823d039a08cc3ad80a701162afa00dc663097200bc0c9849d093612dc25d86c90036123c221819f049e071439a82d91051009e06e824102e9005e017827d096e086c25c819310421b2435f8017048e009411b8892803712e425b801a803f007c013802901360c9c3b688868053057c00f4027803e00bc27b84b909f213bc25b84bb09ea2b14011802700522a440d48098805301fc27c815d029205fc4434027803e12dc085821e804713e425b80df043e050a00fc02f004612dc25c81930976087c41086c9003e090406186ea804700bc25c84b701c6009c125820500c6064c01481ef0eb620e401186c9004a22943e6880f024e0b12014c027034612e40178193096e123c19f81a70d721b2440a8839085620ea013c397097212dc0f786c4803b0d344394017801e00aa009c0830c51003e00b800f0025005e01380138662004a00aca9d0075004e009822b08e2080400a853b047e0b841248acd11690056009851f003a00b2009c0130cc60e0416340138c2611bc28c84cb0492069c566822b08e208045258058801b014401e801308da0ed4006401387320e543318b7700a6148400982590b39004e290859d002a0cdc5bb801508da01440098ae300a612e41308177002e00dc019803d061a08bc14a40178d560b341b88ae30051005623680510026005c355838b0029005e5bb8053097211b4019801704c2136c018838b05060e1457a804a806f0e2c01b4017834a2acc00b403780a211b45bb81770026014c29084b90b3a096401b840b098e2c145718164806f00c4290859d09b601442368177002600cc02984b903461aac02f848f00ae033401b82830bb212d41c28061081e03843a18424806f14845bb846d0346014400986ab00be014c2478523006208142ce84b90066015c06682610426264c18c80450f9a136c12c803d05fa01e4188830d019e020c46c8295006e00044a485bd00de19cc23d895e80c30a0c53288e880bf0144018834d0dda1b1c2338ac280af082c0594053872a11b41c58057002a014a02bc399106e11b412184db00a205dc14284b900a61fc4205844700d60c140c88164801b19cc32f800d0cdd014e028803d08da1484032401380262a0c15282a3160501460078b7680970f340f98977076d00860078b7700ae003e025888100420804293822b08ea12e405f81cb085e13fc007830d05c22a9c1b1400f88ea003c479803100c1012e0078475045608040ec8527006212e402f8050801f0d1c19f80f1004222041948075001e0d1c02582010a4e08ac23a833f006212e4034842f09fe) (ReplayFast.packedGroup 4 0x9443e872910d9002600284b7014a000427b84f909de13d419980b7020e03dc04e80990ffe1ee41a5887d05fa159c2a6886d14fa1df2002c4b9096e12ec1a283410cc622941598897000e0a4a001c01709de13d424940018002000c002849b09de127c02e828a8003000c1a38001064e005c27c84ef072e02ac040813d04de002c00d400380060014331801f001212e425d830f0565002625d84b905660bf400186070e46005c3a084f909ea1cd40ee805503c2077c39c88a30e7900161ba8000800700041ba80030cc612e425d82b30045000e331802305fa000400b84b9096e12ec001888307f20c3c1ce878301c60d740db81bf033220b2001c341096e12ec27a866305ae0e74071800106ee005c2778343060a0c3c0148493111a1f2c46f8619062e22dc0f1813100e2009c41c4001800612ec25c80090076127c24d84b705660d0403e827f153a0c3c2e08011002e13e400a802d107a06cc00c803303aa0e74071837b00520bf4002802f025201241ae853f0eca036c000402f86ba1daa004c03b000600140198009005e12ec25c8341033500be0018663006600ec002800905b200b4407803b000612dc25d839d0206198c019800500120b6427b84f909de13d411980050252000c25b84bb073a038c01d849f093601f41bd86630066))) (q (ReplayFast.packedGroup 3 0xe41c78007030a2a945914005804200060158001000a090451586030b320aaa002c3870482001433486b1001e090413886b6800b090400786b7000a18043b44005821e1ada000c38d00020014136868106820072002c1a70003094400282410d62003c12086b70ed218242bb8601145a11dc1158001045219a2000c00109c20f243af40058482003c35b800716ce180c3008a2d02da00042d584bd045611dc1a786690fd2108c11d8a1908ba0e92001c2970cc50006001800516de0002002c00105d2229400284b7014a198c00084f7097213e427784bb09ea002444c82d3112e02dc23e80f7041e02643ff87b905fa) (q (ReplayFast.packedGroup 2 0x2001c0010722000c28b80008007000410b8007000a0d34009866706d2000c006866c800f0e2c0004005872a000633882410cda000400384d90c0616641048185033a05ea000c00100620014010834d000e21cc233865e800b0004002846d02ee002420582db0056001c293804d07060222004c001000a) (ReplayFast.packedGroup 0 0x18001000e0012001c003044900062648000800f1484000400589ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21359 : (runProg 6 (evenMask 217) (s21359,get4 s21359 0) p21359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h78 h84 h87 h90 h91 h93 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4049 u14 14) u20 20) u78 78) u84 84)
  have u67 := (R (R (R (R Z4050 u14 14) u20 20) u78 78) u84 84)
  have u5 := (R (R (R (R Z4051 u14 14) u20 20) u78 78) u84 84)
  have u69 := (R (R (R (R Z4052 u14 14) u20 20) u78 78) u84 84)
  have u26 := (R (R (R (R (R Z4905 u14 14) u20 20) u78 78) u84 84) u90 90)
  have u27 := (R (R (R (R (R Z4906 u14 14) u20 20) u78 78) u84 84) u91 91)
  have u29 := (R (R (R (R (R Z4907 u14 14) u20 20) u78 78) u84 84) u93 93)
  have u53 := (R (R (R (R (R Z4917 u14 14) u20 20) u78 78) u84 84) u117 117)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s21359 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6312 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u120 Z1223 120),(R (R Z7695 u28 28) u116 116),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u108 (R u104 Z2498 104) 108),Z3858⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z6504,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,(R u65 Z1692 65),(R u120 Z2856 120),(R (R Z4931 u14 14) u78 78)⟩,⟨⟨(R u108 Z587 108),(R Z6808 u28 28),(R u108 Z587 108),(R u108 Z587 108)⟩,Z1933,Z3211,Z5253⟩,⟨⟨(R u65 Z854 65),(R Z7205 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u107 Z2232 107),Z3489,Z6070⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6362 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z7832 u116 116),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,(R Z2608 u116 116),Z3881⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z6558 u28 28),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,Z1743,(R u121 Z2953 121),(R (R Z5014 u14 14) u78 78)⟩,⟨⟨Z705,Z6887,Z705,Z705⟩,(R u7 Z1997 7),(R u126 (R u120 Z3301 120) 126),Z5831⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z7266,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,Z2299,Z3570,Z6136⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6406,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1600 u87 87) u91 91) u93 93),(R Z2660 u116 116),(R (R Z4756 u20 20) u84 84)⟩,⟨⟨Z440,Z6606,Z440,Z440⟩,(R (R Z1787 u3 3) u43 43),(R u57 (R u27 Z3022 27) 57),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),Z6906,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u120 (R u104 Z2070 104) 120),Z3352,Z5986⟩,⟨⟨Z1089,(R (R Z7451 u28 28) u116 116),Z1089,Z1089⟩,(R u62 Z2362 62),Z3633,Z6204⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z6454 u28 28),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1643,(R (R u53 Z2741 53) u61 61),(R (R (R (R Z4908 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z6668 u116 116),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,(R u108 Z1853 108),(R u126 (R u121 Z3156 121) 126),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R Z806 u78 78),(R Z7072 u28 28),(R Z806 u78 78),(R Z806 u78 78)⟩,Z2141,Z3413,Z6030⟩,⟨⟨(R u7 Z1135 7),(R Z7591 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2434 107),Z3757,(R Z6256 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6328,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z7738 u28 28),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u57 (R u53 Z2518 53) 57),Z3863⟩,⟨⟨(R u7 Z337 7),Z6522,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1703 65),(R u120 Z2908 120),(R (R Z4984 u14 14) u78 78)⟩,⟨⟨(R u108 Z591 108),Z6818,(R u108 Z591 108),(R u108 Z591 108)⟩,(R u104 Z1954 104),(R (R Z3234 u61 61) u64 64),Z5631⟩,⟨⟨(R u26 Z882 26),(R Z7217 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u108 (R u107 Z2270 107) 108),Z3505,Z6080⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6370,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z2619,(R (R (R (R Z4733 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u1 Z392 1),Z6570,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1752,(R u121 Z2958 121),(R (R Z5020 u14 14) u78 78)⟩,⟨⟨(R u7 Z714 7),(R Z6891 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u104 (R u71 Z2013 71) 104),(R u126 Z3306 126),Z5960⟩,⟨⟨Z1024,Z7280,Z1024,Z1024⟩,Z2313,Z3589,Z6168⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z6416,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R (R (R Z1605 u87 87) u91 91) u93 93),(R Z2664 u116 116),Z4839⟩,⟨⟨(R Z462 u14 14),Z6626,(R Z462 u14 14),(R Z462 u14 14)⟩,(R (R Z1791 u3 3) u43 43),(R u121 (R u107 Z3047 107) 121),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),Z6916,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u120 (R u104 Z2076 104) 120),Z3359,Z5994⟩,⟨⟨Z1105,(R Z7477 u116 116),Z1105,Z1105⟩,(R u126 Z2382 126),Z3647,Z6224⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z6464,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1652,(R u62 Z2790 62),(R (R (R (R Z4913 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z551,(R Z6704 u116 116),Z551,Z551⟩,(R u108 (R u104 Z1862 104) 108),(R u126 Z3197 126),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R Z810 u78 78),(R Z7128 u28 28),(R Z810 u78 78),(R Z810 u78 78)⟩,(R (R Z2162 u44 44) u58 58),Z3425,Z6040⟩,⟨⟨(R u7 Z1143 7),Z7612,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u107 Z2446 107),Z3776,Z6268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6344 u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1361 27),(R Z7774 u116 116),(R u27 Z1361 27),(R u27 Z1361 27)⟩,Z2560,Z3873⟩,⟨⟨(R u71 Z361 71),Z6532,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1714,(R u120 (R u104 Z2920 104) 120),(R (R Z5000 u14 14) u78 78)⟩,⟨⟨(R u29 Z615 29),(R Z6854 u116 116),(R u29 Z615 29),(R u29 Z615 29)⟩,(R u104 Z1965 104),Z3258,Z5662⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7232,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u108 (R u107 Z2274 107) 108),Z3547,(R Z6096 u116 116)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6378,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u29 Z1555 29),Z2630,(R (R Z4741 u14 14) u78 78)⟩,⟨⟨(R u65 Z418 65),Z6580,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1758,(R u121 Z2962 121),(R (R Z5036 u14 14) u78 78)⟩,⟨⟨(R u7 Z722 7),Z6895,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2021 71),Z3322,Z5970⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z7346,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,Z2342,Z3596,Z6180⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z6428,(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2674,Z4848⟩,⟨⟨(R Z490 u90 90),Z6644,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1818,Z3071,(R (R Z5122 u20 20) u84 84)⟩,⟨⟨Z777,Z7016,Z777,Z777⟩,(R u121 (R u107 Z2112 107) 121),Z3376,Z6002⟩,⟨⟨Z1118,Z7546,Z1118,Z1118⟩,Z2403,Z3663,Z6232⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6472,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1658,(R u126 (R u120 Z2813 120) 126),(R (R (R (R Z4919 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z578,Z6713,Z578,Z578⟩,(R Z1893 u5 5),(R u126 Z3202 126),(R (R Z5170 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),Z7189,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u108 (R u107 Z2217 107) 108),Z3441,Z6048⟩,⟨⟨(R u7 Z1149 7),(R Z7630 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R Z2475 u40 40) u44 44) u64 64),Z3821,Z6292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6354,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z7821 u116 116),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,Z2579,Z3877⟩,⟨⟨(R u71 Z365 71),(R Z6542 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1729,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z5007 u14 14) u78 78)⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R Z6883 u116 116),(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,(R u7 Z1992 7),(R u126 Z3291 126),Z5732⟩,⟨⟨(R Z915 u90 90),Z7242,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u108 (R u107 Z2278 107) 108),Z3564,Z6108⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6394 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u29 (R u27 Z1564 27) 29),Z2652,(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R u65 Z427 65),(R Z6596 u116 116),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1762,(R u126 (R u121 Z2996 121) 126),(R (R Z5049 u14 14) u78 78)⟩,⟨⟨(R u71 Z736 71),Z6902,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u120 (R u104 Z2062 104) 120),Z3328,Z5978⟩,⟨⟨Z1077,(R Z7444 u28 28),Z1077,Z1077⟩,Z2348,Z3618,(R Z6194 u28 28)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z6446,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,Z1637,(R u53 Z2726 53),Z4867⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z6652,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,Z1834,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨(R Z782 u14 14),Z7042,(R Z782 u14 14),(R Z782 u14 14)⟩,(R u121 (R u107 Z2123 107) 121),Z3385,Z6020⟩,⟨⟨Z1126,(R Z7578 u28 28),Z1126,Z1126⟩,Z2425,Z3715,Z6244⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6494 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u1 Z1672 1),Z2825,(R (R Z4926 u14 14) u78 78)⟩,⟨⟨(R u108 Z582 108),(R Z6783 u28 28),(R u108 Z582 108),(R u108 Z582 108)⟩,(R (R Z1922 u69 69) u117 117),(R u126 Z3206 126),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z7194,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u108 (R u107 Z2223 107) 108),Z3470,Z6058⟩,⟨⟨(R Z1203 u20 20),Z7654,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u108 (R u104 Z2485 104) 108),Z3830,Z6304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6316,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u120 Z1224 120),(R Z7696 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u104 Z2500 104),Z3859⟩,⟨⟨Z334,Z6506,Z334,Z334⟩,(R u65 Z1694 65),(R u120 Z2857 120),(R (R Z4980 u14 14) u78 78)⟩,⟨⟨(R u108 Z588 108),Z6811,(R u108 Z588 108),(R u108 Z588 108)⟩,Z1934,Z3229,Z5262⟩,⟨⟨(R u65 Z856 65),Z7208,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u107 Z2233 107),Z3498,Z6074⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6364 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z7842 u116 116),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2611,Z3882⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z6560 u28 28),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,Z1744,(R u121 Z2954 121),(R (R Z5015 u14 14) u78 78)⟩,⟨⟨(R u7 Z707 7),Z6888,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u104 (R u71 Z2007 71) 104),(R u126 Z3303 126),Z5954⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),Z7272,(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,Z2304,Z3572,Z6138⟩⟩,⟨⟨⟨Z141,Z6408,Z141,Z141⟩,(R (R (R Z1601 u87 87) u91 91) u93 93),(R Z2661 u116 116),(R (R Z4762 u20 20) u84 84)⟩,⟨⟨(R u26 Z450 26),Z6618,(R u26 Z450 26),(R u26 Z450 26)⟩,(R Z1788 u3 3),(R u57 (R u27 Z3031 27) 57),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z6907 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u120 (R u104 Z2072 104) 120),Z3353,Z5988⟩,⟨⟨(R Z1098 u30 30),Z7461,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u62 Z2365 62),Z3642,Z6208⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6456 u28 28),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1646,(R u62 (R u53 Z2777 53) 62),(R (R (R (R Z4909 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z546,Z6670,Z546,Z546⟩,(R u108 (R u104 Z1855 104) 108),(R u62 Z3191 62),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R Z807 u78 78),Z7076,(R Z807 u78 78),(R Z807 u78 78)⟩,Z2143,Z3415,Z6032⟩,⟨⟨(R u7 Z1137 7),(R Z7594 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2439 107),Z3760,Z6260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6338,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z7753 u28 28),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2535 121),Z3864⟩,⟨⟨(R u7 Z339 7),Z6524,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1704 65),(R u120 (R u104 Z2912 104) 120),(R (R Z4985 u14 14) u78 78)⟩,⟨⟨(R u108 Z592 108),(R Z6839 u28 28),(R u108 Z592 108),(R u108 Z592 108)⟩,Z1957,(R (R Z3235 u61 61) u64 64),Z5637⟩,⟨⟨(R Z887 u20 20),Z7227,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u108 (R u107 Z2271 107) 108),Z3531,Z6090⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6372,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u126 Z1541 126),Z2620,(R (R Z4738 u14 14) u78 78)⟩,⟨⟨(R u1 Z398 1),Z6572,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1754,(R u121 Z2959 121),(R (R Z5031 u14 14) u78 78)⟩,⟨⟨(R u7 Z716 7),Z6892,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2016 71),Z3318,Z5962⟩,⟨⟨(R u29 Z1025 29),(R Z7281 u116 116),(R u29 Z1025 29),(R u29 Z1025 29)⟩,Z2332,Z3591,Z6172⟩⟩,⟨⟨⟨(R Z163 u3 3),Z6420,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1606,Z2665,Z4841⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z6630,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u107 Z1799 107),(R u121 Z3055 121),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨Z754,(R Z6961 u28 28),Z754,Z754⟩,(R u104 Z2078 104),Z3372,Z5996⟩,⟨⟨Z1108,(R Z7491 u28 28),Z1108,Z1108⟩,(R u126 Z2391 126),Z3649,(R Z6226 u116 116)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6466,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1654,(R u62 Z2792 62),(R (R (R (R Z4914 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z557,Z6708,Z557,Z557⟩,Z1871,(R u126 Z3198 126),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨Z811,Z7152,Z811,Z811⟩,(R u108 Z2175 108),Z3427,Z6042⟩,⟨⟨(R u7 Z1145 7),Z7615,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2451,Z3780,Z6272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6348,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z7780 u116 116),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,Z2567,Z3874⟩,⟨⟨(R u71 Z362 71),(R Z6534 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1723,(R u120 (R Z2926 u116 116) 120),(R (R Z5001 u14 14) u78 78)⟩,⟨⟨(R u29 Z618 29),(R Z6867 u116 116),(R u29 Z618 29),(R u29 Z618 29)⟩,Z1975,Z3259,Z5682⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7237,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u108 (R u107 Z2275 107) 108),Z3548,Z6098⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6380,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u29 Z1557 29),Z2631,(R (R Z4743 u14 14) u78 78)⟩,⟨⟨(R u65 Z421 65),Z6590,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1759,(R u121 Z2963 121),(R (R Z5040 u14 14) u78 78)⟩,⟨⟨(R u7 Z723 7),Z6898,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2022 71),Z3323,Z5972⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z7352,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,Z2344,Z3613,Z6184⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z6440,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2680,Z4849⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z6646 u116 116),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,Z1821,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z5127 u20 20) u84 84)⟩,⟨⟨Z778,Z7021,Z778,Z778⟩,(R u121 Z2115 121),Z3378,Z6004⟩,⟨⟨Z1123,Z7551,Z1123,Z1123⟩,Z2404,Z3708,Z6236⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6484,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1659,(R u126 Z2815 126),(R (R (R (R Z4920 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u108 Z579 108),(R Z6738 u28 28),(R u108 Z579 108),(R u108 Z579 108)⟩,(R Z1919 u69 69),(R u126 Z3203 126),(R (R Z5171 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),Z7190,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u108 (R u107 Z2219 107) 108),Z3443,Z6052⟩,⟨⟨Z1182,Z7631,Z1182,Z1182⟩,(R (R Z2477 u44 44) u64 64),Z3823,Z6294⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6356,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z7822,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R Z2581 u58 58),Z3878⟩,⟨⟨(R u71 Z366 71),(R Z6544 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1734,(R u121 Z2949 121),(R (R Z5010 u14 14) u78 78)⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z6884,(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,(R u7 Z1993 7),(R u126 (R u120 Z3292 120) 126),Z5741⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7247,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u108 Z2281 108),Z3566,Z6120⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6398,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 (R u27 Z1566 27) 29),Z2656,(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R u65 Z428 65),Z6600,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1763,(R u126 (R u121 Z2997 121) 126),(R (R Z5050 u14 14) u78 78)⟩,⟨⟨(R u71 Z739 71),Z6903,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u120 (R u104 Z2064 104) 120),Z3333,Z5980⟩,⟨⟨Z1079,(R Z7445 u28 28),Z1079,Z1079⟩,(R u62 Z2351 62),Z3619,(R Z6196 u28 28)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z6448,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,Z1638,(R u53 Z2731 53),Z4877⟩,⟨⟨Z520,Z6662,Z520,Z520⟩,(R u104 Z1845 104),(R u108 Z3107 108),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨Z783,(R Z7043 u28 28),Z783,Z783⟩,(R u121 (R u107 Z2125 107) 121),Z3386,(R Z6022 u116 116)⟩,⟨⟨Z1127,(R Z7588 u28 28),Z1127,Z1127⟩,(R Z2427 u43 43),Z3753,Z6248⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6498,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u1 Z1677 1),(R u53 Z2836 53),(R (R Z4927 u14 14) u78 78)⟩,⟨⟨Z584,Z6785,Z584,Z584⟩,(R (R Z1923 u69 69) u117 117),(R u126 Z3208 126),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z7200 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u108 (R u107 Z2224 107) 108),Z3471,Z6060⟩,⟨⟨(R (R Z1205 u20 20) u56 56),Z7667,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u108 Z2487 108),Z3833,Z6306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6318,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u120 Z1228 120),Z7712,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2507,Z3860⟩,⟨⟨(R u7 Z335 7),Z6508,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1695 65),(R u120 Z2859 120),(R (R Z4981 u14 14) u78 78)⟩,⟨⟨Z589,(R Z6816 u116 116),Z589,Z589⟩,(R u104 Z1951 104),Z3231,Z5597⟩,⟨⟨Z864,Z7209,Z864,Z864⟩,(R u107 Z2241 107),Z3501,Z6076⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6366,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1461 29),(R Z7852 u116 116),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R Z2612 u116 116),Z3883⟩,⟨⟨Z387,(R (R Z6562 u28 28) u116 116),Z387,Z387⟩,Z1746,(R u121 Z2955 121),(R (R Z5016 u14 14) u78 78)⟩,⟨⟨(R u7 Z710 7),Z6889,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u104 (R u71 Z2010 71) 104),(R u126 (R u120 Z3304 120) 126),Z5956⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z7275,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,Z2308,Z3575,(R Z6162 u116 116)⟩⟩,⟨⟨⟨Z156,(R Z6410 u28 28),Z156,Z156⟩,(R (R Z1603 u87 87) u93 93),(R Z2662 u116 116),Z4837⟩,⟨⟨(R u26 Z456 26),Z6620,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R Z1789 u3 3) u43 43),(R u121 Z3045 121),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),Z6910,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u120 (R u104 Z2073 104) 120),Z3355,(R Z5990 u28 28)⟩,⟨⟨Z1103,(R Z7466 u116 116),Z1103,Z1103⟩,(R u126 Z2377 126),Z3644,Z6212⟩⟩,⟨⟨⟨Z292,Z6460,Z292,Z292⟩,Z1649,(R u62 (R u53 Z2780 53) 62),(R (R (R (R Z4910 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z547,Z6672,Z547,Z547⟩,(R u104 Z1857 104),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5143 u20 20) u84 84)⟩,⟨⟨(R Z808 u78 78),Z7095,(R Z808 u78 78),(R Z808 u78 78)⟩,(R (R Z2157 u44 44) u58 58),Z3422,Z6034⟩,⟨⟨(R u7 Z1139 7),(R (R Z7595 u28 28) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2443,Z3762,Z6262⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6340,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z7768 u28 28) u116 116),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2541 121),Z3866⟩,⟨⟨(R u7 Z340 7),(R Z6526 u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1706,(R u120 Z2913 120),(R (R Z4989 u14 14) u78 78)⟩,⟨⟨Z593,Z6848,Z593,Z593⟩,(R u104 Z1961 104),Z3256,Z5642⟩,⟨⟨Z897,(R Z7228 u28 28),Z897,Z897⟩,(R u108 (R u107 Z2272 107) 108),Z3545,Z6092⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6374,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1553,Z2623,(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R u1 Z405 1),Z6574,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1755,(R u121 Z2960 121),(R (R Z5034 u14 14) u78 78)⟩,⟨⟨(R u7 Z719 7),Z6893,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2018 71),Z3319,Z5964⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z7282,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,Z2334,Z3593,Z6174⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6422,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1614,Z2668,Z4842⟩,⟨⟨(R Z488 u78 78),Z6632,(R Z488 u78 78),(R Z488 u78 78)⟩,(R u107 Z1808 107),(R u121 (R u107 Z3056 107) 121),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨Z758,(R Z6992 u28 28),Z758,Z758⟩,Z2083,Z3373,Z5998⟩,⟨⟨Z1114,(R Z7522 u28 28),Z1114,Z1114⟩,(R Z2396 u78 78),Z3651,(R Z6228 u116 116)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z6468,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1655,(R u126 (R u120 Z2809 120) 126),(R (R (R (R Z4915 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u108 Z576 108),(R Z6710 u116 116),(R u108 Z576 108),(R u108 Z576 108)⟩,(R u53 Z1879 53),(R u126 Z3199 126),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z7161 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u108 Z2177 108),Z3428,Z6044⟩,⟨⟨(R u7 Z1146 7),(R Z7621 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2454,Z3800,Z6284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6350,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z7802,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,Z2570,Z3875⟩,⟨⟨(R u71 Z363 71),(R Z6536 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1724,(R u57 Z2939 57),(R (R Z5002 u14 14) u78 78)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z6868,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1977,Z3260,Z5686⟩,⟨⟨(R Z913 u84 84),(R Z7238 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u108 (R u107 Z2276 107) 108),Z3550,Z6100⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6390,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z1558 27),Z2632,(R (R Z4744 u14 14) u78 78)⟩,⟨⟨(R u65 Z422 65),Z6592,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1760,(R u121 Z2964 121),(R (R Z5041 u14 14) u78 78)⟩,⟨⟨(R u7 Z725 7),(R Z6899 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2023 71),Z3325,Z5974⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z7401 u28 28),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,Z2346,Z3615,Z6188⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6442 u116 116),(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2692 u20 20) u56 56),Z4853⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z6648 u116 116),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,Z1822,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R Z779 u14 14),Z7039,(R Z779 u14 14),(R Z779 u14 14)⟩,(R u121 Z2117 121),Z3382,Z6008⟩,⟨⟨Z1124,(R Z7568 u28 28),Z1124,Z1124⟩,Z2409,Z3710,Z6238⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6488 u116 116),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u1 Z1663 1),(R u126 Z2816 126),(R (R Z4924 u14 14) u78 78)⟩,⟨⟨Z580,Z6742,Z580,Z580⟩,(R (R Z1920 u69 69) u117 117),(R u126 Z3204 126),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),Z7191,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u108 (R u107 Z2220 107) 108),Z3445,Z6054⟩,⟨⟨Z1184,(R Z7633 u28 28),Z1184,Z1184⟩,(R (R (R Z2479 u40 40) u44 44) u64 64),Z3824,Z6296⟩⟩⟩,⟨⟨⟨⟨Z35,Z6358,Z35,Z35⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z7830 u116 116),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,(R Z2582 u58 58),Z3879⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z6546 u28 28),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,Z1735,(R u121 Z2951 121),(R (R Z5011 u14 14) u78 78)⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),Z6885,(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,(R u7 Z1995 7),(R u126 Z3293 126),Z5742⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7248 u28 28),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u108 Z2294 108),Z3568,(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6400,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z1571 27),Z2657,(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R u65 Z431 65),Z6602,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1764,(R u57 Z3019 57),(R (R Z5056 u14 14) u78 78)⟩,⟨⟨(R u71 Z740 71),Z6904,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u104 Z2067 104),Z3339,Z5982⟩,⟨⟨Z1082,(R Z7446 u28 28),Z1082,Z1082⟩,(R u62 Z2354 62),Z3620,Z6200⟩⟩,⟨⟨⟨Z247,Z6450,Z247,Z247⟩,Z1639,(R u53 Z2732 53),Z4881⟩,⟨⟨(R u107 Z523 107),Z6664,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u108 (R u104 Z1849 104) 108),(R Z3119 u116 116),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨Z790,Z7047,Z790,Z790⟩,(R u121 Z2128 121),Z3388,(R Z6024 u116 116)⟩,⟨⟨Z1128,(R Z7589 u28 28),Z1128,Z1128⟩,(R u107 Z2428 107),Z3754,Z6252⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6500,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u1 Z1678 1),(R u53 Z2837 53),(R (R Z4929 u14 14) u78 78)⟩,⟨⟨(R u108 Z585 108),Z6786,(R u108 Z585 108),(R u108 Z585 108)⟩,Z1924,(R u126 Z3209 126),(R (R Z5182 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z7203,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u108 (R u107 Z2225 107) 108),Z3472,(R Z6062 u28 28)⟩,⟨⟨(R (R Z1207 u20 20) u56 56),Z7672,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R u104 Z2489 104),Z3835,Z6308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6324,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1229 u84 84) u87 87),Z7717,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R u57 (R u53 Z2512 53) 57),Z3861⟩,⟨⟨(R u7 Z336 7),Z6512,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u65 Z1698 65),(R (R Z2877 u87 87) u117 117),(R (R Z4983 u14 14) u78 78)⟩,⟨⟨(R u108 Z590 108),Z6817,(R u108 Z590 108),(R u108 Z590 108)⟩,(R u104 Z1952 104),(R (R Z3233 u61 61) u64 64),Z5602⟩,⟨⟨(R u26 Z869 26),Z7214,(R u26 Z869 26),(R u26 Z869 26)⟩,(R u108 (R u107 Z2269 107) 108),Z3503,Z6078⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6368,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z2613,Z3886⟩,⟨⟨(R u1 Z389 1),(R Z6568 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1750,(R u121 Z2957 121),(R (R Z5019 u14 14) u78 78)⟩,⟨⟨(R u7 Z713 7),Z6890,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u104 (R u71 Z2012 71) 104),(R u126 (R u120 Z3305 120) 126),Z5958⟩,⟨⟨Z1023,Z7277,Z1023,Z1023⟩,Z2310,Z3579,(R Z6164 u116 116)⟩⟩,⟨⟨⟨Z159,(R Z6412 u28 28),Z159,Z159⟩,(R (R Z1604 u87 87) u91 91),(R Z2663 u116 116),Z4838⟩,⟨⟨(R u26 Z460 26),(R Z6622 u116 116),(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R Z1790 u3 3) u43 43),(R u121 Z3046 121),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),Z6911,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u120 (R u104 Z2075 104) 120),Z3357,(R Z5992 u28 28)⟩,⟨⟨Z1104,(R Z7472 u116 116),Z1104,Z1104⟩,(R u126 Z2380 126),Z3645,Z6222⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z6462,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1650,(R u62 (R u53 Z2781 53) 62),(R (R (R (R Z4911 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z548,(R Z6702 u116 116),Z548,Z548⟩,(R u108 Z1859 108),(R u126 Z3195 126),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨Z809,(R Z7097 u28 28),Z809,Z809⟩,(R (R Z2159 u44 44) u58 58),Z3424,Z6036⟩,⟨⟨(R u7 Z1141 7),(R Z7596 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 Z2444 107),Z3763,Z6264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6342 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1358 27),Z7769,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u121 Z2542 121),Z3868⟩,⟨⟨(R u7 Z342 7),(R Z6528 u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1712,(R u120 (R u104 Z2914 104) 120),(R (R Z4990 u14 14) u78 78)⟩,⟨⟨Z599,Z6849,Z599,Z599⟩,(R u104 Z1963 104),Z3257,Z5652⟩,⟨⟨Z909,Z7231,Z909,Z909⟩,(R u108 (R u107 Z2273 107) 108),Z3546,(R Z6094 u116 116)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6376,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u29 (R u27 Z1554 27) 29),Z2626,(R (R Z4740 u14 14) u78 78)⟩,⟨⟨(R u65 Z415 65),Z6576,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1757,(R u121 Z2961 121),(R (R Z5035 u14 14) u78 78)⟩,⟨⟨(R u7 Z720 7),Z6894,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2019 71),Z3321,Z5968⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z7322 u28 28),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,Z2336,Z3594,Z6176⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z6424,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,(R (R Z1627 u28 28) u30 30),Z2669,Z4843⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z6642,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,(R Z1814 u67 67),(R u121 (R u107 Z3058 107) 121),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨Z768,(R Z6994 u28 28),Z768,Z768⟩,(R u57 Z2089 57),Z3375,Z6000⟩,⟨⟨Z1116,(R Z7524 u28 28),Z1116,Z1116⟩,Z2401,Z3661,Z6230⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6470,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1656,(R u126 (R u120 Z2812 120) 126),(R (R (R (R Z4916 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z577,(R Z6712 u116 116),Z577,Z577⟩,(R u53 Z1885 53),(R u126 Z3200 126),(R (R Z5167 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),Z7177,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2187,Z3430,Z6046⟩,⟨⟨(R u7 Z1148 7),Z7622,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2458,Z3806,(R Z6288 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1439,Z7820,Z1439,Z1439⟩,Z2576,Z3876⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z6538 u28 28),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,Z1726,(R u57 Z2940 57),(R (R Z5005 u14 14) u78 78)⟩,⟨⟨Z638,(R Z6872 u116 116),Z638,Z638⟩,(R u7 Z1990 7),Z3263,Z5715⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7241,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u108 (R u107 Z2277 107) 108),Z3563,Z6104⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6392,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z1560 27),Z2651,(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R u65 Z424 65),(R Z6594 u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1761,(R u126 (R u121 Z2992 121) 126),(R (R Z5046 u14 14) u78 78)⟩,⟨⟨(R u71 Z733 71),Z6900,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u120 (R u104 Z2059 104) 120),Z3326,Z5976⟩,⟨⟨Z1076,(R Z7413 u28 28),Z1076,Z1076⟩,Z2347,Z3616,Z6192⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z6444 u116 116),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1633,(R u53 Z2722 53),Z4857⟩,⟨⟨Z493,Z6650,Z493,Z493⟩,Z1828,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5130 u20 20) u84 84)⟩,⟨⟨(R Z780 u14 14),Z7041,(R Z780 u14 14),(R Z780 u14 14)⟩,(R u121 (R u107 Z2121 107) 121),Z3384,Z6018⟩,⟨⟨Z1125,Z7572,Z1125,Z1125⟩,(R Z2423 u43 43),Z3713,Z6240⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6492,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u1 Z1666 1),(R u126 Z2818 126),(R (R Z4925 u14 14) u78 78)⟩,⟨⟨(R u108 Z581 108),(R Z6754 u28 28),(R u108 Z581 108),(R u108 Z581 108)⟩,(R (R Z1921 u69 69) u117 117),(R u126 Z3205 126),(R (R Z5173 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z7192 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u108 (R u107 Z2222 107) 108),Z3469,Z6056⟩,⟨⟨Z1196,(R Z7645 u28 28),Z1196,Z1196⟩,(R (R (R Z2480 u40 40) u44 44) u64 64),Z3825,Z6300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6360,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z7831,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,(R Z2607 u116 116),Z3880⟩,⟨⟨(R u71 Z368 71),(R Z6548 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1741,(R u121 Z2952 121),(R (R Z5013 u14 14) u78 78)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6886,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u7 Z1996 7),(R u126 Z3294 126),Z5777⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R Z7250 u28 28),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,Z2295,Z3569,(R Z6132 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6404,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1589,Z2658,(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z436,Z6604,Z436,Z436⟩,Z1765,(R u57 Z3020 57),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),Z6905,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u120 (R u104 Z2068 104) 120),Z3351,Z5984⟩,⟨⟨Z1088,(R Z7447 u28 28),Z1088,Z1088⟩,(R u62 Z2360 62),Z3632,Z6202⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z6452,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1640,(R u53 Z2735 53),(R (R (R (R Z4904 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u107 Z526 107),(R Z6666 u116 116),(R u107 Z526 107),(R u107 Z526 107)⟩,(R u104 Z1851 104),(R u126 (R u121 Z3151 121) 126),(R (R Z5137 u20 20) u84 84)⟩,⟨⟨(R Z805 u78 78),Z7067,(R Z805 u78 78),(R Z805 u78 78)⟩,Z2136,Z3390,Z6028⟩,⟨⟨(R u7 Z1132 7),(R Z7590 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2433 107),Z3756,(R Z6254 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6502,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1689 65),(R Z2850 u56 56),(R (R Z4930 u14 14) u78 78)⟩,⟨⟨Z586,(R Z6791 u116 116),Z586,Z586⟩,Z1931,(R u126 Z3210 126),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),Z7204,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u107 Z2226 107),Z3488,Z6068⟩,⟨⟨Z1222,(R Z7690 u28 28),Z1222,Z1222⟩,(R u104 Z2495 104),Z3854,(R Z6310 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21359 ok21359)
